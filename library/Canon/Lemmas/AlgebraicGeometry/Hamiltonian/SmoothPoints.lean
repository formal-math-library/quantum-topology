/-
Regular points of Poisson algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.AlgebraicGeometry.SpecDerivation
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Points at which a bracket is nondegenerate

A local ring of characteristic zero is regular if derivations separate generators of its maximal
ideal.  So the points of a variety at which a Poisson bracket is nondegenerate are smooth.

## Main results

* `ringKrullDim_eq_of_derivations`: derivations that separate generators of the maximal ideal.
* `PoissonAlgebra.IsNondegenerateAt.isRegularLocalRing`: a point with a nondegenerate bracket.
* `PoissonAlgebra.smooth_of_isNondegenerateAt`: varieties with a nondegenerate bracket.
-/

open IsLocalRing Set
open scoped nonZeroDivisors

universe u

section Local

/-- An element of the maximal ideal whose derivative is one is no zero divisor. -/
theorem mem_nonZeroDivisors_of_derivation {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra ℚ R] {t : R} (ht : t ∈ maximalIdeal R) (δ : R →+ R)
    (hδ : ∀ x y, δ (x * y) = x * δ y + δ x * y) (h : δ t = 1) : t ∈ R⁰ := by
  have hpow (n : ℕ) : δ (t ^ (n + 1)) = (n + 1) * t ^ n := by
    induction n with
    | zero => simp [h]
    | succ n hn =>
      rw [pow_succ, hδ, hn, h]
      push_cast
      ring
  have hu (n : ℕ) : IsUnit ((n : R) + 1) := by
    have h1 : IsUnit (algebraMap ℚ R (n + 1)) :=
      (IsUnit.mk0 (n + 1 : ℚ) n.cast_add_one_ne_zero).map (algebraMap ℚ R)
    rwa [map_add, map_natCast, map_one] at h1
  have hmem (n : ℕ) : ∀ y, t ^ n * y = 0 → t ∣ y := by
    induction n with
    | zero => exact fun y hy => by rw [← one_mul y, ← pow_zero t, hy]; exact dvd_zero t
    | succ n hn =>
      intro y hy
      have h1 := hδ (t ^ (n + 1)) y
      rw [hy, map_zero, hpow] at h1
      have h2 := hn ((n + 1) * y + t * δ y) (by rw [h1]; ring)
      exact (hu n).dvd_mul_left.1 ((dvd_add_left (dvd_mul_right t (δ y))).1 h2)
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
  have hx' (n : ℕ) : ∃ y, x = t ^ n * y := by
    induction n with
    | zero => exact ⟨x, by rw [pow_zero, one_mul]⟩
    | succ n hn =>
      obtain ⟨y, rfl⟩ := hn
      obtain ⟨z, rfl⟩ := hmem (n + 1) y (by rw [← hx]; ring)
      exact ⟨z, by ring⟩
  have h3 : x ∈ (⨅ n : ℕ, maximalIdeal R ^ n : Ideal R) := Ideal.mem_iInf.2 fun n => by
    obtain ⟨y, rfl⟩ := hx' n
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n)
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at h3

/-- A local ring of characteristic zero has dimension `d` if derivations separate `d` generators of
its maximal ideal. -/
theorem ringKrullDim_eq_of_derivations {d : ℕ} : ∀ {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra ℚ R] (t : Fin d → R) (_ : Ideal.span (range t) = maximalIdeal R)
    (δ : Fin d → R →+ R) (_ : ∀ i x y, δ i (x * y) = x * δ i y + δ i x * y)
    (_ : ∀ i j, δ i (t j) = if i = j then 1 else 0), ringKrullDim R = d := by
  induction d with
  | zero =>
    intro R _ _ _ _ t ht δ hδ h
    rw [range_eq_empty, Ideal.span_empty] at ht
    rw [Nat.cast_zero, ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.2 ht.symm)]
  | succ d hd =>
    intro R _ _ _ _ t ht δ hδ h
    have ht0 : t 0 ∈ maximalIdeal R := ht ▸ Ideal.subset_span (mem_range_self 0)
    let I := Ideal.span {t 0}
    have hI : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).2 ht0
    have : Nontrivial (R ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
    have : IsLocalRing (R ⧸ I) :=
      .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hmk (i : Fin d) (x y : R) (hxy : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) :
        Ideal.Quotient.mk I (δ i.succ x) = Ideal.Quotient.mk I (δ i.succ y) := by
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hxy)
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨δ i.succ z, ?_⟩)
      rw [← map_sub, ← hz, hδ, h, if_neg (Fin.succ_ne_zero i), mul_zero, zero_add]
    have hr := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := I))
    let δ' (i : Fin d) : R ⧸ I →+ R ⧸ I := AddMonoidHom.mk'
      (fun x => Ideal.Quotient.mk I (δ i.succ (Function.surjInv Ideal.Quotient.mk_surjective x)))
      fun x y => by rw [← map_add, ← map_add]; exact hmk i _ _ (by rw [map_add, hr, hr, hr])
    have hδ' (i : Fin d) (x : R) : δ' i (Ideal.Quotient.mk I x) =
        Ideal.Quotient.mk I (δ i.succ x) := hmk i _ x (hr _)
    have h1 := hd (R := R ⧸ I) (fun j => Ideal.Quotient.mk I (t j.succ)) ?_ δ' ?_ ?_
    · rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_derivation ht0 (δ 0) (hδ 0) (by rw [h, if_pos rfl])) ht0, h1]
      rfl
    · rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ← ht,
        Ideal.map_span, ← range_comp]
      refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨j, rfl⟩
        exact mem_range_self (f := Ideal.Quotient.mk I ∘ t) j.succ
      · rintro _ ⟨j, rfl⟩
        refine j.cases ?_ fun j => Ideal.subset_span (mem_range_self j)
        rw [Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
        exact zero_mem _
    · intro i x y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, hδ', hδ', hδ', hδ, map_add, map_mul, map_mul]
    · intro i j
      rw [hδ', h]
      simp only [Fin.succ_inj]
      split_ifs
      · exact map_one _
      · exact map_zero _

end Local

namespace PoissonAlgebra

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {P : PoissonAlgebra ℂ A}
  {m : Ideal A}

/-- The Hamiltonian field of a function. -/
private def field (P : PoissonAlgebra ℂ A) (a : A) : Derivation ℂ A A :=
  Derivation.mk' (P.bracket a) fun x y => by
    rw [P.leibniz]
    simp only [smul_eq_mul]
    ring

/-- The points at which the bracket is nondegenerate are smooth. -/
theorem IsNondegenerateAt.isRegularLocalRing [m.IsMaximal] (h : P.IsNondegenerateAt m) :
    IsRegularLocalRing (Localization.AtPrime m) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let R := Localization.AtPrime m
  have hc (b : A) : ∃ c : ℂ, b - algebraMap ℂ A c ∈ m := by
    let := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ m)).2
      (Ideal.Quotient.mk m b)
    exact ⟨c, Ideal.Quotient.eq.1 hc.symm⟩
  obtain ⟨gen, hcard, hgen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (p := maximalIdeal R) (IsNoetherian.noetherian _)
  set d := (maximalIdeal R).spanFinrank with hd
  let e := gen.equivFinOfCardEq hcard
  choose t ht using fun j : Fin d ↦ IsLocalization.surj m.primeCompl (e.symm j : R)
  have htm : Ideal.span (range fun j => algebraMap A R (t j).1) = maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) (hgen ▸ Submodule.span_le.2 fun x hx => ?_)
    · rintro _ ⟨j, rfl⟩
      show algebraMap A R (t j).1 ∈ maximalIdeal R
      rw [← ht j]
      exact Ideal.mul_mem_right _ _ (hgen ▸ Submodule.subset_span (e.symm j).2)
    · have h1 := ht (e ⟨x, hx⟩)
      rw [Equiv.symm_apply_apply] at h1
      refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units R (t (e ⟨x, hx⟩)).2)).1 ?_
      exact h1 ▸ Ideal.subset_span ⟨_, rfl⟩
  have htm' (j : Fin d) : (t j).1 ∈ m := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff R m, ← htm]
    exact Ideal.subset_span (mem_range_self j)
  -- Hamiltonian fields are determined by their values at the generators
  have hfield (a : A) (ha : ∀ j, P.bracket a (t j).1 ∈ m) (b : A) : P.bracket a b ∈ m := by
    obtain ⟨c, hcb⟩ := hc b
    set y := b - algebraMap ℂ A c with hy
    have hb : P.bracket a b = P.bracket a y := by
      have h0 : P.bracket a (algebraMap ℂ A c) = 0 := (P.field a).map_algebraMap c
      rw [hy, map_sub, h0, sub_zero]
    obtain ⟨s, hs, hsy⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl R
      (Ideal.span (range fun j => (t j).1)) y).1 (by
        rw [Ideal.map_span, ← range_comp]
        exact htm ▸ (IsLocalization.AtPrime.to_map_mem_maximal_iff R m _).2 hcb)
    obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun A |>.1 hsy
    have h1 : P.bracket a (s * y) ∈ m := by
      rw [← hg, map_sum]
      refine sum_mem fun j _ => ?_
      rw [smul_eq_mul, P.leibniz]
      exact add_mem (Ideal.mul_mem_left _ _ (htm' j)) (Ideal.mul_mem_left _ _ (ha j))
    rw [P.leibniz, Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ hcb)] at h1
    exact hb ▸ (‹m.IsMaximal›.isPrime.mem_or_mem h1).resolve_left hs
  -- the generators are independent modulo squares
  have hind (a : Fin d → A) (ha : ∑ j, a j * (t j).1 ∈ m ^ 2) (j : Fin d) : a j ∈ m := by
    let x (j : Fin d) : maximalIdeal R :=
      ⟨algebraMap A R (t j).1, htm ▸ Ideal.subset_span (mem_range_self j)⟩
    have hx : Submodule.span R (range x) = ⊤ := by
      refine Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype ?_
      rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype]
      exact htm
    have hb : LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ x) := by
      refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
      · rw [range_comp, CotangentSpace.span_image_eq_top_iff.2 hx]
      · rw [Fintype.card_fin, hd, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    have h1 := Fintype.linearIndependent_iff.1 hb (fun j => residue R (algebraMap A R (a j))) ?_ j
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R m _).1 ((residue_eq_zero_iff _).1 h1)
    · have h2 : (maximalIdeal R).toCotangent (∑ j, algebraMap A R (a j) • x j) = 0 := by
        rw [Ideal.toCotangent_eq_zero]
        have h3 := Ideal.mem_map_of_mem (algebraMap A R) ha
        rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal m R, map_sum] at h3
        simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, map_mul] using h3
      rw [map_sum] at h2
      exact h2
  let M : Matrix (Fin d) (Fin d) A := .of fun i j => P.bracket (t i).1 (t j).1
  have hM : M.det ∉ m := by
    intro h0
    let := Ideal.Quotient.field m
    have h1 : ((Ideal.Quotient.mk m).mapMatrix M).det = 0 := by
      rw [← RingHom.map_det]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h0
    obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h1
    choose a ha using fun j => Ideal.Quotient.mk_surjective (v j)
    refine hv (funext fun j => ?_)
    rw [← ha, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    refine hind a (h _ (sum_mem fun j _ => Ideal.mul_mem_left _ _ (htm' j))
      (hfield _ fun k => ?_)) j
    have h2 : ∑ j, a j * P.bracket (t j).1 (t k).1 ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (congrFun hvM k)
      rw [map_mul, ha]
      rfl
    rw [map_sum, LinearMap.sum_apply]
    refine (Submodule.sub_mem_iff_left _ h2).1 ?_
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [PoissonPlane.bracket_mul_left, add_sub_cancel_right]
    exact Ideal.mul_mem_left _ _ (htm' j)
  have hu : IsUnit ((algebraMap A R).mapMatrix M).det := by
    rw [← RingHom.map_det]
    exact IsLocalization.map_units R (⟨M.det, hM⟩ : m.primeCompl)
  let N := ((algebraMap A R).mapMatrix M)⁻¹
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have h1 := ringKrullDim_eq_of_derivations (fun j => algebraMap A R (t j).1) htm
    (fun i => ∑ j, (AddMonoidHom.mulLeft (N i j)).comp
      ((P.field (t j).1).localize m.primeCompl)) (fun i x y => ?_) fun i k => ?_
  · exact (isRegularLocalRing_iff R).2 h1.symm
  · simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.localize_mul]
    ring
  · have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) i) k
    rw [Matrix.one_apply, Matrix.mul_apply] at h2
    rw [← h2, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, Derivation.localize_algebraMap]
    rfl

/-- A variety with a nondegenerate bracket is smooth. -/
theorem smooth_of_isNondegenerateAt (h : ∀ (m : Ideal A) [m.IsMaximal], P.IsNondegenerateAt m) :
    Algebra.Smooth ℂ A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (eq_univ_of_forall fun p => ?_), inferInstance⟩
  obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  have := (h m).isRegularLocalRing
  exact Algebra.isOpen_smoothLocus.stableUnderGeneralization
    ((PrimeSpectrum.le_iff_specializes p ⟨m, hm.isPrime⟩).1 hpm)
    (Algebra.mem_smoothLocus_of_isRegularLocalRing ℂ ⟨m, hm.isPrime⟩)

end PoissonAlgebra
