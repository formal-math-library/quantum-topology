import Canon.AlgebraicGeometry.Variety.Zariski
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Algebraic.MvPolynomial

namespace Given_05fec826

namespace GivenExample

open AlgebraicGeometry CategoryTheory
def target : Prop :=
  IsVariety (k := ℂ) (Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span
        {(MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℂ)})))) ∧
    ¬ IsVariety (k := ℂ) (Spec.map (CommRingCat.ofHom (algebraMap ℂ (RatFunc ℂ))))

end GivenExample

namespace GivenExample

open AlgebraicGeometry CategoryTheory

theorem quasiCompact_Spec_map {R S : CommRingCat} (φ : R ⟶ S) : QuasiCompact (Spec.map φ) := by
  classical
  refine ⟨fun U hU hU' => ?_⟩
  obtain ⟨t, rfl⟩ := (PrimeSpectrum.isCompact_isOpen_iff (R := R)).mp ⟨hU', hU⟩
  refine ((PrimeSpectrum.isCompact_isOpen_iff (R := S)
    (s := (Spec.map φ) ⁻¹' (PrimeSpectrum.zeroLocus (t : Set R))ᶜ)).mpr
    ⟨t.image φ.hom, ?_⟩).1
  rw [Finset.coe_image, ← PrimeSpectrum.preimage_comap_zeroLocus]
  rfl

theorem mvPolynomial_finiteType (R : Type) [CommRing R] :
    Algebra.FiniteType R (MvPolynomial (Fin 3) R) := by
  classical
  exact ⟨⟨Finset.univ.image MvPolynomial.X, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact MvPolynomial.adjoin_range_X⟩⟩

theorem quotient_finiteType (R : Type) [CommRing R] (I : Ideal (MvPolynomial (Fin 3) R)) :
    Algebra.FiniteType R (MvPolynomial (Fin 3) R ⧸ I) :=
  @Algebra.FiniteType.of_surjective R (MvPolynomial (Fin 3) R) _ _ _ _ _ _
    (mvPolynomial_finiteType R) (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I)

theorem natDegree_X_mul_add_one {R : Type} [CommRing R] [Nontrivial R]
    (q : Polynomial R) (hq : q ≠ 0) :
    (Polynomial.X * q + 1).natDegree = q.natDegree + 1 := by
  rw [← Polynomial.C_1, Polynomial.natDegree_add_C, Polynomial.natDegree_X_mul hq]

theorem ratFunc_not_finiteType (K : Type) [Field K] : ¬ Algebra.FiniteType K (RatFunc K) := by
  rintro ⟨s, hs⟩
  have hnt : Nontrivial K := DivisionRing.toNontrivial
  have hnzd : NoZeroDivisors K := IsDomain.to_noZeroDivisors K
  obtain ⟨⟨q, hq⟩, hqs⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial K)) s
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have key : ∀ f : RatFunc K, ∃ (n : ℕ) (p : Polynomial K),
      algebraMap (Polynomial K) (RatFunc K) q ^ n * f = algebraMap (Polynomial K) (RatFunc K) p := by
    intro f
    have hf : f ∈ Algebra.adjoin K (s : Set (RatFunc K)) := hs ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨p, hp⟩ := hqs x hx
      exact ⟨1, p, by rw [pow_one, hp, Algebra.smul_def]⟩
    | algebraMap r =>
      exact ⟨0, Polynomial.C r, by rw [pow_zero, one_mul]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, p, hp⟩ := hx
      obtain ⟨m, p', hp'⟩ := hy
      exact ⟨n + m, q ^ m * p + q ^ n * p', by
        rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp']; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n, p, hp⟩ := hx
      obtain ⟨m, p', hp'⟩ := hy
      exact ⟨n + m, p * p', by rw [map_mul, ← hp, ← hp']; ring⟩
  have hd : (Polynomial.X * q + 1).natDegree = q.natDegree + 1 :=
    natDegree_X_mul_add_one q hq0
  have hd0 : Polynomial.X * q + 1 ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hd
    exact Nat.succ_ne_zero _ hd.symm
  have hXa : algebraMap (Polynomial K) (RatFunc K) (Polynomial.X * q + 1) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
    exact hd0
  obtain ⟨n, p, hp⟩ := key (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X * q + 1))⁻¹
  have h2 : q ^ n = p * (Polynomial.X * q + 1) := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_pow, ← hp, mul_assoc, inv_mul_cancel₀ hXa, mul_one]
  have hcop : IsCoprime (Polynomial.X * q + 1) (q ^ n) :=
    IsCoprime.pow_right ⟨1, -Polynomial.X, by ring⟩
  have hunit : IsUnit (Polynomial.X * q + 1) :=
    hcop.isUnit_of_dvd' dvd_rfl ⟨p, by rw [h2, mul_comm]⟩
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [hd] at h0
  exact Nat.succ_ne_zero _ h0

theorem solution : GivenExample.target := by
  refine ⟨?_, ?_⟩
  · exact
      { toIsSeparated := inferInstance
        toLocallyOfFiniteType := by
          rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
          exact RingHom.finiteType_algebraMap.mpr (quotient_finiteType ℂ _)
        toQuasiCompact := quasiCompact_Spec_map _ }
  · intro h
    have h2 := h.toLocallyOfFiniteType
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h2
    exact ratFunc_not_finiteType ℂ (RingHom.finiteType_algebraMap.mp h2)

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for `IsVariety`, read off its proof term
and written out; Lean checks it. -/
theorem example_IsVariety : type_of% (And.left (GivenExample.solution)) :=
  And.left (GivenExample.solution)

end Given_05fec826

universe u v

open Topology AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry.IsVariety

/-- The affine line `𝔸¹_k = Spec k[X]` is a variety over `k`. -/
theorem affineLine (k : Type u) [Field k] :
    IsVariety (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) := by
  have h : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact
    { toIsSeparated := inferInstance
      toLocallyOfFiniteType := h
      toQuasiCompact := inferInstance }

/-- `Spec ℝ → Spec ℚ` is not a variety: `ℝ` is not a finitely generated `ℚ`-algebra (a finitely
generated `ℚ`-algebra is countable). -/
theorem not_real_rat : ¬ IsVariety (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ))) := by
  intro h
  have h1 : (algebraMap ℚ ℝ).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h.toLocallyOfFiniteType
  obtain ⟨n, g, hg⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (RingHom.finiteType_algebraMap.mp h1)
  have : Countable (MvPolynomial (Fin n) ℚ) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have : Countable ℝ := hg.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-- `Spec A → Spec k` is a variety iff `A` is a finitely generated `k`-algebra. -/
theorem spec_iff (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    IsVariety (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔ Algebra.FiniteType k A := by
  rw [← RingHom.finiteType_algebraMap, ← CommRingCat.hom_ofHom (algebraMap k A),
    ← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact ⟨fun h ↦ h.toLocallyOfFiniteType, fun _ ↦ ⟨⟩⟩

/-- The empty scheme `Spec 0` is a variety over `k` (the module's convention). -/
theorem empty (k : Type u) [Field k] :
    IsEmpty (Spec (CommRingCat.of PUnit.{u + 1})) ∧
      IsVariety (Spec.map (CommRingCat.ofHom (algebraMap k PUnit.{u + 1}))) := by
  refine ⟨⟨fun x ↦ (PrimeSpectrum.isPrime x).ne_top (Subsingleton.elim _ _)⟩, ?_⟩
  exact (spec_iff k PUnit).mpr <|
    Algebra.FiniteType.of_surjective (Algebra.ofId k PUnit) fun _ ↦ ⟨0, rfl⟩

end AlgebraicGeometry.IsVariety

namespace Projectivization

variable (k : Type u) [Field k] (σ : Type v)

/-- The zero locus of a homogeneous polynomial is Zariski closed in `ℙ k (σ → k)`. -/
theorem isClosed_zeroLocus_zariskiTopology (p : MvPolynomial σ k) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    IsClosed[zariskiTopology k σ] {x : ℙ k (σ → k) | MvPolynomial.eval x.rep p = 0} := by
  let _ := zariskiTopology k σ
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, n, hp, rfl⟩

/-- Points of `ℙ k (σ → k)` are Zariski closed: `{x}` is cut out by the linear forms
`xᵢ Xⱼ - xⱼ Xᵢ`. -/
theorem isClosed_singleton_zariskiTopology (x : ℙ k (σ → k)) :
    IsClosed[zariskiTopology k σ] {x} := by
  let _ := zariskiTopology k σ
  have key : ({x} : Set (ℙ k (σ → k))) = ⋂ ij : σ × σ, {y : ℙ k (σ → k) |
      MvPolynomial.eval y.rep (MvPolynomial.C (x.rep ij.1) * MvPolynomial.X ij.2 -
        MvPolynomial.C (x.rep ij.2) * MvPolynomial.X ij.1) = 0} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, map_sub, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, sub_eq_zero, Prod.forall]
    constructor
    · rintro rfl i j
      exact mul_comm _ _
    · intro h
      obtain ⟨i, hi⟩ : ∃ i, x.rep i ≠ 0 := by
        by_contra! h0
        exact x.rep_nonzero (funext h0)
      have hy : (y.rep i / x.rep i) • x.rep = y.rep := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
        linear_combination -(h i j)
      have := (mk_eq_mk_iff' k y.rep x.rep y.rep_nonzero x.rep_nonzero).2 ⟨_, hy⟩
      simpa only [mk_rep] using this
  rw [key]
  exact isClosed_iInter fun ij ↦ isClosed_zeroLocus_zariskiTopology k σ _ 1
    ((MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _))

/-- A homogeneous polynomial of degree `n` scales by `c ^ n`. -/
private theorem eval_smul_of_isHomogeneous {k σ : Type*} [Field k] {p : MvPolynomial σ k}
    {n : ℕ} (hp : p.IsHomogeneous n) (c : k) (v : σ → k) :
    MvPolynomial.eval (c • v) p = c ^ n * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hp.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

/-- Over an infinite field no point of `ℙ¹` is Zariski open, so `zariskiTopology` is not the
discrete topology: a homogeneous `q` with `q(x) ≠ 0` vanishing off `x` would make `q · ℓ` vanish
on `k²`, for the linear form `ℓ` cutting out `x`. -/
theorem not_isOpen_singleton_zariskiTopology (k : Type u) [Field k] [Infinite k]
    (x : ℙ k (Fin 2 → k)) : ¬ IsOpen[zariskiTopology k (Fin 2)] {x} := by
  let _ := zariskiTopology k (Fin 2)
  intro hx
  have hb := TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter
    (t := zariskiTopology k (Fin 2)) rfl (by
      rintro _ ⟨p, m, hp, rfl⟩ _ ⟨q, n, hq, rfl⟩
      refine ⟨p * q, m + n, hp.mul hq, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, map_mul, ne_eq, mul_eq_zero, not_or])
  obtain ⟨V, hV, hxV, hVx⟩ := hb.exists_subset_of_mem_open (Set.mem_singleton x) hx
  obtain ⟨q, n, hq, hqx, hsub⟩ : ∃ (q : MvPolynomial (Fin 2) k) (n : ℕ), q.IsHomogeneous n ∧
      MvPolynomial.eval x.rep q ≠ 0 ∧
      ∀ y : ℙ k (Fin 2 → k), MvPolynomial.eval y.rep q ≠ 0 → y = x := by
    rcases hV with rfl | ⟨q, n, hq, rfl⟩
    · exact ⟨1, 0, MvPolynomial.isHomogeneous_one _ _,
        by simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true],
        fun y _ ↦ hVx (Set.mem_univ y)⟩
    · exact ⟨q, n, hq, hxV, fun y hy ↦ hVx hy⟩
  let ℓ : MvPolynomial (Fin 2) k := MvPolynomial.C (x.rep 1) * MvPolynomial.X 0 -
    MvPolynomial.C (x.rep 0) * MvPolynomial.X 1
  have hzero : q * ℓ = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    simp only [map_mul, map_zero]
    by_cases hv : v = 0
    · subst hv
      simp only [MvPolynomial.eval_zero, Fin.isValue, map_sub, map_mul,
        MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, mul_zero, sub_self, ℓ]
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k v hv
    by_cases hy : mk k v hv = x
    · rw [hy] at ha
      simp only [ℓ, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ← ha,
        Units.smul_def, Pi.smul_apply, smul_eq_mul]
      ring
    · have h0 : MvPolynomial.eval (mk k v hv).rep q = 0 := by
        by_contra h
        exact hy (hsub _ h)
      rw [← ha, Units.smul_def, eval_smul_of_isHomogeneous hq] at h0
      rw [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero n a.ne_zero), zero_mul]
  rcases mul_eq_zero.mp hzero with h | h
  · exact hqx (by rw [h, map_zero])
  · apply x.rep_nonzero
    funext i
    have h1 := congrArg (MvPolynomial.eval ![1, 0]) h
    have h2 := congrArg (MvPolynomial.eval ![0, 1]) h
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_sub, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, map_zero, zero_sub,
      neg_eq_zero, ℓ] at h1 h2
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, h2, Pi.zero_apply]
    · simp only [Fin.mk_one, Fin.isValue, h1, Pi.zero_apply]

/-- Over `ℂ` the Zariski topology is coarser than the Euclidean topology: the quotient topology
from `ℂ^σ ∖ {0}` is finer. -/
theorem coinduced_le_zariskiTopology (σ : Type) :
    TopologicalSpace.coinduced (fun v : {v : σ → ℂ // v ≠ 0} ↦ mk ℂ v.1 v.2) inferInstance ≤
      zariskiTopology ℂ σ := by
  unfold zariskiTopology
  refine le_generateFrom fun U ⟨p, n, hp, hU⟩ ↦ ?_
  subst hU
  rw [isOpen_coinduced]
  have : (fun v : {v : σ → ℂ // v ≠ 0} ↦ mk ℂ v.1 v.2) ⁻¹'
      {x | MvPolynomial.eval x.rep p ≠ 0} = {v | MvPolynomial.eval v.1 p ≠ 0} := by
    ext ⟨v, hv⟩
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← ha]
    rw [Units.smul_def, eval_smul_of_isHomogeneous hp]
    simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', a.ne_zero, false_and, false_or]
  rw [this]
  exact isOpen_ne_fun ((MvPolynomial.continuous_eval p).comp continuous_subtype_val)
    continuous_const

end Projectivization

/-- A morphism of varieties over `ℂ` is a morphism in `Over (Spec ℂ)`: complex conjugation
`Spec ℂ ⟶ Spec ℂ` is a morphism of schemes, but no morphism of `Spec ℂ` to itself over `Spec ℂ`
has it as underlying morphism. Catalogue: rt-def-morphism-algebraic-varieties. -/
theorem AlgebraicGeometry.ZariskiChecks.no_morphism_over_conj :
    ¬ ∃ φ : CategoryTheory.Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))) ⟶
        CategoryTheory.Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))),
      φ.left = Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) := by
  rintro ⟨φ, hφ⟩
  have hw := CategoryTheory.Over.w φ
  simp only [CategoryTheory.Over.mk_hom] at hw
  rw [hφ, ← Spec.map_comp] at hw
  have h := congrArg (fun g : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ ↦ g.hom Complex.I)
    (Spec.map_injective hw)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Complex.conj_I] at h
  norm_num [Complex.ext_iff] at h

/-- The dual numbers `Spec ℂ[ε]` form a variety over `ℂ` with a single point, and it has two
distinct endomorphisms over `Spec ℂ` (the identity, and the one through `ε ↦ 0`): a morphism of
varieties is not determined by its map of points. Catalogue: rt-def-morphism-algebraic-varieties. -/
theorem AlgebraicGeometry.ZariskiChecks.dualNumber_two_endomorphisms :
    IsVariety (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))) ∧
      Subsingleton (PrimeSpectrum (DualNumber ℂ)) ∧
      ∃ φ ψ : CategoryTheory.Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))
          ⟶ CategoryTheory.Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))),
        φ ≠ ψ := by
  have hft : Algebra.FiniteType ℂ (DualNumber ℂ) := by
    refine ⟨⟨{DualNumber.eps}, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    have hx : x = algebraMap ℂ (DualNumber ℂ) x.fst + x.snd • DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [hx]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
  refine ⟨(IsVariety.spec_iff ℂ (DualNumber ℂ)).mpr hft, ?_, ?_⟩
  · have key : ∀ p : PrimeSpectrum (DualNumber ℂ), p.asIdeal = Ideal.span {DualNumber.eps} := by
      intro p
      rcases DualNumber.ideal_trichotomy p.asIdeal with h | h | h
      · exfalso
        have h0 : (DualNumber.eps : DualNumber ℂ) * DualNumber.eps ∈ p.asIdeal := by
          rw [DualNumber.eps_mul_eps]
          exact p.asIdeal.zero_mem
        have h1 := p.isPrime.mem_or_mem h0
        rw [h, or_self, Ideal.mem_bot] at h1
        have h2 := congrArg TrivSqZeroExt.snd h1
        simp at h2
      · exact h
      · exact absurd h p.isPrime.ne_top
    exact ⟨fun p q ↦ PrimeSpectrum.ext ((key p).trans (key q).symm)⟩
  · let e : DualNumber ℂ →+* DualNumber ℂ :=
      (algebraMap ℂ (DualNumber ℂ)).comp (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    refine ⟨CategoryTheory.CategoryStruct.id _,
      CategoryTheory.Over.homMk (Spec.map (CommRingCat.ofHom e)) ?_, ?_⟩
    · simp only [CategoryTheory.Over.mk_hom]
      rw [← Spec.map_comp]
      congr 1
    · intro h
      have h1 := congrArg CategoryTheory.CommaMorphism.left h
      simp only [CategoryTheory.Over.id_left, CategoryTheory.Over.homMk_left] at h1
      have h3 : Spec.map (CategoryTheory.CategoryStruct.id (CommRingCat.of (DualNumber ℂ))) =
          Spec.map (CommRingCat.ofHom e) := by
        rw [Spec.map_id]
        exact h1
      have h2 := congrArg (fun g ↦ (g.hom DualNumber.eps).snd) (Spec.map_injective h3)
      simp [e] at h2

/-- The affine line `𝔸¹_k ⟶ Spec k` is a variety and its map of spaces is closed (the target is
one point), yet it is not proper: it is not universally closed, since a universally closed affine
morphism is integral and `X` is transcendental over `k`. Catalogue: rt-def-proper-morphism-2. -/
theorem AlgebraicGeometry.ZariskiChecks.affineLine_isClosedMap_not_isProper (k : Type u)
    [Field k] :
    IsVariety (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) ∧
      IsClosedMap (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) ∧
      ¬ IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) := by
  refine ⟨IsVariety.affineLine k, ?_, ?_⟩
  · have hs : Subsingleton (Spec (CommRingCat.of k)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have hc : ∀ t : Set (Spec (CommRingCat.of k)), IsClosed t := by
      intro t
      obtain h | ⟨y, hy⟩ := t.eq_empty_or_nonempty
      · rw [h]
        exact isClosed_empty
      · have ht : t = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim y z ▸ hy
        rw [ht]
        exact isClosed_univ
    exact fun s _ ↦ hc _
  · intro h
    have hi : IsIntegralHom
        (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) :=
      IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
    rw [IsIntegralHom.SpecMap_iff] at hi
    have hX : _root_.IsIntegral k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) :=
      hi (MvPolynomial.X 0)
    exact MvPolynomial.transcendental_X k (0 : Fin 1) hX.isAlgebraic

/-- The map of spaces underlying `𝔸¹_k ⟶ Spec k` is a proper map (`IsProperMap`: continuous,
closed, with compact fibres), yet the morphism is not proper in the sense of algebraic geometry.
Catalogue: rt-def-proper-morphism-2. -/
theorem AlgebraicGeometry.ZariskiChecks.affineLine_isProperMap_not_isProper (k : Type u)
    [Field k] :
    IsProperMap (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) ∧
      ¬ IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) := by
  obtain ⟨-, hcl, hnp⟩ := AlgebraicGeometry.ZariskiChecks.affineLine_isClosedMap_not_isProper k
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨Scheme.Hom.continuous _, hcl, ?_⟩,
    hnp⟩
  intro y
  have hs : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hc : CompactSpace (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))) :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (MvPolynomial (Fin 1) k)))
  have hy : ({y} : Set (Spec (CommRingCat.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x y
  rw [hy, Set.preimage_univ]
  exact isCompact_univ
