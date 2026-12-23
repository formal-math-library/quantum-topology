/-
Dense products of one-parameter subgroups in a connected affine algebraic group.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.OrderedWords
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation
import Canon.Lemmas.RingTheory.OpenOrbit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Dense products of subgroups

A linear form on the functions of `G = Spec H` is supported on a set of points when it kills
every function vanishing there; convolution of supported forms is supported on the product set.
For a connected group in characteristic zero, a product of sets of points, one for each member of
an ordered spanning family of the Lie algebra and each supporting the powers of its member,
supports every distribution at the unit, so it is dense; being an image of a variety, it then
contains a nonempty basic open set and meets each of its translates.

## Main results

* `HopfAlgebra.isDomain_of_connectedSpace`: a connected group has a domain of functions.
* `HopfAlgebra.eq_zero_of_forall_mem_pointProd`: density.
* `HopfAlgebra.exists_mul_mem_pointProd`: a dense image meets each of its translates.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The linear forms supported on a set of points: those killing every function that vanishes at
all points of the set. -/
def pointSpan (M : Set (H →ₐ[k] k)) : Submodule k (WithConv (H →ₗ[k] k)) where
  carrier := {φ | ∀ f, (∀ g ∈ M, g f = 0) → φ.ofConv f = 0}
  zero_mem' f _ := rfl
  add_mem' ha hb f hf := by simp [ha f hf, hb f hf]
  smul_mem' c φ hφ f hf := by simp [hφ f hf]

/-- The product of two sets of points. -/
def pointMul (M N : Set (H →ₐ[k] k)) : Set (H →ₐ[k] k) :=
  Set.image2 (fun g h => (toConv g * toConv h).ofConv) M N

/-- The product of a list of sets of points. -/
def pointProd : List (Set (H →ₐ[k] k)) → Set (H →ₐ[k] k)
  | [] => {Bialgebra.counitAlgHom k H}
  | M :: l => pointMul M (pointProd l)

/-- The counit is supported on the empty product. -/
theorem one_mem_pointSpan_nil :
    (1 : WithConv (H →ₗ[k] k)) ∈ pointSpan (pointProd ([] : List (Set (H →ₐ[k] k)))) := by
  intro f hf
  have := hf _ rfl
  simpa [LinearMap.convOne_def] using this

/-- A product of supported forms is supported on the product. -/
theorem mul_mem_pointSpan {M N : Set (H →ₐ[k] k)} {φ ψ : WithConv (H →ₗ[k] k)}
    (hφ : φ ∈ pointSpan M) (hψ : ψ ∈ pointSpan N) : φ * ψ ∈ pointSpan (pointMul M N) := by
  intro f hf
  rw [← apply_formTranslate]
  refine hφ _ fun g hg => ?_
  have h : g (formTranslate k H ψ f) = ψ.ofConv (leftShift g f) := by
    rw [apply_leftShift_linear, ← apply_formTranslate, ofConv_toConv, AlgHom.toLinearMap_apply]
  rw [h]
  refine hψ _ fun n hn => ?_
  rw [apply_leftShift]
  exact hf _ (Set.mem_image2_of_mem hg hn)

/-- On a set of points containing the unit and closed under products, the supported forms are
closed under products, so they contain the powers of their members. -/
theorem pow_mem_pointSpan {M : Set (H →ₐ[k] k)} (h1 : Bialgebra.counitAlgHom k H ∈ M)
    (hmul : pointMul M M ⊆ M) {φ : WithConv (H →ₗ[k] k)} (hφ : φ ∈ pointSpan M) :
    ∀ n : ℕ, φ ^ n ∈ pointSpan M
  | 0 => fun f hf => by simpa [LinearMap.convOne_def] using hf _ h1
  | n + 1 => fun f hf => by
    rw [pow_succ]
    exact mul_mem_pointSpan (pow_mem_pointSpan h1 hmul hφ n) hφ f fun g hg => hf g (hmul hg)

/-- The powers of a point derivation are supported on its exponential curve. -/
theorem pow_mem_pointSpan_expPoint [CharZero k] (ξ : PointDerivation k H)
    (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) (n : ℕ) :
    toConv (PointDerivation.toForm k H ξ) ^ n ∈ pointSpan (Set.range (expPoint ξ hξ)) := by
  intro f hf
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have h0 : expCurve ξ hξ f = 0 := Polynomial.funext fun s => by
    rw [← expPoint_apply, Polynomial.eval_zero]
    exact hf _ ⟨s, rfl⟩
  have h := coeff_expCurve ξ hξ f n
  rw [h0, Polynomial.coeff_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero))

/-- An ordered word in a family is supported on the ordered product of the supports of the
powers of its letters. -/
theorem word_mem_pointSpan {L : Type*} [AddCommGroup L] [Module k L] {ι : Type*} [LinearOrder ι]
    (φ : L →ₗ[k] WithConv (H →ₗ[k] k)) (v : ι → L) (M : ι → Set (H →ₐ[k] k))
    (hM : ∀ i n, φ (v i) ^ n ∈ pointSpan (M i)) :
    ∀ l : List ι, l.Pairwise (· < ·) → ∀ w : List ι, w.Pairwise (· ≤ ·) → (∀ j ∈ w, j ∈ l) →
      (w.map fun i => φ (v i)).prod ∈ pointSpan (pointProd (l.map M))
  | [], _, w, _, hw => by
    rw [List.eq_nil_iff_forall_not_mem.2 fun j hj => List.not_mem_nil (hw j hj)]
    exact one_mem_pointSpan_nil
  | i :: l, hl, w, hsorted, hw => by
    rw [List.pairwise_cons] at hl
    have hsplit : ∃ n w', w = List.replicate n i ++ w' ∧ i ∉ w' := by
      clear hM
      induction w with
      | nil => exact ⟨0, [], rfl, List.not_mem_nil⟩
      | cons a w ih =>
        rw [List.pairwise_cons] at hsorted
        rcases List.mem_cons.1 (hw a List.mem_cons_self) with rfl | ha
        · obtain ⟨n, w', rfl, hw'⟩ := ih hsorted.2 fun j hj => hw j (List.mem_cons_of_mem _ hj)
          exact ⟨n + 1, w', rfl, hw'⟩
        · refine ⟨0, a :: w, rfl, fun hi => ?_⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact lt_irrefl _ (hl.1 i ha)
          · exact absurd (hl.1 a ha) (not_lt.2 (hsorted.1 i hi))
    obtain ⟨n, w', rfl, hw'⟩ := hsplit
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, List.map_cons,
      pointProd]
    refine mul_mem_pointSpan (hM i n) (word_mem_pointSpan φ v M hM l hl.2 w'
      (List.pairwise_append.1 hsorted).2.1 fun j hj => ?_)
    exact (List.mem_cons.1 (hw j (List.mem_append_right _ hj))).resolve_left
      fun e => hw' (e ▸ hj)

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Density.** A function vanishing on an ordered product of sets of points supporting the
powers of the members of a spanning family of the Lie algebra is zero. -/
theorem eq_zero_of_forall_mem_pointProd {ι : Type*} [LinearOrder ι]
    (v : ι → PointDerivation k H) (hv : Submodule.span k (Set.range v) = ⊤)
    (M : ι → Set (H →ₐ[k] k))
    (hM : ∀ i n, toConv (PointDerivation.toForm k H (v i)) ^ n ∈ pointSpan (M i))
    (l : List ι) (hl : l.Pairwise (· < ·)) (hall : ∀ i, i ∈ l) {f : H}
    (hf : ∀ g ∈ pointProd (l.map M), g f = 0) : f = 0 := by
  refine eq_zero_of_forall_distribution_eq_zero (k := k) fun u => ?_
  let φ : PointDerivation k H →ₗ[k] WithConv (H →ₗ[k] k) :=
    (PointDerivation.toConvLieHom k H).toLinearMap
  have hφ : ∀ x y, φ x * φ y - φ y * φ x = φ ⁅x, y⁆ := fun x y =>
    (LieHom.map_lie (PointDerivation.toConvLieHom k H) x y).symm
  let S : Submodule k (WithConv (H →ₗ[k] k)) := LieAlgebra.orderedSpan φ v
  have hS1 : ∀ w, LieAlgebra.word φ v w ∈ S := LieAlgebra.word_mem_orderedSpan hφ hv
  have hmul : ∀ x, ∀ a ∈ S, φ x * a ∈ S := fun x a ha => LieAlgebra.map_mul_mem _
    (T := LieAlgebra.word φ v '' {w | w.Pairwise (· ≤ ·)}) (by
      rintro _ ⟨w, -, rfl⟩
      exact LieAlgebra.map_mul_word_mem hv (fun i => hS1 _) x) ha
  have key : ∀ a ∈ S, distribution k H u * a ∈ S := by
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
    | hr r =>
      intro a ha
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem r ha
    | hι ξ =>
      intro a ha
      rw [distribution_ι]
      simpa [φ, PointDerivation.toConvLieHom_apply] using hmul ξ a ha
    | hmul x y hx hy => intro a ha; rw [map_mul, mul_assoc]; exact hx _ (hy a ha)
    | hadd x y hx hy => intro a ha; rw [map_add, add_mul]; exact add_mem (hx a ha) (hy a ha)
  have hmem := key 1 (hS1 [])
  rw [mul_one] at hmem
  have hle : S ≤ pointSpan (pointProd (l.map M)) := Submodule.span_le.2 (by
    rintro _ ⟨w, hw, rfl⟩
    exact word_mem_pointSpan φ v M (fun i n => by
      simpa [φ, PointDerivation.toConvLieHom_apply] using hM i n) l hl w hw fun j _ => hall j)
  exact hle hmem f hf

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A nonzero function on a reduced group is nonzero at some point. -/
theorem exists_point_ne_zero [IsReduced H] {f : H} (hf : f ≠ 0) :
    ∃ g : H →ₐ[k] k, g f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (OpenOrbit.eq_zero_of_forall_point f h)

/-- A connected affine algebraic group in characteristic zero has a domain of functions. -/
theorem isDomain_of_connectedSpace (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] :
    IsDomain H := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  refine @NoZeroDivisors.to_isDomain H _ _ ⟨fun {a f} haf => or_iff_not_imp_left.2 fun ha => ?_⟩
  obtain ⟨g, hg⟩ := exists_point_ne_zero (k := k) ha
  have hjet : leftShift g f = 0 := eq_zero_of_forall_distribution_eq_zero fun u => by
    rw [apply_leftShift_linear, ← apply_formTranslate, ofConv_toConv]
    have h0 := congrArg g (mul_formTranslate_distribution_eq_zero u f haf)
    rw [map_mul, map_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left hg
  calc f = leftShift (pointInv g) (leftShift g f) := by
        rw [← AlgHom.comp_apply, leftShift_comp_leftShift, toConv_pointInv, mul_inv_cancel,
          leftShift_one, AlgHom.id_apply]
    _ = 0 := by rw [hjet, map_zero]

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The product of two images of varieties is the image of their product. -/
theorem pointMul_range {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : H →ₐ[k] R) (ψ : H →ₐ[k] S) :
    pointMul (Set.range fun h : R →ₐ[k] k => h.comp φ)
        (Set.range fun h : S →ₐ[k] k => h.comp ψ) =
      Set.range fun h : R ⊗[k] S →ₐ[k] k =>
        h.comp ((Algebra.TensorProduct.map φ ψ).comp (Bialgebra.comulAlgHom k H)) := by
  have key : ∀ h : R ⊗[k] S →ₐ[k] k,
      h.comp ((Algebra.TensorProduct.map φ ψ).comp (Bialgebra.comulAlgHom k H)) =
        (toConv ((h.comp Algebra.TensorProduct.includeLeft).comp φ) *
          toConv ((h.comp Algebra.TensorProduct.includeRight).comp ψ)).ofConv := by
    intro h
    refine AlgHom.ext fun f => ?_
    rw [AlgHom.convMul_apply]
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  ext g
  constructor
  · rintro ⟨_, ⟨h₁, rfl⟩, _, ⟨h₂, rfl⟩, rfl⟩
    refine ⟨Algebra.TensorProduct.productMap h₁ h₂, ?_⟩
    simp only [key]
    rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨h.comp Algebra.TensorProduct.includeLeft, rfl⟩, _,
      ⟨h.comp Algebra.TensorProduct.includeRight, rfl⟩, (key h).symm⟩

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A product of images of varieties is the image of a variety. -/
theorem exists_pointProd_eq_range {ι : Type*} (M : ι → Set (H →ₐ[k] k))
    (hM : ∀ i, ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : H →ₐ[k] R),
      Algebra.FiniteType k R ∧ M i = Set.range fun h : R →ₐ[k] k => h.comp φ) :
    ∀ l : List ι, ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : H →ₐ[k] R),
      Algebra.FiniteType k R ∧ pointProd (l.map M) = Set.range fun h : R →ₐ[k] k => h.comp φ
  | [] => by
    refine ⟨k, _, _, Bialgebra.counitAlgHom k H, inferInstance, Set.ext fun g => ⟨?_, ?_⟩⟩
    · rintro rfl
      exact ⟨AlgHom.id k k, AlgHom.id_comp _⟩
    · rintro ⟨h, rfl⟩
      obtain rfl : h = AlgHom.id k k := Subsingleton.elim _ _
      exact AlgHom.id_comp _
  | i :: l => by
    obtain ⟨R, _, _, φ, hR, hMi⟩ := hM i
    obtain ⟨S, _, _, ψ, hS, hl⟩ := exists_pointProd_eq_range M hM l
    refine ⟨R ⊗[k] S, inferInstance, inferInstance,
      (Algebra.TensorProduct.map φ ψ).comp (Bialgebra.comulAlgHom k H),
      Algebra.FiniteType.trans (S := R) hR inferInstance, ?_⟩
    rw [List.map_cons, pointProd, hMi, hl, pointMul_range]

/-- A dense image of a variety meets each of its translates. -/
theorem exists_mul_mem_of_dense {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (φ : H →ₐ[k] R) (hdense : ∀ f, (∀ h : R →ₐ[k] k, h (φ f) = 0) → f = 0) (z : H →ₐ[k] k) :
    ∃ h₁ h₂ : R →ₐ[k] k, toConv z * toConv (h₁.comp φ) = toConv (h₂.comp φ) := by
  have := isDomain_of_connectedSpace k H
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun f hf =>
    hdense f fun h => by rw [hf, map_zero]
  have hker : RingHom.ker (φ : H →+* R) ≤ ⊥ := fun f hf => by
    rw [Ideal.mem_bot]; exact hinj (by rw [map_zero]; exact hf)
  obtain ⟨P, hP, -, hcomap⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes (φ : H →+* R) (I := ⊥)
    ⊥ (by
      rw [Ideal.comap_bot_of_injective (φ : H →+* R) hinj, Ideal.minimalPrimes_eq_subsingleton_self]
      exact rfl)
  let φ' : H →ₐ[k] R ⧸ P := (Ideal.Quotient.mkₐ k P).comp φ
  have : Algebra.FiniteType k (R ⧸ P) :=
    .of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  obtain ⟨c, hc, hrange⟩ := OpenOrbit.exists_basicOpen_subset_range_comap φ'
  have hker' : RingHom.ker φ' = ⊥ := by
    refine le_bot_iff.1 fun f hf => ?_
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (RingHom.mem_ker.1 hf)
  have hc0 : c ≠ 0 := fun h => hc (by rw [h, map_zero])
  have hmem : ∀ g : H →ₐ[k] k, g c ≠ 0 → ∃ h : R →ₐ[k] k, g = h.comp φ := fun g hg => by
    obtain ⟨h, hh⟩ := OpenOrbit.exists_eq_comp_of_mem_range_comap φ' g
      (hrange _ (hker'.symm ▸ bot_le) hg)
    exact ⟨h.comp (Ideal.Quotient.mkₐ k P), hh.trans (AlgHom.comp_assoc _ _ _).symm⟩
  have hback : ∀ g : H →ₐ[k] k, ∀ f, leftShift (pointInv g) (leftShift g f) = f := fun g f => by
    rw [← AlgHom.comp_apply, leftShift_comp_leftShift, toConv_pointInv, mul_inv_cancel,
      leftShift_one, AlgHom.id_apply]
  have hz : leftShift z c ≠ 0 := fun h => hc0 (by rw [← hback z c, h, map_zero])
  have : IsReduced H := inferInstance
  obtain ⟨a, ha⟩ := exists_point_ne_zero (k := k) (mul_ne_zero hc0 hz)
  rw [map_mul] at ha
  obtain ⟨h₁, rfl⟩ := hmem a (left_ne_zero_of_mul ha)
  obtain ⟨h₂, hh₂⟩ := hmem (toConv z * toConv (h₁.comp φ)).ofConv (by
    rw [← apply_leftShift]
    exact right_ne_zero_of_mul ha)
  exact ⟨h₁, h₂, congrArg toConv hh₂⟩

/-- An ordered product of images of varieties supporting the powers of a spanning family of the
Lie algebra meets each of its translates. -/
theorem exists_mul_mem_pointProd {ι : Type*} [LinearOrder ι] (v : ι → PointDerivation k H)
    (hv : Submodule.span k (Set.range v) = ⊤) (M : ι → Set (H →ₐ[k] k))
    (hM : ∀ i n, toConv (PointDerivation.toForm k H (v i)) ^ n ∈ pointSpan (M i))
    (hR : ∀ i, ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : H →ₐ[k] R),
      Algebra.FiniteType k R ∧ M i = Set.range fun h : R →ₐ[k] k => h.comp φ)
    (l : List ι) (hl : l.Pairwise (· < ·)) (hall : ∀ i, i ∈ l) (z : H →ₐ[k] k) :
    ∃ a ∈ pointProd (l.map M), ∃ b ∈ pointProd (l.map M), toConv z * toConv a = toConv b := by
  obtain ⟨R, _, _, φ, hfin, hP⟩ := exists_pointProd_eq_range M hR l
  obtain ⟨h₁, h₂, h⟩ := exists_mul_mem_of_dense φ (fun f hf =>
    eq_zero_of_forall_mem_pointProd v hv M hM l hl hall (by
      rw [hP]; rintro _ ⟨h, rfl⟩; exact hf h)) z
  exact ⟨_, hP ▸ ⟨h₁, rfl⟩, _, hP ▸ ⟨h₂, rfl⟩, h⟩

end HopfAlgebra
