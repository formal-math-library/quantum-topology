/-
Lefschetz numbers and Euler characteristics of complexes over a preadditive category, with
respect to a trace.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Data.Int.Interval

/-!
# Lefschetz numbers and Euler characteristics with respect to a trace

Let `C` be a preadditive category and `τ` a trace on `C` with values in an abelian group `A`:
a family of additive maps `τ X : (X ⟶ X) →+ A` with `τ X (f ≫ g) = τ Y (g ≫ f)` for all
`f : X ⟶ Y` and `g : Y ⟶ X`.  This file proves that the Lefschetz number of an endomorphism of
a complex of finite length depends only on its homotopy class, and that homotopy equivalent
complexes of finite length have the same Euler characteristic (Bar-Natan, *Khovanov's homology
for tangles and cobordisms*, Proposition 10.4), and that a trace extends to formal direct sums
(Exercise 10.2 there).

The trace is given by the family `τ` and the trace relation is a hypothesis `hτ` of the
statements that need it, so that the file rests on Mathlib alone.

## Main definitions and statements

* `BarNatan.lefschetzNumber τ F`: the alternating sum of the traces of the components of an
  endomorphism `F` of a cochain complex.
* `BarNatan.traceEulerChar τ K`: the Lefschetz number of the identity of `K`.
* `BarNatan.lefschetzNumber_eq_of_homotopy`: homotopic endomorphisms of a complex of finite
  length have the same Lefschetz number.
* `BarNatan.traceEulerChar_eq_of_homotopyEquiv`: homotopy equivalent complexes of finite length
  have the same Euler characteristic.
* `BarNatan.matTraceHom`, `BarNatan.matTraceHom_comm`: the extension of a trace to formal
  direct sums, the sum of the traces of the diagonal entries of a matrix, is a trace.
-/

open CategoryTheory

namespace BarNatan

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddCommGroup A]

/-- The **Lefschetz number** of an endomorphism `F` of a cochain complex `K` with respect to a
family `τ` of additive maps on the endomorphisms of the objects: the sum over all degrees `r`
of `(-1)^r` times `τ` of the component of `F` in degree `r`.  The sum is a finite sum as soon
as the complex has finite length, and it is `0` by convention if infinitely many terms are not
zero. -/
noncomputable def lefschetzNumber (τ : ∀ X : C, (X ⟶ X) →+ A) {K : CochainComplex C ℤ}
    (F : K ⟶ K) : A :=
  ∑ᶠ r : ℤ, r.negOnePow • τ (K.X r) (F.f r)

/-- The **Euler characteristic** of a cochain complex `K` with respect to a family `τ` of
additive maps on the endomorphisms of the objects: the Lefschetz number of the identity, that
is the alternating sum of the dimensions `τ (𝟙 (K.X r))` of the chain objects. -/
noncomputable def traceEulerChar (τ : ∀ X : C, (X ⟶ X) →+ A) (K : CochainComplex C ℤ) : A :=
  lefschetzNumber τ (𝟙 K)

/-- An additive map on the endomorphisms of a zero object vanishes. -/
theorem trace_eq_zero_of_isZero (τ : ∀ X : C, (X ⟶ X) →+ A) {X : C} (hX : Limits.IsZero X)
    (f : X ⟶ X) : τ X f = 0 := by
  rw [hX.eq_of_src f 0, map_zero]

/-- The terms of the Lefschetz number of an endomorphism of a complex whose chain objects
vanish outside the degrees from `a` to `b` vanish outside these degrees. -/
theorem support_lefschetz_subset (τ : ∀ X : C, (X ⟶ X) →+ A) {K : CochainComplex C ℤ} {a b : ℤ}
    (hK : ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i)) (f : ∀ r : ℤ, K.X r ⟶ K.X r) :
    (Function.support fun r : ℤ => r.negOnePow • τ (K.X r) (f r)) ⊆ (Finset.Icc a b : Set ℤ) := by
  intro r hr
  by_contra h
  refine hr ?_
  have hz : Limits.IsZero (K.X r) := hK r (by
    rw [Finset.coe_Icc, Set.mem_Icc] at h
    omega)
  change r.negOnePow • τ (K.X r) (f r) = 0
  rw [trace_eq_zero_of_isZero τ hz, smul_zero]

/-- The Lefschetz number of an endomorphism of a complex whose chain objects vanish outside the
degrees from `a` to `b` is the alternating sum over these degrees. -/
theorem lefschetzNumber_eq_sum (τ : ∀ X : C, (X ⟶ X) →+ A) {K : CochainComplex C ℤ} {a b : ℤ}
    (hK : ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i)) (F : K ⟶ K) :
    lefschetzNumber τ F = ∑ r ∈ Finset.Icc a b, r.negOnePow • τ (K.X r) (F.f r) :=
  finsum_eq_sum_of_support_subset _ (support_lefschetz_subset τ hK fun r => F.f r)

/-- The Euler characteristic of a complex whose chain objects vanish outside the degrees from
`a` to `b` is the alternating sum of the traces of the identities of its chain objects in these
degrees. -/
theorem traceEulerChar_eq_sum (τ : ∀ X : C, (X ⟶ X) →+ A) {K : CochainComplex C ℤ} {a b : ℤ}
    (hK : ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i)) :
    traceEulerChar τ K = ∑ r ∈ Finset.Icc a b, r.negOnePow • τ (K.X r) (𝟙 (K.X r)) :=
  lefschetzNumber_eq_sum τ hK (𝟙 K)

/-- The Lefschetz number is additive in the endomorphism, for a complex of finite length. -/
theorem lefschetzNumber_add (τ : ∀ X : C, (X ⟶ X) →+ A) {K : CochainComplex C ℤ}
    (hK : ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i)) (F G : K ⟶ K) :
    lefschetzNumber τ (F + G) = lefschetzNumber τ F + lefschetzNumber τ G := by
  obtain ⟨a, b, hK⟩ := hK
  rw [lefschetzNumber_eq_sum τ hK, lefschetzNumber_eq_sum τ hK, lefschetzNumber_eq_sum τ hK,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [HomologicalComplex.add_f_apply, map_add, smul_add]

/-- **The trace relation for Lefschetz numbers.**  For chain maps `F : K ⟶ L` and `G : L ⟶ K`
the Lefschetz numbers of `F ≫ G` and of `G ≫ F` with respect to a trace agree. -/
theorem lefschetzNumber_comp_comm (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    {K L : CochainComplex C ℤ} (F : K ⟶ L) (G : L ⟶ K) :
    lefschetzNumber τ (F ≫ G) = lefschetzNumber τ (G ≫ F) := by
  unfold lefschetzNumber
  refine finsum_congr fun r => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hτ]

/-- **Lefschetz numbers are homotopy invariant** (Bar-Natan, Proposition 10.4 (1)).  Homotopic
endomorphisms of a complex of finite length have the same Lefschetz number with respect to a
trace. -/
theorem lefschetzNumber_eq_of_homotopy (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    {K : CochainComplex C ℤ}
    (hK : ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i)) {F G : K ⟶ K}
    (h : Homotopy F G) : lefschetzNumber τ F = lefschetzNumber τ G := by
  obtain ⟨a, b, hK⟩ := hK
  -- the terms `u r = (-1)^r τ (h^r d^{r-1})`
  set u : ℤ → A := fun r => r.negOnePow • τ (K.X r) (prevD r h.hom) with hu
  have hfin : (Function.support u).Finite :=
    (Finset.finite_toSet _).subset (support_lefschetz_subset τ hK fun r => prevD r h.hom)
  have hfin' : (Function.support fun r : ℤ => u (r + 1)).Finite :=
    hfin.preimage (Set.injOn_of_injective (add_left_injective (1 : ℤ)))
  have key : ∀ r : ℤ, r.negOnePow • τ (K.X r) (F.f r) =
      (u r - u (r + 1)) + r.negOnePow • τ (K.X r) (G.f r) := by
    intro r
    have h1 : τ (K.X r) (dNext r h.hom) = τ (K.X (r + 1)) (prevD (r + 1) h.hom) := by
      rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
        prevD_eq h.hom (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl), hτ]
    rw [h.comm r, map_add, map_add, h1, smul_add, smul_add, hu]
    simp only [Int.negOnePow_succ, Units.neg_smul]
    abel
  have hG : (Function.support fun r : ℤ => r.negOnePow • τ (K.X r) (G.f r)).Finite :=
    (Finset.finite_toSet _).subset (support_lefschetz_subset τ hK fun r => G.f r)
  have hsub : (Function.support fun r : ℤ => u r - u (r + 1)).Finite :=
    (hfin.union hfin').subset (Function.support_sub _ _)
  have hshift : ∑ᶠ r : ℤ, u (r + 1) = ∑ᶠ r : ℤ, u r :=
    finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := u)
  unfold lefschetzNumber
  rw [finsum_congr key, finsum_add_distrib hsub hG, finsum_sub_distrib hfin hfin', hshift,
    sub_self, zero_add]

/-- **Euler characteristics are homotopy invariant** (Bar-Natan, Proposition 10.4 (2)).
Homotopy equivalent complexes of finite length have the same Euler characteristic with respect
to a trace. -/
theorem traceEulerChar_eq_of_homotopyEquiv (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    {K L : CochainComplex C ℤ}
    (hK : ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i))
    (hL : ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (L.X i)) (e : HomotopyEquiv K L) :
    traceEulerChar τ K = traceEulerChar τ L := by
  unfold traceEulerChar
  rw [← lefschetzNumber_eq_of_homotopy τ hτ hK e.homotopyHomInvId,
    lefschetzNumber_comp_comm τ hτ, lefschetzNumber_eq_of_homotopy τ hτ hL e.homotopyInvHomId]

/-- A complex of finite length that is homotopy equivalent to the zero complex has Euler
characteristic zero with respect to every trace. -/
theorem traceEulerChar_eq_zero_of_homotopy (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    {K : CochainComplex C ℤ}
    (hK : ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i))
    (h : Homotopy (𝟙 K) 0) : traceEulerChar τ K = 0 := by
  unfold traceEulerChar
  rw [lefschetzNumber_eq_of_homotopy τ hτ hK h]
  unfold lefschetzNumber
  refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
  rw [HomologicalComplex.zero_f, map_zero, smul_zero]

section Single

variable [Limits.HasZeroObject C]

/-- The Euler characteristic of an object `X` placed in the single degree `n` is `(-1)^n` times
the trace of the identity of `X`. -/
theorem traceEulerChar_single (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) (X : C) (n : ℤ) :
    traceEulerChar τ ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X) =
      n.negOnePow • τ X (𝟙 X) := by
  have hK : ∀ i : ℤ, i < n ∨ n < i →
      Limits.IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X).X i) :=
    fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n X i (by omega)
  rw [traceEulerChar_eq_sum τ hK, Finset.Icc_self, Finset.sum_singleton]
  congr 1
  have e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n X
  rw [← e.hom_inv_id, hτ e.hom e.inv, e.inv_hom_id]

end Single

/-- The **extension of a trace to formal direct sums**: the sum of the traces of the diagonal
entries of a matrix of morphisms (Bar-Natan, Exercise 10.2). -/
def matTraceHom (τ : ∀ X : C, (X ⟶ X) →+ A) (M : Mat_ C) : (M ⟶ M) →+ A where
  toFun f := ∑ i, τ (M.X i) (f i i)
  map_zero' := Finset.sum_eq_zero fun i _ => (τ (M.X i)).map_zero
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (τ (M.X i)).map_add (f i i) (g i i)

/-- The extension of a trace to formal direct sums is the sum of the traces of the diagonal
entries. -/
theorem matTraceHom_apply (τ : ∀ X : C, (X ⟶ X) →+ A) (M : Mat_ C) (f : M ⟶ M) :
    matTraceHom τ M f = ∑ i, τ (M.X i) (f i i) :=
  rfl

/-- **The extension of a trace to formal direct sums is a trace** (Bar-Natan, Exercise 10.2). -/
theorem matTraceHom_comm (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {M N : Mat_ C}
    (f : M ⟶ N) (g : N ⟶ M) : matTraceHom τ M (f ≫ g) = matTraceHom τ N (g ≫ f) := by
  change ∑ i, τ (M.X i) (∑ j, f i j ≫ g j i) = ∑ j, τ (N.X j) (∑ i, g j i ≫ f i j)
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hτ _ _

/-- The extended trace of the identity of a formal direct sum is the sum of the traces of the
identities of its summands: the dimension of a formal direct sum is the sum of the dimensions of
its summands. -/
theorem matTraceHom_id (τ : ∀ X : C, (X ⟶ X) →+ A) (M : Mat_ C) :
    matTraceHom τ M (𝟙 M) = ∑ i, τ (M.X i) (𝟙 (M.X i)) := by
  rw [matTraceHom_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mat_.id_apply_self]

end BarNatan
