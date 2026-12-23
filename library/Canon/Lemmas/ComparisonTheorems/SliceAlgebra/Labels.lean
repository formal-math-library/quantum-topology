/-
Gradings of quotients of monoid rings.
-/
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.Generators
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Labels of homogeneous elements

To show that the degrees of the homogeneous elements of a ring `R` survive in a quotient `Q`, we map
each of them to the element of a monoid ring over `Q` with its class as coefficient and its degree
as exponent.  The same is done for a monoid ring `R[M]`, where the exponents have degrees too.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.gradedLabelHom`: the homomorphism that labels the homogeneous elements
  of a graded ring.
* `ComparisonTheorems.SliceAlgebra.labelHom`: its extension to a monoid ring.

## Main results

* `ComparisonTheorems.SliceAlgebra.isInternal_of_label`: submodules are a direct sum if a homomorphism
  labels their elements.
-/

namespace ComparisonTheorems.SliceAlgebra

open AddMonoidAlgebra
open scoped DirectSum

variable {R Q M ι κ : Type*} [Ring R] [Ring Q] [AddCommMonoid M] [AddCommMonoid κ]

/-- The homomorphism from a graded ring that sends each homogeneous element to its image under `g`,
labelled with the image of its degree. -/
noncomputable def gradedLabelHom [AddMonoid ι] [DecidableEq ι] (𝒜 : ι → AddSubgroup R)
    [GradedRing 𝒜] (d : ι →+ κ) (g : R →+* Q) : R →+* AddMonoidAlgebra Q κ :=
  (DirectSum.toSemiring (fun i => (singleAddHom (d i)).comp (g.toAddMonoidHom.comp (𝒜 i).subtype))
    (by
      change single (d 0) (g 1) = 1
      rw [map_zero, map_one, one_def])
    fun {i j} a b => by
      change single (d (i + j)) (g (a * b)) = single (d i) (g a) * single (d j) (g b)
      rw [single_mul_single, map_add, map_mul]).comp
    (DirectSum.decomposeRingEquiv 𝒜 : R →+* ⨁ i, 𝒜 i)

/-- The value at a homogeneous element. -/
theorem gradedLabelHom_of_mem [AddMonoid ι] [DecidableEq ι] {𝒜 : ι → AddSubgroup R} [GradedRing 𝒜]
    (d : ι →+ κ) (g : R →+* Q) {i : ι} {a : R} (ha : a ∈ 𝒜 i) :
    gradedLabelHom 𝒜 d g a = single (d i) (g a) := by
  have h : (DirectSum.decomposeRingEquiv 𝒜 : R →+* ⨁ i, 𝒜 i) a = DirectSum.of _ i ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem 𝒜 ha
  rw [gradedLabelHom, RingHom.comp_apply, h]
  exact DirectSum.toSemiring_of ..

/-- The homomorphism from a monoid ring that labels the coefficients with `c` and the exponents with
their degrees. -/
noncomputable def labelHom (d : M →+ κ) (c : R →+* AddMonoidAlgebra Q κ)
    (g : AddMonoidAlgebra R M →+* Q) (hg : ∀ e q, Commute q (g (single e 1))) :
    AddMonoidAlgebra R M →+* AddMonoidAlgebra Q κ :=
  liftNCRingHom c
    { toFun e := single (d e.toAdd) (g (single e.toAdd 1))
      map_one' := by rw [toAdd_one, map_zero, ← one_def, map_one, ← one_def]
      map_mul' e f := by
        rw [single_mul_single, ← map_mul, single_mul_single, mul_one, toAdd_mul, map_add] }
    fun r e => by
      change c r * single (d e.toAdd) (g (single e.toAdd 1)) =
        single (d e.toAdd) (g (single e.toAdd 1)) * c r
      generalize c r = a
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => rw [zero_mul, mul_zero]
      | add a b ha hb => rw [add_mul, mul_add, ha, hb]
      | single n q => rw [single_mul_single, single_mul_single, add_comm, (hg _ q).eq]

/-- The value at a monomial. -/
theorem labelHom_single (d : M →+ κ) (c : R →+* AddMonoidAlgebra Q κ)
    (g : AddMonoidAlgebra R M →+* Q) (hg : ∀ e q, Commute q (g (single e 1))) (e : M) (r : R) :
    labelHom d c g hg (single e r) = c r * single (d e) (g (single e 1)) :=
  liftNCRingHom_single _ _ _ _ _

/-- Submodules that span a ring are a direct sum if a homomorphism labels their elements. -/
theorem isInternal_of_label {K : Type*} [Ring K] [Module K Q] [DecidableEq ι]
    (D : Q →+ AddMonoidAlgebra Q κ) (d : ι ↪ κ) {A : ι → Submodule K Q}
    (hD : ∀ n, ∀ a ∈ A n, D a = single (d n) a) (hA : ⨆ n, A n = ⊤) : DirectSum.IsInternal A := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun n => Submodule.disjoint_def.2 fun a h1 h2 => ?_) hA
  have h : ∀ b ∈ ⨆ m, ⨆ _ : m ≠ n, A m, (D b).coeff (d n) = 0 := fun b hb => by
    rw [iSup_subtype'] at hb
    induction hb using Submodule.iSup_induction' with
    | mem m b hb =>
      rw [hD m b hb, coeff_single, Finsupp.single_eq_of_ne (d.injective.ne m.2.symm)]
    | zero => simp
    | add b c _ _ hb hc => rw [map_add, coeff_add, Finsupp.add_apply, hb, hc, add_zero]
  have := h a h2
  rwa [hD n a h1, coeff_single, Finsupp.single_eq_same] at this

end ComparisonTheorems.SliceAlgebra
