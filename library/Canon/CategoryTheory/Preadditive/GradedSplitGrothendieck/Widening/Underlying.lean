/-
The abelian group under the split Grothendieck group of a graded additive category.
-/
import Canon.CategoryTheory.Preadditive.GradedSplitGrothendieck
import Canon.CategoryTheory.Idempotents.SplitGrothendieck
import Canon.Lemmas.CategoryTheory.GradedSplitGrothendieck
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# The group under `K₀` of a graded additive category

For a category `C` with grading shifts, the abelian group under the `ℤ[q, q⁻¹]`-module
`GradedSplitGrothendieckGroup C` is the split Grothendieck group `SplitGrothendieckGroup C` of
`C`, on which `qˢ` acts through the shift `f ↦ f{s}`: the classes `[f]` correspond.

The shift functors are equivalences, so they take biproducts to biproducts and act on the split
Grothendieck group; this makes it a module over the Laurent polynomials, and the two universal
properties give the two maps.
-/

namespace CategoryTheory.GradedSplitGrothendieckGroup

open Limits LaurentPolynomial

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [HasShift C ℤ]

/-! ### The split Grothendieck group with the action of the shifts -/

/-- The shift of a biproduct is the biproduct of the shifts: a shift functor is an equivalence. -/
noncomputable def shiftBiprodIso (f₁ f₂ : C) (s : ℤ) : (f₁ ⊞ f₂)⟦s⟧ ≅ f₁⟦s⟧ ⊞ f₂⟦s⟧ :=
  (shiftFunctor C s).mapIso (biprod.isoProd f₁ f₂) ≪≫
    PreservesLimitPair.iso (shiftFunctor C s) f₁ f₂ ≪≫ (biprod.isoProd _ _).symm

omit [HasShift C ℤ] in
/-- Relation (i) in the split Grothendieck group. -/
theorem splitOf_eq_add_of_iso {M N P : C} (e : M ≅ N ⊞ P) :
    SplitGrothendieckGroup.of M = SplitGrothendieckGroup.of N + SplitGrothendieckGroup.of P := by
  have h : FreeAbelianGroup.of M - (FreeAbelianGroup.of N + FreeAbelianGroup.of P) ∈
      SplitGrothendieckGroup.relations C :=
    AddSubgroup.subset_closure ⟨M, N, P, ⟨e⟩, rfl⟩
  have h' := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, sub_eq_zero] at h'
  exact h'

omit [HasShift C ℤ] in
/-- Isomorphic objects have the same class in the split Grothendieck group. -/
theorem splitOf_eq_of_iso {M N : C} (e : M ≅ N) :
    SplitGrothendieckGroup.of M = SplitGrothendieckGroup.of N := by
  have h : SplitGrothendieckGroup.of M + SplitGrothendieckGroup.of M =
      SplitGrothendieckGroup.of N + SplitGrothendieckGroup.of M :=
    (splitOf_eq_add_of_iso (Iso.refl (M ⊞ M))).symm.trans
      (splitOf_eq_add_of_iso (biprod.mapIso e (Iso.refl M)))
  exact add_right_cancel h

omit [HasShift C ℤ] in
/-- Homomorphisms out of the split Grothendieck group are determined by the classes. -/
theorem splitHom_ext {A : Type*} [AddCommGroup A] {g h : SplitGrothendieckGroup C →+ A}
    (H : ∀ X : C, g (SplitGrothendieckGroup.of X) = h (SplitGrothendieckGroup.of X)) : g = h :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ H)

/-- The endomorphism `[X] ↦ [X{s}]` of the split Grothendieck group. -/
noncomputable def shiftHom (s : ℤ) : SplitGrothendieckGroup C →+ SplitGrothendieckGroup C :=
  SplitGrothendieckGroup.lift (fun X => SplitGrothendieckGroup.of (X⟦s⟧)) fun _ N P e =>
    splitOf_eq_add_of_iso ((shiftFunctor C s).mapIso e ≪≫ shiftBiprodIso N P s)

theorem shiftHom_of (s : ℤ) (X : C) :
    shiftHom s (SplitGrothendieckGroup.of X) = SplitGrothendieckGroup.of (X⟦s⟧) :=
  SplitGrothendieckGroup.lift_of _ _ X

/-- The shifts, as an action of the group `ℤ` on the split Grothendieck group. -/
noncomputable def shiftAction : Multiplicative ℤ →* AddMonoid.End (SplitGrothendieckGroup C) where
  toFun s := shiftHom s.toAdd
  map_one' := splitHom_ext fun X => by
    rw [shiftHom_of]
    exact splitOf_eq_of_iso ((shiftFunctorZero C ℤ).app X)
  map_mul' s t := splitHom_ext fun X => by
    change shiftHom (s * t).toAdd (SplitGrothendieckGroup.of X) =
      shiftHom s.toAdd (shiftHom t.toAdd (SplitGrothendieckGroup.of X))
    rw [shiftHom_of, shiftHom_of, shiftHom_of]
    exact splitOf_eq_of_iso
      ((shiftFunctorAdd' C t.toAdd s.toAdd (s * t).toAdd (add_comm _ _)).app X)

/-- The split Grothendieck group as a module over the Laurent polynomials, `qˢ` acting through
the shift by `s`. -/
noncomputable abbrev shiftModule : Module ℤ[T;T⁻¹] (SplitGrothendieckGroup C) :=
  Module.compHom _
    (AddMonoidAlgebra.lift ℤ (AddMonoid.End (SplitGrothendieckGroup C)) ℤ shiftAction).toRingHom

attribute [local instance] shiftModule

theorem T_smul_splitOf (s : ℤ) (X : C) :
    (T s : ℤ[T;T⁻¹]) • SplitGrothendieckGroup.of X = SplitGrothendieckGroup.of (X⟦s⟧) := by
  change AddMonoidAlgebra.lift ℤ (AddMonoid.End (SplitGrothendieckGroup C)) ℤ shiftAction (T s)
    (SplitGrothendieckGroup.of X) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  exact shiftHom_of s X

/-- The abelian group under the module `K₀(C)` is the split Grothendieck group of `C`, the classes
of the objects corresponding; `qˢ [f]` corresponds to the class of the shift `f{s}`. -/
theorem exists_addEquiv_splitGrothendieckGroup :
    ∃ e : GradedSplitGrothendieckGroup C ≃+ SplitGrothendieckGroup C,
      (∀ f : C, e (of f) = SplitGrothendieckGroup.of f) ∧
        ∀ (f : C) (s : ℤ), e ((T s : ℤ[T;T⁻¹]) • of f) = SplitGrothendieckGroup.of (f⟦s⟧) := by
  have h₁ : ∀ f f₁ f₂ : C, (f ≅ f₁ ⊞ f₂) →
      SplitGrothendieckGroup.of f = SplitGrothendieckGroup.of f₁ + SplitGrothendieckGroup.of f₂ :=
    fun _ _ _ e => splitOf_eq_add_of_iso e
  have h₂ : ∀ (f : C) (s : ℤ), SplitGrothendieckGroup.of (f⟦s⟧) =
      (T s : ℤ[T;T⁻¹]) • SplitGrothendieckGroup.of f := fun f s => (T_smul_splitOf s f).symm
  let F : GradedSplitGrothendieckGroup C →+ SplitGrothendieckGroup C :=
    (lift (SplitGrothendieckGroup.of : C → SplitGrothendieckGroup C) h₁ h₂).toAddMonoidHom
  let G : SplitGrothendieckGroup C →+ GradedSplitGrothendieckGroup C :=
    SplitGrothendieckGroup.lift of fun _ _ _ e => of_eq_add_of_iso e
  have hF : ∀ f : C, F (of f) = SplitGrothendieckGroup.of f := fun f => lift_of _ h₁ h₂ f
  have hG : ∀ f : C, G (SplitGrothendieckGroup.of f) = of f := fun f =>
    SplitGrothendieckGroup.lift_of _ _ f
  have hGF : G.comp F = AddMonoidHom.id _ :=
    AddMonoidHom.eq_of_eqOn_dense closure_range_of (by
      rintro _ ⟨f, rfl⟩
      simp [hF, hG])
  have hFG : F.comp G = AddMonoidHom.id _ := splitHom_ext fun X => by simp [hF, hG]
  refine ⟨{ F with
    invFun := G
    left_inv := fun x => DFunLike.congr_fun hGF x
    right_inv := fun x => DFunLike.congr_fun hFG x }, hF, fun f s => ?_⟩
  rw [← of_shift]
  exact hF _

end CategoryTheory.GradedSplitGrothendieckGroup
