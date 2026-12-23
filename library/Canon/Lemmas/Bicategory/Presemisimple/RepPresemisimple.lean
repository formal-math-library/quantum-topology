/-
The one-object bicategory of the representations of a finite group is a finite presemisimple
2-category.
-/
import Canon.Lemmas.Bicategory.Presemisimple.RepDim
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.PresemisimpleVect
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The presemisimple 2-category of the representations of a finite group

In the one-object bicategory of a braided monoidal category with duals, a fully faithful
1-morphism `V` is an equivalence: tensoring with `V` is a fully faithful left adjoint, so the
coevaluation of `V` is invertible, and the braiding turns its inverse into an inverse of the
evaluation side.  Hence the object of such a bicategory is simple as soon as the unit object is
not zero.

For a finite group `G` and a field `K` in which the order of `G` is not zero, the category of
finite-dimensional representations of `G` is semisimple, so its one-object bicategory is a finite
presemisimple 2-category; over an algebraically closed field its dimension is the inverse of the
order of `G`.

## Main results

* `CategoryTheory.MonoidalSingleObj.exists_equivalence_of_isFullyFaithful`,
  `CategoryTheory.MonoidalSingleObj.isSimple_of_not_isZero_unit`: fully faithful 1-morphisms
  are equivalences, and the object is simple.
* `CategoryTheory.MonoidalSingleObj.isSemisimpleCategory_fdRep`: the representations form a
  semisimple category.
* `CategoryTheory.MonoidalSingleObj.isPresemisimple_fdRep`,
  `CategoryTheory.MonoidalSingleObj.isFinitePresemisimple_fdRep`: the one-object bicategory of
  the representations is presemisimple and finite.
* `CategoryTheory.MonoidalSingleObj.dim_fdRep`: its dimension.
-/

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory Limits

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In the one-object bicategory of a braided monoidal category, a fully faithful 1-morphism
that has a right dual is an equivalence: its dual is an inverse. -/
theorem exists_equivalence_of_isFullyFaithful (V : C) [HasRightDual V]
    (hV : Bicategory.IsFullyFaithful (B := MonoidalSingleObj C) (A := MonoidalSingleObj.star C)
      (X := MonoidalSingleObj.star C) V) :
    ∃ e : Bicategory.Equivalence (MonoidalSingleObj.star C) (MonoidalSingleObj.star C),
      Nonempty (e.hom ≅ V) := by
  obtain ⟨hfull, hfaith⟩ := hV (MonoidalSingleObj.star C)
  have : (tensorRight V).Full := hfull
  have : (tensorRight V).Faithful := hfaith
  let u : 𝟙_ C ≅ V ⊗ Vᘁ :=
    asIso ((tensorRightAdjunction V Vᘁ).unit.app (𝟙_ C)) ≪≫ whiskerRightIso (λ_ V) Vᘁ
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (B := MonoidalSingleObj C)
    (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) (f := V) (g := Vᘁ) u
    ((β_ Vᘁ V) ≪≫ u.symm), ⟨Iso.refl _⟩⟩

/-- The object of the one-object bicategory of a braided monoidal category with duals, whose
unit object is not a zero object, is simple: a fully faithful 1-morphism into it is an
equivalence. -/
theorem isSimple_of_not_isZero_unit [RightRigidCategory C] (h : ¬ IsZero (𝟙_ C))
    (X : MonoidalSingleObj C) : Bicategory.IsSimple X :=
  ⟨fun hz => h (hz.isZero (𝟙 X)),
    fun _ f hf => Or.inr (exists_equivalence_of_isFullyFaithful f hf)⟩

end General

section Rep

open TensorCat

attribute [local instance] preadditiveHom linearHom

variable (K : Type u) [Field K] (G : Type u) [Group G] [Finite G] [NeZero (Nat.card G : K)]

omit [Finite G] [NeZero (Nat.card G : K)] in
/-- The one-object bicategory of the finite-dimensional representations of a group is a linear
2-category. -/
theorem locallyLinear_fdRep : Bicategory.LocallyLinear K (MonoidalSingleObj (FDRep K G)) :=
  locallyLinear K _ fun _ _ => inferInstance

attribute [local instance] locallyLinear_fdRep

/-- The finite-dimensional representations of a finite group, over a field in which the order
of the group is not zero, form a semisimple category: every representation is a direct sum of
finitely many simple representations. -/
theorem isSemisimpleCategory_fdRep : IsSemisimpleCategory (FDRep K G) :=
  { isSemisimpleObject := fun X => by
      obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := (fdRep_isSemisimpleObject X).exists_bicone
      exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
    comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
      have := isIso_of_hom_simple hf
      exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
    toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

/-- The object of the one-object bicategory of the representations of a finite group is
simple. -/
theorem isSimple_fdRep (X : MonoidalSingleObj (FDRep K G)) : Bicategory.IsSimple X :=
  have : IsFusion K (FDRep K G) := fdRep_isFusion K G
  have : Simple (𝟙_ (FDRep K G)) := IsFusion.simple_unit K (FDRep K G)
  isSimple_of_not_isZero_unit (Simple.not_isZero _) X

/-- The one-object bicategory of the finite-dimensional representations of a finite group, over
a field in which the order of the group is not zero, is presemisimple. -/
theorem isPresemisimple_fdRep :
    Bicategory.Presemisimple K (MonoidalSingleObj (FDRep K G)) :=
  have : IsFusion K (FDRep K G) := fdRep_isFusion K G
  haveI := isSemisimpleCategory_fdRep K G
  haveI := isLocallyAdditive (FDRep K G)
  Bicategory.Presemisimple.mk_of_isLocallySemisimple (isLocallySemisimple (FDRep K G))
    (fun f => isLeftAdjoint_of_hasRightDual (C := FDRep K G) f)
    (fun f =>
      haveI : HasLeftDual (C := FDRep K G) f := BraidedCategory.hasLeftDualOfHasRightDual
      isRightAdjoint_of_hasLeftDual (C := FDRep K G) f)
    (fun X => Bicategory.exists_isDirectSum_of_isSimple (isSimple_fdRep K G X))
    fun _ => IsFusion.simple_unit K (FDRep K G)

/-- The one-object bicategory of the finite-dimensional representations of a finite group, over
a field in which the order of the group is not zero, is a finite presemisimple 2-category: the
group has finitely many simple representations up to isomorphism. -/
theorem isFinitePresemisimple_fdRep :
    Bicategory.IsFinitePresemisimple K (MonoidalSingleObj (FDRep K G)) :=
  have : IsFusion K (FDRep K G) := fdRep_isFusion K G
  have : Finite (SimpleClass (FDRep K G)) := SimpleClass.finite_of_isFiniteAbelian K _
  haveI := subsingleton (FDRep K G)
  { presemisimple := isPresemisimple_fdRep K G
    isFiniteSemisimple := fun _ _ =>
      Linear.IsFiniteSemisimple.mk_of_finite_simpleClasses (isSemisimpleCategory_fdRep K G)
        (fun _ _ => inferInstanceAs (Module.Finite K ((_ : FDRep K G) ⟶ _)))
        (Finite.of_equiv _ (nonempty_simple_equiv_simpleClass (FDRep K G)).some.symm)
    finite_equivalenceClasses := Finite.of_surjective _ Quot.mk_surjective }

/-- Over an algebraically closed field, the one-object bicategory of the finite-dimensional
representations of a finite group has dimension the inverse of the order of the group. -/
theorem dim_fdRep [IsAlgClosed K] :
    Bicategory.dim (MonoidalSingleObj (FDRep K G)) K = (Nat.card G : K)⁻¹ := by
  have := subsingleton (FDRep K G)
  rw [Bicategory.dim_eq_inv_homDim_of_subsingleton K (MonoidalSingleObj.star _)
    (isSimple_fdRep K G _), homDim_fdRep]

end Rep

end CategoryTheory.MonoidalSingleObj
