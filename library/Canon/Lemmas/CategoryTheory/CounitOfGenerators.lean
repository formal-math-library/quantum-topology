/-
Criteria for a right adjoint to be fully faithful: the counit on generators, and on the unit
object for a monoidal left adjoint.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape

/-!
# When is a monoidal left adjoint a localisation?

Let `F ⊣ G` be an adjunction with counit `ε`. The objects at which `ε` is invertible form a
triangulated subcategory if the adjunction is triangulated, and they are closed under the
colimits of a shape that `G` preserves. If `F` is monoidal and `X` has a right dual, then the
projection map `X ⊗ G Y ⟶ G (F X ⊗ Y)` is invertible, so `ε` is invertible at `F X ⊗ Y` as soon
as it is at `Y`. Hence, for a triangulated monoidal left adjoint `F` of a coproduct-preserving
functor `G`, the functor `G` is fully faithful as soon as the counit is invertible at the unit
object and the images of dualisable objects generate under triangles and coproducts: this is
the usual way of showing that a symmetric monoidal functor out of a rigid category is a
localisation.

## Main results

* `CategoryTheory.Adjunction.counitInvertible`: the objects at which the counit is invertible.
* `CategoryTheory.Adjunction.projectionMap`, `CategoryTheory.Adjunction.isIso_projectionMap`:
  the projection map and its invertibility at dualisable objects.
* `CategoryTheory.Adjunction.isIso_counit_of_generates`: the counit of a triangulated adjunction
  is invertible as soon as it is so on a generating family.
* `CategoryTheory.Adjunction.isIso_counit_of_isIso_counit_unit`: the localisation criterion.
-/

universe w

namespace CategoryTheory

open Category Limits ZeroObject MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The objects of the target at which the counit of an adjunction is an isomorphism. -/
def counitInvertible : ObjectProperty D := fun Y => IsIso (adj.counit.app Y)

instance : adj.counitInvertible.IsClosedUnderIsomorphisms where
  of_iso e h := (NatTrans.isIso_app_iff_of_iso adj.counit e).1 h

/-- The objects at which the counit is invertible are closed under the colimits of each shape
that the right adjoint preserves. -/
theorem isClosedUnderColimitsOfShape_counitInvertible (J : Type*) [Category* J]
    [PreservesColimitsOfShape J G] :
    adj.counitInvertible.IsClosedUnderColimitsOfShape J := by
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  refine ⟨fun X hX => ?_⟩
  obtain ⟨hX⟩ := hX
  have : ∀ j, IsIso (adj.counit.app (hX.diag.obj j)) := hX.prop_diag_obj
  let α : hX.diag ⋙ G ⋙ F ⟶ hX.diag ⋙ 𝟭 D := Functor.whiskerLeft hX.diag adj.counit
  have : ∀ j, IsIso (α.app j) := fun j => inferInstanceAs (IsIso (adj.counit.app _))
  have : IsIso α := NatIso.isIso_of_isIso_app α
  let h₁ := isColimitOfPreserves (G ⋙ F) hX.isColimit
  let h₂ := isColimitOfPreserves (𝟭 D) hX.isColimit
  have h : adj.counit.app X = (h₁.coconePointsIsoOfNatIso h₂ (asIso α)).hom := by
    refine h₁.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact adj.counit.naturality _
  change IsIso (adj.counit.app X)
  rw [h]
  infer_instance

section Triangulated

open Pretriangulated

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.CommShift ℤ] [G.CommShift ℤ] [adj.CommShift ℤ] [F.IsTriangulated]

/-- For a triangulated adjunction, the objects at which the counit is invertible form a
triangulated subcategory. -/
theorem isTriangulated_counitInvertible : adj.counitInvertible.IsTriangulated := by
  have : G.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : adj.counitInvertible.IsStableUnderShift ℤ :=
    ⟨fun n => ⟨fun Y (hY : IsIso (adj.counit.app Y)) => by
      have h := NatTrans.shift_app_comm adj.counit n Y
      change IsIso (adj.counit.app (Y⟦n⟧))
      have : IsIso (((G ⋙ F).commShiftIso n).hom.app Y ≫ (adj.counit.app Y)⟦n⟧' ) :=
        inferInstance
      rw [h] at this
      exact IsIso.of_isIso_comp_right _ (((𝟭 D).commShiftIso n).hom.app Y)⟩⟩
  have : adj.counitInvertible.ContainsZero :=
    ⟨⟨0, isZero_zero D, by
      change IsIso (adj.counit.app 0)
      have : G.PreservesZeroMorphisms := inferInstance
      exact ⟨0, ((G ⋙ F).map_isZero (isZero_zero D)).eq_of_src _ _,
        (isZero_zero D).eq_of_src _ _⟩⟩⟩
  have : adj.counitInvertible.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ => by
      let φ := Pretriangulated.Triangle.homMk ((G ⋙ F).mapTriangle.obj T)
        ((𝟭 D).mapTriangle.obj T) (adj.counit.app _) (adj.counit.app _) (adj.counit.app _)
        (adj.counit.naturality _) (adj.counit.naturality _)
        (by
          change ((G ⋙ F).map T.mor₃ ≫ ((G ⋙ F).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
              (adj.counit.app T.obj₁)⟦(1 : ℤ)⟧' =
            adj.counit.app T.obj₃ ≫ (𝟭 D).map T.mor₃ ≫
              ((𝟭 D).commShiftIso (1 : ℤ)).hom.app T.obj₁
          rw [Category.assoc, NatTrans.shift_app_comm, ← Category.assoc, adj.counit.naturality,
            Category.assoc])
      exact isIso₂_of_isIso₁₃ φ ((G ⋙ F).map_distinguished T hT)
        ((𝟭 D).map_distinguished T hT) h₁ h₃
  exact {}

/-- The counit of a triangulated adjunction is invertible as soon as it is invertible on a
family of objects which lies in no proper triangulated subcategory closed under coproducts,
provided that the right adjoint preserves these coproducts. -/
theorem isIso_counit_of_generates
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] (S : ObjectProperty D)
    (hS : ∀ Y, S Y → IsIso (adj.counit.app Y))
    (hgen : ∀ Q : ObjectProperty D, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
      (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) → S ≤ Q → ∀ Y, Q Y) :
    IsIso adj.counit := by
  have : ∀ Y, IsIso (adj.counit.app Y) :=
    hgen adj.counitInvertible adj.isTriangulated_counitInvertible inferInstance
      (fun J => adj.isClosedUnderColimitsOfShape_counitInvertible (Discrete J)) hS
  exact NatIso.isIso_of_isIso_app _

end Triangulated

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

/-- The projection map `X ⊗ G Y ⟶ G (F X ⊗ Y)` of an adjunction with monoidal left adjoint. -/
def projectionMap (X : C) (Y : D) : X ⊗ G.obj Y ⟶ G.obj (F.obj X ⊗ Y) :=
  adj.homEquiv _ _ (δ F X (G.obj Y) ≫ F.obj X ◁ adj.counit.app Y)

/-- Composing with the projection map corresponds, under the adjunction, to applying `F`,
comparing the tensor products, and applying the counit. -/
theorem homEquiv_symm_comp_projectionMap {X Z : C} {Y : D} (f : Z ⟶ X ⊗ G.obj Y) :
    (adj.homEquiv _ _).symm (f ≫ adj.projectionMap X Y) =
      F.map f ≫ δ F X (G.obj Y) ≫ F.obj X ◁ adj.counit.app Y := by
  rw [Adjunction.homEquiv_naturality_left_symm, projectionMap, Equiv.symm_apply_apply]

/-- The projection map is invertible at an object with a right dual. -/
theorem isIso_projectionMap (X X' : C) [ExactPairing X X'] (Y : D) :
    IsIso (adj.projectionMap X Y) := by
  let _ := Functor.Monoidal.mapExactPairing F X X'
  have key : ∀ Z : C, Function.Bijective fun f : Z ⟶ X ⊗ G.obj Y =>
      f ≫ adj.projectionMap X Y := by
    intro Z
    rw [← Function.Bijective.of_comp_iff' (adj.homEquiv Z (F.obj X ⊗ Y)).symm.bijective]
    let e : (Z ⟶ X ⊗ G.obj Y) ≃ (F.obj Z ⟶ F.obj X ⊗ Y) :=
      (tensorLeftHomEquiv Z X X' (G.obj Y)).symm.trans
        ((adj.homEquiv _ _).symm.trans
          (((Functor.Monoidal.μIso F X' Z).homCongr (Iso.refl Y)).symm.trans
            (tensorLeftHomEquiv (F.obj Z) (F.obj X) (F.obj X') Y)))
    convert e.bijective using 1
    funext f
    obtain ⟨g, rfl⟩ := (tensorLeftHomEquiv Z X X' (G.obj Y)).surjective f
    simp only [Function.comp_apply, homEquiv_symm_comp_projectionMap, e, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    change F.map ((λ_ _).inv ≫ η_ X X' ▷ Z ≫ (α_ _ _ _).hom ≫ X ◁ g) ≫ _ =
      (λ_ _).inv ≫ (ε F ≫ F.map (η_ X X') ≫ δ F X X') ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj X ◁ _
    simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_whiskerLeft, Adjunction.homEquiv_counit, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]
    simp [Iso.homCongr]
  obtain ⟨i, hi⟩ := (key (G.obj (F.obj X ⊗ Y))).2 (𝟙 _)
  refine ⟨i, (key (X ⊗ G.obj Y)).1 ?_, hi⟩
  simp only [assoc, show i ≫ adj.projectionMap X Y = 𝟙 _ from hi, comp_id, id_comp]

/-- If `X` has a right dual and the counit is invertible at `Y`, then it is invertible at
`F X ⊗ Y`. -/
theorem isIso_counit_app_tensor (X X' : C) [ExactPairing X X'] (Y : D)
    [IsIso (adj.counit.app Y)] : IsIso (adj.counit.app (F.obj X ⊗ Y)) := by
  have := adj.isIso_projectionMap X X' Y
  have h := adj.homEquiv_symm_comp_projectionMap (𝟙 (X ⊗ G.obj Y)) (Y := Y)
  rw [id_comp, F.map_id, id_comp, Adjunction.homEquiv_counit] at h
  have : IsIso (F.map (adj.projectionMap X Y) ≫ adj.counit.app (F.obj X ⊗ Y)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (F.map (adj.projectionMap X Y)) _

/-- If the counit is invertible at the unit object, it is invertible at the image of every
object with a right dual. -/
theorem isIso_counit_app_obj (X X' : C) [ExactPairing X X'] [IsIso (adj.counit.app (𝟙_ D))] :
    IsIso (adj.counit.app (F.obj X)) :=
  have := adj.isIso_counit_app_tensor X X' (𝟙_ D)
  (NatTrans.isIso_app_iff_of_iso adj.counit (ρ_ (F.obj X))).1 inferInstance

open Pretriangulated in
/-- The localisation criterion: the right adjoint of a triangulated monoidal functor, which
preserves coproducts, is fully faithful as soon as the counit is invertible at the unit object
and the images of the objects with a right dual generate the target. -/
theorem isIso_counit_of_isIso_counit_unit
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [F.CommShift ℤ] [G.CommShift ℤ] [adj.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] [IsIso (adj.counit.app (𝟙_ D))]
    (hgen : ∀ Q : ObjectProperty D, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
      (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) →
      (∀ X X' : C, Nonempty (ExactPairing X X') → Q (F.obj X)) → ∀ Y, Q Y) :
    Nonempty G.FullyFaithful := by
  have : IsIso adj.counit :=
    adj.isIso_counit_of_generates (fun Y => ∃ X X' : C, Nonempty (ExactPairing X X') ∧
      Nonempty (F.obj X ≅ Y))
      (fun _ ⟨X, X', ⟨_⟩, ⟨e⟩⟩ =>
        (NatTrans.isIso_app_iff_of_iso adj.counit e).1 (adj.isIso_counit_app_obj X X'))
      (fun Q h₁ h₂ h₃ hQ => hgen Q h₁ h₂ h₃ fun X X' h =>
        hQ _ ⟨X, X', h, ⟨Iso.refl _⟩⟩)
  exact ⟨adj.fullyFaithfulROfIsIsoCounit⟩

end Monoidal

end Adjunction

end CategoryTheory
