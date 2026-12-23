/-
The loop of a simple object of the Drinfeld centre around a simple object of the centre is a
scalar: the entry of the S-matrix divided by the dimension.
-/
import Canon.Lemmas.Center.Coloop
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# Loops around simple objects of the Drinfeld centre

Let `C` be a rigid pivotal monoidal category and `Y`, `X` objects of its Drinfeld centre, with
underlying objects `B` and `A`.  For a morphism `f : P ⟶ A` of `C`, the loop
`HalfBraiding.coloop` of `B` around `A` above `f` crosses `P` by the half-braiding of `Y` and
crosses `A` back by the half-braiding of `X`.

* `TensorCat.encircleLeft_leftDualPairing_eq_twistedPairing`: in a braided pivotal category, a
  loop closed on the left with the left duality of the pivotal structure is the loop closed with
  the left duality twisted by the twist of the pivotal structure.
* `TensorCat.IsRibbon.encircleLeft_out_eq_smul`: in a braided fusion category with a ribbon
  structure, the loop coloured by a simple object `b` around a simple object `a` is
  multiplication by `s_{b,a} / d(a)`.
* `TensorCat.DrinfeldCenter.coloop_halfBraiding_eq_comp_forget_map_encircleLeft`: by the
  naturality of the half-braiding of `Y`, the loop above `f` is `f` followed by the image in `C`
  of the loop coloured `Y` around `X` in the centre.
* `TensorCat.DrinfeldCenter.coloop_halfBraiding_eq_smul`: for a spherical fusion category over
  an algebraically closed field of characteristic zero and simple objects `b`, `a` of the
  centre, the loop is multiplication by `s_{b,a} / dim a`.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- In a braided pivotal category the loop coloured `Y` around `X`, closed on the left by the
left duality of the pivotal structure, is the loop closed by the left duality twisted by the
twist of the pivotal structure. -/
theorem encircleLeft_leftDualPairing_eq_twistedPairing (Y X : C) :
    @Pivotal.encircleLeft C _ _ _ Y Yᘁ _ (PivotalCategoryB.leftDualPairing Y) X =
      @Pivotal.encircleLeft C _ _ _ Y Yᘁ _ (twistedPairing (pivotalTwist C
        pivotalIso pivotalIso_naturality) Y) X := by
  dsimp only [Pivotal.encircleLeft, Pivotal.leftPartialTrace]
  rw [leftDualPairing_coevaluation_eq_twistedPairing]

end Braided

section Scalar

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- In a braided fusion category over an algebraically closed field with a ribbon structure
`θ`, the loop coloured by a simple object `b`, closed on the left, around a simple object `a` is
multiplication by `s_{b,a} / d(a)`. -/
theorem IsRibbon.encircleLeft_out_eq_smul {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (b a : SimpleClass C) :
    @Pivotal.encircleLeft C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) a.out =
      (sMatrix k θ b a / ribbonScalarDim k θ a.out) • 𝟙 a.out := by
  have hend : Function.Bijective (algebraMap k (End a.out)) :=
    IsLocallyFinite.bijective_algebraMap_end k a.out
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq hend
    (@Pivotal.encircleLeft C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) a.out)
  have h1 := hθ.ribbonTrace_encircleLeft b.out a.out
  rw [← hc, ribbonTrace_smul] at h1
  have h2 : c * ribbonScalarDim k θ a.out = sMatrix k θ b a := by
    rw [sMatrix, ← h1, endScalar_smul hunit]
    rfl
  have h3 : ribbonScalarDim k θ a.out ≠ 0 := ribbonScalarDim_ne_zero k θ a.out
  rw [← hc, ← h2, mul_div_cancel_right₀ _ h3]

end Scalar

namespace DrinfeldCenter

section HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding of an object of the centre, as a `HalfBraiding` of its underlying
object. -/
abbrev hb (Y : DrinfeldCenter C) : HalfBraiding ((forget C).obj Y) :=
  (show Center C from Y).2

end HalfBraiding

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The loop of the underlying object of `Y`, through the half-braiding of `Y`, around an object
`X` of the centre above a morphism `f` into the underlying object of `X` is `f` followed by the
image of the loop coloured `Y` around `X` in the centre. -/
theorem coloop_halfBraiding_eq_comp_forget_map_encircleLeft (Y X : DrinfeldCenter C) {P : C}
    (f : P ⟶ (forget C).obj X) :
    (hb X).coloop ((forget C).obj Y) (((forget C).obj Y)ᘁ : C) (halfBraiding Y P).hom f =
      f ≫ (forget C).map (Pivotal.encircleLeft Y (Yᘁ : DrinfeldCenter C) X) := by
  have hη : (forget C).map (η_ (Yᘁ : DrinfeldCenter C) Y) =
      η_ (((forget C).obj Y)ᘁ : C) ((forget C).obj Y) := by
    rw [PivotalCategoryB.leftDualPairing_coevaluation,
      PivotalCategoryB.leftDualPairing_coevaluation, Functor.map_comp, forget_map_whiskerLeft,
      forget_map_pivotalIso_inv]
    rfl
  have h : (forget C).map (Pivotal.encircleLeft Y (Yᘁ : DrinfeldCenter C) X) =
      Pivotal.leftPartialTrace ((forget C).obj Y) (((forget C).obj Y)ᘁ : C)
        ((halfBraiding Y ((forget C).obj X)).hom ≫ (halfBraiding X ((forget C).obj Y)).hom) :=
    forget_map_leftPartialTrace Y (Yᘁ : DrinfeldCenter C)
      (p := (inferInstance : ExactPairing ((forget C).obj Y) (((forget C).obj Y)ᘁ : C)))
      (q := PivotalCategoryB.leftDualPairing ((forget C).obj Y)) hη rfl (Pivotal.monodromy Y X)
  rw [h, ← Pivotal.leftPartialTrace_comp_left, ← Category.assoc, halfBraiding_naturality,
    Category.assoc]
  rfl

end Loop

section Core

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- On morphisms into a simple object `a` of the centre of a spherical fusion category, the loop
of the underlying object of a simple object `b` of the centre, through the half-braiding of `b`,
is multiplication by `s_{b,a} / dim a`. -/
theorem coloop_halfBraiding_eq_smul (hC : IsFusion k C) (b a : SimpleClass (DrinfeldCenter C))
    (P : C) (f : P ⟶ (forget C).obj a.out) :
    (hb a.out).coloop ((forget C).obj b.out) (((forget C).obj b.out)ᘁ : C)
        (halfBraiding b.out P).hom f =
      (sMatrix k (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) b a / PivotalCategoryB.scalarDim k a.out) •
        f := by
  have hdim : PivotalCategoryB.categoryDim k (fun x : SimpleClass C => x.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hmod := isModular_pivotalTwist k hC hdim
  rw [coloop_halfBraiding_eq_comp_forget_map_encircleLeft,
    encircleLeft_leftDualPairing_eq_twistedPairing,
    IsRibbon.encircleLeft_out_eq_smul k hmod.1.2, ribbonScalarDim_pivotalTwist, forget_map_smul,
    CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]

end Core

end DrinfeldCenter

end TensorCat
