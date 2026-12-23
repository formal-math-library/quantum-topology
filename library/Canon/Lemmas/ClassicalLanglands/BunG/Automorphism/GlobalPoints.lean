/-
Points of an affine group scheme with values in a scheme over a field.
-/
import Canon.ClassicalLanglands.AssociatedBundle
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Points of an affine group scheme with values in an arbitrary scheme

A map from a scheme `W` over `k` to `G = Spec H` over `k` is an algebra map from `H` to the global
functions of `W`; the product of points is convolution, and composing with a map of schemes is
pulling back the values.

## Main definitions

* `ClassicalLanglands.globalMap`: pullback of global functions.
* `ClassicalLanglands.globalPointsEquiv`: the isomorphism of groups.

## Main results

* `ClassicalLanglands.comp_globalPointsEquiv`: naturality.
* `ClassicalLanglands.globalPointsEquiv_toSpecSections`: the tautological point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry WithConv
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {W W' W'' : Over (Spec (CommRingCat.of k))}

/-- Pulling back twice is pulling back along the composite. -/
theorem overMap_overMap {Z Z' Z'' : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {z' : Z' ⟶ Spec (.of k)}
    {z'' : Z'' ⟶ Spec (.of k)} {g : Z' ⟶ Z} {hg : g ≫ z = z'} {g' : Z'' ⟶ Z'}
    {hg' : g' ≫ z' = z''} {g'' : Z'' ⟶ Z} {hg'' : g'' ≫ z = z''} (w : g' ≫ g = g'')
    {U : Z.Opens} {U' : Z'.Opens} {U'' : Z''.Opens} {e : U' ≤ g ⁻¹ᵁ U} {e' : U'' ≤ g' ⁻¹ᵁ U'}
    {e'' : U'' ≤ g'' ⁻¹ᵁ U} (x : overSections z U) :
    overMap g' hg' e' (overMap g hg e x) = overMap g'' hg'' e'' x :=
  (overMap_comp g hg g' hg' e e' x).trans (overMap_congr w _ hg'' _ e'' x)

/-- The global functions of a scheme over `k`. -/
abbrev globalFunctions (W : Over (Spec (CommRingCat.of k))) : CommAlgCat.{u} k :=
  overSections W.hom (⊤ : W.left.Opens)

/-- The pullback of global functions along a map over `k`. -/
def globalMap (f : W' ⟶ W) : globalFunctions W →ₐ[k] globalFunctions W' :=
  overMap f.left (Over.w f) le_top

/-- Pullback along the identity. -/
@[simp]
theorem globalMap_id (x : globalFunctions W) : globalMap (𝟙 W) x = x :=
  overMap_id x

/-- Pullback along a composite. -/
theorem globalMap_comp (f : W'' ⟶ W') (g : W' ⟶ W) (x : globalFunctions W) :
    globalMap (f ≫ g) x = globalMap f (globalMap g x) :=
  (overMap_comp g.left (Over.w g) f.left (Over.w f) le_top le_top x).symm

/-- Pullback along an isomorphism is bijective. -/
theorem bijective_globalMap (f : W' ⟶ W) [IsIso f] : Function.Bijective (globalMap f) := by
  refine Function.bijective_iff_has_inverse.2 ⟨globalMap (CategoryTheory.inv f),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← globalMap_comp, IsIso.inv_hom_id, globalMap_id]
  · rw [← globalMap_comp, IsIso.hom_inv_id, globalMap_id]

/-- The canonical map to the spectrum of the global functions. -/
def toSpecFunctions (W : Over (Spec (CommRingCat.of k))) :
    W ⟶ (Spec (.of (globalFunctions W))).asOver (Spec (.of k)) :=
  Over.homMk W.left.toSpecΓ (by
    have e : CommRingCat.ofHom (algebraMap k (globalFunctions W)) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.hom.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    show W.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (globalFunctions W))) = W.hom
    refine (congrArg (fun φ ↦ W.left.toSpecΓ ≫ Spec.map φ) e).trans ?_
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp [toSpecΓ_SpecMap_ΓSpecIso_inv])

/-- A map to an affine scheme is recovered from its map of global functions. -/
theorem toSpecΓ_map_appTop {Z : Scheme.{u}} {B : CommRingCat.{u}} (g : Z ⟶ Spec B) :
    Z.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso B).inv ≫ g.appTop) = g := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (H) in
/-- Composition with the map to the spectrum of the global functions is bijective on maps to an
affine scheme. -/
theorem bijective_toSpecFunctions_comp (W : Over (Spec (CommRingCat.of k))) :
    Function.Bijective fun g : (Spec (.of (globalFunctions W))).asOver (Spec (.of k)) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) ↦ toSpecFunctions W ≫ g := by
  have key : ∀ φ : CommRingCat.of H ⟶ Γ(W.left, ⊤),
      (Scheme.ΓSpecIso (.of H)).inv ≫ (W.left.toSpecΓ ≫ Spec.map φ).appTop = φ := fun φ ↦ by simp
  constructor
  · intro g g' h
    apply Over.OverMorphism.ext
    obtain ⟨a, ha⟩ := Spec.map_surjective g.left
    obtain ⟨b, hb⟩ := Spec.map_surjective g'.left
    rw [← ha, ← hb]
    congr 1
    have h' : W.left.toSpecΓ ≫ Spec.map a = W.left.toSpecΓ ≫ Spec.map b :=
      (congrArg (W.left.toSpecΓ ≫ ·) ha).trans
        ((congrArg (fun f ↦ f.left) h).trans (congrArg (W.left.toSpecΓ ≫ ·) hb).symm)
    exact (key a).symm.trans ((congrArg (fun f ↦ _ ≫ Scheme.Hom.appTop f) h').trans (key b))
  · intro g
    let a : CommRingCat.of H ⟶ Γ(W.left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of H)).inv ≫ g.left.appTop
    have hg : W.left.toSpecΓ ≫ Spec.map a = g.left := toSpecΓ_map_appTop g.left
    refine ⟨Over.homMk (Spec.map a) ?_, Over.OverMorphism.ext hg⟩
    change Spec.map a ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (globalFunctions W)))
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    have e : CommRingCat.ofHom (algebraMap k (globalFunctions W)) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.hom.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    refine Eq.trans ?_ e.symm
    refine (Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom (algebraMap k H)) _).trans ?_
    refine congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ·) ?_
    exact (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (Over.w g))

/-- The points of `Spec H` with values in a scheme `W` are the algebra maps from `H` to the global
functions of `W`, with convolution as product. -/
def globalPointsEquiv (W : Over (Spec (CommRingCat.of k))) :
    WithConv (H →ₐ[k] globalFunctions W) ≃*
      (W ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  Spec.mapMulEquiv.trans
    { toEquiv := Equiv.ofBijective _ (bijective_toSpecFunctions_comp H W)
      map_mul' := fun g g' ↦ MonObj.comp_mul
        (M := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (toSpecFunctions W) g g' }

/-- The morphism of schemes of a point. -/
theorem globalPointsEquiv_left (g : WithConv (H →ₐ[k] globalFunctions W)) :
    (globalPointsEquiv W g).left =
      W.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) :=
  rfl

/-- Composing with a map of schemes pulls back the values. -/
theorem comp_globalPointsEquiv (f : W' ⟶ W) (g : WithConv (H →ₐ[k] globalFunctions W)) :
    f ≫ globalPointsEquiv W g = globalPointsEquiv W' (toConv ((globalMap f).comp g.ofConv)) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, globalPointsEquiv_left, globalPointsEquiv_left]
  refine (Scheme.toSpecΓ_naturality_assoc f.left _).trans
    (congrArg (W'.left.toSpecΓ ≫ ·) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)))
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- The tautological point is the identity. -/
theorem globalPointsEquiv_toSpecSections :
    globalPointsEquiv ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (toConv (toSpecSections H)) = 𝟙 _ :=
  Over.OverMorphism.ext (toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of H))

end ClassicalLanglands
