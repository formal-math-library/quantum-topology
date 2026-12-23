import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.AffinePointSections

/-!
# The chosen lifts of points of the functions on an affine open

A point of the functions `R` on an affine open `W` of a smooth separated scheme, over an algebra
`A` of finite type, is a classical point landing in `W`; its chosen lift again maps `Spec A` into
`W`, and pullback of functions along it is a point of `R` isomorphic to the given one, naturally.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.liftMap hW z`: the lift, with `top_le_preimage_liftMap`;
* `DerivedGeometry.SmoothCrystals.liftedPoints hW`, with `appLE_liftMap` and `liftedPointsIso`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra Scheme.functionsAlgebraStructure

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsSeparated X.hom] {W : X.left.Opens} (hW : IsAffineOpen W)
  (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory)

/-- The chosen lift of a point of the functions, as a map to the scheme. -/
abbrev liftMap : (algSpec (CommRingCat.of k)).obj (op z.obj.alg) ⟶ X :=
  ReductionPoint.lift ((toLandsIn hW).obj z).obj

/-- The chosen lift is close to the map of the point. -/
theorem infinitesimallyClose_liftMap_openMap :
    InfinitesimallyClose (liftMap hW z).left (openMap hW z.obj).left :=
  infinitesimallyClose_lift_toLandsIn hW z

/-- The chosen lift maps into the open. -/
theorem top_le_preimage_liftMap : ⊤ ≤ (liftMap hW z).left ⁻¹ᵁ W :=
  (top_le_preimage_openMap hW z.obj).trans_eq
    ((infinitesimallyClose_liftMap_openMap hW z).preimage_eq W).symm

/-- Pullback of functions along the chosen lift, as a map of algebras. -/
def liftedPt : Γ(X.left, W) →ₐ[k] z.obj.alg :=
  { (pointFunctions z.obj).symm.toRingEquiv.toRingHom.comp
      ((liftMap hW z).left.appLE W ⊤ (top_le_preimage_liftMap hW z)).hom with
    commutes' := fun c => by
      refine (congrArg (pointFunctions z.obj).symm ?_).trans
        ((pointFunctions z.obj).symm.commutes c)
      refine ((pointMap (liftMap hW z) W ⊤ (top_le_preimage_liftMap hW z)).commutes c).trans ?_
      exact congrArg (fun φ : CommRingCat.of k ⟶
          Γ(((algSpec (CommRingCat.of k)).obj (op z.obj.alg)).left, ⊤) => φ.hom c)
        (congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ·) (Scheme.Hom.app_eq_appLE
          ((algSpec (CommRingCat.of k)).obj (op z.obj.alg)).hom (U := ⊤)).symm) }

/-- The point given by pullback of functions along the chosen lift. -/
abbrev liftedPoint : ClassicalPoint k Γ(X.left, W) :=
  ⟨z.obj.alg, liftedPt hW z⟩

/-- Pullback of functions along the chosen lift is the lifted point. -/
theorem appLE_liftMap (r : Γ(X.left, W)) :
    (liftMap hW z).left.appLE W ⊤ (top_le_preimage_liftMap hW z) r =
      pointFunctions (liftedPoint hW z) ((liftedPoint hW z).pt r) :=
  ((pointFunctions z.obj).apply_symm_apply _).symm

/-- The lifted point differs from the point by nilpotents. -/
theorem isNilpotent_pt_sub_liftedPt (r : Γ(X.left, W)) :
    IsNilpotent (z.obj.pt r - liftedPt hW z r) := by
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op z.obj.alg)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of z.obj.alg)))
  have h := (infinitesimallyClose_liftMap_openMap hW z).symm.isNilpotent
    (isAffineOpen_top _).isCompact (top_le_preimage_openMap hW z.obj)
    (top_le_preimage_liftMap hW z) r
  refine (congrArg IsNilpotent ?_).mp (h.map (pointFunctions z.obj).symm.toRingEquiv.toRingHom)
  rw [map_sub, appLE_openMap]
  exact congrArg (· - _) ((pointFunctions z.obj).symm_apply_apply _)

/-- A point is isomorphic to the lifted one. -/
def liftedPointApp : z.obj ≅ liftedPoint hW z where
  hom := ⟨AlgHom.id k z.obj.alg, fun r => isNilpotent_pt_sub_liftedPt hW z r⟩
  inv := ⟨AlgHom.id k z.obj.alg, fun r => by
    change IsNilpotent (liftedPt hW z r - z.obj.pt r)
    rw [← neg_sub]
    exact (isNilpotent_pt_sub_liftedPt hW z r).neg⟩

/-- The lifted points, as a functor of the points of finite type. -/
def liftedPoints : (finiteTypePoints k Γ(X.left, W)).FullSubcategory ⥤
    ClassicalPoint k Γ(X.left, W) :=
  (finiteTypePoints k Γ(X.left, W)).ι.copyObj (liftedPoint hW) (liftedPointApp hW)

/-- The maps of algebras are kept. -/
theorem liftedPoints_map_toAlgHom {w : (finiteTypePoints k Γ(X.left, W)).FullSubcategory}
    (f : z ⟶ w) : ((liftedPoints hW).map f).toAlgHom = f.hom.toAlgHom :=
  AlgHom.ext fun _ => rfl

/-- **The lifted points are isomorphic to the points.** -/
def liftedPointsIso : (finiteTypePoints k Γ(X.left, W)).ι ≅ liftedPoints hW :=
  Functor.isoCopyObj _ _ _

end DerivedGeometry.SmoothCrystals

end
