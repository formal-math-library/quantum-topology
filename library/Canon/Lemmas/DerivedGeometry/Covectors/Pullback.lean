import Canon.Lemmas.DerivedGeometry.Covectors.Basic

/-!
# Pullbacks of covectors of prestacks

A covector of a prestack in groupoids at the image of a point under a morphism pulls back to a
covector at the point.  A covector at a point with values in a larger algebra may have the values of
a given one.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.algebraIso`: the algebra of the image of a point.
* `DerivedGeometry.ClassicalPrestack.Covector.pullback`: the pullback.
* `DerivedGeometry.ClassicalPrestack.Covector.IsExtension`: covectors over larger algebras.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- The algebra of the image of a point under a morphism is that of the point. -/
def algebraIso (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (x : X.obj) :
    Y.p.obj (F.obj x) ≃ₐ[k] X.p.obj x :=
  CommAlgCat.algEquivOfIso (eqToIso (F.w_obj x))

theorem algebraIso_map (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {w x : X.obj} (g : w ⟶ x)
    (a : Y.p.obj (F.obj w)) :
    algebraIso F x ((Y.p.map (F.map g)).hom a) = (X.p.map g).hom (algebraIso F w a) := by
  have h : Y.p.map (F.map g) ≫ eqToHom (F.w_obj x) = eqToHom (F.w_obj w) ≫ X.p.map g := by
    have h := Functor.congr_hom F.w g
    simp only [Functor.comp_map] at h
    rw [h]
    simp
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) a

namespace Covector

/-- The value of a covector depends only on the map of points and the tangent vector. -/
theorem toFun_congr {w x : X.obj} (ξ : Covector x) {g g' : w ⟶ x} (h : g = g')
    {D : tangentVectors (X.p.map g).hom} {D' : tangentVectors (X.p.map g').hom} (hD : D.1 = D'.1) :
    ξ.toFun g D = ξ.toFun g' D' := by
  subst h
  rw [Subtype.ext hD]

variable (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {x : X.obj}

/-- A tangent vector of a point, as one of its image under a morphism. -/
def pushTangent {w : X.obj} (g : w ⟶ x) (D : tangentVectors (X.p.map g).hom) :
    tangentVectors (Y.p.map (F.map g)).hom :=
  ⟨(algebraIso F x).symm.toLinearMap ∘ₗ D.1 ∘ₗ (algebraIso F w).toLinearMap, fun a b => by
    have hD := D.2 (algebraIso F w a) (algebraIso F w b)
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    rw [hD, map_add, map_mul, map_mul, ← algebraIso_map, ← algebraIso_map,
      AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]⟩

/-- The pullback of a covector along a morphism of prestacks. -/
def pullback (ξ : Covector (F.obj x)) : Covector x where
  toFun w g :=
    { toFun := fun D => algebraIso F x (ξ.toFun (F.map g) (pushTangent F g D))
      map_add' := fun D E => by
        rw [← map_add, ← map_add]
        congr 2
        refine Subtype.ext (LinearMap.ext fun a => ?_)
        simp [pushTangent]
      map_smul' := fun c D => by
        have : pushTangent F g (c • D) = (algebraIso F x).symm c • pushTangent F g D := by
          refine Subtype.ext (LinearMap.ext fun a => ?_)
          simp [pushTangent]
        rw [this, map_smul, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
        rfl }
  map_comp w w' m g D := by
    refine congrArg (algebraIso F x) (Eq.trans (toFun_congr ξ (F.map_comp m g) ?_)
      (ξ.map_comp (F.map m) (F.map g) (pushTangent F g D)))
    refine LinearMap.ext fun a => congrArg (fun b => (algebraIso F x).symm (D.1 b)) ?_
    exact (algebraIso_map F m a).symm

/-- The sum of two covectors. -/
instance : Add (Covector x) where
  add ξ η :=
    { toFun := fun _ g => ξ.toFun g + η.toFun g
      map_comp := fun _ _ m g D => congrArg₂ (· + ·) (ξ.map_comp m g D) (η.map_comp m g D) }

/-- A covector at a point over a larger algebra that has the values of a given covector. -/
def IsExtension {x y : X.obj} (m : x ⟶ y) (ξ : Covector x) (ζ : Covector y) : Prop :=
  ∀ ⦃w : X.obj⦄ (g : w ⟶ x) (D : tangentVectors (X.p.map g).hom)
    (E : tangentVectors (X.p.map (g ≫ m)).hom), (∀ a, E.1 a = (X.p.map m).hom (D.1 a)) →
      ζ.toFun (g ≫ m) E = (X.p.map m).hom (ξ.toFun g D)

end Covector

end DerivedGeometry.ClassicalPrestack

end
