/-
A disc in the slit carried round is the disc carried upright, then turned in itself.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKappaLaw
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerSplit

/-!
# The turn of the slit

* `DiskFunctor.SliceCocone.cell_self`: the comparison at an identity.
* `FactorizationHomology.Bridge.selfTurn`: the plane turned once in itself; `discTwist`: its
  action on the values.
* `FactorizationHomology.Bridge.slitTurn_homotopic`, `move_slitTurn`: the turn of the slit.
-/

universe vE uE w v u vC uC

open CategoryTheory Set
open scoped Real unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor.SliceCocone

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C} {E : Type uE}
  [Category.{vE} E] (G : F.SliceCocone M E)

/-- The comparison at an identity is that of the functor. -/
theorem cell_self (D : {D : C // P D}) (f : D.1 ⟶ M) (x : F.obj D) :
    (G.cell (𝟙 D.1) f f (Category.id_comp f)).hom.app x =
      (G.leg D f).map ((F.mapId D).inv.app x) := by
  have h := G.cell_comp (𝟙 D.1) (𝟙 D.1) (𝟙 D.1) f f f (Category.id_comp _) (Category.id_comp f)
    (Category.id_comp f) (Category.id_comp f) x
  rw [cancel_epi] at h
  have hn := (G.cell (𝟙 D.1) f f (Category.id_comp f)).hom.naturality ((F.mapId D).hom.app x)
  simp only [Functor.comp_map, Functor.id_obj] at hn
  erw [h, ← Functor.map_comp] at hn
  rw [F.mapId_comp (𝟙 D.1) x, CategoryTheory.Functor.map_id] at hn
  refine (cancel_epi ((G.leg D f).map ((F.mapId D).hom.app x))).1 ?_
  rw [← Functor.map_comp, Iso.hom_inv_id_app]
  exact hn.trans ((G.leg D f).map_id _).symm

end DiskFunctor.SliceCocone

open FactorizationHomology.Surface DiskFunctor DiskFunctor.SliceCocone

/-- The plane turned once in itself anticlockwise. -/
def selfTurn : Path (𝟙 (Surface.plane.{w} false)) (𝟙 _) where
  toFun t := planeRot (2 * π * t)
  continuous_toFun := continuous_planeRot.comp (by fun_prop)
  source' := by simp [planeRot_zero]
  target' := by simp [planeRot_two_pi]

/-- The turn of the slit is the slit carried upright round, then turned in itself. -/
theorem slitTurn_homotopic :
    slitTurn.{w}.Homotopic ((turnLoop (slitHom.{w + 1} 0)).trans
      (pathPostcomp (Surface.continuous_comp false) selfTurn (slitHom 0) (Category.id_comp _)
        (Category.id_comp _))) := by
  have hφ : Continuous fun q : (Surface.plane.{w + 1} false ⟶ puncturedPlane) ×
      (Surface.plane.{w + 1} false ⟶ Surface.plane false) => q.2 ≫ q.1 :=
    (Surface.continuous_comp false _ _ _).comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨-, h⟩ := homotopic_prod_interchange (turnLoop (slitHom.{w + 1} 0)) selfTurn
  refine (homotopic_of_image hφ h (fun t => trans_apply_image
      (f := fun q : (Surface.plane.{w + 1} false ⟶ puncturedPlane) ×
        (Surface.plane.{w + 1} false ⟶ Surface.plane false) => q.2 ≫ q.1)
      (fun s => (Category.id_comp _).symm) (fun s => rfl) t) fun t => ?_).symm
  change slitHom (Path.segment (0 : ℝ) (0 + 2 * π) t) = planeRot (2 * π * t) ≫
    turned (slitHom 0) ((1 - (t : ℝ)) * 0 + t * (2 * π))
  rw [turned, ← Category.assoc, planeRot_comp,
    show 2 * π * (t : ℝ) + -((1 - (t : ℝ)) * 0 + t * (2 * π)) = 0 by ring, planeRot_zero,
    Category.id_comp, slitHom_rotatePunctured]
  exact congrArg slitHom (by simp [Path.segment_apply, AffineMap.lineMap_apply_module])

variable {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}

/-- The turn of a disc in itself on its value. -/
def discTwist (x : F.obj planeDisks) : x ⟶ x :=
  (F.mapId planeDisks).inv.app x ≫ ((F.map planeDisks planeDisks).map
    (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩) (Path.Homotopic.Quotient.mk selfTurn)).app x ≫
      (F.mapId planeDisks).hom.app x

/-- The turn of the slit acts as the upright turn and the turn of the disc in itself. -/
theorem move_slitTurn {E : Type uE} [Category.{vE} E] (G : F.PathCocone puncturedPlane.{w + 1} E)
    (x : F.obj planeDisks) :
    (G.action.move planeDisks slitTurn).app x =
      (G.action.move planeDisks (turnLoop (slitHom 0))).app x ≫
        (G.cocone.leg planeDisks (slitHom 0)).map (discTwist x) := by
  rw [G.action.move_congr planeDisks slitTurn_homotopic]
  erw [G.action.move_trans, NatTrans.comp_app]
  refine congrArg (_ ≫ ·) ?_
  erw [G.action.move_postcomp (X := planeDisks) (D := planeDisks) selfTurn (slitHom 0)
    (Category.id_comp _) (Category.id_comp _), act_app, cell_self]
  rw [discTwist, Functor.map_comp, Functor.map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  refine (cancel_epi ((G.cocone.cell (D := planeDisks) (D' := planeDisks) (𝟙 _) (slitHom 0)
    (slitHom 0) (Category.id_comp _)).hom.app x)).1 ((Iso.hom_inv_id_app _ _).trans ?_)
  rw [cell_self, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact (CategoryTheory.Functor.map_id _ _).symm

end FactorizationHomology.Bridge

end
