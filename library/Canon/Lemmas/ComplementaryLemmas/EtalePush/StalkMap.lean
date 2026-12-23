import Mathlib.CategoryTheory.Sites.Point.Comap

/-!
# Stalks of direct images

Let `F` be a continuous functor between sites, with the direct image `F_*` of sheaves and its left
adjoint `F^*`. A point `Φ` of the second site gives a point of the first one.

* `stalkMap`: the map from the stalk of `F_* G` to the stalk of `G`.
* `toPresheafFiber_stalkMap`: it sends the germ of a section to its germ.
* `toPresheafFiber_sheafFiberComapIso`: the stalk of `F^* Q` is that of `Q`, on germs.
* `isIso_map_unit`: if this map is injective for `F^* Q`, then `Q → F_* F^* Q` is bijective on the
  stalks.
-/

universe w v v' u u'

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas

open GrothendieckTopology.Point

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : GrothendieckTopology.Point.{w} K) (F : C ⥤ D)
  [RepresentablyFlat F] (hF : CoverPreserving J K F) [InitiallySmall (F ⋙ Φ.fiber).Elements]
  {A : Type*} [Category.{v} A] [HasProducts.{w} A] [F.IsContinuous J K]
  [(F.sheafPushforwardContinuous A J K).IsRightAdjoint] [HasColimitsOfSize.{w, w} A]

/-- The map from the stalk of a direct image to the stalk of the sheaf. -/
def stalkMap (G : Sheaf K A) :
    (Φ.comap F hF).sheafFiber.obj ((F.sheafPushforwardContinuous A J K).obj G) ⟶
      Φ.sheafFiber.obj G :=
  (Φ.sheafFiberComapIso F hF A).hom.app _ ≫
    Φ.sheafFiber.map ((F.sheafAdjunctionContinuous A J K).counit.app G)

/-- The map on germs. -/
theorem toPresheafFiber_stalkMap (G : Sheaf K A) (V : C) (v : Φ.fiber.obj (F.obj V)) :
    (Φ.comap F hF).toPresheafFiber V v ((F.sheafPushforwardContinuous A J K).obj G).obj ≫
      stalkMap Φ F hF G = Φ.toPresheafFiber (F.obj V) v G.obj := by
  let adj := F.sheafAdjunctionContinuous A J K
  let P := F.sheafPushforwardContinuous A J K
  let u : G ⟶ Φ.skyscraperSheaf (Φ.sheafFiber.obj G) := Φ.skyscraperSheafAdjunction.unit.app G
  have h1 : adj.unit.app (P.obj G) ≫ P.map (Φ.skyscraperSheafAdjunction.unit.app _) =
      (Φ.comap F hF).skyscraperSheafAdjunction.unit.app (P.obj G) ≫
        (Φ.comap F hF).skyscraperSheafFunctor.map ((Φ.sheafFiberComapIso F hF A).hom.app _) := by
    have h := unit_conjugateEquiv_symm (adj.comp Φ.skyscraperSheafAdjunction)
      (Φ.comap F hF).skyscraperSheafAdjunction
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF A).hom (P.obj G)
    refine Eq.trans ?_ h
    rw [Adjunction.comp_unit_app]
    exact (Category.comp_id _).symm
  have h2 : (Φ.comap F hF).skyscraperSheafAdjunction.homEquiv (P.obj G) _ (stalkMap Φ F hF G) =
      P.map u := by
    rw [Adjunction.homEquiv_unit, stalkMap, Functor.map_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1.symm).trans ?_)
    have h3 : (Φ.comap F hF).skyscraperSheafFunctor.map (Φ.sheafFiber.map (adj.counit.app G)) =
      P.map (Φ.skyscraperSheafFunctor.map (Φ.sheafFiber.map (adj.counit.app G))) := rfl
    have h4 := Φ.skyscraperSheafAdjunction.unit.naturality (adj.counit.app G)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (adj.unit.app (P.obj G) ≫ ·) ((P.map_comp _ _).symm.trans
      ((congrArg P.map h4.symm).trans (P.map_comp _ _)))).trans ?_
    exact adj.right_triangle_components_assoc G _
  have h3 : stalkMap Φ F hF G = (Φ.comap F hF).skyscraperPresheafHomEquiv.symm (P.map u).hom :=
    ((Equiv.symm_apply_eq _).2 h2.symm).symm.trans
      ((Φ.comap F hF).skyscraperSheafAdjunction_homEquiv_symm_apply (P.map u))
  have h4 : u.hom = Φ.skyscraperPresheafHomEquiv (𝟙 _) := by
    have h := Φ.skyscraperSheafAdjunction.homEquiv_id G
    exact (congrArg (fun f => f.hom) h.symm).trans
      (Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 (Φ.sheafFiber.obj G)))
  refine (congrArg (_ ≫ ·) h3).trans ?_
  refine ((Φ.comap F hF).toPresheafFiber_skyscraperPresheafHomEquiv_symm (P.map u).hom V v).trans ?_
  change u.hom.app (op (F.obj V)) ≫ Pi.π _ v = _
  rw [h4]
  exact (Φ.skyscraperPresheafHomEquiv_app_π (𝟙 _) _ v).trans (Category.comp_id _)

/-- The map from the stalk of a sheaf to that of its inverse image. -/
theorem map_unit_comp_stalkMap (Q : Sheaf J A) :
    (Φ.comap F hF).sheafFiber.map ((F.sheafAdjunctionContinuous A J K).unit.app Q) ≫
      stalkMap Φ F hF ((F.sheafPullback A J K).obj Q) =
        (Φ.sheafFiberComapIso F hF A).hom.app Q := by
  let adj := F.sheafAdjunctionContinuous A J K
  rw [stalkMap]
  refine ((Φ.sheafFiberComapIso F hF A).hom.naturality_assoc (adj.unit.app Q) _).trans ?_
  refine (congrArg (_ ≫ ·) ((Φ.sheafFiber.map_comp _ _).symm.trans
    ((congrArg Φ.sheafFiber.map (adj.left_triangle_components Q)).trans
      (Φ.sheafFiber.map_id _)))).trans (Category.comp_id _)

/-- The stalk of an inverse image on germs. -/
theorem toPresheafFiber_sheafFiberComapIso (Q : Sheaf J A) (V : C) (v : Φ.fiber.obj (F.obj V)) :
    (Φ.comap F hF).toPresheafFiber V v Q.obj ≫ (Φ.sheafFiberComapIso F hF A).hom.app Q =
      ((F.sheafAdjunctionContinuous A J K).unit.app Q).hom.app (op V) ≫
        Φ.toPresheafFiber (F.obj V) v ((F.sheafPullback A J K).obj Q).obj := by
  rw [← map_unit_comp_stalkMap, ← toPresheafFiber_stalkMap Φ F hF]
  exact (Φ.comap F hF).toPresheafFiber_naturality_assoc _ _ _ _

/-- If the map from the stalk of `F_* F^* Q` to the stalk of `F^* Q` is a monomorphism, then
`Q → F_* F^* Q` is an isomorphism on the stalks. -/
theorem isIso_map_unit (Q : Sheaf J A)
    [Mono (stalkMap Φ F hF ((F.sheafPullback A J K).obj Q))] :
    IsIso ((Φ.comap F hF).sheafFiber.map ((F.sheafAdjunctionContinuous A J K).unit.app Q)) := by
  have h1 : IsIso ((Φ.comap F hF).sheafFiber.map
      ((F.sheafAdjunctionContinuous A J K).unit.app Q) ≫ stalkMap Φ F hF _) := by
    rw [map_unit_comp_stalkMap]
    infer_instance
  have h2 : IsSplitEpi (stalkMap Φ F hF ((F.sheafPullback A J K).obj Q)) :=
    ⟨⟨inv ((Φ.comap F hF).sheafFiber.map ((F.sheafAdjunctionContinuous A J K).unit.app Q) ≫
      stalkMap Φ F hF _) ≫ (Φ.comap F hF).sheafFiber.map _,
        (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)⟩⟩
  have := isIso_of_mono_of_isSplitEpi (stalkMap Φ F hF ((F.sheafPullback A J K).obj Q))
  exact IsIso.of_isIso_comp_right _ (stalkMap Φ F hF _)

end ComplementaryLemmas
