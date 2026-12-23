import Canon.ClassicalLanglands.TorsorMap
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Torsors and change of the base scheme

Let `b : B' ⟶ B` be a map of schemes and `G` a group scheme over `B`. A `G`-torsor on a scheme
over `B` that lies over `B'` is a torsor under `G ×_B B'` on the same scheme over `B'`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.changeBase`: the torsor over `B'`.
* `AlgebraicGeometry.SchemeTorsor.MapOver.changeBase`: the same for maps of torsors.
* `AlgebraicGeometry.SchemeTorsor.changeBaseIso`: the same for isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj CategoryTheory.Obj

namespace AlgebraicGeometry.SchemeTorsor

variable {B B' : Scheme.{u}} (b : B' ⟶ B) {G : Over B}

/-- A point of `G ×_B B'` gives a point of `G`. -/
def pointOfBaseChange {T : Over B'} (g : T ⟶ (Over.pullback b).obj G) :
    (Over.map b).obj T ⟶ G :=
  ((Over.mapPullbackAdj b).homEquiv T G).symm g

@[reassoc]
theorem map_pointOfBaseChange {T T' : Over B'} (f : T' ⟶ T)
    (g : T ⟶ (Over.pullback b).obj G) :
    (Over.map b).map f ≫ pointOfBaseChange b g = pointOfBaseChange b (f ≫ g) :=
  ((Over.mapPullbackAdj b).homEquiv_naturality_left_symm f g).symm

theorem pointOfBaseChange_left {T : Over B'} (g : T ⟶ (Over.pullback b).obj G) :
    (pointOfBaseChange b g).left = g.left ≫ pullback.fst G.hom b := by
  simp [pointOfBaseChange, Over.mapPullbackAdj]

/-- The comparison of a product with `G ×_B B'` over `B'` and one with `G` over `B`. -/
def prodComparisonBase (T : Over B') :
    (Over.map b).obj (T ⊗ (Over.pullback b).obj G) ⟶ (Over.map b).obj T ⊗ G :=
  lift ((Over.map b).map (fst _ _)) (pointOfBaseChange b (snd _ _))

instance isIso_prodComparisonBase (T : Over B') : IsIso (prodComparisonBase b (G := G) T) := by
  have h₁ : IsPullback (snd T ((Over.pullback b).obj G)).left
      (fst T ((Over.pullback b).obj G)).left (pullback.snd G.hom b) T.hom :=
    (IsPullback.of_hasPullback T.hom (pullback.snd G.hom b)).flip
  have h₂ := h₁.paste_horiz (IsPullback.of_hasPullback G.hom b)
  have h₃ : IsPullback (snd ((Over.map b).obj T) G).left (fst ((Over.map b).obj T) G).left
      G.hom (T.hom ≫ b) :=
    (IsPullback.of_hasPullback (T.hom ≫ b) G.hom).flip
  have e : (prodComparisonBase b (G := G) T).left = (h₂.isoIsPullback _ _ h₃).hom := by
    apply h₃.hom_ext
    · refine Eq.trans ?_ (h₂.isoIsPullback_hom_fst _ _ h₃).symm
      rw [← Over.comp_left, prodComparisonBase, lift_snd, pointOfBaseChange_left]
    · refine Eq.trans ?_ (h₂.isoIsPullback_hom_snd _ _ h₃).symm
      rw [← Over.comp_left, prodComparisonBase, lift_fst]
      rfl
  have : IsIso ((Over.forget B).map (prodComparisonBase b (G := G) T)) := by
    change IsIso (prodComparisonBase b T).left
    rw [e]
    infer_instance
  exact isIso_of_reflects_iso _ (Over.forget B)

@[reassoc]
theorem map_lift_prodComparisonBase {T T' : Over B'} (x : T' ⟶ T)
    (g : T' ⟶ (Over.pullback b).obj G) :
    (Over.map b).map (lift x g) ≫ prodComparisonBase b T =
      lift ((Over.map b).map x) (pointOfBaseChange b g) := by
  rw [prodComparisonBase, comp_lift, ← Functor.map_comp, lift_fst, map_pointOfBaseChange, lift_snd]

variable [GrpObj G]

theorem pointOfBaseChange_mul {T : Over B'} (g h : T ⟶ (Over.pullback b).obj G) :
    pointOfBaseChange b (g * h) = pointOfBaseChange b g * pointOfBaseChange b h := by
  have key : ∀ x y : (Over.map b).obj T ⟶ G, (Over.mapPullbackAdj b).homEquiv T G (x * y) =
      (Over.mapPullbackAdj b).homEquiv T G x * (Over.mapPullbackAdj b).homEquiv T G y := by
    intro x y
    simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]
  apply ((Over.mapPullbackAdj b).homEquiv T G).injective
  simp [key, pointOfBaseChange]

theorem pointOfBaseChange_one {T : Over B'} :
    pointOfBaseChange b (1 : T ⟶ (Over.pullback b).obj G) = 1 := by
  have h := pointOfBaseChange_mul b (1 : T ⟶ (Over.pullback b).obj G) 1
  rw [one_mul] at h
  exact left_eq_mul.1 h

variable {Y Y' : Over B'} (P : SchemeTorsor G ((Over.map b).obj Y))

/-- The total space, over `B'`. -/
def changeBaseTot : Over B' :=
  Over.mk (P.proj.left ≫ Y.hom)

/-- The projection, over `B'`. -/
def changeBaseProj : changeBaseTot b P ⟶ Y :=
  Over.homMk P.proj.left

/-- The total space is that of the torsor. -/
def changeBaseTotIso : (Over.map b).obj (changeBaseTot b P) ≅ P.tot :=
  Over.isoMk (Iso.refl _) (by simp [changeBaseTot, ← Over.w P.proj])

@[simp]
theorem changeBaseTotIso_hom_left : (changeBaseTotIso b P).hom.left = 𝟙 P.tot.left :=
  rfl

@[reassoc]
theorem changeBaseTotIso_hom_proj :
    (changeBaseTotIso b P).hom ≫ P.proj = (Over.map b).map (changeBaseProj b P) :=
  Over.OverMorphism.ext (Category.id_comp _)

/-- The action, as a map over `B`. -/
def changeBaseActBase :
    (Over.map b).obj (changeBaseTot b P ⊗ (Over.pullback b).obj G) ⟶ P.tot :=
  prodComparisonBase b _ ≫ (changeBaseTotIso b P).hom ▷ G ≫ P.act

theorem map_lift_changeBaseActBase {T : Over B'} (x : T ⟶ changeBaseTot b P)
    (g : T ⟶ (Over.pullback b).obj G) :
    (Over.map b).map (lift x g) ≫ changeBaseActBase b P =
      lift ((Over.map b).map x ≫ (changeBaseTotIso b P).hom) (pointOfBaseChange b g) ≫ P.act := by
  rw [changeBaseActBase, map_lift_prodComparisonBase_assoc, lift_whiskerRight_assoc]

theorem changeBaseActBase_proj :
    changeBaseActBase b P ≫ P.proj =
      (Over.map b).map (fst _ _ ≫ changeBaseProj b P) := by
  rw [changeBaseActBase, Category.assoc, Category.assoc, P.act_proj, whiskerRight_fst_assoc,
    changeBaseTotIso_hom_proj, prodComparisonBase, lift_fst_assoc, ← Functor.map_comp]

/-- The action, over `B'`. -/
def changeBaseAct : changeBaseTot b P ⊗ (Over.pullback b).obj G ⟶ changeBaseTot b P :=
  Over.homMk (changeBaseActBase b P).left (by
    have h := congrArg CommaMorphism.left (changeBaseActBase_proj b P)
    simp only [Over.comp_left] at h
    change (changeBaseActBase b P).left ≫ P.proj.left ≫ Y.hom = _
    rw [reassoc_of% h]
    exact Over.w (fst _ _ ≫ changeBaseProj b P))

@[reassoc]
theorem map_changeBaseAct :
    (Over.map b).map (changeBaseAct b P) ≫ (changeBaseTotIso b P).hom = changeBaseActBase b P :=
  Over.OverMorphism.ext (Category.comp_id _)

theorem map_lift_changeBaseAct {T : Over B'} (x : T ⟶ changeBaseTot b P)
    (g : T ⟶ (Over.pullback b).obj G) :
    (Over.map b).map (lift x g ≫ changeBaseAct b P) ≫ (changeBaseTotIso b P).hom =
      lift ((Over.map b).map x ≫ (changeBaseTotIso b P).hom) (pointOfBaseChange b g) ≫ P.act := by
  rw [Functor.map_comp, Category.assoc, map_changeBaseAct, map_lift_changeBaseActBase]

theorem hom_ext_changeBaseTot {T : Over B'} {x y : T ⟶ changeBaseTot b P}
    (h : (Over.map b).map x ≫ (changeBaseTotIso b P).hom =
      (Over.map b).map y ≫ (changeBaseTotIso b P).hom) : x = y :=
  Over.OverMorphism.ext (congrArg CommaMorphism.left ((cancel_mono _).1 h) :)

/-- The action of `G ×_B B'`. -/
def changeBaseAction : GrpObj.RightAction ((Over.pullback b).obj G) (changeBaseTot b P) :=
  .ofPoints (changeBaseAct b P)
    (fun x => hom_ext_changeBaseTot b P (by
      rw [map_lift_changeBaseAct, pointOfBaseChange_one, P.action.act_one_point]))
    (fun x g h => hom_ext_changeBaseTot b P (by
      simp only [map_lift_changeBaseAct, pointOfBaseChange_mul, P.action.act_mul]))

/-- The action over `B'` is simply transitive on the fibres. -/
theorem isPullback_changeBaseAction :
    IsPullback (changeBaseAction b P).act (fst (changeBaseTot b P) _)
      (changeBaseProj b P) (changeBaseProj b P) := by
  let φ := prodComparisonBase b (G := G) (changeBaseTot b P) ≫ (changeBaseTotIso b P).hom ▷ G
  have h : IsPullback (φ ≫ P.act) ((Over.map b).map (fst (changeBaseTot b P) _) ≫
      (changeBaseTotIso b P).hom) P.proj P.proj := by
    refine P.isPullback.of_iso (asIso φ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · simp
    · simp [φ, prodComparisonBase]
  exact IsPullback.of_map (Over.forget B')
    (Over.OverMorphism.ext (congrArg CommaMorphism.left (changeBaseActBase_proj b P) :))
    (by
      have h' := h.map (Over.forget B)
      have e₁ : φ ≫ P.act = changeBaseActBase b P := Category.assoc _ _ _
      have e₂ : ((Over.map b).map (fst (changeBaseTot b P) ((Over.pullback b).obj G)) ≫
          (changeBaseTotIso b P).hom).left = (fst (changeBaseTot b P) _).left := Category.comp_id _
      change IsPullback (φ ≫ P.act).left ((Over.map b).map (fst (changeBaseTot b P)
        ((Over.pullback b).obj G)) ≫ (changeBaseTotIso b P).hom).left P.proj.left P.proj.left at h'
      rw [e₁, e₂] at h'
      exact h')

/-- **A torsor on a scheme over `B'`, as a torsor under `G ×_B B'`.** -/
def changeBase : SchemeTorsor ((Over.pullback b).obj G) Y where
  tot := changeBaseTot b P
  proj := changeBaseProj b P
  action := changeBaseAction b P
  act_proj := Over.OverMorphism.ext (congrArg CommaMorphism.left (changeBaseActBase_proj b P) :)
  isPullback := isPullback_changeBaseAction b P
  flat := P.flat
  surjective := P.surjective
  locallyOfFinitePresentation := P.locallyOfFinitePresentation

/-- The total space of the torsor over `B'` is that of the torsor. -/
def changeBaseTotal : (Over.map b).obj (changeBase b P).tot ≅ P.tot :=
  changeBaseTotIso b P

@[reassoc]
theorem changeBaseTotal_hom_proj :
    (changeBaseTotal b P).hom ≫ P.proj = (Over.map b).map (changeBase b P).proj :=
  changeBaseTotIso_hom_proj b P

theorem changeBase_hom_ext {T : Over B'} {x y : T ⟶ (changeBase b P).tot}
    (h : (Over.map b).map x ≫ (changeBaseTotal b P).hom =
      (Over.map b).map y ≫ (changeBaseTotal b P).hom) : x = y :=
  hom_ext_changeBaseTot b P h

variable {b P} {Q : SchemeTorsor G ((Over.map b).obj Y')} {f : Y' ⟶ Y}

/-- A map of torsors over a map over `B'`, as a map of total spaces over `B'`. -/
def MapOver.changeBaseHom (m : MapOver ((Over.map b).map f) Q P) :
    changeBaseTot b Q ⟶ changeBaseTot b P :=
  Over.homMk m.hom.left (by
    have h := congrArg CommaMorphism.left m.isPullback.w
    simp only [Over.comp_left] at h
    change m.hom.left ≫ P.proj.left ≫ Y.hom = Q.proj.left ≫ Y'.hom
    rw [reassoc_of% h]
    exact congrArg (Q.proj.left ≫ ·) (Over.w f))

theorem MapOver.map_changeBaseHom (m : MapOver ((Over.map b).map f) Q P) :
    (Over.map b).map m.changeBaseHom ≫ (changeBaseTotIso b P).hom =
      (changeBaseTotIso b Q).hom ≫ m.hom :=
  Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem MapOver.act_changeBaseHom (m : MapOver ((Over.map b).map f) Q P) :
    changeBaseAct b Q ≫ m.changeBaseHom =
      CartesianMonoidalCategory.lift (fst _ _ ≫ m.changeBaseHom) (snd _ _) ≫
        changeBaseAct b P := by
  apply hom_ext_changeBaseTot b P
  rw [map_lift_changeBaseAct, Functor.map_comp, Category.assoc, m.map_changeBaseHom,
    map_changeBaseAct_assoc, changeBaseActBase, Category.assoc, Category.assoc, m.act_hom,
    Functor.map_comp, Category.assoc, m.map_changeBaseHom, prodComparisonBase]
  simp only [comp_lift_assoc, whiskerRight_fst_assoc, whiskerRight_snd,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]

/-- **A map of torsors over a map over `B'`, as a map of the torsors over `B'`.** -/
def MapOver.changeBase (m : MapOver ((Over.map b).map f) Q P) :
    MapOver f (SchemeTorsor.changeBase b Q) (SchemeTorsor.changeBase b P) where
  hom := m.changeBaseHom
  isPullback := IsPullback.of_map (Over.forget B')
    (Over.OverMorphism.ext (congrArg CommaMorphism.left m.isPullback.w :))
    (m.isPullback.map (Over.forget B))
  act_hom := m.act_changeBaseHom

@[reassoc]
theorem MapOver.map_changeBase_hom (m : MapOver ((Over.map b).map f) Q P) :
    (Over.map b).map m.changeBase.hom ≫ (changeBaseTotal b P).hom =
      (changeBaseTotal b Q).hom ≫ m.hom :=
  m.map_changeBaseHom

@[simp]
theorem MapOver.changeBase_hom_left (m : MapOver ((Over.map b).map f) Q P) :
    m.changeBase.hom.left = m.hom.left :=
  rfl

/-- An isomorphism of torsors, as a map over the identity of `Y`. -/
def MapOver.ofIsoMap {P P' : SchemeTorsor G ((Over.map b).obj Y)} (e : P ≅ P') :
    MapOver ((Over.map b).map (𝟙 Y)) P P' :=
  (MapOver.ofIso e).compOver (MapOver.idMap P' rfl)
    ((Category.comp_id _).trans ((Over.map b).map_id Y).symm)

variable (b) in
/-- **Isomorphic torsors are isomorphic over `B'`.** -/
def changeBaseIso {P P' : SchemeTorsor G ((Over.map b).obj Y)} (e : P ≅ P') :
    changeBase b P ≅ changeBase b P' :=
  isoMk
    { hom := (MapOver.ofIsoMap e).changeBase.hom
      inv := (MapOver.ofIsoMap e.symm).changeBase.hom
      hom_inv_id := Over.OverMorphism.ext (show ((e.hom.hom ≫ 𝟙 _) ≫ e.inv.hom ≫ 𝟙 _).left = _ by
        rw [Category.comp_id, Category.comp_id, ← comp_hom, e.hom_inv_id]; rfl)
      inv_hom_id := Over.OverMorphism.ext (show ((e.inv.hom ≫ 𝟙 _) ≫ e.hom.hom ≫ 𝟙 _).left = _ by
        rw [Category.comp_id, Category.comp_id, ← comp_hom, e.inv_hom_id]; rfl) }
    ((MapOver.ofIsoMap e).changeBase.isPullback.w.trans (Category.comp_id _))
    (MapOver.ofIsoMap e).changeBase.act_hom

@[simp]
theorem changeBaseIso_hom_left {P P' : SchemeTorsor G ((Over.map b).obj Y)} (e : P ≅ P') :
    (changeBaseIso b e).hom.hom.left = e.hom.hom.left :=
  congrArg CommaMorphism.left (Category.comp_id e.hom.hom)

@[reassoc]
theorem map_changeBaseIso_hom {P P' : SchemeTorsor G ((Over.map b).obj Y)} (e : P ≅ P') :
    (Over.map b).map (changeBaseIso b e).hom.hom ≫ (changeBaseTotal b P').hom =
      (changeBaseTotal b P).hom ≫ e.hom.hom := by
  refine (MapOver.map_changeBaseHom (MapOver.ofIsoMap e)).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end AlgebraicGeometry.SchemeTorsor
