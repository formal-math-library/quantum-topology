import Canon.Lemmas.ClassicalLanglands.Torsor.BaseChange

/-!
# Torsors over a base change come from torsors over the base

A torsor under `G ×_B B'` on a scheme over `B'` is the change of base of exactly one torsor under
`G` on the same scheme over `B`, up to isomorphism, and maps of torsors correspond.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_changeBase_iso`: torsors over `B'` come from `B`.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_changeBase_eq`: so do their maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj CategoryTheory.Obj

namespace AlgebraicGeometry.SchemeTorsor

variable {B B' : Scheme.{u}} (b : B' ⟶ B) {G : Over B} {Y Y' : Over B'}

/-- A map to a scheme over `B'` makes its source one over `B'`. -/
def liftBase {T : Over B} {Z : Over B'} (x : T ⟶ (Over.map b).obj Z) : Over B' :=
  Over.mk (x.left ≫ Z.hom)

/-- The map, over `B'`. -/
def liftBaseHom {T : Over B} {Z : Over B'} (x : T ⟶ (Over.map b).obj Z) : liftBase b x ⟶ Z :=
  Over.homMk x.left

/-- The source is the same. -/
def liftBaseIso {T : Over B} {Z : Over B'} (x : T ⟶ (Over.map b).obj Z) :
    (Over.map b).obj (liftBase b x) ≅ T :=
  Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (Over.w x)).symm)

@[reassoc]
theorem liftBaseIso_inv_map {T : Over B} {Z : Over B'} (x : T ⟶ (Over.map b).obj Z) :
    (liftBaseIso b x).inv ≫ (Over.map b).map (liftBaseHom b x) = x :=
  Over.OverMorphism.ext (Category.id_comp _)

variable [GrpObj G] (P : SchemeTorsor ((Over.pullback b).obj G) Y)

/-- The action, over `B`. -/
def descendAct : (Over.map b).obj P.tot ⊗ G ⟶ (Over.map b).obj P.tot :=
  CategoryTheory.inv (prodComparisonBase b P.tot) ≫ (Over.map b).map P.act

/-- The action on a point. -/
theorem lift_map_descendAct {T : Over B'} (x : T ⟶ P.tot) (g : (Over.map b).obj T ⟶ G) :
    lift ((Over.map b).map x) g ≫ descendAct b P =
      (Over.map b).map (lift x ((Over.mapPullbackAdj b).homEquiv T G g) ≫ P.act) := by
  have h := map_lift_prodComparisonBase b x ((Over.mapPullbackAdj b).homEquiv T G g)
  rw [pointOfBaseChange, Equiv.symm_apply_apply] at h
  rw [← h, descendAct, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp]

/-- The action of `G`. -/
def descendAction : GrpObj.RightAction G ((Over.map b).obj P.tot) :=
  .ofPoints (descendAct b P)
    (fun {T} x => by
      rw [← cancel_epi (liftBaseIso b x).hom, comp_lift_assoc, MonObj.comp_one,
        show (liftBaseIso b x).hom ≫ x = (Over.map b).map (liftBaseHom b x) by
          rw [← Iso.eq_inv_comp, liftBaseIso_inv_map]]
      have h : (Over.mapPullbackAdj b).homEquiv _ G (1 : (Over.map b).obj (liftBase b x) ⟶ G) =
          1 := by
        rw [← pointOfBaseChange_one b (T := liftBase b x), pointOfBaseChange,
          Equiv.apply_symm_apply]
      rw [lift_map_descendAct, h, P.action.act_one_point])
    (fun {T} x g h => by
      rw [← cancel_epi (liftBaseIso b x).hom]
      simp only [comp_lift, ← Category.assoc, MonObj.comp_mul]
      rw [show (liftBaseIso b x).hom ≫ x = (Over.map b).map (liftBaseHom b x) by
        rw [← Iso.eq_inv_comp, liftBaseIso_inv_map]]
      have hmul : ∀ g' h' : (Over.map b).obj (liftBase b x) ⟶ G,
          (Over.mapPullbackAdj b).homEquiv _ G (g' * h') =
            (Over.mapPullbackAdj b).homEquiv _ G g' * (Over.mapPullbackAdj b).homEquiv _ G h' := by
        intro g' h'
        apply ((Over.mapPullbackAdj b).homEquiv _ G).symm.injective
        rw [Equiv.symm_apply_apply]
        exact ((pointOfBaseChange_mul b _ _).trans (congrArg₂ (· * ·)
          (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _))).symm
      rw [lift_map_descendAct, hmul, P.action.act_mul, lift_map_descendAct, lift_map_descendAct])

theorem descendAct_proj :
    descendAct b P ≫ (Over.map b).map P.proj = fst _ _ ≫ (Over.map b).map P.proj := by
  rw [← cancel_epi (prodComparisonBase b (G := G) P.tot), descendAct, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Functor.map_comp, P.act_proj, Functor.map_comp, prodComparisonBase,
    lift_fst_assoc]

/-- **The torsor over the base.** -/
def descendBase : SchemeTorsor G ((Over.map b).obj Y) where
  tot := (Over.map b).obj P.tot
  proj := (Over.map b).map P.proj
  action := descendAction b P
  act_proj := descendAct_proj b P
  isPullback := by
    have h : IsPullback ((Over.map b).map P.act) ((Over.map b).map (fst P.tot _))
        ((Over.map b).map P.proj) ((Over.map b).map P.proj) :=
      IsPullback.of_map (Over.forget B) (by rw [← Functor.map_comp, ← Functor.map_comp, P.act_proj])
        (P.isPullback.map (Over.forget B'))
    exact h.of_iso (asIso (prodComparisonBase b P.tot)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [descendAct, descendAction, GrpObj.RightAction.ofPoints])
      (by simp [prodComparisonBase]) (by simp) (by simp)
  flat := P.flat
  surjective := P.surjective
  locallyOfFinitePresentation := P.locallyOfFinitePresentation

/-- **Every torsor over `B'` comes from one over `B`.** -/
theorem exists_changeBase_iso :
    ∃ Q : SchemeTorsor G ((Over.map b).obj Y), Nonempty (changeBase b Q ≅ P) := by
  let e : (changeBase b (descendBase b P)).tot ≅ P.tot :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w P.proj).symm)
  refine ⟨descendBase b P, ⟨isoMk e (Over.OverMorphism.ext (Category.id_comp _)) ?_⟩⟩
  have h := map_lift_changeBaseAct b (descendBase b P)
    (fst (changeBaseTot b (descendBase b P)) _) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at h
  have hx : (Over.map b).map
      (fst (changeBaseTot b (descendBase b P)) ((Over.pullback b).obj G)) ≫
        (changeBaseTotIso b (descendBase b P)).hom =
      (Over.map b).map
        (fst (changeBaseTot b (descendBase b P)) ((Over.pullback b).obj G) ≫ e.hom) :=
    Over.OverMorphism.ext rfl
  rw [hx] at h
  have h' := lift_map_descendAct b P (fst (changeBaseTot b (descendBase b P)) _ ≫ e.hom)
    (pointOfBaseChange b (snd _ _))
  rw [pointOfBaseChange, Equiv.apply_symm_apply] at h'
  have h'' := congrArg CommaMorphism.left (h.trans h')
  exact Over.OverMorphism.ext h''

variable {b} {f : Y' ⟶ Y} {Q : SchemeTorsor G ((Over.map b).obj Y')}
  {R : SchemeTorsor G ((Over.map b).obj Y)}

/-- **Maps of torsors over `B'` are the changes of base of maps over `B`.** -/
theorem existsUnique_changeBase_eq (m : MapOver f (changeBase b Q) (changeBase b R)) :
    ∃! n : MapOver ((Over.map b).map f) Q R, n.changeBase = m := by
  let m₀ : changeBaseTot b Q ⟶ changeBaseTot b R := m.hom
  let q : Q.tot ⟶ R.tot :=
    (changeBaseTotIso b Q).inv ≫ (Over.map b).map m₀ ≫ (changeBaseTotIso b R).hom
  have hq : (changeBaseTotIso b Q).hom ≫ q =
      (Over.map b).map m₀ ≫ (changeBaseTotIso b R).hom := Iso.hom_inv_id_assoc _ _
  have hl : q.left = m.hom.left := (Category.id_comp _).trans (Category.comp_id _)
  have hact : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ R.act := by
    let κ := prodComparisonBase b (G := G) (changeBaseTot b Q) ≫ (changeBaseTotIso b Q).hom ▷ G
    rw [← cancel_epi κ]
    have hm₀ : changeBaseAct b Q ≫ m₀ = lift (fst _ _ ≫ m₀) (snd _ _) ≫ changeBaseAct b R :=
      m.act_hom
    have h₁ : κ ≫ Q.act ≫ q = (Over.map b).map (changeBaseAct b Q) ≫
        (Over.map b).map m₀ ≫ (changeBaseTotIso b R).hom := by
      rw [show κ ≫ Q.act ≫ q = changeBaseActBase b Q ≫ q by
        simp only [κ, changeBaseActBase, Category.assoc], ← map_changeBaseAct, Category.assoc]
      exact congrArg (_ ≫ ·) hq
    rw [h₁, ← Functor.map_comp_assoc, hm₀, map_lift_changeBaseAct]
    rw [comp_lift_assoc]
    refine congrArg (· ≫ R.act) (congrArg₂ lift ?_ ?_)
    · rw [show κ ≫ fst Q.tot G ≫ q = (Over.map b).map (fst (changeBaseTot b Q) _) ≫
        (changeBaseTotIso b Q).hom ≫ q from by simp [κ, prodComparisonBase], hq,
        Functor.map_comp, Category.assoc]
    · simp [κ, prodComparisonBase]
  have hproj : q ≫ R.proj = Q.proj ≫ (Over.map b).map f :=
    Over.OverMorphism.ext ((congrArg (· ≫ R.proj.left) hl).trans
      (congrArg CommaMorphism.left m.isPullback.w :))
  refine ⟨⟨q, ?_, hact⟩, MapOver.ext (Over.OverMorphism.ext hl),
    fun n hn => MapOver.ext (Over.OverMorphism.ext ?_)⟩
  · refine IsPullback.of_map (Over.forget B) hproj ?_
    change IsPullback q.left Q.proj.left R.proj.left f.left
    rw [hl]
    exact m.isPullback.map (Over.forget B')
  · rw [hl, ← hn]
    rfl

end AlgebraicGeometry.SchemeTorsor
