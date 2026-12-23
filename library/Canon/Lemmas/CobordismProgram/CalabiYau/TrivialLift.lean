import Canon.Lemmas.CobordismProgram.CalabiYau.Endpoints
import Canon.Lemmas.CobordismProgram.CalabiYau.EvalValues
import Canon.Lemmas.CobordismProgram.CalabiYau.ZeroLift
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.UnitCell

/-!
# The lifts of natural transformations and of the trivial theories

For a theory given by a natural transformation all the paths that
`CobordismProgram.IsCutDiscValue` composes are constant, so its value on a disc with a cut circle
is the image of the disc.  For the theory constant at a unit this is the identity of the identity
of the unit, the counit of the adjunction of that identity with itself, in every target.

## Main definitions

* `CobordismProgram.labelledObj Y c`: an object with itself as label.

## Main results

* `CobordismProgram.isCutDiscValue_ofNatTrans`
* `CobordismProgram.isCounitLift_unit`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

/-- The path of a natural transformation on an arrow is constant. -/
theorem pathMap_evalEdge_ofNatTrans {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    (η : F ⟶ G) {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) :
    pathMap ((evalEdge α x).app _ (coherentNat.ofNatTrans η)) =
      SSet.const ((η.app d').app _ ((F.map α).app _ x)) := by
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun t => ?_)
  show (η.app d').app q ((F.map (ComposableArrows.mk₁ α).hom).app q (F.obj d |>.map _ x)) =
    (G.obj d').map _ ((η.app d').app _ ((F.map α).app _ x))
  refine Eq.trans ?_ (NatTrans.naturality_apply (η.app d') _ _)
  refine congrArg ((η.app d').app q) ?_
  exact NatTrans.naturality_apply (F.map α) _ x

/-- The arrow along a constant path is the identity. -/
theorem pathHoArrow_const (S : SimplicialObject SSet.{0}) (z : (S _⦋0⦌) _⦋0⦌) :
    pathHoArrow S (SSet.const z) = HoArrow.id z := by
  have h : ∀ i, SSet.yonedaEquiv (intervalVertex i ≫ (SSet.const z : Δ[1] ⟶ S _⦋0⦌)) = z :=
    fun i => (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _)
  have key : ∀ (a b : (S _⦋0⦌) _⦋0⦌) (ha : a = z) (hb : b = z) h₁ h₂ h₃ h₄,
      (⟨a, b, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S (x := a) (y := b)
        ((S.σ 0).app (op ⦋0⦌) a) (SSet.const a) (SSet.const z) h₁ h₂ h₃ h₄))⟩ : HoArrow S) =
        HoArrow.id z := by
    rintro a b rfl rfl h₁ h₂ h₃ h₄
    rw [mapSpace.yonedaEquiv_pathPoint_const S _ (mapSpace.edgeSource_σ S b)
      (mapSpace.edgeTarget_σ S b), ← mapSpace.idPoint_eq_point]
    rfl
  exact key _ _ (h 0) (h 1) _ _ _ _

/-- The arrow along the image of a constant path is the identity. -/
theorem pathHoArrow_const_comp (S : SimplicialObject SSet.{0}) {Z : SSet.{0}} (z : Z _⦋0⦌)
    (f : Z ⟶ S _⦋0⦌) :
    pathHoArrow S ((SSet.const z : Δ[1] ⟶ Z) ≫ f) = HoArrow.id (f.app _ z) :=
  (congrArg (pathHoArrow S) (SSet.const_comp z f)).trans (pathHoArrow_const S _)

variable (Y : NUpleSimplicialSpace.{0} (1 + 1))

/-- An object, in the level `(0, 0)` of the levels. -/
def objPoint (c : Y.Obj) : ((pairLevels Y _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  (Y.map (toZero ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌))).op).app _ c

/-- Every restriction of an object in the level `(0, 0)` is the restriction of the object. -/
theorem objPoint_map (c : Y.Obj) {j : (Fin (1 + 1) → SimplexCategory)ᵒᵖ}
    (g : op ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌)) ⟶ j) (h : op (zeroIndex (1 + 1)) ⟶ j) :
    (Y.map g).app _ (objPoint Y c) = (Y.map h).app _ c := by
  have e : h = (toZero ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌))).op ≫ g :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  rw [e, Y.map_comp]
  rfl

/-- An object with itself as label. -/
def labelledObj (c : Y.Obj) : (((twoObjects Y fun _ => c) _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.const (objPoint Y c))
    (b := SSet.const (fun _ => (0 : Fin 2))) (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => funext fun v => ?_)
      show (Y.map _).app d ((Y.obj _).map _ (objPoint Y c)) = (Y.obj _).map _ _
      refine (NatTrans.naturality_apply (Y.map _) _ _).trans (congrArg ((Y.obj _).map _) ?_)
      exact objPoint_map Y c _ _))

/-- Forgetting the label gives the object back. -/
theorem labelledObj_fst (c : Y.Obj) :
    (((twoObjectsFst Y fun _ => c).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (labelledObj Y c) =
      objPoint Y c := by
  rw [twoObjectsFst_app_app]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans ?_
  exact SSet.yonedaEquiv_const _

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hC : IsSymmetricMonoidalComplete C)
  (α : ncPart E ⟶ C)

/-- The one-dimensional theory of the lift of a natural transformation is natural. -/
theorem evalDiscs_theory_ofNatTrans :
    ∃ θ : objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (C ⋙ truncation 1 1),
      (circleLifts.theory E C hC).app _ ((evalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans α)) =
        coherentNat.ofNatTrans θ := by
  refine ⟨?w, (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    (symmMonoidalFun.ofNatTrans α))
    (pullback.lift_snd _ _ _ : evalDiscs E C hC ≫
      circleLifts.theory E C hC = theoryRestrict E C)).trans
      ?_⟩
  show (coherentNat.precomp (fst _ _ : objectsDiagram (oneDimensional E) ⟶ _) _).app _
    ((coherentNat.reindex lowIndex _ _).app _
      ((coherentNat.precomp (oneCell (ncPart E)) _).app _ (coherentNat.ofNatTrans _))) = _
  rw [coherentNat.precomp_ofNatTrans, reindex_ofNatTrans]
  exact coherentNat.precomp_ofNatTrans (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
    (fst _ _ : objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) _

/-- The family of the lift of a natural transformation is natural. -/
theorem evalDiscs_family_ofNatTrans :
    ∃ θ : (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}) ⟶
        unitalCellIndex ⋙ Functor.uncurry.obj C,
      (circleLifts.family E C hC).app _ ((evalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans α)) =
        coherentNat.ofNatTrans θ := by
  refine ⟨?w, (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    (symmMonoidalFun.ofNatTrans α))
    (pullback.lift_fst _ _ _ : evalDiscs E C hC ≫ circleLifts.family E C hC = discValues E C)).trans
      ?_⟩
  show (coherentNat.precomp (roundDiscFaces E) _).app _
    ((coherentNat.reindex unitalCellIndex _ _).app _
      ((coherentNat.precomp (oneCell (ncPart E)) _).app _ (coherentNat.ofNatTrans _))) = _
  rw [coherentNat.precomp_ofNatTrans, reindex_ofNatTrans]
  exact coherentNat.precomp_ofNatTrans (roundDiscFaces E) _

variable {E C}

/-- On a disc with a cut circle the value of the lift of a natural transformation is the image of
the disc: the identifications that it gives are identities. -/
theorem isCutDiscValue_ofNatTrans (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (hcut : IsCircleCut E k T) :
    IsCutDiscValue E C hC ((evalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans α)) k T
      (HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        (((α.app (1 : ℕ)).app cellTop.2).app _ k.1))) := by
  let x := (evalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans α)
  obtain ⟨θ, hθ⟩ := evalDiscs_theory_ofNatTrans E C hC α
  obtain ⟨η, hη⟩ := evalDiscs_family_ofNatTrans E C hC α
  have he : (coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
        (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k).app _
        ((circleLifts.family E C hC).app _ x) = ((α.app (1 : ℕ)).app cellTop.2).app _ k.1 := by
    refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (symmMonoidalFun.ofNatTrans α)) (evalDiscs_family_evalAt E C hC cTop k)).trans ?_
    refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
    have htop : topHom cTop = 𝟙 cellTop := Prod.ext rfl (squareIndex.map_id _)
    refine congrArg (((α.app (1 : ℕ)).app cellTop.2).app (op ⦋0⦌)) ?_
    show ((Functor.uncurry.obj (ncPart E)).map (topHom cTop)).app (op ⦋0⦌) k.1 = k.1
    rw [htop, CategoryTheory.Functor.map_id]
    rfl
  have h₂ := discEdge_source E C k ((circleLifts.family E C hC).app _ x)
  have h₁ := congrArg (((C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op).app (op ⦋0⦌))
    (circlePath_target E C hC x k T hcut.1)
  rw [← intervalVertex_pathMap, ← intervalVertex_pathMap] at h₁
  simp only [IsCutDiscValue]
  rw [← he]
  have hc : ∀ (Z : SSet.{0}) (P : (pathSpace Z) _⦋0⦌) (z : Z _⦋0⦌), pathMap P = SSet.const z →
      ∀ i, SSet.yonedaEquiv (intervalVertex i ≫ pathMap P) = z := fun Z P z e i => by
    rw [e, SSet.comp_const, SSet.yonedaEquiv_const]
  rw [hθ, hη] at h₁
  rw [hη] at h₂
  rw [hc _ _ _ (pathMap_evalEdge_ofNatTrans _ _ _) 1,
    hc _ _ _ (pathMap_evalEdge_ofNatTrans _ _ _) 1]
    at h₁
  refine ⟨hcut, HoArrow.id (edgeSource (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) _), ?_,
    HoArrow.isComposite_id_ofEdge _⟩
  rw [hθ, hη, pathMap_evalEdge_ofNatTrans, pathMap_evalEdge_ofNatTrans]
  erw [pathHoArrow_const_comp, pathHoArrow_const_comp]
  have h₃ := h₂.trans ((yonedaEquiv_pathMap_comp _ _ _).trans (congrArg
      (((C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op).app (op ⦋0⦌))
      ((intervalVertex_pathMap _ 0).symm.trans
        (hc _ _ _ (pathMap_evalEdge_ofNatTrans η topArrow k) 0))))
  erw [h₃, ← h₁]
  exact HoArrow.isComposite_id _

/-- The restrictions of the object of a unit are its unit cells. -/
theorem objPoint_unitCell (u : (C.obj (0 : ℕ)).Obj) {j : (Fin (1 + 1) → SimplexCategory)ᵒᵖ}
    (g : op ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌)) ⟶ j) :
    ((C.obj (1 : ℕ)).map g).app _
        (objPoint _ (unitCell C u (1 : ℕ) (op (zeroIndex (1 + 1))))) = unitCell C u (1 : ℕ) j :=
  (objPoint_map _ _ g (toZero j.unop).op).trans (unitCell_map_level C u (1 : ℕ) _)

/-- A degenerate 2-cell on an object is the identity of the identity of the object. -/
theorem id_degenerateSimplex_eq (u : (C.obj (0 : ℕ)).Obj) :
    HoArrow.id (degenerateSimplex (pairLevels (C.obj (1 : ℕ))) 1
        (objPoint _ (unitCell C u (1 : ℕ) (op (zeroIndex (1 + 1)))))) =
      HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        (unitCell C u (1 : ℕ) cellTop.2)) := by
  rw [HoArrow.id_eq_ofEdge]
  refine congrArg HoArrow.ofEdge ?_
  refine (congrArg _ (objPoint_unitCell u _)).trans
    ((unitCell_map_level C u (1 : ℕ) _).trans (Eq.symm ?_))
  exact unitCell_map_level C u (1 : ℕ) _

/-- The theory constant at a unit gives a Calabi–Yau object of every target: the identity of the
identity of the unit is the counit of the adjunction of that identity with itself. -/
theorem isCounitLift_unit (u : (C.obj (0 : ℕ)).Obj) :
    IsCounitLift E C hC ((evalDiscs E C hC).app _
      (symmMonoidalFun.ofNatTrans (unitTransFrom (ncPart E) C u))) := by
  intro k T hcut
  let Y := C.obj (1 : ℕ)
  let c : Y.Obj := unitCell C u (1 : ℕ) (op (zeroIndex (1 + 1)))
  let p := degenerateSimplex (twoObjects Y fun _ => c) 1 (labelledObj Y c)
  have hp : ∀ n, (((twoObjectsFst Y fun _ => c).app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (degenerateSimplex (twoObjects Y fun _ => c) n (labelledObj Y c)) =
        degenerateSimplex (pairLevels Y) n (objPoint Y c) := fun n =>
    (congrArg (fun t => (ConcreteCategory.hom ((t.app (op ⦋0⦌)).app (op ⦋0⦌))) (labelledObj Y c))
      ((twoObjectsFst Y fun _ => c).naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)).trans
      (congrArg (((pairLevels Y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
        |>.app (op ⦋0⦌)) (labelledObj_fst Y c))
  have ht : cutValue E C hC ((evalDiscs E C hC).app _
      (symmMonoidalFun.ofNatTrans (unitTransFrom (ncPart E) C u))) T =
        degenerateSimplex (pairLevels Y) 2 (objPoint Y c) := by
    refine (congrArg ((Y.map (relabelLow ⦋2⦌).op).app _)
      (((congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
        (symmMonoidalFun.ofNatTrans (unitTransFrom (ncPart E) C u)))
        (evalDiscs_theory_evalAt E C hC (op fun _ => ⦋2⦌) T)).trans
        (coherentNat.evalAt_ofNatTrans _ _ _)).trans
          (unitTransFrom_app_app (ncPart E) C u (1 : ℕ) _ T))).trans ?_
    exact (unitCell_map_level C u (1 : ℕ) _).trans (objPoint_unitCell u _).symm
  have hv := isCutDiscValue_ofNatTrans hC (unitTransFrom (ncPart E) C u) k T hcut
  erw [unitTransFrom_app_app, ← id_degenerateSimplex_eq] at hv
  refine ⟨_, HoArrow.id (degenerateSimplex (pairLevels Y) 1 (objPoint Y c)),
    HoArrow.id (degenerateSimplex (pairLevels Y) 1 (objPoint Y c)), hv, HoArrow.isIso_id _,
    HoArrow.isComposite_id _, ?_, fun _ => c, _, _, _,
    HoArrow.id (degenerateSimplex (pairLevels Y) 2 (objPoint Y c)),
    HoArrow.id (degenerateSimplex (pairLevels Y) 1 (objPoint Y c)),
    unitCounitCellOf_degenerateSimplex (labelledObj Y c), HoArrow.isIso_id _, ?_, ?_, ?_, ?_⟩
  · rw [HoArrow.tgt_id, ht]
    exact (map_degenerateSimplex (pairLevels Y) (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl)
      (objPoint Y c)).symm
  · rw [triangleOf_degenerateSimplex, HoArrow.src_id]
    exact (hp 2).symm
  · rw [HoArrow.tgt_id, ht]
  · rw [HoArrow.map_id_arrow]
    erw [map_degenerateSimplex (pairLevels Y) (SimplexCategory.δ 1) (objPoint Y c)]
    exact HoArrow.isComposite_id _
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, hp 1]
    erw [map_degenerateSimplex (pairLevels Y) (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl)
      (objPoint Y c)]
    exact HoArrow.isComposite_id _

end CobordismProgram
