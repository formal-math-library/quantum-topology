/-
The corner of a horizontal edge out of a degenerate start, and its cell of the base.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.RowEvaluation
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathSpace

/-!
# The first sides forget

A horizontal edge of a décalage is a cell with two steps in the first direction, and it lies
over its last face.  When its first face is pinned to a degenerate point the other two faces
agree up to homotopy, naturally in the grid, so the value at the end of the edge is the value of
its cell of the base.

## Main results

* `FusionFieldTheory.sameClass_faces_of_degenerate`: **the faces of a degenerate first face.**
* `FusionFieldTheory.CosliceTwo.sameClass_edge_forget`: **the end of an edge is its row.**
* `FusionFieldTheory.CosliceTwo.sameClass_edgeModel_forget`: the same in the replacements.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {X₀ X₁ X₂ : J ⥤ SSet.{0}}

/-- **The faces of a degenerate first face**: in a composable pair whose first part is pinned to
the degenerate of a point, the composite is the second part up to homotopy. -/
theorem sameClass_faces_of_degenerate (hY : Canon.IsInjectivelyFibrant X₁)
    (h₀ : ∀ j, SSet.KanComplex (X₀.obj j)) (h₂ : ∀ j, SSet.KanComplex (X₂.obj j))
    {d₀ d₁ d₂ : X₂ ⟶ X₁} {s : X₁ ⟶ X₂} {v₀ v₁ : X₁ ⟶ X₀} {t : X₀ ⟶ X₁}
    (hs₀ : s ≫ d₀ = 𝟙 X₁) (hs₁ : s ≫ d₁ = 𝟙 X₁) (hs₂ : s ≫ d₂ = v₀ ≫ t) (ht : t ≫ v₁ = 𝟙 X₀)
    (hsq : ∀ j, IsHomotopyPullback (d₂.app j) (d₀.app j) (v₁.app j) (v₀.app j))
    (x : 𝟙_ (J ⥤ SSet.{0}) ⟶ X₀) :
    SameClass (hoPullbackFunctor.fst d₂ (x ≫ t) ≫ d₀)
      (hoPullbackFunctor.fst d₂ (x ≫ t) ≫ d₁) := by
  have hw : d₂ ≫ v₁ = d₀ ≫ v₀ := NatTrans.ext (funext fun j ↦ (hsq j).w)
  let σ : hoPullbackFunctor v₀ x ⟶ hoPullbackFunctor d₂ (x ≫ t) :=
    hoPullbackFunctor.map s (𝟙 _) t hs₂.symm (Category.id_comp _).symm
  have e : ∀ d : X₂ ⟶ X₁, s ≫ d = 𝟙 X₁ →
      σ ≫ hoPullbackFunctor.fst d₂ (x ≫ t) ≫ d = hoPullbackFunctor.fst v₀ x := fun d hd ↦ by
    rw [← Category.assoc, hoPullbackFunctor.map_fst, Category.assoc, hd, Category.comp_id]
  refine sameClass_of_precomp hY (i := σ) (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 ?_)
    (congrArg (fun f ↦ SSet.π₀.mk (Canon.mapSpace.ofHom f)) ((e d₀ hs₀).trans (e d₁ hs₁).symm))
  have := h₀ j; have := hY.kanComplex_obj j; have := h₂ j
  have : SSet.KanComplex ((𝟙_ (J ⥤ SSet.{0})).obj j) := by
    exact inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))
  have hx : (x ≫ t).app j ≫ v₁.app j = 𝟙 _ ≫ x.app j := by
    refine (Category.assoc _ _ _).trans
      ((congrArg (x.app j ≫ ·) (NatTrans.congr_app ht j)).trans ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine IsWeakEquivalence.of_comp_right
    (CosliceTwo.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
      ((isHomotopyPullback_flip_iff _ _ _ _).1 (hsq j)) hx) ?_
  refine (congrArg IsWeakEquivalence ?_).mpr (isWeakEquivalence_id _)
  have g₁ : v₀.app j ≫ t.app j = s.app j ≫ d₂.app j := (NatTrans.congr_app hs₂ j).symm
  have g₂ : x.app j ≫ t.app j = 𝟙 _ ≫ (x ≫ t).app j := (Category.id_comp _).symm
  refine Eq.trans (b := hoPullback.map (s.app j) (𝟙 _) (t.app j) g₁ g₂ ≫
    hoPullback.map (d₀.app j) (𝟙 _) (v₁.app j) (NatTrans.congr_app hw j) hx) rfl ?_
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    ((hoPullback.map_congr _ _ (NatTrans.congr_app hs₀ j) (Category.comp_id _)
      (NatTrans.congr_app ht j)).trans (hoPullback.map_id _ _))

/-- A comparison on a pinned diagram moves along paths of the pinned point. -/
theorem sameClass_pinned_of_path {Y : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y)
    (hK : ∀ j, SSet.KanComplex (X₁.obj j)) (h₂ : ∀ j, SSet.KanComplex (X₂.obj j)) {d : X₂ ⟶ X₁}
    {f g : X₂ ⟶ Y} (γ : 𝟙_ (J ⥤ SSet.{0}) ⟶ Canon.pathDiagram X₁)
    (h : SameClass (hoPullbackFunctor.fst d (γ ≫ Canon.pathDiagram.eval X₁ 1) ≫ f)
      (hoPullbackFunctor.fst d (γ ≫ Canon.pathDiagram.eval X₁ 1) ≫ g)) :
    SameClass (hoPullbackFunctor.fst d (γ ≫ Canon.pathDiagram.eval X₁ 0) ≫ f)
      (hoPullbackFunctor.fst d (γ ≫ Canon.pathDiagram.eval X₁ 0) ≫ g) := by
  let E := hoPullbackFunctor (d ≫ constPaths X₁) γ
  let ev : ∀ i : Fin 2, E ⟶ hoPullbackFunctor d (γ ≫ Canon.pathDiagram.eval X₁ i) := fun i ↦
    hoPullbackFunctor.map (𝟙 _) (𝟙 _) (Canon.pathDiagram.eval X₁ i)
      (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.id_comp])
      (Category.id_comp _).symm
  have e : ∀ i (k : X₂ ⟶ Y), ev i ≫ hoPullbackFunctor.fst d _ ≫ k =
      hoPullbackFunctor.fst (d ≫ constPaths X₁) γ ≫ k := fun i k ↦ by
    rw [← Category.assoc, hoPullbackFunctor.map_fst, Category.comp_id]
  refine sameClass_of_precomp hY (i := ev 0) (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 ?_) ?_
  · have := hK j; have := h₂ j
    have : SSet.KanComplex ((Canon.pathDiagram X₁).obj j) := kanComplex_pathSpace (X₁.obj j)
    have : SSet.KanComplex ((𝟙_ (J ⥤ SSet.{0})).obj j) :=
      inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) ((Bridge.isWeakEquivalence_iff _).1
        (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hK 0 j))
      ((Category.assoc _ _ _).trans ((congrArg (d.app j ≫ ·)
        (NatTrans.congr_app (constPaths_eval X₁ 0) j)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
      (Category.id_comp _).symm
  · have h' := Canon.mapSpace.π₀_mk_ofHom_comp_left (ev 1) h
    rw [e, e] at h'
    rw [e, e]
    exact h'

namespace CosliceTwo

/-- A comparison on a pinned diagram only depends on the component of the pinned point. -/
theorem sameClass_pinned_of_π₀_eq {Y H F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) (hH : ∀ q, SSet.KanComplex (H.obj q))
    (hF : ∀ q, SSet.KanComplex (F.obj q)) {d : F ⟶ H} {f g : F ⟶ Y}
    {x x' : (H.obj (op (zeroIndex 2))) _⦋0⦌} (hx : SSet.π₀.mk x = SSet.π₀.mk x')
    (h : SameClass (hoPullbackFunctor.fst d (pointMapOf H x') ≫ f)
      (hoPullbackFunctor.fst d (pointMapOf H x') ≫ g)) :
    SameClass (hoPullbackFunctor.fst d (pointMapOf H x) ≫ f)
      (hoPullbackFunctor.fst d (pointMapOf H x) ≫ g) := by
  have := hH (op (zeroIndex 2))
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq hx
  obtain ⟨c, hc₀, hc₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  let p : ((Canon.pathDiagram H).obj (op (zeroIndex 2))) _⦋0⦌ :=
    c.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hp : ∀ (i : Fin 2) {z : (H.obj (op (zeroIndex 2))) _⦋0⦌},
      c ≫ pathSpace.ev _ i = SSet.const z →
        ((Canon.pathDiagram.eval H i).app _).app (op ⦋0⦌) p = z :=
    fun i _ h ↦ (congrArg (fun t ↦ t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h).trans
      (const_app_vertex _ _)
  rw [← hp 1 hc₁, ← pointMapOf_comp] at h
  have key := sameClass_pinned_of_path hY hH hF _ h
  rw [pointMapOf_comp, hp 0 hc₀] at key
  exact key

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The places with one grid, along the steps of the first direction. -/
def stepLine (q : Fin 2 → SimplexCategory) : SimplexCategory ⥤ (Fin 3 → SimplexCategory) where
  obj a := (stepPlace a).obj q
  map θ := fun i ↦ match i with
    | 0 => θ
    | 1 => 𝟙 (q 1)
    | 2 => 𝟙 (q 0)
  map_id a := by funext i; fin_cases i <;> rfl
  map_comp θ θ' := by funext i; fin_cases i <;> simp <;> rfl

/-- An operator of the first direction on the cells. -/
def stepMove {a a' : SimplexCategory} (θ : a ⟶ a') : stepCells Z m a' ⟶ stepCells Z m a where
  app q := Z.map (placeMap m ((stepLine q.unop).map θ))
  naturality q q' u := by
    refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The operators compose. -/
theorem stepMove_comp {a a' a'' : SimplexCategory} (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    stepMove Z m θ' ≫ stepMove Z m θ = stepMove Z m (θ ≫ θ') :=
  NatTrans.ext (funext fun q ↦ (Z.map_comp _ _).symm.trans (congrArg Z.map
    (Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj
      ((stepLine q.unop).map_comp θ θ').symm))))

/-- The identity operator. -/
theorem stepMove_id (a : SimplexCategory) : stepMove Z m (𝟙 a) = 𝟙 (stepCells Z m a) :=
  NatTrans.ext (funext fun q ↦ (congrArg (fun v ↦ Z.map (placeMap m v))
    ((stepLine q.unop).map_id a)).trans (Z.map_id _))

/-- Values along chains commute with the operators. -/
theorem chainValue_stepMove {p : Fin 2 → SimplexCategory} {a a' : SimplexCategory} (θ : a ⟶ a')
    (s : a' ⟶ shiftUp.obj (p 0)) (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ p 1) :
    chainValue Z m s q c ≫ (stepMove Z m θ).app q = chainValue Z m (θ ≫ s) q c := by
  refine (Category.assoc _ _ _).trans (congrArg (shiftCell Z m p q ≫ ·)
    ((gridCellValue_map Z m _ _ _).trans (congrArg₂ (gridCellValue Z m) ?_ ?_))) <;>
  funext i <;> fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

variable {Z}

/-- The Segal square of two steps in the first direction. -/
theorem isHomotopyPullback_stepFaces (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((stepMove Z m (SimplexCategory.δ (2 : Fin 3))).app q)
      ((stepMove Z m (SimplexCategory.δ (0 : Fin 3))).app q)
      ((stepMove Z m (SimplexCategory.δ (0 : Fin 2))).app q)
      ((stepMove Z m (SimplexCategory.δ (1 : Fin 2))).app q) := by
  let k := (stepPlace ⦋0⦌).obj q.unop
  have h : IsSegalSpace ((stepLine q.unop).op ⋙ Prod.sectR (C := Canon.SegalGamma)
      (HigherCat.Bridge.toCanonGamma.obj (m : SegalGamma)) _ ⋙ Z) :=
    (Bridge.isNUpleSegal_of_canon (hZ.isComplete m).toIsNUpleSegalSpace (0 : Fin 3) k).of_iso
      (Functor.isoWhiskerRight (NatIso.op (NatIso.ofComponents (F := stepLine q.unop)
        (G := sliceFunctor (0 : Fin 3) k) (fun a ↦ Pi.isoMk fun j ↦ match j with
          | 0 => Iso.refl _
          | 1 => Iso.refl _
          | 2 => Iso.refl _) fun u ↦ by funext j; fin_cases j <;> rfl)) _)
  exact SegalComposition.isHomotopyPullback_face h

/-- In the cells of a fibrant target, with the first face pinned to a degenerate point, the other
two faces agree up to homotopy. -/
theorem sameClass_stepFaces (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    {y : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hy : SSet.π₀.mk y = SSet.π₀.mk
      (((stepMove Z m (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let E := hoPullbackFunctor (stepMove Z m (SimplexCategory.δ (2 : Fin 3))) (pointMapOf _ y)
    SameClass ((hoPullbackFunctor.fst _ _ : E ⟶ _) ≫ stepMove Z m (SimplexCategory.δ (0 : Fin 3)))
      ((hoPullbackFunctor.fst _ _ : E ⟶ _) ≫ stepMove Z m (SimplexCategory.δ (1 : Fin 3))) := by
  have hY := isInjectivelyFibrant_stepCells m hZ' ⦋1⦌
  have hK := fun n q ↦ (isInjectivelyFibrant_stepCells m hZ' n).kanComplex_obj q
  have hmove : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (θ' : b ⟶ a) (h : θ ≫ θ' = 𝟙 a),
      stepMove Z m θ' ≫ stepMove Z m θ = 𝟙 _ := fun θ θ' h ↦ by
    rw [stepMove_comp, h, stepMove_id]
  have key := sameClass_faces_of_degenerate hY (hK ⦋0⦌) (hK ⦋2⦌)
    (d₀ := stepMove Z m (SimplexCategory.δ (0 : Fin 3)))
    (d₁ := stepMove Z m (SimplexCategory.δ (1 : Fin 3)))
    (d₂ := stepMove Z m (SimplexCategory.δ (2 : Fin 3)))
    (s := stepMove Z m (SimplexCategory.σ (0 : Fin 2)))
    (v₀ := stepMove Z m (SimplexCategory.δ (1 : Fin 2)))
    (v₁ := stepMove Z m (SimplexCategory.δ (0 : Fin 2)))
    (t := stepMove Z m (SimplexCategory.σ (0 : Fin 1)))
    (hmove _ _ (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))))
    (hmove _ _ (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))))
    (by rw [stepMove_comp, stepMove_comp]; congr 1; ext i; fin_cases i <;> rfl)
    (hmove _ _ (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1))))
    (isHomotopyPullback_stepFaces m hZ) (pointMapOf _ u)
  rw [pointMapOf_comp] at key
  exact sameClass_pinned_of_π₀_eq hY (hK ⦋1⦌) (hK ⦋2⦌) hy key

section Edge

variable (Z)

/-- The place of a horizontal edge. -/
abbrev edgeShape : Fin 2 → SimplexCategory :=
  pairIndex ⦋1⦌ ⦋0⦌

/-- The cell with two steps of a horizontal edge. -/
def edgeCell : gridDecalage Z m edgeShape ⟶ stepCells Z m ⦋2⦌ where
  app q := chainValue Z m (p := edgeShape) (𝟙 ⦋2⦌) q (SimplexCategory.const (q.unop 1) ⦋0⦌ 0)
  naturality q q' u := by
    exact (congrArg (fun c ↦ (gridDecalage Z m edgeShape).map u ≫
      chainValue Z m (p := edgeShape) (𝟙 ⦋2⦌) q' c)
        (SimplexCategory.isTerminalZero.hom_ext _ _)).trans
          (map_chainValue Z m (p := edgeShape) (𝟙 ⦋2⦌) u
            (SimplexCategory.const (q.unop 1) ⦋0⦌ 0))

/-- An end of a horizontal edge in the décalage. -/
abbrev edgeEnd (e : Fin 2) : gridDecalage Z m edgeShape ⟶ gridDecalage Z m (sidePlace ⦋0⦌) :=
  gridDecalageMove Z m (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌))

/-- The value at an end is a face of the cell. -/
theorem edgeEnd_pointValue (e : Fin 2) (i : Fin 3)
    (h : SimplexCategory.δ i = shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) :
    edgeEnd Z m e ≫ pointValue Z m = edgeCell Z m ≫ stepMove Z m (SimplexCategory.δ i) :=
  NatTrans.ext (funext fun q ↦ (move_chainValue Z m
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌)) (𝟙 ⦋1⦌) q
      (SimplexCategory.const (q.unop 1) ⦋0⦌ 0)).trans
    (Eq.trans (congrArg₂ (fun t c ↦ chainValue Z m (p := edgeShape) t q c)
        ((Category.id_comp _).trans (h.symm.trans (Category.comp_id _).symm))
        (Category.comp_id _))
      (chainValue_stepMove Z m _ _ q _).symm))

/-- The cells of the first row with one step, over the grids. -/
abbrev edgeRows : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  gridPower Z ⋙ rowsConstant ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
    (evaluation _ _).obj (op edgeShape)

/-- A horizontal edge lies over its cell of the first row. -/
def edgeProj : gridDecalage Z m edgeShape ⟶ edgeRows Z m :=
  Functor.whiskerLeft (gridPower Z) (Functor.whiskerRight decalageProjNat
    ((evaluation _ _).obj (m : SegalGamma) ⋙ (evaluation _ _).obj (op edgeShape)))

/-- The cells of the first row read as cells of the target. -/
def edgeRowValue : edgeRows Z m ⟶ stepCells Z m ⦋1⦌ where
  app q := ((((rowEval Z).app q).app (m : SegalGamma)).app (op fun _ ↦ ⦋1⦌))
  naturality q q' u := by
    have h := congrArg (fun t ↦ (t.app (m : SegalGamma)).app (op fun _ ↦ ⦋1⦌))
      ((rowEval Z).naturality u)
    refine h.trans (congrArg (_ ≫ ·) (congrArg Z.map ?_))
    exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))

/-- The paths of horizontal edges, read as cells of the target. -/
def edgePath : gridDecalage Z m edgeShape ⟶ Canon.pathDiagram (stepCells Z m ⦋1⦌) where
  app q := hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app _)
      ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _) ≫
    (ihom Δ[1]).map (fst _ _ ≫ (edgeRowValue Z m).app q)
  naturality q q' u := by
    let t : (gridPower Z).obj q ⟶ (gridPower Z).obj q' := (gridPower Z).map u
    let d : CobordismLow.Local.Index 2 := ((m : SegalGamma), op edgeShape)
    let g : (Codiagonal.cellsAt ((gridPower Z).obj q) (𝟭 _) ⊗
        Codiagonal.cellsAt ((gridPower Z).obj q) Codiagonal.colLevels).obj d ⟶
        (Codiagonal.cellsAt ((gridPower Z).obj q') (𝟭 _) ⊗
          Codiagonal.cellsAt ((gridPower Z).obj q') Codiagonal.colLevels).obj d :=
      (t.app (m : SegalGamma)).app (op edgeShape) ⊗ₘ
        (t.app (m : SegalGamma)).app (op (Codiagonal.colLevels.obj edgeShape))
    have hg : g ≫ (fst _ _ ≫ (edgeRowValue Z m).app q') =
        (fst _ _ ≫ (edgeRowValue Z m).app q) ≫ (stepCells Z m ⦋1⦌).map u :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (CartesianMonoidalCategory.tensorHom_fst _ _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((edgeRowValue Z m).naturality u)).trans (Category.assoc _ _ _).symm)))
    have hp : (gridDecalage Z m edgeShape).map u ≫
        hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q')).app d)
          ((Codiagonal.unitLeg ((gridPower Z).obj q')).app d) =
        hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app d)
          ((Codiagonal.unitLeg ((gridPower Z).obj q)).app d) ≫ (ihom Δ[1]).map g :=
      hoPullback.map_path _ _ _ (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf t) d)
        (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf t) d)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
    exact ((ihom Δ[1]).map_comp _ _).symm.trans
      ((congrArg (ihom Δ[1]).map hg).trans ((ihom Δ[1]).map_comp _ _))

/-- The ends of the paths of edges, evaluated. -/
theorem edgePath_eval (e : Fin 2) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (edgePath Z m ≫ Canon.pathDiagram.eval _ e).app q =
      hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app _)
          ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _) ≫
        pathSpace.ev _ e ≫ fst _ _ ≫ (edgeRowValue Z m).app q :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Canon.ihom_map_evalVertex (fst _ _ ≫ (edgeRowValue Z m).app q)
      (SSet.stdSimplex.obj₀Equiv.symm e)))

/-- The path of an edge starts at its last face. -/
theorem edgePath_start :
    edgePath Z m ≫ Canon.pathDiagram.eval _ 0 =
      edgeCell Z m ≫ stepMove Z m (SimplexCategory.δ (0 : Fin 3)) := by
  refine NatTrans.ext (funext fun q ↦
    (edgePath_eval Z m 0 q).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hoPullback.condition₀ _ _).symm).trans ?_)))
  refine Eq.trans ?_ (chainValue_stepMove Z m _ _ q _).symm
  refine (Category.assoc _ _ _).trans (congrArg (shiftCell Z m edgeShape q ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((CartesianMonoidalCategory.lift_fst _ _).trans
      (cellsMap_app _ m Codiagonal.shiftTail edgeShape))).trans ?_)
  refine (map_gridCellValue Z m _ _ _).trans (congrArg₂ (gridCellValue Z m) ?_ ?_) <;>
  funext i <;> fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The path of an edge ends at its row. -/
theorem edgePath_end :
    edgePath Z m ≫ Canon.pathDiagram.eval _ 1 = edgeProj Z m ≫ edgeRowValue Z m := by
  refine NatTrans.ext (funext fun q ↦
    (edgePath_eval Z m 1 q).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hoPullback.condition₁ _ _).symm).trans ?_)))
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (CartesianMonoidalCategory.tensorHom_fst _ _)).trans
      (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm) ?_
  refine congrArg₂ (· ≫ ·) (Category.comp_id _).symm ?_
  refine (congrArg (· ≫ _) (cellsMap_app _ m Codiagonal.rowCollapse edgeShape)).trans
    ((map_gridCellValue Z m _ _ _).trans (congrArg₂ (gridCellValue Z m) ?_ ?_)) <;>
  funext i <;> fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

variable {Z}

/-- **The last face of an edge is its row.** -/
theorem sameClass_edgeProj (hZ' : Canon.IsInjectivelyFibrant Z) :
    SameClass (edgeCell Z m ≫ stepMove Z m (SimplexCategory.δ (0 : Fin 3)))
      (edgeProj Z m ≫ edgeRowValue Z m) := by
  have h := sameClass_of_paths (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌) (edgePath Z m)
  rwa [edgePath_start, edgePath_end] at h

/-- **The end of an edge out of a degenerate start is its row**, up to homotopy. -/
theorem sameClass_edge_forget (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    {x : ((gridDecalage Z m (sidePlace ⦋0⦌)).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk (((pointValue Z m).app _).app (op ⦋0⦌) x) = SSet.π₀.mk
      (((stepMove Z m (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let E := hoPullbackFunctor (edgeEnd Z m 0) (pointMapOf _ x)
    SameClass ((hoPullbackFunctor.fst _ _ : E ⟶ _) ≫ edgeEnd Z m 1 ≫ pointValue Z m)
      ((hoPullbackFunctor.fst _ _ : E ⟶ _) ≫ edgeProj Z m ≫ edgeRowValue Z m) := by
  intro E
  let M : E ⟶ hoPullbackFunctor (stepMove Z m (SimplexCategory.δ (2 : Fin 3)))
      (pointMapOf _ (((pointValue Z m).app _).app (op ⦋0⦌) x)) :=
    hoPullbackFunctor.map (edgeCell Z m) (𝟙 _) (pointValue Z m)
      (edgeEnd_pointValue Z m 0 2 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by
        fin_cases j <;> rfl))))
      ((pointMapOf_comp x _).trans (Category.id_comp _).symm)
  have e : ∀ d : stepCells Z m ⦋2⦌ ⟶ stepCells Z m ⦋1⦌,
      M ≫ hoPullbackFunctor.fst _ _ ≫ d = hoPullbackFunctor.fst _ _ ≫ edgeCell Z m ≫ d := fun d ↦ by
    rw [← Category.assoc, hoPullbackFunctor.map_fst, Category.assoc]
  have h := Canon.mapSpace.π₀_mk_ofHom_comp_left M (sameClass_stepFaces m hZ hZ' hx)
  rw [e, e] at h
  rw [edgeEnd_pointValue Z m 1 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by
    fin_cases j <;> rfl)))]
  exact h.symm.trans (Canon.mapSpace.π₀_mk_ofHom_comp_left (hoPullbackFunctor.fst _ _)
    (sameClass_edgeProj m hZ'))

variable {m} in
/-- **The end of an edge out of a degenerate start is its row, in the replacements.** -/
theorem sameClass_edgeModel_forget (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) {φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌}
    (hφ : toGridModel Z m (sidePlace ⦋0⦌) ≫ φ = pointValue Z m)
    {ρ : gridModel Z m edgeShape ⟶ stepCells Z m ⦋1⦌}
    (hρ : toGridModel Z m edgeShape ≫ ρ = edgeProj Z m ≫ edgeRowValue Z m)
    {x : ((gridModel Z m (sidePlace ⦋0⦌)).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk ((φ.app _).app (op ⦋0⦌) x) = SSet.π₀.mk
      (((stepMove Z m (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let d := gridModelMove Z m (p := edgeShape)
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))
    SameClass (hoPullbackFunctor.fst d (pointMapOf _ x) ≫
        gridModelMove Z m (p := edgeShape)
          (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) ≫ φ)
      (hoPullbackFunctor.fst d (pointMapOf _ x) ≫ ρ) := by
  intro d
  have hY := isInjectivelyFibrant_stepCells m hZ' ⦋1⦌
  have kM : ∀ p q, SSet.KanComplex ((gridModel Z m p).obj q) := fun p q ↦
    Codiagonal.kanComplex_level (isTarget_gridDecalage hZ hZ' q) (op p)
  have kD : ∀ p q, SSet.KanComplex ((gridDecalage Z m p).obj q) := fun p q ↦
    (isTarget_gridDecalage hZ hZ' q).kan ((m : SegalGamma), op p)
  have hw : ∀ p q, IsWeakEquivalence ((toGridModel Z m p).app q) := fun p q ↦
    Codiagonal.isWeakEquivalence_toLevels (Codiagonal.decalage ((gridPower Z).obj q)) m (op p)
  obtain ⟨a, ha⟩ := (hw (sidePlace ⦋0⦌) (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  refine sameClass_pinned_of_π₀_eq hY (kM _) (kM _) ha.symm ?_
  have hx₀ := congrArg (SSet.mapπ₀ (φ.app (op (zeroIndex 2)))) ha
  simp only [SSet.mapπ₀_mk] at hx₀
  have key := sameClass_edge_forget m hZ hZ' (x := x₀) (u := u) (Eq.trans (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hφ _) (op ⦋0⦌)) x₀).symm)
    (hx₀.trans hx))
  let i : hoPullbackFunctor (edgeEnd Z m 0) (pointMapOf _ x₀) ⟶
      hoPullbackFunctor d (pointMapOf _ (((toGridModel Z m _).app _).app (op ⦋0⦌) x₀)) :=
    hoPullbackFunctor.map (toGridModel Z m edgeShape) (𝟙 _) (toGridModel Z m (sidePlace ⦋0⦌))
      (toGridModel_move Z m _).symm ((pointMapOf_comp x₀ _).trans (Category.id_comp _).symm)
  refine sameClass_of_precomp hY (i := i) (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 ?_) ?_
  · have := kM edgeShape q; have := kD edgeShape q
    have := kM (sidePlace ⦋0⦌) q; have := kD (sidePlace ⦋0⦌) q
    have : SSet.KanComplex ((𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})).obj q) :=
      inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hw _ q)
      (isWeakEquivalence_id _) (hw _ q) (NatTrans.congr_app (toGridModel_move Z m _).symm q)
      ((NatTrans.congr_app (pointMapOf_comp x₀ _) q).trans (Category.id_comp _).symm)
  · rw [← Category.assoc, ← Category.assoc i, hoPullbackFunctor.map_fst, Category.assoc,
      Category.assoc, hρ, ← Category.assoc (toGridModel Z m edgeShape), toGridModel_move,
      Category.assoc, hφ]
    exact key

end Edge

end CosliceTwo

end FusionFieldTheory
