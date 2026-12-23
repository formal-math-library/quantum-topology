/-
Layered lanes whose ends are in the same orders.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Lanes
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Layered lanes with ends in the same orders

Coloured lanes whose ends stand on the centre line in the same orders read the same objects, and
when both are layered by one rank their values agree up to the identifications of these objects:
the first family is the second between two slides.  So lanes that are layered like the drawing of
an expression have the value of the expression.

## Main results

* `RibbonGraphB.Lanes.map_ptObj_eq_of_order`: ends in the same order read the same objects.
* `RibbonGraphB.Lanes.presentedVal_eq_of_orders`: the values agree.
* `RibbonGraphB.Lanes.presentedVal_eq_eval`: the value of an expression.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB.Lanes

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {n : ℕ}
  (col : Fin n → V) (dir : Fin n → Bool)

/-- Two families of lanes at times at which they are on the centre line in the same order. -/
def SameOrder (L M : Lanes n) (s t : ℝ) : Prop :=
  (∀ i, (L.pos i s).1 = 1 / 2) ∧ (∀ i, (M.pos i t).1 = 1 / 2) ∧
    ∀ i j, (L.pos i s).2 < (L.pos j s).2 → (M.pos i t).2 < (M.pos j t).2

theorem SameOrder.symm {L M : Lanes n} {s t : ℝ} (h : SameOrder L M s t) : SameOrder M L t s := by
  obtain ⟨hL, hM, h⟩ := h
  refine ⟨hM, hL, fun i j hij => ?_⟩
  rcases lt_trichotomy (L.pos i s).2 (L.pos j s).2 with h' | h' | h'
  · exact h'
  · exact absurd (L.snd_injective_of_fst hL h') fun e => (lt_irrefl _ (e ▸ hij))
  · exact absurd (h j i h') hij.not_gt

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The points of lanes on the centre line, listed by an order. -/
theorem pointList_eq_of_strictMono (L : Lanes n) {t : ℝ} (σ : Equiv.Perm (Fin n))
    (hσ : StrictMono fun j => (L.pos (σ j) t).2) :
    ((L.tracks col dir).boundary t).pointList =
      List.ofFn fun j => (L.pos (σ j) t, ((1 : ℝ), (0 : ℝ)), col (σ j), dir (σ j)) := by
  refine (Boundary.eq_pointList _ ?_ fun a => ?_).symm
  · rw [List.pairwise_ofFn]
    exact fun i j hij => Or.inl (hσ hij)
  · rw [List.mem_ofFn]
    refine ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, ?_⟩⟩
    rw [← hi]
    simp [tracks]

/-- **Ends in the same order read the same objects.** -/
theorem map_ptObj_eq_of_order {L M : Lanes n} {s t : ℝ} (h : SameOrder L M s t) :
    ((L.tracks col dir).boundary s).pointList.map Boundary.ptObj =
      ((M.tracks col dir).boundary t).pointList.map Boundary.ptObj := by
  obtain ⟨hL, -, hlt⟩ := h
  have hinj := L.snd_injective_of_fst hL
  set σ := Tuple.sort fun i => (L.pos i s).2
  have hσ : StrictMono fun j => (L.pos (σ j) s).2 :=
    (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp σ.injective)
  rw [L.pointList_eq_of_strictMono col dir σ hσ,
    M.pointList_eq_of_strictMono col dir σ fun i j hij => hlt _ _ (hσ hij), List.map_ofFn,
    List.map_ofFn]
  rfl

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

/-- **Layered lanes with ends in the same orders have the same value.** -/
theorem presentedVal_eq_of_orders (L M : Lanes n) {rank : Fin n → ℝ}
    (hrank : Function.Injective rank) (hL : L.Layered rank) (hM : M.Layered rank)
    (h0 : SameOrder L M 0 0) (h1 : SameOrder L M 1 1)
    {X Y X' Y' : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred) (hX' : X'.IsCentred)
    (hY' : Y'.IsCentred) (hXp : X.pts = ((L.tracks col dir).boundary 0).pts)
    (hYp : Y.pts = ((L.tracks col dir).boundary 1).pts)
    (hXp' : X'.pts = ((M.tracks col dir).boundary 0).pts)
    (hYp' : Y'.pts = ((M.tracks col dir).boundary 1).pts)
    {D : Diagram X Y} (hD : D.figure = (L.tracks col dir).figure)
    {D' : Diagram X' Y'} (hD' : D'.figure = (M.tracks col dir).figure) :
    ∃ (e₀ : X.evalObj = X'.evalObj) (e₁ : Y'.evalObj = Y.evalObj),
      D.presentedVal hθ hX hY =
        eqToHom e₀ ≫ D'.presentedVal hθ hX' hY' ≫ eqToHom e₁ := by
  have ha : ∀ (N : Lanes n) t i, (N.pos i t).2 ∈ Ioo (0 : ℝ) 1 := fun N t i => (N.pos_mem i t).2
  set S₀ := slide (fun i => (L.pos i 0).2) (fun i => (M.pos i 0).2) (ha L 0) (ha M 0)
    (L.snd_injective_of_fst L.fst_zero) h0.2.2
  set S₁ := slide (fun i => (M.pos i 1).2) (fun i => (L.pos i 1).2) (ha M 1) (ha L 1)
    (M.snd_injective_of_fst M.fst_one) h1.symm.2.2
  have e₁ : ∀ i, M.pos i 1 = S₁.pos i 0 := fun i => by
    rw [slide_pos_zero]
    exact Prod.ext (M.fst_one i) rfl
  have e₀ : ∀ i, S₀.pos i 1 = (M.concat S₁ e₁).pos i 0 := fun i => by
    rw [slide_pos_one, concat_pos_zero]
    exact Prod.ext (M.fst_zero i).symm rfl
  set N := S₀.concat (M.concat S₁ e₁) e₀
  have hN0 : ∀ i, L.pos i 0 = N.pos i 0 := fun i => by
    rw [concat_pos_zero, slide_pos_zero]
    exact Prod.ext (L.fst_zero i) rfl
  have hN1 : ∀ i, L.pos i 1 = N.pos i 1 := fun i => by
    rw [concat_pos_one, concat_pos_one, slide_pos_one]
    exact Prod.ext (L.fst_one i) rfl
  have hN : N.Layered rank :=
    (layered_slide _ _ _ _ _).concat (hM.concat (layered_slide _ _ _ _ _) e₁) e₀
  obtain rfl : X = (L.tracks col dir).boundary 0 := Boundary.eq_of_pts_eq hXp
  obtain rfl : Y = (L.tracks col dir).boundary 1 := Boundary.eq_of_pts_eq hYp
  obtain rfl : X' = (M.tracks col dir).boundary 0 := Boundary.eq_of_pts_eq hXp'
  obtain rfl : Y' = (M.tracks col dir).boundary 1 := Boundary.eq_of_pts_eq hYp'
  have hLN0 : (L.tracks col dir).boundary 0 = (N.tracks col dir).boundary 0 :=
    Boundary.eq_of_pts_eq (by simp [MovingPoints.boundary, tracks, hN0])
  have hLN1 : (L.tracks col dir).boundary 1 = (N.tracks col dir).boundary 1 :=
    Boundary.eq_of_pts_eq (by simp [MovingPoints.boundary, tracks, hN1])
  refine ⟨congrArg tensorList (map_ptObj_eq_of_order col dir h0),
    congrArg tensorList (map_ptObj_eq_of_order col dir h1).symm, ?_⟩
  obtain ⟨E, hE⟩ := (N.tracks col dir).exists_diagram _ _ (congrArg Boundary.pts hLN0)
    (congrArg Boundary.pts hLN1)
  have key : ∀ {X Y X' Y' : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred)
      (hX' : X'.IsCentred) (hY' : Y'.IsCentred) (eX : X = X') (eY : Y = Y')
      (F : Diagram X Y) (G : Diagram X' Y'), F.figure = G.figure →
      F.presentedVal hθ hX hY = eqToHom (congrArg Boundary.evalObj eX) ≫
        G.presentedVal hθ hX' hY' ≫ eqToHom (congrArg Boundary.evalObj eY.symm) := by
    intro X Y X' Y' hX hY hX' hY' eX eY F G h
    subst eX eY
    simpa using Diagram.presentedVal_eq_of_figure_eq hθ hX hY h
  have hS₀ : ((S₀.tracks col dir).boundary 0).pointList.map Boundary.ptObj =
      ((S₀.tracks col dir).boundary 1).pointList.map Boundary.ptObj :=
    map_ptObj_eq_of_order col dir ⟨S₀.fst_zero, S₀.fst_one, fun i j h => by
      simp only [S₀, slide_pos_zero, slide_pos_one] at h ⊢
      exact h0.2.2 i j h⟩
  have hS₁ : ((S₁.tracks col dir).boundary 0).pointList.map Boundary.ptObj =
      ((S₁.tracks col dir).boundary 1).pointList.map Boundary.ptObj :=
    map_ptObj_eq_of_order col dir ⟨S₁.fst_zero, S₁.fst_one, fun i j h => by
      simp only [S₁, slide_pos_zero, slide_pos_one] at h ⊢
      exact h1.symm.2.2 i j h⟩
  rw [presentedVal_eq_of_same_ends hθ col dir L N hrank hL hN hN0 hN1 hX hY rfl rfl hD hE,
    key hX hY (N.isCentred_tracks_zero col dir) (N.isCentred_tracks_one col dir) hLN0 hLN1 E
      (N.tracks col dir).diagram (hE.trans (MovingPoints.figure_diagram _).symm),
    presentedVal_concat hθ col dir, presentedVal_concat hθ col dir,
    presentedVal_slide hθ col dir _ _ _ _ hS₀, presentedVal_slide hθ col dir _ _ _ _ hS₁,
    key (M.isCentred_tracks_zero col dir) (M.isCentred_tracks_one col dir) hX' hY' rfl rfl
      (M.tracks col dir).diagram D' ((MovingPoints.figure_diagram _).trans hD'.symm)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

open RibbonDiagramB in
/-- **Lanes layered like the drawing of an expression have its value.** -/
theorem presentedVal_eq_eval (L M : Lanes n) {rank : Fin n → ℝ} (hrank : Function.Injective rank)
    (hL : L.Layered rank) (hM : M.Layered rank) (h0 : SameOrder L M 0 0) (h1 : SameOrder L M 1 1)
    {P Q : FreeMonoidalCategory (V × Bool)} (T : RibbonDiagramB V P Q)
    (hP : (RibbonDiagramB.boundary P).pts = ((M.tracks col dir).boundary 0).pts)
    (hQ : (RibbonDiagramB.boundary Q).pts = ((M.tracks col dir).boundary 1).pts)
    (hT : T.figure = (M.tracks col dir).figure) {X Y : Boundary V} (hX : X.IsCentred)
    (hY : Y.IsCentred) (hXp : X.pts = ((L.tracks col dir).boundary 0).pts)
    (hYp : Y.pts = ((L.tracks col dir).boundary 1).pts) {D : Diagram X Y}
    (hD : D.figure = (L.tracks col dir).figure) :
    ∃ (e₀ : X.evalObj = (RibbonDiagramB.boundary P).evalObj)
      (e₁ : (RibbonDiagramB.boundary Q).evalObj = Y.evalObj),
      D.presentedVal hθ hX hY = eqToHom e₀ ≫
        ((rowEval P).hom ≫ RibbonDiagramB.eval θ T ≫ (rowEval Q).inv) ≫ eqToHom e₁ := by
  obtain ⟨E, hE⟩ := (M.tracks col dir).exists_diagram _ _ hP hQ
  obtain ⟨e₀, e₁, he⟩ := presentedVal_eq_of_orders col dir hθ L M hrank hL hM h0 h1 hX hY
    (isCentred_boundary P) (isCentred_boundary Q) hXp hYp hP hQ hD hE
  have hv : E.presentedVal hθ (isCentred_boundary P) (isCentred_boundary Q) =
      (rowEval P).hom ≫ RibbonDiagramB.eval θ T ≫ (rowEval Q).inv :=
    hasValue_presentedVal hθ T E (hE.trans hT.symm)
  exact ⟨e₀, e₁, he.trans (by rw [hv])⟩

end RibbonGraphB.Lanes

end
