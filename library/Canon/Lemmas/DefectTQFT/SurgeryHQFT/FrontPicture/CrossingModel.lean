/-
The drawn crossing of two neighbours between straight strands.
-/
import Canon.Lemmas.Autonomous.ListCross
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LanedMirror
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponMiddle
import Canon.Lemmas.RibbonGraph.Pushdown.WindowModel

/-!
# A crossing between straight strands

For words `l`, `r` and signed colours `y`, `t` the expression `(id l ⊗ crossing y t) ⊗ id r`, with
either crossing, is drawn by lanes, and its value is the crossing of two neighbouring factors.

## Main definitions

* `RibbonGraphB.Lanes.crossingLanes`: the lanes of the expression.

## Main results

* `RibbonGraphB.Lanes.exists_crossingDiagram`: the diagram and its value.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open RibbonDiagramB (ends rowY rowEnd listRow rowListIso boundary rowEval)
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (planarValue rowListIso_conj_middle)
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Lanes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Lanes at rest at the points of a row. -/
def restLanes (Z : FreeMonoidalCategory (C × Bool)) : Lanes (ends Z).length :=
  slide (rowY Z) (rowY Z) (RibbonDiagramB.rowY_mem Z) (RibbonDiagramB.rowY_mem Z)
    (RibbonDiagramB.strictMono_rowY Z).injective fun _ _ h => h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem restLanes_pos (Z : FreeMonoidalCategory (C × Bool)) (j : Fin (ends Z).length) (t : ℝ) :
    (restLanes Z).pos j t = (1 / 2, rowY Z j) :=
  Prod.ext rfl (by
    show (1 - smoothStep (1 / 3) (2 / 3) t) * rowY Z j +
      smoothStep (1 / 3) (2 / 3) t * rowY Z j = _
    ring)

/-- The coloured lanes at rest at the points of a row. -/
abbrev restTracks (Z : FreeMonoidalCategory (C × Bool)) : MovingPoints (Fin (ends Z).length) C :=
  (restLanes Z).tracks (fun j => (rowEnd Z j).1) fun j => (rowEnd Z j).2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem boundary_restTracks (Z : FreeMonoidalCategory (C × Bool)) (t : ℝ) :
    (boundary Z).pts = ((restTracks Z).boundary t).pts := by
  ext a
  rw [RibbonDiagramB.mem_boundary_pts_iff]
  refine exists_congr fun j => ?_
  simp [restTracks, tracks, restLanes_pos, eq_comm]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem figure_restTracks (Z : FreeMonoidalCategory (C × Bool)) :
    (boundary Z).cylinder = (restTracks Z).figure := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  rw [RibbonDiagramB.mem_cylinder_boundary_iff]
  refine exists_congr fun j => ?_
  have hv : ∀ s, (restTracks Z).velocity j s = (0, 0, 1) := fun s => by
    show ((deriv ((restLanes Z).pos j) s).1, (deriv ((restLanes Z).pos j) s).2, (1 : ℝ)) = _
    rw [funext (restLanes_pos Z j), deriv_const]
    rfl
  have hd : ∀ t, deriv (fun h : ℝ => (((1 : ℝ) / 2, rowY Z j, h) : ℝ × ℝ × ℝ)) t = (0, 0, 1) :=
    fun t => ((hasDerivAt_const t ((1 : ℝ) / 2)).prodMk ((hasDerivAt_const t (rowY Z j)).prodMk
      (hasDerivAt_id' t))).deriv
  simp only [curveFigureOn, mem_ofPred_eq, hv, hd, MovingPoints.curve, MovingPoints.normal]
  simp only [restTracks, tracks, restLanes_pos]

/-- The two lanes which cross, the first in front for `p = true`. -/
def crossTwo (p : Bool) : Lanes 2 :=
  if p then crossLanes else crossLanes.mirror

theorem crossTwo_ends (p : Bool) :
    (crossTwo p).pos 0 0 = (1 / 2, 1 / 4) ∧ (crossTwo p).pos 1 0 = (1 / 2, 3 / 4) ∧
      (crossTwo p).pos 0 1 = (1 / 2, 3 / 4) ∧ (crossTwo p).pos 1 1 = (1 / 2, 1 / 4) := by
  obtain ⟨a, b, c, d⟩ := DefectTQFT.FRS.IsLaned.crossLanes_ends
  cases p <;> simp [crossTwo, mirror, a, b, c, d]
  norm_num

theorem layered_crossTwo {p : Bool} {rank : Fin 2 → ℝ}
    (h : if p then rank 1 < rank 0 else rank 0 < rank 1) : (crossTwo p).Layered rank := by
  cases p
  · exact layered_mirror (layered_crossLanes (by simpa using h))
  · exact layered_crossLanes (by simpa using h)

variable (p : Bool) (y t : C × Bool) (l r : List (C × Bool))

/-- The row below the crossing. -/
abbrev crossingRow (y t : C × Bool) : FreeMonoidalCategory (C × Bool) :=
  ((listRow l).tensor ((FreeMonoidalCategory.of y).tensor (.of t))).tensor (listRow r)

/-- The number of the lanes. -/
abbrev crossingSize : ℕ :=
  (ends (listRow l)).length + 2 + (ends (listRow r)).length

/-- The lanes of a crossing between straight strands. -/
def crossingLanes : Lanes (crossingSize l r) :=
  ((restLanes (listRow l)).juxtapose (crossTwo p)).juxtapose (restLanes (listRow r))

/-- The colours and signs of the lanes, in their order at the bottom. -/
def crossingColour : Fin (crossingSize l r) → C × Bool :=
  Fin.addCases (Fin.addCases (rowEnd (listRow l)) ![y, t]) (rowEnd (listRow r))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours are those of the word at the bottom. -/
theorem crossingColour_eq_getElem (k : Fin (crossingSize l r))
    (hk : k.1 < (l ++ y :: t :: r).length) :
    crossingColour y t l r k = (l ++ y :: t :: r)[k.1] := by
  have hl : (ends (listRow l)).length = l.length := by rw [RibbonDiagramB.ends_listRow]
  induction k using Fin.addCases with
  | left k =>
    induction k using Fin.addCases with
    | left k =>
      have := k.2
      simp [crossingColour, RibbonDiagramB.rowEnd, RibbonDiagramB.ends_listRow,
        List.getElem_append_left (by omega : k.1 < l.length)]
    | right k =>
      fin_cases k <;> simp [crossingColour, hl]
  | right k =>
    simp [crossingColour, RibbonDiagramB.rowEnd, RibbonDiagramB.ends_listRow]
    rw [List.getElem_append_right (by omega)]
    simp [show l.length + 2 + k.1 - l.length = k.1 + 2 by omega]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes are layered by every rank that has the one in front on top of the other. -/
theorem layered_crossingLanes {rank : Fin (crossingSize l r) → ℝ}
    (h : if p then rank (Fin.castAdd _ (Fin.natAdd _ 1)) < rank (Fin.castAdd _ (Fin.natAdd _ 0))
      else rank (Fin.castAdd _ (Fin.natAdd _ 0)) < rank (Fin.castAdd _ (Fin.natAdd _ 1))) :
    (crossingLanes p l r).Layered rank :=
  layered_juxtapose (layered_juxtapose (layered_slide _ _ _ _ _) (layered_crossTwo h))
    (layered_slide _ _ _ _ _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes stand in the order of their numbers at the bottom. -/
theorem snd_crossingLanes_zero_lt (i j : Fin (crossingSize l r)) (h : i.1 < j.1) :
    ((crossingLanes p l r).pos i 0).2 < ((crossingLanes p l r).pos j 0).2 := by
  obtain ⟨h0, h1, -⟩ := crossTwo_ends p
  have hm := fun Z => RibbonDiagramB.rowY_mem (C := C) Z
  induction i using Fin.addCases with
  | left i => induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => induction j using Fin.addCases with
        | left j =>
          have := RibbonDiagramB.strictMono_rowY _ (show i < j by simpa using h)
          simp [crossingLanes, juxtapose, Block.lHalf, Block.app_rect, restLanes_pos]
          linarith
        | right j =>
          have := (hm _ i).2
          fin_cases j <;> simp [crossingLanes, juxtapose, Block.lHalf, Block.rHalf, Block.app_rect,
            restLanes_pos, h0, h1] <;> linarith
      | right j =>
        have := (hm _ i).2
        have := (hm _ j).1
        simp [crossingLanes, juxtapose, Block.lHalf, Block.rHalf, Block.app_rect, restLanes_pos]
        linarith
    | right i => induction j using Fin.addCases with
      | left j => induction j using Fin.addCases with
        | left j =>
          simp at h
          omega
        | right j =>
          fin_cases i <;> fin_cases j <;> simp [crossingLanes, juxtapose, Block.lHalf, Block.rHalf,
            Block.app_rect, h0, h1] at h ⊢
          norm_num
      | right j =>
        have := (hm _ j).1
        fin_cases i <;> simp [crossingLanes, juxtapose, Block.lHalf, Block.rHalf, Block.app_rect,
          restLanes_pos, h0, h1] <;> linarith
  | right i => induction j using Fin.addCases with
    | left j =>
      simp at h
      omega
    | right j =>
      have := RibbonDiagramB.strictMono_rowY _ (show i < j by simpa using h)
      simp [crossingLanes, juxtapose, Block.rHalf, Block.app_rect, restLanes_pos]
      linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- At the top two neighbours have changed their places. -/
theorem snd_crossingLanes_lt (i j : Fin (crossingSize l r))
    (h : Equiv.swap l.length (l.length + 1) i.1 < Equiv.swap l.length (l.length + 1) j.1) :
    ((crossingLanes p l r).pos i 1).2 < ((crossingLanes p l r).pos j 1).2 := by
  have hl : (ends (listRow l)).length = l.length := by rw [RibbonDiagramB.ends_listRow]
  obtain ⟨a0, a1, b0, b1⟩ := crossTwo_ends p
  let τ : Fin (crossingSize l r) ≃ Fin (crossingSize l r) :=
    Equiv.swap (Fin.castAdd _ (Fin.natAdd _ 0)) (Fin.castAdd _ (Fin.natAdd _ 1))
  have hτ : ∀ k, (τ k).1 = Equiv.swap l.length (l.length + 1) k.1 ∧
      ((crossingLanes p l r).pos k 1).2 = ((crossingLanes p l r).pos (τ k) 0).2 := by
    intro k
    induction k using Fin.addCases with
    | left k => induction k using Fin.addCases with
      | left k =>
        have := k.2
        rw [Equiv.swap_apply_of_ne_of_ne (a := l.length) (by simp; omega) (by simp; omega)]
        simp only [τ]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        simp [crossingLanes, juxtapose, restLanes_pos]
      | right k =>
        fin_cases k <;> simp [τ, crossingLanes, juxtapose, a0, a1, b0, b1, hl]
    | right k =>
      rw [Equiv.swap_apply_of_ne_of_ne (a := l.length) (by simp; omega) (by simp; omega)]
      simp only [τ]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
      simp [crossingLanes, juxtapose, restLanes_pos]
  rw [(hτ i).2, (hτ j).2]
  exact snd_crossingLanes_zero_lt p l r _ _ (by rw [(hτ i).1, (hτ j).1]; exact h)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the lanes at the bottom. -/
theorem boundary_crossingLanes_zero :
    (boundary (crossingRow l r y t)).pts =
      (((crossingLanes p l r).tracks (fun i => (crossingColour y t l r i).1)
        fun i => (crossingColour y t l r i).2).boundary 0).pts := by
  show (((boundary (listRow l)).tensor
    (boundary ((FreeMonoidalCategory.of y).tensor (.of t)))).tensor (boundary (listRow r))).pts = _
  obtain ⟨h0, h1, -⟩ := crossTwo_ends p
  rw [crossingLanes, DefectTQFT.FRS.IsLaned.boundary_juxtapose,
    DefectTQFT.FRS.IsLaned.boundary_juxtapose]
  simp only [crossingColour, Fin.addCases_left, Fin.addCases_right, Boundary.tensor,
    ← boundary_restTracks]
  rw [DefectTQFT.FRS.IsLaned.boundary_pair y.1 t.1 y.2 t.2]
  congr 3
  ext z
  simp [MovingPoints.boundary, tracks, Fin.exists_fin_two, h0, h1, eq_comm]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the lanes at the top. -/
theorem boundary_crossingLanes_one :
    (boundary (crossingRow l r t y)).pts =
      (((crossingLanes p l r).tracks (fun i => (crossingColour y t l r i).1)
        fun i => (crossingColour y t l r i).2).boundary 1).pts := by
  show (((boundary (listRow l)).tensor
    (boundary ((FreeMonoidalCategory.of t).tensor (.of y)))).tensor (boundary (listRow r))).pts = _
  obtain ⟨-, -, h0, h1⟩ := crossTwo_ends p
  rw [crossingLanes, DefectTQFT.FRS.IsLaned.boundary_juxtapose,
    DefectTQFT.FRS.IsLaned.boundary_juxtapose]
  simp only [crossingColour, Fin.addCases_left, Fin.addCases_right, Boundary.tensor,
    ← boundary_restTracks]
  rw [DefectTQFT.FRS.IsLaned.boundary_pair t.1 y.1 t.2 y.2]
  congr 3
  ext z
  simp [MovingPoints.boundary, tracks, Fin.exists_fin_two, h0, h1, eq_comm, or_comm]

/-- The middle of the expression. -/
def crossingMiddle :
    RibbonDiagramB C ((FreeMonoidalCategory.of y).tensor (.of t))
      ((FreeMonoidalCategory.of t).tensor (.of y)) :=
  if p then RibbonDiagramB.crossing (.of y) (.of t)
  else RibbonDiagramB.crossingInv (.of t) (.of y)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
theorem figure_crossingMiddle :
    (crossingMiddle p y t).figure = ((crossTwo p).tracks ![y.1, t.1] ![y.2, t.2]).figure := by
  cases p
  · exact DefectTQFT.FRS.IsLaned.figure_mirror_crossLanes t.1 y.1 t.2 y.2
  · exact (figure_crossLanes rfl rfl).symm

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The value of the middle, between the products of its two entries. -/
theorem conj_crossingMiddle :
    (rowListIso ((FreeMonoidalCategory.of y).tensor (.of t))).inv ≫
        RibbonDiagramB.eval θ (crossingMiddle p y t) ≫
          (rowListIso ((FreeMonoidalCategory.of t).tensor (.of y))).hom =
      (signedObj y ◁ (ρ_ (signedObj t)).hom ≫ crossMap p (signedObj y) (signedObj t) ≫
        signedObj t ◁ (ρ_ (signedObj y)).inv :
          signedObj y ⊗ signedObj t ⊗ 𝟙_ C ⟶ signedObj t ⊗ signedObj y ⊗ 𝟙_ C) := by
  have e : ∀ c : C × Bool, ∃ h : RibbonDiagramB.obj (.of c) = signedObj c,
      (rowListIso (FreeMonoidalCategory.of c)).hom = eqToHom h ≫ (ρ_ (signedObj c)).inv := by
    rintro ⟨c, _ | _⟩ <;> refine ⟨rfl, ?_⟩
    all_goals
      simp only [rowListIso, RibbonDiagramB.rowIso, Iso.trans_hom, RibbonDiagramB.ends,
        RibbonGraphB.tensorListIso_singleton_hom]
      erw [Category.id_comp]
      rfl
  have key : ∀ {P P' A A' : C} (u : P = A) (u' : P' = A') (f : A ⊗ A' ⟶ A' ⊗ A)
      {U : C} (i : U ≅ A ⊗ A' ⊗ 𝟙_ C) {V : C} (j : V ≅ A' ⊗ A ⊗ 𝟙_ C)
      (g : P ⊗ P' ⟶ P' ⊗ P)
      (eu : U = P ⊗ P') (ev : V = P' ⊗ P),
      g = eqToHom (by rw [u, u']) ≫ f ≫ eqToHom (by rw [u, u']) →
      i.hom = eqToHom (eu.trans (by rw [u, u'])) ≫ A ◁ (ρ_ A').inv →
      j.hom = eqToHom (ev.trans (by rw [u, u'])) ≫ A' ◁ (ρ_ A).inv →
      i.inv ≫ (eqToHom eu ≫ g ≫ eqToHom ev.symm) ≫ j.hom =
        A ◁ (ρ_ A').hom ≫ f ≫ A' ◁ (ρ_ A).inv := by
    intro P P' A A' u u' f U i V j g eu ev hg hi hj
    subst u u' eu ev
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg hi hj ⊢
    rw [hg, hj, Iso.inv_comp_eq, hi]
    simp
  have hpair : ∀ a b : C × Bool, ∃ (hu : RibbonDiagramB.obj (.of a) = signedObj a)
      (hu' : RibbonDiagramB.obj (.of b) = signedObj b),
      (rowListIso ((FreeMonoidalCategory.of a).tensor (.of b))).hom =
        ((eqToHom hu ⊗ₘ eqToHom hu') ≫ signedObj a ◁ (ρ_ (signedObj b)).inv :
          RibbonDiagramB.obj (.of a) ⊗ RibbonDiagramB.obj (.of b) ⟶
            signedObj a ⊗ signedObj b ⊗ 𝟙_ C) := by
    intro a b
    obtain ⟨hu, ea⟩ := e a
    obtain ⟨hu', eb⟩ := e b
    refine ⟨hu, hu', (cancel_mono (appIso signedObj [a] [b]).hom).1 ?_⟩
    refine (DefectTQFT.FrobeniusNetwork.rowListIso_tensor (.of a) (.of b)).trans ?_
    rw [ea, eb]
    show _ = _ ≫ (signedObj a ◁ (λ_ _).inv ≫ (α_ _ _ _).inv)
    monoidal
  obtain ⟨hy, ht, hyt⟩ := hpair y t
  obtain ⟨_, _, hty⟩ := hpair t y
  have he : ∀ {P A : C} (u : P = A) {P' A' : C} (u' : P' = A'),
      (eqToHom u ⊗ₘ eqToHom u') = eqToHom (by rw [u, u'] : P ⊗ P' = A ⊗ A') := by
    intro P A u P' A' u'
    subst u u'
    simp
  rw [he] at hyt hty
  refine Eq.trans ?_ (key hy ht (crossMap p (signedObj y) (signedObj t))
    (rowListIso ((FreeMonoidalCategory.of y).tensor (.of t)))
    (rowListIso ((FreeMonoidalCategory.of t).tensor (.of y))) (RibbonDiagramB.eval θ (crossingMiddle p y t)) rfl rfl ?_ hyt hty)
  · have hid : ∀ {P Q R S : C} (i : P ⟶ Q) (f : Q ⟶ R) (j : R ⟶ S),
        i ≫ f ≫ j = i ≫ (eqToHom (rfl : Q = Q) ≫ f ≫ eqToHom (rfl : R = R)) ≫ j := fun i f j => by
      simp
    exact hid _ _ _
  · have hc : ∀ {P P' A A' : C} (u : P = A) (u' : P' = A'), crossMap p P P' =
        eqToHom (by rw [u, u']) ≫ crossMap p A A' ≫ eqToHom (by rw [u, u']) := by
      intro P P' A A' u u'
      subst u u'
      simp
    refine Eq.trans ?_ (hc hy ht)
    cases p <;> rfl

/-- **A crossing between straight strands, drawn.** -/
theorem exists_crossingDiagram (hθ : TensorCat.IsRibbon θ) :
    ∃ (eX : (boundary (crossingRow l r y t)).colWord = l ++ y :: t :: r)
      (eY : (boundary (crossingRow l r t y)).colWord = l ++ t :: y :: r)
      (E : Diagram (boundary (crossingRow l r y t)) (boundary (crossingRow l r t y))),
      E.figure = ((crossingLanes p l r).tracks (fun i => (crossingColour y t l r i).1)
        fun i => (crossingColour y t l r i).2).figure ∧
      planarValue hθ E (RibbonDiagramB.isCentred_boundary _) (RibbonDiagramB.isCentred_boundary _) =
        (castIso signedObj eX).hom ≫ listWhiskerLeft signedObj l (passMap signedObj p y [t] r) ≫
          (castIso signedObj eY).inv := by
  let T := ((RibbonDiagramB.id (listRow l)).tensor (crossingMiddle p y t)).tensor
    (RibbonDiagramB.id (listRow r))
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn T
  have ew : ∀ a b : C × Bool, (boundary (crossingRow l r a b)).colWord = l ++ a :: b :: r :=
    fun a b => by
      rw [RibbonDiagramB.colWord_boundary]
      show (ends (listRow l) ++ [a, b]) ++ ends (listRow r) = _
      simp [RibbonDiagramB.ends_listRow]
  refine ⟨ew y t, ew t y, E, ?_, ?_⟩
  · rw [hE, crossingLanes, figure_juxtapose, figure_juxtapose]
    simp only [crossingColour, Fin.addCases_left, Fin.addCases_right]
    show (((boundary (listRow l)).cylinder.map _ ⊔ (crossingMiddle p y t).figure.map _).map _ ⊔
      (boundary (listRow r)).cylinder.map _) = _
    rw [figure_restTracks, figure_restTracks, figure_crossingMiddle]
    rw [show (fun j => (![y, t] j).1) = ![y.1, t.1] from funext fun i => by fin_cases i <;> rfl,
      show (fun j => (![y, t] j).2) = ![y.2, t.2] from funext fun i => by fin_cases i <;> rfl]
  · have hv := RibbonDiagramB.hasValue_presentedVal hθ T E hE
    have hx : ∀ Z : FreeMonoidalCategory (C × Bool),
        (boundary Z).evalObjIso.inv ≫ (rowEval Z).hom =
          (castIso signedObj (RibbonDiagramB.colWord_boundary Z)).hom ≫ (rowListIso Z).inv :=
      fun Z => by
        rw [Iso.inv_comp_eq, ← Category.assoc, RibbonDiagramB.evalObjIso_comp_castIso]
        simp
    have hy : ∀ Z : FreeMonoidalCategory (C × Bool),
        (rowEval Z).inv ≫ (boundary Z).evalObjIso.hom =
          (rowListIso Z).hom ≫ (castIso signedObj (RibbonDiagramB.colWord_boundary Z)).inv :=
      fun Z => by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← RibbonDiagramB.evalObjIso_comp_castIso]
        simp
    have hm := rowListIso_conj_middle (listRow l) ((FreeMonoidalCategory.of y).tensor (.of t))
      ((FreeMonoidalCategory.of t).tensor (.of y)) (listRow r)
      (RibbonDiagramB.eval θ (crossingMiddle p y t))
    rw [conj_crossingMiddle] at hm
    have glue : ∀ {A A' B' B P Q L M N N' : C} (i : A ⟶ A') (e : A' ⟶ P) (m : P ⟶ Q)
        (e' : Q ⟶ B') (j : B' ⟶ B) (c : A ⟶ L) (ri : L ⟶ P) (ro : Q ⟶ M) (c' : M ⟶ B)
        (d : L ⟶ N) (n : N ⟶ N') (d' : N' ⟶ M), i ≫ e = c ≫ ri → e' ≫ j = ro ≫ c' →
        ri ≫ m ≫ ro = d ≫ n ≫ d' →
        i ≫ (e ≫ m ≫ e') ≫ j = (c ≫ d) ≫ n ≫ d' ≫ c' := by
      intro _ _ _ _ _ _ _ _ _ _ i e m e' j c ri ro c' d n d' h₁ h₂ h₃
      rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₁, reassoc_of% h₃, Category.assoc]
    have hpass : (appIso signedObj [y, t] (ends (listRow r))).hom ≫
        (signedObj y ◁ (ρ_ (signedObj t)).hom ≫ crossMap p (signedObj y) (signedObj t) ≫
          signedObj t ◁ (ρ_ (signedObj y)).inv) ▷ listObj signedObj (ends (listRow r)) ≫
            (appIso signedObj [t, y] (ends (listRow r))).inv =
        passMap signedObj p y [t] (ends (listRow r)) := by
      rw [appIso_pair_conj, passMap_cons, passMap_nil]
      simp
    have casts : ∀ {l' r' : List (C × Bool)} (el : l' = l) (er : r' = r)
        {VX VY : List (C × Bool)} (hx : VX = l' ++ y :: t :: r') (hy : VY = l' ++ t :: y :: r')
        (kx : VX = l ++ y :: t :: r) (ky : VY = l ++ t :: y :: r),
        (castIso signedObj hx).hom ≫ listWhiskerLeft signedObj l' (passMap signedObj p y [t] r') ≫
          (castIso signedObj hy).inv =
        (castIso signedObj kx).hom ≫ listWhiskerLeft signedObj l (passMap signedObj p y [t] r) ≫
          (castIso signedObj ky).inv := by
      intros
      subst_vars
      rfl
    refine (congrArg (fun Φ => _ ≫ Φ ≫ _) hv).trans
      ((glue _ _ _ _ _ _ _ _ _ _ _ _ (hx _) (hy _) hm).trans ?_)
    refine Eq.trans ?_ (casts (RibbonDiagramB.ends_listRow l) (RibbonDiagramB.ends_listRow r)
      ((RibbonDiagramB.colWord_boundary _).trans (List.append_assoc _ _ _))
      ((RibbonDiagramB.colWord_boundary _).trans (List.append_assoc _ _ _)) _ _)
    rw [← hpass]
    refine congrArg₂ (· ≫ ·) (castIso_hom_trans signedObj _ _) (congrArg (_ ≫ ·) ?_)
    rw [castIso_inv, castIso_inv]
    exact castIso_hom_trans signedObj _ _

end RibbonGraphB.Lanes

end
