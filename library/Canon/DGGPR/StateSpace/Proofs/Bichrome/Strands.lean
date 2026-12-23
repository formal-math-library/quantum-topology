import Canon.DGGPR.StateSpace.Proofs.Bichrome.Boxes
import Canon.DGGPR.StateSpace.Proofs.Bichrome.LinkedWord
import Canon.Lemmas.RibbonDiagram.SplitFigure

/-!
# The strands of a word

The two strands beside a word stand straight up to their cap. The word draws them and what the word
without strands draws, and this leaves a block about the strands free.

## Main definitions

* `FieldTheoryResults.DGGPR.standing`: vertical ribbons over a row.
* `FieldTheoryResults.DGGPR.AddsStrands`: two strands more.
* `FieldTheoryResults.DGGPR.IsBefore`: a figure before a plane, up to a height.

## Main results

* `FieldTheoryResults.DGGPR.footedFigure_linkedWord`: a word with strands.
* `FieldTheoryResults.DGGPR.notMem_guideBlock_of_mem_linkedWord`: the word without strands.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB DGGPR

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### Figures -/

section

variable {C : Type u} [Category.{v} C]

theorem image_place_Icc {h r : ℝ} (hr : 0 < r) (u v : ℝ) :
    (fun t => h + r * t) '' Icc u v = Icc (h + r * u) (h + r * v) := by
  simpa only [add_comm] using image_affine_Icc' hr h u v

theorem map_bot_figure (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Figure.map h (⊥ : Figure C) = ⊥ :=
  (Figure.map_eq_bot_iff _ _).2 rfl

theorem map_boxPlace_squeeze (a s h r : ℝ) (top : Bool) (T : Figure C) :
    (T.map (boxPlace a s h r)).map (squeeze top) =
      T.map (boxPlace a s (level top / 2 + 1 / 2 * h) (1 / 2 * r)) := by
  rw [squeeze_eq_boxPlace, Figure.map_map (differentiable_boxPlace _ _ _ _)
    (differentiable_boxPlace _ _ _ _), boxPlace_comp]
  simp

theorem tubeFigure_slide_self (A : Boundary C) (m : Block) :
    A.tubeFigure (Block.slide m m) = A.cylinder.map (Block.tube fun _ => m) := by
  rw [Boundary.tubeFigure, show Block.slide m m = fun _ => m from funext fun t => by
    rw [Block.slide, ← add_smul]
    simp]

theorem iSup_mem_append {ι : Type*} (l m : List ι) (T : ι → Figure C) :
    ⨆ z ∈ l ++ m, T z = (⨆ z ∈ l, T z) ⊔ ⨆ z ∈ m, T z := by
  simp only [List.mem_append, iSup_or, iSup_sup_eq]

/-- Cutting off the points below a height in a union. -/
theorem sep_sup {G S S' T T₀ K : Figure C}
    {P : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) → Prop} (e : T ⊔ S = T₀ ⊔ S' ⊔ K)
    (hK : ∀ z ∈ K.1, P z) (hS : S.2 = ∅) (hS' : S'.2 = ∅) :
    (({z ∈ S.1 ∪ (T ⊔ G).1 | P z}, (T ⊔ G).2) : Figure C) =
      ({z ∈ (⊥ : Figure C).1 ∪ (T₀ ⊔ G).1 | P z}, (T₀ ⊔ G).2) ⊔ (({z ∈ S'.1 | P z}, ∅) ⊔ K) := by
  have e1 : T.1 ∪ S.1 = T₀.1 ∪ S'.1 ∪ K.1 := congrArg Prod.fst e
  have e2 : T.2 ∪ S.2 = T₀.2 ∪ S'.2 ∪ K.2 := congrArg Prod.snd e
  rw [hS, hS', union_empty, union_empty] at e2
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · have e3 := Set.ext_iff.1 e1 z
    have e4 := hK z
    simp only [mem_union] at e3
    change (z ∈ S.1 ∨ z ∈ T.1 ∨ z ∈ G.1) ∧ P z ↔
      ((False ∨ z ∈ T₀.1 ∨ z ∈ G.1) ∧ P z) ∨ (z ∈ S'.1 ∧ P z) ∨ z ∈ K.1
    clear e1 e2 hK e hS hS'
    tauto
  · change T.2 ∪ G.2 = (T₀.2 ∪ G.2) ∪ (∅ ∪ K.2)
    rw [e2, empty_union, union_right_comm]

/-- The vertical ribbons over a row, at the heights `J`. -/
def standing (X : FreeMonoidalCategory (C × Bool)) (J : Set ℝ) : Figure C :=
  (rods (RibbonDiagramB.boundary X) J, ∅)

theorem map_standing (X : FreeMonoidalCategory (C × Bool)) (J : Set ℝ) {a s h r : ℝ} (hr : 0 < r) :
    (standing X J).map (boxPlace a s h r) =
      (standing X ((fun t => h + r * t) '' J)).map (boxPlace a s 0 1) := by
  have e : boxPlace a s h r = boxPlace a s 0 1 ∘ boxPlace 0 1 h r := by
    rw [boxPlace_comp]
    simp
  rw [e, ← Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _),
    standing, map_rods _ _ hr]
  rfl

theorem map_standing_squeeze (X : FreeMonoidalCategory (C × Bool)) (u v a s : ℝ) (top : Bool) :
    ((standing X (Icc u v)).map (boxPlace a s 0 1)).map (squeeze top) =
      (standing X (Icc ((level top + u) / 2) ((level top + v) / 2))).map (boxPlace a s 0 1) := by
  rw [map_boxPlace_squeeze, map_standing _ _ (by norm_num), image_place_Icc (by norm_num)]
  congr 3 <;> ring

theorem standing_sup (X : FreeMonoidalCategory (C × Bool)) (J J' : Set ℝ) :
    standing X J ⊔ standing X J' = standing X (J ∪ J') :=
  Prod.ext (rods_union _ _ _).symm (union_empty _)

/-! ### Figures before a plane -/

/-- Up to the height `h`, the figure lies before the plane `y = c`. -/
def IsBefore (c h : ℝ) (T : Figure C) : Prop :=
  (∀ z ∈ T.1, z.1.2.2 ≤ h → z.1.2.1 < c) ∧ ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≤ h → (κ.1 q).2.1 < c

variable {c c' h h' : ℝ} {T T' : Figure C}

theorem isBefore_bot : IsBefore c h (⊥ : Figure C) :=
  ⟨fun _ hz => hz.elim, fun _ hκ => hκ.elim⟩

theorem IsBefore.mono (hT : IsBefore c h T) (hc : c ≤ c') : IsBefore c' h T :=
  ⟨fun z hz hh => (hT.1 z hz hh).trans_le hc, fun κ hκ q hh => (hT.2 κ hκ q hh).trans_le hc⟩

theorem IsBefore.sup (hT : IsBefore c h T) (hT' : IsBefore c h T') : IsBefore c h (T ⊔ T') :=
  ⟨fun z hz => hz.elim (hT.1 z) (hT'.1 z), fun κ hκ => hκ.elim (hT.2 κ) (hT'.2 κ)⟩

theorem IsBefore.map (hT : IsBefore c' h' T) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ p, (f p).2.2 ≤ h → p.2.2 ≤ h' ∧ (p.2.1 < c' → (f p).2.1 < c)) :
    IsBefore c h (T.map f) := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩ hh
    exact (hf _ hh).2 (hT.1 z hz (hf _ hh).1)
  · rintro _ ⟨κ, hκ, rfl⟩ q hh
    exact (hf _ hh).2 (hT.2 κ hκ q (hf _ hh).1)

theorem IsBefore.squeeze (hT : IsBefore c h' T) {top : Bool} (hh : 2 * h ≤ level top + h') :
    IsBefore c h (T.map (squeeze top)) :=
  hT.map fun p hp => ⟨by
    change (level top + p.2.2) / 2 ≤ h at hp
    linarith, id⟩

theorem IsBefore.lHalf (hT : IsBefore c h T) :
    IsBefore (c / 2) h (T.map (Block.tube fun _ => Block.lHalf)) :=
  hT.map fun p hp => by
    rw [tube_lHalf_eq_boxPlace] at *
    simp only [boxPlace] at *
    exact ⟨by linarith, fun h => by linarith⟩

theorem IsBefore.rHalf (hT : IsBefore c h T) :
    IsBefore (1 / 2 + c / 2) h (T.map (Block.tube fun _ => Block.rHalf)) :=
  hT.map fun p hp => by
    rw [tube_rHalf_eq_boxPlace] at *
    simp only [boxPlace] at *
    exact ⟨by linarith, fun h => by linarith⟩

omit [Category.{v} C] in
/-- A place in the first half of a face. -/
theorem app_centre_lHalf_comp (X : FreeMonoidalCategory (C × Bool)) {m : Block}
    (hm : m ∈ places X) :
    (m.app (1 / 2, 1 / 2)).2 < 1 ∧ ((Block.lHalf.comp m).app (1 / 2, 1 / 2)).2 < 1 / 2 := by
  obtain ⟨-, -, -, h4, -, -, -, h8⟩ := isRect_of_mem_places X m hm
  have h : (m.app (1 / 2, 1 / 2)).2 < 1 := by
    rw [(app_lin_of_mem_places X hm).1]
    dsimp only
    linarith
  refine ⟨h, ?_⟩
  rw [Block.app_comp]
  simp only [Block.lHalf, Block.app_rect]
  linarith

end

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {a b : C × Bool}
  {X Y Z X' Y' Z' : FreeMonoidalCategory (C × Bool)}

theorem figure_tensor (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C X' Y') :
    (f.tensor g).figure = f.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      g.figure.map (Block.tube fun _ => Block.rHalf) := rfl

theorem figure_id_unit : (RibbonDiagramB.id (.unit : FreeMonoidalCategory (C × Bool))).figure = ⊥ :=
  (Boundary.cylinder_eq_bot_iff _).2 rfl

theorem figure_emptyCap {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] :
    (emptyCap : RibbonDiagramB C _ _).figure = ⊥ :=
  figure_struct_eq_bot _ rfl

/-- The rebracketing that changes nothing has the figure of the vertical ribbons. -/
theorem figure_struct_id : ∀ X : FreeMonoidalCategory (C × Bool),
    (RibbonDiagramB.struct (𝟙 X)).figure = (RibbonDiagramB.id X).figure
  | .of a => by
    change (⨆ z ∈ [((Block.one, Block.one), a)],
      (RibbonDiagramB.point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) = _
    have e : (Block.tube fun _ => Block.one) = id := by
      funext p
      simp [Block.tube, Block.app_one]
    simp only [List.mem_singleton, iSup_iSup_eq_left, tubeFigure_slide_self, e, Figure.map_id]
    rfl
  | .unit => by rw [figure_struct_eq_bot _ rfl, figure_id_unit]
  | .tensor X Y => by
    rw [figure_struct_tensor (𝟙 (X.tensor Y)) (𝟙 X) (𝟙 Y), figure_id_tensor, figure_tensor,
      figure_tensor, figure_struct_id X, figure_struct_id Y]

/-- Vertical ribbons on vertical ribbons. -/
theorem figure_id_comp_id (X : FreeMonoidalCategory (C × Bool)) :
    ((RibbonDiagramB.id X).comp (RibbonDiagramB.id X)).figure = (RibbonDiagramB.id X).figure := by
  change Figure.map _ (standing X (Icc 0 1)) ⊔ Figure.map _ (standing X (Icc 0 1)) =
    standing X (Icc 0 1)
  rw [squeeze_eq_boxPlace, squeeze_eq_boxPlace, standing, map_rods _ _ (by norm_num),
    map_rods _ _ (by norm_num), image_place_Icc (by norm_num), image_place_Icc (by norm_num)]
  refine (standing_sup _ _ _).trans ?_
  norm_num [level, standing]

/-- A graph beside vertical ribbons, between straight ribbons. -/
theorem figure_between_tensor (E : RibbonDiagramB C X Y) (L : FreeMonoidalCategory (C × Bool)) :
    (((RibbonDiagramB.id (X.tensor L)).comp (E.tensor (.id L))).comp
        (RibbonDiagramB.id (Y.tensor L))).figure =
      ((((RibbonDiagramB.id X).comp E).comp (RibbonDiagramB.id Y)).tensor (.id L)).figure := by
  have h := figure_id_comp_id L
  have h' : (((RibbonDiagramB.id L).comp (.id L)).comp (.id L)).figure =
      (RibbonDiagramB.id L).figure :=
    (congrArg (fun T => Figure.map _ T ⊔ _) h).trans h
  rw [figure_tensor _ (RibbonDiagramB.id L), ← h']
  change Figure.map _ (Figure.map _ (RibbonDiagramB.id (X.tensor L)).figure ⊔
      Figure.map _ (_ ⊔ _)) ⊔ Figure.map _ (RibbonDiagramB.id (Y.tensor L)).figure =
      Figure.map _ (Figure.map _ (_ ⊔ _) ⊔ _) ⊔ Figure.map _ (Figure.map _ (_ ⊔ _) ⊔ _)
  rw [figure_id_tensor, figure_id_tensor, figure_tensor, figure_tensor]
  simp only [Figure.map_sup, Figure.map_tube_const_squeeze]
  ac_rfl

/-- Two more entries at the end of a row stand still. -/
theorem figure_struct_guide {Q : FreeMonoidalCategory (C × Bool)} (a b : C × Bool)
    (s : X.tensor ((Q.tensor (.of a)).tensor (.of b)) ⟶ Y.tensor (guideRow (.of a) (.of b)))
    (s₀ : X.tensor ((Q.tensor .unit).tensor .unit) ⟶ Y.tensor (guideRow .unit .unit)) :
    (RibbonDiagramB.struct s).figure = (RibbonDiagramB.struct s₀).figure ⊔
      (RibbonDiagramB.id (guideRow (.of a) (.of b))).figure.map
        (Block.tube fun _ => Block.rHalf) := by
  have h : (places (X.tensor ((Q.tensor .unit).tensor .unit))).length =
      (places (Y.tensor (guideRow .unit .unit))).length := by
    rw [length_places, length_places, ends_eq_of_hom s₀]
  have h' : (places (X.tensor ((Q.tensor .unit).tensor .unit))).length =
      (ends (X.tensor ((Q.tensor .unit).tensor .unit))).length := length_places _
  have e : ((places (X.tensor ((Q.tensor (.of a)).tensor (.of b)))).zip
        (places (Y.tensor (guideRow (.of a) (.of b))))).zip
        (ends (X.tensor ((Q.tensor (.of a)).tensor (.of b)))) =
      ((places (X.tensor ((Q.tensor .unit).tensor .unit))).zip
        (places (Y.tensor (guideRow .unit .unit)))).zip
        (ends (X.tensor ((Q.tensor .unit).tensor .unit))) ++
      [((Block.rHalf.comp (Block.lHalf.comp (Block.rHalf.comp Block.one)),
          Block.rHalf.comp (Block.lHalf.comp (Block.rHalf.comp Block.one))), a),
        ((Block.rHalf.comp (Block.rHalf.comp Block.one),
          Block.rHalf.comp (Block.rHalf.comp Block.one)), b)] := by
    simp only [places, ends, List.map_append, List.map_cons, List.map_nil,
      List.append_nil, List.nil_append, ← List.append_assoc] at h h' ⊢
    generalize List.map Block.lHalf.comp (places X) ++ List.map Block.rHalf.comp
      (List.map Block.lHalf.comp (List.map Block.lHalf.comp (places Q))) = l at h h' ⊢
    generalize List.map Block.lHalf.comp (places Y) = m at h ⊢
    generalize ends X ++ ends Q = n at h' ⊢
    rw [List.append_assoc l, List.append_assoc m, List.append_assoc n, List.zip_append h,
      List.zip_append (by rw [List.length_zip, ← h, min_self, h'])]
    rfl
  change (⨆ z ∈ _, _) = (⨆ z ∈ _, _) ⊔ _
  rw [e, iSup_mem_append, figure_id_tensor, figure_tensor, figure_id_tensor, figure_tensor,
    figure_id_unit]
  simp only [Figure.map_sup, map_bot_figure, bot_sup_eq,
    Figure.map_tube_tube contDiff_const contDiff_const]
  congr 1
  simp only [List.mem_cons, List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left,
    tubeFigure_slide_self, Block.comp_one]
  rfl

/-- The expression `D` draws what `D₀` draws, and two strands with the colours `a`, `b`. -/
def AddsStrands (a b : C × Bool) (D : RibbonDiagramB C X Y) (D₀ : RibbonDiagramB C X' Y') : Prop :=
  D.figure = D₀.figure ⊔
    (RibbonDiagramB.id (guideRow (.of a) (.of b))).figure.map (Block.tube fun _ => Block.rHalf)

theorem AddsStrands.comp {f : RibbonDiagramB C X Y} {f₀ : RibbonDiagramB C X' Y'}
    {g : RibbonDiagramB C Y Z} {g₀ : RibbonDiagramB C Y' Z'} (hf : AddsStrands a b f f₀)
    (hg : AddsStrands a b g g₀) : AddsStrands a b (f.comp g) (f₀.comp g₀) := by
  unfold AddsStrands at *
  conv_rhs => rw [← figure_id_comp_id]
  change f.figure.map _ ⊔ g.figure.map _ = (_ ⊔ _) ⊔ Figure.map _ (_ ⊔ _)
  rw [hf, hg]
  simp only [Figure.map_sup, Figure.map_tube_const_squeeze]
  ac_rfl

theorem AddsStrands.tensor (f : RibbonDiagramB C X Y) {Z Z' : FreeMonoidalCategory (C × Bool)}
    {g : RibbonDiagramB C X' Y'} {g₀ : RibbonDiagramB C Z Z'}
    (hg : g.figure = g₀.figure ⊔ (RibbonDiagramB.id (guideRow (.of a) (.of b))).figure) :
    AddsStrands a b (f.tensor g) (f.tensor g₀) := by
  rw [AddsStrands, figure_tensor, figure_tensor, hg, Figure.map_sup, sup_assoc]

/-- A part with two strands below a figure with two strands. -/
theorem AddsStrands.figure_step {D : RibbonDiagramB C X Y} {D₀ : RibbonDiagramB C X' Y'}
    (hD : AddsStrands a b D D₀) {r h q h' q' : ℝ} (hr : r ≤ 0) (hh : h' = h / 2) (hq : q' = q / 2)
    {T T₀ E : Figure C}
    (hT : T ⊔ (standing (guideRow (.of a) (.of b)) (Icc (2 * r - 1) 0)).map
        (boxPlace (1 / 2) (1 / 2) 0 1) =
      T₀ ⊔ (standing (guideRow (.of a) (.of b)) (Icc (2 * r - 1) (1 - h))).map
        (boxPlace (1 / 2) (1 / 2) 0 1) ⊔ E.map (boxPlace (1 / 2) (1 / 2) (1 - h) q)) :
    D.figure.map (squeeze false) ⊔ T.map (squeeze true) ⊔
        (standing (guideRow (.of a) (.of b)) (Icc r 0)).map (boxPlace (1 / 2) (1 / 2) 0 1) =
      D₀.figure.map (squeeze false) ⊔ T₀.map (squeeze true) ⊔
        (standing (guideRow (.of a) (.of b)) (Icc r (1 - h'))).map
          (boxPlace (1 / 2) (1 / 2) 0 1) ⊔ E.map (boxPlace (1 / 2) (1 / 2) (1 - h') q') := by
  subst hh hq
  have h0 : level false = 0 := rfl
  have h1 : level true = 1 := rfl
  have e : ((RibbonDiagramB.id (guideRow (.of a) (.of b))).figure.map
        (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
        (standing (guideRow (.of a) (.of b)) (Icc r 0)).map (boxPlace (1 / 2) (1 / 2) 0 1) =
      ((standing (guideRow (.of a) (.of b)) (Icc (2 * r - 1) 0)).map
        (boxPlace (1 / 2) (1 / 2) 0 1)).map (squeeze true) := by
    change Figure.map _ (Figure.map _ (standing _ (Icc 0 1))) ⊔ _ = _
    rw [tube_rHalf_eq_boxPlace, map_standing_squeeze, map_standing_squeeze,
      ← Figure.map_sup, standing_sup, h0, h1, zero_add, zero_div, zero_add, union_comm,
      Icc_union_Icc_eq_Icc hr (by norm_num)]
    congr 3 <;> ring
  rw [hD, Figure.map_sup, sup_right_comm, sup_assoc _ _ (Figure.map _ (standing _ _)), e, sup_assoc,
    sup_comm (Figure.map (squeeze true) _), ← Figure.map_sup, hT, Figure.map_sup, Figure.map_sup,
    map_standing_squeeze, map_boxPlace_squeeze, h1, show (1 + (2 * r - 1)) / 2 = r by ring,
    show (1 + (1 - h)) / 2 = 1 - h / 2 by ring, show 1 / 2 + 1 / 2 * (1 - h) = 1 - h / 2 by ring,
    show 1 / 2 * q = q / 2 by ring, ← sup_assoc, ← sup_assoc]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a long foot. -/
theorem map_cylinder_guide (a b : C × Bool) {h : ℝ} (hh : -18 < h) :
    Figure.map (fun p => (p.1, 1 / 2 + p.2.1 / 2, (h + 18) * p.2.2 - 18))
        (RibbonDiagramB.boundary (guideRow (.of a) (.of b))).cylinder =
      (standing (guideRow (.of a) (.of b)) (Icc (-18) h)).map (boxPlace (1 / 2) (1 / 2) 0 1) := by
  have e : (fun p : ℝ × ℝ × ℝ => (p.1, 1 / 2 + p.2.1 / 2, (h + 18) * p.2.2 - 18)) =
      boxPlace (1 / 2) (1 / 2) (-18) (h + 18) := by
    funext p
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace] <;> ring
  rw [e]
  refine (map_standing _ (Icc 0 1) (by linarith)).trans ?_
  rw [image_place_Icc (by linarith)]
  congr 3 <;> ring

/-- The feet of a row with two strands. -/
theorem map_cylinder_row (a b : C × Bool) :
    Figure.map (fun p => (p.1, p.2.1, 18 * p.2.2 - 18))
        (RibbonDiagramB.boundary ((FreeMonoidalCategory.unit.tensor .unit).tensor
          (guideRow (.of a) (.of b)))).cylinder =
      (standing (guideRow (.of a) (.of b)) (Icc (-18) 0)).map (boxPlace (1 / 2) (1 / 2) 0 1) := by
  have e : (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, 18 * p.2.2 - 18)) = boxPlace 0 1 (-18) 18 := by
    funext p
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace] <;> ring
  rw [e]
  change Figure.map (boxPlace 0 1 (-18) 18) (RibbonDiagramB.id
    ((FreeMonoidalCategory.unit.tensor .unit).tensor (guideRow (.of a) (.of b)))).figure = _
  rw [figure_id_tensor, figure_tensor, figure_id_tensor, figure_tensor, figure_id_unit,
    map_bot_figure, map_bot_figure, sup_idem, map_bot_figure, bot_sup_eq, tube_rHalf_eq_boxPlace,
    Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _),
    boxPlace_comp]
  refine (map_standing _ (Icc 0 1) (by norm_num)).trans ?_
  rw [image_place_Icc (by norm_num)]
  norm_num

/-! ### Expressions before a plane -/

variable {c h : ℝ}

theorem isBefore_figure (E : RibbonDiagramB C X Y) (h : ℝ) : IsBefore 1 h E.figure :=
  ⟨fun _ hz _ => (mem_slab_of_mem_figure E hz).1.2,
    fun _ hκ q _ => (mem_openCube_of_mem_figure_snd E hκ q).1.2.2⟩

/-- There is nothing below an expression. -/
theorem isBefore_of_neg (E : RibbonDiagramB C X Y) (hh : h < 0) : IsBefore c h E.figure :=
  ⟨fun _ hz h' => absurd ((mem_slab_of_mem_figure E hz).2.1.trans h') hh.not_ge,
    fun _ hκ q h' => absurd ((mem_openCube_of_mem_figure_snd E hκ q).2.1.le.trans h') hh.not_ge⟩

/-- The bottom of an expression. -/
theorem isBefore_bottom (E : RibbonDiagramB C X Y)
    (hX : IsBefore c 0 (RibbonDiagramB.id X).figure) : IsBefore c 0 E.figure := by
  refine ⟨fun z hz h => ?_, fun κ hκ q h => ?_⟩
  · have h0 : z.1.2.2 = level false := le_antisymm h (mem_slab_of_mem_figure E hz).2.1
    exact hX.1 z ((mem_figure_iff_of_height_eq_level E false h0).1 hz) h
  · exact absurd h (mem_openCube_of_mem_figure_snd E hκ q).2.1.not_ge

theorem isBefore_tensor (f : RibbonDiagramB C X Y) {g : RibbonDiagramB C X' Y'}
    (hg : IsBefore (1 / 4) h g.figure) : IsBefore (5 / 8) h (f.tensor g).figure :=
  ((isBefore_figure f h).lHalf.mono (by norm_num)).sup (hg.rHalf.mono (by norm_num))

/-- A rebracketing between rows before a plane. -/
theorem isBefore_struct (s : X ⟶ Y) (hX : ∀ m ∈ places X, (m.app (1 / 2, 1 / 2)).2 < c)
    (hY : ∀ m ∈ places Y, (m.app (1 / 2, 1 / 2)).2 < c) (h : ℝ) :
    IsBefore c h (RibbonDiagramB.struct s).figure := by
  change IsBefore c h (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
    (RibbonDiagramB.point z.2).tubeFigure (Block.slide z.1.1 z.1.2))
  refine ⟨fun w hw _ => ?_, fun w hw => ?_⟩
  · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hw
    obtain ⟨z, hz, hw⟩ := hw
    obtain ⟨hm, hm'⟩ := List.of_mem_zip (List.of_mem_zip hz).1
    obtain ⟨a, ha, t, -, x, -, y, -, u, rfl⟩ :=
      (Boundary.mem_tubeFigure_fst _ (Block.contDiff_slide _ _) w).1 hw
    obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), z.2.1, z.2.2) := ha
    have h3 := smoothStep_nonneg (1 / 3) (2 / 3) t
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) t
    have e : ((Block.slide z.1.1 z.1.2 t).app (1 / 2, 1 / 2)).2 =
        (1 - smoothStep (1 / 3) (2 / 3) t) * (z.1.1.app (1 / 2, 1 / 2)).2 +
          smoothStep (1 / 3) (2 / 3) t * (z.1.2.app (1 / 2, 1 / 2)).2 := by
      simp only [Block.app_snd, Block.slide, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    refine e.trans_lt (lt_of_le_of_lt ?_ (max_lt (hX _ hm) (hY _ hm')))
    nlinarith [le_max_left (z.1.1.app (1 / 2, 1 / 2)).2 (z.1.2.app (1 / 2, 1 / 2)).2,
      le_max_right (z.1.1.app (1 / 2, 1 / 2)).2 (z.1.2.app (1 / 2, 1 / 2)).2]
  · simp only [Prod.snd_iSup, iSup_eq_iUnion, Boundary.tubeFigure_snd, iUnion_empty] at hw
    exact hw.elim

end

/-! ### Words -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- A little arc beside a row, between straight ribbons. -/
theorem figure_littleArc (L : FreeMonoidalCategory (C × Bool)) (X : C) :
    (((RibbonDiagramB.id (FreeMonoidalCategory.unit.tensor L)).comp (littleArc L X)).comp
        (RibbonDiagramB.id ((cyclePair X).tensor L))).figure =
      ((((RibbonDiagramB.id .unit).comp (RibbonDiagramB.nestedCup (.of (X, false)))).comp
        (RibbonDiagramB.id (cyclePair X))).tensor (.id L)).figure :=
  figure_between_tensor (X := .unit) (Y := cyclePair X) (.nestedCup (.of (X, false))) L

/-- The part of a word with one cycle, with strands. -/
theorem addsStrands_levelWord (a b : C × Bool) (P B : FreeMonoidalCategory (C × Bool)) (X : C) :
    AddsStrands a b (levelWord i (.of a) (.of b) P B X (littleArc (.of a) X))
      (levelWord i .unit .unit P B X (littleArc .unit X)) := by
  refine AddsStrands.comp (AddsStrands.tensor _ ?_) (AddsStrands.comp (figure_struct_guide a b _ _)
    (AddsStrands.comp (AddsStrands.tensor _ ?_) ?_))
  · rw [figure_tensor, figure_tensor, figure_littleArc, figure_littleArc]
    generalize ((RibbonDiagramB.id .unit).comp (RibbonDiagramB.nestedCup (.of (X, false)))).comp
        (RibbonDiagramB.id (cyclePair X)) = E
    rw [figure_tensor, figure_tensor, figure_id_unit, figure_id_tensor,
      figure_tensor, figure_id_tensor, figure_tensor, figure_id_unit]
    simp only [Figure.map_sup, map_bot_figure, sup_bot_eq, bot_sup_eq]
    ac_rfl
  · rw [figure_id_tensor (.tensor .unit .unit) .unit, figure_tensor, figure_id_tensor .unit .unit,
      figure_tensor, figure_id_unit]
    simp only [map_bot_figure, sup_bot_eq, bot_sup_eq]
  · have h := fun L R : FreeMonoidalCategory (C × Bool) => figure_struct_tensor
      ((α_ P (cyclePair X) (B.tensor (.of (F, true)))).inv ▷ guideRow L R)
      (α_ P (cyclePair X) (B.tensor (.of (F, true)))).inv (𝟙 (guideRow L R))
    refine (h _ _).trans (Eq.trans ?_ (congrArg (· ⊔ _) (h .unit .unit).symm))
    rw [figure_tensor, figure_tensor, figure_struct_id,
      figure_struct_eq_bot (𝟙 (guideRow .unit .unit)) rfl, map_bot_figure, sup_bot_eq]

/-- The part of a word with one cycle, without strands. -/
theorem isBefore_levelWord (P B : FreeMonoidalCategory (C × Bool)) (X : C) (h : ℝ) :
    IsBefore (5 / 8) h (levelWord i .unit .unit P B X (littleArc .unit X)).figure := by
  have hcomp : ∀ {X Y Z : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB C X Y}
      {g : RibbonDiagramB C Y Z}, (∀ h, IsBefore (5 / 8) h f.figure) →
      (∀ h, IsBefore (5 / 8) h g.figure) → ∀ h, IsBefore (5 / 8) h (f.comp g).figure :=
    fun hf hg h => ((hf (2 * h - level false)).squeeze (by linarith)).sup
      ((hg (2 * h - level true)).squeeze (by linarith))
  have hm : ∀ {X : FreeMonoidalCategory (C × Bool)}, ∀ m ∈ places (X.tensor (guideRow .unit .unit)),
      (m.app (1 / 2, 1 / 2)).2 < 5 / 8 := fun {X} m hm => by
    simp only [places, List.map_nil, List.append_nil, List.mem_map] at hm
    obtain ⟨m, hm, rfl⟩ := hm
    linarith [(app_centre_lHalf_comp X hm).2]
  refine hcomp (fun h => isBefore_tensor _ ?_) (hcomp (isBefore_struct _ (fun m hm => ?_) hm)
    (hcomp (fun h => isBefore_tensor _ ?_) (isBefore_struct _ hm hm))) h
  · rw [figure_tensor, figure_littleArc, figure_tensor, figure_id_unit, map_bot_figure, sup_bot_eq,
      sup_bot_eq]
    exact (isBefore_figure _ h).lHalf.lHalf.mono (by norm_num)
  · simp only [places, List.map_nil, List.append_nil, List.mem_append, List.mem_map] at hm
    obtain ⟨m, hm, rfl⟩ | ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩ := hm
    · linarith [(app_centre_lHalf_comp (P.tensor B) (m := m) (by simpa [places] using hm)).2]
    · have := (app_centre_lHalf_comp (cyclePair X) (m := m)
        (by simpa [places, eq_comm] using hm)).1
      rw [Block.app_comp, Block.app_comp, Block.app_comp]
      simp only [Block.lHalf, Block.rHalf, Block.app_rect]
      linarith
  · rw [figure_id_tensor (.tensor .unit .unit) .unit, figure_tensor, figure_id_tensor .unit .unit,
      figure_tensor, figure_id_unit, map_bot_figure, map_bot_figure, sup_idem, map_bot_figure,
      sup_idem]
    exact isBefore_bot

variable {i}

/-- The word with strands `a`, `b` draws what the word without them draws, and the strands up to
the height of the cap. -/
theorem figure_cycleWord (a b : C × Bool) (cap : RibbonDiagramB C (guideRow (.of a) (.of b)) .unit)
    (c : ℕ → C) : ∀ (n : ℕ) (P B : FreeMonoidalCategory (C × Bool))
    (x : RibbonDiagramB.obj (blueRow F n B) ⟶ 𝟙_ C) (r : ℝ), r ≤ 0 →
    (cycleWord i cap (fun j => littleArc (.of a) (c j)) n P B x).figure ⊔
        (standing (guideRow (.of a) (.of b)) (Icc r 0)).map (boxPlace (1 / 2) (1 / 2) 0 1) =
      (cycleWord i emptyCap (fun j => littleArc .unit (c j)) n P B x).figure ⊔
        (standing (guideRow (.of a) (.of b)) (Icc r (1 - (1 / 2) ^ n))).map
          (boxPlace (1 / 2) (1 / 2) 0 1) ⊔
        cap.figure.map (boxPlace (1 / 2) (1 / 2) (1 - (1 / 2) ^ n) ((1 / 2) ^ n / 2))
  | 0, P, B, x, r, hr => by
    change Figure.map _ (Figure.map _ _ ⊔ Figure.map _ cap.figure) ⊔ _ ⊔ _ =
      Figure.map _ (Figure.map _ _ ⊔ Figure.map _ emptyCap.figure) ⊔ _ ⊔ _ ⊔ _
    rw [Figure.map_sup, Figure.map_sup, figure_emptyCap, map_bot_figure, map_bot_figure,
      tube_rHalf_eq_boxPlace, map_boxPlace_squeeze]
    norm_num [level]
    ac_rfl
  | n + 1, P, B, x, r, hr =>
    (addsStrands_levelWord i a b P B (c n)).figure_step hr (by ring) (by ring)
      (figure_cycleWord a b cap c n (P.tensor (cyclePair (c n))) (B.tensor (.of (F, true))) x
        (2 * r - 1) (by linarith))

theorem isBefore_cycleWord (c : ℕ → C) : ∀ (n : ℕ) (P B : FreeMonoidalCategory (C × Bool))
    (x : RibbonDiagramB.obj (blueRow F n B) ⟶ 𝟙_ C), IsBefore (5 / 8) (1 - (1 / 2) ^ n / 2)
      (cycleWord i emptyCap (fun j => littleArc .unit (c j)) n P B x).figure
  | 0, P, B, x => by
    refine IsBefore.sup ((isBefore_tensor _ (h := 1) ?_).squeeze (by norm_num [level]))
      ((isBefore_bottom _ ?_).squeeze (by norm_num [level]))
    · rw [figure_emptyCap]
      exact isBefore_bot
    · rw [figure_id_tensor]
      refine isBefore_tensor _ ?_
      rw [figure_id_unit]
      exact isBefore_bot
  | n + 1, P, B, x =>
    IsBefore.sup ((isBefore_levelWord i P B (c n) 2).squeeze (by
        have : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        simp only [level, Bool.false_eq_true, if_false]
        linarith))
      ((isBefore_cycleWord c n (P.tensor (cyclePair (c n))) (B.tensor (.of (F, true))) x).squeeze
        (by
          simp only [level, if_true, pow_succ]
          linarith))

/-- **A word with strands** is the word without them and the strands with their cap. -/
theorem footedFigure_linkedWord (A : C)
    (cap : RibbonDiagramB C (guideRow (.of (A, true)) (.of (A, false))) .unit) (c : ℕ → C) (n : ℕ)
    (x : RibbonDiagramB.obj (blueRow F n .unit) ⟶ 𝟙_ C) :
    footedFigure (linkedWord i cap (fun j => littleArc (.of (A, true)) (c j)) n x) =
      footedFigure (linkedWord i emptyCap (fun j => littleArc .unit (c j)) n x) ⊔
        guideFigure A cap ((1 - (1 / 2) ^ n) / 2) ((1 / 2) ^ n / 4) := by
  have h := congrArg (Figure.map (squeeze false)) (figure_cycleWord (i := i) (A, true) (A, false)
    cap c n .unit .unit x (-36) (by norm_num))
  have h0 : level false = 0 := rfl
  rw [Figure.map_sup, Figure.map_sup, Figure.map_sup, map_standing_squeeze, map_standing_squeeze,
    map_boxPlace_squeeze, h0, zero_add, zero_add, zero_add, zero_div, zero_add,
    show (-36 / 2 : ℝ) = -18 by norm_num,
    show 1 / 2 * (1 - (1 / 2 : ℝ) ^ n) = (1 - (1 / 2) ^ n) / 2 by ring,
    show 1 / 2 * ((1 / 2 : ℝ) ^ n / 2) = (1 / 2) ^ n / 4 by ring] at h
  have hn : 0 ≤ (1 - (1 / 2 : ℝ) ^ n) / 2 := by
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have e : (fun p : ℝ × ℝ × ℝ => (p.1, 1 / 2 + p.2.1 / 2,
      (1 - (1 / 2 : ℝ) ^ n) / 2 + (1 / 2) ^ n / 4 * p.2.2)) =
      boxPlace (1 / 2) (1 / 2) ((1 - (1 / 2) ^ n) / 2) ((1 / 2) ^ n / 4) := by
    funext p
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [boxPlace]
    ring
  have hR : Figure.map (fun p => (p.1, p.2.1, 18 * p.2.2 - 18))
      (RibbonDiagramB.boundary ((FreeMonoidalCategory.unit.tensor .unit).tensor
        (guideRow .unit .unit))).cylinder = (⊥ : Figure C) := by
    refine (congrArg (Figure.map _) ((Boundary.cylinder_eq_bot_iff _).2 ?_)).trans
      (map_bot_figure _)
    simp [RibbonDiagramB.boundary, Boundary.tensor, Boundary.empty]
  unfold footedFigure guideFigure
  rw [map_cylinder_row, hR, map_cylinder_guide _ _ (by linarith), e]
  refine sep_sup h ?_ (image_empty _) (image_empty _)
  rintro _ ⟨z, hz, rfl⟩
  have := (mem_cube_of_mem_figure cap hz).2.1
  change -18 < (1 - (1 / 2) ^ n) / 2 + (1 / 2) ^ n / 4 * z.1.2.2
  have : 0 ≤ (1 / 2) ^ n / 4 * z.1.2.2 := by positivity
  linarith

/-- **The word without strands** leaves their block free. -/
theorem notMem_guideBlock_of_mem_linkedWord (c : ℕ → C) (n : ℕ)
    (x : RibbonDiagramB.obj (blueRow F n .unit) ⟶ 𝟙_ C) :
    (∀ z ∈ (linkedWord i emptyCap (fun j => littleArc .unit (c j)) n x).figure.1,
      z.1 ∉ guideBlock ((1 - (1 / 2) ^ n) / 2 + (1 / 2) ^ n / 4)) ∧
    ∀ κ ∈ (linkedWord i emptyCap (fun j => littleArc .unit (c j)) n x).figure.2, ∀ q,
      κ.1 q ∉ guideBlock ((1 - (1 / 2) ^ n) / 2 + (1 / 2) ^ n / 4) := by
  have h : IsBefore (5 / 8) ((1 - (1 / 2) ^ n) / 2 + (1 / 2) ^ n / 4)
      (linkedWord i emptyCap (fun j => littleArc .unit (c j)) n x).figure := by
    refine IsBefore.sup ((isBefore_cycleWord c n .unit .unit x).squeeze ?_)
      ((isBefore_of_neg _ (h := -((1 / 2) ^ n / 2)) ?_).squeeze ?_)
    · simp only [level, Bool.false_eq_true, if_false]
      linarith
    · have : 0 < (1 / 2 : ℝ) ^ n := by positivity
      linarith
    · simp only [level, if_true]
      linarith
  exact ⟨fun z hz hg => (h.1 z hz hg.2.2.2).not_ge hg.2.1.1,
    fun κ hκ q hg => (h.2 κ hκ q hg.2.2.2).not_ge hg.2.1.1⟩

end FieldTheoryResults.DGGPR

end
