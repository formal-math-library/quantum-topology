/-
Drawn expressions that carry marked slots from the bottom to the top.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.Straighten
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.BraidPaths

/-!
# Slots carried through drawn expressions

A marked row is a row of signed colours that depends on the colours of slots only at the entries
of the slots.  A family of expressions between marked rows threads the slots when its drawings
consist of one figure, whatever the colours, and of the ribbons of the slots, which run through
the heights in the order of the slots.  Composites, juxtapositions, rebracketings, crossings past
rows without slots and constant expressions thread the slots.

## Main definitions

* `FieldTheoryResults.Orbifold.MarkedRow`, `FieldTheoryResults.Orbifold.MarkedRow.IsMarked`: marked rows.
* `FieldTheoryResults.Orbifold.IsTrack`: the curve of a slot.
* `FieldTheoryResults.Orbifold.IsThreaded`: threading.

## Main results

* `FieldTheoryResults.Orbifold.IsThreaded.comp`, `FieldTheoryResults.Orbifold.IsThreaded.tensor`,
  `FieldTheoryResults.Orbifold.isThreaded_assoc`, `FieldTheoryResults.Orbifold.isThreaded_crossing`: the rules.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} {n : ℕ}

/-- A row of signed colours that depends on colours of slots, with the slots that it has and
their places. -/
structure MarkedRow (C : Type u) (n : ℕ) where
  /-- The row, at colours of the slots. -/
  row : (Fin n → C) → FreeMonoidalCategory (C × Bool)
  /-- The slots in the row. -/
  slots : Set (Fin n)
  /-- The place of a slot in the square. -/
  place : Fin n → ℝ × ℝ

namespace MarkedRow

/-- A row without slots. -/
def fixed (X : FreeMonoidalCategory (C × Bool)) : MarkedRow C n :=
  ⟨fun _ => X, ∅, fun _ => (1 / 2, 1 / 2)⟩

/-- The row of one slot, of the direction `d`. -/
def slot (d : Bool) (j : Fin n) : MarkedRow C n :=
  ⟨fun a => .of (a j, d), {j}, fun _ => (1 / 2, 1 / 2)⟩

open scoped Classical in
/-- The juxtaposition of two marked rows. -/
def tensor (M N : MarkedRow C n) : MarkedRow C n :=
  ⟨fun a => (M.row a).tensor (N.row a), M.slots ∪ N.slots, fun j =>
    if j ∈ M.slots then Block.lHalf.app (M.place j) else Block.rHalf.app (N.place j)⟩

/-- The slots of the first row come before those of the second. -/
def SlotsBefore (M N : MarkedRow C n) : Prop :=
  ∀ i ∈ M.slots, ∀ j ∈ N.slots, i < j

/-- The row depends on the colours at its slots only, which stand in their order. -/
def IsMarked (d : Bool) (M : MarkedRow C n) : Prop :=
  (∀ j ∈ M.slots, M.place j ∈ openSquare) ∧
    (∀ i ∈ M.slots, ∀ j ∈ M.slots, i < j → (M.place i).2 < (M.place j).2) ∧
    ∃ P₀ : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool), ∀ a, (boundary (M.row a)).pts =
      P₀ ∪ (fun j => (M.place j, ((1 : ℝ), (0 : ℝ)), a j, d)) '' M.slots

variable {d : Bool}

/-- The place of a slot of the first of two juxtaposed rows. -/
theorem place_tensor_of_mem {M N : MarkedRow C n} {j : Fin n} (h : j ∈ M.slots) :
    (M.tensor N).place j = Block.lHalf.app (M.place j) :=
  if_pos h

/-- The place of a slot of the second of two juxtaposed rows. -/
theorem place_tensor_of_notMem {M N : MarkedRow C n} {j : Fin n} (h : j ∉ M.slots) :
    (M.tensor N).place j = Block.rHalf.app (N.place j) :=
  if_neg h

/-- A row without slots is marked. -/
theorem isMarked_fixed (X : FreeMonoidalCategory (C × Bool)) :
    (fixed X : MarkedRow C n).IsMarked d :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, (boundary X).pts, fun _ => by simp [fixed]⟩

/-- The row of one slot is marked. -/
theorem isMarked_slot (j : Fin n) : (slot d j : MarkedRow C n).IsMarked d := by
  refine ⟨fun _ _ => by simp [slot, openSquare]; norm_num, fun i hi i' hi' h => ?_, ∅,
    fun a => ?_⟩
  · cases hi
    cases hi'
    exact absurd h (lt_irrefl _)
  · simp [slot, boundary, point]

/-- The juxtaposition of marked rows is marked. -/
theorem IsMarked.tensor {M N : MarkedRow C n} (hM : M.IsMarked d) (hN : N.IsMarked d)
    (hb : M.SlotsBefore N) : (M.tensor N).IsMarked d := by
  obtain ⟨hMs, hMo, PM, hMp⟩ := hM
  obtain ⟨hNs, hNo, PN, hNp⟩ := hN
  have hdisj : ∀ j ∈ N.slots, j ∉ M.slots := fun j hj h => lt_irrefl j (hb j h j hj)
  have hl : ∀ p ∈ openSquare, (Block.lHalf.app p).2 < 1 / 2 := fun p hp => by
    simp only [Block.lHalf, Block.app_rect]; linarith [hp.2.2]
  have hr : ∀ p ∈ openSquare, 1 / 2 < (Block.rHalf.app p).2 := fun p hp => by
    simp only [Block.rHalf, Block.app_rect]; linarith [hp.2.1]
  refine ⟨?_, ?_, Boundary.movePt Block.lHalf '' PM ∪ Boundary.movePt Block.rHalf '' PN,
    fun a => ?_⟩
  · rintro j (hj | hj)
    · rw [place_tensor_of_mem hj]
      exact Block.isRect_lHalf.app_mem (hMs j hj)
    · rw [place_tensor_of_notMem (hdisj j hj)]
      exact Block.isRect_rHalf.app_mem (hNs j hj)
  · rintro i (hi | hi) j (hj | hj) hij
    · rw [place_tensor_of_mem hi, place_tensor_of_mem hj]
      simp only [Block.lHalf, Block.app_rect]
      linarith [hMo i hi j hj hij]
    · rw [place_tensor_of_mem hi, place_tensor_of_notMem (hdisj j hj)]
      exact (hl _ (hMs i hi)).trans (hr _ (hNs j hj))
    · exact absurd hij (not_lt.2 (hb j hj i hi).le)
    · rw [place_tensor_of_notMem (hdisj i hi), place_tensor_of_notMem (hdisj j hj)]
      simp only [Block.rHalf, Block.app_rect]
      linarith [hNo i hi j hj hij]
  · show ((boundary (M.row a)).tensor (boundary (N.row a))).pts = _
    show Boundary.movePt _ '' _ ∪ Boundary.movePt _ '' _ = _
    rw [hMp, hNp, image_union, image_union, image_image, image_image]
    show _ = _ ∪ _ '' (M.slots ∪ N.slots)
    have eM : (fun j => Boundary.movePt Block.lHalf (M.place j, ((1 : ℝ), (0 : ℝ)), a j, d)) ''
        M.slots =
        (fun j => ((M.tensor N).place j, ((1 : ℝ), (0 : ℝ)), a j, d)) '' M.slots :=
      image_congr fun j hj => by
        rw [place_tensor_of_mem hj]
        simp [Boundary.movePt, Block.lHalf, Block.lin_rect]
    have eN : (fun j => Boundary.movePt Block.rHalf (N.place j, ((1 : ℝ), (0 : ℝ)), a j, d)) ''
        N.slots =
        (fun j => ((M.tensor N).place j, ((1 : ℝ), (0 : ℝ)), a j, d)) '' N.slots :=
      image_congr fun j hj => by
        rw [place_tensor_of_notMem (hdisj j hj)]
        simp [Boundary.movePt, Block.rHalf, Block.lin_rect]
    rw [eM, eN, image_union, union_union_union_comm]

end MarkedRow

/-- The curve of a slot from the point `p` to the point `q`: smooth, in the open square and at
rest near the ends. -/
def IsTrack (c : ℝ → ℝ × ℝ) (p q : ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ c ∧ (∀ z, c z ∈ openSquare) ∧
    ∃ η > 0, (∀ z ≤ η, c z = p) ∧ ∀ z, 1 - η ≤ z → c z = q

/-- A track moved by a rectangle. -/
theorem IsTrack.app {c : ℝ → ℝ × ℝ} {p q : ℝ × ℝ} (h : IsTrack c p q) {m : Block}
    (hm : Block.IsRect m) : IsTrack (fun z => m.app (c z)) (m.app p) (m.app q) := by
  obtain ⟨hc, hs, η, hη, h0, h1⟩ := h
  exact ⟨Block.contDiff_app contDiff_const hc, fun z => hm.app_mem (hs z), η, hη,
    fun z hz => congrArg m.app (h0 z hz), fun z hz => congrArg m.app (h1 z hz)⟩

variable [Category.{v} C]

/-- The framing of a ribbon counts up to positive factors. -/
theorem curveFigure_smul_framing {γ ν : ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ} (hf : ∀ s, 0 < f s) (σ : ℝ)
    (X : C) : curveFigure γ (fun s => f s • ν s) σ X = curveFigure γ ν σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y * f s, mul_pos hy (hf s), e, by rw [smul_smul]⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y / f s, div_pos hy (hf s), e, by
      rw [smul_smul, div_mul_cancel₀ y (hf s).ne']⟩

/-- The image of a figure indexed by the members of a set. -/
theorem map_iSup_mem {ι : Type*} (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (s : Set ι) (T : ι → Figure C) :
    (⨆ i ∈ s, T i).map h = ⨆ i ∈ s, (T i).map h := by
  rw [iSup_subtype', iSup_subtype', Figure.map_iSup]

/-- The ribbon over a curve moved by a rectangle. -/
theorem lineFigure_map_tube {c : ℝ → ℝ × ℝ} (hc : Differentiable ℝ c) {m : Block}
    (hm : Block.IsRect m) (σ : ℝ) (X : C) :
    (lineFigure c σ X).map (Block.tube fun _ => m) = lineFigure (fun z => m.app (c z)) σ X := by
  have hγ : Differentiable ℝ fun z => (((c z).1, (c z).2, z) : ℝ × ℝ × ℝ) :=
    hc.fst.prodMk (hc.snd.prodMk differentiable_id)
  have hd : Differentiable ℝ (Block.tube fun _ => m) := fun p =>
    (Block.hasFDerivAt_tube_const m p).differentiableAt
  refine (curveFigure_map σ X (γ' := fun z => ((m.app (c z)).1, (m.app (c z)).2, z))
    (ν' := fun _ => m.2.1.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (fun s _ => rfl) (fun s _ => ?_)
    fun s _ => ?_).trans (curveFigure_smul_framing (fun _ => hm.2.2.1) σ X)
  · exact (deriv_comp_space (hd _) (hγ s)).symm.trans (congrArg (deriv · s) rfl)
  · rw [Block.fderiv_tube_const]
    obtain ⟨h1, h2, -⟩ := hm
    simp [Block.linTube_apply, Block.lin, h1]

/-- The ribbons over two curves that meet at rest, squeezed into the halves of the cube, form
the ribbon over the joined curve. -/
theorem lineFigure_squeeze {c c' : ℝ → ℝ × ℝ} {p q r : ℝ × ℝ} (h : IsTrack c p q)
    (h' : IsTrack c' q r) (σ : ℝ) (X : C) :
    (lineFigure c σ X).map (squeeze false) ⊔ (lineFigure c' σ X).map (squeeze true) =
      lineFigure (fun z => c (2 * z) + c' (2 * z - 1) - q) σ X := by
  obtain ⟨hc, -, η, hη, hc0, hc1⟩ := h
  obtain ⟨hc', -, η', hη', hc0', hc1'⟩ := h'
  set j : ℝ → ℝ × ℝ := fun z => c (2 * z) + c' (2 * z - 1) - q
  have hj : ContDiff ℝ ∞ j :=
    ((hc.comp (contDiff_const.mul contDiff_id)).add
      (hc'.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const
  have hdj : Differentiable ℝ fun z => (((j z).1, (j z).2, z) : ℝ × ℝ × ℝ) :=
    ((hj.fst.prodMk (hj.snd.prodMk contDiff_id))).differentiable (by simp)
  have hd : ∀ {b : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ b →
      Differentiable ℝ fun z => (((b z).1, (b z).2, z) : ℝ × ℝ × ℝ) := fun hb =>
    (hb.fst.prodMk (hb.snd.prodMk contDiff_id)).differentiable (by simp)
  have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have e₁ : (fun s : ℝ => 1 / 2 * s + 0) '' Icc (0 : ℝ) 1 = Icc 0 (1 / 2) := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have e₂ : (fun s : ℝ => 1 / 2 * s + 1 / 2) '' Icc (0 : ℝ) 1 = Icc (1 / 2) 1 := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  conv_rhs => rw [lineFigure, curveFigure, e, curveFigureOn_union]
  congr 1
  · rw [← e₁, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      lineFigure, curveFigure, curveFigureOn_map_squeeze false (hd hc)]
    refine curveFigureOn_congr (by norm_num)
      (fun s => (hasDerivAt_squeeze_comp false ((hd hc) s).hasDerivAt).differentiableAt)
      (hdj.comp (by fun_prop)) (fun s hs => ?_) (fun s _ => by simp) _ _
    have e' : c' (2 * (1 / 2 * s + 0) - 1) = q := hc0' _ (by linarith [hs.2])
    have e'' : 2 * (1 / 2 * s + 0) = s := by ring
    simp only [Function.comp_apply, squeeze, j, level, e', add_sub_cancel_right]
    rw [e'']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num
    ring
  · rw [← e₂, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      lineFigure, curveFigure, curveFigureOn_map_squeeze true (hd hc')]
    refine curveFigureOn_congr (by norm_num)
      (fun s => (hasDerivAt_squeeze_comp true ((hd hc') s).hasDerivAt).differentiableAt)
      (hdj.comp (by fun_prop)) (fun s hs => ?_) (fun s _ => by simp) _ _
    have e' : c (2 * (1 / 2 * s + 1 / 2)) = q := hc1 _ (by linarith [hs.1])
    have e'' : 2 * (1 / 2 * s + 1 / 2) - 1 = s := by ring
    simp only [Function.comp_apply, squeeze, j, level, e', e'', add_sub_cancel_left]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num
    ring

/-- **Slot lines**: figures that depend on colours of slots only at one ribbon for each slot,
these ribbons running through the heights from the points `p` to the points `q`, in the order of
the slots. -/
def HasSlotLines {κ : Type*} (d : Bool) (colour : κ → Fin n → C) (s : Set (Fin n))
    (p q : Fin n → ℝ × ℝ) (F : κ → Figure C) : Prop :=
  ∃ (G : Figure C) (c : Fin n → ℝ → ℝ × ℝ),
    (∀ j ∈ s, IsTrack (c j) (p j) (q j)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → ∀ z, (c i z).2 < (c j z).2) ∧
      ∀ a, F a = G ⊔ ⨆ j ∈ s, lineFigure (c j) (outward d) (colour a j)

/-- **Stacks keep slot lines.** -/
theorem HasSlotLines.stack {κ : Type*} {d : Bool} {colour : κ → Fin n → C} {s : Set (Fin n)}
    {p q r : Fin n → ℝ × ℝ} {F F' : κ → Figure C} (hF : HasSlotLines d colour s p q F)
    (hF' : HasSlotLines d colour s q r F') :
    HasSlotLines d colour s p r
      fun a => (F a).map (squeeze false) ⊔ (F' a).map (squeeze true) := by
  obtain ⟨G₁, c, hc, hco, hS⟩ := hF
  obtain ⟨G₂, c', hc', hco', hT⟩ := hF'
  have hcases : ∀ j ∈ s, ∀ z, c j (2 * z) + c' j (2 * z - 1) - q j =
      if z ≤ 1 / 2 then c j (2 * z) else c' j (2 * z - 1) := fun j hj z => by
    obtain ⟨-, -, η, hη, -, h1⟩ := hc j hj
    obtain ⟨-, -, η', hη', h0', -⟩ := hc' j hj
    by_cases hz : z ≤ 1 / 2
    · rw [if_pos hz, h0' _ (by linarith), add_sub_cancel_right]
    · rw [if_neg hz, h1 _ (by linarith [not_le.1 hz]), add_sub_cancel_left]
  refine ⟨G₁.map (squeeze false) ⊔ G₂.map (squeeze true),
    fun j z => c j (2 * z) + c' j (2 * z - 1) - q j, fun j hj => ?_,
    fun i hi j hj hij z => ?_, fun a => ?_⟩
  · obtain ⟨hcs, hsq, η, hη, h0, h1⟩ := hc j hj
    obtain ⟨hcs', hsq', η', hη', h0', h1'⟩ := hc' j hj
    refine ⟨((hcs.comp (contDiff_const.mul contDiff_id)).add (hcs'.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const, fun z => ?_,
      min (1 / 2) (min η η' / 2), by positivity, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [hcases j hj z]
      split_ifs
      · exact hsq _
      · exact hsq' _
    · have hz₁ : z ≤ 1 / 2 := hz.trans (min_le_left _ _)
      simp only [hcases j hj z, if_pos hz₁]
      rw [h0 _ (by
        linarith [hz.trans (min_le_right _ _), min_le_left η η'])]
    · have h₁ := min_le_left (1 / 2 : ℝ) (min η η' / 2)
      have h₂ := min_le_right (1 / 2 : ℝ) (min η η' / 2)
      by_cases hz' : z ≤ 1 / 2
      · have e : z = 1 / 2 := le_antisymm hz' (by linarith)
        simp only [hcases j hj z, if_pos hz']
        rw [h1 _ (by linarith), ← h0' 0 (hη'.le), h1' 0 (by linarith [min_le_right η η'])]
      · simp only [hcases j hj z, if_neg hz']
        rw [h1' _ (by linarith [min_le_right η η'])]
  · simp only [hcases i hi z, hcases j hj z]
    split_ifs
    · exact hco i hi j hj hij _
    · exact hco' i hi j hj hij _
  · show (F a).map (squeeze false) ⊔ (F' a).map (squeeze true) = _
    rw [hS a, hT a, Figure.map_sup, Figure.map_sup, sup_sup_sup_comm]
    refine congrArg _ ?_
    rw [map_iSup_mem, map_iSup_mem, ← iSup_sup_eq]
    refine iSup_congr fun j => ?_
    rw [← iSup_sup_eq]
    exact iSup_congr fun hj => lineFigure_squeeze (hc j hj) (hc' j hj) _ _

variable [MonoidalCategory C] [RightRigidCategory C] {d : Bool}

/-- **Threading**: the drawings are one figure and the ribbons of the slots, in their order. -/
def IsThreaded (d : Bool) (M N : MarkedRow C n)
    (T : ∀ a, RibbonDiagramB C (M.row a) (N.row a)) : Prop :=
  M.slots = N.slots ∧
    HasSlotLines d (fun a => a) M.slots M.place N.place fun a => (T a).figure

/-- Expressions without slots whose drawing does not change thread. -/
theorem isThreaded_const {M N : MarkedRow C n} (hM : M.slots = ∅) (hN : N.slots = ∅)
    {T : ∀ a, RibbonDiagramB C (M.row a) (N.row a)} (G : Figure C)
    (h : ∀ a, (T a).figure = G) : IsThreaded d M N T := by
  refine ⟨hM.trans hN.symm, G, fun _ _ => (1 / 2, 1 / 2), fun j hj => ?_, fun i hi => ?_,
    fun a => ?_⟩
  · simp [hM] at hj
  · simp [hM] at hi
  · simp [h a, hM]

/-- **Composites thread.** -/
theorem IsThreaded.comp {M N P : MarkedRow C n}
    {S : ∀ a, RibbonDiagramB C (M.row a) (N.row a)}
    {T : ∀ a, RibbonDiagramB C (N.row a) (P.row a)} (hS : IsThreaded d M N S)
    (hT : IsThreaded d N P T) : IsThreaded d M P fun a => (S a).comp (T a) :=
  ⟨hS.1.trans hT.1, hS.2.stack (hS.1.symm ▸ hT.2)⟩

open scoped Classical in
/-- **Juxtapositions thread.** -/
theorem IsThreaded.tensor {M N P Q : MarkedRow C n}
    {S : ∀ a, RibbonDiagramB C (M.row a) (N.row a)}
    {T : ∀ a, RibbonDiagramB C (P.row a) (Q.row a)} (hS : IsThreaded d M N S)
    (hT : IsThreaded d P Q T) (hb : M.SlotsBefore P) :
    IsThreaded d (M.tensor P) (N.tensor Q) fun a => (S a).tensor (T a) := by
  obtain ⟨h₁, G₁, c, hc, hco, hS⟩ := hS
  obtain ⟨h₂, G₂, c', hc', hco', hT⟩ := hT
  have hdisj : ∀ j ∈ P.slots, j ∉ M.slots := fun j hj h => lt_irrefl j (hb j h j hj)
  let e : Fin n → ℝ → ℝ × ℝ := fun j z =>
    if j ∈ M.slots then Block.lHalf.app (c j z) else Block.rHalf.app (c' j z)
  have el : ∀ j ∈ M.slots, e j = fun z => Block.lHalf.app (c j z) := fun j hj =>
    funext fun z => if_pos hj
  have er : ∀ j ∈ P.slots, e j = fun z => Block.rHalf.app (c' j z) := fun j hj =>
    funext fun z => if_neg (hdisj j hj)
  refine ⟨congrArg₂ (· ∪ ·) h₁ h₂, G₁.map (Block.tube fun _ => Block.lHalf) ⊔
    G₂.map (Block.tube fun _ => Block.rHalf), e, ?_, ?_, fun a => ?_⟩
  · rintro j (hj | hj)
    · rw [MarkedRow.place_tensor_of_mem hj, MarkedRow.place_tensor_of_mem (h₁ ▸ hj), el j hj]
      exact (hc j hj).app Block.isRect_lHalf
    · rw [MarkedRow.place_tensor_of_notMem (hdisj j hj),
        MarkedRow.place_tensor_of_notMem (h₁ ▸ hdisj j hj), er j hj]
      exact (hc' j hj).app Block.isRect_rHalf
  · rintro i (hi | hi) j (hj | hj) hij z
    · simp only [el i hi, el j hj, Block.lHalf, Block.app_rect]
      linarith [hco i hi j hj hij z]
    · simp only [el i hi, er j hj, Block.lHalf, Block.rHalf, Block.app_rect]
      linarith [((hc i hi).2.1 z).2.2, ((hc' j hj).2.1 z).2.1]
    · exact absurd hij (not_lt.2 (hb j hj i hi).le)
    · simp only [er i hi, er j hj, Block.rHalf, Block.app_rect]
      linarith [hco' i hi j hj hij z]
  · show (S a).figure.map (Block.tube fun _ => Block.lHalf) ⊔
      (T a).figure.map (Block.tube fun _ => Block.rHalf) = _
    simp only at hS hT
    rw [hS a, hT a, Figure.map_sup, Figure.map_sup, sup_sup_sup_comm]
    rw [map_iSup_mem, map_iSup_mem]
    show _ = _ ⊔ ⨆ j ∈ M.slots ∪ P.slots, _
    rw [iSup_union]
    refine congrArg _ (congrArg₂ _ (iSup_congr fun j => iSup_congr fun hj => ?_)
      (iSup_congr fun j => iSup_congr fun hj => ?_))
    · rw [el j hj, lineFigure_map_tube ((hc j hj).1.differentiable (by simp)) Block.isRect_lHalf]
    · rw [er j hj, lineFigure_map_tube ((hc' j hj).1.differentiable (by simp)) Block.isRect_rHalf]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons over a marked row carried along rectangles: one figure and the slots. -/
theorem MarkedRow.IsMarked.exists_tubeFigure {M : MarkedRow C n} (hM : M.IsMarked d)
    {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (hrect : ∀ t, Block.IsRect (P t)) :
    ∃ G : Figure C, ∀ a, (boundary (M.row a)).tubeFigure P =
      G ⊔ ⨆ j ∈ M.slots, lineFigure (fun z => (P z).app (M.place j)) (outward d) (a j) := by
  obtain ⟨-, -, P₀, hp⟩ := hM
  refine ⟨⨆ x ∈ P₀, curveFigure (fun τ => (((P τ).app x.1).1, ((P τ).app x.1).2, τ))
    (fun τ => (((P τ).lin x.2.1).1, ((P τ).lin x.2.1).2, 0)) (outward x.2.2.2) x.2.2.1,
    fun a => ?_⟩
  rw [Boundary.tubeFigure_eq_iSup_curveFigure _ hP, hp a, iSup_union, iSup_image]
  refine congrArg _ (iSup_congr fun j => iSup_congr fun _ => ?_)
  rw [lineFigure, ← curveFigure_smul_framing (f := fun t => (P t).2.1.1)
    (fun t => (hrect t).2.2.1)]
  rw [curveFigure_smul_framing fun t => (hrect t).2.2.1,
    ← curveFigure_smul_framing (ν := fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (f := fun t => (P t).2.1.1) fun t => (hrect t).2.2.1]
  congr 1
  funext τ
  simp [Block.lin, (hrect τ).1]

open scoped Classical in
/-- **Rows carried along rectangles thread**, when those with slots stay in the order of the
slots. -/
theorem isThreaded_of_tubes {M N : MarkedRow C n} {k : ℕ} (L : Fin k → MarkedRow C n)
    (hL : ∀ i, (L i).IsMarked d) (hord : ∀ i i', i < i' → (L i).SlotsBefore (L i'))
    (P : Fin k → ℝ → Block) (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hrect : ∀ i t, Block.IsRect (P i t))
    (hrest : ∀ i, ∃ η > 0, (∀ t ≤ η, P i t = P i 0) ∧ ∀ t, 1 - η ≤ t → P i t = P i 1)
    (hbelow : ∀ i i', i < i' → (L i).slots.Nonempty → (L i').slots.Nonempty →
      ∀ t, Block.YBelow (P i t) (P i' t))
    (hM : M.slots = ⋃ i, (L i).slots) (hN : N.slots = M.slots)
    (hMp : ∀ i, ∀ j ∈ (L i).slots, M.place j = (P i 0).app ((L i).place j))
    (hNp : ∀ i, ∀ j ∈ (L i).slots, N.place j = (P i 1).app ((L i).place j))
    {T : ∀ a, RibbonDiagramB C (M.row a) (N.row a)}
    (hT : ∀ a, (T a).figure = ⨆ i, (boundary ((L i).row a)).tubeFigure (P i)) :
    IsThreaded d M N T := by
  choose G hG using fun i => (hL i).exists_tubeFigure (hP i) (hrect i)
  have huniq : ∀ i i' j, j ∈ (L i).slots → j ∈ (L i').slots → i = i' := by
    intro i i' j hi hi'
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact lt_irrefl j (hord i i' h j hi j hi')
    · exact lt_irrefl j (hord i' i h j hi' j hi)
  let c : Fin n → ℝ → ℝ × ℝ := fun j z =>
    if h : ∃ i, j ∈ (L i).slots then (P h.choose z).app ((L h.choose).place j) else (1 / 2, 1 / 2)
  have hc : ∀ i, ∀ j ∈ (L i).slots, c j = fun z => (P i z).app ((L i).place j) := by
    intro i j hj
    funext z
    have h : ∃ i, j ∈ (L i).slots := ⟨i, hj⟩
    simp only [c, dif_pos h, huniq _ _ j h.choose_spec hj]
  refine ⟨hN.symm, ⨆ i, G i, c, fun j hj => ?_, fun a b c' hb' hlt z => ?_, fun a => ?_⟩
  · rw [hM] at hj
    obtain ⟨i, hi⟩ := mem_iUnion.1 hj
    obtain ⟨η, hη, h0, h1⟩ := hrest i
    rw [hc i j hi, hMp i j hi, hNp i j hi]
    exact ⟨Block.contDiff_app (hP i) contDiff_const, fun z => (hrect i z).app_mem
      ((hL i).1 j hi), η, hη, fun z hz => by simp only [h0 z hz], fun z hz => by
        simp only [h1 z hz]⟩
  · rw [hM] at b hb'
    obtain ⟨i, hi⟩ := mem_iUnion.1 b
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hb'
    rw [hc i a hi, hc i' c' hi']
    rcases lt_trichotomy i i' with h | rfl | h
    · have hb := hbelow i i' h ⟨a, hi⟩ ⟨c', hi'⟩ z
      obtain ⟨r1, -, -, r4, -⟩ := hrect i z
      obtain ⟨s1, -, -, s4, -⟩ := hrect i' z
      have p := (hL i).1 a hi
      have p' := (hL i').1 c' hi'
      simp only [Block.app_snd, r1, s1, mul_zero, add_zero, Block.YBelow] at hb ⊢
      nlinarith [p.2.2, p'.2.1]
    · obtain ⟨r1, -, -, r4, -⟩ := hrect i z
      simp only [Block.app_snd, r1, mul_zero, add_zero]
      nlinarith [(hL i).2.1 a hi c' hi' hlt]
    · exact absurd hlt (not_lt.2 (hord i' i h c' hi' a hi).le)
  · simp only [hT a]
    simp only [hG, iSup_sup_eq, hM, iSup_iUnion]
    refine congrArg _ (iSup_congr fun i => iSup_congr fun j => iSup_congr fun hj => ?_)
    rw [hc i j hj]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons over the entries of a row slid between two copies of it, entry by entry. -/
theorem iSup_zip_slide (X : FreeMonoidalCategory (C × Bool)) : ∀ f g : Block,
    (⨆ z ∈ (((places X).map f.comp).zip ((places X).map g.comp)).zip (ends X),
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2) : Figure C) =
      (boundary X).tubeFigure (Block.slide f g) := by
  induction X with
  | of a =>
    intro f g
    simp [places, ends, boundary]
  | unit =>
    intro f g
    simp [places, ends, boundary, Boundary.tubeFigure_empty]
  | tensor X Y ihX ihY =>
    intro f g
    have ec : ∀ (h : Block) (m : Block) (Z : FreeMonoidalCategory (C × Bool)),
        ((places Z).map m.comp).map h.comp = (places Z).map (h.comp m).comp := fun h m Z => by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => Block.comp_assoc h m x ▸ rfl
    show (⨆ z ∈ ((((places X).map Block.lHalf.comp ++ (places Y).map Block.rHalf.comp).map
        f.comp).zip (((places X).map Block.lHalf.comp ++
        (places Y).map Block.rHalf.comp).map g.comp)).zip (ends X ++ ends Y), _) = _
    rw [List.map_append, List.map_append, ec, ec, ec, ec, List.zip_append (by simp),
      List.zip_append (by simp [length_places])]
    simp only [List.mem_append, iSup_or, iSup_sup_eq]
    rw [ihX, ihY]
    exact ((boundary X).tubeFigure_tensor_slide (boundary Y) f g).symm

/-- **Rows slid straight between rectangles thread**, when the rows stay in their order. -/
theorem isThreaded_of_slides {M N : MarkedRow C n} {k : ℕ} (L : Fin k → MarkedRow C n)
    (hL : ∀ i, (L i).IsMarked d) (hord : ∀ i i', i < i' → (L i).SlotsBefore (L i'))
    (m m' : Fin k → Block) (hm : ∀ i, Block.IsRect (m i)) (hm' : ∀ i, Block.IsRect (m' i))
    (hy : ∀ i i', i < i' → Block.YBelow (m i) (m i') ∧ Block.YBelow (m' i) (m' i'))
    (hM : M.slots = ⋃ i, (L i).slots) (hN : N.slots = M.slots)
    (hMp : ∀ i, ∀ j ∈ (L i).slots, M.place j = (m i).app ((L i).place j))
    (hNp : ∀ i, ∀ j ∈ (L i).slots, N.place j = (m' i).app ((L i).place j))
    {T : ∀ a, RibbonDiagramB C (M.row a) (N.row a)}
    (hT : ∀ a, (T a).figure =
      ⨆ i, (boundary ((L i).row a)).tubeFigure (Block.slide (m i) (m' i))) :
    IsThreaded d M N T :=
  isThreaded_of_tubes L hL hord (fun i => Block.slide (m i) (m' i))
    (fun _ => Block.contDiff_slide _ _) (fun i t => Block.isRect_slide (hm i) (hm' i) t)
    (fun i => ⟨1 / 3, by norm_num, fun t ht => by
      rw [Block.slide_of_le ht, Block.slide_of_le (by norm_num)], fun t ht => by
      rw [Block.slide_of_ge (by linarith), Block.slide_of_ge (by norm_num)]⟩)
    (fun i i' h _ _ t => Block.yBelow_slide (hy i i' h).1 (hy i i' h).2 t) hM hN
    (fun i j hj => by rw [Block.slide_of_le (by norm_num)]; exact hMp i j hj)
    (fun i j hj => by rw [Block.slide_of_ge (by norm_num)]; exact hNp i j hj) hT

/-- **Rebracketings thread**, to the right and back. -/
theorem isThreaded_assoc {X Y Z : MarkedRow C n} (hX : X.IsMarked d) (hY : Y.IsMarked d)
    (hZ : Z.IsMarked d) (hXY : X.SlotsBefore Y) (hXZ : X.SlotsBefore Z)
    (hYZ : Y.SlotsBefore Z) :
    IsThreaded d ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) (fun a =>
        RibbonDiagramB.struct (α_ (X.row a) (Y.row a) (Z.row a)).hom) ∧
      IsThreaded d (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z) fun a =>
        RibbonDiagramB.struct (α_ (X.row a) (Y.row a) (Z.row a)).inv := by
  have dXY : ∀ j ∈ Y.slots, j ∉ X.slots := fun j hj h => lt_irrefl j (hXY j h j hj)
  have dXZ : ∀ j ∈ Z.slots, j ∉ X.slots := fun j hj h => lt_irrefl j (hXZ j h j hj)
  have dYZ : ∀ j ∈ Z.slots, j ∉ Y.slots := fun j hj h => lt_irrefl j (hYZ j h j hj)
  have hL : ∀ i, (![X, Y, Z] i).IsMarked d := fun i => by fin_cases i <;> assumption
  have hord : ∀ i i', i < i' → (![X, Y, Z] i).SlotsBefore (![X, Y, Z] i') := fun i i' h => by
    fin_cases i <;> fin_cases i' <;> first | exact absurd h (by decide) | assumption
  let m₀ : Fin 3 → Block :=
    ![Block.lHalf.comp Block.lHalf, Block.lHalf.comp Block.rHalf, Block.rHalf]
  let m₁ : Fin 3 → Block :=
    ![Block.lHalf, Block.rHalf.comp Block.lHalf, Block.rHalf.comp Block.rHalf]
  have r₀ : ∀ i, Block.IsRect (m₀ i) := by
    intro i; fin_cases i <;>
      simp [m₀, Block.isRect_lHalf, Block.isRect_rHalf, Block.IsRect.comp]
  have r₁ : ∀ i, Block.IsRect (m₁ i) := by
    intro i; fin_cases i <;>
      simp [m₁, Block.isRect_lHalf, Block.isRect_rHalf, Block.IsRect.comp]
  have y₀ : ∀ i i', i < i' → Block.YBelow (m₀ i) (m₀ i') := fun i i' h => by
    fin_cases i <;> fin_cases i' <;> first | exact absurd h (by decide) |
      norm_num [m₀, Block.YBelow, Block.comp, Block.lHalf, Block.rHalf, Block.rect, Block.app,
        Block.lin]
  have y₁ : ∀ i i', i < i' → Block.YBelow (m₁ i) (m₁ i') := fun i i' h => by
    fin_cases i <;> fin_cases i' <;> first | exact absurd h (by decide) |
      norm_num [m₁, Block.YBelow, Block.comp, Block.lHalf, Block.rHalf, Block.rect, Block.app,
        Block.lin]
  have u₀ : ((X.tensor Y).tensor Z).slots = ⋃ i, (![X, Y, Z] i).slots := by
    ext j
    simp [MarkedRow.tensor, Fin.exists_fin_succ, or_assoc]
  have u₁ : (X.tensor (Y.tensor Z)).slots = ((X.tensor Y).tensor Z).slots :=
    (union_assoc _ _ _).symm
  have p₀ : ∀ i, ∀ j ∈ (![X, Y, Z] i).slots,
      ((X.tensor Y).tensor Z).place j = (m₀ i).app ((![X, Y, Z] i).place j) := by
    intro i j hj
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · rw [MarkedRow.place_tensor_of_mem (Or.inl hj), MarkedRow.place_tensor_of_mem hj]
      simp [m₀, Block.app_comp]
    · rw [MarkedRow.place_tensor_of_mem (Or.inr hj),
        MarkedRow.place_tensor_of_notMem (dXY j hj)]
      simp [m₀, Block.app_comp]
    · rw [MarkedRow.place_tensor_of_notMem (by
        rintro (h | h)
        exacts [dXZ j hj h, dYZ j hj h])]
      simp [m₀]
  have p₁ : ∀ i, ∀ j ∈ (![X, Y, Z] i).slots,
      (X.tensor (Y.tensor Z)).place j = (m₁ i).app ((![X, Y, Z] i).place j) := by
    intro i j hj
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · rw [MarkedRow.place_tensor_of_mem hj]
      simp [m₁]
    · rw [MarkedRow.place_tensor_of_notMem (dXY j hj), MarkedRow.place_tensor_of_mem hj]
      simp [m₁, Block.app_comp]
    · rw [MarkedRow.place_tensor_of_notMem (dXZ j hj),
        MarkedRow.place_tensor_of_notMem (dYZ j hj)]
      simp [m₁, Block.app_comp]
  have el : ∀ {W : FreeMonoidalCategory (C × Bool)} (m h : Block),
      ((places W).map m.comp).map h.comp = (places W).map (h.comp m).comp := fun m h => by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => Block.comp_assoc h m x ▸ rfl
  refine ⟨isThreaded_of_slides _ hL hord m₀ m₁ r₀ r₁ (fun i i' h => ⟨y₀ i i' h, y₁ i i' h⟩) u₀
      u₁ p₀ p₁ fun a => ?_,
    isThreaded_of_slides _ hL hord m₁ m₀ r₁ r₀ (fun i i' h => ⟨y₁ i i' h, y₀ i i' h⟩)
      (u₁.trans u₀) u₁.symm p₁ p₀ fun a => ?_⟩
  · show (⨆ z ∈ ((places (((X.row a).tensor (Y.row a)).tensor (Z.row a))).zip
      (places ((X.row a).tensor ((Y.row a).tensor (Z.row a))))).zip
        (ends (((X.row a).tensor (Y.row a)).tensor (Z.row a))), _) = _
    simp only [places, ends, List.map_append, el, List.append_assoc]
    rw [List.zip_append (by simp [length_places]), List.zip_append (by simp [length_places]),
      List.zip_append (by simp [length_places]), List.zip_append (by simp [length_places])]
    simp only [List.mem_append, iSup_or, iSup_sup_eq, iSup_zip_slide]
    rw [RibbonGraphB.iSup_fin_three]
    simp [m₀, m₁, sup_assoc]
  · show (⨆ z ∈ ((places ((X.row a).tensor ((Y.row a).tensor (Z.row a)))).zip
      (places (((X.row a).tensor (Y.row a)).tensor (Z.row a)))).zip
        (ends ((X.row a).tensor ((Y.row a).tensor (Z.row a)))), _) = _
    simp only [places, ends, List.map_append, el, List.append_assoc]
    rw [List.zip_append (by simp [length_places]), List.zip_append (by simp [length_places]),
      List.zip_append (by simp [length_places]), List.zip_append (by simp [length_places])]
    simp only [List.mem_append, iSup_or, iSup_sup_eq, iSup_zip_slide]
    rw [RibbonGraphB.iSup_fin_three]
    simp [m₀, m₁, sup_assoc]

/-- **The unit is dropped and added at the right.** -/
theorem isThreaded_rightUnitor {X : MarkedRow C n} (hX : X.IsMarked d) :
    IsThreaded d (X.tensor (MarkedRow.fixed .unit)) X (fun a =>
        RibbonDiagramB.struct (ρ_ (X.row a)).hom) ∧
      IsThreaded d X (X.tensor (MarkedRow.fixed .unit)) fun a =>
        RibbonDiagramB.struct (ρ_ (X.row a)).inv := by
  have hu : (X.tensor (MarkedRow.fixed .unit : MarkedRow C n)).slots = X.slots := union_empty _
  have hp : ∀ j ∈ X.slots, (X.tensor (MarkedRow.fixed .unit : MarkedRow C n)).place j =
      Block.lHalf.app (X.place j) := fun j hj => MarkedRow.place_tensor_of_mem hj
  have ho : ∀ i i' : Fin 1, i < i' → (![X] i).SlotsBefore (![X] i') := fun i i' h =>
    absurd h (by simp [Subsingleton.elim i i'])
  have hy : ∀ m m' : Block, ∀ i i' : Fin 1, i < i' →
      Block.YBelow (![m] i) (![m] i') ∧ Block.YBelow (![m'] i) (![m'] i') := fun m m' i i' h =>
    absurd h (by simp [Subsingleton.elim i i'])
  have el : ∀ W : FreeMonoidalCategory (C × Bool),
      (places W).map Block.one.comp = places W := fun W => by
    conv_rhs => rw [← List.map_id (places W)]
    exact List.map_congr_left fun x _ => Block.one_comp x
  refine ⟨isThreaded_of_slides ![X] (fun i => by simpa using hX) ho ![Block.lHalf] ![Block.one]
      (fun i => by simp [Block.isRect_lHalf]) (fun i => by simp [Block.isRect_one]) (hy _ _)
      (by rw [hu]; exact (iUnion_const (ι := Fin 1) X.slots).symm.trans (iUnion_congr fun i => by
        simp))
      hu.symm (fun i j hj => by simpa using hp j (by simpa using hj)) (fun i j hj => by simp)
      fun a => ?_,
    isThreaded_of_slides ![X] (fun i => by simpa using hX) ho ![Block.one] ![Block.lHalf]
      (fun i => by simp [Block.isRect_one]) (fun i => by simp [Block.isRect_lHalf]) (hy _ _)
      ((iUnion_const (ι := Fin 1) X.slots).symm.trans (iUnion_congr fun i => by simp))
      hu (fun i j hj => by simp) (fun i j hj => by simpa using hp j (by simpa using hj))
      fun a => ?_⟩
  · show (⨆ z ∈ ((places ((X.row a).tensor .unit)).zip (places (X.row a))).zip
      (ends ((X.row a).tensor .unit)), _) = _
    conv_lhs => rw [← el (X.row a)]
    simp only [places, ends, List.map_nil, List.append_nil]
    rw [iSup_zip_slide]
    exact (ciSup_unique (s := fun i : Fin 1 => (boundary ((![X] i).row a)).tubeFigure
      (Block.slide (![Block.lHalf] i) (![Block.one] i)))).symm
  · show (⨆ z ∈ ((places (X.row a)).zip (places ((X.row a).tensor .unit))).zip
      (ends (X.row a)), _) = _
    conv_lhs => rw [← el (X.row a)]
    simp only [places, List.map_nil, List.append_nil]
    rw [iSup_zip_slide]
    exact (ciSup_unique (s := fun i : Fin 1 => (boundary ((![X] i).row a)).tubeFigure
      (Block.slide (![Block.one] i) (![Block.lHalf] i)))).symm

/-- **Parallel strands thread.** -/
theorem isThreaded_id {X : MarkedRow C n} (hX : X.IsMarked d) :
    IsThreaded d X X fun a => RibbonDiagramB.id (X.row a) := by
  obtain ⟨hs, ho, P₀, hp⟩ := hX
  refine ⟨rfl, ⨆ x ∈ P₀, curveFigure (fun τ => (x.1.1, x.1.2, τ))
    (fun _ => (x.2.1.1, x.2.1.2, 0)) (outward x.2.2.2) x.2.2.1, fun j _ => X.place j,
    fun j hj => ⟨contDiff_const, fun _ => hs j hj, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun i hi j hj hij _ => ho i hi j hj hij, fun a => ?_⟩
  show (boundary (X.row a)).cylinder = _
  rw [Boundary.cylinder_eq_iSup_curveFigure, hp a, iSup_union, iSup_image]
  rfl

/-- **Two marked rows, one of them without slots, change their places** through halves of the
square. -/
theorem isThreaded_swap {X Y : MarkedRow C n} (hX : X.IsMarked d) (hY : Y.IsMarked d)
    (h : X.slots = ∅ ∨ Y.slots = ∅) {f g : Block} (hf : Block.IsRect f) (hg : Block.IsRect g)
    {T : ∀ a, RibbonDiagramB C ((X.tensor Y).row a) ((Y.tensor X).row a)}
    (hT : ∀ a, (T a).figure =
      (boundary (X.row a)).tubeFigure (Block.cross f Block.lHalf Block.rHalf) ⊔
        (boundary (Y.row a)).tubeFigure (Block.cross g Block.rHalf Block.lHalf)) :
    IsThreaded d (X.tensor Y) (Y.tensor X) T := by
  have hb : X.SlotsBefore Y := by
    rcases h with h | h <;> intro i hi j hj <;> simp_all
  have dXY : ∀ j ∈ Y.slots, j ∉ X.slots := fun j hj hx => lt_irrefl j (hb j hx j hj)
  refine isThreaded_of_tubes ![X, Y] (fun i => by fin_cases i <;> assumption) ?_
    ![Block.cross f Block.lHalf Block.rHalf, Block.cross g Block.rHalf Block.lHalf]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun a => ?_
  · intro i i' hi
    fin_cases i <;> fin_cases i' <;> first | exact absurd hi (by decide) | assumption
  · intro i; fin_cases i <;> exact Block.contDiff_cross _ _ _
  · intro i t; fin_cases i
    exacts [Block.isRect_slide3 Block.isRect_lHalf (hf.comp Block.isRect_lHalf)
        (hf.comp Block.isRect_rHalf) Block.isRect_rHalf t,
      Block.isRect_slide3 Block.isRect_rHalf (hg.comp Block.isRect_rHalf)
        (hg.comp Block.isRect_lHalf) Block.isRect_lHalf t]
  · intro i
    refine ⟨1 / 9, by norm_num, fun t ht => ?_, fun t ht => ?_⟩
    · fin_cases i <;> exact (Block.cross_of_le _ _ _ ht).trans (Block.cross_zero _ _ _).symm
    · fin_cases i <;> exact (Block.cross_of_ge _ _ _ (by linarith)).trans
        (Block.cross_of_ge _ _ _ (by norm_num)).symm
  · intro i i' hi h₁ h₂
    fin_cases i <;> fin_cases i' <;> first | exact absurd hi (by decide) |
      (rcases h with h | h <;> simp_all)
  · ext j
    simp [MarkedRow.tensor, Fin.exists_fin_two]
  · exact union_comm _ _
  · intro i j hj
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one] at hj ⊢
    · rw [MarkedRow.place_tensor_of_mem hj]
      simp [Block.cross_zero]
    · rw [MarkedRow.place_tensor_of_notMem (dXY j hj)]
      simp [Block.cross_zero]
  · intro i j hj
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one] at hj ⊢
    · rw [MarkedRow.place_tensor_of_notMem fun hy => dXY j hy hj,
        Block.cross_of_ge _ _ _ (by norm_num)]
    · rw [MarkedRow.place_tensor_of_mem hj, Block.cross_of_ge _ _ _ (by norm_num)]
  · simp [hT, iSup_fin_two]

/-- **Crossings thread**, when one of the rows has no slots. -/
theorem isThreaded_crossing {X Y : MarkedRow C n} (hX : X.IsMarked d) (hY : Y.IsMarked d)
    (h : X.slots = ∅ ∨ Y.slots = ∅) :
    IsThreaded d (X.tensor Y) (Y.tensor X) (fun a =>
        RibbonDiagramB.crossing (X.row a) (Y.row a)) ∧
      IsThreaded d (X.tensor Y) (Y.tensor X) fun a =>
        RibbonDiagramB.crossingInv (Y.row a) (X.row a) :=
  ⟨isThreaded_swap hX hY h Block.isRect_front Block.isRect_back fun _ => rfl,
    isThreaded_swap hX hY h Block.isRect_back Block.isRect_front fun _ => rfl⟩

end FieldTheoryResults.Orbifold

end
