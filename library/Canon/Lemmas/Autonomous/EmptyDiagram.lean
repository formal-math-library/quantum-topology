/-
Diagrams without wires: empty diagrams and diagrams of boxes.
-/
import Canon.Autonomous.Isotopy
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice

/-!
# Diagrams without wires

A diagram of the graphical language of autonomous categories may have no wire at all: it is
then a rectangle with finitely many boxes whose morphism variables go from the unit to the unit.
Such a diagram is determined by its rectangle and its boxes.  Over a signature with at most one
morphism variable, two diagrams without wires are planar isotopic exactly when they have the
same number of boxes: the boxes of each are moved along straight paths onto the points `(1, 0)`,
..., `(n, 0)`, in the order given by a linear function that separates them, while the rectangle
is moved onto the rectangle with the sides `0 < n + 1` and `-1 < 1`.

* `Autonomous.Diagram.ofBoxes`: the diagram without wires with given boxes.
* `Autonomous.Diagram.emptyRect`: the diagram without edges and boxes in a given rectangle.
* `Autonomous.Diagram.moves_of_edges_eq_nil`: boxes that do not meet on their straight paths.
* `Autonomous.Diagram.planarIsotopic_of_length_boxes_eq`: diagrams without wires and with the
  same number of boxes are planar isotopic.
* `Autonomous.Diagram.PlanarIsotopic.length_boxes_eq`: planar isotopic diagrams have the same
  number of boxes.
* `Autonomous.Diagram.exists_boxes_eq_append`: drawing two diagrams without wires together.
* `Autonomous.Diagram.row`: a row of boxes with one morphism variable.
-/

namespace Autonomous

universe u

/-- A fan of no edges carries no label. -/
theorem IsFan.eq_nil_of_edges_eq_nil {α : Type u} {p : ℝ × ℝ} {s : ℝ} {ws : List (α × ℤ)}
    (h : IsFan ([] : List (Edge α)) p s ws) : ws = [] := by
  obtain ⟨l, rfl, -, hl, -⟩ := h
  have : l = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    obtain ⟨-, e, he, -⟩ := hl x hx
    exact absurd he List.not_mem_nil
  rw [this]
  rfl

namespace Diagram

variable {S : Signature.{u}}

/-- A diagram without edges has no input. -/
theorem ins_eq_nil_of_edges_eq_nil {D : Diagram S} (hE : D.edges = []) : D.ins = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨e, he, -⟩ := D.ins_edge x hx
  rw [hE] at he
  exact absurd he List.not_mem_nil

/-- A diagram without edges has no output. -/
theorem outs_eq_nil_of_edges_eq_nil {D : Diagram S} (hE : D.edges = []) : D.outs = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨e, he, -⟩ := D.outs_edge x hx
  rw [hE] at he
  exact absurd he List.not_mem_nil

/-- A convex combination of the left ends of two intervals lies to the left of the same
combination of their right ends. -/
theorem combine_lt_combine {x y x' y' c : ℝ} (h : x < y) (h' : x' < y') (h0 : 0 ≤ c)
    (h1 : c ≤ 1) : x + c * (x' - x) < y + c * (y' - y) := by
  have h2 : 0 ≤ (1 - c) * (y - x) := mul_nonneg (by linarith) (by linarith)
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · linarith
  · have h3 : 0 < c * (y' - x') := mul_pos h0' (by linarith)
    nlinarith

/-- The diagram without wires in the rectangle with the sides `l < r` and `b < t` whose boxes
are the entries of the list `bx`: they lie at distinct points inside the rectangle, and their
morphism variables have no wire in the domain and in the codomain. -/
def ofBoxes (S : Signature.{u}) (l r b t : ℝ) (bx : List ((ℝ × ℝ) × S.Mor)) (h : l < r)
    (h' : b < t) (hn : (bx.map Prod.fst).Nodup)
    (hm : ∀ x ∈ bx, l < x.1.1 ∧ x.1.1 < r ∧ b < x.1.2 ∧ x.1.2 < t)
    (hd : ∀ x ∈ bx, (S.dom x.2).wires = []) (hc : ∀ x ∈ bx, (S.cod x.2).wires = []) :
    Diagram S where
  left := l
  right := r
  bottom := b
  top := t
  edges := []
  boxes := bx
  ins := []
  outs := []
  left_lt_right := h
  bottom_lt_top := h'
  edges_nodup := by simp
  boxes_nodup := hn
  edge_ne := by simp
  edge_runs := by simp
  edge_mem := by simp
  box_mem := hm
  planar := by simp
  box_planar := by simp
  joint_tgt := by simp
  joint_src := by simp
  tgt_inj := by simp
  src_inj := by simp
  joint_mem := by simp
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by simp
  outs_edge := by simp
  edge_ins := by simp
  edge_outs := by simp
  box_side := by simp
  box_dom := fun x hx => ⟨[], by rw [hd x hx]; rfl, List.Pairwise.nil, by simp, by simp⟩
  box_cod := fun x hx => ⟨[], by rw [hc x hx]; rfl, List.Pairwise.nil, by simp, by simp⟩

/-- Diagrams without wires with equal rectangles and equal lists of boxes are equal. -/
theorem ofBoxes_congr {l r b t l' r' b' t' : ℝ} {bx bx' : List ((ℝ × ℝ) × S.Mor)} (h : l < r)
    (h' : b < t) (hn : (bx.map Prod.fst).Nodup)
    (hm : ∀ x ∈ bx, l < x.1.1 ∧ x.1.1 < r ∧ b < x.1.2 ∧ x.1.2 < t)
    (hd : ∀ x ∈ bx, (S.dom x.2).wires = []) (hc : ∀ x ∈ bx, (S.cod x.2).wires = [])
    (k : l' < r') (k' : b' < t') (kn : (bx'.map Prod.fst).Nodup)
    (km : ∀ x ∈ bx', l' < x.1.1 ∧ x.1.1 < r' ∧ b' < x.1.2 ∧ x.1.2 < t')
    (kd : ∀ x ∈ bx', (S.dom x.2).wires = []) (kc : ∀ x ∈ bx', (S.cod x.2).wires = [])
    (hl : l = l') (hr : r = r') (hb : b = b') (ht : t = t') (hbx : bx = bx') :
    ofBoxes S l r b t bx h h' hn hm hd hc = ofBoxes S l' r' b' t' bx' k k' kn km kd kc := by
  subst hl hr hb ht hbx
  rfl

/-- In a diagram without edges the morphism variables of the boxes have no wire in the
domain. -/
theorem wires_dom_eq_nil_of_edges_eq_nil {D : Diagram S} (hE : D.edges = [])
    {x : (ℝ × ℝ) × S.Mor} (hx : x ∈ D.boxes) : (S.dom x.2).wires = [] := by
  have h := D.box_dom x hx
  rw [hE] at h
  exact h.eq_nil_of_edges_eq_nil

/-- In a diagram without edges the morphism variables of the boxes have no wire in the
codomain. -/
theorem wires_cod_eq_nil_of_edges_eq_nil {D : Diagram S} (hE : D.edges = [])
    {x : (ℝ × ℝ) × S.Mor} (hx : x ∈ D.boxes) : (S.cod x.2).wires = [] := by
  have h := D.box_cod x hx
  rw [hE] at h
  exact h.eq_nil_of_edges_eq_nil

/-- A diagram without edges is the diagram of its boxes in its rectangle. -/
theorem eq_ofBoxes {D : Diagram S} (hE : D.edges = []) :
    D = ofBoxes S D.left D.right D.bottom D.top D.boxes D.left_lt_right D.bottom_lt_top
      D.boxes_nodup D.box_mem (fun _ hx => wires_dom_eq_nil_of_edges_eq_nil hE hx)
      (fun _ hx => wires_cod_eq_nil_of_edges_eq_nil hE hx) := by
  have hi := ins_eq_nil_of_edges_eq_nil hE
  have ho := outs_eq_nil_of_edges_eq_nil hE
  cases D
  simp only at hE hi ho
  subst hE hi ho
  rfl

/-- The diagram without edges and boxes in the rectangle with the sides `l < r` and `b < t`. -/
def emptyRect (S : Signature.{u}) (l r b t : ℝ) (h : l < r) (h' : b < t) : Diagram S :=
  ofBoxes S l r b t [] h h' List.nodup_nil (by simp) (by simp) (by simp)

/-- Two diagrams without edges move to one another when their boxes can be matched, with equal
morphism variables, so that the boxes do not meet while each of them moves along the straight
path to its match. -/
theorem moves_of_edges_eq_nil {D D' : Diagram S} (hE : D.edges = []) (hE' : D'.edges = [])
    {n : ℕ} (p q : Fin n → ℝ × ℝ) (f : Fin n → S.Mor)
    (hB : D.boxes = List.ofFn fun i => (p i, f i))
    (hB' : D'.boxes = List.ofFn fun i => (q i, f i))
    (hpq : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → Function.Injective fun i => p i + c • (q i - p i)) :
    D.Moves D' := by
  have c0 : ∀ s : ℝ, 0 ≤ max 0 (min s 1) := fun s => le_max_left _ _
  have c1 : ∀ s : ℝ, max 0 (min s 1) ≤ 1 := fun s => max_le zero_le_one (min_le_right _ _)
  have hpm : ∀ i, (p i, f i) ∈ D.boxes := fun i => by
    rw [hB]
    exact List.mem_ofFn.2 ⟨i, rfl⟩
  have hqm : ∀ i, (q i, f i) ∈ D'.boxes := fun i => by
    rw [hB']
    exact List.mem_ofFn.2 ⟨i, rfl⟩
  have hp := fun i => D.box_mem _ (hpm i)
  have hq := fun i => D'.box_mem _ (hqm i)
  refine ⟨fun s => ofBoxes S (D.left + max 0 (min s 1) * (D'.left - D.left))
    (D.right + max 0 (min s 1) * (D'.right - D.right))
    (D.bottom + max 0 (min s 1) * (D'.bottom - D.bottom))
    (D.top + max 0 (min s 1) * (D'.top - D.top))
    (List.ofFn fun i => (p i + max 0 (min s 1) • (q i - p i), f i))
    (combine_lt_combine D.left_lt_right D'.left_lt_right (c0 s) (c1 s))
    (combine_lt_combine D.bottom_lt_top D'.bottom_lt_top (c0 s) (c1 s)) ?_ ?_ ?_ ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => Filter.Eventually.of_forall fun _ => List.Forall₂.nil⟩,
    ?_, ?_⟩
  · rw [List.map_ofFn]
    exact List.nodup_ofFn.2 (hpq _ (c0 s) (c1 s))
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨combine_lt_combine (hp i).1 (hq i).1 (c0 s) (c1 s),
      combine_lt_combine (hp i).2.1 (hq i).2.1 (c0 s) (c1 s),
      combine_lt_combine (hp i).2.2.1 (hq i).2.2.1 (c0 s) (c1 s),
      combine_lt_combine (hp i).2.2.2 (hq i).2.2.2 (c0 s) (c1 s)⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact wires_dom_eq_nil_of_edges_eq_nil hE (x := (p i, f i)) (hpm i)
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact wires_cod_eq_nil_of_edges_eq_nil hE (x := (p i, f i)) (hpm i)
  · show ContinuousOn (fun s : ℝ => D.left + max 0 (min s 1) * (D'.left - D.left)) _
    fun_prop
  · show ContinuousOn (fun s : ℝ => D.right + max 0 (min s 1) * (D'.right - D.right)) _
    fun_prop
  · show ContinuousOn (fun s : ℝ => D.bottom + max 0 (min s 1) * (D'.bottom - D.bottom)) _
    fun_prop
  · show ContinuousOn (fun s : ℝ => D.top + max 0 (min s 1) * (D'.top - D.top)) _
    fun_prop
  · exact ⟨0, fun _ k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun _ _ => rfl⟩
  · refine ⟨n, fun s i => p i + max 0 (min s 1) • (q i - p i), f, fun i => ?_, fun _ _ => rfl⟩
    have : Continuous fun s : ℝ => p i + max 0 (min s 1) • (q i - p i) := by fun_prop
    exact this.continuousOn
  · exact ⟨0, fun _ k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun _ _ => rfl⟩
  · exact ⟨0, fun _ k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun _ _ => rfl⟩
  · refine Eq.trans (ofBoxes_congr _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)
      (by simp) ?_) (eq_ofBoxes hE).symm
    rw [hB]
    simp
  · refine Eq.trans (ofBoxes_congr _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)
      (by simp) ?_) (eq_ofBoxes hE').symm
    rw [hB']
    simp

/-- Points that move along straight paths do not meet if some linear function `x + c₀ * y`
separates them at the start and orders them in the same way at the end. -/
theorem injective_combine {n : ℕ} {p q : Fin n → ℝ × ℝ} (c₀ : ℝ)
    (hinj : Function.Injective fun i => (p i).1 + c₀ * (p i).2)
    (hord : ∀ i j, (p i).1 + c₀ * (p i).2 < (p j).1 + c₀ * (p j).2 →
      (q i).1 + c₀ * (q i).2 < (q j).1 + c₀ * (q j).2)
    {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : Function.Injective fun i => p i + c • (q i - p i) := by
  have key : ∀ i j, (p i).1 + c₀ * (p i).2 < (p j).1 + c₀ * (p j).2 →
      p i + c • (q i - p i) ≠ p j + c • (q j - p j) := by
    intro i j hlt heq
    have h2 := combine_lt_combine hlt (hord i j hlt) h0 h1
    have h3 := congrArg (fun x : ℝ × ℝ => x.1 + c₀ * x.2) heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at h3
    have e : ∀ a b a' b' : ℝ, a + c * (a' - a) + c₀ * (b + c * (b' - b)) =
        a + c₀ * b + c * (a' + c₀ * b' - (a + c₀ * b)) := fun a b a' b' => by ring
    rw [e, e] at h3
    exact absurd h3 h2.ne
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (hinj.ne hne) with h | h
  · exact key i j h hij
  · exact key j i h hij.symm

/-- Finitely many distinct points of the plane are separated by a linear function of the form
`x + c₀ * y`. -/
theorem exists_slope_injective {n : ℕ} (p : Fin n → ℝ × ℝ) (hp : Function.Injective p) :
    ∃ c₀ : ℝ, Function.Injective fun i => (p i).1 + c₀ * (p i).2 := by
  obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset
    ((Finset.univ : Finset (Fin n × Fin n)).image fun ij =>
      ((p ij.2).1 - (p ij.1).1) / ((p ij.1).2 - (p ij.2).2))
  refine ⟨c₀, fun i j hij => ?_⟩
  by_contra hne
  by_cases h2 : (p i).2 = (p j).2
  · have h1 : (p i).1 = (p j).1 := by
      simp only at hij
      rw [h2] at hij
      linarith
    exact hne (hp (Prod.ext h1 h2))
  · apply hc₀
    rw [Finset.mem_image]
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    have h3 : (p i).2 - (p j).2 ≠ 0 := sub_ne_zero.2 h2
    simp only at hij ⊢
    rw [div_eq_iff h3]
    linarith

/-- A diagram without edges and with `n` boxes, over a signature with at most one morphism
variable, moves to a diagram whose boxes are the points `(1, 0)`, ..., `(n, 0)`. -/
theorem exists_moves_row [Subsingleton S.Mor] {D : Diagram S} (hE : D.edges = []) {n : ℕ}
    (hn : D.boxes.length = n) :
    ∃ D₁ : Diagram S, D.Moves D₁ ∧ D₁.edges = [] ∧ D₁.left = 0 ∧ D₁.right = n + 1 ∧
      ∀ x, x ∈ D₁.boxes ↔ ∃ m : Fin n, x.1 = ((m : ℝ) + 1, 0) := by
  subst hn
  have hB : D.boxes = List.ofFn fun i => ((D.boxes.get i).1, (D.boxes.get i).2) :=
    (List.ofFn_get _).symm
  have hmem : ∀ i, D.boxes.get i ∈ D.boxes := fun i => List.get_mem _ _
  have hp : Function.Injective fun i => (D.boxes.get i).1 := by
    intro i j hij
    have h1 := List.inj_on_of_nodup_map D.boxes_nodup (hmem i) (hmem j) hij
    exact (List.Nodup.get_inj_iff (List.Nodup.of_map _ D.boxes_nodup)).1 h1
  obtain ⟨c₀, hc₀⟩ := exists_slope_injective _ hp
  have hmono := Tuple.monotone_sort fun i => (D.boxes.get i).1.1 + c₀ * (D.boxes.get i).1.2
  have hr : ∀ i j, (D.boxes.get i).1.1 + c₀ * (D.boxes.get i).1.2 <
      (D.boxes.get j).1.1 + c₀ * (D.boxes.get j).1.2 →
      (Tuple.sort fun i => (D.boxes.get i).1.1 + c₀ * (D.boxes.get i).1.2).symm i <
        (Tuple.sort fun i => (D.boxes.get i).1.1 + c₀ * (D.boxes.get i).1.2).symm j := by
    intro i j hlt
    by_contra hle
    have := hmono (not_lt.1 hle)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact absurd hlt (not_lt.2 this)
  generalize (Tuple.sort fun i => (D.boxes.get i).1.1 + c₀ * (D.boxes.get i).1.2).symm = r
    at hr
  have hq : Function.Injective fun i : Fin D.boxes.length => ((((r i : ℕ) : ℝ) + 1, (0 : ℝ))) := by
    intro i j hij
    have h1 : (((r i : ℕ) : ℝ) + 1) = ((r j : ℕ) : ℝ) + 1 := congrArg Prod.fst hij
    have h2 : ((r i : ℕ) : ℝ) = ((r j : ℕ) : ℝ) := by linarith
    exact r.injective (Fin.ext (Nat.cast_injective h2))
  refine ⟨ofBoxes S 0 ((D.boxes.length : ℝ) + 1) (-1) 1
    (List.ofFn fun i => ((((r i : ℕ) : ℝ) + 1, 0), (D.boxes.get i).2))
    (by positivity) (by norm_num) ?_ ?_ ?_ ?_, ?_, rfl, rfl, rfl, fun x => ?_⟩
  · rw [List.map_ofFn]
    exact List.nodup_ofFn.2 hq
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have h1 : ((r i : ℕ) : ℝ) < (D.boxes.length : ℝ) := Nat.cast_lt.2 (r i).2
    have h2 : (0 : ℝ) ≤ ((r i : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (0 : ℝ) < ((r i : ℕ) : ℝ) + 1
      linarith
    · show ((r i : ℕ) : ℝ) + 1 < (D.boxes.length : ℝ) + 1
      linarith
    · show (-1 : ℝ) < 0
      norm_num
    · show (0 : ℝ) < 1
      norm_num
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact wires_dom_eq_nil_of_edges_eq_nil hE (x := D.boxes.get i) (hmem i)
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact wires_cod_eq_nil_of_edges_eq_nil hE (x := D.boxes.get i) (hmem i)
  · refine moves_of_edges_eq_nil hE rfl (fun i => (D.boxes.get i).1)
      (fun i => ((((r i : ℕ) : ℝ) + 1, 0))) (fun i => (D.boxes.get i).2) hB rfl
      fun c h0 h1 => injective_combine c₀ hc₀ (fun i j hlt => ?_) h0 h1
    have h3 : ((r i : ℕ) : ℝ) < ((r j : ℕ) : ℝ) := Nat.cast_lt.2 (hr i j hlt)
    simp only [mul_zero, add_zero]
    linarith
  · show x ∈ (List.ofFn fun i => ((((r i : ℕ) : ℝ) + 1, (0 : ℝ)), (D.boxes.get i).2)) ↔ _
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨r i, rfl⟩
    · rintro ⟨m, hm⟩
      refine ⟨r.symm m, Prod.ext ?_ (Subsingleton.elim _ _)⟩
      rw [hm, Equiv.apply_symm_apply]

/-- Over a signature with at most one morphism variable, two diagrams without edges and with
the same number of boxes are planar isotopic. -/
theorem planarIsotopic_of_length_boxes_eq [Subsingleton S.Mor] {D D' : Diagram S}
    (hE : D.edges = []) (hE' : D'.edges = []) (h : D.boxes.length = D'.boxes.length) :
    D.PlanarIsotopic D' := by
  obtain ⟨D₁, hm, hE₁, hl, hr, hb⟩ := exists_moves_row hE h
  obtain ⟨D₂, hm', hE₂, hl', hr', hb'⟩ := exists_moves_row hE' rfl
  have hsp : D₁.SamePicture D₂ := by
    refine ⟨hl.trans hl'.symm, hr.trans hr'.symm, ?_, ?_, fun x => (hb x).trans (hb' x).symm,
      fun p w => ?_⟩
    · rw [ins_eq_nil_of_edges_eq_nil hE₁, ins_eq_nil_of_edges_eq_nil hE₂]
    · rw [outs_eq_nil_of_edges_eq_nil hE₁, outs_eq_nil_of_edges_eq_nil hE₂]
    · rw [hE₁, hE₂]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr hm))
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hsp))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr hm'))))

/-- Planar isotopic diagrams have the same number of boxes. -/
theorem PlanarIsotopic.length_boxes_eq {D D' : Diagram S} (h : D.PlanarIsotopic D') :
    D.boxes.length = D'.boxes.length := by
  induction h with
  | rel D D' h =>
    rcases h with h | ⟨γ, hγ, rfl, rfl⟩
    · exact List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.Nodup.of_map _ D.boxes_nodup)
        (List.Nodup.of_map _ D'.boxes_nodup)).2 h.2.2.2.2.1)
    · obtain ⟨n, x, b, -, hn⟩ := hγ.2.2.2.2.2.1
      have h0 := hn 0 ⟨le_refl 0, zero_le_one⟩
      have h1 := hn 1 ⟨zero_le_one, le_refl 1⟩
      simp only at h0 h1
      rw [h0, h1]
      simp
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- If the boxes of `F` are those of `D` and those of `E`, and no box belongs to both, then the
number of boxes of `F` is the sum of the numbers of boxes of `D` and of `E`. -/
theorem length_boxes_eq_add {F D E : Diagram S}
    (hb : ∀ b, b ∈ F.boxes ↔ b ∈ D.boxes ∨ b ∈ E.boxes) (hdisj : ∀ b ∈ D.boxes, b ∉ E.boxes) :
    F.boxes.length = D.boxes.length + E.boxes.length := by
  have hD := List.Nodup.of_map _ D.boxes_nodup
  have hE := List.Nodup.of_map _ E.boxes_nodup
  have hDE : (D.boxes ++ E.boxes).Nodup := List.Nodup.append hD hE fun b h h' => hdisj b h h'
  rw [← List.length_append]
  exact List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.Nodup.of_map _ F.boxes_nodup)
    hDE).2 fun b => (hb b).trans List.mem_append.symm)

/-- Two diagrams without edges whose boxes lie at different points can be drawn together: some
diagram without edges, in the smallest rectangle that contains both rectangles, has the boxes
of the two. -/
theorem exists_boxes_eq_append {D E : Diagram S} (hD : D.edges = []) (hE : E.edges = [])
    (hdisj : ∀ b ∈ D.boxes, ∀ b' ∈ E.boxes, b.1 ≠ b'.1) :
    ∃ F : Diagram S, F.edges = [] ∧ F.ins = [] ∧ F.outs = [] ∧ F.left = min D.left E.left ∧
      F.right = max D.right E.right ∧ F.bottom = min D.bottom E.bottom ∧
      F.top = max D.top E.top ∧ F.boxes = D.boxes ++ E.boxes := by
  refine ⟨ofBoxes S (min D.left E.left) (max D.right E.right) (min D.bottom E.bottom)
    (max D.top E.top) (D.boxes ++ E.boxes)
    (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le D.left_lt_right (le_max_left _ _)))
    (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le D.bottom_lt_top (le_max_left _ _)))
    ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [List.map_append]
    refine List.Nodup.append D.boxes_nodup E.boxes_nodup fun p hp hp' => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    obtain ⟨b', hb', h⟩ := List.mem_map.1 hp'
    exact hdisj b hb b' hb' h.symm
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · have := D.box_mem x h
      exact ⟨lt_of_le_of_lt (min_le_left _ _) this.1, lt_of_lt_of_le this.2.1 (le_max_left _ _),
        lt_of_le_of_lt (min_le_left _ _) this.2.2.1, lt_of_lt_of_le this.2.2.2 (le_max_left _ _)⟩
    · have := E.box_mem x h
      exact ⟨lt_of_le_of_lt (min_le_right _ _) this.1,
        lt_of_lt_of_le this.2.1 (le_max_right _ _),
        lt_of_le_of_lt (min_le_right _ _) this.2.2.1,
        lt_of_lt_of_le this.2.2.2 (le_max_right _ _)⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact wires_dom_eq_nil_of_edges_eq_nil hD h
    · exact wires_dom_eq_nil_of_edges_eq_nil hE h
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact wires_cod_eq_nil_of_edges_eq_nil hD h
    · exact wires_cod_eq_nil_of_edges_eq_nil hE h

/-- A row of `n` boxes with the morphism variable `f`, which has no wire in the domain and in
the codomain, and no wires: the boxes are the points `(x₀ + 1, y₀)`, ..., `(x₀ + n, y₀)`, in the
rectangle with the sides `x₀ < x₁` and `y₀ - 1 < y₀ + 1`. -/
def row (S : Signature.{u}) (f : S.Mor) (hd : (S.dom f).wires = []) (hc : (S.cod f).wires = [])
    (x₀ x₁ y₀ : ℝ) (n : ℕ) (h : x₀ + n < x₁) : Diagram S :=
  ofBoxes S x₀ x₁ (y₀ - 1) (y₀ + 1) (List.ofFn fun k : Fin n => ((x₀ + (k : ℝ) + 1, y₀), f))
    (lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg n)) h)
    (by linarith)
    (by
      rw [List.map_ofFn]
      refine List.nodup_ofFn.2 fun i j hij => ?_
      have h1 : x₀ + (i : ℝ) + 1 = x₀ + (j : ℝ) + 1 := congrArg Prod.fst hij
      have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective h2))
    (by
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      have h1 : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
      have h2 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      refine ⟨?_, ?_, ?_, ?_⟩
      · show x₀ < x₀ + (k : ℝ) + 1
        linarith
      · show x₀ + (k : ℝ) + 1 < x₁
        linarith
      · show y₀ - 1 < y₀
        linarith
      · show y₀ < y₀ + 1
        linarith)
    (by
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact hd)
    (by
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact hc)

/-- A row of `n` boxes has `n` boxes. -/
theorem length_boxes_row (f : S.Mor) (hd : (S.dom f).wires = []) (hc : (S.cod f).wires = [])
    (x₀ x₁ y₀ : ℝ) (n : ℕ) (h : x₀ + n < x₁) :
    (row S f hd hc x₀ x₁ y₀ n h).boxes.length = n := by
  simp [row, ofBoxes]

end Diagram

end Autonomous
