/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Classes

/-!
# The classes of edges on the binding of the system of a presentation

The edges of the stages on the boundary of the page are the six sides of the rim and the two halves
of every slit.  Their middles do not move with the depth, and the monodromy keeps the sides of the
rim and carries the halves at a slot to those at the next slot of the component.  So the classes on
the binding are six and two for each component, each met by an edge of the first row.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.rimMiddle`, `slitOffset`: the middles of the boundary.
* `DefectTQFT.SurgeryHQFT.OpenBook.boundEdge`: the edges of the row on the boundary.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.bindingDegree`: their degrees.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.bindingDegree_congr`: one degree for a class.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.classProduct_system`: the product over all
  classes.
-/

open Set Function
open scoped Manifold ContDiff

universe w w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem

namespace Model

variable {n N : ℕ} {w : List (Fin (n - 1) × Bool)} {tri : Fin N → Fin 3 → Vertex n} {s : ℝ}

/-- The sides of the rim. -/
def rimPair (n : ℕ) (j : Fin 6) : Vertex n × Vertex n :=
  (rimEdges n)[j.val]'(by simp [rimEdges])

theorem rimPair_mem (n : ℕ) (j : Fin 6) : rimPair n j ∈ rimEdges n :=
  List.getElem_mem _

theorem exists_rimPair {e : Vertex n × Vertex n} (he : e ∈ rimEdges n) :
    ∃ j, rimPair n j = e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ⟨⟨i, by simpa [rimEdges] using hi⟩, rfl⟩

/-- The middle of a side of the rim, on the page. -/
def rimMiddle (n : ℕ) (j : Fin 6) : ℂ :=
  straighten n ((1 / 2 : ℝ) • position (fun _ => 0) (rimPair n j).1 +
    (1 / 2 : ℝ) • position (fun _ => 0) (rimPair n j).2)

/-- The middle of a half of a slit, from its centre. -/
def slitOffset (b : Bool) : ℂ :=
  slitDir * ⟨0, opened b 0⟩

theorem slitOffset_injective : Injective slitOffset := by
  have h : (0 : ℝ) < 1 / 20 := by norm_num
  have e : ∀ b, opened b 0 = if b then 1 / 20 else -(1 / 20) := fun b => by
    have hc : chord 0 = 1 / 20 := by
      rw [chord, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    cases b <;> simp [opened, rise_zero, hc]
  intro b b' hbb
  have := congrArg Complex.im (mul_left_cancel₀ slitDir_ne_zero hbb)
  simp only [e] at this
  cases b <;> cases b' <;> simp at this <;> first | rfl | linarith

theorem norm_slitOffset (b : Bool) : ‖slitOffset b‖ = 1 / 20 := by
  rw [slitOffset, norm_mul, norm_slitDir, one_mul]
  exact (norm_opened b 0).2.2 ⟨rfl, by simp⟩

theorem rimMiddle_injective : Injective (rimMiddle n) := by
  intro i j e
  have h := straighten_injective n e
  have hp := one_lt_peak n
  have hw := halfWide_pos n
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso
         have h₁ := congrArg Complex.re h
         have h₂ := congrArg Complex.im h
         simp [rimPair, rimEdges, position] at h₁ h₂
         linarith)

/-- Where the middle of a side of the rim is. -/
theorem stage_of_rim (h : Triangulates (centres w s) tri) {i : Fin N}
    {q : stdSimplex ℝ (Fin 3)} {j : Fin 6}
    (h₁ : weight tri i q (rimPair n j).1 = 1 / 2) (h₂ : weight tri i q (rimPair n j).2 = 1 / 2) :
    (stage h i q : ℂ) = rimMiddle n j ∧ ‖rimMiddle n j + 9‖ = (n : ℝ) + 9 := by
  have he := rimPair_mem n j
  have hq : OnEdge tri i q (rimPair n j).1 (rimPair n j).2 := by
    show _ + _ = _
    rw [h₁, h₂]
    norm_num
  obtain ⟨a, a'⟩ := h.lift_of_rim he hq
  have e : lift (centres w s) tri i q = rimMiddle n j := by
    rw [a, hq.point_eq (ne_of_mem_rimEdges he), h₁, h₂]
    simp [rimEdges] at he
    rcases he with e | e | e | e | e | e <;> rw [rimMiddle, e] <;> rfl
  rw [stage_apply, stagePoint, (norm_turnInv_add_nine w s _).2 a', e]
  exact ⟨rfl, e ▸ a'⟩

/-- Where the middle of a half of a slit is. -/
theorem stage_of_slit (h : Triangulates (centres w s) tri) {i : Fin N}
    {q : stdSimplex ℝ (Fin 3)} {k : Fin n}
    (h₁ : weight tri i q (.leftEnd k) = 1 / 2) (h₂ : weight tri i q (.rightEnd k) = 1 / 2) :
    (stage h i q : ℂ) = k.val + slitOffset (side tri i k) := by
  obtain ⟨a, a'⟩ := h.lift_of_slit (i := i) (q := q) (k := k) (by
    show _ + _ = _
    rw [h₁, h₂]
    norm_num)
  have e := turn_near w k s (o := lift (centres w s) tri i q - centres w s k)
    (by rw [a']; norm_num)
  rw [add_sub_cancel, ← turnInv_eq_iff] at e
  rw [stage_apply, stagePoint, e, a, add_sub_cancel_left, h₁, h₂, slitOffset]
  norm_num

/-- A middle of an edge of a triangle has the weights `1 / 2` at its two ends. -/
theorem weight_edgeMiddle {i : Fin N} (hi : Injective (tri i)) {a b : Fin 3} (hab : a ≠ b) :
    weight tri i (edgeMiddle a b) (tri i a) = 1 / 2 ∧
      weight tri i (edgeMiddle a b) (tri i b) = 1 / 2 := by
  constructor <;> rw [Triangulates.weight_corner hi, edgeMiddle_apply hab] <;> simp

/-- **The edges on the boundary** are the sides of the rim and the slits. -/
theorem exists_of_notMem (h : Triangulates (centres w s) tri) {i : Fin N} {a b : Fin 3}
    (hab : a ≠ b) (hx : stage h i (edgeMiddle a b) ∉ innerPage n) :
    (∃ j, (stage h i (edgeMiddle a b) : ℂ) = rimMiddle n j) ∨
      ∃ (k : Fin n) (β : Bool), (stage h i (edgeMiddle a b) : ℂ) = k.val + slitOffset β := by
  have hi := h.tri_injective i
  have key : ∀ u v, u ≠ v → OnEdge tri i (edgeMiddle a b) u v →
      weight tri i (edgeMiddle a b) u = 1 / 2 ∧ weight tri i (edgeMiddle a b) v = 1 / 2 := by
    intro u v huv he
    have hne : ∀ l, l = a ∨ l = b → edgeMiddle a b l ≠ 0 := fun l hl => by
      rw [edgeMiddle_apply hab, if_pos hl]
      norm_num
    obtain ⟨w₁, w₂⟩ := weight_edgeMiddle hi hab
    rcases he.corner_eq huv (hne a (Or.inl rfl)) with e | e <;>
      rcases he.corner_eq huv (hne b (Or.inr rfl)) with e' | e'
    · exact absurd (hi (e.trans e'.symm)) hab
    · subst u v
      exact ⟨w₁, w₂⟩
    · subst u v
      exact ⟨w₂, w₁⟩
    · exact absurd (hi (e.trans e'.symm)) hab
  rcases (isBound_iff_notMem h i _).2 hx with ⟨e, he, hq⟩ | ⟨k, hq⟩
  · obtain ⟨j, rfl⟩ := exists_rimPair he
    obtain ⟨u, v⟩ := key _ _ (ne_of_mem_rimEdges he) hq
    exact Or.inl ⟨j, (stage_of_rim h u v).1⟩
  · obtain ⟨u, v⟩ := key _ _ (by simp) hq
    exact Or.inr ⟨k, side tri i k, stage_of_slit h u v⟩

end Model

variable {n : ℕ}

open Stages

/-- The edges of the row on the boundary of the page, by a triangle and the corner opposite. -/
def boundEdge (n : ℕ) : Fin 6 ⊕ (Fin n × Bool) → Index n × Fin 3
  | .inl j => ![(.inr (.inl (0, true)), 0), (.inr (.inr false), 0), (.inr (.inr false), 2),
      (.inr (.inl (Fin.last n, false)), 2), (.inr (.inr true), 2), (.inr (.inr true), 0)] j
  | .inr (k, b) => (.inl (k, b), bif b then 2 else 0)

variable (w : List (Fin (n - 1) × Bool))

/-- The middle of an edge of the row on the boundary. -/
def boundMiddle (x : Fin 6 ⊕ (Fin n × Bool)) : page n :=
  (bookSchedule w).tri 0 (number n (boundEdge n x).1)
    (edgeMiddle ((boundEdge n x).2.succAbove 0) ((boundEdge n x).2.succAbove 1))

/-- The place of the middle of an edge of the row on the boundary. -/
theorem boundMiddle_spec (x : Fin 6 ⊕ (Fin n × Bool)) :
    (boundMiddle w x : ℂ) =
        x.elim (Model.rimMiddle n) (fun y => (y.1.val : ℂ) + Model.slitOffset y.2) ∧
      ∀ j, x = .inl j → ‖Model.rimMiddle n j + 9‖ = (n : ℝ) + 9 := by
  let hr := bookSchedule w
  set m := (boundEdge n x).2
  set i := number n (boundEdge n x).1
  set σ := turnover (after (rowTable n) ((bookFlips w).take 0) i).2
  have hstage : boundMiddle w x = Model.stage (hr.isStage_start (Nat.zero_le _)) i
      (edgeMiddle (σ (m.succAbove 0)) (σ (m.succAbove 1))) := by
    rw [← map_edgeMiddle]
    exact hr.motion_tri (Nat.zero_le _) i _
  set tri := fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i)
  have htri : ∀ l, tri i (σ l) = row (boundEdge n x).1 (turnover
      (rowClockwise (boundEdge n x).1) l) := fun l => by
    simp [tri, σ, i, after_nil, rowTable, rowStage, anticlockwise, turnover_turnover]
  have hinj : Injective (tri i) :=
    (show Model.Triangulates _ tri from hr.isStage_start (Nat.zero_le _)).tri_injective i
  obtain ⟨wa, wb⟩ := Model.weight_edgeMiddle hinj (a := σ (m.succAbove 0)) (b := σ (m.succAbove 1))
    (σ.injective.ne (Fin.succAbove_right_injective.ne (by decide)))
  rw [htri] at wa wb
  rw [hstage]
  rcases x with j | ⟨k, b⟩
  · suffices h : Model.weight tri i (edgeMiddle (σ (m.succAbove 0)) (σ (m.succAbove 1)))
          (Model.rimPair n j).1 = 1 / 2 ∧ Model.weight tri i
          (edgeMiddle (σ (m.succAbove 0)) (σ (m.succAbove 1))) (Model.rimPair n j).2 = 1 / 2 from
      ⟨(Model.stage_of_rim _ h.1 h.2).1, fun j' e =>
        Sum.inl_injective e ▸ (Model.stage_of_rim (hr.isStage_start (Nat.zero_le _)) h.1 h.2).2⟩
    constructor
    all_goals
      fin_cases j <;>
        first
          | exact wa
          | exact wb
          | (simp [m, boundEdge, turnover, rowClockwise, row, Fin.succAbove, gapLeft, gapRight,
              Model.rimPair, Model.rimEdges] at wa wb ⊢
             assumption)
  · have hl : Model.weight tri i (edgeMiddle (σ (m.succAbove 0)) (σ (m.succAbove 1)))
          (.leftEnd k) = 1 / 2 ∧ Model.weight tri i
          (edgeMiddle (σ (m.succAbove 0)) (σ (m.succAbove 1))) (.rightEnd k) = 1 / 2 := by
      cases b <;> simp [m, boundEdge, turnover, rowClockwise, row,
          Fin.succAbove] at wa wb ⊢ <;> exact ⟨wa, wb⟩
    refine ⟨?_, fun j e => absurd e Sum.inr_ne_inl⟩
    rw [Model.stage_of_slit _ hl.1 hl.2]
    refine congrArg (fun β => (k.val : ℂ) + Model.slitOffset β) ?_
    have hrow : tri i = row (boundEdge n (.inr (k, b))).1 := by
      simp [tri, i, after_nil, anticlockwise_rowTable, rowStage]
    show Model.side tri i k = b
    cases b
    · refine Model.side_eq_false_of_back hinj (l := 0) ?_ ?_ <;> rw [hrow] <;> rfl
    · exact decide_eq_true ⟨2, by rw [hrow]; rfl, by rw [hrow]; rfl⟩

theorem coe_boundMiddle (x : Fin 6 ⊕ (Fin n × Bool)) :
    (boundMiddle w x : ℂ) =
      x.elim (Model.rimMiddle n) fun y => (y.1.val : ℂ) + Model.slitOffset y.2 :=
  (boundMiddle_spec w x).1

theorem norm_rimMiddle (j : Fin 6) : ‖Model.rimMiddle n j + 9‖ = (n : ℝ) + 9 :=
  (boundMiddle_spec [] (.inl j)).2 j rfl

theorem boundMiddle_notMem (x : Fin 6 ⊕ (Fin n × Bool)) : boundMiddle w x ∉ innerPage n :=
  fun h => by
  rcases x with j | ⟨k, b⟩
  · have := h.1
    rw [coe_boundMiddle] at this
    exact this.ne (norm_rimMiddle j)
  · have := h.2 k
    rw [coe_boundMiddle] at this
    simp [Model.norm_slitOffset] at this

/-! ### The classes -/

/-- The class of an edge of the row on the boundary: its side of the rim, or the component and the
half of its slit. -/
def boundClass : Fin 6 ⊕ (Fin n × Bool) → Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) :=
  Sum.map id (Prod.map (ReshetikhinTuraev.Component.mk w) id)

/-- An edge of the row in a class. -/
def classEdge : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Fin 6 ⊕ (Fin n × Bool) :=
  Sum.map id (Prod.map Quotient.out id)

theorem boundClass_classEdge (z : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool)) :
    boundClass w (classEdge w z) = z := by
  rcases z with j | ⟨c, b⟩
  · rfl
  · exact congrArg (fun c => Sum.inr (c, b)) (Quotient.out_eq c)

/-- The monodromy carries the halves at a slot to those at the next slot of its strand. -/
theorem pageMonodromy_boundMiddle (k : Fin n) (b : Bool) :
    pageMonodromy w (boundMiddle w (.inr (k, b))) =
      boundMiddle w (.inr (Braid.strandPerm w k, b)) := by
  apply Subtype.ext
  show monodromy w (boundMiddle w (.inr (k, b)) : ℂ) = _
  rw [coe_boundMiddle, coe_boundMiddle]
  exact turn_length_near w k ((Model.norm_slitOffset b).le.trans (by norm_num))

/-- The monodromy fixes the rim. -/
theorem pageMonodromy_rim {p : page n} (hp : ‖(p : ℂ) + 9‖ = (n : ℝ) + 9) :
    pageMonodromy w p = p :=
  Subtype.ext (turn_of_notMem_box w _ fun hb =>
    (norm_add_nine_lt_of_safe hb.2.1.le hb.1.le hb.2.2.le).ne hp)

theorem pageMonodromy_injective : Injective (pageMonodromy w) := fun _ _ e =>
  Subtype.ext (turn_injective w _ (congrArg Subtype.val e))

/-- A point of the rim is joined along the monodromy to no other point. -/
theorem eq_of_eqvGen_rim {p q : page n} (hp : ‖(p : ℂ) + 9‖ = (n : ℝ) + 9)
    (h : Relation.EqvGen (fun p q => p ∉ innerPage n ∧ pageMonodromy w p = q) p q) : q = p := by
  have key : ∀ {u v}, Relation.EqvGen (fun p q => p ∉ innerPage n ∧ pageMonodromy w p = q) u v →
      (u = p ↔ v = p) := fun {u v} huv => by
    induction huv with
    | rel u v e =>
      rw [← e.2]
      exact ⟨fun h => h.symm ▸ pageMonodromy_rim w hp,
        fun h => pageMonodromy_injective w (h.trans (pageMonodromy_rim w hp).symm)⟩
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v r _ _ ih ih' => exact ih.trans ih'
  exact (key h).1 rfl

/-- **A point at a hole is joined along the monodromy only to those at the holes of its
component** with the same place from the centre. -/
theorem exists_of_eqvGen_slit {p q : page n} {k : Fin n} {o : ℂ} (ho : ‖o‖ = 1 / 20)
    (hp : (p : ℂ) = k.val + o)
    (h : Relation.EqvGen (fun p q => p ∉ innerPage n ∧ pageMonodromy w p = q) p q) :
    ∃ a, ReshetikhinTuraev.Component.mk w a = ReshetikhinTuraev.Component.mk w k ∧
      (q : ℂ) = a.val + o := by
  set S : Set (page n) := {u | ∃ a, ReshetikhinTuraev.Component.mk w a =
    ReshetikhinTuraev.Component.mk w k ∧ (u : ℂ) = a.val + o}
  have hmk : ∀ a, ReshetikhinTuraev.Component.mk w (Braid.strandPerm w a) =
      ReshetikhinTuraev.Component.mk w a := fun a =>
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hnear : ∀ a, turn w w.length ((a : Fin n).val + o) = (Braid.strandPerm w a).val + o :=
    fun a => turn_length_near w a (by rw [ho]; norm_num)
  have hS : ∀ u, pageMonodromy w u ∈ S ↔ u ∈ S := fun u => by
    constructor
    · rintro ⟨a, ha, e⟩
      obtain ⟨a', rfl⟩ := (Braid.strandPerm w).surjective a
      exact ⟨a', (hmk a').symm.trans ha, turn_injective w _ (e.trans (hnear a').symm)⟩
    · rintro ⟨a, ha, e⟩
      refine ⟨_, (hmk a).trans ha, ?_⟩
      show turn w w.length (u : ℂ) = _
      rw [e, hnear]
  have key : ∀ {u v}, Relation.EqvGen (fun p q => p ∉ innerPage n ∧ pageMonodromy w p = q) u v →
      (u ∈ S ↔ v ∈ S) := fun {u v} huv => by
    induction huv with
    | rel u v e => exact e.2 ▸ (hS u).symm
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v r _ _ ih ih' => exact ih.trans ih'
  exact (key h).1 ⟨k, rfl, hp⟩

/-- The holes lie apart. -/
theorem slot_add_inj {k k' : Fin n} {o o' : ℂ} (ho : ‖o‖ = 1 / 20) (ho' : ‖o'‖ = 1 / 20)
    (e : (k.val : ℂ) + o = k'.val + o') : k = k' ∧ o = o' := by
  rcases eq_or_ne k k' with rfl | hne
  · exact ⟨rfl, add_left_cancel e⟩
  have h₁ := one_le_norm_natCast_sub fun e' : k.val = k'.val => hne (Fin.ext e')
  rw [show (k.val : ℂ) - k'.val = o' - o by linear_combination e] at h₁
  linarith [norm_sub_le o' o]

/-- A point at a hole is not on the rim. -/
theorem norm_slot_add_ne (k : Fin n) {o : ℂ} (ho : ‖o‖ = 1 / 20) :
    ‖(k.val : ℂ) + o + 9‖ ≠ (n : ℝ) + 9 :=
  (norm_add_nine_lt_of_near (k := k) (by rw [add_sub_cancel_left, ho]; norm_num)).ne

/-- The middles of two edges of the row are joined along the monodromy only within a class. -/
theorem boundClass_eq_of_eqvGen {x y : Fin 6 ⊕ (Fin n × Bool)}
    (h : Relation.EqvGen (fun p q => p ∉ innerPage n ∧ pageMonodromy w p = q)
      (boundMiddle w x) (boundMiddle w y)) :
    boundClass w x = boundClass w y := by
  rcases x with j | ⟨k, b⟩
  · have e := congrArg Subtype.val (eq_of_eqvGen_rim w
      (by rw [coe_boundMiddle]; exact norm_rimMiddle j) h)
    rw [coe_boundMiddle, coe_boundMiddle] at e
    rcases y with j' | ⟨k', b'⟩
    · rw [Model.rimMiddle_injective e]
    · simp only [Sum.elim_inl, Sum.elim_inr] at e
      exact absurd (norm_rimMiddle j) (e ▸ norm_slot_add_ne k' (Model.norm_slitOffset b'))
  · obtain ⟨a, ha, e⟩ :=
      exists_of_eqvGen_slit w (Model.norm_slitOffset b) (coe_boundMiddle w (.inr (k, b))) h
    rw [coe_boundMiddle] at e
    rcases y with j | ⟨k', b'⟩
    · simp only [Sum.elim_inl] at e
      exact absurd (norm_rimMiddle j) (e.symm ▸ norm_slot_add_ne a (Model.norm_slitOffset b))
    · obtain ⟨rfl, hb⟩ := slot_add_inj (Model.norm_slitOffset b') (Model.norm_slitOffset b) e
      rw [Model.slitOffset_injective hb]
      exact congrArg (fun c => Sum.inr (c, b)) ha.symm

/-- A point of a stage on the boundary of the page in the middle of an edge is the middle of an
edge of the row. -/
theorem exists_boundMiddle_eq {k : ℕ} (hk : k ≤ (bookFlips w).length) (i : Fin (4 * (n + 1)))
    {a b : Fin 3} (hab : a ≠ b)
    (hp : (bookSchedule w).tri k i (edgeMiddle a b) ∉ innerPage n) :
    ∃ x, boundMiddle w x = (bookSchedule w).tri k i (edgeMiddle a b) := by
  let hr := bookSchedule w
  set σ := turnover (after (rowTable n) ((bookFlips w).take k) i).2
  have e : hr.tri k i (edgeMiddle a b) =
      Model.stage (hr.isStage_start hk) i (edgeMiddle (σ a) (σ b)) := by
    rw [← map_edgeMiddle]
    exact ((hr.isFixedIsotopy_motion k).fixed 1 _ hp).symm.trans (hr.motion_tri hk i _)
  rw [e] at hp ⊢
  rcases Model.exists_of_notMem _ (σ.injective.ne hab) hp with ⟨j, hj⟩ | ⟨l, β, hl⟩
  · exact ⟨.inl j, Subtype.ext ((coe_boundMiddle w _).trans hj.symm)⟩
  · exact ⟨.inr (l, β), Subtype.ext ((coe_boundMiddle w _).trans hl.symm)⟩

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)

/-- A triangle of the first row, in the manifold. -/
def rowMap (i : Fin (4 * (n + 1))) : C(stdSimplex ℝ (Fin 3), M) :=
  P.quot.comp ⟨fun q => ((bookSchedule w).tri 0 i q, ⟨0, le_rfl, zero_le_one⟩), by fun_prop⟩

/-- The class in the manifold of an edge of the row on the boundary. -/
def bindingCentre (y : Fin 6 ⊕ (Fin n × Bool)) : M :=
  P.quot (boundMiddle w y, ⟨0, le_rfl, zero_le_one⟩)

/-- The degree of an edge of the row on the boundary, from its lower end. -/
def bindingDegree (ρ : PathDegree M G) (y : Fin 6 ⊕ (Fin n × Bool)) : G :=
  ρ.deg ((edgeCurve ((boundEdge n y).2.succAbove 0) ((boundEdge n y).2.succAbove 1)).map
    (P.rowMap (number n (boundEdge n y).1)).continuous)

theorem bookMap_zero (p : page n) :
    P.bookMap (p, 0) = P.quot (p, ⟨0, le_rfl, zero_le_one⟩) := by
  show P.quot ((bookSchedule w).isotopy (0, p), _) = _
  rw [(bookSchedule w).isFixedIsotopy_isotopy.apply_zero]
  rfl

/-- **The holes of a component are one circle of the manifold.** -/
theorem quot_slot_eq {a b : Fin n}
    (h : ReshetikhinTuraev.Component.mk w a = ReshetikhinTuraev.Component.mk w b) {v : ℂ}
    (hv : ‖v‖ = 1 / 20) {p q : page n} (hp : (p : ℂ) = a.val + v) (hq : (q : ℂ) = b.val + v) :
    P.quot (p, ⟨0, le_rfl, zero_le_one⟩) = P.quot (q, ⟨0, le_rfl, zero_le_one⟩) := by
  obtain ⟨i, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (Quotient.exact h)
  clear h
  induction i generalizing q with
  | zero => exact congrArg (fun z => P.quot (z, _)) (Subtype.ext (hp.trans hq.symm))
  | succ i ih =>
    set c := (Braid.strandPerm w ^ i) a
    set z : page n := ⟨c.val + v, slot_add_mem_page c hv.ge (by rw [hv]; norm_num)⟩
    have hz : z ∉ innerPage n := fun hin => by
      have := hin.2 c
      simp [z, hv] at this
    refine (ih (q := z) rfl).trans ((P.quot_eq_iff _ _).2
      (.trans _ (z, ⟨1, zero_le_one, le_rfl⟩) _ (.rel _ _ (Or.inr ⟨rfl, hz⟩))
        (.rel _ _ (Or.inl ⟨rfl, rfl, ?_⟩))))
    show (q : ℂ) = turn w w.length (c.val + v)
    rw [turn_length_near w c (by rw [hv]; norm_num), hq, pow_succ', Equiv.Perm.mul_apply]

/-- **The classes on the binding are told apart** by the side of the rim or by the component and
the half of the slit. -/
theorem bindingCentre_eq_iff (y y' : Fin 6 ⊕ (Fin n × Bool)) :
    P.bindingCentre y = P.bindingCentre y' ↔ boundClass w y = boundClass w y' := by
  constructor
  · intro e
    exact boundClass_eq_of_eqvGen w (Model.eqvGen_boundary P.quot_eq_iff Model.isFixedIsotopy_snd
      (boundMiddle_notMem w y) _ _ _ e)
  · rcases y with j | ⟨k, b⟩ <;> rcases y' with j' | ⟨k', b'⟩ <;>
      simp only [boundClass, Sum.map_inl, Sum.map_inr, id, Prod.map, reduceCtorEq,
        false_implies, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rintro rfl
      rfl
    rintro ⟨hc, rfl⟩
    exact P.quot_slot_eq hc (Model.norm_slitOffset b) (coe_boundMiddle w _) (coe_boundMiddle w _)

variable [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {B : Set M} (hB : B = ∅)

/-- An edge of the row on the boundary is an edge of the system. -/
theorem exists_system_edge (ρ : PathDegree M G) (y : Fin 6 ⊕ (Fin n × Bool)) :
    ∃ t a b, a < b ∧ (P.system hh hB).edgeCentre t a b = P.bindingCentre y ∧
      ρ.deg ((P.system hh hB).edge t a b) = P.bindingDegree ρ y := by
  set L := (bookLayering w).withHeights hh
  have hf := P.isBookMap_bookMap
  set i : Fin L.size := number n (boundEdge n y).1
  set m := (boundEdge n y).2
  obtain ⟨a, ha, -⟩ := L.exists_lower 0 i
  have hface : ∀ q, L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) =
      P.rowMap (number n (boundEdge n y).1) q := by
    refine congrFun (Continuous.ext_on Layering.dense_pos_simplex
      ((L.cellMap hf a.1).continuous.comp (stdSimplex.continuous_map _))
      (map_continuous _) fun q hq => ?_)
    refine (L.stagePoint_atFace hf (Nat.zero_le _) ha hq).trans ?_
    refine Eq.trans (congrArg (fun s => P.bookMap (L.tri 0 i q, s)) (Subtype.ext ?_))
      (P.bookMap_zero _)
    exact (L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _)
  refine ⟨a.1, a.2.succAbove (m.succAbove 0), a.2.succAbove (m.succAbove 1),
    Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ Fin.zero_lt_one), ?_,
    ρ.deg_eq_of_apply_eq _ _ fun s => ?_⟩
  · show L.cellMap hf a.1 (edgeMiddle _ _) = _
    rw [← map_edgeMiddle, hface]
    rfl
  · show L.cellMap hf a.1 (edgeCurve _ _ s) = _
    rw [← map_edgeCurve, hface]
    rfl

include hh hB in
/-- **A class on the binding has one degree.** -/
theorem bindingDegree_congr (ρ : PathDegree M G) {y y' : Fin 6 ⊕ (Fin n × Bool)}
    (e : boundClass w y = boundClass w y') : P.bindingDegree ρ y = P.bindingDegree ρ y' := by
  obtain ⟨t₁, a₁, b₁, h₁, e₁, d₁⟩ := P.exists_system_edge hh hB ρ y
  obtain ⟨t₂, a₂, b₂, h₂, e₂, d₂⟩ := P.exists_system_edge hh hB ρ y'
  have hgl := P.isGlued_system hh hB
  rw [← d₁, ← d₂]
  refine (ρ.centreValue_eq id hgl h₁).symm.trans ?_
  rw [e₁, (P.bindingCentre_eq_iff y y').2 e, ← e₂]
  exact ρ.centreValue_eq id hgl h₂

/-- **The classes on the binding** are those of the edges of the row on the boundary. -/
theorem exists_bindingCentre_eq {t : Fin (P.system hh hB).card} {a b : Fin 4} (hab : a < b)
    (hm : (P.system hh hB).edgeCentre t a b ∈ P.bookMap '' ((innerPage n)ᶜ ×ˢ univ)) :
    ∃ y, P.bindingCentre y = (P.system hh hB).edgeCentre t a b := by
  set L := (bookLayering w).withHeights hh
  have hf := P.isBookMap_bookMap
  have hcentre : (P.system hh hB).edgeCentre t a b = L.cellMap hf t (edgeMiddle a b) := rfl
  rw [hcentre] at hm ⊢
  set p := L.quad t (proj (L.order t) (L.ratios t) (edgeMiddle a b))
  have hp : p ∉ innerPage n := by
    intro hp
    obtain ⟨⟨p', s'⟩, ⟨hp', -⟩, e⟩ := hm
    rw [hf.collapse p' hp' s' 0] at e
    rcases (hf.eq_iff p hp p' _ 0).1 e.symm with ⟨e', -⟩ | ⟨-, -, e'⟩ | ⟨-, e', -⟩
    · exact hp' (e' ▸ hp)
    · exact hp' (e' ▸ hf.mapsTo hp)
    · exact zero_ne_one e'
  have hlow : lowWeight (L.order t) (L.ratios t) (edgeMiddle a b) = 0 := by
    have h₀ := fun h => hp (L.quad_mem t _ ((proj_mem_innerSquare _ _ _).2 h))
    have h₁ := lowWeight_nonneg (L.order t) (L.ratios t) (edgeMiddle a b)
    have h₂ := highWeight_nonneg (L.order t) (L.ratios t) (edgeMiddle a b)
    linarith [not_lt.1 h₀]
  obtain ⟨β, q, hq⟩ := exists_lowerFace (L.order t) (L.ratios t) (edgeMiddle a b) hlow
  set l := lowerFace (L.order t) β
  have hne : ∀ c, c = a ∨ c = b → c ≠ l := fun c hc e => by
    have := DFunLike.congr_fun hq l
    replace this := (stdSimplex.map_succAbove_apply_self l q).symm.trans this
    rw [← e, edgeMiddle_apply hab.ne, if_pos hc] at this
    norm_num at this
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (hne a (Or.inl rfl))
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (hne b (Or.inr rfl))
  have hq' : q = edgeMiddle a' b' := by
    ext c
    have := DFunLike.congr_fun (hq.trans ((congrArg₂ edgeMiddle ha' hb').symm.trans
      (map_edgeMiddle _ a' b').symm)) (l.succAbove c)
    exact (stdSimplex.map_succAbove_apply l q c).symm.trans
      (this.trans (stdSimplex.map_succAbove_apply l _ c))
  have htri : p = (bookSchedule w).tri t (L.pair t β) (edgeMiddle a' b') := by
    rw [← hq']
    exact (congrArg (fun z => L.quad t (proj _ _ z)) hq.symm).trans (L.tri_lower t β q).symm
  obtain ⟨y, hy⟩ := exists_boundMiddle_eq w (k := t) t.isLt.le (L.pair t β)
    (a := a') (b := b') (fun e => hab.ne (by rw [← ha', ← hb', e])) (htri ▸ hp)
  refine ⟨y, ?_⟩
  show P.quot (boundMiddle w y, _) = P.bookMap (p, _)
  rw [hy, ← htri, ← P.bookMap_zero]
  exact hf.collapse p hp _ _

open scoped Classical in
/-- **The product over the classes of edges of the system of a presentation**: the diagonals of
the flips, the sides of the rim and two halves of slits for each component. -/
theorem classProduct_system (ρ : PathDegree M G) {κ : Type w} [CommMonoid κ] (f : G → κ) :
    ρ.classProduct (P.system hh hB) f =
      (∏ k, f (((bookLayering w).withHeights hh).diagDegree P.isBookMap_bookMap ρ k)) *
        ((∏ j, f (P.bindingDegree ρ (.inl j))) *
          ∏ c : ReshetikhinTuraev.Component w, f (P.bindingDegree ρ (.inr (c.out, true))) *
            f (P.bindingDegree ρ (.inr (c.out, false)))) := by
  have hgl := P.isGlued_system hh hB
  refine (Layering.classProduct_system ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
    hgl f).trans (congrArg _ ?_)
  have himg : (P.system hh hB).edgeCentres.filter
      (· ∈ P.bookMap '' ((innerPage n)ᶜ ×ˢ univ)) =
      Finset.univ.image (P.bindingCentre ∘ classEdge w) := by
    refine Finset.ext fun p => ?_
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, hm⟩
      obtain ⟨t, a, b, hab, rfl⟩ := (P.system hh hB).mem_edgeCentres.1 hp
      obtain ⟨y, hy⟩ := P.exists_bindingCentre_eq hh hB hab hm
      exact ⟨boundClass w y, Finset.mem_univ _,
        ((P.bindingCentre_eq_iff _ _).2 (boundClass_classEdge w _)).trans hy⟩
    · rintro ⟨z, -, rfl⟩
      obtain ⟨t, a, b, hab, e, -⟩ := P.exists_system_edge hh hB ρ (classEdge w z)
      exact ⟨(P.system hh hB).mem_edgeCentres.2 ⟨t, a, b, hab, e⟩,
        (boundMiddle w (classEdge w z), 0), ⟨boundMiddle_notMem w _, mem_univ _⟩,
        P.bookMap_zero _⟩
  have hinj : Injective (P.bindingCentre ∘ classEdge w) := fun z z' e => by
    rw [← boundClass_classEdge w z, ← boundClass_classEdge w z']
    exact (P.bindingCentre_eq_iff _ _).1 e
  have hval : ∀ z, ρ.centreValue (P.system hh hB) f (P.bindingCentre (classEdge w z)) =
      f (P.bindingDegree ρ (classEdge w z)) := fun z => by
    obtain ⟨t, a, b, hab, e, d⟩ := P.exists_system_edge hh hB ρ (classEdge w z)
    rw [← e, ρ.centreValue_eq f hgl hab, d]
  refine (congrArg (fun s => Finset.prod s (ρ.centreValue (P.system hh hB) f)) himg).trans ?_
  rw [Finset.prod_image fun z _ z' _ e => hinj e]
  simp only [Function.comp_apply, hval, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_bool]
  rfl

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
