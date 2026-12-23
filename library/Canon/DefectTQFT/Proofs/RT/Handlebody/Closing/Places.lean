/-
The places and depths of the feet in the cube of the closing, and where they are in space.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Rows
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Layers
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model

/-!
# The places of the feet

The cube of the closing is put into space by an affine map. The linking feet start beside the
handlebody, step out of its layer, slide to their hole and end in it; the feet of the loops stay
where they are.

## Main definitions

* `DefectTQFT.HandlebodyModel.cubePlace`: the place in the cube of an abscissa of space.
* `DefectTQFT.HandlebodyModel.startPlace`, `DefectTQFT.HandlebodyModel.endPlace`,
  `DefectTQFT.HandlebodyModel.footDepth`: the places and depths of the feet.
* `DefectTQFT.HandlebodyModel.footBoundary`: points at places, framed to the front.

## Main results

* `DefectTQFT.HandlebodyModel.isSteppable_feet`: the feet can step.
* `DefectTQFT.HandlebodyModel.pairwise_startPlace`, `DefectTQFT.HandlebodyModel.pairwise_endPlace`:
  the orders of the rows.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR.StateSpace.Handlebody
open LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable (g : ℕ)

/-- The place in the cube of the closing of an abscissa of space. -/
def cubePlace (q : ℝ) : ℝ :=
  (1 + xinv g q) / 2

theorem strictMono_cubePlace : StrictMono (cubePlace g) := fun a b h => by
  have := strictMono_xinv g h
  unfold cubePlace
  linarith

theorem half_lt_cubePlace {q : ℝ} (h : -(3 / 2) < q) (h' : q < 3 * g + 9 / 2) :
    1 / 2 < cubePlace g q ∧ cubePlace g q < 1 := by
  obtain ⟨h1, h2⟩ := xinv_mem g h h'
  unfold cubePlace
  constructor <;> linarith

/-- The abscissa at the end of a foot. -/
def endAbscissa : HoleFoot → ℝ
  | (.back, j) => 3 * ((j : ℝ) + 1) - 3 / 10
  | (.front, j) => 3 * ((j : ℝ) + 1) + 3 / 10
  | (.left, j) => 3 * ((j : ℝ) + 1) - 29 / 20
  | (.right, j) => 3 * ((j : ℝ) + 1) + 29 / 20

/-- The place at the end of a foot. -/
def endPlace (x : HoleFoot) : ℝ :=
  cubePlace g (endAbscissa x)

/-- The place at the start of a foot. -/
def startPlace : HoleFoot → ℝ
  | (.back, j) => (1 / 4 + 3 / 4 * ((2 * ((g : ℝ) - j) + 1) / (2 * g + 3))) / (3 * g + 6)
  | (.front, j) => (1 / 4 + 3 / 4 * ((2 * ((g : ℝ) - j) + 2) / (2 * g + 3))) / (3 * g + 6)
  | (.left, j) => endPlace g (.left, j)
  | (.right, j) => endPlace g (.right, j)

/-- The depth of a foot while it slides. -/
def footDepth : HoleFoot → ℝ
  | (.back, j) => (footRank (.back, j) - 1 / 2) / (4 * g + 12)
  | (.front, j) => (footRank (.front, j) - 1 / 2) / (4 * g + 12)
  | _ => 0

variable {g}

theorem cast_le_of_lt {x : HoleFoot} (h : x.2 < g + 1) : (x.2 : ℝ) ≤ g := by
  exact_mod_cast Nat.lt_succ_iff.1 h

theorem endAbscissa_mem {x : HoleFoot} (h : x.2 < g + 1) :
    endAbscissa x ∈ Ioo (-(6 / 5) : ℝ) (3 * g + 447 / 100) := by
  obtain ⟨f, j⟩ := x
  have hj : (j : ℝ) ≤ g := cast_le_of_lt h
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  cases f <;> constructor <;> simp only [endAbscissa] <;> linarith

theorem endPlace_mem {x : HoleFoot} (h : x.2 < g + 1) : endPlace g x ∈ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := endAbscissa_mem h
  exact half_lt_cubePlace g (by linarith) (by linarith)

theorem startPlace_mem_link {x : HoleFoot} (hx : x.1 = .back ∨ x.1 = .front) (h : x.2 < g + 1) :
    startPlace g x ∈ Ioo (1 / (4 * (3 * (g : ℝ) + 6))) (1 / (3 * g + 6)) := by
  obtain ⟨f, j⟩ := x
  have hj : (j : ℝ) ≤ g := cast_le_of_lt h
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hW : (0 : ℝ) < 3 * g + 6 := width_pos g
  have hd : (0 : ℝ) < 2 * g + 3 := by positivity
  have key : ∀ k : ℝ, 1 ≤ k → k ≤ 2 * g + 2 →
      (1 / 4 + 3 / 4 * (k / (2 * g + 3))) / (3 * g + 6) ∈
        Ioo (1 / (4 * (3 * (g : ℝ) + 6))) (1 / (3 * g + 6)) := fun k hk hk' => by
    have h1 : 0 < k / (2 * g + 3) := div_pos (by linarith) hd
    have h2 : k / (2 * g + 3) < 1 := (div_lt_one hd).2 (by linarith)
    constructor
    · rw [← div_div]
      exact div_lt_div_of_pos_right (by linarith) hW
    · exact div_lt_div_of_pos_right (by linarith) hW
  rcases hx with rfl | rfl
  · exact key _ (by linarith) (by linarith)
  · exact key _ (by linarith) (by linarith)

theorem startPlace_mem {x : HoleFoot} (h : x.2 < g + 1) : startPlace g x ∈ Ioo (0 : ℝ) 1 := by
  have hW : (6 : ℝ) ≤ 3 * g + 6 := by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  obtain ⟨f, j⟩ := x
  cases f
  case back | front =>
    obtain ⟨h1, h2⟩ := startPlace_mem_link (g := g) (by simp) h
    exact ⟨lt_trans (by positivity) h1, h2.trans ((div_lt_one (by linarith)).2 (by linarith))⟩
  case left | right =>
    exact ⟨lt_trans (by norm_num) (endPlace_mem h).1, (endPlace_mem h).2⟩

/-- A start of a linking foot is before every end. -/
theorem startPlace_lt_endPlace {x y : HoleFoot} (hx : x.1 = .back ∨ x.1 = .front)
    (h : x.2 < g + 1) (h' : y.2 < g + 1) : startPlace g x < endPlace g y := by
  have h1 := (startPlace_mem_link hx h).2
  have h2 : 1 / (3 * (g : ℝ) + 6) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  linarith [(endPlace_mem h').1]

theorem endAbscissa_injective : Function.Injective endAbscissa := by
  rintro ⟨f, i⟩ ⟨f', j⟩ h
  have key : ∀ a b : ℝ, |a - b| < 3 → 3 * ((i : ℝ) + 1) + a = 3 * ((j : ℝ) + 1) + b →
      i = j ∧ a = b := fun a b hab e => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hab
    have : i = j := by
      rcases lt_trichotomy i j with hl | hl | hl
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
        linarith
      · exact hl
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
        linarith
    exact ⟨this, by subst this; linarith⟩
  cases f <;> cases f' <;> simp only [endAbscissa, sub_eq_add_neg] at h <;>
    obtain ⟨rfl, he⟩ := key _ _ (by norm_num [abs_lt]) h <;>
    first
      | rfl
      | norm_num at he

theorem injOn_startPlace : InjOn (startPlace g) {x | x.2 < g + 1} := by
  rintro ⟨f, i⟩ hi ⟨f', j⟩ hj h
  have hlink : ∀ a b : ℝ, (1 / 4 + 3 / 4 * (a / (2 * g + 3))) / (3 * (g : ℝ) + 6) =
      (1 / 4 + 3 / 4 * (b / (2 * g + 3))) / (3 * g + 6) → a = b := fun a b e => by
    have h1 := (div_left_inj' (width_pos g).ne').1 e
    exact (div_left_inj' (show (2 * (g : ℝ) + 3) ≠ 0 by positivity)).1 (by linarith)
  have hend : ∀ x y : HoleFoot, endPlace g x = endPlace g y → x = y := fun x y e =>
    endAbscissa_injective ((strictMono_cubePlace g).injective e)
  cases f <;> cases f' <;>
    first
      | exact hend _ _ h
      | exact absurd h (startPlace_lt_endPlace (by simp) hi hj).ne
      | exact absurd h.symm (startPlace_lt_endPlace (by simp) hj hi).ne
      | skip
  all_goals
    have e := hlink _ _ h
    have e' : (i : ℝ) = j ∨ (2 * (i : ℝ) + 1 = 2 * j) ∨ (2 * (j : ℝ) + 1 = 2 * i) := by
      first
        | exact Or.inl (by linarith)
        | exact Or.inr (Or.inl (by linarith))
        | exact Or.inr (Or.inr (by linarith))
    rcases e' with e' | e' | e'
    · first
        | exact congrArg (Prod.mk _) (by exact_mod_cast e')
        | exfalso; linarith
    · have : 2 * i + 1 = 2 * j := by exact_mod_cast e'
      omega
    · have : 2 * j + 1 = 2 * i := by exact_mod_cast e'
      omega

theorem footDepth_mem {x : HoleFoot} (h : x.2 < g + 1) :
    footDepth g x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨f, j⟩ := x
  have hj : (j : ℝ) ≤ g := cast_le_of_lt h
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hM : (0 : ℝ) < 4 * g + 12 := by positivity
  cases f <;> simp only [footDepth, footRank, mem_Ioo, lt_div_iff₀ hM, div_lt_iff₀ hM] <;>
    constructor <;> nlinarith

/-- The depths follow the ranks. -/
theorem footDepth_le {x y : HoleFoot} (h : footRank x < footRank y) :
    footDepth g x ≤ footDepth g y := by
  obtain ⟨f, i⟩ := x
  obtain ⟨f', j⟩ := y
  have hM : (0 : ℝ) < 4 * g + 12 := by positivity
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨l1, l2⟩ := footRank_left_mem i
  obtain ⟨r1, r2⟩ := footRank_right_mem i
  obtain ⟨m1, m2⟩ := footRank_left_mem j
  obtain ⟨s1, s2⟩ := footRank_right_mem j
  cases f <;> cases f' <;> simp only [footDepth] <;> first
    | exact le_rfl
    | exact (div_le_div_iff_of_pos_right hM).2 (by linarith)
    | (rw [div_le_iff₀ hM]; simp only [footRank] at *; linarith)
    | (rw [le_div_iff₀ hM]; simp only [footRank] at *; linarith)

/-- The feet can step. -/
theorem isSteppable_feet {l : List HoleFoot} (hl : ∀ x ∈ l, x.2 < g + 1) :
    IsSteppable (startPlace g) (endPlace g) (footDepth g) l where
  start_mem x hx := startPlace_mem (hl x hx)
  end_mem x hx :=
    ⟨lt_trans (by norm_num) (endPlace_mem (hl x hx)).1, (endPlace_mem (hl x hx)).2⟩
  depth_mem x hx := footDepth_mem (hl x hx)
  injOn_start := fun x hx y hy h => injOn_startPlace (hl x hx) (hl y hy) h
  injOn_end := fun x _ y _ h => endAbscissa_injective ((strictMono_cubePlace g).injective h)
  still x hx y hy hne he := by
    obtain ⟨f, i⟩ := x
    obtain ⟨f', j⟩ := y
    have hM : (4 * (g : ℝ) + 12) ≠ 0 := by positivity
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    cases f <;> cases f' <;>
      simp only [footDepth, div_left_inj' hM, footRank, div_eq_zero_iff, hM, or_false,
        eq_comm (a := (0 : ℝ))] at he <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd (congrArg (Prod.mk _) (by exact_mod_cast (by linarith : (i : ℝ) = j))) hne
        | exfalso; linarith

/-- The feet can rest. -/
theorem isSteppable_rest {l : List HoleFoot} (hl : ∀ x ∈ l, x.2 < g + 1) :
    IsSteppable (startPlace g) (startPlace g) (footDepth g) l :=
  { isSteppable_feet hl with
    end_mem := (isSteppable_feet hl).start_mem
    injOn_end := (isSteppable_feet hl).injOn_start
    still := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩ }

/-! ### The rows -/

theorem labels_linkRow_mem : ∀ {n : ℕ} {x : HoleFoot},
    x ∈ labels (linkRow n) ↔ (x.1 = .back ∨ x.1 = .front) ∧ x.2 < n
  | 0, x => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.2 (Nat.not_lt_zero _)⟩
  | n + 1, x => by
    obtain ⟨f, j⟩ := x
    rw [labels_linkRow_succ, List.mem_append, labels_linkRow_mem]
    cases f <;> simp <;> omega

theorem labels_holeRow_mem : ∀ {n : ℕ} {x : HoleFoot},
    x ∈ labels (holeRow n) ↔ (x.1 = .left ∨ x.1 = .right) ∧ x.2 < n
  | 0, x => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.2 (Nat.not_lt_zero _)⟩
  | n + 1, x => by
    obtain ⟨f, j⟩ := x
    rw [labels_holeRow_succ, List.mem_append, labels_holeRow_mem]
    cases f <;> simp <;> omega

theorem labels_slotRow_mem : ∀ {n : ℕ} {x : HoleFoot}, x ∈ labels (slotRow n) ↔ x.2 < n
  | 0, x => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, x => by
    obtain ⟨f, j⟩ := x
    rw [labels_slotRow_succ, List.mem_append, labels_slotRow_mem]
    cases f <;> simp <;> omega

theorem labels_startRow_mem {n : ℕ} {x : HoleFoot} :
    x ∈ labels ((linkRow n).tensor (holeRow n)) ↔ x.2 < n := by
  change x ∈ labels (linkRow n) ++ labels (holeRow n) ↔ _
  rw [List.mem_append, labels_linkRow_mem, labels_holeRow_mem]
  obtain ⟨f, j⟩ := x
  cases f <;> simp

/-- The linking feet are in the order of their starts. -/
theorem pairwise_linkRow : ∀ {n : ℕ}, n ≤ g + 1 →
    (labels (linkRow n)).Pairwise fun x y => startPlace g x < startPlace g y
  | 0, _ => List.Pairwise.nil
  | n + 1, hn => by
    have hW := width_pos g
    have hd : (0 : ℝ) < 2 * g + 3 := by positivity
    have key : ∀ {a b : ℝ}, a < b →
      (1 / 4 + 3 / 4 * (a / (2 * g + 3))) / (3 * (g : ℝ) + 6) <
        (1 / 4 + 3 / 4 * (b / (2 * g + 3))) / (3 * g + 6) := fun {a b} h =>
      div_lt_div_of_pos_right (by linarith [div_lt_div_of_pos_right h hd]) hW
    rw [labels_linkRow_succ, List.pairwise_append]
    refine ⟨by simp only [List.pairwise_pair]; exact key (by linarith),
      pairwise_linkRow (Nat.le_of_succ_le hn), fun x hx y hy => ?_⟩
    obtain ⟨hy', hlt⟩ := labels_linkRow_mem.1 hy
    have : (y.2 : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    obtain ⟨f, j⟩ := y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rcases hy' with rfl | rfl <;> exact key (by linarith)

/-- The feet round the holes are in the order of their places. -/
theorem pairwise_holeRow : ∀ {n : ℕ},
    (labels (holeRow n)).Pairwise fun x y => endPlace g x < endPlace g y
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [labels_holeRow_succ, List.pairwise_append]
    refine ⟨pairwise_holeRow, by
      simp only [List.pairwise_pair]
      exact strictMono_cubePlace g (by simp only [endAbscissa]; linarith),
      fun x hx y hy => strictMono_cubePlace g ?_⟩
    obtain ⟨f, j⟩ := x
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (labels_holeRow_mem.1 hx).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> cases f <;> simp only [endAbscissa] <;> linarith

/-- All feet are in the order of their starts. -/
theorem pairwise_startPlace : (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).Pairwise
    fun x y => startPlace g x < startPlace g y := by
  refine List.pairwise_append.2 ⟨pairwise_linkRow le_rfl,
    (pairwise_holeRow (g := g) (n := g + 1)).imp_of_mem fun {x y} hx hy h => ?_,
    fun x hx y hy => ?_⟩
  · have hs : ∀ z ∈ labels (holeRow (g + 1)), startPlace g z = endPlace g z := fun z hz => by
      obtain ⟨f, j⟩ := z
      rcases (labels_holeRow_mem.1 hz).1 with rfl | rfl <;> rfl
    rwa [hs x hx, hs y hy]
  · obtain ⟨hx', h⟩ := labels_linkRow_mem.1 hx
    obtain ⟨f, j⟩ := y
    obtain ⟨hy', h'⟩ := labels_holeRow_mem.1 hy
    rcases hy' with rfl | rfl <;> exact startPlace_lt_endPlace hx' h h'

/-- All feet are in the order of their ends. -/
theorem pairwise_endPlace : ∀ {n : ℕ},
    (labels (slotRow n)).Pairwise fun x y => endPlace g x < endPlace g y
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [labels_slotRow_succ, List.pairwise_append]
    refine ⟨pairwise_endPlace, ?_, fun x hx y hy => strictMono_cubePlace g ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ h => h.elim⟩ <;>
        exact strictMono_cubePlace g (by simp only [endAbscissa]; linarith)
    · obtain ⟨f, j⟩ := x
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (labels_slotRow_mem.1 hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> cases f <;> simp only [endAbscissa] <;> linarith

/-- The rows without repetition. -/
theorem nodup_startRow : (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).Nodup :=
  (pairwise_startPlace (g := g)).imp fun h e => by subst e; exact lt_irrefl _ h

theorem nodup_slotRow (n : ℕ) : (labels (slotRow n)).Nodup :=
  (pairwise_endPlace (g := 0)).imp fun h e => by subst e; exact lt_irrefl _ h

/-- The row at the end has the feet of the row at the start. -/
theorem perm_slotRow :
    (labels (slotRow (g + 1))).Perm (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))) :=
  (List.perm_ext_iff_of_nodup (nodup_slotRow _) nodup_startRow).2 fun x => by
    rw [labels_slotRow_mem, labels_startRow_mem]

/-! ### Points at places -/

section Boundary

variable {C : Type u}

/-- A labelled point at a place of the centre line, framed towards the viewer. -/
def footPoint (pt : HoleFoot → C × Bool) (p : HoleFoot → ℝ) (x : HoleFoot) :
    (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, p x), (1, 0), pt x)

/-- The points of a list of labels at their places. -/
def footBoundary (pt : HoleFoot → C × Bool) (p : HoleFoot → ℝ) (l : List HoleFoot)
    (hp : ∀ x ∈ l, p x ∈ Ioo (0 : ℝ) 1) (hinj : InjOn p {x | x ∈ l}) : Boundary C where
  pts := footPoint pt p '' {x | x ∈ l}
  finite := l.finite_toSet.image _
  mem_openSquare := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨by norm_num [footPoint], by norm_num [footPoint]⟩, hp x hx⟩
  framing_ne_zero := by
    rintro _ ⟨x, -, rfl⟩ h
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst h)
  position_injective := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hinj hx hy (congrArg Prod.snd h :)]

variable {pt : HoleFoot → C × Bool} {p : HoleFoot → ℝ} {l : List HoleFoot}

theorem isCentred_of_pts {B : Boundary C} (h : B.pts = footPoint pt p '' {x | x ∈ l}) :
    B.IsCentred := by
  intro a ha
  rw [h] at ha
  obtain ⟨x, -, rfl⟩ := ha
  exact ⟨rfl, rfl⟩

/-- The points of a boundary at increasing places are listed by the list of their labels. -/
theorem pointList_of_pts {B : Boundary C} {l' : List HoleFoot}
    (h : B.pts = footPoint pt p '' {x | x ∈ l}) (hperm : ∀ x, x ∈ l' ↔ x ∈ l)
    (hsort : l'.Pairwise fun x y => p x < p y) : B.pointList = l'.map (footPoint pt p) := by
  refine (Boundary.eq_pointList B (List.pairwise_map.2 (hsort.imp fun h => Or.inl h))
    fun z => ?_).symm
  rw [h, List.mem_map]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (hperm x).1 hx, e⟩,
    fun ⟨x, hx, e⟩ => ⟨x, (hperm x).2 hx, e⟩⟩

end Boundary

end DefectTQFT.HandlebodyModel

end
