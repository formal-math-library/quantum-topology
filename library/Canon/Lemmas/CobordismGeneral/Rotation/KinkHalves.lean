import Canon.Lemmas.CobordismGeneral.Rotation.ArcOperations
import Canon.Lemmas.CobordismGeneral.Rotation.KinkProfile
import Canon.Lemmas.CobordismGeneral.Rotation.Levels
import Canon.Lemmas.CobordismGeneral.Rotation.Weights

/-!
# The kink and the folding of its two halves

The kink is an arc in `ℝ^2 × ℝ` whose last coordinate goes up, back down and up again, with a
frame that makes one negative turn while it does so.  Cut in the middle it consists of two halves:
above, a fold next to a straight arc; below, a straight arc next to a fold.  Each fold is the
start of a family that ends at a half of the round circle, with the frame turning at unit speed.

## Main definitions

* `CobordismGeneral.Rotation.FoldWeight`: the parameter of the folding family.
* `CobordismGeneral.Rotation.foldPiece`: the piece of the family over a window of parameters.
* `CobordismGeneral.Rotation.kink`, `upperHalf`, `lowerHalf`, `bands`: the tuples.

## Main results

* `CobordismGeneral.Rotation.kink_reindex_upper`, `kink_reindex_lower`: the halves of the kink.
* `CobordismGeneral.Rotation.upperHalf_middle`, `lowerHalf_middle`: their bands.
* `CobordismGeneral.Rotation.graph_foldPiece_spatial`: naturality in the simplex.
-/

open CategoryTheory Bundle HigherBord Real

open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

variable {n l m : ℕ}

/-! ### The folding family -/

/-- The parameter of the folding family: a smooth function on the extended simplex with values
between zero, the kink, and one, the circle. -/
structure FoldWeight (l : ℕ) where
  /-- The function. -/
  toFun : (Fin (l + 1) → ℝ) → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  mem : ∀ s : ExtSimplex l, toFun s.1 ∈ Set.Icc (0 : ℝ) 1

/-- A constant parameter. -/
def FoldWeight.const (l : ℕ) (c : Set.Icc (0 : ℝ) 1) : FoldWeight l :=
  ⟨fun _ => c, contDiff_const, fun _ => c.2⟩

/-- The parameter zero, that of the kink. -/
def FoldWeight.zero (l : ℕ) : FoldWeight l := .const l 0

/-- The parameter one, that of the circle. -/
def FoldWeight.one (l : ℕ) : FoldWeight l := .const l 1

/-- The weight of a vertex as a parameter. -/
def FoldWeight.ofVertex (i : Fin (l + 1)) : FoldWeight l :=
  ⟨weight i, contDiff_weight i, fun s => ⟨weight_nonneg i s.1, (sum_weight s).le.trans'
    (Finset.single_le_sum (fun j _ => weight_nonneg j s.1) (Finset.mem_univ i))⟩⟩

variable (w : FoldWeight l)

/-- The position in `ℝ^2` of the folding family. -/
def foldPos (p : ℝ × (Fin (l + 1) → ℝ)) : Fin 2 → ℝ :=
  arcPos (w.toFun p.2) p.1

/-- The height of the folding family. -/
def foldHeight (p : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  kinkMix (w.toFun p.2) p.1

/-- The angle of the folding family. -/
def foldAngle : C(ℝ × ExtSimplex l, ℝ) :=
  ⟨fun p => arcAngle (w.toFun p.2.1) p.1, by
    have h : Continuous fun p : ℝ × ExtSimplex l => w.toFun p.2.1 :=
      w.contDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub h).mul (kinkAngle.continuous.comp continuous_fst)).sub
      (h.mul continuous_fst)⟩

/-- The position is smooth. -/
theorem contDiff_foldPos : ContDiff ℝ ∞ (foldPos w) := by
  have h := w.contDiff.comp (contDiff_snd (E := ℝ) (F := Fin (l + 1) → ℝ))
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simp only [foldPos, arcPos]
    exact ((h.mul (contDiff_cos.comp contDiff_fst)).div_const 4).neg
  · simp only [foldPos, arcPos]
    exact (contDiff_const.sub h).mul contDiff_fst

/-- The height is smooth. -/
theorem contDiff_foldHeight : ContDiff ℝ ∞ (foldHeight w) :=
  ((contDiff_sin.comp contDiff_fst).div_const 4).add ((contDiff_const.sub
    (w.contDiff.comp contDiff_snd)).mul (contDiff_kinkBend.comp contDiff_fst))

/-- The derivative of the height along an arc. -/
theorem deriv_foldHeight (a : ℝ) (x : Fin (l + 1) → ℝ) :
    deriv (fun b => foldHeight w (b, x)) a =
      cos a / 4 + (1 - w.toFun x) * deriv kinkBend a :=
  deriv_kinkMix (w.toFun x) a

/-- The derivative of the position along an arc. -/
theorem deriv_foldPos (a : ℝ) (x : Fin (l + 1) → ℝ) :
    deriv (fun b => foldPos w (b, x)) a = ![w.toFun x * sin a / 4, 1 - w.toFun x] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · simpa [foldPos, arcPos, neg_div] using
      (((hasDerivAt_cos a).const_mul (w.toFun x)).div_const 4).fun_neg
  · simpa [foldPos, arcPos] using (hasDerivAt_id a).const_mul (1 - w.toFun x)

/-! ### Pieces over windows -/

/-- The conditions on a window of parameters and on intervals under which the folding family is a
family of arcs: over the box the parameters are bounded and the window is closed, the window lies
within a turn unless the family is the kink itself, and no interval of the first direction
contains one of the two turning values. -/
structure IsFoldWindow {k : Fin (n + 2) → ℕ} (I : ∀ i, IntSimplex (k i) l) (W : Set ℝ) : Prop where
  isOpen : IsOpen W
  bounded : ∃ C : ℝ, ∀ a ∈ W, ∀ s : ExtSimplex l, (I 0).a 0 s < foldHeight w (a, s.1) →
    foldHeight w (a, s.1) < (I 0).b (Fin.last (k 0)) s → |a| ≤ C
  closed : ∀ a ∈ closure W, ∀ s : ExtSimplex l, (I 0).a 0 s < foldHeight w (a, s.1) →
    foldHeight w (a, s.1) < (I 0).b (Fin.last (k 0)) s → a ∈ W
  turn : (∀ s : ExtSimplex l, w.toFun s.1 = 0) ∨
    ∃ c, W ⊆ Set.Ioo c (c + 2 * π) ∧ W ⊆ Set.Ioo (-(π / 2)) (5 * π / 2)
  avoid : ∀ j s x, (I 0).a j s ≤ x → x ≤ (I 0).b j s → x ≠ 1 / 4 ∧ x ≠ -(1 / 4)

variable {k : Fin (n + 2) → ℕ} {I : ∀ i, IntSimplex (k i) l}

/-- The piece of the folding family over a window. -/
def foldPiece {W : Set ℝ} (h : IsFoldWindow w I W) : ArcFamily I 2 where
  window := W
  pos := foldPos w
  height := foldHeight w
  angle := foldAngle w
  isOpen_window := h.isOpen
  contDiff_pos := contDiff_foldPos w
  contDiff_height := contDiff_foldHeight w
  bounded_pos := by
    obtain ⟨C, hC⟩ := h.bounded
    refine ⟨max C 1, fun a ha s hs i => ?_⟩
    obtain ⟨t, ht, hb⟩ := hs
    have hab : |a| ≤ C := hC a ha s (ht ▸ (hb 0).1) (ht ▸ (hb 0).2)
    have hw := w.mem s
    fin_cases i
    · have h1 : |w.toFun s.1| ≤ 1 := abs_le.2 ⟨by linarith [hw.1], hw.2⟩
      have h2 := mul_le_one₀ h1 (abs_nonneg _) (abs_cos_le_one a)
      simp [foldPos, arcPos, abs_div, abs_neg, abs_mul]
      right
      linarith
    · have h1 : |1 - w.toFun s.1| ≤ 1 :=
        abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have h2 := mul_le_of_le_one_left (abs_nonneg a) h1
      simp [foldPos, arcPos, abs_mul]
      left
      linarith
  bounded_parameter _ := h.bounded.imp fun _ hC a ha s _ ⟨_, ht, hb⟩ =>
    hC a ha s (ht ▸ (hb 0).1) (ht ▸ (hb 0).2)
  mem_window a ha s := fun ⟨_, ht, hb⟩ => h.closed a ha s (ht ▸ (hb 0).1) (ht ▸ (hb 0).2)
  injOn a ha b hb s hp hh := by
    rcases eq_or_ne (w.toFun s.1) 1 with h1 | h1
    · obtain ⟨c, hc, -⟩ := h.turn.resolve_left fun h0 => by simp [h0 s] at h1
      have hcos := congrFun hp 0
      simp [foldPos, arcPos, h1] at hcos
      simp [foldHeight, kinkMix, h1] at hh
      obtain ⟨q, hq⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj (θ := a) (ψ := b) (by linarith) (by linarith))
      have hlt : |(a - b)| < 2 * π := abs_sub_lt_iff.2
        ⟨by linarith [(hc ha).2, (hc hb).1], by linarith [(hc hb).2, (hc ha).1]⟩
      rw [hq, abs_mul, abs_of_pos two_pi_pos] at hlt
      have hq0 : q = 0 := by
        by_contra hq0
        have : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
        nlinarith [pi_pos]
      simp [hq0] at hq
      linarith
    · have h2 := congrFun hp 1
      simp [foldPos, arcPos, sub_eq_zero, h1.symm] at h2
      exact h2
  immersion a _ s h0 := by
    rw [deriv_foldPos, deriv_foldHeight] at h0
    have hp1 := congrFun (congrArg Prod.fst h0) 1
    simp at hp1
    have hp0 := congrFun (congrArg Prod.fst h0) 0
    have hh := congrArg Prod.snd h0
    simp [← sub_eq_zero.1 hp1] at hp0 hh
    have := sin_sq_add_cos_sq a
    simp [hp0, hh] at this
  cut j a ha s h1 h2 := by
    have hne := h.avoid j s _ h1 h2
    refine deriv_kinkMix_ne_zero (w.mem s).2 ?_ (fun e => hne.1 ?_) fun e => hne.2 ?_
    · exact h.turn.imp (fun h0 => h0 s) fun ⟨_, _, hc⟩ => hc ha
    · rw [e]; exact kinkMix_pi_div_two _
    · rw [e]; exact kinkMix_three_pi_div_two _

/-- Pieces on equal intervals with the same window have the same graph. -/
theorem graph_foldPiece_congr {W : Set ℝ} {J : ∀ i, IntSimplex (k i) l} (hI : I = J)
    (h : IsFoldWindow w I W) (h' : IsFoldWindow w J W) :
    (foldPiece w h).graph = (foldPiece w h').graph := by
  subst hI
  rfl

/-- A piece cut down to selected intervals is the union of pieces whose windows make up its
window over the smaller box. -/
theorem graph_foldPiece_reindex {ι : Sort*} {k' : Fin (n + 2) → ℕ}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) {W : Set ℝ} {W' : ι → Set ℝ}
    (h : IsFoldWindow w I W) (h' : ∀ i, IsFoldWindow w (fun i => (I i).reindex (g i)) (W' i))
    (hW : ∀ a, ∀ s : ExtSimplex l, (I 0).a (g 0 0) s < foldHeight w (a, s.1) →
      foldHeight w (a, s.1) < (I 0).b (g 0 (Fin.last (k' 0))) s →
        (a ∈ W ↔ ∃ i, a ∈ W' i)) :
    ((foldPiece w h).reindex g).graph = ⋃ i, (foldPiece w (h' i)).graph :=
  ArcFamily.graph_eq_iUnion (B := (foldPiece w h).reindex g)
    (A := fun i => foldPiece w (h' i)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a s ⟨_, ht, hb⟩ => hW a s (lt_of_lt_of_eq (hb 0).1 ht) (lt_of_eq_of_lt ht.symm (hb 0).2)

/-- A piece over the vertices of a simplex pulls back to the piece at the pulled back weight. -/
theorem graph_foldPiece_spatial (f : Fin (m + 1) → Fin (l + 1)) {W : Set ℝ} {w' : FoldWeight m}
    {J : ∀ i, IntSimplex (k i) m} (hI : (fun i => (I i).spatial f) = J) (h : IsFoldWindow w I W)
    (h' : IsFoldWindow w' J W)
    (hw : ∀ s : ExtSimplex m, w.toFun (ExtSimplex.map f s).1 = w'.toFun s.1) :
    GraphInf.map f ⁻¹' (foldPiece w h).graph = (foldPiece w' h').graph := by
  subst hI
  rw [← ArcFamily.graph_spatial]
  refine ArcFamily.graph_eq_of_translation 0 (fun a s _ => by rw [add_zero]; rfl)
    fun a _ _ s => ?_
  have hs : w.toFun (ExtSimplex.pushforward f s.1) = w'.toFun s.1 := hw s
  refine ⟨Filter.Eventually.of_forall fun b => ?_, Filter.Eventually.of_forall fun b => ?_, ?_⟩
  · show foldPos w (b, ExtSimplex.pushforward f s.1) = foldPos w' (b + 0, s.1)
    simp only [foldPos, arcPos, hs, add_zero]
  · show foldHeight w (b, ExtSimplex.pushforward f s.1) = foldHeight w' (b + 0, s.1)
    simp only [foldHeight, hs, add_zero]
  · show planeRotation n (foldAngle w (a, ExtSimplex.map f s)) =
      planeRotation n (foldAngle w' (a + 0, s))
    show planeRotation n (arcAngle (w.toFun (ExtSimplex.map f s).1) a) =
      planeRotation n (arcAngle (w'.toFun s.1) (a + 0))
    rw [hw s, add_zero]

/-- A window inside the range of one turn, whose ends have heights outside the box. -/
theorem isFoldWindow_Ioo {c d : ℝ} (hc : -(π / 2) ≤ c) (hcd : c < d) (hd : d ≤ 5 * π / 2)
    (hlen : d ≤ c + 2 * π)
    (hends : ∀ s : ExtSimplex l, ∀ e, e = c ∨ e = d → foldHeight w (e, s.1) ≤ (I 0).a 0 s ∨
      (I 0).b (Fin.last (k 0)) s ≤ foldHeight w (e, s.1))
    (havoid : ∀ j s x, (I 0).a j s ≤ x → x ≤ (I 0).b j s → x ≠ 1 / 4 ∧ x ≠ -(1 / 4)) :
    IsFoldWindow w I (Set.Ioo c d) where
  isOpen := isOpen_Ioo
  bounded := ⟨5 * π / 2, fun a ha _ _ _ =>
    abs_le.2 ⟨by linarith [ha.1, pi_pos], by linarith [ha.2]⟩⟩
  closed a ha s h1 h2 := by
    rw [closure_Ioo hcd.ne] at ha
    refine ⟨lt_of_le_of_ne ha.1 fun e => ?_, lt_of_le_of_ne ha.2 fun e => ?_⟩
    · rcases hends s a (Or.inl e.symm) with h | h <;> linarith
    · rcases hends s a (Or.inr e) with h | h <;> linarith
  turn := Or.inr ⟨c, Set.Ioo_subset_Ioo le_rfl hlen, Set.Ioo_subset_Ioo hc hd⟩
  avoid := havoid

/-- The height at the outer ends of the windows of the bands. -/
theorem foldHeight_outer_ends (s : ExtSimplex l) :
    foldHeight w (-(π / 2), s.1) ≤ -(1 / 4) ∧ 1 / 4 ≤ foldHeight w (5 * π / 2, s.1) := by
  constructor
  · refine (kinkMix_le (w.mem s).2 (by linarith [pi_pos])).trans ?_
    rw [sin_neg, sin_pi_div_two]
    norm_num
  · refine le_trans ?_ (le_kinkMix (w.mem s).2 (by positivity))
    rw [show 5 * π / 2 = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two]

/-- The positions of two pieces agree coordinate by coordinate. -/
theorem foldPos_eq_iff {v : FoldWeight l} {a b : ℝ} {x : Fin (l + 1) → ℝ} :
    foldPos w (a, x) = foldPos v (b, x) ↔ w.toFun x * cos a = v.toFun x * cos b ∧
      (1 - w.toFun x) * a = (1 - v.toFun x) * b := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [foldPos, arcPos] at h0 h1
    exact ⟨by linarith, h1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [foldPos, arcPos, h0, h1]

/-! ### The intervals of the halves and of the bands -/

/-- The intervals of the upper half. -/
abbrev upperIntervals (n l : ℕ) (i : Fin (n + 2)) : IntSimplex (circleLevel n i) l :=
  (cutIntervals n l i).reindex (pairFace n 0 i)

/-- The intervals of the lower half. -/
abbrev lowerIntervals (n l : ℕ) (i : Fin (n + 2)) : IntSimplex (circleLevel n i) l :=
  (cutIntervals n l i).reindex (pairFace n 2 i)

/-- The intervals of the bands. -/
abbrev bandIntervals (n l : ℕ) (i : Fin (n + 2)) : IntSimplex 0 l :=
  (upperIntervals n l i).reindex (endFace n 0 i)

/-- The middle interval is the last one of the lower half. -/
theorem lowerIntervals_end (n l : ℕ) :
    (fun i => (lowerIntervals n l i).reindex (endFace n 1 i)) = bandIntervals n l := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- No interval of the cut circle contains one of the turning values. -/
theorem middleIntervals_avoid (j : Fin 3) (s : ExtSimplex l) (x : ℝ)
    (h₁ : (middleIntervals l).a j s ≤ x) (h₂ : x ≤ (middleIntervals l).b j s) :
    x ≠ 1 / 4 ∧ x ≠ -(1 / 4) := by
  fin_cases j <;> simp [middleIntervals] at h₁ h₂ <;> constructor <;> intro hx <;> linarith

/-! ### The pieces -/

/-- The whole kink. -/
theorem isFoldWindow_univ : IsFoldWindow (FoldWeight.zero l) (cutIntervals n l) Set.univ where
  isOpen := isOpen_univ
  bounded := ⟨2 * π + 3, fun a _ s h1 h2 => by
    change (-1 : ℝ) < kinkHeight a at h1
    change kinkHeight a < 1 at h2
    refine abs_le.2 ⟨?_, ?_⟩
    · rcases le_or_gt a (-1) with h | h
      · linarith [kinkHeight_le h, pi_pos]
      · linarith [pi_pos]
    · rcases le_or_gt (2 * π + 1) a with h | h
      · linarith [le_kinkHeight h]
      · linarith⟩
  closed a _ _ _ _ := trivial
  turn := Or.inl fun _ => rfl
  avoid := middleIntervals_avoid

/-- The fold of the upper half. -/
theorem isFoldWindow_upper :
    IsFoldWindow w (upperIntervals n l) (Set.Ioo (-(π / 2)) (3 * π / 2)) := by
  refine isFoldWindow_Ioo w le_rfl (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith) (fun s e he => Or.inl ?_) fun j => middleIntervals_avoid (pairFace n 0 0 j)
  show foldHeight w (e, s.1) ≤ -1 / 16
  rcases he with rfl | rfl
  · linarith [(foldHeight_outer_ends w s).1]
  · rw [foldHeight, kinkMix_three_pi_div_two]
    norm_num

/-- The fold of the lower half. -/
theorem isFoldWindow_lower :
    IsFoldWindow w (lowerIntervals n l) (Set.Ioo (π / 2) (5 * π / 2)) := by
  refine isFoldWindow_Ioo w (by linarith [pi_pos]) (by linarith [pi_pos]) le_rfl
    (by linarith) (fun s e he => Or.inr ?_) fun j => middleIntervals_avoid (pairFace n 2 0 j)
  show 1 / 16 ≤ foldHeight w (e, s.1)
  rcases he with rfl | rfl
  · rw [foldHeight, kinkMix_pi_div_two]
    norm_num
  · linarith [(foldHeight_outer_ends w s).2]

/-- The straight arc of the upper half. -/
theorem isFoldWindow_high :
    IsFoldWindow (FoldWeight.zero l) (upperIntervals n l) (Set.Ioi (3 * π / 2)) where
  isOpen := isOpen_Ioi
  bounded := ⟨2 * π + 3, fun a ha s _ h2 => by
    change kinkHeight a < 1 at h2
    have ha' : 3 * π / 2 < a := ha
    refine abs_le.2 ⟨by linarith [pi_pos], ?_⟩
    rcases le_or_gt (2 * π + 1) a with h | h
    · linarith [le_kinkHeight h]
    · linarith⟩
  closed a ha s h1 _ := by
    rw [closure_Ioi] at ha
    refine lt_of_le_of_ne (Set.mem_Ici.1 ha) fun e => ?_
    change -1 / 16 < kinkHeight a at h1
    rw [← e, kinkHeight, kinkMix_three_pi_div_two] at h1
    linarith
  turn := Or.inl fun _ => rfl
  avoid j := middleIntervals_avoid (pairFace n 0 0 j)

/-- The straight arc of the lower half. -/
theorem isFoldWindow_low :
    IsFoldWindow (FoldWeight.zero l) (lowerIntervals n l) (Set.Iio (π / 2)) where
  isOpen := isOpen_Iio
  bounded := ⟨2 * π + 3, fun a ha s h1 _ => by
    change -1 < kinkHeight a at h1
    have ha' : a < π / 2 := ha
    refine abs_le.2 ⟨?_, by linarith [pi_pos]⟩
    rcases le_or_gt a (-1) with h | h
    · linarith [kinkHeight_le h, pi_pos]
    · linarith [pi_pos]⟩
  closed a ha s _ h2 := by
    rw [closure_Iio] at ha
    refine lt_of_le_of_ne (Set.mem_Iic.1 ha) fun e => ?_
    change kinkHeight a < 1 / 16 at h2
    rw [e, kinkHeight, kinkMix_pi_div_two] at h2
    linarith
  turn := Or.inl fun _ => rfl
  avoid j := middleIntervals_avoid (pairFace n 2 0 j)

/-- The windows of the three bands. -/
def bandWindow : Fin 3 → Set ℝ :=
  ![Set.Ioo (-(π / 2)) (π / 2), Set.Ioo (π / 2) (3 * π / 2),
    Set.Ioo (3 * π / 2) (5 * π / 2)]

/-- The bands. -/
theorem isFoldWindow_band (i : Fin 3) :
    IsFoldWindow w (bandIntervals n l) (bandWindow i) := by
  have hav := fun j => middleIntervals_avoid (l := l) (pairFace n 0 0 (endFace n 0 0 j))
  have h₀ := foldHeight_outer_ends w
  have hpi := pi_pos
  fin_cases i
  · refine isFoldWindow_Ioo w le_rfl (by linarith) (by linarith) (by linarith)
      (fun s e he => ?_) hav
    show foldHeight w (e, s.1) ≤ -1 / 16 ∨ 1 / 16 ≤ foldHeight w (e, s.1)
    rcases he with rfl | rfl
    · exact Or.inl (by linarith [(h₀ s).1])
    · exact Or.inr (by rw [foldHeight, kinkMix_pi_div_two]; norm_num)
  · refine isFoldWindow_Ioo w (by linarith) (by linarith) (by linarith) (by linarith)
      (fun s e he => ?_) hav
    show foldHeight w (e, s.1) ≤ -1 / 16 ∨ 1 / 16 ≤ foldHeight w (e, s.1)
    rcases he with rfl | rfl
    · exact Or.inr (by rw [foldHeight, kinkMix_pi_div_two]; norm_num)
    · exact Or.inl (by rw [foldHeight, kinkMix_three_pi_div_two]; norm_num)
  · refine isFoldWindow_Ioo w (by linarith) (by linarith) le_rfl (by linarith)
      (fun s e he => ?_) hav
    show foldHeight w (e, s.1) ≤ -1 / 16 ∨ 1 / 16 ≤ foldHeight w (e, s.1)
    rcases he with rfl | rfl
    · exact Or.inl (by rw [foldHeight, kinkMix_three_pi_div_two]; norm_num)
    · exact Or.inr (by linarith [(h₀ s).2])

/-- The arc of the kink. -/
def kinkArc (n l : ℕ) : ArcFamily (cutIntervals n l) 2 :=
  foldPiece (FoldWeight.zero l) isFoldWindow_univ

/-- The fold of the upper half at a weight. -/
def upperFold (n : ℕ) (w : FoldWeight l) : ArcFamily (upperIntervals n l) 2 :=
  foldPiece w (isFoldWindow_upper w)

/-- The fold of the lower half at a weight. -/
def lowerFold (n : ℕ) (w : FoldWeight l) : ArcFamily (lowerIntervals n l) 2 :=
  foldPiece w (isFoldWindow_lower w)

/-- The straight arc next to the fold of the upper half. -/
def highArc (n l : ℕ) : ArcFamily (upperIntervals n l) 2 :=
  foldPiece (FoldWeight.zero l) isFoldWindow_high

/-- The straight arc next to the fold of the lower half. -/
def lowArc (n l : ℕ) : ArcFamily (lowerIntervals n l) 2 :=
  foldPiece (FoldWeight.zero l) isFoldWindow_low

/-- A band at a weight. -/
def band (n : ℕ) (w : FoldWeight l) (i : Fin 3) : ArcFamily (bandIntervals n l) 2 :=
  foldPiece w (isFoldWindow_band w i)

/-! ### The faces -/

/-- The upper part of the kink is its fold and its straight arc. -/
theorem kinkArc_upper (n l : ℕ) :
    ((kinkArc n l).reindex (pairFace n 0)).graph =
      (upperFold n (FoldWeight.zero l)).graph ∪ (highArc n l).graph := by
  have h := graph_foldPiece_reindex (FoldWeight.zero l) (pairFace n 0) isFoldWindow_univ
    (W' := fun b : Bool => if b then Set.Ioo (-(π / 2)) (3 * π / 2) else Set.Ioi (3 * π / 2))
    (fun b => match b with
      | true => isFoldWindow_upper _
      | false => isFoldWindow_high) fun a s h1 h2 => ?_
  · rw [Set.iUnion, iSup_bool_eq] at h
    exact h
  · change -1 / 16 < kinkHeight a at h1
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    rcases lt_trichotomy a (3 * π / 2) with h | h | h
    · refine ⟨true, ?_, h⟩
      by_contra hl
      linarith [kinkHeight_le (a := a) (by linarith [pi_gt_three]), pi_gt_three]
    · rw [h, kinkHeight, kinkMix_three_pi_div_two] at h1
      linarith
    · exact ⟨false, h⟩

/-- The lower part of the kink is its straight arc and its fold. -/
theorem kinkArc_lower (n l : ℕ) :
    ((kinkArc n l).reindex (pairFace n 2)).graph =
      (lowArc n l).graph ∪ (lowerFold n (FoldWeight.zero l)).graph := by
  have h := graph_foldPiece_reindex (FoldWeight.zero l) (pairFace n 2) isFoldWindow_univ
    (W' := fun b : Bool => if b then Set.Iio (π / 2) else Set.Ioo (π / 2) (5 * π / 2))
    (fun b => match b with
      | true => isFoldWindow_low
      | false => isFoldWindow_lower _) fun a s h1 h2 => ?_
  · rw [Set.iUnion, iSup_bool_eq] at h
    exact h
  · change kinkHeight a < 1 / 16 at h2
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    rcases lt_trichotomy a (π / 2) with h | h | h
    · exact ⟨true, h⟩
    · rw [h, kinkHeight, kinkMix_pi_div_two] at h2
      linarith
    · refine ⟨false, h, ?_⟩
      by_contra hr
      linarith [le_kinkHeight (a := a) (by linarith [pi_gt_three]), pi_gt_three]

/-- In the middle the upper fold consists of the first two bands. -/
theorem upperFold_middle :
    ((upperFold n w).reindex (endFace n 0)).graph = (band n w 0).graph ∪ (band n w 1).graph := by
  have h := graph_foldPiece_reindex w (endFace n 0) (isFoldWindow_upper w)
    (W' := fun b : Bool => bandWindow (if b then 0 else 1))
    (fun b => isFoldWindow_band w _) fun a s h1 h2 => ?_
  · rw [Set.iUnion, iSup_bool_eq] at h
    exact h
  · change foldHeight w (a, s.1) < 1 / 16 at h2
    refine ⟨fun ha => ?_, fun ⟨b, hb⟩ => ?_⟩
    · rcases lt_trichotomy a (π / 2) with h | h | h
      · exact ⟨true, ha.1, h⟩
      · rw [foldHeight, h, kinkMix_pi_div_two] at h2
        linarith
      · exact ⟨false, h, ha.2⟩
    · cases b
      · exact ⟨by linarith [hb.1, pi_pos], hb.2⟩
      · exact ⟨hb.1, by linarith [hb.2, pi_pos]⟩

/-- In the middle the lower fold consists of the last two bands. -/
theorem lowerFold_middle :
    ((lowerFold n w).reindex (endFace n 1)).graph = (band n w 1).graph ∪ (band n w 2).graph := by
  have hw : ∀ i, IsFoldWindow w (fun j => (lowerIntervals n l j).reindex (endFace n 1 j))
      (bandWindow i) := fun i => (lowerIntervals_end n l).symm ▸ isFoldWindow_band w i
  have h := graph_foldPiece_reindex w (endFace n 1) (isFoldWindow_lower w)
    (W' := fun b : Bool => bandWindow (if b then 1 else 2)) (fun b => hw _) fun a s h1 h2 => ?_
  · rw [Set.iUnion, iSup_bool_eq] at h
    refine h.trans (congrArg₂ (· ∪ ·) ?_ ?_) <;>
      exact graph_foldPiece_congr w (lowerIntervals_end n l) _ _
  · change -1 / 16 < foldHeight w (a, s.1) at h1
    refine ⟨fun ha => ?_, fun ⟨b, hb⟩ => ?_⟩
    · rcases lt_trichotomy a (3 * π / 2) with h | h | h
      · exact ⟨true, ha.1, h⟩
      · rw [foldHeight, h, kinkMix_three_pi_div_two] at h1
        linarith
      · exact ⟨false, h, ha.2⟩
    · cases b
      · exact ⟨by linarith [hb.1, pi_pos], hb.2⟩
      · exact ⟨hb.1, by linarith [hb.2, pi_pos]⟩

/-- In the middle the straight arc of the upper half is the last band. -/
theorem highArc_middle :
    ((highArc n l).reindex (endFace n 0)).graph = (band n (FoldWeight.zero l) 2).graph := by
  have h := graph_foldPiece_reindex (FoldWeight.zero l) (endFace n 0) isFoldWindow_high
    (W' := fun _ : Unit => bandWindow 2) (fun _ => isFoldWindow_band _ _) fun a s h1 h2 => ?_
  · rw [Set.iUnion_const] at h
    exact h
  · change kinkHeight a < 1 / 16 at h2
    refine ⟨fun ha => ⟨(), ha, ?_⟩, fun ⟨_, hb⟩ => hb.1⟩
    by_contra hr
    linarith [le_kinkHeight (a := a) (by linarith [pi_gt_three]), pi_gt_three]

/-- In the middle the straight arc of the lower half is the first band. -/
theorem lowArc_middle :
    ((lowArc n l).reindex (endFace n 1)).graph = (band n (FoldWeight.zero l) 0).graph := by
  have hw : IsFoldWindow (FoldWeight.zero l)
      (fun j => (lowerIntervals n l j).reindex (endFace n 1 j)) (bandWindow 0) :=
    (lowerIntervals_end n l).symm ▸ isFoldWindow_band _ _
  have h := graph_foldPiece_reindex (FoldWeight.zero l) (endFace n 1) isFoldWindow_low
    (W' := fun _ : Unit => bandWindow 0) (fun _ => hw) fun a s h1 h2 => ?_
  · rw [Set.iUnion_const] at h
    exact h.trans (graph_foldPiece_congr _ (lowerIntervals_end n l) _ _)
  · change -1 / 16 < kinkHeight a at h1
    refine ⟨fun ha => ⟨(), ?_, ha⟩, fun ⟨_, hb⟩ => hb.2⟩
    by_contra hl
    linarith [kinkHeight_le (a := a) (by linarith [pi_gt_three]), pi_gt_three]

/-- The upper fold does not reach the last interval. -/
theorem upperFold_end : ((upperFold n w).reindex (endFace n 1)).graph = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z => ?_
  rintro ⟨a, ha, t, v, s, τ, hb, ht, -, -⟩
  change t 0 = foldHeight w (a, s.1) at ht
  have h1 : 1 / 2 < t 0 := (hb 0).1
  have h2 : t 0 ≤ sin a / 4 :=
    ht.le.trans (kinkMix_le (w.mem s).2 (by linarith [ha.2, pi_pos]))
  linarith [sin_le_one a]

/-- The lower fold does not reach the first interval. -/
theorem lowerFold_end : ((lowerFold n w).reindex (endFace n 0)).graph = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z => ?_
  rintro ⟨a, ha, t, v, s, τ, hb, ht, -, -⟩
  change t 0 = foldHeight w (a, s.1) at ht
  have h1 : t 0 < -1 / 2 := (hb 0).2
  have h2 : sin a / 4 ≤ t 0 :=
    (le_kinkMix (w.mem s).2 (by linarith [ha.1, pi_pos])).trans ht.ge
  linarith [neg_one_le_sin a]

/-! ### The tuples -/

/-- The kink, a cell at the index `(2, 0, …, 0)`. -/
def kink (n l : ℕ) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1 (cutLevel n) l :=
  ArcFamily.tuple ![kinkArc n l] (ArcFamily.areDisjoint_of_subsingleton _)

/-- The fold and the straight arc of the upper half are disjoint. -/
theorem areDisjoint_upperHalf : ArcFamily.AreDisjoint ![upperFold n w, highArc n l] := by
  have key : ∀ a ∈ Set.Ioo (-(π / 2)) (3 * π / 2), ∀ b ∈ Set.Ioi (3 * π / 2),
      ∀ s : ExtSimplex l, foldPos w (a, s.1) ≠ foldPos (FoldWeight.zero l) (b, s.1) := by
    intro a ha b hb s he
    obtain ⟨-, h⟩ := (foldPos_eq_iff w).1 he
    change (1 - w.toFun s.1) * a = (1 - 0) * b at h
    have hb' : 3 * π / 2 < b := hb
    obtain ⟨h0, h1⟩ := w.mem s
    rcases le_or_gt a 0 with hl | hl
    · nlinarith [pi_pos]
    · nlinarith [ha.2]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact fun a ha b hb s _ _ => key a ha b hb s
  · exact fun a ha b hb s _ _ => (key b hb a ha s).symm
  · exact absurd rfl hij

/-- The cosine vanishes only at `3π/2` between `π/2` and `5π/2`. -/
theorem eq_of_cos_eq_zero {b : ℝ} (h₀ : π / 2 < b) (h₁ : b < 5 * π / 2) (h : cos b = 0) :
    b = 3 * π / 2 := by
  rcases lt_trichotomy b (3 * π / 2) with hl | hl | hl
  · exact absurd h (cos_neg_of_pi_div_two_lt_of_lt h₀ (by linarith)).ne
  · exact hl
  · have hc : 0 < cos (b - 2 * π) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [cos_sub_two_pi] at hc
    linarith

/-- The straight arc and the fold of the lower half are disjoint. -/
theorem areDisjoint_lowerHalf : ArcFamily.AreDisjoint ![lowArc n l, lowerFold n w] := by
  have key : ∀ a ∈ Set.Iio (π / 2), ∀ b ∈ Set.Ioo (π / 2) (5 * π / 2), ∀ s : ExtSimplex l,
      foldHeight (FoldWeight.zero l) (a, s.1) = foldHeight w (b, s.1) →
      foldPos (FoldWeight.zero l) (a, s.1) ≠ foldPos w (b, s.1) := by
    intro a ha b hb s hh he
    obtain ⟨hc, h⟩ := (foldPos_eq_iff _).1 he
    change (0 : ℝ) * cos a = w.toFun s.1 * cos b at hc
    change (1 - 0) * a = (1 - w.toFun s.1) * b at h
    have ha' : a < π / 2 := ha
    rcases eq_or_ne (w.toFun s.1) 0 with h0 | h0
    · rw [h0] at h
      linarith [hb.1]
    · have hb3 := eq_of_cos_eq_zero hb.1 hb.2
        ((mul_eq_zero.1 (by linarith)).resolve_left h0)
      have hpos : 0 ≤ a := by nlinarith [(w.mem s).2, hb.1, pi_pos]
      change kinkHeight a = kinkMix (w.toFun s.1) b at hh
      rw [hb3, kinkMix_three_pi_div_two, kinkHeight, kinkMix_of_mem hpos (by linarith)] at hh
      linarith [sin_nonneg_of_nonneg_of_le_pi hpos (by linarith)]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact fun a ha b hb s _ hh => key a ha b hb s hh
  · exact fun a ha b hb s _ hh => (key b hb a ha s hh.symm).symm
  · exact absurd rfl hij

/-- The upper half at a weight, a pair at the index `(1, 0, …, 0)`. -/
def upperHalf (n : ℕ) (w : FoldWeight l) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 2 (circleLevel n) l :=
  ArcFamily.tuple ![upperFold n w, highArc n l] (areDisjoint_upperHalf w)

/-- The lower half at a weight, a pair at the index `(1, 0, …, 0)`. -/
def lowerHalf (n : ℕ) (w : FoldWeight l) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 2 (circleLevel n) l :=
  ArcFamily.tuple ![lowArc n l, lowerFold n w] (areDisjoint_lowerHalf w)

/-- The three bands are disjoint as long as the outer two are not both on the circle. -/
theorem areDisjoint_bands (u v x : FoldWeight l)
    (hux : ∀ s : ExtSimplex l, u.toFun s.1 = 0 ∨ x.toFun s.1 = 0) :
    ArcFamily.AreDisjoint ![band n u 0, band n v 1, band n x 2] := by
  have hcos0 : ∀ a ∈ bandWindow 0, 0 < cos a := fun a ha => cos_pos_of_mem_Ioo ha
  have hcos1 : ∀ a ∈ bandWindow 1, cos a < 0 := fun a ha =>
    cos_neg_of_pi_div_two_lt_of_lt ha.1 (ha.2.trans_le (by linarith))
  have hcos2 : ∀ a ∈ bandWindow 2, 0 < cos a := fun a ha => by
    have : 0 < cos (a - 2 * π) :=
      cos_pos_of_mem_Ioo ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rwa [cos_sub_two_pi] at this
  have opp : ∀ (p q : FoldWeight l) (a b : ℝ) (s : ExtSimplex l), 0 < cos a → cos b < 0 →
      a ≠ b → foldPos p (a, s.1) ≠ foldPos q (b, s.1) := by
    intro p q a b s ha hb hab he
    obtain ⟨hc, h⟩ := (foldPos_eq_iff p).1 he
    have hp := (p.mem s).1
    have hq := (q.mem s).1
    have hp0 : p.toFun s.1 = 0 := by
      by_contra h0
      have : 0 < p.toFun s.1 := lt_of_le_of_ne hp (Ne.symm h0)
      nlinarith
    rw [hp0, zero_mul] at hc
    have hq0 : q.toFun s.1 = 0 := (mul_eq_zero.1 hc.symm).resolve_right hb.ne
    rw [hp0, hq0] at h
    exact hab (by linarith)
  have same : ∀ a ∈ bandWindow 0, ∀ b ∈ bandWindow 2, ∀ s : ExtSimplex l,
      foldPos u (a, s.1) ≠ foldPos x (b, s.1) := by
    intro a ha b hb s he
    obtain ⟨hc, h⟩ := (foldPos_eq_iff u).1 he
    have ca := hcos0 a ha
    have cb := hcos2 b hb
    have h0 : u.toFun s.1 = 0 ∧ x.toFun s.1 = 0 := by
      rcases hux s with h0 | h0 <;> simp [h0, ca.ne', cb.ne'] at hc <;> simp_all
    rw [h0.1, h0.2] at h
    linarith [ha.2, hb.1, pi_pos]
  have h01 : ∀ a ∈ bandWindow 0, ∀ b ∈ bandWindow 1, a ≠ b := fun a ha b hb e => by
    linarith [ha.2, hb.1]
  have h21 : ∀ a ∈ bandWindow 2, ∀ b ∈ bandWindow 1, a ≠ b := fun a ha b hb e => by
    linarith [ha.1, hb.2]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact fun a ha b hb s _ _ => opp _ _ a b s (hcos0 a ha) (hcos1 b hb) (h01 a ha b hb)
  · exact fun a ha b hb s _ _ => same a ha b hb s
  · exact fun a ha b hb s _ _ => (opp _ _ b a s (hcos0 b hb) (hcos1 a ha) (h01 b hb a ha)).symm
  · exact absurd rfl hij
  · exact fun a ha b hb s _ _ => (opp _ _ b a s (hcos2 b hb) (hcos1 a ha) (h21 b hb a ha)).symm
  · exact fun a ha b hb s _ _ => (same b hb a ha s).symm
  · exact fun a ha b hb s _ _ => opp _ _ a b s (hcos2 a ha) (hcos1 b hb) (h21 a ha b hb)
  · exact absurd rfl hij

/-- The three bands at their weights, a triple of objects. -/
def bands (n : ℕ) (u v x : FoldWeight l)
    (hux : ∀ s : ExtSimplex l, u.toFun s.1 = 0 ∨ x.toFun s.1 = 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 3
      (fun _ => 0) l :=
  ArcFamily.tuple ![band n u 0, band n v 1, band n x 2] (areDisjoint_bands u v x hux)

/-- A union over the fibre of the one point other than the base point. -/
theorem iUnion_pair {α : Type*} (f : Fin 3 → Fin 2) (hf : ∀ β : Fin 2, f β.succ = 1)
    (j : Fin 1) (A : Fin 2 → Set α) :
    (⋃ β : Fin 2, ⋃ (_ : f β.succ = j.succ), A β) = A 0 ∪ A 1 := by
  ext z
  simp [hf, Fin.fin_one_eq_zero j, Fin.exists_fin_two]

/-- The upper part of the kink is the union of the upper half. -/
theorem kink_reindex_upper (f : Fin 3 → Fin 2) (hf : ∀ β : Fin 2, f β.succ = 1) :
    (kink n l).reindex (pairFace n 0) = (upperHalf n (FoldWeight.zero l)).gamma f := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  exact ((kinkArc n l).graph_reindex (pairFace n 0)).symm.trans
    ((kinkArc_upper n l).trans (iUnion_pair f hf 0
      fun β => (![upperFold n (FoldWeight.zero l), highArc n l] β).graph).symm)

/-- The lower part of the kink is the union of the lower half. -/
theorem kink_reindex_lower (f : Fin 3 → Fin 2) (hf : ∀ β : Fin 2, f β.succ = 1) :
    (kink n l).reindex (pairFace n 2) = (lowerHalf n (FoldWeight.zero l)).gamma f := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  exact ((kinkArc n l).graph_reindex (pairFace n 2)).symm.trans
    ((kinkArc_lower n l).trans (iUnion_pair f hf 0
      fun β => (![lowArc n l, lowerFold n (FoldWeight.zero l)] β).graph).symm)

/-- The middle of the upper half: the first two bands go to the fold, the last to the arc. -/
theorem upperHalf_middle (g : Fin 4 → Fin 3) (h₀ : g 1 = 1) (h₁ : g 2 = 1) (h₂ : g 3 = 2) :
    (upperHalf n w).reindex (endFace n 0) =
      (bands n w w (FoldWeight.zero l) fun _ => Or.inr rfl).gamma g := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  refine ((![upperFold n w, highArc n l] j).graph_reindex (endFace n 0)).symm.trans ?_
  fin_cases j
  · refine (upperFold_middle w).trans (Set.ext fun z => ?_)
    simp [StableStrTuple.gamma, bands, ArcFamily.tuple, Fin.exists_fin_succ, h₀, h₁, h₂]
  · refine highArc_middle.trans (Set.ext fun z => ?_)
    simp [StableStrTuple.gamma, bands, ArcFamily.tuple, Fin.exists_fin_succ, h₀, h₁, h₂]

/-- The middle of the lower half: the first band goes to the arc, the last two to the fold. -/
theorem lowerHalf_middle (g : Fin 4 → Fin 3) (h₀ : g 1 = 1) (h₁ : g 2 = 2) (h₂ : g 3 = 2) :
    (lowerHalf n w).reindex (endFace n 1) =
      (bands n (FoldWeight.zero l) w w fun _ => Or.inl rfl).gamma g := by
  refine Subtype.ext (Prod.ext (lowerIntervals_end n l) (funext fun j => ?_))
  refine ((![lowArc n l, lowerFold n w] j).graph_reindex (endFace n 1)).symm.trans ?_
  fin_cases j
  · refine lowArc_middle.trans (Set.ext fun z => ?_)
    simp [StableStrTuple.gamma, bands, ArcFamily.tuple, Fin.exists_fin_succ, h₀, h₁, h₂]
  · refine (lowerFold_middle w).trans (Set.ext fun z => ?_)
    simp [StableStrTuple.gamma, bands, ArcFamily.tuple, Fin.exists_fin_succ, h₀, h₁, h₂]

/-- The intervals of the cut circle do not depend on the parameter. -/
theorem cutIntervals_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i => (cutIntervals n l i).spatial f) = cutIntervals n m := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The upper half pulls back to the upper half at the pulled back weight. -/
theorem upperHalf_spatial (f : Fin (m + 1) → Fin (l + 1)) (w' : FoldWeight m)
    (hw : ∀ s : ExtSimplex m, w.toFun (ExtSimplex.map f s).1 = w'.toFun s.1) :
    (upperHalf n w).spatial f = upperHalf n w' := by
  have hI : (fun i => (upperIntervals n l i).spatial f) = upperIntervals n m := funext fun i =>
    congrArg (fun J : IntSimplex (cutLevel n i) m => J.reindex (pairFace n 0 i))
      (congrFun (cutIntervals_spatial f) i)
  refine Subtype.ext (Prod.ext hI (funext fun j => ?_))
  fin_cases j
  · exact graph_foldPiece_spatial w f hI (isFoldWindow_upper w) (isFoldWindow_upper w') hw
  · exact graph_foldPiece_spatial _ f hI isFoldWindow_high isFoldWindow_high fun _ => rfl

/-- The lower half pulls back to the lower half at the pulled back weight. -/
theorem lowerHalf_spatial (f : Fin (m + 1) → Fin (l + 1)) (w' : FoldWeight m)
    (hw : ∀ s : ExtSimplex m, w.toFun (ExtSimplex.map f s).1 = w'.toFun s.1) :
    (lowerHalf n w).spatial f = lowerHalf n w' := by
  have hI : (fun i => (lowerIntervals n l i).spatial f) = lowerIntervals n m := funext fun i =>
    congrArg (fun J : IntSimplex (cutLevel n i) m => J.reindex (pairFace n 2 i))
      (congrFun (cutIntervals_spatial f) i)
  refine Subtype.ext (Prod.ext hI (funext fun j => ?_))
  fin_cases j
  · exact graph_foldPiece_spatial _ f hI isFoldWindow_low isFoldWindow_low fun _ => rfl
  · exact graph_foldPiece_spatial w f hI (isFoldWindow_lower w) (isFoldWindow_lower w') hw

end CobordismGeneral.Rotation

end
