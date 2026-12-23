/-
Lists of cups and caps without closed strings are determined by the ends that they join.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SameColours

/-!
# Lists of slices without discs and closed strings

A list of slices without discs consists of cups and caps.  When it has no closed string it is
determined, up to isotopy, by the pairs of ends that its strings join: it is bent into a list that
starts from no strand, which is determined by its colourings, and straightened again.  The
colourings of the regions by two colours are known from those of the strings, since the two regions
beside a string have different colours exactly when the string is counted.

## Main definitions

* `FurtherNotions.PlanarIsotopy.side c`: the strands that separate differently coloured gaps.

## Main results

* `FurtherNotions.PlanarIsotopy.isoIn_of_free`: two lists of slices without discs and closed strings,
  from `a` strands to `b`, are isotopic when their strings have the same colourings.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {a b : ℕ} {w w' : List (Slice ι)}

/-! ### Bending -/

/-- Above nested minima over no strand all strands have the colour `False`, when the first half of
them does. -/
theorem Free.eq_false_of_mins {c : ℕ → Prop} (h : Free X (mins 0 a) (fun _ => False) c)
    (hc : ∀ t < a, ¬ c t) : c = fun _ => False := by
  obtain ⟨-, h₁, h₂⟩ := (col_mins le_rfl).1 h
  funext t
  refine eq_false fun ht => ?_
  rcases Nat.lt_or_ge t a with h₃ | h₃
  · exact hc t h₃ ht
  rcases Nat.lt_or_ge t (2 * a) with h₄ | h₄
  · have h₅ := h₂ t (by omega)
    rw [Nat.zero_add, Nat.zero_add] at h₅
    rw [h₅] at ht
    exact hc _ (by omega) ht
  · have h₅ := h₁ (t - 2 * a) (Nat.zero_le _)
    rw [Nat.sub_add_cancel h₄] at h₅
    rwa [h₅] at ht

/-- A list of slices without closed strings has none when it is bent. -/
theorem Tight.bend (h : Tight X w) (a : ℕ) : Tight X (mins 0 a ++ sh a w) := by
  intro u v huv c h₁ h₂
  rcases List.append_eq_append_iff.1 huv with ⟨u', rfl, h₃⟩ | ⟨v', h₃, rfl⟩
  · -- the row is above the bend
    obtain ⟨u', v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h₃
    obtain ⟨c₁, h₄, h₅⟩ := col_append.1 h₁
    obtain ⟨h₆, h₅⟩ := (col_sh le_rfl).1 h₅
    obtain ⟨h₇, h₂⟩ := (col_sh le_rfl).1 h₂
    have h₈ : ∀ t < a, ¬ c t := fun t ht h => by
      rw [← h₇ t ht] at h
      exact h
    have h₉ := Free.eq_false_of_mins h₄ fun t ht => by rw [← h₆ t ht]; exact h₈ t ht
    subst h₉
    intro t ht
    rcases Nat.lt_or_ge t a with h₉ | h₉
    · exact h₈ t h₉ ht
    · refine h u' v rfl _ h₅ h₂ (t - a) ?_
      rwa [Nat.add_sub_cancel' h₉]
  · -- the row is in the bend
    obtain ⟨c₁, h₄, h₅⟩ := col_append.1 h₂
    obtain ⟨h₅, -⟩ := (col_sh le_rfl).1 h₅
    have h₆ : Free X (mins 0 a) (fun _ => False) c₁ := h₃ ▸ col_append.2 ⟨c, h₁, h₄⟩
    have h₇ := Free.eq_false_of_mins h₆ fun t ht h => by
      rw [← h₅ t ht] at h
      exact h
    subst h₇
    have hlen : u.length + v'.length = a := by
      have := congrArg List.length h₃
      rwa [List.length_append, mins, List.length_map, List.length_range, eq_comm] at this
    have h₈ : v' = mins u.length v'.length := by
      rw [← hlen, mins_add, Nat.zero_add] at h₃
      exact (List.append_inj h₃.symm (by simp [mins])).2
    rw [h₈] at h₄
    obtain ⟨h₉, h₁₀, -⟩ := (col_mins le_rfl).1 h₄
    intro t ht
    rcases Nat.lt_or_ge t u.length with h₁₁ | h₁₁
    · rwa [← h₉ t h₁₁] at ht
    · rwa [← h₁₀ t h₁₁] at ht

/-- A bent list of slices is straightened again. -/
theorem Red.unbend (X : ι → Colour) (a : ℕ) (w : List (Slice ι)) :
    Red X (sh a (mins 0 a ++ sh a w) ++ maxes 0 a) w := by
  refine (Red.at (Red.up_list (maxes_runs_zero X a) (p := 0) (q := a + a) (q' := 0) (by omega)
    (by omega) w) (mins a a) [] ?_ rfl).trans
    (Red.at (Red.zigzags X 0 a) [] w ?_ ?_) <;> simp [sh_mins]

/-! ### The colours of the gaps and of the strands -/

/-- A strand is counted when the gaps on its two sides have different colours. -/
def side (c : ℕ → Prop) (t : ℕ) : Prop :=
  ¬(c t ↔ c (t + 1))

/-- The colour of a gap is known from the strand on its left and the gap beyond it. -/
theorem succ_iff_of_side {c c' : ℕ → Prop} {s t : ℕ} (h : side c s = side c' t)
    (h' : c s = c' t) : c (s + 1) = c' (t + 1) := by
  simp only [side, h', eq_iff_iff] at h ⊢
  tauto

/-- Every row of strands counts the strands of some colouring of the gaps, with any colour of the
first gap. -/
theorem exists_side_eq (s : ℕ → Prop) (p : Prop) : ∃ c, c 0 = p ∧ side c = s := by
  refine ⟨fun t => Nat.rec p (fun t q => ¬(q ↔ s t)) t, rfl, funext fun t => propext ?_⟩
  simp only [side]
  tauto

/-- A minimum carries the colours of the gaps along when it carries the strands along that separate
differently coloured gaps. -/
theorem sliceCol_min_iff {d : ι → ℕ → Prop} {p : ℕ} {c c' : ℕ → Prop} :
    SliceCol 0 X d (.min p) c c' ↔ c' 0 = c 0 ∧ SliceCol 1 X d (.min p) (side c) (side c') := by
  simp only [SliceCol, Slice.pos, Slice.inp, Slice.out, inner, Nat.add_zero]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁ 0 (Nat.zero_le _), fun t ht => ?_, fun t ht => ?_, ?_⟩
    · simp only [side, h₁ t (by omega), h₁ (t + 1) ht]
    · simp only [side, h₂ t ht, show t + 2 + 1 = t + 1 + 2 by omega, h₂ (t + 1) (by omega)]
    · simp only [side, eq_iff_iff] at h₃ ⊢
      tauto
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    have h₄ : ∀ t ≤ p, c' t = c t := fun t ht => by
      induction t with
      | zero => exact h₀
      | succ t ih => exact succ_iff_of_side (h₁ t ht) (ih (by omega))
    have h₅ : c' p = c' (p + 2) := by
      simp only [side, eq_iff_iff] at h₃ ⊢
      tauto
    refine ⟨h₄, fun t ht => ?_, h₅⟩
    induction t, ht using Nat.le_induction with
    | base => exact h₅.symm.trans (h₄ p le_rfl)
    | succ t ht ih => exact succ_iff_of_side (h₂ t ht) ih

/-- The colours of the gaps above and below a list of slices without discs fit together when those
of the strands do that separate differently coloured gaps, and the first gaps have one colour. -/
theorem col_zero_iff [IsEmpty ι] {d : ι → ℕ → Prop} {c c' : ℕ → Prop} :
    Col 0 X d w c c' ↔ c' 0 = c 0 ∧ Col 1 X d w (side c) (side c') := by
  induction w generalizing c with
  | nil =>
    refine ⟨fun h => ?_, fun ⟨h₀, h⟩ => funext fun t => ?_⟩
    · cases (h : c = c')
      exact ⟨rfl, rfl⟩
    · induction t with
      | zero => exact h₀.symm
      | succ t ih => exact succ_iff_of_side (congrFun h t) ih
  | cons g w ih =>
    have key : ∀ c c', SliceCol 0 X d g c c' ↔
        c' 0 = c 0 ∧ SliceCol 1 X d g (side c) (side c') := fun c c' => by
      cases g with
      | min p => exact sliceCol_min_iff
      | max p => rw [sliceCol_max, sliceCol_min_iff, sliceCol_max, eq_comm]
      | disc p i => exact isEmptyElim i
    constructor
    · rintro ⟨c₁, h₁, h₂⟩
      obtain ⟨h₃, h₁⟩ := (key _ _).1 h₁
      obtain ⟨h₄, h₂⟩ := ih.1 h₂
      exact ⟨h₄.trans h₃, _, h₁, h₂⟩
    · rintro ⟨h₀, s, h₁, h₂⟩
      obtain ⟨c₁, h₃, rfl⟩ := exists_side_eq s (c 0)
      exact ⟨c₁, (key _ _).2 ⟨h₃, h₁⟩, ih.2 ⟨h₀.trans h₃.symm, h₂⟩⟩

/-! ### Lists of slices without closed strings -/

/-- **Lists of slices without discs and closed strings are isotopic when their strings join the same
ends**, that is, have the same colourings. -/
theorem isoIn_of_free [IsEmpty ι] (hw : Runs X a w b) (hw' : Runs X a w' b) (ht : Tight X w)
    (ht' : Tight X w') (h : ∀ c c', Free X w c c' ↔ Free X w' c c') : IsoIn X a b w w' := by
  have hd (d : ι → ℕ → Prop) : d = fun _ _ => False := Subsingleton.elim _ _
  have hdiscs (u : List (Slice ι)) : discs u = [] := List.eq_nil_iff_forall_not_mem.2 fun i =>
    isEmptyElim i
  have hbend {u : List (Slice ι)} (hu : Runs X a u b) :
      Runs X 0 (mins 0 a ++ sh a u) (a + b) := by
    have h₁ := runs_mins (X := X) (Nat.le_refl 0) a
    exact h₁.append (hu.sh_of (by omega) (by omega))
  have h₁ : IsoIn X 0 (a + b) (mins 0 a ++ sh a w) (mins 0 a ++ sh a w') := by
    refine isoIn_of_sameColours (hbend hw) (hbend hw') (by simp [hdiscs]) (by simp [hdiscs])
      (ht.bend a) (ht'.bend a) fun ε hε d c => ?_
    have key : ∀ c c', Col ε X d w c c' ↔ Col ε X d w' c c' := fun c c' => by
      obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
      · rw [col_zero_iff, col_zero_iff, hd d]
        exact and_congr_right fun _ => h _ _
      · rw [hd d]
        exact h c c'
    simp only [Colours, col_append, col_sh hε, key]
  have h₂ := h₁.shift a 0
  rw [Nat.add_zero, Nat.add_zero, show a + (a + b) = b + 2 * a by omega] at h₂
  have hstraight {u : List (Slice ι)} (hu : Runs X a u b) :
      IsoIn X a b (sh a (mins 0 a ++ sh a u) ++ maxes 0 a) u :=
    (Red.unbend X a u a b (((hbend hu).sh_of (by omega) (by omega)).append
      (runs_maxes (Nat.zero_le b) a))).2
  exact (hstraight hw).symm.trans
    ((h₂.append_right (runs_maxes (Nat.zero_le b) a)).trans (hstraight hw'))

end FurtherNotions.PlanarIsotopy
