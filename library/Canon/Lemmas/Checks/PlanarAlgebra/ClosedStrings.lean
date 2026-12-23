/-
Closed strings of shaded planar tangles.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Loops
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Official
import Canon.PlanarAlgebra.Shaded.Algebra

/-!
# Closed strings are circles

`ShadedPlanar.HasLoopValue` reads the value of a contractible closed string off one drawing of it: a
minimum directly followed by the maximum on the same two strands. Here any closed string of a tangle
is given by its strands, however it winds about, and is brought to this form by an isotopy which
keeps its highest point and all that lies above. What lies between its two strands then is what the
string had inside: the same discs, and nothing if it was empty.

## Main definitions

* `Checks.ClosedString.IsClosedString`: the strands of one closed string.
* `Checks.ClosedString.IsInside`: the inside of a closed string.

## Main results

* `Checks.ClosedString.exists_isotopic_circle`: a closed string is a circle up to isotopy.
* `Checks.ClosedString.exists_act_eq_smul`: in a planar algebra with loop value `δ` every closed
  string with nothing inside may be removed at the cost of the factor `δ`.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.ClosedString

variable {ι : Type} {X : ι → Colour} {Y : Colour} {w u : List (Slice ι)} {b k p q t : ℕ}
  {f : ℕ → ℕ → Prop}

/-- The strands `f k t` of the rows of the list `w` of slices are those of one closed string: they
are closed up, there are some, and no part of them is closed up. -/
structure IsClosedString (X : ι → Colour) (w : List (Slice ι)) (f : ℕ → ℕ → Prop) : Prop where
  isClosedColouring : IsClosedColouring X w f
  exists_strand : ∃ k ≤ w.length, ∃ t, f k t
  connected : ∀ f', IsClosedColouring X w f' → (∀ k t, f' k t → f k t) →
    (∃ k ≤ w.length, ∃ t, f' k t) → ∀ k ≤ w.length, ∀ t, f k t → f' k t

open Classical in
/-- The place number `t` of the row `k`, a strand or a gap, lies inside the string `f`: there is an
odd number of strands of `f` on its left. -/
def IsInside (f : ℕ → ℕ → Prop) (k t : ℕ) : Prop :=
  Odd (Nat.count (f k) t)

/-! ### The inside of closed strings -/

open Classical in
/-- The strands on the left are counted alike when they are the same. -/
theorem count_eq_of_eq {P Q : ℕ → Prop} {n : ℕ} (h : ∀ s < n, P s = Q s) :
    Nat.count P n = Nat.count Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih fun s hs => h s (by omega)]
    simp [h n (by omega)]

/-- Exactly the strands of the string separate its inside from the rest. -/
theorem isInside_succ : IsInside f k (t + 1) = ¬(IsInside f k t ↔ f k t) := by
  classical
  unfold IsInside
  rw [Nat.count_succ]
  split_ifs with h
  · simp [h, Nat.odd_add_one]
  · simp [h]

/-- The inside of closed strings is a colour of the gaps, and every disc lies on one side. -/
theorem exists_isGapColouring (hd : (discs w).Nodup)
    (hf : IsStrandColouring X w (fun _ _ => False) f) : ∃ d : ι → Prop,
      IsGapColouring X w (fun i _ => d i) (IsInside f) ∧
        ∀ k, (hk : k < w.length) → ∀ p i, w[k] = Slice.disc p i → d i = IsInside f k p := by
  obtain ⟨d, hd⟩ := exists_eq_of_disc hd (IsInside f)
  refine ⟨d, fun k hk => ?_, hd⟩
  replace hd := hd k hk
  obtain ⟨h₁, h₂, h₃⟩ := hf k hk
  have h₄ : ∀ t ≤ w[k].pos, IsInside f (k + 1) t = IsInside f k t := fun t ht => by
    rw [IsInside, IsInside, count_eq_of_eq fun s hs => h₁ s (hs.trans_le ht)]
  have h₅ : IsInside f (k + 1) (w[k].pos + w[k].out X) = IsInside f k (w[k].pos + w[k].inp) ∧
      ∀ p i, w[k] = Slice.disc p i → ∀ m < 2 * (X i).2, IsInside f (k + 1) (p + m) =
        IsInside f k p := by
    generalize w[k] = g at *
    cases g with
    | min p =>
      have h₃ : f (k + 1) p = f (k + 1) (p + 1) := h₃
      refine ⟨?_, nofun⟩
      change IsInside f (k + 1) (p + 1 + 1) = IsInside f k p
      rw [isInside_succ, isInside_succ, ← h₃, ← h₄ p le_rfl]
      exact propext (by tauto)
    | max p =>
      have h₃ : f k p = f k (p + 1) := h₃
      refine ⟨?_, nofun⟩
      change IsInside f (k + 1) p = IsInside f k (p + 1 + 1)
      rw [isInside_succ, isInside_succ, ← h₃, ← h₄ p le_rfl]
      exact propext (by tauto)
    | disc p i =>
      have key : ∀ m ≤ 2 * (X i).2, IsInside f (k + 1) (p + m) = IsInside f k p := by
        intro m
        induction m with
        | zero => exact fun _ => h₄ p le_rfl
        | succ m ih =>
          intro hm
          have h₆ : False = f (k + 1) (p + m) := h₃ m hm
          rw [← Nat.add_assoc, isInside_succ, ← h₆, ih (by omega)]
          simp
      refine ⟨key _ le_rfl, fun q j hj => ?_⟩
      obtain ⟨rfl, rfl⟩ := Slice.disc_inj.1 hj
      exact fun m hm => key m hm.le
  refine ⟨h₄, fun t ht => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction s with
    | zero => exact h₅.1
    | succ s ih =>
      have h₆ := h₂ (w[k].pos + s) (Nat.le_add_right _ _)
      rw [show w[k].pos + (s + 1) + w[k].out X = w[k].pos + s + w[k].out X + 1 by omega,
        show w[k].pos + (s + 1) + w[k].inp = w[k].pos + s + w[k].inp + 1 by omega, isInside_succ,
        isInside_succ, h₆, ih (Nat.le_add_right _ _)]
  · generalize w[k] = g at *
    cases g with
    | min p => trivial
    | max p => trivial
    | disc p i => exact ⟨hd p i rfl, fun m hm => (hd p i rfl).trans (h₅.2 p i rfl m hm).symm⟩

/-! ### The highest point of a closed string -/

/-- The highest row of a closed string lies below a maximum, and the two strands which meet there
are its only ones. -/
theorem IsClosedString.exists_top (hf : IsClosedString X w f) :
    ∃ k, ∃ hk : k < w.length, ∃ p, w[k] = Slice.max p ∧ (∀ t, f k t ↔ t = p ∨ t = p + 1) ∧
      ∀ j, k < j → j ≤ w.length → ∀ t, ¬f j t := by
  classical
  obtain ⟨k₀, hk₀, h₀⟩ := hf.exists_strand
  have h₁ : ∃ t, f (Nat.findGreatest (fun k => ∃ t, f k t) w.length) t :=
    Nat.findGreatest_spec (P := fun k => ∃ t, f k t) hk₀ h₀
  have h₂ : ∀ j, Nat.findGreatest (fun k => ∃ t, f k t) w.length < j → j ≤ w.length →
      ∀ t, ¬f j t := fun j hj hj' t ht =>
    Nat.findGreatest_is_greatest (P := fun k => ∃ t, f k t) hj hj' ⟨t, ht⟩
  have h₃ := Nat.findGreatest_le (P := fun k => ∃ t, f k t) w.length
  generalize Nat.findGreatest (fun k => ∃ t, f k t) w.length = k at *
  obtain ⟨t₀, ht₀⟩ := h₁
  have hk : k < w.length := lt_of_le_of_ne h₃ fun h => hf.isClosedColouring.2 t₀ (h ▸ ht₀)
  obtain ⟨h₄, h₅, h₆⟩ := hf.isClosedColouring.1 k hk
  have h₇ := h₂ (k + 1) k.lt_succ_self hk
  have h₈ : ∀ t, f k t → w[k].pos ≤ t ∧ t < w[k].pos + w[k].inp := by
    intro t ht
    have h₉ : w[k].pos ≤ t := not_lt.1 fun h => h₇ t ((h₄ t h).mpr ht)
    refine ⟨h₉, not_le.1 fun h => ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    refine h₇ (w[k].pos + s + w[k].out X) ((h₅ _ (Nat.le_add_right _ _)).mpr ?_)
    rwa [Nat.add_right_comm]
  refine ⟨k, hk, ?_⟩
  generalize w[k] = g at *
  obtain ⟨h₉, h₁₀⟩ := h₈ t₀ ht₀
  cases g with
  | min p => exact absurd h₁₀ (not_lt.2 h₉)
  | disc p i => exact absurd h₁₀ (not_lt.2 h₉)
  | max p =>
    have h₆ : f k p = f k (p + 1) := h₆
    have h₁₁ : ∀ t, f k t → t = p ∨ t = p + 1 := fun t ht => by
      obtain ⟨h, h'⟩ := h₈ t ht
      change p ≤ t at h
      change t < p + 2 at h'
      omega
    have h₁₂ : f k p := (h₁₁ t₀ ht₀).elim (fun h => h ▸ ht₀) fun h => h₆.mpr (h ▸ ht₀)
    refine ⟨p, rfl, fun t => ⟨h₁₁ t, ?_⟩, h₂⟩
    rintro (rfl | rfl)
    · exact h₁₂
    · exact h₆.mp h₁₂

/-- Rows without coloured strands fit together. -/
theorem strandRule_false {g : Slice ι} {c c' : ℕ → Prop} (h : ∀ t, ¬c t) (h' : ∀ t, ¬c' t) :
    StrandRule X (fun _ _ => False) g c c' := by
  obtain rfl : c = fun _ => False := funext fun t => eq_false (h t)
  obtain rfl : c' = fun _ => False := funext fun t => eq_false (h' t)
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i => exact fun _ _ => rfl

/-- The strings which are closed up below the highest row of a closed string do not belong to it. -/
theorem IsClosedString.not_of_ne (hf : IsClosedString X w f) {L : Type} {o : L} {U : ℕ → ℕ → L}
    (hk : k < w.length) (hU : IsLabelling X (w.take k) o U) (hp : f k p) {j : ℕ} (hj : j ≤ k)
    (ht : U j t ≠ o) : ¬f j t := by
  intro h
  have hlen : (w.take k).length = k := by simp [hk.le]
  have h₁ : IsClosedColouring X w fun i s => i ≤ k ∧ U i s = U j t ∧ f i s := by
    refine ⟨fun i hi => ?_, fun s hs => absurd hs.1 (not_le.2 hk)⟩
    rcases lt_trichotomy i k with hik | rfl | hik
    · have h₂ := (hU.isStrandColouring i (by omega)).map fun a => a = U j t
      have h₃ := hf.isClosedColouring.1 i hi
      rw [List.getElem_take] at h₂
      have h₄ : ∀ m, m ≤ k → ∀ s, (m ≤ k ∧ U m s = U j t ∧ f m s) = (U m s = U j t ∧ f m s) :=
        fun m hm s => propext ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
      simp only [StrandRule, h₄ i hik.le, h₄ (i + 1) hik]
      refine ⟨fun s hs => congrArg₂ And (h₂.1 s hs) (h₃.1 s hs),
        fun s hs => congrArg₂ And (h₂.2.1 s hs) (h₃.2.1 s hs), ?_⟩
      obtain ⟨-, -, h₂⟩ := h₂
      obtain ⟨-, -, h₃⟩ := h₃
      generalize w[i] = g at *
      cases g with
      | min p => exact congrArg₂ And h₂ h₃
      | max p => exact congrArg₂ And h₂ h₃
      | disc p i =>
        exact fun m hm => (eq_false fun h' => (h₃ m hm).mpr h'.2).symm
    · refine strandRule_false (fun s hs => ht ?_) fun s hs => absurd hs.1 (by omega)
      rw [← hs.2.1, ← hU.top s, hlen]
    · exact strandRule_false (fun s hs => absurd hs.1 (by omega)) fun s hs => absurd hs.1 (by omega)
  obtain ⟨-, h₂, -⟩ := hf.connected _ h₁ (fun _ _ h => h.2.2) ⟨j, hj.trans hk.le, t, hj, rfl, h⟩ k
    hk.le p hp
  refine ht (h₂.symm.trans ?_)
  have h₃ := hU.top p
  rwa [hlen] at h₃

/-! ### Lists of slices -/

/-- The strand number `q` comes first when the `q` strands on its left are led around. -/
theorem exists_colours_turnBy {C : Type*} (hw : Runs X 0 w b) (hq : q < b) {d : ι → ℕ → C}
    {c : ℕ → C} (h : Colours 1 X w d c) : ∃ c', Colours 1 X (turnBy q w) d c' ∧ c' 0 = c q := by
  obtain ⟨e, he, he'⟩ : ∃ e : ℕ → C, (∀ t < b, e t = c t) ∧ ∀ t, e (b + t) = c t :=
    ⟨fun t => if t < b then c t else c (t - b), fun t ht => if_pos ht, fun t => by simp⟩
  obtain ⟨c₀, h₀⟩ := h.congr_right le_rfl hw (c' := e) fun t ht => he t ht
  obtain rfl : c₀ = c := funext fun t => by
    rw [← he', h₀.right hw, Nat.zero_add]
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℕ → C, (∀ t < q, r t = c₀ (q - 1 - t)) ∧ ∀ t, r (q + t) = c₀ t :=
    ⟨fun t => if t < q then c₀ (q - 1 - t) else c₀ (t - q), fun t ht => if_pos ht, fun t => by simp⟩
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℕ → C, (∀ t < q, s t = c₀ (q - 1 - t)) ∧ ∀ t, s (q + t) = e t :=
    ⟨fun t => if t < q then c₀ (q - 1 - t) else e (t - q), fun t ht => if_pos ht, fun t => by simp⟩
  refine ⟨fun t => e (t + q), ⟨fun t => c₀ (t + q), ?_⟩, by simpa using he q hq⟩
  refine col_append.2 ⟨s, col_append.2 ⟨r, (col_mins le_rfl).2 ⟨nofun, fun t _ => ?_,
    fun k hk => ?_⟩, (col_sh le_rfl).2 ⟨fun t ht => ?_, ?_⟩⟩, col_maxes.2 ((col_mins le_rfl).2
      ⟨nofun, fun t _ => ?_, fun k hk => ?_⟩)⟩
  · rw [show t + 2 * q = q + (t + q) by omega, hr']
  · rw [Nat.zero_add, Nat.zero_add]
    rcases Nat.lt_or_ge k q with h | h
    · rw [hr k h, show 2 * q - 1 - k = q + (q - 1 - k) by omega, hr']
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hr', hr _ (by omega)]
      exact congrArg c₀ (by omega)
  · rw [hs t ht, hr t ht]
  · simpa only [hr', hs'] using h₀
  · rw [show t + 2 * q = q + (t + q) by omega, hs']
  · rw [Nat.zero_add, Nat.zero_add]
    rcases Nat.lt_or_ge k q with h | h
    · rw [hs k h, show 2 * q - 1 - k = q + (q - 1 - k) by omega, hs', he _ (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hs', hs _ (by omega), he _ (by omega)]
      exact congrArg c₀ (by omega)

/-- An isotopy of the list of slices of a picture is an isotopy of pictures. -/
theorem exists_isotopic {T : Picture X Y} (h : IsoIn X 0 (2 * Y.2) T.word w) :
    ∃ T' : Picture X Y, T'.word = w ∧ Isotopic T T' := by
  have h₁ : IsShaded X Y.1 T.word ↔ IsShaded X Y.1 w := by
    generalize T.word = w₀ at h
    induction h with
    | rel _ _ h => exact isShaded_iff_of_step h.2.2
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨h₂, h₃⟩ := valid_iff.1 T.valid
  have hp := h.perm_discs
  exact ⟨⟨w, valid_iff.2 ⟨h.runs_iff.1 h₂, h₁.1 h₃⟩, hp.nodup_iff.1 T.nodup,
    fun i => hp.mem_iff.1 (T.mem i)⟩, rfl, isotopic_iff.2 h⟩

/-- A part of a tight list of slices, drawn further to the left, is tight. -/
theorem tight_of_sh {r : ℕ} {y : List (Slice ι)} (h : Tight X (u ++ sh r y)) : Tight X y := by
  rintro y₁ y₂ rfl c h₁ h₂ t ht
  refine h (u ++ sh r y₁) (sh r y₂) (by simp) (fun t => r ≤ t ∧ c (t - r))
    (col_append.2 ⟨_, col_const _ _ _ _, ?_⟩) ?_ (r + t) ⟨by omega, by simpa using ht⟩
  · refine (col_sh le_rfl).2 ⟨fun t ht => eq_false fun h => by omega, ?_⟩
    simpa using h₁
  · refine (col_sh le_rfl).2 ⟨fun t ht => (eq_false fun h => by omega).symm, ?_⟩
    simpa using h₂

section Erase

variable {κ : Type}

/-- The marks are erased alike after a list of slices is moved to the right. -/
theorem erase_sh (r : ℕ) (w : List (Slice (ι ⊕ κ))) : erase (sh r w) = sh r (erase w) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [sh_cons]
    refine (congrArg₂ List.cons ?_ ih).trans (sh_cons _ _ _).symm
    rw [Slice.shift, Slice.shift, setPos_eraseSlice, pos_eraseSlice]

/-- The discs that remain when the marks are erased. -/
theorem mem_discs_erase {i : ι} {w : List (Slice (ι ⊕ κ))} :
    i ∈ discs (erase w) ↔ Sum.inl i ∈ discs w := by
  induction w with
  | nil => exact iff_of_false List.not_mem_nil List.not_mem_nil
  | cons g w ih =>
    change i ∈ discs (eraseSlice g :: erase w) ↔ _
    rw [discs_cons, discs_cons, List.mem_append, List.mem_append, ih]
    refine or_congr_left ?_
    cases g with
    | min p => exact iff_of_false List.not_mem_nil List.not_mem_nil
    | max p => exact iff_of_false List.not_mem_nil List.not_mem_nil
    | disc p j => cases j <;> simp [eraseSlice, Slice.name?]

end Erase

/-! ### Closed strings are circles -/

/-- Below its highest point, at a maximum which joins the strands `p` and `p + 1`, a closed string
is an arc up to isotopy. Under this arc there are the discs which lay inside the string, and nothing
if nothing lay there. -/
theorem exists_isoIn_arc {T : Picture X Y} (hf : IsClosedString X T.word f) :
    ∃ (u v x y : List (Slice ι)) (p a m : ℕ), T.word = u ++ Slice.max p :: v ∧ f u.length p ∧
      Runs X 0 u a ∧ Runs X 0 x m ∧ Runs X 0 y 0 ∧
      IsoIn X 0 a u (x ++ Slice.min p :: sh (p + 1) y) ∧
      (∀ i, i ∈ discs y ↔ ∃ k, ∃ hk : k < T.word.length, ∃ q, T.word[k] = Slice.disc q i ∧
        IsInside f k q) ∧
      ((∀ z, IsPlace X T.word z → IsInside f z.1 z.2 → f z.1 z.2) → discs y = [] → y = []) := by
  obtain ⟨K, hK, p, hp, hrow, habove⟩ := hf.exists_top
  have hw := (valid_iff.1 T.valid).1
  have hsplit : T.word = T.word.take K ++ Slice.max p :: T.word.drop (K + 1) := by
    rw [← hp, ← List.drop_eq_getElem_cons hK, List.take_append_drop]
  have hlen : (T.word.take K).length = K := by simp [hK.le]
  obtain ⟨a, hu, hpa, hv⟩ := (hsplit ▸ hw).of_append
  have hpa : p + 2 ≤ a := hpa
  have hfp : f K p := (hrow p).2 (Or.inl rfl)
  -- the other closed strings are marked
  obtain ⟨L, o, U, hU⟩ := exists_isLabelling X (T.word.take K)
  have hlow := fun {j t} (hj : j ≤ K) (ht : U j t ≠ o) => hf.not_of_ne hK hU hfp hj ht
  have hfm : IsStrandColouring (markColour X) (mark o U (T.word.take K)) (fun _ _ => False) f := by
    refine (isStrandColouring_mark.2 ⟨hf.isClosedColouring.1.take K, fun k hk q _ hq => ?_⟩).1
    have h := hlow (j := k + 1) (by omega) hq.1
    exact ⟨(eq_false h).symm, (eq_false h).symm⟩
  have hnd : (discs (T.word.take K)).Nodup := by
    have h := T.nodup
    rw [hsplit, discs_append] at h
    exact h.of_append_left
  obtain ⟨d, hd, hd'⟩ := exists_isGapColouring (nodup_discs_mark hnd) hfm
  have hcol₁ : Colours 1 (markColour X) (mark o U (T.word.take K)) (fun _ _ => False) (f K) :=
    colours_one_iff.2 ⟨f, hfm, by rw [length_mark, hlen]⟩
  have hcol₀ : Colours 0 (markColour X) (mark o U (T.word.take K)) (fun j _ => d j)
      (IsInside f K) := colours_zero_iff.2 ⟨_, hd, by rw [length_mark, hlen]⟩
  -- below its highest point the string is an arc
  rcases hasArc_or_hasDisc (runs_mark hu) (show p < a by omega) with
    ⟨x, y, m, n, q, hx, hy, hqm, hmn, hq, -, hiso⟩ | ⟨i, j, k, b', z, hk, hj, -, -, hiso⟩
  swap
  · obtain ⟨c', h₁, h₂⟩ := exists_colours_turnBy (runs_mark hu) (show p < a by omega) hcol₁
    obtain ⟨c₀, h₃⟩ := (hiso.colours le_rfl _ _).1 h₁
    obtain ⟨c₁, -, h₄⟩ := col_append.1 h₃
    have h₅ := ((col_tied le_rfl hk hj).1 h₄).1
    rw [h₂] at h₅
    exact (h₅.mp hfp).elim
  obtain ⟨rfl, rfl⟩ : q = p ∧ n = 0 := by
    obtain ⟨c₀, h₁⟩ := (hiso.colours le_rfl _ _).1 hcol₁
    obtain ⟨c₁, -, h₂⟩ := col_append.1 h₁
    have h₃ := (Colours.of_arc (x := []) le_rfl hy ⟨_, ((col_sh le_rfl).1 h₂).2⟩).2.2 rfl
    have h₃ : f K q ↔ f K (q + (n + 1)) := h₃.to_iff
    rw [hrow, hrow] at h₃
    omega
  -- what lies under the arc lay inside the string
  have hin : ∀ t, IsInside f K t = (t = q + 1) := by
    intro t
    induction t with
    | zero => exact propext (iff_of_false (by simp [IsInside]) (by omega))
    | succ t ih =>
      rw [isInside_succ, ih, hrow]
      exact propext (by omega)
  obtain ⟨c₀, h₁⟩ := (hiso.colours (Nat.zero_le 1) _ _).1 hcol₀
  obtain ⟨c₁, h₂, h₃⟩ := col_append.1 h₁
  obtain ⟨h₄, h₅⟩ := (col_sh (Nat.zero_le 1)).1 h₃
  have ht := hiso.tight_iff.1 (tight_mark hU hu)
  have hty : Tight (markColour X) y :=
    tight_of_sh (r := q + 1) (u := x ++ [Slice.min q]) (by simpa [arc] using ht)
  have hdy : ∀ j ∈ discs y, d j := fun j hj => by
    have h := hty.eq_of_colours hy (Colours.of_arc (x := []) (Nat.zero_le 1) hy ⟨_, h₅⟩).2.1
      (fun _ _ _ _ => rfl) (α := True) (fun t ht => by rw [hin]; exact eq_true (by omega)) hj
    exact h.mpr trivial
  have hdx : ∀ j ∈ discs x, ¬d j := fun j hj => by
    have h := ht.of_append_left.eq_of_colours hx ⟨_, h₂⟩ (fun _ _ _ _ => rfl) (α := False)
      (fun t _ => ?_) hj
    · exact h.mp
    · rcases Nat.lt_or_ge t q with h | h
      · rw [← h₄ t (by omega), hin]
        exact eq_false (by omega)
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
        have h' := h₅.right (runs_arc hy) s
        beta_reduce at h'
        rw [hin, Nat.zero_add s] at h'
        rw [← h']
        exact eq_false (by omega)
  -- the marks are erased
  have herase := isoIn_erase (X := X) (fun _ => rfl) (fun _ => rfl) hiso
  have e : erase (x ++ sh q (arc y)) = erase x ++ Slice.min q :: sh (q + 1) (erase y) := by
    rw [← erase_sh, arc, sh_cons, sh_sh]
    exact List.map_append
  rw [erase_mark, e] at herase
  have hmem : ∀ j, j ∈ discs y ↔ ∃ k, ∃ hk : k < (mark o U (T.word.take K)).length, ∃ r,
      (mark o U (T.word.take K))[k] = Slice.disc r j ∧ IsInside f k r := by
    intro j
    have h₆ : j ∈ discs (mark o U (T.word.take K)) ↔ j ∈ discs x ∨ j ∈ discs y := by
      rw [hiso.perm_discs.mem_iff, discs_append, discs_sh, discs_arc, List.mem_append]
    constructor
    · intro hj
      obtain ⟨k, hk, r, hr⟩ := mem_discs_iff.1 (h₆.2 (Or.inr hj))
      exact ⟨k, hk, r, hr, (hd' k hk r j hr).mp (hdy j hj)⟩
    · rintro ⟨k, hk, r, hr, h⟩
      exact (h₆.1 (mem_discs_iff.2 ⟨k, hk, r, hr⟩)).resolve_left fun hj =>
        hdx j hj ((hd' k hk r j hr).mpr h)
  have hget : ∀ k, (hk : k < (mark o U (T.word.take K)).length) → ∃ hk' : k < T.word.length,
      k < K ∧ (mark o U (T.word.take K))[k] = markSlice o U k T.word[k] := by
    intro k hk
    have hk₁ := hk
    rw [length_mark, hlen] at hk₁
    exact ⟨hk₁.trans hK, hk₁, by rw [getElem_mark, List.getElem_take]⟩
  refine ⟨T.word.take K, T.word.drop (K + 1), erase x, erase y, q, a, m, hsplit, by rwa [hlen], hu,
    runs_erase (fun _ => rfl) (fun _ => rfl) hx, runs_erase (fun _ => rfl) (fun _ => rfl) hy,
    herase, fun i => ?_, fun hno hy' => ?_⟩
  · rw [mem_discs_erase, hmem]
    constructor
    · rintro ⟨k, hk, r, hr, h⟩
      obtain ⟨hk', -, h₆⟩ := hget k hk
      refine ⟨k, hk', r, ?_, h⟩
      rw [← eraseSlice_markSlice (o := o) (U := U) (k := k) T.word[k], ← h₆, hr]
      rfl
    · rintro ⟨k, hk, r, hr, h⟩
      have hkK : k < K := by
        refine lt_of_not_ge fun hKk => ?_
        rcases hKk.eq_or_lt with rfl | hKk
        · exact absurd (hp.symm.trans hr) nofun
        · have h₆ : ∀ t, ¬IsInside f k t := fun t => by
            induction t with
            | zero => simp [IsInside]
            | succ t ih =>
              rw [isInside_succ]
              exact not_not.2 (iff_of_false ih (habove k hKk hk.le t))
          exact h₆ r h
      have hk' : k < (mark o U (T.word.take K)).length := by rwa [length_mark, hlen]
      obtain ⟨_, -, h₆⟩ := hget k hk'
      exact ⟨k, hk', r, by rw [h₆, hr]; rfl, h⟩
  · rcases eq_nil_or_exists_nearDisc hy hty with rfl | ⟨j, hj, -⟩
    · rfl
    · exfalso
      cases j with
      | inl i => exact List.not_mem_nil (hy' ▸ mem_discs_erase.2 hj)
      | inr l =>
        obtain ⟨k, hk, r, hr, h⟩ := (hmem _).1 hj
        obtain ⟨hk', hkK, h₆⟩ := hget k hk
        have h₇ : T.word[k] = Slice.min r := by
          rw [← eraseSlice_markSlice (o := o) (U := U) (k := k) T.word[k], ← h₆, hr]
          rfl
        have h₈ : IsLowest o U k r := by
          by_contra h₈
          rw [h₇, markSlice_min_neg h₈, hr] at h₆
          exact absurd h₆ nofun
        refine hlow (j := k + 1) hkK h₈.1 (hno (k + 1, r) (isPlace_of_min hw hk' h₇) ?_)
        have h₉ := (hd k hk).1 r (by rw [hr]; exact le_rfl)
        exact h₉.mpr h

/-- **A closed string is a circle up to isotopy.** Let `f` be a closed string of the tangle `T`, and
`v` what is drawn above its highest point. By an isotopy which does not change this part, the string
becomes a circle, a minimum with the maximum on the same two strands. The part `y` between these two
strands has the discs which lay inside the string, and it is empty if nothing lay there. -/
theorem exists_isotopic_circle {T : Picture X Y} (hf : IsClosedString X T.word f) :
    ∃ (u v x y : List (Slice ι)) (p : ℕ) (T' : Picture X Y),
      T.word = u ++ Slice.max p :: v ∧ f u.length p ∧ Isotopic T T' ∧
      T'.word = x ++ Slice.min p :: sh (p + 1) y ++ Slice.max p :: v ∧
      (∀ i, i ∈ discs y ↔ ∃ k, ∃ hk : k < T.word.length, ∃ q, T.word[k] = Slice.disc q i ∧
        IsInside f k q) ∧
      ((∀ z, IsPlace X T.word z → IsInside f z.1 z.2 → f z.1 z.2) → discs y = [] → y = []) := by
  obtain ⟨u, v, x, y, p, a, m, h₁, h₂, h₃, -, -, h₄, h₅, h₆⟩ := exists_isoIn_arc hf
  obtain ⟨a', h₇, h₈⟩ := (h₁ ▸ (valid_iff.1 T.valid).1).of_append
  obtain rfl := h₃.eq h₇
  obtain ⟨T', h₉, h₁₀⟩ := exists_isotopic (T := T) (h₁ ▸ h₄.append_right h₈)
  exact ⟨u, v, x, y, p, T', h₁, h₂, h₁₀, h₉, h₅, h₆⟩

/-- The picture which remains when a list of slices without discs, with as many strands above it as
below it, is taken out. -/
theorem exists_picture_of_append {T : Picture X Y} {x l v : List (Slice ι)} {c : ℕ}
    (hT : T.word = x ++ l ++ v) (hx : Runs X 0 x c) (hl : Runs X c l c) (hd : discs l = []) :
    ∃ T' : Picture X Y, T'.word = x ++ v := by
  obtain ⟨h₁, h₂⟩ := valid_iff.1 T.valid
  have h₃ : discs T.word = discs (x ++ v) := by
    rw [hT, discs_append, discs_append, discs_append, hd, List.append_nil]
  rw [hT] at h₁ h₂
  obtain ⟨c', h₄, h₅⟩ := h₁.of_append
  obtain rfl := h₄.eq (hx.append hl)
  rw [isShaded_append, isShaded_append] at h₂
  exact ⟨⟨x ++ v, valid_iff.2 ⟨hx.append h₅, isShaded_append.2 ⟨h₂.1.1, h₂.2⟩⟩, h₃ ▸ T.nodup,
    fun i => h₃ ▸ T.mem i⟩, rfl⟩

universe z

/-- **The loop value.** In a planar algebra with loop value `δ` every closed string of a tangle with
nothing inside, however it is drawn, may be removed at the cost of the factor `δ`: with `v` as above
its highest point, and below it `x` and one minimum up to isotopy, `x` and `v` remain. -/
theorem exists_act_eq_smul {P : Colour → Type z} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (hO : IsPlanarAlgebra O) {δ : ℂ} (hδ : HasLoopValue O δ) {T : Picture X Y}
    (hf : IsClosedString X T.word f)
    (hs : ∀ z, IsPlace X T.word z → IsInside f z.1 z.2 → f z.1 z.2)
    (hd : ∀ k, (hk : k < T.word.length) → ∀ q i, T.word[k] = Slice.disc q i → ¬IsInside f k q) :
    ∃ (u v x : List (Slice ι)) (p a : ℕ) (T₀ : Picture X Y), T.word = u ++ Slice.max p :: v ∧
      f u.length p ∧ IsoIn X 0 a u (x ++ [Slice.min p]) ∧ T₀.word = x ++ v ∧
      ∀ z, O.act T z = δ • O.act T₀ z := by
  obtain ⟨u, v, x, y, p, a, m, h₁, h₂, h₃, h₄, -, h₅, h₆, h₇⟩ := exists_isoIn_arc hf
  obtain rfl : y = [] := h₇ hs (List.eq_nil_iff_forall_not_mem.2 fun i hi => by
    obtain ⟨k, hk, q, hq, h⟩ := (h₆ i).1 hi
    exact hd k hk q i hq h)
  obtain ⟨a', h₈, h₉⟩ := (h₁ ▸ (valid_iff.1 T.valid).1).of_append
  obtain rfl := h₃.eq h₈
  obtain ⟨T', h₁₀, h₁₁⟩ := exists_isotopic (T := T) (h₁ ▸ h₅.append_right h₉)
  have h₁₂ : T'.word = x ++ [Slice.min p, Slice.max p] ++ v := by simpa using h₁₀
  obtain ⟨m', h₁₃, h₁₄, h₁₅⟩ := (h₅.runs_iff.1 h₃).of_append
  obtain rfl := h₄.eq h₁₃
  have h₁₄ : p ≤ m := h₁₄
  obtain ⟨T₀, h₁₆⟩ := exists_picture_of_append h₁₂ h₄ ⟨h₁₄, by simpa [Slice.pos, Slice.inp,
    Slice.out] using h₁₄, rfl⟩ rfl
  exact ⟨u, v, x, p, a, T₀, h₁, h₂, h₅, h₁₆, fun z =>
    (hO.isotopic h₁₁ z).trans (hδ T₀ T' x v p h₁₂ h₁₆ z)⟩

/-- A minimum with the maximum on the same two strands is a closed string. -/
theorem isClosedString_circle (X : ι → Colour) :
    IsClosedString X [Slice.min 0, Slice.max 0] fun k t => k = 1 ∧ t < 2 := by
  refine ⟨⟨fun k hk => ?_, fun t ht => absurd ht.1 (by simp)⟩, ⟨1, by simp, 0, rfl, two_pos⟩,
    fun f' hf' hle hne k _ t ht => ?_⟩
  · have hk : k < 2 := hk
    interval_cases k
    · refine ⟨nofun, fun t _ => ?_, ?_⟩
      · simp [Slice.out, Slice.inp]
      · simp
    · refine ⟨nofun, fun t _ => ?_, ?_⟩
      · simp [Slice.out, Slice.inp]
      · simp
  · obtain ⟨j, -, s, hs⟩ := hne
    obtain ⟨rfl, hs'⟩ := hle j s hs
    obtain ⟨rfl, ht⟩ := ht
    have h : f' 1 0 = f' 1 1 := (hf'.1 0 two_pos).2.2
    interval_cases s <;> interval_cases t <;> simp_all

end Checks.ClosedString
