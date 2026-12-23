/-
Drawings of lists of cups and caps that join the same ends.
-/
import Canon.Lemmas.FlatTangle.SliceLists
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.IsotopicDrawings
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Places
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.StringMarks

/-!
# Drawings that join the same ends

Two drawings in the strip without discs and closed strings are carried onto each other by a
diffeomorphism of the plane when their strings join the same ends.  For the colours of the strands
are read off functions on the drawing that are constant along its strings.

## Main results

* `FurtherNotions.PlanarIsotopy.IsDrawing.free_of_free`: the colours of the strands of two drawings.
* `FurtherNotions.PlanarIsotopy.IsDrawing.tight`: lists of slices of drawings without closed strings.
* `FurtherNotions.PlanarIsotopy.isCarried_of_hasStrings`: drawings whose strings join the same ends.
-/

open Set Filter Topology ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} [IsEmpty ι] {X : ι → Colour} {v v' : ι → ℂ} {s t s' t' r : ℝ} {A B : Set ℝ}
  {w w' : List (Slice ι)} {S S' : Set ℂ} {a b : ℕ}

omit [IsEmpty ι] in
/-- Colours below, in and above a row of a list of slices belong to colours of all its rows. -/
theorem exists_rows_of_append {C : Type*} {ε : ℕ} {d : ι → ℕ → C} {u w : List (Slice ι)}
    {c₀ c c₁ : ℕ → C} (hu : Col ε X d u c₀ c) (hw : Col ε X d w c c₁) :
    ∃ F : ℕ → ℕ → C, F 0 = c₀ ∧ F u.length = c ∧ F (u ++ w).length = c₁ ∧
      ∀ k, (hk : k < (u ++ w).length) → SliceCol ε X d (u ++ w)[k] (F k) (F (k + 1)) := by
  induction u generalizing c₀ with
  | nil =>
    cases (hu : c₀ = c)
    obtain ⟨F, h₁, h₂, h₃⟩ := col_iff_exists.1 hw
    exact ⟨F, h₁, h₁, h₂, h₃⟩
  | cons g u ih =>
    obtain ⟨c₂, h₁, h₂⟩ := hu
    obtain ⟨F, rfl, h₃, h₄, h₅⟩ := ih h₂
    refine ⟨fun | 0 => c₀ | k + 1 => F k, rfl, h₃, h₄, fun k hk => ?_⟩
    cases k with
    | zero => exact h₁
    | succ k => exact h₅ k (by simpa using hk)

/-- The colours of the strands of a drawing give a function on the drawing that is constant along
the strings. -/
theorem IsDrawing.exists_function {d : ι → ℕ → Prop} {F : ℕ → ℕ → Prop} {z : ℕ → ℂ}
    (hD : IsDrawing X v s t r A w B S) (hz : HasEvents X v w S z) (hF : IsStrandColouring X w d F) :
    ∃ h : ℂ → Prop, (∀ q ∈ S, ∀ᶠ q' in 𝓝 q, q' ∈ S → h q' = h q) ∧
      ∀ q ∈ S, (∀ k < w.length, (z k).im ≠ q.im) →
        h q = F (storey z w.length q.im) (leftCount S q) := by
  have hG : IsGapColouring X w (fun _ _ => True) fun k t => False → F k t := fun k hk => by
    refine ⟨fun _ _ => by simp, fun _ _ => by simp, ?_⟩
    cases w[k] with
    | min p => trivial
    | max p => trivial
    | disc p i => exact isEmptyElim i
  obtain ⟨h, h₁, h₂⟩ := exists_isPlaneColouring (F := fun k t p => p → F k t) (e := d) hD hz hG
    (by simpa using hF)
  refine ⟨h, fun q hq => ?_, fun q hq hne => (h₂ q hne).trans ?_⟩
  · filter_upwards [h₁.eventually_eq q fun i => isEmptyElim i] with q' h₃ h₄
    exact h₃ (iff_of_true h₄ hq)
  · simp [rowColour, hq]

omit [IsEmpty ι] in
/-- Below and above a drawing the storeys are the lowest and the highest one. -/
theorem IsDrawing.storey_eq_of_im {z : ℕ → ℂ} (hD : IsDrawing X v s t r A w B S)
    (hz : HasEvents X v w S z) {y : ℝ} (hy : y ≤ s ∨ t ≤ y) :
    (∀ k < w.length, (z k).im ≠ y) ∧ (y ≤ s → storey z w.length y = 0) ∧
      (t ≤ y → storey z w.length y = w.length) := by
  have h₁ : ∀ k < w.length, s < (z k).im ∧ (z k).im < t := fun k hk =>
    ⟨(hz.event k hk).lt_im hD.below, (hz.event k hk).im_lt hD.above⟩
  refine ⟨fun k hk h => ?_, fun hy => storey_eq hz.im_lt (Nat.zero_le _) fun i hi =>
    iff_of_false (hy.trans (h₁ i hi).1.le).not_gt (Nat.not_lt_zero i),
    fun hy => storey_eq hz.im_lt le_rfl fun i hi => iff_of_true ((h₁ i hi).2.trans_le hy) hi⟩
  rw [← h] at hy
  exact hy.elim (h₁ k hk).1.not_ge (h₁ k hk).2.not_ge

/-- **A list of slices has no closed string** when every function on a drawing that is constant
along the strings, and false at their ends, is false. -/
theorem IsDrawing.tight (hD : IsDrawing X v s t r A w B S)
    (h : ∀ h : ℂ → Prop, (∀ q ∈ S, ∀ᶠ q' in 𝓝 q, q' ∈ S → h q' = h q) →
      (∀ q ∈ S, q.im ≤ s ∨ t ≤ q.im → ¬ h q) → ∀ q ∈ S, ¬ h q) : Tight X w := by
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  rintro u v rfl c h₁ h₂
  obtain ⟨F, h₃, h₄, h₅, h₆⟩ := exists_rows_of_append h₁ h₂
  obtain ⟨f, hf, hfF⟩ := hD.exists_function hz fun k hk => strandRule_iff.2 (h₆ k hk)
  have key := h f hf fun q hq hq' hfq => by
    obtain ⟨h₇, h₈, h₉⟩ := hD.storey_eq_of_im hz hq'
    rw [hfF q hq h₇] at hfq
    rcases hq' with hq' | hq'
    · rwa [h₈ hq', h₃] at hfq
    · rwa [h₉ hq', h₅] at hfq
  obtain ⟨y, hy, hy', -⟩ := hz.exists_storey_eq_nat (k := u.length) (by simp) 0
  have hruns := hD.runs_take hz hy
  rw [hy', List.take_left] at hruns
  intro k hk
  rcases Nat.lt_or_ge k (row S y).ncard with hk' | hk'
  · obtain ⟨x, hx, rfl⟩ := exists_mem_ncard_eq (hD.finite_level y) hk'
    refine key ⟨x, y⟩ hx ?_
    rw [hfF ⟨x, y⟩ hx hy, hy', h₄, leftCount_eq]
    exact hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rwa [h₁.right hruns j] at hk

/-- A function on a drawing that is constant along the strings gives colours of the strands. -/
theorem IsDrawing.exists_rows {z : ℕ → ℂ} (hD : IsDrawing X v s t r A w B S)
    (hz : HasEvents X v w S z) {f : ℂ → Prop}
    (hf : ∀ q ∈ S, ∀ᶠ q' in 𝓝 q, q' ∈ S → f q' = f q) {c : ℕ → Prop}
    (hc : ∀ q ∈ S, t ≤ q.im → f q = c (leftCount S q)) (d : ι → ℕ → Prop) :
    ∃ F : ℕ → ℕ → Prop, IsStrandColouring X w d F ∧ F w.length = c ∧
      ∀ q ∈ S, (∀ k < w.length, (z k).im ≠ q.im) →
        F (storey z w.length q.im) (leftCount S q) = f q := by
  obtain ⟨F, -, h₁, h₂, h₃⟩ := IsPlaneColouring.exists_colouring (X := X) (v := v) (d := d) (e := d)
    (c := fun j p => p → c j) (h := fun q => q ∈ S → f q) hD hz
    { eventually_eq := fun q _ => by
        by_cases hq : q ∈ S
        · filter_upwards [hf q hq] with q' h₁ h₂
          have h₃ := h₂.2 hq
          simp [hq, h₃, h₁ h₃]
        · exact Eventually.of_forall fun q' h₁ => by simp [hq, h₁]
      below := fun i => isEmptyElim i
      gap := fun i => isEmptyElim i
      mark := fun i => isEmptyElim i
      top := by
        filter_upwards [eventually_ge_atTop t] with y hy x
        exact forall_congr fun hx => hc _ hx hy }
  refine ⟨fun k j => F k j True, h₁, by simp [h₂], fun q hq hne => ?_⟩
  have h₄ := h₃ q hne
  simpa [rowColour, hq] using h₄

/-- **The colours of the strands of two drawings** are the same when every function on the first
drawing that is constant along the strings has the same values at the ends as one on the second. -/
theorem IsDrawing.free_of_free (hD : IsDrawing X v s t r A w B S)
    (hD' : IsDrawing X v' s t r A w' B S')
    (h : ∀ h : ℂ → Prop, (∀ q ∈ S, ∀ᶠ q' in 𝓝 q, q' ∈ S → h q' = h q) →
      ∃ h' : ℂ → Prop, (∀ q ∈ S', ∀ᶠ q' in 𝓝 q, q' ∈ S' → h' q' = h' q) ∧
        ∀ q ∈ S', q.im ≤ s ∨ t ≤ q.im → h' q = h q) {c c' : ℕ → Prop} (hc : Free X w c c') :
    Free X w' c c' := by
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  obtain ⟨z', hz'⟩ := hD'.exists_hasEvents
  obtain ⟨F, h₁, h₂, h₃⟩ := col_iff_exists.1 hc
  obtain ⟨f, hf, hfF⟩ := hD.exists_function hz fun k hk => strandRule_iff.2 (h₃ k hk)
  obtain ⟨f', hf', hff'⟩ := h f hf
  have hrow {y : ℝ} (hy : y ≤ s ∨ t ≤ y) : row S y = row S' y := by
    ext x
    rcases hy with hy | hy
    · exact (hD.below ⟨x, y⟩ hy).trans (hD'.below ⟨x, y⟩ hy).symm
    · exact (hD.above ⟨x, y⟩ hy).trans (hD'.above ⟨x, y⟩ hy).symm
  have hend {q : ℂ} (hq : q ∈ S') (hy : q.im ≤ s ∨ t ≤ q.im) :
      q ∈ S ∧ leftCount S q = leftCount S' q := by
    rw [leftCount_eq, leftCount_eq, hrow hy]
    exact ⟨(Set.ext_iff.1 (hrow hy) q.re).2 hq, rfl⟩
  obtain ⟨F', h₄, h₅, h₆⟩ := hD'.exists_rows hz' hf' (c := c') (fun q hq hy => by
    obtain ⟨h₄, h₅⟩ := hend hq (Or.inr hy)
    obtain ⟨h₆, -, h₇⟩ := hD.storey_eq_of_im hz (Or.inr hy)
    rw [hff' q hq (Or.inr hy), hfF q h₄ h₆, h₇ hy, h₂, h₅]) fun _ _ => False
  have h₇ : Free X w' (F' 0) c' :=
    col_iff_exists.2 ⟨F', rfl, h₅, fun k hk => strandRule_iff.1 (h₄ k hk)⟩
  suffices h : F' 0 = c from h ▸ h₇
  funext k
  rcases Nat.lt_or_ge k A.ncard with hk | hk
  · obtain ⟨x, hx, rfl⟩ := exists_mem_ncard_eq hD.finite_bottom hk
    have hx' : (⟨x, s⟩ : ℂ) ∈ S' := (hD'.below ⟨x, s⟩ le_rfl).2 hx
    have hs : row S' s = A := Set.ext fun x => hD'.below ⟨x, s⟩ le_rfl
    obtain ⟨h₈, h₉⟩ := hend hx' (Or.inl le_rfl)
    obtain ⟨h₁₀, h₁₁, -⟩ := hD.storey_eq_of_im hz (Or.inl le_rfl)
    obtain ⟨h₁₀', h₁₁', -⟩ := hD'.storey_eq_of_im hz' (Or.inl le_rfl)
    have h₁₂ := h₆ _ hx' h₁₀'
    rw [hff' _ hx' (Or.inl le_rfl), hfF _ h₈ h₁₀, h₁₁ le_rfl, h₁₁' le_rfl, h₁, h₉, leftCount_eq,
      hs] at h₁₂
    exact h₁₂
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← h₇.right hD'.runs j, hc.right hD.runs j]

/-! ### Drawings made of strings -/

/-- The set `S` falls into the strings `E j`, closed connected sets that do not meet, each of which
has an end, a point of height at most `s` or at least `t`. -/
structure HasStrings (s t : ℝ) (S : Set ℂ) {J : Type*} (E : J → Set ℂ) : Prop where
  /-- The strings are closed. -/
  isClosed : ∀ j, IsClosed (E j)
  /-- The strings are connected. -/
  isPreconnected : ∀ j, IsPreconnected (E j)
  /-- Different strings do not meet. -/
  eq_of_mem : ∀ i j q, q ∈ E i → q ∈ E j → i = j
  /-- The set is the union of the strings. -/
  eq_iUnion : S = ⋃ j, E j
  /-- Every string has an end. -/
  exists_end : ∀ j, ∃ q ∈ E j, q.im ≤ s ∨ t ≤ q.im

section Strings

variable {J J' : Type*} {E : J → Set ℂ} {E' : J' → Set ℂ} {f : ℂ → Prop} {p q : ℂ}

/-- Strings are carried along by a motion that fixes the ends. -/
theorem HasStrings.image (hE : HasStrings s t S E) {φ : ℂ ≃ₜ ℂ}
    (hφ : ∀ z, z.im ≤ s ∨ t ≤ z.im → φ z = z) : HasStrings s t (φ '' S) fun j => φ '' E j where
  isClosed j := φ.isClosed_image.2 (hE.isClosed j)
  isPreconnected j := (hE.isPreconnected j).image φ φ.continuous.continuousOn
  eq_of_mem := by
    rintro i j _ ⟨z, hz, rfl⟩ ⟨z', hz', h'⟩
    exact hE.eq_of_mem i j z hz (φ.injective h' ▸ hz')
  eq_iUnion := by rw [hE.eq_iUnion, image_iUnion]
  exists_end j := by
    obtain ⟨q, hq, hq'⟩ := hE.exists_end j
    exact ⟨q, ⟨q, hq, hφ q hq'⟩, hq'⟩

/-- A locally constant function is constant on every string. -/
theorem HasStrings.eq_of_mem_string (hE : HasStrings s t S E)
    (hf : ∀ q ∈ S, ∀ᶠ q' in 𝓝 q, q' ∈ S → f q' = f q) {j : J} (hp : p ∈ E j) (hq : q ∈ E j) :
    f p = f q := by
  let _ : TopologicalSpace Prop := ⊥
  have _ : DiscreteTopology Prop := ⟨rfl⟩
  have hS : E j ⊆ S := hE.eq_iUnion ▸ subset_iUnion E j
  refine (hE.isPreconnected j).constant (f := f) (fun x hx => ?_) hp hq
  refine tendsto_nhds_of_eventually_eq (x := f x) ?_
  filter_upwards [nhdsWithin_le_nhds (hf x (hS hx)), self_mem_nhdsWithin] with y h₁ hy
  exact h₁ (hS hy)

/-- Near a point of a string there are no points of other strings. -/
theorem HasStrings.eventually_mem [Finite J] (hE : HasStrings s t S E) {j : J} (hq : q ∈ E j) :
    ∀ᶠ q' in 𝓝 q, q' ∈ S → q' ∈ E j := by
  have h₁ : IsClosed (⋃ i ∈ ({j}ᶜ : Set J), E i) :=
    (toFinite _).isClosed_biUnion fun i _ => hE.isClosed i
  have h₂ : q ∉ ⋃ i ∈ ({j}ᶜ : Set J), E i := fun h => by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
    exact hi (hE.eq_of_mem _ _ q h hq)
  filter_upwards [h₁.isOpen_compl.mem_nhds h₂] with q' h₃ h₄
  rw [hE.eq_iUnion] at h₄
  obtain ⟨i, hi⟩ := mem_iUnion.1 h₄
  by_cases hij : i = j
  · exact hij ▸ hi
  · exact absurd (mem_iUnion₂.2 ⟨i, hij, hi⟩) h₃

/-- When two sets join the same ends, the colours of the one are colours of the other. -/
theorem HasStrings.exists_function [Finite J'] (hE : HasStrings s t S E)
    (hE' : HasStrings s t S' E')
    (h : ∀ p q : ℂ, (p.im ≤ s ∨ t ≤ p.im) → (q.im ≤ s ∨ t ≤ q.im) →
      (∃ j, p ∈ E' j ∧ q ∈ E' j) → ∃ j, p ∈ E j ∧ q ∈ E j)
    (hf : ∀ q ∈ S, ∀ᶠ q' in 𝓝 q, q' ∈ S → f q' = f q) :
    ∃ f' : ℂ → Prop, (∀ q ∈ S', ∀ᶠ q' in 𝓝 q, q' ∈ S' → f' q' = f' q) ∧
      ∀ q ∈ S', q.im ≤ s ∨ t ≤ q.im → f' q = f q := by
  refine ⟨fun q => ∃ j, q ∈ E' j ∧ ∃ p ∈ E' j, (p.im ≤ s ∨ t ≤ p.im) ∧ f p, fun q hq => ?_,
    fun q hq hq' => propext ⟨fun ⟨j, h₁, p, h₂, h₃, h₄⟩ => ?_, fun h₁ => ?_⟩⟩
  · rw [hE'.eq_iUnion] at hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    filter_upwards [hE'.eventually_mem hj] with q' h₁ h₂
    have key : ∀ q ∈ E' j, (∃ i, q ∈ E' i ∧ ∃ p ∈ E' i, (p.im ≤ s ∨ t ≤ p.im) ∧ f p) ↔
        ∃ p ∈ E' j, (p.im ≤ s ∨ t ≤ p.im) ∧ f p := fun q hq =>
      ⟨fun ⟨i, h₃, h₄⟩ => hE'.eq_of_mem i j q h₃ hq ▸ h₄, fun h₃ => ⟨j, hq, h₃⟩⟩
    exact propext ((key q' (h₁ h₂)).trans (key q hj).symm)
  · obtain ⟨i, hp, hq⟩ := h p q h₃ hq' ⟨j, h₂, h₁⟩
    exact (hE.eq_of_mem_string hf hp hq).mp h₄
  · rw [hE'.eq_iUnion] at hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    exact ⟨j, hj, q, hj, hq', h₁⟩

/-- A list of slices has no closed string when its drawing falls into strings with ends. -/
theorem HasStrings.tight (hE : HasStrings s t S E) (hS : IsDrawing X v s t r A w B S) :
    Tight X w := by
  refine hS.tight fun f hf hf' q hq => ?_
  have hq' := hq
  rw [hE.eq_iUnion] at hq'
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq'
  obtain ⟨p, hp, hp'⟩ := hE.exists_end j
  rw [hE.eq_of_mem_string hf hj hp]
  exact hf' p (hE.eq_iUnion ▸ mem_iUnion_of_mem j hp) hp'

/-- **Drawings that join the same ends are carried onto each other.** -/
theorem isCarried_of_hasStrings [Finite J] [Finite J'] (hst : s < t) (hr : 0 < r)
    (hS : IsDrawing X v s t r A w B S) (hS' : IsDrawing X v' s t r A w' B S')
    (hE : HasStrings s t S E) (hE' : HasStrings s t S' E')
    (h : ∀ p q : ℂ, (p.im ≤ s ∨ t ≤ p.im) → (q.im ≤ s ∨ t ≤ q.im) →
      ((∃ j, p ∈ E j ∧ q ∈ E j) ↔ ∃ j, p ∈ E' j ∧ q ∈ E' j)) (hs : s' < s) (ht : t < t') :
    IsCarried s' t' r univ v S v' S' := by
  have hd : discs w = [] := List.eq_nil_iff_forall_not_mem.2 fun i => isEmptyElim i
  exact (isCarried_of_isoIn (σ := false) (isoIn_of_free hS.runs hS'.runs (hE.tight hS)
    (hE'.tight hS') fun c c' => ⟨hS.free_of_free hS' fun f hf => hE.exists_function hE'
      (fun p q hp hq => (h p q hp hq).2) hf, hS'.free_of_free hS fun f hf => hE'.exists_function hE
        (fun p q hp hq => (h p q hp hq).1) hf⟩)
    (valid_iff.2 ⟨hS.runs, fun _ _ i => isEmptyElim i⟩) (hd ▸ List.nodup_nil) hst hr rfl rfl hS hS'
    hs ht).mono le_rfl le_rfl le_rfl fun i => isEmptyElim i

end Strings

end FurtherNotions.PlanarIsotopy
