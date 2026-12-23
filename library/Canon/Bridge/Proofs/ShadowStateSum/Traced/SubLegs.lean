import Canon.Bridge.Proofs.ShadowStateSum.Traced.SubSort
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegsTraced

/-!
# The sorting of some strands of the legs traced

A link that runs along the strands `S` of the legs, and has over their places no other points
than theirs, traces the word that sorts the bundles of these strands. A strand waits at the height
of the last step in which it met one of them.

## Main definitions

* `Canon.ShadowRow.subLineHeight`, `Canon.ShadowRow.subLinePoint`: the points on the lines between
  the steps.

## Main results

* `Canon.ShadowRow.traced_subLegs`;
* `Canon.ShadowRow.exists_mem_subLegCrossings`, `Canon.ShadowRow.subLegCrossings_nodup`.
-/

noncomputable section

namespace Canon.ShadowRow

open Set SlicedTangle
open ChainMail (IsStrandPlacement legStrand legPoint legShadow stepStart twentyFive_le_stepStart
  stepStart_mono groundPoint_legStrand hasDerivAt_groundPoint_legStrand meetHeight meetPoint
  meetPointBelow meetHeight_spec exists_step step_unique slot_succ IsPassed passedRow
  mem_passedRow sortBundles sortCrossings rowStrands pairwise_passedRow crossing_lt_iff
  legLift_add_lt exists_legShadow_deriv_neg contDiff_legShadow legCrossings_nodup)

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type u} [DecidableEq β] {n : ℕ} (S : β → List (Fin n)) (D : Fin n → ℝ × ℝ)
  (L L' : List β)

/-- The entry has a strand that meets another one in the step `k`. -/
def IsSubMoved (k : ℕ) (y : β) : Prop :=
  ∃ z ∈ L, IsPassed L L' k z ∧ S z ≠ [] ∧
    ((y = z ∧ ∀ x, L'[k]? = some x → S x ≠ []) ∨ L'[k]? = some y)

open Classical in
/-- The height at which the strands of an entry wait on the line before the step `k`. -/
def subLineHeight : ℕ → β → ℝ
  | 0, _ => stepStart 0
  | k + 1, y => if IsSubMoved S L L' k y then stepStart (k + 1) else subLineHeight k y

/-- The point of a strand on the line before the step `k`. -/
def subLinePoint (k : ℕ) (a : β × Fin n) : E :=
  legStrand D L L' a.1 a.2 (subLineHeight S L L' k a.1)

variable {S D L L'}

theorem subLineHeight_mem (k : ℕ) (y : β) :
    ∃ j ≤ k, subLineHeight S L L' k y = stepStart j := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    rw [subLineHeight]
    split_ifs
    · exact ⟨k + 1, le_rfl, rfl⟩
    · obtain ⟨j, hj, e⟩ := ih
      exact ⟨j, hj.trans k.le_succ, e⟩

theorem subLineHeight_le (k : ℕ) (y : β) :
    subLineHeight S L L' k y ≤ stepStart k ∧ 25 ≤ subLineHeight S L L' k y := by
  obtain ⟨j, hj, e⟩ := subLineHeight_mem (S := S) (L := L) (L' := L') k y
  rw [e]
  exact ⟨stepStart_mono hj, twentyFive_le_stepStart j⟩

theorem stepStart_le_subLineHeight {m k : ℕ} {y : β} (hmk : m < k)
    (h : IsSubMoved S L L' m y) : stepStart (m + 1) ≤ subLineHeight S L L' k y := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [subLineHeight]
    split_ifs with hk
    · exact stepStart_mono hmk
    · rcases (Nat.lt_succ_iff.1 hmk).eq_or_lt with rfl | hlt
      exacts [absurd h hk, ih hlt]

/-- Two strands that meet in a step move their entries. -/
theorem isSubMoved_of_meet {m : ℕ} (hm : m < L'.length) {a b : β × Fin n} (ha : a.1 ∈ L)
    (hb : b.1 ∈ L) (haS : a.2 ∈ S a.1) (hbS : b.2 ∈ S b.1)
    (h : (a.1 = L'[m] ∧ IsPassed L L' m b.1) ∨ (b.1 = L'[m] ∧ IsPassed L L' m a.1)) :
    IsSubMoved S L L' m a.1 := by
  rcases h with ⟨e, q⟩ | ⟨e, q⟩
  · exact ⟨b.1, hb, q, List.ne_nil_of_mem hbS, .inr (by rw [e, List.getElem?_eq_getElem])⟩
  · refine ⟨a.1, ha, q, List.ne_nil_of_mem haS, .inl ⟨rfl, fun x hx => ?_⟩⟩
    rw [List.getElem?_eq_getElem hm, Option.some.injEq] at hx
    exact List.ne_nil_of_mem (hx ▸ e ▸ hbS)

variable (hD : IsStrandPlacement D) (hp : L.Perm L') (hn : L'.Nodup)
include hD hp hn

variable {K : Link}
  (hfib : ∀ a : β × Fin n, a.1 ∈ L → ∀ h ∈ Icc (25 : ℝ) (stepStart L'.length), ∀ q ∈ K.image,
    groundPoint q = groundPoint (legStrand D L L' a.1 a.2 h) →
      ∃ b : β × Fin n, b.1 ∈ L ∧ b.2 ∈ S b.1 ∧ q = legStrand D L L' b.1 b.2 h)
include hfib

/-- A strand above the line before the step `k`, up to the end of the step, is simple but at its
meetings in the step with the strands `S`. -/
theorem isSimplePoint_subLeg {k : ℕ} (hk : k < L'.length) {a : β × Fin n} (ha : a.1 ∈ L)
    (haS : a.2 ∈ S a.1) {h : ℝ} (h₀ : subLineHeight S L L' k a.1 < h)
    (h₁ : h ≤ stepStart (k + 1))
    (hmeet : ∀ b, b.1 ∈ L → b.2 ∈ S b.1 →
      (b.1 = L'[k] ∧ IsPassed L L' k a.1 → h ≠ meetHeight D L L' a b) ∧
      (a.1 = L'[k] ∧ IsPassed L L' k b.1 → h ≠ meetHeight D L L' b a)) :
    K.IsSimplePoint (legStrand D L L' a.1 a.2 h) := by
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  have h25 : 25 ≤ h := (subLineHeight_le k a.1).2.trans h₀.le
  obtain ⟨b, hb, hbS, rfl⟩ := hfib a ha h ⟨h25, h₁.trans (stepStart_mono hk)⟩ q hq eq
  by_contra hne
  have hab : a ≠ b := fun e => hne (by rw [e])
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, hm, hwin, hpair⟩ := exists_step hD hp hn ha hb hab (by linarith) eq.symm
  have hmk : m ≤ k := by
    by_contra hlt
    have := stepStart_mono (Nat.succ_le_of_lt (not_le.1 hlt))
    linarith [hwin.1]
  rcases hmk.eq_or_lt with rfl | hmk
  · rcases hpair with hab' | hab'
    · exact (hmeet b hb hbS).2 hab'
        ((meetHeight_spec hD hp hn hm hb hab'.2 hab'.1).2.2 h (by linarith) eq)
    · exact (hmeet b hb hbS).1 hab'
        ((meetHeight_spec hD hp hn hm ha hab'.2 hab'.1).2.2 h (by linarith) eq.symm)
  · have := stepStart_le_subLineHeight hmk (isSubMoved_of_meet hm ha hb haS hbS hpair)
    have : stepStart (m + 1) = stepStart m + 1 := by simp [stepStart]; ring
    linarith [hwin.2]

/-- Between the line before a step and the step a strand is simple. -/
theorem isSimplePoint_above_subLine {k : ℕ} (hk : k ≤ L'.length) {a : β × Fin n} (ha : a.1 ∈ L)
    (haS : a.2 ∈ S a.1) {h : ℝ} (h₀ : subLineHeight S L L' k a.1 < h) (h₁ : h ≤ stepStart k) :
    K.IsSimplePoint (legStrand D L L' a.1 a.2 h) := by
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  have h25 : 25 ≤ h := (subLineHeight_le k a.1).2.trans h₀.le
  obtain ⟨b, hb, hbS, rfl⟩ := hfib a ha h ⟨h25, h₁.trans (stepStart_mono hk)⟩ q hq eq
  by_contra hne
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, hm, hwin, hpair⟩ :=
    exists_step hD hp hn ha hb (fun e => hne (by rw [e])) (by linarith) eq.symm
  have hmk : m < k := by
    by_contra hlt
    linarith [hwin.1, stepStart_mono (not_lt.1 hlt)]
  have := stepStart_le_subLineHeight hmk (isSubMoved_of_meet hm ha hb haS hbS hpair)
  have : stepStart (m + 1) = stepStart m + 1 := by simp [stepStart]; ring
  linarith [hwin.2]

theorem isSimplePoint_subLinePoint {k : ℕ} (hk : k ≤ L'.length) {a : β × Fin n} (ha : a.1 ∈ L) :
    K.IsSimplePoint (subLinePoint S D L L' k a) := by
  obtain ⟨j, hj, e⟩ := subLineHeight_mem (S := S) (L := L) (L' := L') k a.1
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  rw [subLinePoint, e] at eq ⊢
  obtain ⟨b, hb, -, rfl⟩ := hfib a ha _
    ⟨twentyFive_le_stepStart j, stepStart_mono (hj.trans hk)⟩ q hq eq
  by_contra hne
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, -, hwin, -⟩ := exists_step hD hp hn ha hb (fun e => hne (by rw [e]))
    (by linarith [twentyFive_le_stepStart j]) eq.symm
  have h₀ : (m : ℝ) < j := by
    have := hwin.1
    simp only [stepStart] at this
    linarith
  have h₁ : (m : ℝ) + 1 ≤ j := by exact_mod_cast (show m < j by exact_mod_cast h₀)
  have := hwin.2
  simp only [stepStart] at this
  linarith

variable {κ : Type v} {e : β × Fin n → TangleEnd κ}
  (hfollow : ∀ a : β × Fin n, a.1 ∈ L → a.2 ∈ S a.1 →
    K.Follows (e a).2 (legStrand D L L' a.1 a.2) (Icc 25 (stepStart L'.length)))
include hfollow

/-- Above the line before a step a strand runs by its meetings `ts` in the step to the next. -/
theorem visits_subStep {k : ℕ} (hk : k < L'.length) {a : β × Fin n} (ha : a.1 ∈ L)
    (haS : a.2 ∈ S a.1) (hmv : IsSubMoved S L L' k a.1) {ts : List ℝ} (hts : ts ≠ [])
    (hsorted : ts.Pairwise (· < ·))
    (hwin : ∀ t ∈ ts, t ∈ Ioo (stepStart k + 1 / 4) (stepStart k + 3 / 4))
    (hall : ∀ b, b.1 ∈ L → b.2 ∈ S b.1 →
      (b.1 = L'[k] ∧ IsPassed L L' k a.1 → meetHeight D L L' a b ∈ ts) ∧
      (a.1 = L'[k] ∧ IsPassed L L' k b.1 → meetHeight D L L' b a ∈ ts)) :
    K.Visits (e a).2 (subLinePoint S D L L' k a) (ts.map (legStrand D L L' a.1 a.2))
      (subLinePoint S D L L' (k + 1) a) := by
  have h₀ := subLineHeight_le (S := S) (L := L) (L' := L') k a.1
  have hsucc : subLineHeight S L L' (k + 1) a.1 = stepStart (k + 1) := by
    rw [subLineHeight, if_pos hmv]
  have hend : stepStart (k + 1) = stepStart k + 1 := by simp [stepStart]; ring
  have hsimp := isSimplePoint_subLinePoint hD hp hn hfib (k := k + 1) hk ha
  rw [subLinePoint, hsucc] at hsimp
  rw [subLinePoint, subLinePoint, hsucc]
  refine (hfollow a ha haS).visits
    (Icc_subset_Icc h₀.2 (stepStart_mono hk)) hts ?_ (fun s hs hnot => ?_) hsimp
  · rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun x hx => ?_, hsorted, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · linarith [(hwin x hx).1, h₀.1]
      · rw [List.mem_singleton.1 hx]
        linarith [h₀.1]
    · rw [List.mem_singleton.1 hy]
      linarith [(hwin x hx).2]
  · exact isSimplePoint_subLeg hD hp hn hfib hk ha haS hs.1 hs.2.le fun b hb hbS =>
      ⟨fun hh e => hnot (e ▸ (hall b hb hbS).1 hh), fun hh e => hnot (e ▸ (hall b hb hbS).2 hh)⟩

variable (hS : ∀ y, (S y).Pairwise (· < ·))
include hS

omit hp hn hfib hfollow hD [DecidableEq β] in
theorem subRow_sublist (R : List β) : (subRow S R).Sublist (rowStrands R) := by
  induction R with
  | nil => exact List.nil_sublist _
  | cons y R ih =>
    refine List.Sublist.append ?_ ih
    simp only [List.ofFn_eq_map]
    refine List.Sublist.map _ ?_
    exact List.sublist_of_subperm_of_pairwise
      ((hS y).nodup.subperm fun m _ => List.mem_finRange m) (hS y) (List.pairwise_lt_finRange n)

/-- **The word that sorts the bundles of the strands is traced by the legs.** -/
theorem traced_subLegs {ends : β → List (TangleEnd κ)}
    (he : ∀ y, ends y = (S y).map fun m => e (y, m)) :
    Traced K (sortBundles (Coupon := NoCoupon κ) ends L L' hp).slices
      ((subRow S L).map (subLinePoint S D L L' 0))
      ((subRow S L').map (subLinePoint S D L L' L'.length))
      (subSortCrossings S L L' (meetPoint D L L') (meetPointBelow D L L') 0) := by
  refine traced_subSortBundles he hn hp
    (fun k hk a ha _ => isSimplePoint_subLinePoint hD hp hn hfib hk ha)
    (fun k hk a ha _ hnp hne => ?_) (fun k hk a ha => ?_) (fun k hk b hb => ?_)
    fun k hk a ha b hb => ?_
  · simp only [subLinePoint]
    rw [subLineHeight, if_neg]
    rintro ⟨z, -, hz, -, ⟨rfl, -⟩ | e⟩
    · exact hnp hz
    · rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
      exact hne e.symm
  · obtain ⟨haR, haS⟩ := mem_subRow.1 ha
    obtain ⟨haL, hpass⟩ := (mem_passedRow hp hn hk).1 haR
    have hx : L'[k] ∈ L := hp.mem_iff.2 (List.getElem_mem hk)
    have hwant : ¬IsPassed L L' k L'[k] := ((slot_succ hp hn hk hx).1 rfl).2.2
    rcases eq_or_ne (S L'[k]) [] with hnil | hne
    · have : subLineHeight S L L' (k + 1) a.1 = subLineHeight S L L' k a.1 := by
        rw [subLineHeight, if_neg]
        rintro ⟨z, -, -, -, ⟨-, hall⟩ | e⟩
        · exact hall _ (List.getElem?_eq_getElem hk) hnil
        · rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
          exact hwant (e.symm ▸ hpass)
      simp only [subRow, List.flatMap_cons, List.flatMap_nil, hnil, List.map_nil, List.append_nil,
        subLinePoint, this]
      exact .nil _
    have hts : (subRow S [L'[k]]).map (meetPoint D L L' a) =
        (((S L'[k]).map fun i : Fin n => (L'[k], i)).map (meetHeight D L L' a)).map
          (legStrand D L L' a.1 a.2) := by
      simp [subRow, Function.comp_def, meetPoint]
    rw [hts]
    refine visits_subStep hD hp hn hfib hfollow hk haL haS
      ⟨a.1, haL, hpass, List.ne_nil_of_mem haS, .inl ⟨rfl, fun x hx => ?_⟩⟩
      (by simpa using hne) ?_ ?_ ?_
    · rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hx
      exact hx ▸ hne
    · rw [List.pairwise_map, List.pairwise_map]
      have key : ∀ i j : Fin n, i < j →
          meetHeight D L L' a (L'[k], i) < meetHeight D L L' a (L'[k], j) := fun i j hij => by
        obtain ⟨w, ew, -⟩ := meetHeight_spec hD hp hn hk haL hpass (b := (L'[k], i)) rfl
        obtain ⟨w', ew', -⟩ := meetHeight_spec hD hp hn hk haL hpass (b := (L'[k], j)) rfl
        rw [crossing_lt_iff hp hn hk haL haL hpass hpass w w' ew.symm ew'.symm]
        linarith [hD.strictMono hij]
      exact (hS _).imp fun {i j} hij => key i j hij
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      refine (meetHeight_spec hD hp hn hk haL hpass ?_).1
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      rfl
    · refine fun b _ hbS => ⟨fun ⟨e, _⟩ => List.mem_map.2 ⟨b, ?_, rfl⟩,
        fun ⟨e, _⟩ => absurd (e ▸ hpass) hwant⟩
      obtain ⟨y, i⟩ := b
      cases e
      exact List.mem_map.2 ⟨i, hbS, rfl⟩
  · obtain ⟨y, i⟩ := b
    obtain ⟨hyk, hbS⟩ := mem_subRow.1 hb
    obtain rfl : y = L'[k] := by simpa using hyk
    set b : β × Fin n := (L'[k], i) with hbdef
    have hbL : b.1 ∈ L := hp.mem_iff.2 (List.getElem_mem hk)
    set T := subRow S (passedRow L L' k b.1) with hT
    have hts : T.reverse.map (meetPointBelow D L L' · b) =
        (T.reverse.map (meetHeight D L L' · b)).map (legStrand D L L' b.1 b.2) := by
      simp [meetPointBelow, Function.comp_def]
    rw [hts]
    rcases eq_or_ne T [] with hnil | hne
    · have : subLineHeight S L L' (k + 1) b.1 = subLineHeight S L L' k b.1 := by
        rw [subLineHeight, if_neg]
        rintro ⟨z, hz, hp', hzS, -⟩
        obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hzS
        have := mem_subRow.2 (show ((z, m) : β × Fin n).1 ∈ passedRow L L' k b.1 ∧ m ∈ S z from
          ⟨(mem_passedRow hp hn hk).2 ⟨hz, hp'⟩, hm⟩)
        rw [← hT, hnil] at this
        exact List.not_mem_nil this
      simp only [hnil, List.reverse_nil, List.map_nil, subLinePoint, this]
      exact .nil _
    obtain ⟨a₀, T', hTe⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨ha₀R, ha₀S⟩ := mem_subRow.1 (show a₀ ∈ T by rw [hTe]; exact List.mem_cons_self)
    obtain ⟨ha₀, hp₀⟩ := (mem_passedRow hp hn hk).1 ha₀R
    refine visits_subStep hD hp hn hfib hfollow hk hbL hbS
      ⟨a₀.1, ha₀, hp₀, List.ne_nil_of_mem ha₀S, .inr (by rw [List.getElem?_eq_getElem hk])⟩
      (by simp [hne]) ?_ ?_ ?_
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine ((pairwise_passedRow hD hp hn hk).sublist (subRow_sublist hS _)).imp_of_mem
        fun {a a'} ha ha' hlt => ?_
      obtain ⟨haL, hpa⟩ := (mem_passedRow hp hn hk).1 (mem_subRow.1 ha).1
      obtain ⟨ha'L, hpa'⟩ := (mem_passedRow hp hn hk).1 (mem_subRow.1 ha').1
      obtain ⟨w, ew, -⟩ := meetHeight_spec hD hp hn hk haL hpa (b := b) rfl
      obtain ⟨w', ew', -⟩ := meetHeight_spec hD hp hn hk ha'L hpa' (b := b) rfl
      rw [crossing_lt_iff hp hn hk ha'L haL hpa' hpa w' w ew'.symm ew.symm]
      linarith
    · intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      obtain ⟨haL, hpa⟩ := (mem_passedRow hp hn hk).1 (mem_subRow.1 (List.mem_reverse.1 ha)).1
      exact (meetHeight_spec hD hp hn hk haL hpa rfl).1
    · refine fun a haL haS => ⟨fun ⟨_, hb'⟩ => absurd hb' ((slot_succ hp hn hk hbL).1 rfl).2.2,
        fun ⟨_, hpa⟩ => List.mem_map.2 ⟨a, List.mem_reverse.2 ?_, rfl⟩⟩
      exact mem_subRow.2 ⟨(mem_passedRow hp hn hk).2 ⟨haL, hpa⟩, haS⟩
  · obtain ⟨haR, haS⟩ := mem_subRow.1 ha
    obtain ⟨haL, hpa⟩ := (mem_passedRow hp hn hk).1 haR
    obtain ⟨y, i⟩ := b
    obtain ⟨hyk, hbS⟩ := mem_subRow.1 hb
    obtain rfl : y = L'[k] := by simpa using hyk
    set b : β × Fin n := (L'[k], i) with hbdef
    have hbL : b.1 ∈ L := hp.mem_iff.2 (List.getElem_mem hk)
    obtain ⟨hw, ew, -⟩ := meetHeight_spec hD hp hn hk haL hpa (b := b) rfl
    set h := meetHeight D L L' a b
    have hI : h ∈ Icc 25 (stepStart L'.length) := by
      have h₁ := stepStart_mono (Nat.succ_le_of_lt hk)
      have h₂ : stepStart (k + 1) = stepStart k + 1 := by simp [stepStart]; ring
      constructor <;> linarith [hw.1, hw.2, twentyFive_le_stepStart k]
    refine ⟨?_, ?_, ?_⟩
    · simp only [meetPoint, meetPointBelow, groundPoint_legStrand]
      exact Prod.ext ew rfl
    · simp only [meetPoint, meetPointBelow, legStrand, legPoint, if_true]
      simpa using legLift_add_lt hp hn hk hpa hw (hD.abs_snd_le b.2)
        (hD.abs_snd_le a.2)
    · refine Link.Follows.turnsLeft (hfollow a haL haS) (hfollow b hbL hbS) hI hI
        (hasDerivAt_groundPoint_legStrand a.1 a.2 h)
        (hasDerivAt_groundPoint_legStrand b.1 b.2 h) ?_
      obtain ⟨d, hd, hder⟩ := exists_legShadow_deriv_neg hp hn hk haL hpa hw
        (D b.2).1 (D a.2).1
      have := hder.unique ((((contDiff_legShadow b.1 _).differentiable (by simp) h).hasDerivAt).sub
        (((contDiff_legShadow a.1 _).differentiable (by simp) h).hasDerivAt))
      simp only [Link.planeCross]
      linarith

omit hfollow hS

/-- Between the first and the last line every double point on a leg of the strands is a crossing
of a step. -/
theorem exists_mem_subLegCrossings {a : β × Fin n} (ha : a.1 ∈ L) (haS : a.2 ∈ S a.1) {h : ℝ}
    (hh : h ∈ Icc 25 (stepStart L'.length))
    (hd : ¬K.IsSimplePoint (legStrand D L L' a.1 a.2 h)) :
    ∃ x ∈ subSortCrossings S L L' (meetPoint D L L') (meetPointBelow D L L') 0,
      legStrand D L L' a.1 a.2 h = x.1 ∨ legStrand D L L' a.1 a.2 h = x.2 := by
  by_contra hno
  push Not at hno
  refine hd (Link.isSimplePoint_of_forall fun q hq eq => ?_)
  obtain ⟨b, hb, hbS, rfl⟩ := hfib a ha h hh q hq eq
  by_contra hne
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, hm, hwin, hpair⟩ := exists_step hD hp hn ha hb (fun e => hne (by rw [e]))
    (by linarith [hh.1]) eq.symm
  have mem : ∀ a b : β × Fin n, a.1 ∈ L → a.2 ∈ S a.1 → b.2 ∈ S b.1 → IsPassed L L' m a.1 →
      b.1 = L'[m] → (meetPoint D L L' a b, meetPointBelow D L L' a b) ∈
        subSortCrossings S L L' (meetPoint D L L') (meetPointBelow D L L') 0 :=
      fun a b ha haS hbS hpa hb => by
    refine List.mem_flatMap.2 ⟨m, by simp [hm], List.mem_flatMap.2 ⟨L'[m], ?_, ?_⟩⟩
    · rw [List.drop_eq_getElem_cons hm, List.take_succ_cons]
      exact List.mem_cons_self
    · refine List.mem_flatMap.2 ⟨a, List.mem_reverse.2
        (mem_subRow.2 ⟨(mem_passedRow hp hn hm).2 ⟨ha, hpa⟩, haS⟩), List.mem_map.2 ⟨b, ?_, rfl⟩⟩
      exact mem_subRow.2 ⟨by simp [hb], hbS⟩
  rcases hpair with ⟨e, q⟩ | ⟨e, q⟩
  · have := (meetHeight_spec hD hp hn hm hb q e).2.2 h (by linarith [hh.1]) eq
    exact (hno _ (mem b a hb hbS haS q e)).2 (by simp [meetPointBelow, ← this])
  · have := (meetHeight_spec hD hp hn hm ha q e).2.2 h (by linarith [hh.1]) eq.symm
    exact (hno _ (mem a b ha haS hbS q e)).1 (by simp [meetPoint, ← this])

omit hfib
include hS

omit hD hp hn in
theorem subSortCrossings_sublist (up lo : β × Fin n → β × Fin n → E) (k : ℕ) :
    (subSortCrossings S L L' up lo k).Sublist (sortCrossings L L' up lo k) := by
  refine List.Sublist.flatMap_right _ fun j _ => List.Sublist.flatMap_right _ fun x _ => ?_
  refine ((List.Sublist.flatMap_right _ fun a _ => (subRow_sublist hS [x]).map _)).trans ?_
  exact (subRow_sublist hS _).reverse.flatMap _

/-- Different crossings of the steps lie over different points of the plane, inside the steps. -/
theorem subLegCrossings_nodup :
    ((subSortCrossings S L L' (meetPoint D L L') (meetPointBelow D L L') 0).map
        fun x => groundPoint x.1).Nodup ∧
      ∀ x ∈ subSortCrossings S L L' (meetPoint D L L') (meetPointBelow D L L') 0,
        (groundPoint x.1).2 ∈ Ioo (25 : ℝ) (stepStart L'.length) := by
  obtain ⟨h₁, h₂⟩ := legCrossings_nodup hD hp hn
  exact ⟨h₁.sublist ((subSortCrossings_sublist hS _ _ 0).map _),
    fun x hx => h₂ x ((subSortCrossings_sublist hS _ _ 0).subset hx)⟩

end Canon.ShadowRow

end
