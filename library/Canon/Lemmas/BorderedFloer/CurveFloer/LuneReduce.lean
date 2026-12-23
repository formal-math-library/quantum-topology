/-
The root face of a lune after a step with an empty gap is removed.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneFace
import Mathlib.Data.Finset.Image

/-!
# Removing a step from a lune

An interior step with an empty gap plays one of five roles in the root face of a lune: it lies
inside a child, is a letter between two children, is a child by itself, or is the first or the
last step of a child.  In each case the walk without it is again a lune; its root face, together
with the role, gives the old one back.

## Main definitions

* `BorderedFloer.CurveFloer.StepRole`: the five roles.

## Main results

* `BorderedFloer.CurveFloer.IsFace.exists_stepRole`
-/

namespace BorderedFloer.CurveFloer

variable {w : ℕ → ℝ} {i j t : ℕ} {S : Finset ℕ}

/-- The step `k` is left, with its ends, when the step `t` is removed; of the two neighbours
only the first is counted as left. -/
def IsKept (t : ℕ) (R : Finset ℕ) (k : ℕ) : Prop :=
  k ≠ t ∧ k ≠ t + 1 ∧ newIndex t k ∈ R

/-- How the step `t` lies in the root face `S` of a lune above the axis, and how `S` is obtained
from the root face `R` after the removal of `t`. -/
inductive StepRole (w : ℕ → ℝ) (t : ℕ) (S R : Finset ℕ) : Prop
  /-- The step lies inside a child. -/
  | deep (a b : ℕ) (ha : a ∈ R) (hb : b ∈ R) (hat : a + 1 < t) (htb : t ≤ b)
      (hbetween : ∀ c ∈ R, c ≤ a ∨ b ≤ c) (hl : IsLune w false (a + 1) (b + 2))
      (htR : t - 1 ∉ R) (hS : ∀ k, k ∈ S ↔ IsKept t R k) : StepRole w t S R
  /-- The step is a letter between two children, which become one. -/
  | middle (a b : ℕ) (K : Finset ℕ) (ha : a ∈ R) (hb : b ∈ R) (hat : a + 1 < t) (htb : t ≤ b)
      (hbetween : ∀ c ∈ R, c ≤ a ∨ b ≤ c) (hK : IsFace (removeStep w t) false (a + 1) b K)
      (htK : t - 1 ∈ K) (hp₁ : w (b + 2) < w t) (hp₂ : w t < w (a + 1)) (htR : t - 1 ∉ R)
      (hS : ∀ k, k ∈ S ↔ k = t ∨ IsKept t R k) : StepRole w t S R
  /-- The step is a child by itself. -/
  | leaf (hpq : w (t + 1) < w t) (hl : t - 1 ∈ S) (htR : t - 1 ∈ R)
      (hS : ∀ k, k ∈ S ↔ k = t + 1 ∨ IsKept t R k) : StepRole w t S R
  /-- The step begins a child. -/
  | first (a b : ℕ) (ha : a ∈ R) (hb : b ∈ R) (hta : t ≤ a + 1) (hab : a + 1 < b)
      (hbetween : ∀ c ∈ R, c ≤ a ∨ b ≤ c) (hb' : removeStep w t b < w t)
      (ha' : w t < removeStep w t (a + 1)) (hpq : w t < w (t + 1)) (hl : t - 1 ∈ S)
      (htR : t - 1 ∈ R) (hS : ∀ k, k ∈ S ↔ IsKept t R k ∧ (k < t ∨ b + 2 ≤ k)) :
      StepRole w t S R
  /-- The step ends a child. -/
  | last (a b : ℕ) (ha : a ∈ R) (hb : b ∈ R) (hbt : b < t) (hab : a + 1 < b)
      (hbetween : ∀ c ∈ R, c ≤ a ∨ b ≤ c) (hb' : removeStep w t b < w t)
      (ha' : w t < removeStep w t (a + 1)) (hpq : w t < w (t + 1)) (hl : t + 1 ∈ S)
      (htR : t - 1 ∈ R)
      (hS : ∀ k, k ∈ S ↔ k = t + 1 ∨ (IsKept t R k ∧ (k ≤ a ∨ t + 2 ≤ k))) :
      StepRole w t S R

/-- A lune not meeting the removed step is left as it is. -/
theorem IsLune.removeStep_of_disjoint {up : Bool} {p q : ℕ} (h : IsLune w up p q)
    (hpq : q < t ∨ t + 2 ≤ p) :
    IsLune (removeStep w t) up (newIndex t p) (newIndex t q) :=
  h.comp (fun _ hk hk' => removeStep_newIndex w (by omega) (by omega))
    (fun k hk hk' => by unfold newIndex; split_ifs <;> omega)

/-- A remaining step keeps its direction. -/
theorem forward_removeStep {up : Bool} {a : ℕ} (h₁ : a + 1 ≠ t) (h₂ : a ≠ t) (h₃ : a ≠ t + 1) :
    (Forward (removeStep w t) up (newIndex t a) (newIndex t a + 1) ↔ Forward w up a (a + 1)) ∧
      (Forward (removeStep w t) up (newIndex t a + 1) (newIndex t a) ↔
        Forward w up (a + 1) a) := by
  have e : newIndex t a + 1 = newIndex t (a + 1) := by unfold newIndex; split_ifs <;> omega
  have e₁ : removeStep w t (newIndex t a) = w a := removeStep_newIndex w h₂ h₃
  have e₂ : removeStep w t (newIndex t (a + 1)) = w (a + 1) :=
    removeStep_newIndex w h₁ (by omega)
  simp only [Forward, e, e₁, e₂, and_self]

/-- The ends of the step that replaces the two neighbours of `t`. -/
theorem removeStep_joined (w : ℕ → ℝ) (ht : 0 < t) :
    removeStep w t (t - 1) = w (t - 1) ∧ removeStep w t t = w (t + 2) := by
  simp [removeStep, oldIndex, show t - 1 < t by omega]

/-- The ways in which the two neighbours of a removed step can run. -/
theorem join_cases {e p q f : ℝ} (heq : e ≠ q) (hfp : f ≠ p)
    (hef : e ≠ f) (he : ¬((p < e ∧ e < q) ∨ (q < e ∧ e < p)))
    (hf : ¬((p < f ∧ f < q) ∨ (q < f ∧ f < p)))
    (hc : ((e < q ∧ q < p) ∨ (p < q ∧ q < e)) ↔ ((e < f ∧ f < p) ∨ (p < f ∧ f < e))) :
    (p < q → (e < p → q < f → e < f) ∧ (e < p → f < q → f < e) ∧
      (p < e → q < f → f < e) ∧ ¬(p < e ∧ f < q)) ∧
    (q < p → (e < p → e < f) ∧ (q < f → e < f) ∧ (p < e → f < q → f < e)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨fun _ _ => by linarith, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun ⟨h₁, h₂⟩ => ?_⟩ <;>
      grind
  · refine ⟨fun h₁ => ?_, fun h₁ => ?_, fun _ _ => by linarith⟩ <;> grind

/-- The step that replaces the two neighbours of `t`. -/
theorem IsMeanderWalk.join (hw : IsMeanderWalk w i j) (ht : i < t) (ht' : t + 1 < j)
    (hfree : GapFree w i j t) :
    (w t < w (t + 1) → (w (t - 1) < w t → w (t + 1) < w (t + 2) → w (t - 1) < w (t + 2)) ∧
      (w (t - 1) < w t → w (t + 2) < w (t + 1) → w (t + 2) < w (t - 1)) ∧
      (w t < w (t - 1) → w (t + 1) < w (t + 2) → w (t + 2) < w (t - 1)) ∧
      ¬(w t < w (t - 1) ∧ w (t + 2) < w (t + 1))) ∧
    (w (t + 1) < w t → (w (t - 1) < w t → w (t - 1) < w (t + 2)) ∧
      (w (t + 1) < w (t + 2) → w (t - 1) < w (t + 2)) ∧
      (w t < w (t - 1) → w (t + 2) < w (t + 1) → w (t + 2) < w (t - 1))) := by
  have hc := hw.noncrossing (t - 1) (t + 1) (by omega) (by omega) (by omega) ht' (by omega)
    (Nat.even_iff.2 (by omega))
  simp only [InGap, show t - 1 + 1 = t by omega] at hc
  exact join_cases
    (hw.ne (by omega) (by omega) (by omega) ht'.le (by omega))
    (hw.ne (by omega) (by omega) ht.le (by omega) (by omega))
    (hw.ne (by omega) (by omega) (by omega) (by omega) (by omega))
    (hfree (t - 1) (by omega) (by omega)) (hfree (t + 2) (by omega) (by omega)) hc

/-- The peak when two faces that meet at the removed backward step become one. -/
theorem IsMeanderWalk.join_peak (hw : IsMeanderWalk w i j) (ht : i < t) (ht' : t + 1 < j)
    (hfree : GapFree w i j t) (hpq : w t < w (t + 1)) {T₁ T₂ : Finset ℕ} {P₁ P₂ : ℕ}
    (h₁ : t - 1 ∈ T₁) (h₂ : t + 1 ∈ T₂) (hne₁ : ∀ a ∈ T₁, a ≠ t ∧ a ≠ t + 1)
    (hne₂ : ∀ a ∈ T₂, a ≠ t ∧ a + 1 ≠ t) (hP₁ : P₁ ∈ T₁) (hf₁ : Forward w true P₁ (P₁ + 1))
    (hb₁ : ∀ a ∈ T₁, a ≠ P₁ → Forward w true (a + 1) a) (hP₂ : P₂ ∈ T₂)
    (hf₂ : Forward w true P₂ (P₂ + 1))
    (hb₂ : ∀ a ∈ T₂, a ≠ P₂ → Forward w true (a + 1) a) :
    ∃ P ∈ (T₁ ∪ T₂).image (newIndex t), Forward (removeStep w t) true P (P + 1) ∧
      ∀ a ∈ (T₁ ∪ T₂).image (newIndex t), a ≠ P → Forward (removeStep w t) true (a + 1) a := by
  have e₁ : newIndex t (t - 1) = t - 1 := by simp [newIndex]; omega
  have e₂ : newIndex t (t + 1) = t - 1 := by simp [newIndex]
  obtain ⟨hFF, hFB, hBF, hBB⟩ := (hw.join ht ht' hfree).1 hpq
  obtain ⟨r₁, r₂⟩ := removeStep_joined w (t := t) (by omega)
  have et : t - 1 + 1 = t := by omega
  -- the directions of the neighbours
  have n₁ : P₁ = t - 1 → w (t - 1) < w t := fun e => by subst e; simpa [Forward, et] using hf₁
  have n₁' : P₁ ≠ t - 1 → w t < w (t - 1) := fun e => by
    simpa [Forward, et] using hb₁ _ h₁ (Ne.symm e)
  have n₂ : P₂ = t + 1 → w (t + 1) < w (t + 2) := fun e => by subst e; simpa [Forward] using hf₂
  have n₂' : P₂ ≠ t + 1 → w (t + 2) < w (t + 1) := fun e => by
    simpa [Forward] using hb₂ _ h₂ (Ne.symm e)
  have joined_back : ¬(P₁ = t - 1 ∧ P₂ = t + 1) →
      Forward (removeStep w t) true (newIndex t (t - 1) + 1) (newIndex t (t - 1)) := by
    intro h
    rw [e₁, et]
    simp only [Forward, if_true, r₁, r₂]
    by_cases g₁ : P₁ = t - 1
    · exact hFB (n₁ g₁) (n₂' fun g₂ => h ⟨g₁, g₂⟩)
    · by_cases g₂ : P₂ = t + 1
      · exact hBF (n₁' g₁) (n₂ g₂)
      · exact absurd ⟨n₁' g₁, n₂' g₂⟩ hBB
  have back : ∀ a ∈ (T₁ ∪ T₂), newIndex t a ≠ t - 1 → a ≠ P₁ → a ≠ P₂ →
      Forward (removeStep w t) true (newIndex t a + 1) (newIndex t a) := by
    intro a ha hne g₁ g₂
    have hat : a + 1 ≠ t ∧ a ≠ t + 1 := by
      constructor <;> rintro h <;> apply hne
      · rw [show a = t - 1 by omega, e₁]
      · rw [h, e₂]
    rcases Finset.mem_union.1 ha with ha | ha
    · exact (forward_removeStep hat.1 (hne₁ a ha).1 hat.2).2.2 (hb₁ a ha g₁)
    · exact (forward_removeStep hat.1 (hne₂ a ha).1 hat.2).2.2 (hb₂ a ha g₂)
  by_cases g₁ : P₁ = t - 1 <;> by_cases g₂ : P₂ = t + 1
  · refine ⟨newIndex t (t - 1), Finset.mem_image.2 ⟨_, Finset.mem_union_left _ h₁, rfl⟩, ?_, ?_⟩
    · rw [e₁, et]
      simpa only [Forward, if_true, r₁, r₂] using hFF (n₁ g₁) (n₂ g₂)
    · intro b hb hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact back a ha (by rwa [e₁] at hne) (fun h => hne (by rw [h, g₁]))
        (fun h => hne (by rw [h, g₂, e₂, e₁]))
  · have hP : P₂ + 1 ≠ t ∧ P₂ ≠ t := ⟨(hne₂ _ hP₂).2, (hne₂ _ hP₂).1⟩
    refine ⟨newIndex t P₂, Finset.mem_image.2 ⟨_, Finset.mem_union_right _ hP₂, rfl⟩,
      (forward_removeStep hP.1 hP.2 g₂).1.2 hf₂, ?_⟩
    intro b hb hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    by_cases hm : newIndex t a = t - 1
    · rw [hm, ← e₁]
      exact joined_back fun h => g₂ h.2
    · exact back a ha hm (fun h => hm (by rw [h, g₁, e₁])) (fun h => hne (by rw [h]))
  · have hP : P₁ + 1 ≠ t ∧ P₁ ≠ t + 1 := ⟨by omega, (hne₁ _ hP₁).2⟩
    refine ⟨newIndex t P₁, Finset.mem_image.2 ⟨_, Finset.mem_union_left _ hP₁, rfl⟩,
      (forward_removeStep hP.1 (hne₁ _ hP₁).1 hP.2).1.2 hf₁, ?_⟩
    intro b hb hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    by_cases hm : newIndex t a = t - 1
    · rw [hm, ← e₁]
      exact joined_back fun h => g₁ h.1
    · exact back a ha hm (fun h => hne (by rw [h])) (fun h => hm (by rw [h, g₂, e₂]))
  · exact absurd ⟨n₁' g₁, n₂' g₂⟩ hBB

/-- A face of the walk without the step `t`, from the steps that it comes from. -/
theorem isFace_image {T : Finset ℕ} (ht : i < t) (ht' : t + 1 < j)
    (hb : ∀ a ∈ T, i ≤ a ∧ a < j ∧ a ≠ t) (hi : i ∈ T) (hjoin : t - 1 ∈ T → t + 1 ∈ T)
    (hchild : ∀ a ∈ T, a + 1 < j → a + 1 ≠ t → ∃ b ∈ T, (∀ c ∈ T, c ≤ a ∨ b ≤ c) ∧
      IsLune (removeStep w t) false (newIndex t (a + 1)) (newIndex t b))
    (hpeak : ∃ P ∈ T.image (newIndex t), Forward (removeStep w t) true P (P + 1) ∧
      ∀ a ∈ T.image (newIndex t), a ≠ P → Forward (removeStep w t) true (a + 1) a)
    (hchord : w i < w j) :
    IsFace (removeStep w t) true i (j - 2) (T.image (newIndex t)) where
  bounds k hk := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨h₁, h₂, h₃⟩ := hb a ha
    unfold newIndex
    split_ifs <;> omega
  first_mem := Finset.mem_image.2 ⟨i, hi, by simp [newIndex, ht]⟩
  child k hk hk' := by
    obtain ⟨a', ha', hka⟩ := Finset.mem_image.1 hk
    obtain ⟨a, ha, rfl, hat⟩ : ∃ a ∈ T, newIndex t a = k ∧ a + 1 ≠ t := by
      by_cases h : a' + 1 = t
      · refine ⟨t + 1, hjoin ((show t - 1 = a' by omega) ▸ ha'), ?_, by omega⟩
        rw [← hka]
        unfold newIndex
        split_ifs <;> omega
      · exact ⟨a', ha', hka, h⟩
    obtain ⟨h₁, h₂, h₃⟩ := hb a ha
    have hsucc : newIndex t (a + 1) = newIndex t a + 1 := by
      unfold newIndex; split_ifs <;> omega
    have hlast : a + 1 < j := by
      revert hk'
      unfold newIndex
      split_ifs <;> omega
    obtain ⟨b, hbT, hbetween, hl⟩ := hchild a ha hlast hat
    rw [hsucc] at hl
    refine ⟨newIndex t b, Finset.mem_image.2 ⟨b, hbT, rfl⟩, hl.lt, fun c hc => ?_, hl⟩
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨g₁, g₂, g₃⟩ := hb c' hc'
    obtain ⟨f₁, f₂, f₃⟩ := hb b hbT
    rcases hbetween c' hc' with h | h
    · exact Or.inl (by unfold newIndex; split_ifs <;> omega)
    · exact Or.inr (by unfold newIndex; split_ifs <;> omega)
  peak := hpeak
  chord := by
    have e₁ : removeStep w t i = w i := by simp [removeStep, oldIndex, ht]
    have e₂ : removeStep w t (j - 2) = w j := by
      simp [removeStep, oldIndex, show ¬j - 2 < t by omega, show j - 2 + 2 = j by omega]
    simpa [Forward, e₁, e₂] using hchord

/-- A step that is kept and a step of a face correspond. -/
theorem isKept_image {T : Finset ℕ} (ht : 0 < t) (hb : ∀ a ∈ T, a ≠ t) (hjoin : t + 1 ∈ T → t - 1 ∈ T)
    {k : ℕ} : IsKept t (T.image (newIndex t)) k ↔ k ∈ T ∧ k ≠ t + 1 ∧ k ≠ t ∨
      k + 1 = t ∧ t + 1 ∈ T ∧ t - 1 ∈ T := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨a, ha, hak⟩ := Finset.mem_image.1 h₃
    have := hb a ha
    by_cases h : a = t + 1
    · subst h
      refine Or.inr ⟨?_, ha, hjoin ha⟩
      simp only [newIndex] at hak
      split_ifs at hak <;> omega
    · refine Or.inl ⟨?_, h₂, h₁⟩
      rwa [show k = a by revert hak; unfold newIndex; split_ifs <;> omega]
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact ⟨h₃, h₂, Finset.mem_image.2 ⟨k, h₁, rfl⟩⟩
    · exact ⟨by omega, by omega, Finset.mem_image.2 ⟨k, (show t - 1 = k by omega) ▸ h₃, rfl⟩⟩

/-- A child of a face, or the same after reflection. -/
theorem exists_childFace {up : Bool} {a b : ℕ}
    (hl : IsLune w (!up) (a + 1) b) : ∃ M, IsFace (-w) up (a + 1) b M := by
  obtain ⟨M, hM⟩ := isLune_iff_exists_isFace.1 hl
  exact ⟨M, by simpa using hM.neg⟩

/-- The root face of the lune without an interior step with an empty gap. -/
theorem IsFace.exists_stepRole (hS : IsFace w true i j S) (hw : IsMeanderWalk w i j)
    (ht : i < t) (ht' : t + 1 < j) (hfree : GapFree w i j t) :
    ∃ R, IsFace (removeStep w t) true i (j - 2) R ∧ StepRole w t S R := by
  induction hn : j - i using Nat.strong_induction_on generalizing w i j S with
  | _ n ih =>
  subst hn
  have lift : ∀ {k : ℕ}, k ≠ t → k ≠ t + 1 → removeStep w t (newIndex t k) = w k :=
    fun h₁ h₂ => removeStep_newIndex w h₁ h₂
  obtain ⟨P, hP, hPf, hPb⟩ := hS.peak
  have hch : w i < w j := by simpa [Forward] using hS.chord
  obtain ⟨a, ha, b, hb, hat, htb, hab, hbetween, hl⟩ := hS.exists_child_around ht (by omega)
  have ba := hS.bounds a ha
  have bb := hS.bounds b hb
  have hpar : ∀ c ∈ S, (c + i) % 2 = 0 := fun c hc => Nat.even_iff.1 (hS.even_add hc)
  have hchord' : w b < w (a + 1) := by simpa [Forward] using hl.2
  have others : ∀ c ∈ S, c + 1 < j → c ≠ a → c ≠ b ∨ t < b →
      ∃ d ∈ S, (∀ e ∈ S, e ≤ c ∨ d ≤ e) ∧ (d ≤ a ∨ b ≤ c) ∧ IsLune w false (c + 1) d := by
    intro c hc hc' hca _
    obtain ⟨d, hd, -, hcd, hl'⟩ := hS.child c hc hc'
    exact ⟨d, hd, hcd, by have := hbetween c hc; have := hcd a ha; omega, hl'⟩
  rcases htb.eq_or_lt with rfl | htb
  · -- a letter between two children
    obtain ⟨b', hb', htb', hbetween', hl'⟩ := hS.child t hb ht'
    have bb' := hS.bounds b' hb'
    have hback : w (t + 1) < w t := by
      refine back_lt hPb hb fun e => ?_
      exact absurd (hS.eq_of_gapFree_peak hPb hP (e ▸ hfree) hS.first_mem) (by omega)
    obtain ⟨M₁, hM₁⟩ := exists_childFace (up := true) hl
    obtain ⟨M₂, hM₂⟩ := exists_childFace (up := true) hl'
    obtain ⟨L, hL, hLt⟩ := hM₁.last_mem
    obtain rfl : L = t - 1 := by omega
    obtain ⟨P₁, hP₁, hf₁, hb₁⟩ := hM₁.peak
    obtain ⟨P₂, hP₂, hf₂, hb₂⟩ := hM₂.peak
    have hw' : IsMeanderWalk (-w) (a + 1) b' := hw.neg.mono (by omega) (by omega)
    have hl₁ := hl.lt
    have hl₂ := hl'.lt
    have hchord₂ : w b' < w (t + 1) := by simpa [Forward] using hl'.2
    have hK := isFace_image (w := -w) (i := a + 1) (j := b') (t := t) (T := M₁ ∪ M₂) hl₁ htb'
      (fun c hc => by
        rcases Finset.mem_union.1 hc with hc | hc
        · have := hM₁.bounds c hc; omega
        · have := hM₂.bounds c hc; omega)
      (Finset.mem_union_left _ hM₁.first_mem) (fun _ => Finset.mem_union_right _ hM₂.first_mem)
      (fun c hc hc' hct => by
        rcases Finset.mem_union.1 hc with hc | hc
        · have hcb := hM₁.bounds c hc
          obtain ⟨d, hd, hcd, hcd', hl''⟩ := hM₁.child c hc (by omega)
          refine ⟨d, Finset.mem_union_left _ hd, fun e he => ?_,
            hl''.removeStep_of_disjoint (Or.inl (hM₁.bounds d hd).2)⟩
          rcases Finset.mem_union.1 he with he | he
          · exact hcd' e he
          · have := hM₂.bounds e he; have := hM₁.bounds d hd; omega
        · have hcb := hM₂.bounds c hc
          obtain ⟨d, hd, hcd, hcd', hl''⟩ := hM₂.child c hc hc'
          refine ⟨d, Finset.mem_union_right _ hd, fun e he => ?_,
            hl''.removeStep_of_disjoint (Or.inr (by omega))⟩
          rcases Finset.mem_union.1 he with he | he
          · have := hM₁.bounds e he; omega
          · exact hcd' e he)
      (hw'.join_peak hl₁ htb' (hfree.neg.mono (by omega) (by omega))
        (by simpa using hback) hL hM₂.first_mem
        (fun c hc => by have := hM₁.bounds c hc; omega)
        (fun c hc => by have := hM₂.bounds c hc; omega) hP₁ hf₁ hb₁ hP₂ hf₂ hb₂)
      (by simp only [Pi.neg_apply, neg_lt_neg_iff]; linarith)
    rw [removeStep_neg] at hK
    have hK' : IsFace (removeStep w t) false (a + 1) (b' - 2)
        ((M₁ ∪ M₂).image (newIndex t)) := by simpa using hK.neg
    have hmem : ∀ c ∈ S.erase t, c ∈ S ∧ c ≠ t := fun c hc =>
      ⟨Finset.mem_of_mem_erase hc, Finset.ne_of_mem_erase hc⟩
    have hnot : t - 1 ∉ S ∧ t + 1 ∉ S := by
      constructor <;> intro h <;> have := hpar _ h <;> have := hpar _ hb <;> omega
    refine ⟨(S.erase t).image (newIndex t), isFace_image ht ht'
      (fun c hc => ⟨(hS.bounds c (hmem c hc).1).1, (hS.bounds c (hmem c hc).1).2, (hmem c hc).2⟩)
      (Finset.mem_erase.2 ⟨ht.ne, hS.first_mem⟩)
      (fun h => absurd (hmem _ h).1 hnot.1) ?_ ?_ hch, ?_⟩
    · intro c hc hc' _
      obtain ⟨hcS, hct⟩ := hmem c hc
      by_cases hca : c = a
      · subst hca
        refine ⟨b', Finset.mem_erase.2 ⟨by omega, hb'⟩, fun e he => ?_, ?_⟩
        · obtain ⟨heS, het⟩ := hmem e he
          have := hbetween e heS; have := hbetween' e heS; omega
        · rw [show newIndex t (c + 1) = c + 1 by simp [newIndex]; omega,
            show newIndex t b' = b' - 2 by simp [newIndex]; omega]
          exact hK'.isLune
      · obtain ⟨d, hd, hcd, hside, hl''⟩ := others c hcS hc' hca (Or.inl hct)
        have := hbetween' c hcS
        have := hl''.lt
        refine ⟨d, Finset.mem_erase.2 ⟨by omega, hd⟩, fun e he => hcd e (hmem e he).1,
          hl''.removeStep_of_disjoint (by omega)⟩
    · have hPt : P ≠ t := fun e => by
        have : w t < w (t + 1) := by simpa [Forward, e] using hPf
        linarith
      have hPne : P ∈ S.erase t := Finset.mem_erase.2 ⟨hPt, hP⟩
      have keep : ∀ c ∈ S.erase t, c + 1 ≠ t ∧ c ≠ t ∧ c ≠ t + 1 := fun c hc =>
        ⟨fun e => hnot.1 ((show t - 1 = c by omega) ▸ (hmem c hc).1), (hmem c hc).2,
          fun e => hnot.2 (e ▸ (hmem c hc).1)⟩
      refine ⟨_, Finset.mem_image.2 ⟨P, hPne, rfl⟩,
        (forward_removeStep (keep P hPne).1 (keep P hPne).2.1 (keep P hPne).2.2).1.2 hPf,
        fun k hk hne => ?_⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
      exact (forward_removeStep (keep c hc).1 (keep c hc).2.1 (keep c hc).2.2).2.2
        (hPb c (hmem c hc).1 fun e => hne (by rw [e]))
    · have kept := fun k => isKept_image (t := t) (T := S.erase t) (k := k) (by omega)
        (fun c hc => (hmem c hc).2) (fun h => absurd (hmem _ h).1 hnot.2)
      refine .middle a (b' - 2) _ ?_ ?_ (by omega) (by omega) ?_ hK' ?_ ?_ ?_ ?_ ?_
      · exact Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨by omega, ha⟩,
          by simp [newIndex]; omega⟩
      · exact Finset.mem_image.2 ⟨b', Finset.mem_erase.2 ⟨by omega, hb'⟩,
          by simp [newIndex]; omega⟩
      · intro k hk
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hcS, hct⟩ := hmem c hc
        have := hbetween c hcS; have := hbetween' c hcS
        unfold newIndex; split_ifs <;> omega
      · exact Finset.mem_image.2 ⟨t - 1, Finset.mem_union_left _ hL, by simp [newIndex]; omega⟩
      · rw [show b' - 2 + 2 = b' by omega]; linarith
      · exact hchord'
      · intro h
        obtain ⟨c, hc, hck⟩ := Finset.mem_image.1 h
        have := (hmem c hc).2
        rcases (show c = t - 1 ∨ c = t + 1 by revert hck; unfold newIndex; split_ifs <;> omega)
          with rfl | rfl
        · exact hnot.1 (hmem _ hc).1
        · exact hnot.2 (hmem _ hc).1
      · intro k
        rw [kept k]
        constructor
        · intro hk
          by_cases e : k = t
          · exact Or.inl e
          · exact Or.inr (Or.inl ⟨Finset.mem_erase.2 ⟨e, hk⟩, fun e' => hnot.2 (e' ▸ hk), e⟩)
        · rintro (rfl | ⟨h, -⟩ | ⟨-, h, -⟩)
          · exact hb
          · exact (hmem k h).1
          · exact absurd (hmem _ h).1 hnot.2
  -- the step lies in the child between `a` and `b`
  obtain ⟨M, hM⟩ := exists_childFace (up := true) hl
  have hcb : ∀ c ∈ S, c ≠ t := fun c hc => by have := hbetween c hc; omega
  obtain ⟨PM, hPM, hfM, hbM⟩ := hM.peak
  have hw' : IsMeanderWalk (-w) (a + 1) b := hw.neg.mono (by omega) (by omega)
  have hfree' : GapFree (-w) (a + 1) b t := hfree.neg.mono (by omega) (by omega)
  have alone : t = PM → t = a + 1 ∧ t + 1 = b := by
    rintro rfl
    obtain ⟨L, hL, rfl⟩ := hM.last_mem
    rw [hM.eq_of_gapFree_peak hbM hPM hfree' hM.first_mem,
      hM.eq_of_gapFree_peak hbM hPM hfree' hL]
    exact ⟨rfl, rfl⟩
  by_cases hfirst : a + 1 = t
  · subst hfirst
    by_cases hlast : a + 1 + 1 = b
    · -- a child by itself
      subst hlast
      have hnotpar : a + 1 - 1 = a := rfl
      obtain ⟨hF₁, hF₂, hF₃⟩ := (hw.join ht ht' hfree).2 hchord'
      obtain ⟨r₁, r₂⟩ := removeStep_joined w (t := a + 1) (by omega)
      rw [hnotpar] at hF₁ hF₂ hF₃ r₁
      have e₁ : newIndex (a + 1) a = a := by simp [newIndex]
      have e₂ : newIndex (a + 1) (a + 1 + 1) = a := by simp [newIndex]
      refine ⟨S.image (newIndex (a + 1)), isFace_image ht ht'
        (fun c hc => ⟨(hS.bounds c hc).1, (hS.bounds c hc).2, hcb c hc⟩) hS.first_mem
        (fun _ => hb) ?_ ?_ hch, ?_⟩
      · intro c hc hc' hct
        obtain ⟨d, hd, hcd, hside, hl'⟩ := others c hc hc' (by omega) (Or.inr htb)
        have := hl'.lt
        exact ⟨d, hd, hcd, hl'.removeStep_of_disjoint (by omega)⟩
      · refine ⟨newIndex (a + 1) P, Finset.mem_image.2 ⟨P, hP, rfl⟩, ?_, fun k hk hne => ?_⟩
        · by_cases g₁ : P = a
          · subst g₁
            rw [e₁]
            simpa [Forward, r₁, r₂] using hF₁ (by simpa [Forward] using hPf)
          by_cases g₂ : P = a + 1 + 1
          · subst g₂
            rw [e₂]
            simpa [Forward, r₁, r₂] using hF₂ (by simpa [Forward] using hPf)
          exact (forward_removeStep (by omega) (hcb P hP) g₂).1.2 hPf
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
          by_cases hm : newIndex (a + 1) c = a
          · rw [hm] at hne ⊢
            have g₁ : P ≠ a := fun e => hne (by rw [e, e₁])
            have g₂ : P ≠ a + 1 + 1 := fun e => hne (by rw [e, e₂])
            simpa [Forward, r₁, r₂] using hF₃
              (by simpa [Forward] using hPb a ha (Ne.symm g₁))
              (by simpa [Forward] using hPb _ hb (Ne.symm g₂))
          · exact (forward_removeStep (fun e => hm (by rw [show c = a by omega, e₁])) (hcb c hc)
              (fun e => hm (by rw [e, e₂]))).2.2 (hPb c hc fun e => hne (by rw [e]))
      · refine .leaf hchord' ha (Finset.mem_image.2 ⟨a, ha, e₁⟩) fun k => ?_
        rw [isKept_image (by omega) hcb (fun _ => ha)]
        constructor
        · intro hk
          by_cases e : k = a + 1 + 1
          · exact Or.inl e
          · exact Or.inr (Or.inl ⟨hk, e, hcb k hk⟩)
        · rintro (rfl | ⟨h, -⟩ | ⟨h, -, -⟩)
          · exact hb
          · exact h
          · rwa [show k = a by omega]
    · -- the first step of the child
      have htPM : a + 1 ≠ PM := fun e => hlast (alone e).2
      have hpq : w (a + 1) < w (a + 1 + 1) := by
        simpa [Forward] using hbM _ hM.first_mem htPM
      obtain ⟨c, hc, htc, hbc, hl₂⟩ := hM.child _ hM.first_mem (by omega)
      have bc := hM.bounds c hc
      have hl₂' : IsLune w true (a + 1 + 1) c := by simpa using hl₂.neg
      have hqc : w (a + 1 + 1) < w c := by simpa [Forward] using hl₂'.2
      obtain ⟨S₂, hS₂⟩ := isLune_iff_exists_isFace.1 hl₂'
      have b₂ : ∀ e ∈ S₂, a + 1 + 1 ≤ e ∧ e < c := hS₂.bounds
      have hl₃ : IsLune w false c b := by
        have hrest : IsFace (-w) true c b (M.erase (a + 1)) := by
          refine ⟨fun e he => ?_, Finset.mem_erase.2 ⟨by omega, hc⟩, fun e he he' => ?_,
            ⟨PM, Finset.mem_erase.2 ⟨Ne.symm htPM, hPM⟩, hfM,
              fun e he => hbM e (Finset.mem_of_mem_erase he)⟩, ?_⟩
          · have := (hbc e (Finset.mem_of_mem_erase he)).resolve_left (by
              have := (hM.bounds e (Finset.mem_of_mem_erase he)).1
              have := Finset.ne_of_mem_erase he; omega)
            exact ⟨this, (hM.bounds e (Finset.mem_of_mem_erase he)).2⟩
          · obtain ⟨d, hd, hed, hbd, hl''⟩ := hM.child e (Finset.mem_of_mem_erase he) he'
            have := (hM.bounds e (Finset.mem_of_mem_erase he)).1
            exact ⟨d, Finset.mem_erase.2 ⟨by omega, hd⟩, hed,
              fun g hg => hbd g (Finset.mem_of_mem_erase hg), hl''⟩
          · simp only [Forward, if_true, Pi.neg_apply, neg_lt_neg_iff]; linarith
        simpa using hrest.isLune.neg
      obtain ⟨L, hL, hLc⟩ := hS₂.last_mem
      obtain ⟨P₂, hP₂, hf₂, hb₂⟩ := hS₂.peak
      have hjoinmem : a + 1 + 1 ∈ S₂ := hS₂.first_mem
      have hTb : ∀ e ∈ S ∪ S₂, i ≤ e ∧ e < j ∧ e ≠ a + 1 := fun e he => by
        rcases Finset.mem_union.1 he with he | he
        · exact ⟨(hS.bounds e he).1, (hS.bounds e he).2, hcb e he⟩
        · have := b₂ e he; omega
      refine ⟨(S ∪ S₂).image (newIndex (a + 1)), isFace_image ht ht' hTb
        (Finset.mem_union_left _ hS.first_mem) (fun _ => Finset.mem_union_right _ hjoinmem) ?_
        (hw.join_peak ht ht' hfree hpq ha hjoinmem
          (fun e he => ⟨hcb e he, by have := hbetween e he; omega⟩)
          (fun e he => by have := b₂ e he; omega) hP hPf hPb hP₂ hf₂ hb₂) hch, ?_⟩
      · intro e he he' het
        rcases Finset.mem_union.1 he with he | he
        · have hea : e ≠ a := by omega
          obtain ⟨d, hd, hed, hside, hl''⟩ := others e he he' hea (Or.inr htb)
          have := hl''.lt
          refine ⟨d, Finset.mem_union_left _ hd, fun g hg => ?_,
            hl''.removeStep_of_disjoint (by omega)⟩
          rcases Finset.mem_union.1 hg with hg | hg
          · exact hed g hg
          · have := b₂ g hg; omega
        · by_cases hlastS₂ : e + 1 < c
          · obtain ⟨d, hd, hed, hed', hl''⟩ := hS₂.child e he hlastS₂
            have := b₂ d hd
            have := b₂ e he
            refine ⟨d, Finset.mem_union_right _ hd, fun g hg => ?_,
              hl''.removeStep_of_disjoint (Or.inr (by omega))⟩
            rcases Finset.mem_union.1 hg with hg | hg
            · have := hbetween g hg; omega
            · exact hed' g hg
          · have hec : e + 1 = c := by have := b₂ e he; omega
            refine ⟨b, Finset.mem_union_left _ hb, fun g hg => ?_, ?_⟩
            · rcases Finset.mem_union.1 hg with hg | hg
              · have := hbetween g hg; omega
              · have := b₂ g hg; omega
            · rw [hec]
              exact hl₃.removeStep_of_disjoint (Or.inr (by omega))
      · have e₁ : newIndex (a + 1) L = c - 3 := by
          have := b₂ L hL; unfold newIndex; split_ifs <;> omega
        have e₂ : newIndex (a + 1) b = b - 2 := by simp [newIndex]; omega
        have := b₂ L hL
        refine .first (c - 3) (b - 2)
          (Finset.mem_image.2 ⟨L, Finset.mem_union_right _ hL, e₁⟩)
          (Finset.mem_image.2 ⟨b, Finset.mem_union_left _ hb, e₂⟩) (by omega) (by omega) ?_ ?_ ?_
          hpq (by simpa using ha) (Finset.mem_image.2 ⟨a, Finset.mem_union_left _ ha,
            by simp [newIndex]⟩) fun k => ?_
        · intro k hk
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
          rcases Finset.mem_union.1 hg with hg | hg
          · have := hbetween g hg
            have := hcb g hg
            unfold newIndex; split_ifs <;> omega
          · have := b₂ g hg
            unfold newIndex; split_ifs <;> omega
        · rw [← e₂, lift (by omega) (by omega)]
          exact hchord'
        · rw [show c - 3 + 1 = newIndex (a + 1) c by unfold newIndex; split_ifs <;> omega,
            lift (by omega) (by omega)]
          linarith
        · rw [isKept_image (by omega) (fun e he => (hTb e he).2.2) (fun _ => Finset.mem_union_left _ ha)]
          constructor
          · intro hk
            have := hbetween k hk
            exact ⟨Or.inl ⟨Finset.mem_union_left _ hk, by omega, hcb k hk⟩, by omega⟩
          · rintro ⟨⟨h, -⟩ | ⟨h, -, -⟩, hk⟩
            · rcases Finset.mem_union.1 h with h | h
              · exact h
              · have := b₂ k h; omega
            · rwa [show k = a by omega]
  by_cases hlast : t + 1 = b
  · -- the last step of the child
    subst hlast
    obtain ⟨L, hL, hLt⟩ := hM.last_mem
    obtain rfl : L = t := by omega
    have htPM : L ≠ PM := fun e => hfirst (alone e).1.symm
    have hpq : w L < w (L + 1) := by simpa [Forward] using hbM _ hL htPM
    obtain ⟨g, hg, hgt, hbg, hl₂⟩ := hM.exists_pred hL (by omega)
    have bg := hM.bounds g hg
    have hl₂' : IsLune w true (g + 1) L := by simpa using hl₂.neg
    have hgp : w (g + 1) < w L := by simpa [Forward] using hl₂'.2
    obtain ⟨S₁, hS₁⟩ := isLune_iff_exists_isFace.1 hl₂'
    have b₁ : ∀ e ∈ S₁, g + 1 ≤ e ∧ e < L := hS₁.bounds
    have hl₃ : IsLune w false (a + 1) (g + 1) := by
      have hrest : IsFace (-w) true (a + 1) (g + 1) (M.erase L) := by
        refine ⟨fun e he => ?_, Finset.mem_erase.2 ⟨hfirst, hM.first_mem⟩, fun e he he' => ?_,
          ⟨PM, Finset.mem_erase.2 ⟨Ne.symm htPM, hPM⟩, hfM,
            fun e he => hbM e (Finset.mem_of_mem_erase he)⟩, ?_⟩
        · have := hbg e (Finset.mem_of_mem_erase he)
          have := hM.bounds e (Finset.mem_of_mem_erase he)
          have := Finset.ne_of_mem_erase he
          omega
        · obtain ⟨d, hd, hed, hbd, hl''⟩ := hM.child e (Finset.mem_of_mem_erase he) (by omega)
          refine ⟨d, Finset.mem_erase.2 ⟨?_, hd⟩, hed,
            fun h hh => hbd h (Finset.mem_of_mem_erase hh), hl''⟩
          have := hbd g hg; omega
        · simp only [Forward, if_true, Pi.neg_apply, neg_lt_neg_iff]; linarith
      simpa using hrest.isLune.neg
    obtain ⟨L₁, hL₁, hL₁'⟩ := hS₁.last_mem
    obtain rfl : L₁ = L - 1 := by omega
    obtain ⟨P₁, hP₁, hf₁, hb₁⟩ := hS₁.peak
    have hTb : ∀ e ∈ S₁ ∪ S, i ≤ e ∧ e < j ∧ e ≠ L := fun e he => by
      rcases Finset.mem_union.1 he with he | he
      · have := b₁ e he; omega
      · exact ⟨(hS.bounds e he).1, (hS.bounds e he).2, hcb e he⟩
    refine ⟨(S₁ ∪ S).image (newIndex L), isFace_image ht ht' hTb
      (Finset.mem_union_right _ hS.first_mem) (fun _ => Finset.mem_union_right _ hb) ?_
      (hw.join_peak ht ht' hfree hpq hL₁ hb (fun e he => by have := b₁ e he; omega)
        (fun e he => ⟨hcb e he, by have := hbetween e he; omega⟩) hP₁ hf₁ hb₁ hP hPf hPb) hch, ?_⟩
    · intro e he he' het
      rcases Finset.mem_union.1 he with he | he
      · have := b₁ e he
        obtain ⟨d, hd, hed, hed', hl''⟩ := hS₁.child e he (by omega)
        have := b₁ d hd
        refine ⟨d, Finset.mem_union_left _ hd, fun h hh => ?_,
          hl''.removeStep_of_disjoint (Or.inl (by omega))⟩
        rcases Finset.mem_union.1 hh with hh | hh
        · exact hed' h hh
        · have := hbetween h hh; omega
      · by_cases hea : e = a
        · subst hea
          refine ⟨g + 1, Finset.mem_union_left _ hS₁.first_mem, fun h hh => ?_, ?_⟩
          · rcases Finset.mem_union.1 hh with hh | hh
            · have := b₁ h hh; omega
            · have := hbetween h hh; omega
          · exact hl₃.removeStep_of_disjoint (Or.inl (by omega))
        · obtain ⟨d, hd, hed, hside, hl''⟩ := others e he he' hea (Or.inr htb)
          have := hl''.lt
          refine ⟨d, Finset.mem_union_right _ hd, fun h hh => ?_,
            hl''.removeStep_of_disjoint ?_⟩
          · rcases Finset.mem_union.1 hh with hh | hh
            · have := b₁ h hh; omega
            · exact hed h hh
          · have := hbetween e he; omega
    · refine .last a (g + 1)
        (Finset.mem_image.2 ⟨a, Finset.mem_union_right _ ha, by simp [newIndex]; omega⟩)
        (Finset.mem_image.2 ⟨g + 1, Finset.mem_union_left _ hS₁.first_mem,
          by simp [newIndex]; omega⟩) (by omega) (by omega) ?_ ?_ ?_ hpq hb
        (Finset.mem_image.2 ⟨L - 1, Finset.mem_union_left _ hL₁, by simp [newIndex]; omega⟩)
        fun k => ?_
      · intro k hk
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hk
        rcases Finset.mem_union.1 hh with hh | hh
        · have := b₁ h hh
          unfold newIndex; split_ifs <;> omega
        · have := hbetween h hh
          unfold newIndex; split_ifs <;> omega
      · rw [show g + 1 = newIndex L (g + 1) by simp [newIndex]; omega,
          lift (by omega) (by omega)]
        exact hgp
      · rw [show a + 1 = newIndex L (a + 1) by simp [newIndex]; omega,
          lift (by omega) (by omega)]
        linarith
      · rw [isKept_image (by omega) (fun e he => (hTb e he).2.2) (fun _ => Finset.mem_union_left _ hL₁)]
        constructor
        · intro hk
          by_cases e : k = L + 1
          · exact Or.inl e
          · have := hbetween k hk
            exact Or.inr ⟨Or.inl ⟨Finset.mem_union_right _ hk, e, hcb k hk⟩, by omega⟩
        · rintro (rfl | ⟨⟨h, -⟩ | ⟨h, -, -⟩, hk⟩)
          · exact hb
          · rcases Finset.mem_union.1 h with h | h
            · have := b₁ k h; omega
            · exact h
          · omega
  -- the step lies inside the child
  obtain ⟨R₀, hR₀, -⟩ := ih (b - (a + 1)) (by omega) hM hw' (by omega) (by omega) hfree' rfl
  have hl₀ : IsLune (removeStep w t) false (a + 1) (b - 2) := by
    rw [removeStep_neg] at hR₀
    simpa using hR₀.isLune.neg
  have hnot : t - 1 ∉ S ∧ t + 1 ∉ S := by
    constructor <;> intro h <;> have := hbetween _ h <;> omega
  have keep : ∀ c ∈ S, c + 1 ≠ t ∧ c ≠ t ∧ c ≠ t + 1 := fun c hc => by
    have := hbetween c hc; omega
  refine ⟨S.image (newIndex t), isFace_image ht ht'
    (fun c hc => ⟨(hS.bounds c hc).1, (hS.bounds c hc).2, hcb c hc⟩) hS.first_mem
    (fun h => absurd h hnot.1) ?_ ?_ hch, ?_⟩
  · intro c hc hc' _
    by_cases hca : c = a
    · subst hca
      refine ⟨b, hb, hbetween, ?_⟩
      rwa [show newIndex t (c + 1) = c + 1 by simp [newIndex]; omega,
        show newIndex t b = b - 2 by simp [newIndex]; omega]
    · obtain ⟨d, hd, hcd, hside, hl'⟩ := others c hc hc' hca (Or.inr htb)
      have := hl'.lt
      exact ⟨d, hd, hcd, hl'.removeStep_of_disjoint (by omega)⟩
  · refine ⟨_, Finset.mem_image.2 ⟨P, hP, rfl⟩,
      (forward_removeStep (keep P hP).1 (keep P hP).2.1 (keep P hP).2.2).1.2 hPf,
      fun k hk hne => ?_⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
    exact (forward_removeStep (keep c hc).1 (keep c hc).2.1 (keep c hc).2.2).2.2
      (hPb c hc fun e => hne (by rw [e]))
  · refine .deep a (b - 2)
      (Finset.mem_image.2 ⟨a, ha, by simp [newIndex]; omega⟩)
      (Finset.mem_image.2 ⟨b, hb, by simp [newIndex]; omega⟩) (by omega) (by omega) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
      have := hbetween c hc
      unfold newIndex; split_ifs <;> omega
    · rwa [show b - 2 + 2 = b by omega]
    · intro h
      obtain ⟨c, hc, hck⟩ := Finset.mem_image.1 h
      have := hbetween c hc
      revert hck; unfold newIndex; split_ifs <;> omega
    · intro k
      rw [isKept_image (by omega) hcb (fun h => absurd h hnot.2)]
      refine ⟨fun hk => Or.inl ⟨hk, (keep k hk).2.2, (keep k hk).2.1⟩, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h, -⟩)
      · exact h
      · exact absurd h hnot.2

end BorderedFloer.CurveFloer
