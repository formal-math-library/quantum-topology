/-
Two tangles with straight tubes stacked in the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedTangle

/-!
# The stack of two tangles with straight tubes

The product of two framed tangles with straight tubes of matching speeds has the tubes of the two
tangles in the two halves of the cube, the inner arcs closing up to circles; its tubes are again
straight at the ends.

## Main results

* `FiniteTypeFoundations.exists_stackedTubes`: the stacked tangle and its tubes.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

variable {h g f l k : ℕ}

namespace StackData

variable {SA : FramedTangleB (h + g) l} {SB : FramedTangleB (g + f) k}
  {KA : ArcIndex h g → ℝ × ℂ → Space} {JA : Fin l → ℝ × ℂ → Space}
  {KB : ArcIndex g f → ℝ × ℂ → Space} {JB : Fin k → ℝ × ℂ → Space}
  {cA : ArcIndex h g → ℝ} {cB : ArcIndex g f → ℝ} {δ : ℝ}
  (D : StackData SA SB KA JA KB JB cA cB δ)
include D

variable {S : FramedTangleB (h + f) (g + (l + k))}

/-- **The tubes of a stack.** -/
theorem areTubesOf (hS : IsStack SA.height KA JA KB JB SA SB S) :
    AreTubesOf S (fun a => stackTubes KA JA KB JB (.inl a))
      (fun j => stackTubes KA JA KB JB (.inr ((stackCircleEquiv g l k).symm j))) := by
  have hA := D.tubes_left
  have hB := D.tubes_right
  have hH := SA.height_pos
  have hbox : ∀ q : Space, boxToCube S.toTangleB (stackPoint SA.height q) = q := fun q => by
    ext i
    fin_cases i <;> simp [boxToCube, stackPoint, hS.1, hS.2.1]
    field_simp
    ring
  have hlin : ∀ v, boxToCubeLinear S.toTangleB v = stackVec SA.height v := fun v => by
    ext i
    fin_cases i <;> simp [boxToCubeLinear, stackVec, hS.1, hS.2.1]
    field_simp
  have along : ∀ (x : StackIndex h g f l k) (s : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ),
      γ = stackCurve SA.height (stackTubes KA JA KB JB x) → ν = stackFrames SA SB x →
      (∀ t ∈ s, ∀ a, x = .inl a → t ∈ Icc (0 : ℝ) 1) →
      IsTubeAlong (fun t => boxToCube S.toTangleB (γ t))
        (fun t => boxToCubeLinear S.toTangleB (ν t)) s (stackTubes KA JA KB JB x) := by
    rintro x s _ _ rfl rfl hs
    refine ⟨D.contDiff_tubes x, fun t ht => ⟨(hbox _).symm, ?_⟩⟩
    have hd := (hasDerivAt_boxToCube S.toTangleB ((contDiff_stackCurve SA.height
      (D.contDiff_tubes x)).differentiable (by norm_num)) t).deriv
    rw [hlin] at hd
    simp only [hd, hlin]
    exact (D.follows x t (hs t ht)).elim (·.2) (·.2)
  refine ⟨fun a => along _ _ _ _ (hS.2.2.1 a).1 (hS.2.2.1 a).2
      fun t ht _ _ => ht, fun j => along _ _ _ _ ?_ ?_ fun t _ a e => by simp at e,
    fun a w hw => ?_, fun a t ht w hw => stackPoint_mem_openCube hA hB
      (p := (.inl a, t, w)) ⟨hw, Ioo_subset_Icc_self ht⟩ fun _ _ => ht,
    fun j t w hw => ⟨?_, D.tubes_periodic _ t w hw⟩, ?_, ?_, ?_⟩
  · simpa using (hS.2.2.2 ((stackCircleEquiv g l k).symm j)).1
  · simpa using (hS.2.2.2 ((stackCircleEquiv g l k).symm j)).2
  · rcases a with i | i
    · obtain ⟨e₀, e₁⟩ := hA.2.2.1 (.inl i) w hw
      simp only [stackTubes, Sum.elim_inl, Function.comp_apply, e₀, e₁,
        ← flatEnd_eq _ _ (hw.trans (by norm_num : (2 : ℝ) ≤ 3))]
      constructor <;> ext n <;> fin_cases n <;>
        simp [upperHalf, flatEnd, ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd,
          ArcIndex.isTop, faceHeight]
    · obtain ⟨e₀, e₁⟩ := hB.2.2.1 (.inr i) w hw
      simp only [stackTubes, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, e₀, e₁,
        ← flatEnd_eq _ _ (hw.trans (by norm_num : (2 : ℝ) ≤ 3))]
      constructor <;> ext n <;> fin_cases n <;>
        simp [lowerHalf, flatEnd, ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd,
          ArcIndex.isTop, faceHeight] <;> norm_num
  · dsimp only
    rw [D.tubes_fract _ hw t]
    exact stackPoint_mem_openCube hA hB (p := (.inr _, Int.fract t, w))
      ⟨hw, Int.fract_nonneg t, Int.fract_lt_one t⟩ fun a e => by simp at e
  · rintro ⟨a, t, w⟩ ⟨ht, hw⟩ ⟨b, s, v⟩ ⟨hs, hv⟩ e
    have := injOn_stackPoints hA hB (x₁ := (.inl a, t, w)) ⟨hw, ht⟩
      (x₂ := (.inl b, s, v)) ⟨hv, hs⟩ e
    simpa [Prod.ext_iff] using this
  · rintro ⟨a, t, w⟩ ⟨ht, hw⟩ ⟨b, s, v⟩ ⟨hs, hv⟩ e
    have := injOn_stackPoints hA hB (x₁ := (.inr _, t, w)) ⟨hw, ht⟩
      (x₂ := (.inr _, s, v)) ⟨hv, hs⟩ e
    simpa [Prod.ext_iff] using this
  · intro a j t w t' w' ht hw hw' e
    dsimp only at e
    rw [D.tubes_fract _ hw' t'] at e
    have := injOn_stackPoints hA hB (x₁ := (.inl a, t, w)) ⟨hw, ht⟩
      (x₂ := (.inr _, Int.fract t', w')) ⟨hw', Int.fract_nonneg t', Int.fract_lt_one t'⟩ e
    simp at this

/-- The tubes of a stack are straight at the ends, at half the speeds. -/
theorem straight : TubesStraight (fun a => stackTubes KA JA KB JB (.inl a))
    (Sum.elim (fun i => cA (.inl i) / 2) fun i => cB (.inr i) / 2) δ := by
  rintro (i | i) w t ht
  · obtain ⟨e₀, e₁⟩ := D.straight_left (.inl i) w t ht
    simp only [stackTubes, Sum.elim_inl, Function.comp_apply, e₀, e₁]
    constructor <;> ext n <;> fin_cases n <;>
      simp [upperHalf, flatEnd, inward, ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd,
        ArcIndex.isTop, faceHeight] <;> ring
  · obtain ⟨e₀, e₁⟩ := D.straight_right (.inr i) w t ht
    simp only [stackTubes, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, e₀, e₁]
    constructor <;> ext n <;> fin_cases n <;>
      simp [lowerHalf, flatEnd, inward, ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd,
        ArcIndex.isTop, faceHeight] <;> ring

end StackData

/-- **The stacked tangle and its tubes.**  Two tangles with straight tubes of equal speeds at
the seam and framings constant near the ends have a product with straight tubes: the arcs keep
their tubes in the halves of the cube, at half the speeds, the `j`-th inner pair of arcs makes
the `j`-th circle, the upper arc first, and the other circles keep their tubes. -/
theorem exists_stackedTubes {g k f l m : ℕ} (SA : FramedTangleB (g + k) l)
    (SB : FramedTangleB (k + f) m) (KA : ArcIndex g k → ℝ × ℂ → Space)
    (JA : Fin l → ℝ × ℂ → Space) (KB : ArcIndex k f → ℝ × ℂ → Space)
    (JB : Fin m → ℝ × ℂ → Space) (cA : ArcIndex g k → ℝ) (cB : ArcIndex k f → ℝ) (δA δB : ℝ)
    (hwA : SA.width = 2) (hwB : SB.width = 2) (hh : SA.height = SB.height)
    (hδA : 0 < δA) (hδB : 0 < δB) (_ : ∀ a, 0 < cA a) (_ : ∀ a, 0 < cB a)
    (hc : ∀ j, cA (.inr j) = cB (.inl j)) (hA : AreTubesOf SA KA JA) (hB : AreTubesOf SB KB JB)
    (hsA : TubesStraight KA cA δA) (hsB : TubesStraight KB cB δB)
    (hfA : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δA ∨ 1 - δA < t → SA.arcFrame i t = (0, -1, 0))
    (hfB : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δB ∨ 1 - δB < t → SB.arcFrame i t = (0, -1, 0)) :
    ∃ (n : ℕ) (e : Fin k ⊕ (Fin l ⊕ Fin m) ≃ Fin n) (S : FramedTangleB (g + f) n)
      (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin n → ℝ × ℂ → Space) (δ : ℝ),
      SA.IsProduct SB S ∧ S.width = 2 ∧ S.height = 2 * SA.height ∧ 0 < δ ∧
      AreTubesOf S K J ∧
      TubesStraight K (Sum.elim (fun a => cA (.inl a) / 2) fun a => cB (.inr a) / 2) δ ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ ∨ 1 - δ < t → S.arcFrame i t = (0, -1, 0)) ∧
      IsStackedTubes KA JA KB JB e K J := by
  obtain ⟨δ, hδ, h1, h2, h3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δA ∧ δ ≤ δB ∧ δ ≤ 1 / 2 :=
    ⟨min (min δA δB) (1 / 2), lt_min (lt_min hδA hδB) one_half_pos,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have D : StackData SA SB KA JA KB JB cA cB δ :=
    { width_left := hwA
      width_right := hwB
      height_eq := hh.symm
      pos := hδ
      le_half := h3
      tubes_left := hA
      tubes_right := hB
      straight_left := fun a w t ht => hsA a w t (ht.trans_le h1)
      straight_right := fun a w t ht => hsB a w t (ht.trans_le h2)
      frame_left := fun i t ht h' =>
        hfA i t ht (h'.imp (fun e => e.trans_le h1) fun e => by linarith)
      frame_right := fun i t ht h' =>
        hfB i t ht (h'.imp (fun e => e.trans_le h2) fun e => by linarith)
      speed := hc }
  obtain ⟨S, hS⟩ := D.exists_isStack
  refine ⟨_, stackCircleEquiv k l m, S, fun a => stackTubes KA JA KB JB (.inl a),
    fun j => stackTubes KA JA KB JB (.inr ((stackCircleEquiv k l m).symm j)), δ, D.isProduct hS,
    hS.1, hS.2.1, hδ, D.areTubesOf hS, D.straight, fun i t ht ht' => ?_,
    { upper_arc := fun a t w _ _ => rfl
      lower_arc := fun a t w _ _ => rfl
      upper_circle := fun i t w _ => by simp [stackTubes]
      lower_circle := fun i t w _ => by simp [stackTubes]
      upper_seam := fun j t w ht _ => ?_
      lower_seam := fun j t w ht _ => ?_
      periodic := fun i t w hw => D.tubes_periodic _ t w hw }⟩
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rw [(hS.2.2.1 a).2]
    rcases a with a | a
    exacts [D.frame_left _ t ht ht', D.frame_right _ t ht ht']
  · simp only [Equiv.symm_apply_apply]
    have := (D.continues j).glue_half_left w (t := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show 2 * t / 2 = t by ring] at this
    exact this
  · simp only [Equiv.symm_apply_apply]
    have := (D.continues j).glue_half_right w (t := 2 * t - 1)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show (2 * t - 1 + 1) / 2 = t by ring] at this
    exact this

end FiniteTypeFoundations

end
