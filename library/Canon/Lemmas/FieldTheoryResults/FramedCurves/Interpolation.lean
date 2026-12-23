/-
Straight lines join curves to curves in general position.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Ends
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Curves joined by straight lines

If no chord and no velocity of the curves `G` is parallel to the corresponding one of the curves
`A`, the straight lines between corresponding points are an isotopy from `A` to `G`.

## Main definitions

* `FieldTheoryResults.FramedCurves.IsSkew A G`: chords and velocities are not parallel inside the cube.

## Main results

* `FieldTheoryResults.FramedCurves.isMovingSystem_lineMotion`
-/

open Set Filter Topology Function
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {α β : Type*}
  {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {P Q : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
  {A G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- The arcs are lines and the circles have period one. -/
abbrev period (i : α ⊕ β) : ℝ := i.elim (fun _ => 0) fun _ => 1

/-- No chord and no velocity of the curves `G` is parallel to the corresponding one of the curves
`A`, except outside the cube. -/
structure IsSkew (A G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  ne {i j : α ⊕ β} (hij : i ≠ j) {t : ℝ} (ht : i.isLeft → t ∈ Ioo (0 : ℝ) 1) (t' r : ℝ) :
    G i t - G j t' ≠ r • (A i t - A j t')
  arc_ne (i : α) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : t ≠ t') (r : ℝ) :
    G (.inl i) t - G (.inl i) t' ≠ r • (A (.inl i) t - A (.inl i) t')
  circle_ne (j : β) {t t' : ℝ} (h : ∀ n : ℤ, t' ≠ t + n) (r : ℝ) :
    G (.inr j) t - G (.inr j) t' ≠ r • (A (.inr j) t - A (.inr j) t')
  deriv_ne (i : α ⊕ β) {t : ℝ} (ht : i.isLeft → t ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    deriv (G i) t ≠ r • deriv (A i) t

/-- Between two systems with the same ends, only a bounded part of the arcs meets a ball. -/
theorem HasEnds.exists_bound [Finite α] (hA : HasEnds e P A) (hG : HasEnds e Q G) (R : ℝ) :
    ∃ R', ∀ i t, ∀ r ∈ Icc (0 : ℝ) 1,
      ‖A (.inl i) t + r • (G (.inl i) t - A (.inl i) t)‖ ≤ R → |t| ≤ R' := by
  have := Fintype.ofFinite α
  choose c hc hcA using fun z : α × Bool => hA.beyond_eq z.1 z.2
  choose d hd hdG using fun z : α × Bool => hG.beyond_eq z.1 z.2
  let f : α × Bool → ℝ := fun z => (|R| + 1) / min (c z) (d z)
  have hf : ∀ z, 0 ≤ f z := fun z => div_nonneg (by positivity) (lt_min (hc z) (hd z)).le
  refine ⟨1 + ∑ z, f z, fun i t r hr hR => ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [abs_of_pos ht.1]
    have := Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) => hf z
    linarith [ht.2]
  · obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq ht
    have h1 : |beyond ε u| ≤ 1 + u := by
      cases ε
      · simp [beyond, abs_of_nonneg hu]
      · simp [beyond, abs_of_nonneg (show 0 ≤ 1 + u by linarith)]
    refine h1.trans (add_le_add_right (le_trans ?_
      (Finset.single_le_sum (fun z _ => hf z) (Finset.mem_univ (i, ε)))) 1)
    have hm : 0 < min (c (i, ε)) (d (i, ε)) := lt_min (hc _) (hd _)
    rw [le_div_iff₀ hm]
    have h2 := ((PiLp.norm_apply_le _ height).trans hR).trans (le_abs_self R)
    rw [hcA (i, ε) u hu, hdG (i, ε) u hu, Real.norm_eq_abs, abs_le] at h2
    have h3 : u * min (c (i, ε)) (d (i, ε)) ≤ (c (i, ε) + r * (d (i, ε) - c (i, ε))) * u := by
      have h4 : min (c (i, ε)) (d (i, ε)) ≤ c (i, ε) + r * (d (i, ε) - c (i, ε)) :=
        (convex_Ici (min (c (i, ε)) (d (i, ε)))).add_smul_sub_mem
          (mem_Ici.2 (min_le_left _ _)) (mem_Ici.2 (min_le_right _ _)) hr
      nlinarith
    have hint := hA.interpolate hG hr
    rcases hz : e (i, ε) with z | z
    · have h5 := (hint.bottom z).2
      simp only [hz, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        outward_apply_height, Sum.elim_inl] at h2 h5
      nlinarith
    · have h5 := (hint.top z).1
      simp only [hz, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        outward_apply_height, Sum.elim_inr] at h2 h5
      nlinarith

/-- The straight lines between corresponding points. -/
def lineMotion (A G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))) (i : α ⊕ β) (x : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  A i x.2 + Real.smoothTransition x.1 • (G i x.2 - A i x.2)

/-- The velocities of the straight motion. -/
theorem deriv_lineMotion {i : α ⊕ β} (hA : Differentiable ℝ (A i)) (hG : Differentiable ℝ (G i))
    (s t : ℝ) : deriv (fun t => lineMotion A G i (s, t)) t = deriv (A i) t +
      Real.smoothTransition s • (deriv (G i) t - deriv (A i) t) := by
  have h : HasDerivAt (fun t => A i t + Real.smoothTransition s • (G i t - A i t)) (deriv (A i) t +
      Real.smoothTransition s • (deriv (G i) t - deriv (A i) t)) t :=
    (hA t).hasDerivAt.add (((hG t).hasDerivAt.sub (hA t).hasDerivAt).fun_const_smul _)
  exact h.deriv

/-- Where two straight motions meet, the chords are parallel. -/
theorem sub_eq_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {x y x' y' : E} {r : ℝ}
    (hr : r ≠ 0) (h : x + r • (y - x) = x' + r • (y' - x')) :
    y - y' = ((r - 1) / r) • (x - x') := by
  have h1 : r • (y - y') = (r - 1) • (x - x') := by
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    module
  rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- **Straight lines to curves in general position** are an isotopy. -/
theorem isMovingSystem_lineMotion [Finite α]
    (h : IsMovingSystem period fun i (x : ℝ × ℝ) => A i x.2) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hGp : ∀ i, Periodic (G i) (period i)) (hEA : HasEnds e P A)
    (hEG : HasEnds e Q G) (hs : IsSkew A G) : IsMovingSystem period (lineMotion A G) := by
  have hτ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hA : ∀ i, ContDiff ℝ ∞ (A i) := fun i => (h.contDiff i).comp (contDiff_prodMk_right 0)
  have hAp : ∀ i, Periodic (A i) (period i) := fun i t => h.periodic i 0 t
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t => ?_, fun i j s t t' heq => ?_, fun R => ?_⟩
  · exact ((hA i).comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (((hG i).comp contDiff_snd).sub ((hA i).comp contDiff_snd)))
  · simp only [lineMotion]
    rw [hGp i t, hAp i t]
  · rw [deriv_lineMotion ((hA i).differentiable (by simp)) ((hG i).differentiable (by simp))]
    intro h0
    by_cases hr : Real.smoothTransition s = 0
    · rw [hr, zero_smul, add_zero] at h0
      exact h.deriv_ne i 0 t h0
    by_cases ht : i.isLeft → t ∈ Ioo (0 : ℝ) 1
    · refine hs.deriv_ne i ht ((Real.smoothTransition s - 1) / Real.smoothTransition s) ?_
      have h1 := sub_eq_smul_sub (x := deriv (A i) t) (y := deriv (G i) t) (x' := 0) (y' := 0) hr
        (by simpa using h0)
      simpa using h1
    · push Not at ht
      obtain ⟨hi, ht⟩ := ht
      obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hi
      obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq ht
      obtain ⟨c, hc, h1⟩ := hEA.exists_deriv_beyond ((hA _).differentiable (by simp)) ε
      obtain ⟨d, hd, h2⟩ := hEG.exists_deriv_beyond ((hG _).differentiable (by simp)) ε
      generalize (bif ε then (1 : ℝ) else -1) • outward (e (i, ε)) = v at h1 h2
      rw [h1 u hu, h2 u hu, ← sub_smul, smul_smul, ← add_smul, smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact ((convex_Ioi (0 : ℝ)).add_smul_sub_mem (mem_Ioi.2 hc) (mem_Ioi.2 hd) (hτ s)).ne' h0
      · refine h.deriv_ne (.inl i) 0 (beyond ε u) ?_
        show deriv (A (.inl i)) _ = 0
        rw [h1 u hu, h0, smul_zero]
  · by_cases hr : Real.smoothTransition s = 0
    · refine h.eq_of_eq i j 0 t t' ?_
      simpa [lineMotion, hr] using heq
    have key := sub_eq_smul_sub hr heq
    have key' := sub_eq_smul_sub hr heq.symm
    have hout : ∀ i j : α, t ∉ Ioo (0 : ℝ) 1 → t' ∉ Ioo (0 : ℝ) 1 →
        lineMotion A G (.inl i) (s, t) = lineMotion A G (.inl j) (s, t') → i = j ∧ t = t' :=
      fun i j => (hEA.interpolate hEG (hτ s)).eq_of_eq
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      rcases i with i | j
      · refine ⟨0, ?_⟩
        by_contra htt
        simp only [Int.cast_zero, zero_mul, add_zero] at htt
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · exact hs.arc_ne i ht (Ne.symm htt) _ key
        · by_cases ht' : t' ∈ Ioo (0 : ℝ) 1
          · exact hs.arc_ne i ht' htt _ key'
          · exact htt (hout i i ht ht' heq).2.symm
      · by_contra! hn
        exact hs.circle_ne j (fun n => by simpa using hn n) _ key
    · exfalso
      by_cases ht : i.isLeft → t ∈ Ioo (0 : ℝ) 1
      · exact hs.ne hij ht _ _ key
      · by_cases ht' : j.isLeft → t' ∈ Ioo (0 : ℝ) 1
        · exact hs.ne (Ne.symm hij) ht' _ _ key'
        · push Not at ht ht'
          obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 ht.1
          obtain ⟨j, rfl⟩ := Sum.isLeft_iff.1 ht'.1
          exact hij (congrArg _ (hout i j ht.2 ht'.2 heq).1)
  · obtain ⟨R', hR'⟩ := hEA.exists_bound hEG R
    refine ⟨max R' 1, fun i s t _ hR => ?_⟩
    rcases i with i | j
    · exact ⟨0, by simpa using .inl (hR' i t _ (hτ s) hR)⟩
    · refine ⟨-⌊t⌋, le_max_of_le_right ?_⟩
      have h1 := Int.floor_le t
      have h2 := Int.lt_floor_add_one t
      rw [abs_le]
      push_cast
      simp only [Sum.elim_inr, mul_one]
      constructor <;> linarith

end FieldTheoryResults.FramedCurves
