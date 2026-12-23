/-
Changes of frame that stand still near the ends, and their gluing.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue

/-!
# Static changes of frame

A change of frame that stands still near the ends of a strip that does so gives a potential that
does so too.  Changes of frame that agree where two strips meet glue, and so do the potentials.

## Main results

* `FloerAnalysis.Orientation.gaugePotential_glue`: glued potentials.
* `FloerAnalysis.Orientation.exists_static_gaugePotential`: static potentials.
* `FloerAnalysis.Orientation.exists_static_gauge`: static changes of frame.
* `FloerAnalysis.Orientation.exists_eq_at_seam`: changes of frame where two strips meet.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r r' : StripRep d X} {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a b : Fin d → ℝ}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- **Glued potentials.**  The potential in a glued frame is glued. -/
theorem gaugePotential_glue {T : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |t| < 1 → G (s, t + T) = G' (s, t - T)) :
    EqOn (gaugePotential (r.glue r' T) (glueField G G' T))
      (glueField (gaugePotential r G) (gaugePotential r' G') T) strip := by
  rintro ⟨s, t⟩ hp
  by_cases ht : t ≤ 0
  · rw [glueField, if_pos ht]
    have e := gaugePotential_eq_translate (r := r) (q := r.glue r' T) (G := G)
      (H := glueField G G' T) (c := -T) hp ?_ ?_ ?_
    · simpa using e
    · simp [frameStructure, StripRep.glue, StripRep.frame, StripRep.coframe, ht]
    · simp [StripRep.glue, StripRep.potential, ht]
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (show ((s, t) : ℝ × ℝ).2 < 1 by simp; linarith)))] with w hw hw1
      replace hw1 : w.2 < 1 := hw1
      rw [glueField]
      split_ifs with hw0
      · simp
      · rw [sub_neg_eq_add]
        exact (h w.1 hw.1 w.2 (abs_lt.2 ⟨by linarith [not_le.1 hw0], hw1⟩)).symm
  · rw [glueField, if_neg ht]
    refine gaugePotential_eq_translate (r := r') (q := r.glue r' T) (c := T) hp ?_ ?_ ?_
    · simp [frameStructure, StripRep.glue, StripRep.frame, StripRep.coframe, ht]
    · simp [StripRep.glue, StripRep.potential, ht]
    · filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show 0 < ((s, t) : ℝ × ℝ).2 by simpa using ht)))] with w hw
      exact if_neg (not_le.2 hw)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}
  {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα Tβ y z} {R R' : ℝ}

/-- **Static potentials.**  If the strip and the change of frame stand still near the ends, then on
the strip the potential in the new frame is a field that does. -/
theorem exists_static_gaugePotential (hr : r.IsOver φ) (hP : IsPotential a b (gaugePotential r G))
    (hst : r.IsStaticBeyond R)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| → G (s, t) = G (s, t')) :
    ∃ (R₁ : ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      EqOn S (gaugePotential r G) strip ∧ IsPotential a b S ∧ IsStatic a b R₁ S := by
  set M := max |R| |R'|
  have hM : 0 ≤ M := (abs_nonneg R).trans (le_max_left _ _)
  have hMR : R ≤ M := (le_abs_self R).trans (le_max_left _ _)
  have hMR' : R' ≤ M := (le_abs_self R').trans (le_max_right _ _)
  have hpair {σ : ℤˣ} {u v : ℝ} (hu : M ≤ ((σ : ℤ) : ℝ) * u) (hv : M ≤ ((σ : ℤ) : ℝ) * v) :
      0 ≤ u * v ∧ M ≤ |u| ∧ M ≤ |v| := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hu hv
    · exact ⟨mul_nonneg (hM.trans hu) (hM.trans hv), hu.trans (le_abs_self u),
        hv.trans (le_abs_self v)⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith), hu.trans (neg_le_abs u),
        hv.trans (neg_le_abs v)⟩
  have hstill (σ : ℤˣ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t t' : ℝ)
      (ht : M + 1 ≤ ((σ : ℤ) : ℝ) * t) (ht' : M + 1 ≤ ((σ : ℤ) : ℝ) * t') :
      gaugePotential r G (s, t) = gaugePotential r G (s, t') := by
    have hs' (u : ℝ) : (s, u) ∈ strip := ⟨hs, mem_univ _⟩
    obtain ⟨h1, h2, h3⟩ := hpair (u := t) (v := t') (by linarith) (by linarith)
    obtain ⟨-, e2, e3⟩ := hst s t t' h1 (hMR.trans h2) (hMR.trans h3)
    have hco : r.coframe (s, t) = r.coframe (s, t') :=
      left_inv_eq_right_inv (a := r.frame (s, t')) (by rw [← e2]; exact (hr.2.1 _ (hs' t)).2)
        (hr.2.1 _ (hs' t')).1
    have e := gaugePotential_eq_translate (r := r) (q := r) (G := G) (H := G) (c := t - t')
      (hs' t) (by simp [frameStructure, hco, e2]) (by simp [e3]) ?_
    · simpa using e
    · have hn {f : ℝ × ℝ → ℝ} (hf : Continuous f) (h : M + 1 ≤ f (s, t)) :
          ∀ᶠ w in 𝓝[strip] ((s, t) : ℝ × ℝ), M ≤ f w :=
        nhdsWithin_le_nhds ((hf.continuousAt.eventually
          (lt_mem_nhds (by linarith : M < f (s, t)))).mono fun _ => le_of_lt)
      filter_upwards [self_mem_nhdsWithin,
        hn (f := fun w => ((σ : ℤ) : ℝ) * w.2) (by fun_prop) ht,
        hn (f := fun w => ((σ : ℤ) : ℝ) * (w.2 - (t - t'))) (by fun_prop) (by simpa using ht')]
        with w hw h1 h2
      obtain ⟨h3, h4, h5⟩ := hpair h1 h2
      exact hG w.1 hw.1 w.2 _ h3 (hMR'.trans h4) (hMR'.trans h5)
  set cl : ℝ → ℝ := fun s => max 0 (min 1 s) with hcl
  have hclI (s : ℝ) : cl s ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have heq : EqOn (fun p : ℝ × ℝ => gaugePotential r G (cl p.1, p.2)) (gaugePotential r G) strip :=
    fun p hp => by simp [hcl, hp.1.1, hp.1.2]
  refine ⟨M + 1, fun p => gaugePotential r G (cl p.1, p.2), heq, ⟨hP.contDiffOn.congr heq,
      convergesAtEnd_congr_tail hP.left (R₀ := 0) fun q hq _ => heq hq,
      convergesAtEnd_congr_tail hP.right (R₀ := 0) fun q hq _ => heq hq⟩,
    fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · exact eq_of_convergesAtEnd_static hP.left (R := M + 1) (hclI s) fun t' ht' =>
      hstill (-1) _ (hclI s) t' t ht' (by simp; linarith)
  · exact eq_of_convergesAtEnd_static hP.right (R := M + 1) (hclI s) fun t' ht' =>
      hstill 1 _ (hclI s) t' t ht' (by simpa using ht)

/-- A static strip is constant near its ends, and so is a change of frame that carries its frame,
read in the chart there, to a static one. -/
theorem exists_late_values (hr : r.IsOver φ) (hst : r.IsStaticBeyond R) {w : X} {σ : ℤˣ}
    (he : r.HasEnd w σ) {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ∀ p ∈ strip, R' ≤ ((σ : ℤ) : ℝ) * p.2 → r.frameInChart w p * G p = l p.1) :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, M ≤ ((σ : ℤ) : ℝ) * t →
      r.map (s, t) = w ∧ r.frame (s, t) * G (s, t) = l s := by
  obtain ⟨R₀, -, hR₀, -, hm, -⟩ := exists_rep_end hr he
  refine ⟨max (max R₀ R') |R|, fun s hs t ht => ?_⟩
  have hp : (s, t) ∈ strip := ⟨hs, mem_univ _⟩
  have hlate (u v : ℝ) (hu : |R| ≤ ((σ : ℤ) : ℝ) * u) (hv : |R| ≤ ((σ : ℤ) : ℝ) * v) :
      r.map (s, u) = r.map (s, v) := by
    have h0 := abs_nonneg R
    have h1 {u : ℝ} (h : |R| ≤ ((σ : ℤ) : ℝ) * u) : R ≤ |u| := (le_abs_self R).trans (h.trans (by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using le_abs_self u
      · simpa using neg_le_abs u))
    refine (hst s u v ?_ (h1 hu) (h1 hv)).1
    have := mul_nonneg (h0.trans hu) (h0.trans hv)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using this
  simp only [max_le_iff] at ht
  have hw : r.map (s, t) = w :=
    (extChartAt 𝓘(ℝ, Fin d → ℂ) w).injOn (hR₀ _ hp ht.1.1) (mem_extChartAt_source w)
      (hm.eq_of_static hs (fun u v hu hv => by rw [hlate u v hu hv]) ht.2)
  refine ⟨hw, ?_⟩
  rw [← hG _ hp ht.1.2, frameInChart_eq, hw, chartDeriv_self]
  rfl

/-- **Static changes of frame** stand still near both ends. -/
theorem exists_static_gauge (hr : r.IsOver φ) (hst : r.IsStaticBeyond R)
    {l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ∀ p ∈ strip, (p.2 ≤ -R' → r.frameInChart x p * G p = l p.1) ∧
      (R' ≤ p.2 → r.frameInChart y p * G p = l' p.1)) :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| →
      G (s, t) = G (s, t') := by
  obtain ⟨M₁, h₁⟩ := exists_late_values hr hst hr.2.2.2.2.2.1 (R' := R')
    fun p hp h => (hG p hp).1 (by simp at h; linarith)
  obtain ⟨M₂, h₂⟩ := exists_late_values hr hst hr.2.2.2.2.2.2 (R' := R')
    fun p hp h => (hG p hp).2 (by simpa using h)
  refine ⟨max (max M₁ M₂) (max |R| 1), fun s hs t t' h ht ht' => ?_⟩
  simp only [max_le_iff] at ht ht'
  have hp (u : ℝ) : (s, u) ∈ strip := ⟨hs, mem_univ _⟩
  have hR := le_abs_self R
  obtain ⟨-, hf, -⟩ := hst s t t' h (hR.trans ht.2.1) (hR.trans ht'.2.1)
  have hu : IsUnit (r.frame (s, t)) :=
    ⟨⟨_, r.coframe (s, t), (hr.2.1 _ (hp t)).1, (hr.2.1 _ (hp t)).2⟩, rfl⟩
  refine hu.mul_left_cancel ?_
  rcases le_or_gt 0 t with h0 | h0
  · have h0' : 0 ≤ t' := by
      by_contra! h1
      have : t ≠ 0 := fun h => by norm_num [h] at ht
      nlinarith [lt_of_le_of_ne h0 (Ne.symm this)]
    rw [abs_of_nonneg h0] at ht
    rw [abs_of_nonneg h0'] at ht'
    rw [(h₂ s hs t (by simpa using ht.1.2)).2, hf, (h₂ s hs t' (by simpa using ht'.1.2)).2]
  · have h0' : t' ≤ 0 := by
      by_contra! h1
      nlinarith
    rw [abs_of_neg h0] at ht
    rw [abs_of_nonpos h0'] at ht'
    rw [(h₁ s hs t (by simpa using ht.1.1)).2, hf, (h₁ s hs t' (by simpa using ht'.1.1)).2]

/-- **Where two static strips meet** static changes of frame differ by full turns. -/
theorem exists_eq_at_seam (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ} {k : ℤ}
    (hG : ∀ p ∈ strip, R' ≤ p.2 →
      r.frameInChart y p * G p = B * TR.endRotation (shiftEnd k θ) p.1)
    (hG' : ∀ p ∈ strip, p.2 ≤ -R' → r'.frameInChart y p * G' p = B * TR.endRotation θ p.1) :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ M, ∀ t' ≤ -M, r.map (s, t) = y ∧ r'.map (s, t') = y ∧
      r.frame (s, t) * G (s, t) = B * TR.endRotation (shiftEnd k θ) s ∧
      r'.frame (s, t') * G' (s, t') = B * TR.endRotation θ s ∧
      G (s, t) = G' (s, t') * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s := by
  obtain ⟨M₁, h₁⟩ := exists_late_values hr hst hr.2.2.2.2.2.2 (R' := R') (G := G)
    (l := fun s => B * TR.endRotation (shiftEnd k θ) s) fun p hp h => hG p hp (by simpa using h)
  obtain ⟨M₂, h₂⟩ := exists_late_values hr' hst' hr'.2.2.2.2.2.1 (R' := R') (G := G')
    (l := fun s => B * TR.endRotation θ s) fun p hp h => hG' p hp (by simp at h; linarith)
  refine ⟨max (max M₁ M₂) |R|, fun s hs t ht t' ht' => ?_⟩
  rw [le_neg] at ht'
  simp only [ge_iff_le, max_le_iff] at ht ht'
  have hp : (s, t) ∈ strip := ⟨hs, mem_univ _⟩
  obtain ⟨e1, e2⟩ := h₁ s hs t (by simpa using ht.1.1)
  obtain ⟨e1', e2'⟩ := h₂ s hs t' (by simpa using ht'.1.2)
  refine ⟨e1, e1', e2, e2', ?_⟩
  have hu : IsUnit (r.frame (s, t)) :=
    ⟨⟨_, r.coframe (s, t), (hr.2.1 _ hp).1, (hr.2.1 _ hp).2⟩, rfl⟩
  refine hu.mul_left_cancel ?_
  rw [e2, (eq_at_seam hr hr' hst hst' hseam hs ht.2 (le_neg.2 ht'.2)).2.1, ← mul_assoc, e2',
    mul_assoc, endRotation_mul_endRotation]
  conv_rhs => rw [← shiftEnd_zero θ, shiftEnd_add_turn, add_zero]

end FloerAnalysis.Orientation
