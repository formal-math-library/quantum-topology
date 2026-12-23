/-
The sign of a strip of a family does not depend on the time of the cuts.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.InstantonFloer.FramingChain

/-!
# The sign of a strip and the time

The sign of a strip of a family is read from the families cut off at the times between a first
and a last one.  Where the family is constant a later last time and an earlier first time only add
constant pieces, so the two sweeps differ by a change of the parameter, and this does not change
the sign of transport.

## Main results

* `SingularInstanton.transportSign_comp_iff`: transport and changes of the parameter.
* `FarFloer.ContactIndependence.hasStripSign_iff_of_le`: the sign does not depend on the time.
-/

open Set

namespace SingularInstanton

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  {D : ℝ → U → V} {U0 : Set U} {V0 : Set V} {Q0 : Set (U → ℝ)} {a b : ℝ} {f₀ f₁ : Border U V}
  {s : ℤ}

/-- An increasing change of the parameter carries chains of framings to such chains, with the same
sign. -/
theorem FramingChain.comp (κ : ℝ ≃o ℝ) (h : FramingChain D U0 V0 Q0 a b f₀ f₁ s) :
    FramingChain (fun t => D (κ t)) U0 V0 Q0 (κ.symm a) (κ.symm b) f₀ f₁ s := by
  have key {a b : ℝ} {g : Border U V} (hg : FramesOn D U0 V0 Q0 a b g) :
      FramesOn (fun t => D (κ t)) U0 V0 Q0 (κ.symm a) (κ.symm b) g := by
    have hm : MapsTo κ (Icc (κ.symm a) (κ.symm b)) (Icc a b) := fun t ht =>
      ⟨κ.symm_apply_le.1 ht.1, κ.le_symm_apply.1 ht.2⟩
    exact ⟨fun t ht => hg.1 _ (hm ht), fun w hw y =>
      ⟨(hg.2 w hw y).1.comp κ.continuous.continuousOn hm,
        fun q hq => ((hg.2 w hw y).2 q hq).comp κ.continuous.continuousOn hm⟩⟩
  induction h with
  | single hab hg =>
    simpa using FramingChain.single (f₀ := _) (f₁ := _) (κ.symm.strictMono hab) (key hg)
  | cons hab hg _ ih =>
    simpa using FramingChain.cons (f₀ := _) (κ.symm.strictMono hab) (key hg) ih

/-- **The sign of transport does not depend on the parameter**: an increasing change of it that
keeps the ends keeps the sign. -/
theorem transportSign_comp_iff (κ : ℝ ≃o ℝ) (h0 : κ 0 = 0) (h1 : κ 1 = 1) :
    TransportSign (fun t => D (κ t)) U0 V0 Q0 f₀ f₁ s ↔ TransportSign D U0 V0 Q0 f₀ f₁ s := by
  have key {D : ℝ → U → V} {κ : ℝ ≃o ℝ} (h0 : κ 0 = 0) (h1 : κ 1 = 1)
      (h : TransportSign D U0 V0 Q0 f₀ f₁ s) :
      TransportSign (fun t => D (κ t)) U0 V0 Q0 f₀ f₁ s := by
    rw [transportSign_iff_framingChain] at h ⊢
    refine ⟨fun t ht => h.1 _ ⟨h0.ge.trans (κ.monotone ht.1), (κ.monotone ht.2).trans h1.le⟩, ?_⟩
    have := h.2.comp κ
    rwa [κ.symm_apply_eq.2 h0.symm, κ.symm_apply_eq.2 h1.symm] at this
  refine ⟨fun h => ?_, key h0 h1⟩
  simpa using key (κ := κ.symm) (κ.symm_apply_eq.2 h0.symm) (κ.symm_apply_eq.2 h1.symm) h

end SingularInstanton

open scoped Manifold ContDiff
open SingularInstanton HeegaardFloer FloerAnalysis

namespace FarFloer.ContactIndependence

/-- An increasing change of the line that fixes the numbers between `-m` and `m`, moves the others
outwards, and moves `m + 1` and `-(m + 1)` by `δ`. -/
theorem exists_orderIso_stretch_outside {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) :
    ∃ κ : ℝ ≃o ℝ, κ (m + 1) = m + 1 + δ ∧ κ (-(m + 1)) = -(m + 1 + δ) ∧
      (∀ c, |c| ≤ m → κ c = c) ∧ (∀ c, m ≤ c → c ≤ κ c) ∧ ∀ c ≤ -m, κ c ≤ c := by
  let f : ℝ → ℝ := fun c => c + δ * (max (c - m) 0 - max (-c - m) 0)
  have hf : StrictMono f := strictMono_id.add_monotone fun a b hab =>
    mul_le_mul_of_nonneg_left (sub_le_sub (max_le_max_right 0 (by linarith))
      (max_le_max_right 0 (by linarith))) hδ
  have hc : Continuous f := by fun_prop
  have h1 {c : ℝ} (h : 0 ≤ c) : c ≤ f c := by
    have : max (-c - m) 0 = 0 := max_eq_right (by linarith)
    simp only [f, this, sub_zero, le_add_iff_nonneg_right]
    positivity
  have h2 {c : ℝ} (h : c ≤ 0) : f c ≤ c := by
    have : max (c - m) 0 = 0 := max_eq_right (by linarith)
    simp only [f, this, zero_sub, mul_neg, add_neg_le_iff_le_add, le_add_iff_nonneg_right]
    positivity
  have hs : Function.Surjective f := fun y => mem_range_of_exists_le_of_exists_ge hc
    ⟨min y 0, (h2 (min_le_right _ _)).trans (min_le_left _ _)⟩
    ⟨max y 0, (le_max_left _ _).trans (h1 (le_max_right _ _))⟩
  refine ⟨hf.orderIsoOfSurjective f hs, ?_, ?_, fun c hc => ?_, fun c hc => h1 (hm.trans hc),
    fun c hc => h2 (hc.trans (neg_nonpos.2 hm))⟩
  · change m + 1 + δ * (max (m + 1 - m) 0 - max (-(m + 1) - m) 0) = _
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · change -(m + 1) + δ * (max (-(m + 1) - m) 0 - max (- -(m + 1) - m) 0) = _
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · obtain ⟨h, h'⟩ := abs_le.1 hc
    simp [f, max_eq_right (show -c - m ≤ 0 by linarith), max_eq_right (show c - m ≤ 0 by linarith)]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {T T' : ℝ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The sign of a strip does not depend on the time.** A family that is constant before the time
`-T` and after `T` gives every strip the same signs for each later time `T'`. -/
theorem hasStripSign_iff_of_le (hT : 0 ≤ T) (h : T ≤ T')
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -T, K s t = K s (-T))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T ≤ t → K s t = K s T) (ε : ℤ) :
    HasStripSign o J K T φ u ε ↔ HasStripSign o J K T' φ u ε := by
  obtain ⟨l, hl1, hl0, hl, hlt, hlb⟩ := exists_orderIso_stretch_outside (m := T + 1) (by linarith)
    (sub_nonneg.2 h)
  have hop {r : StripRep d X} {L L' : StripFamily 𝓘(ℝ, Fin d → ℂ) X}
      (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, L s t = L' s t) :
      familyOperator r L = familyOperator r L' := by
    funext ξ p
    simp only [familyOperator, StripRep.operator]
    split
    · next hp => rw [hL p.1 hp.1]
    · rfl
  have htop (r : StripRep d X) {c : ℝ} (hc : T ≤ c) :
      familyOperator r (cutFamily K c) = familyOperator r K := hop fun s hs t => by
    rcases le_total t c with ht | ht
    · simp [cutFamily, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
    · refine (h1 s hs _ ?_).trans (h1 s hs t (hc.trans ht)).symm
      nlinarith [Real.smoothTransition.le_one (t - c)]
  have hbot (r : StripRep d X) {c : ℝ} (hc : c ≤ -(T + 1)) :
      familyOperator r (cutFamily K c) = familyOperator r fun s _ => K s (-T) :=
    hop fun s hs t => h0 s hs _ <| by
      rcases le_total (c + 1) t with ht | ht
      · rw [Real.smoothTransition.one_of_one_le (by linarith)]
        linarith
      · nlinarith [Real.smoothTransition.nonneg (t - c), Real.smoothTransition.le_one (t - c)]
  have hstretch (r : StripRep d X) (c : ℝ) :
      familyOperator r (cutFamily K (l c)) = familyOperator r (cutFamily K c) := by
    by_cases hc : |c| ≤ T + 1
    · rw [hl c hc]
    · rcases lt_abs.1 (not_le.1 hc) with hc | hc
      · exact (htop r (by linarith [hlt c hc.le])).trans (htop r (by linarith)).symm
      · exact (hbot r (by linarith [hlb c (by linarith)])).trans (hbot r (by linarith)).symm
  have aff (S : ℝ) : ∃ κ : ℝ ≃o ℝ, ∀ τ, κ τ = sweepTime S τ :=
    ⟨((OrderIso.mulLeft₀ 2 two_pos).trans (OrderIso.addRight (-1))).trans
      (OrderIso.mulRight₀ (|S| + 2) (by positivity)), fun τ => by simp [sweepTime, sub_eq_add_neg]⟩
  obtain ⟨k, hk⟩ := aff T
  obtain ⟨k', hk'⟩ := aff T'
  have key (r : StripRep d X) (f b : StripBorder d) (σ : ℤ) :
      TransportSign (fun τ => familyOperator r (cutPath K T τ)) (stripSections d) (stripTargets d)
          (stripForms d) f b σ ↔
        TransportSign (fun τ => familyOperator r (cutPath K T' τ)) (stripSections d)
          (stripTargets d) (stripForms d) f b σ := by
    refine Iff.trans ?_ (transportSign_comp_iff ((k.trans l).trans k'.symm) ?_ ?_)
    · simp [cutPath, ← hk, ← hk', hstretch]
    all_goals
      rw [OrderIso.trans_apply, OrderIso.trans_apply, k'.symm_apply_eq, hk, hk', sweepTime,
        sweepTime, abs_of_nonneg hT, abs_of_nonneg (hT.trans h)]
    · convert hl0 using 2 <;> ring
    · convert hl1 using 2 <;> ring
  simp only [HasStripSign, key]

end FarFloer.ContactIndependence
