/-
The crossings of a transverse line with the axis form a meander walk.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.LuneTree
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneWalk

/-!
# Walks of lines are meander walks

Two steps of a walk on one side of the axis are disjoint arcs of one half plane, so the ends of one
are both inside or both outside the interval under the other.

## Main results

* `BorderedFloer.CurveFloer.IsCrossingWalk.isMeanderWalk`: the meander walk of a crossing walk.
-/

open Complex Set

noncomputable section

namespace BorderedFloer.CurveFloer

variable {ℓ : ℝ → ℂ} {T : ℕ → ℝ} {side : ℕ → Bool} {i j : ℕ}

/-- A point other than the ends is in a gap exactly if it is in the closed interval. -/
theorem inGap_iff_mem_uIcc {w : ℕ → ℝ} {a : ℕ} {v : ℝ} (h₁ : v ≠ w a) (h₂ : v ≠ w (a + 1)) :
    InGap w a v ↔ v ∈ uIcc (w a) (w (a + 1)) := by
  rw [mem_uIcc, InGap]
  refine ⟨fun h => h.imp (fun h => ⟨h.1.le, h.2.le⟩) fun h => ⟨h.1.le, h.2.le⟩, fun h => h.imp ?_ ?_⟩
  · exact fun h => ⟨h.1.lt_of_ne' h₁, h.2.lt_of_ne h₂⟩
  · exact fun h => ⟨h.1.lt_of_ne' h₂, h.2.lt_of_ne h₁⟩

/-- Two steps above the axis do not cross. -/
theorem IsCrossingWalk.inGap_iff_of_side (hℓ : IsTransverseLine ℓ)
    (hW : IsCrossingWalk ℓ T side i j) {a b : ℕ} (ha : i ≤ a) (ha' : a < j) (hb : i ≤ b)
    (hb' : b < j) (hab : a + 1 < b ∨ b + 1 < a) (hsa : side a = true) (hsb : side b = true) :
    InGap (fun k => (ℓ (T k)).re) a (ℓ (T b)).re ↔
      InGap (fun k => (ℓ (T k)).re) a (ℓ (T (b + 1))).re := by
  have hinj := hW.monotone_times.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have harc : ∀ k, i ≤ k → k < j → side k = true →
      Canon.PlaneCurves.IsHalfPlaneArc (timeArc ℓ (T k) (T (k + 1))) := fun k hk hk' hs =>
    isHalfPlaneArc_timeArc hℓ
      (fun e => by have := hinj ⟨hk, hk'.le⟩ ⟨by omega, hk'⟩ e; omega)
      (fun τ hτ => by simpa [hs] using hW.arc_side k hk hk' τ hτ)
      (hW.im_eq k ⟨hk, hk'.le⟩) (hW.im_eq (k + 1) ⟨by omega, hk'⟩)
  obtain ⟨R, hR⟩ := exists_isArcRegion (harc a ha ha' hsa)
  set v := timeArc ℓ (T b) (T (b + 1)) with hvdef
  have hcont : ContinuousOn v (Icc 0 1) :=
    (hℓ.contDiff.continuous.comp (by fun_prop)).continuousOn
  have hup : v '' Icc 0 1 ⊆ closedUpper := by
    rw [hvdef, image_timeArc]
    rintro _ ⟨τ, hτ, rfl⟩
    show 0 ≤ (ℓ τ).im
    rcases eq_or_eq_or_mem_uIoo hτ with rfl | rfl | h
    · exact (hW.im_eq b ⟨hb, hb'.le⟩).ge
    · exact (hW.im_eq (b + 1) ⟨by omega, hb'⟩).ge
    · have := hW.arc_side b hb hb' τ h
      rw [hsb, if_pos rfl] at this
      exact this.le
  have hdis : Disjoint (v '' Icc 0 1) (timeArc ℓ (T a) (T (a + 1)) '' Icc 0 1) := by
    rw [hvdef, image_timeArc, image_timeArc]
    refine Disjoint.image ?_ hℓ.injective.injOn (subset_univ _) (subset_univ _)
    rcases hab with h | h
    · exact (hW.disjoint_times ha a.le_succ h b.le_succ hb').symm
    · exact hW.disjoint_times hb b.le_succ h a.le_succ ha'
  have hv₀ : v 0 = ℓ (T b) := timeArc_zero _ _ _
  have hv₁ : v 1 = ℓ (T (b + 1)) := timeArc_one _ _ _
  have hne : ∀ p q, i ≤ p → p ≤ j → i ≤ q → q ≤ j → p ≠ q → (ℓ (T p)).re ≠ (ℓ (T q)).re :=
    fun p q hp hp' hq hq' hpq e => hpq (hinj ⟨hp, hp'⟩ ⟨hq, hq'⟩ (hℓ.injective
      (Complex.ext e (by rw [hW.im_eq p ⟨hp, hp'⟩, hW.im_eq q ⟨hq, hq'⟩]))))
  rw [inGap_iff_mem_uIcc (hne _ _ hb hb'.le ha ha'.le (by omega))
      (hne _ _ hb hb'.le (by omega) ha' (by omega)),
    inGap_iff_mem_uIcc (hne _ _ (by omega) hb' ha ha'.le (by omega))
      (hne _ _ (by omega) hb' (by omega) ha' (by omega))]
  have haxis : ∀ z : ℂ, z.im = 0 →
      (z ∈ R ↔ z.re ∈ uIcc (ℓ (T a)).re (ℓ (T (a + 1))).re) := fun z hz => by
    simpa only [timeArc_zero, timeArc_one] using hR.mem_axis z hz
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have him₀ : (v 0).im = 0 := by rw [hv₀]; exact hW.im_eq b ⟨hb, hb'.le⟩
  have him₁ : (v 1).im = 0 := by rw [hv₁]; exact hW.im_eq (b + 1) ⟨by omega, hb'⟩
  constructor
  · intro hin
    have := hR.arc_subset hcont hup hdis him₀ (by simpa only [hv₀, timeArc_zero, timeArc_one] using hin)
      (mem_image_of_mem v h1)
    simpa only [hv₁] using (haxis _ him₁).1 this
  · intro hin
    by_contra hout
    exact disjoint_left.1
      (hR.arc_disjoint hcont hup hdis him₀ (by simpa only [hv₀, timeArc_zero, timeArc_one] using hout))
      (mem_image_of_mem v h1) ((haxis _ him₁).2 (by simpa only [hv₁] using hin))

/-- The walk of a transverse line is a meander walk. -/
theorem IsCrossingWalk.isMeanderWalk (hℓ : IsTransverseLine ℓ)
    (hW : IsCrossingWalk ℓ T side i j) : IsMeanderWalk (fun k => (ℓ (T k)).re) i j where
  injOn p hp q hq e := hW.monotone_times.elim StrictMonoOn.injOn StrictAntiOn.injOn hp hq
    (hℓ.injective (Complex.ext e (by rw [hW.im_eq p hp, hW.im_eq q hq])))
  noncrossing a b ha ha' hb hb' hab hpar := by
    have hpar' : (a + b) % 2 = 0 := Nat.even_iff.1 hpar
    have hside : side a = side b := by
      rcases le_total a b with h | h
      · have e := hW.side_add ha (b - a) (by omega)
        rw [show a + (b - a) = b by omega, if_pos (by omega)] at e
        exact e.symm
      · have e := hW.side_add hb (a - b) (by omega)
        rwa [show b + (a - b) = a by omega, if_pos (by omega)] at e
    have hgap : a + 1 < b ∨ b + 1 < a := by omega
    cases hs : side a
    · have h := hW.neg.inGap_iff_of_side hℓ.neg ha ha' hb hb' hgap (by simp [hs])
        (by simp [← hside, hs])
      simp only [neg_re] at h
      rwa [show (fun k => -(ℓ (T k)).re) = -fun k => (ℓ (T k)).re from rfl, inGap_neg,
        inGap_neg] at h
    · exact hW.inGap_iff_of_side hℓ ha ha' hb hb' hgap hs (hside.symm.trans hs)

end BorderedFloer.CurveFloer
