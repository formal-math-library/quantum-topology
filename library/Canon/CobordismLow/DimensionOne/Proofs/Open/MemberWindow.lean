import Canon.CobordismLow.DimensionOne.Proofs.Open.Member
import Canon.CobordismLow.DimensionOne.Proofs.Open.MidTime

/-!
# The arcs of a member in a window

In a window which contains the centres of all intervals and stays inside the box, each component
of a member without compact piece is a compact arc along the framing: its ends are on the edges of
the window and its other points inside.

## Main results

* `CobordismLow.DimensionOne.exists_windowArc`: the arc of a component in a window.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  (φ : Framing σ.total) {s : Canon.TopologicalSimplex a.len}

/-- A connected component of a member in a window is a compact arc along the framing with its ends
on the edges of the window. -/
theorem exists_windowArc (hσ : HasNoCompactPiece σ) {e : Canon.Bordism.Ambient 1}
    (he : e ∈ memberAt σ s) {α β : ℝ} (hα₀ : (σ.intervals 0).lo 0 s < α)
    (hα : α < (σ.intervals 0).midTime 0 s) (hβ : (σ.intervals 0).midTime (Fin.last _) s < β)
    (hβ₀ : β < (σ.intervals 0).hi (Fin.last _) s) :
    ∃ (γ : ℝ → Canon.Bordism.Ambient 1) (x₀ x₁ : ℝ), x₀ < x₁ ∧
      IsFramingPath φ s γ (Icc x₀ x₁) ∧ InjOn γ (Icc x₀ x₁) ∧
      γ '' Icc x₀ x₁ = connectedComponentIn (memberAt σ s) e ∩ (fun e ↦ e.2 0) ⁻¹' Icc α β ∧
      ((γ x₀).2 0 = α ∨ (γ x₀).2 0 = β) ∧ ((γ x₁).2 0 = α ∨ (γ x₁).2 0 = β) ∧
      ∀ x ∈ Ioo x₀ x₁, (γ x).2 0 ∈ Ioo α β := by
  obtain ⟨I, γ, hI, hIc, h0, hγ0, hγ, himg, -, hinj, hprop⟩ := exists_arc φ hσ he
  have hm0 := (σ.intervals 0).midTime_mem_Ioo 0 s
  have hml := (σ.intervals 0).midTime_mem_Ioo (Fin.last _) s
  have hmono : (σ.intervals 0).midTime 0 s ≤ (σ.intervals 0).midTime (Fin.last _) s :=
    (σ.intervals 0).monotone_midTime s (Fin.zero_le _)
  have hαβ : α ≤ β := hα.le.trans (hmono.trans hβ.le)
  set J := I ∩ (fun x ↦ (γ x).2 0) ⁻¹' Icc α β with hJ
  have hJc : IsCompact J := by
    convert hprop _ inter_subset_left (isCompact_member_window σ hα₀ hβ₀) using 1
    ext x
    exact and_congr_right fun hx ↦ ⟨fun hy ↦ ⟨hγ.mem hx, hy⟩, fun hy ↦ hy.2⟩
  have hJo : OrdConnected J :=
    ordConnected_time_preimage φ hIc hγ (hα.le.trans hm0.2.le) (hml.1.le.trans hβ.le)
  obtain ⟨x, hx, hxt⟩ := exists_time_mem_Icc φ hI hIc ⟨0, h0⟩ hγ hprop (hα₀.trans hα)
    hm0.2.le hmono hml.1.le (hβ.trans hβ₀)
  have hxJ : x ∈ J := ⟨hx, hα.le.trans hxt.1, hxt.2.trans hβ.le⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hJc.exists_isLeast ⟨x, hxJ⟩
  obtain ⟨x₁, hx₁, hmax⟩ := hJc.exists_isGreatest ⟨x, hxJ⟩
  have hJeq : J = Icc x₀ x₁ :=
    Subset.antisymm (fun y hy ↦ ⟨hmin hy, hmax hy⟩) (hJo.out hx₀ hx₁)
  have hd : ∀ y ∈ I, HasDerivAt (fun y ↦ (γ y).2 0) ((framingVec φ (γ y, s)).2 0) y := fun y hy ↦ by
    rw [framingVec_of_mem φ (hγ.mem hy)]
    exact (hγ.hasDerivWithinAt_time hy).hasDerivAt (hI.mem_nhds hy)
  -- a time inside the window stays inside for a while
  have hin : ∀ y ∈ J, (γ y).2 0 ∈ Ioo α β → x₀ < y ∧ y < x₁ := fun y hy hyt ↦ by
    have hev : ∀ᶠ z in 𝓝 y, z ∈ J := eventually_of_mem (Filter.inter_mem (hI.mem_nhds hy.1)
      ((hd y hy.1).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hyt.1 hyt.2)))
        fun z hz ↦ ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h₁ := hmin (hball (y := y - ε / 2)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    have h₂ := hmax (hball (y := y + ε / 2)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    exact ⟨by linarith, by linarith⟩
  have hend : ∀ y ∈ J, ¬ (x₀ < y ∧ y < x₁) → (γ y).2 0 = α ∨ (γ y).2 0 = β := fun y hy hne ↦
    hy.2.1.eq_or_lt.imp Eq.symm fun hlt ↦
      (hy.2.2.eq_or_lt).resolve_right fun hlt' ↦ hne (hin y hy ⟨hlt, hlt'⟩)
  have hmem : ∀ y ∈ Icc x₀ x₁, y ∈ I ∧ (γ y).2 0 ∈ Icc α β := fun y hy ↦ hJeq.superset hy
  refine ⟨γ, x₀, x₁, ?_, hγ.mono fun y hy ↦ (hmem y hy).1, hinj.mono fun y hy ↦ (hmem y hy).1, ?_,
    hend x₀ hx₀ (fun h ↦ h.1.false), hend x₁ hx₁ (fun h ↦ h.2.false), fun y hy ↦ ?_⟩
  · exact (hin x hxJ ⟨hα.trans_le hxt.1, hxt.2.trans_lt hβ⟩).elim lt_trans
  · rw [← hJeq, ← himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem γ hy.1, hy.2⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, hyt⟩
      exact ⟨y, ⟨hy, hyt⟩, rfl⟩
  · obtain ⟨hyI, hyt⟩ := hmem y (Ioo_subset_Icc_self hy)
    have hbox := σ.isBordismFamily_total.mem_box _ (hγ.mem hyI) 0
    have hne : ∀ j, (γ y).2 0 ∈ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s) →
        (framingVec φ (γ y, s)).2 0 ≠ 0 := fun j hj ↦ by
      rw [framingVec_of_mem φ (hγ.mem hyI)]
      exact hγ.deriv_time_ne_zero φ hyI hj
    have hnhds : Icc x₀ x₁ ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    refine ⟨hyt.1.lt_of_ne fun heq ↦ ?_, hyt.2.lt_of_ne fun heq ↦ ?_⟩
    · have hmin' : IsLocalMin (fun y ↦ (γ y).2 0) y :=
        eventually_of_mem hnhds fun z hz ↦ show (γ y).2 0 ≤ (γ z).2 0 by
          linarith [(hmem z hz).2.1]
      exact hne 0 ⟨hbox.1.le, heq ▸ hα.le.trans hm0.2.le⟩
        (hmin'.hasDerivAt_eq_zero (hd y hyI))
    · have hmax' : IsLocalMax (fun y ↦ (γ y).2 0) y :=
        eventually_of_mem hnhds fun z hz ↦ show (γ z).2 0 ≤ (γ y).2 0 by
          linarith [(hmem z hz).2.2]
      exact hne (Fin.last _) ⟨heq.symm ▸ hml.1.le.trans hβ.le, hbox.2.le⟩
        (hmax'.hasDerivAt_eq_zero (hd y hyI))

end CobordismLow.DimensionOne
