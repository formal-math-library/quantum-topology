/-
Slab extensions and readings for the map of norm one.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Construction
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Extension
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SlabReading

/-!
# Passing between the maps to the circle

The data between the edges are made for a map that is the given one on the side only.  A slab
extension of a flow of the cut for the new map is one for the given map, and so is a reading of
the slab.

## Main results

* `Canon.Sutured.SideFlow.cut_congr_map`
* `Canon.Sutured.SideFlow.IsSlabExtension.of_ofEdge`
* `Canon.Sutured.SideFlow.IsSlabReading.of_ofMap`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.SideFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s h₀ s₀ h₀' s₀' : N → ℝ}
  {φ ψ : N → ℂ}

/-- A slab extension of the flow moved to a side and a sign with the same signs is one of the
flow. -/
theorem IsSlabExtension.of_ofEdge {F : SideFlow o h s} {F₀ : SideFlow o h₀ s₀}
    {hpos : ∀ x, 0 < h₀ x ↔ 0 < h₀' x} {hzero : ∀ x, h₀ x = 0 ↔ h₀' x = 0}
    {hsign : ∀ x, h₀ x = 0 → (0 < s₀ x ↔ 0 < s₀' x) ∧ (s₀ x = 0 ↔ s₀' x = 0)}
    {hedge : ∃ c : N → ℝ, Continuous c ∧
      ∀ x, h₀' x = 0 → 0 < c x ∧ rateAlong F₀.field h₀' x = -(c x * s₀' x)}
    {hrate : ∀ x, h₀' x = 0 → s₀' x = 0 → 0 < rateAlong F₀.field s₀' x} {S : Set N} {m : ℕ}
    {lo hi : SlabIndex F₀.size m ≃ Fin F.size}
    (hE : F.IsSlabExtension (F₀.ofEdge hpos hzero hsign hedge hrate) S lo hi) :
    F.IsSlabExtension F₀ S lo hi := by
  have hge : ∀ x, 0 ≤ h₀ x ↔ 0 ≤ h₀' x := fun x => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hpos x, eq_comm, hzero x, eq_comm]
  have hle : ∀ x, h₀ x ≤ 0 ↔ h₀' x ≤ 0 := fun x => by
    rw [← not_lt, ← not_lt, hpos x]
  exact
    { side := fun x hx => hE.side x ((hge x).1 hx)
      field_eq := fun x hx => hE.field_eq x ((hge x).1 hx)
      height_edge := fun x hx => by
        rw [(hsign x hx).1, (hsign x hx).2]
        exact hE.height_edge x ((hzero x).1 hx)
      low_child := hE.low_child
      high_child := hE.high_child
      off_cut := fun z x hx => hE.off_cut z x ((hge x).1 hx)
      low_mid := hE.low_mid
      high_mid := hE.high_mid
      middle := hE.middle
      below := hE.below
      above := hE.above
      pattern := hE.pattern
      outer_low := hE.outer_low
      outer_high := hE.outer_high
      suture := fun q hq hsq => hE.suture q ((hzero q).1 hq) ((hsign q hq).2.1 hsq)
      between := fun r hr hr₀ => (hE.between r hr ((hle r).1 hr₀)).imp_right
        fun ⟨y, hy, hy₀⟩ => ⟨y, hy, (hpos y).2 hy₀⟩ }

/-- A map that is the same on the side has the same cuts, with the same signs on their edges, and
a flow of a cut crosses the edge for either map in the same way. -/
theorem cut_congr_map (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hφψ : ∀ x, 0 ≤ h x → ψ x = φ x)
    {δ : ℝ} (hδ : 0 < δ)
    (F₀ : SideFlow o (fun x => Complex.normSq (φ x - 1) * h x - δ)
      fun x => Complex.normSq (φ x - 1) * s x - h x * (φ x).im)
    (hh₀ : Chartwise.IsCompactSide fun x => Complex.normSq (φ x - 1) * h x - δ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) :
    (Chartwise.IsCompactSide fun x => Complex.normSq (ψ x - 1) * h x - δ) ∧
      (∀ x, 0 < Complex.normSq (φ x - 1) * h x - δ ↔
        0 < Complex.normSq (ψ x - 1) * h x - δ) ∧
      (∀ x, Complex.normSq (φ x - 1) * h x - δ = 0 ↔
        Complex.normSq (ψ x - 1) * h x - δ = 0) ∧
      (∀ x, Complex.normSq (φ x - 1) * h x - δ = 0 →
        (0 < Complex.normSq (φ x - 1) * s x - h x * (φ x).im ↔
          0 < Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im) ∧
        (Complex.normSq (φ x - 1) * s x - h x * (φ x).im = 0 ↔
          Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im = 0)) ∧
      (∃ c : N → ℝ, Continuous c ∧ ∀ x, Complex.normSq (ψ x - 1) * h x - δ = 0 →
        0 < c x ∧ rateAlong F₀.field (fun y => Complex.normSq (ψ y - 1) * h y - δ) x =
          -(c x * (Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im))) ∧
      ∀ x, Complex.normSq (ψ x - 1) * h x - δ = 0 →
        Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im = 0 →
          0 < rateAlong F₀.field
            (fun y => Complex.normSq (ψ y - 1) * s y - h y * (ψ y).im) x := by
  have hneg : ∀ (w : N → ℂ) x, h x ≤ 0 → Complex.normSq (w x - 1) * h x - δ < 0 := fun w x hx => by
    linarith [mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg (w x - 1)) hx]
  have hval : ∀ x, 0 < h x → ψ x = φ x := fun x hx => hφψ x hx.le
  have hev : ∀ x, 0 < h x → ∀ᶠ y in 𝓝 x, ψ y = φ y := fun x hx =>
    (hh.continuous.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => hval y hy
  have hpos : ∀ x, 0 < Complex.normSq (φ x - 1) * h x - δ ↔
      0 < Complex.normSq (ψ x - 1) * h x - δ := fun x => by
    rcases le_or_gt (h x) 0 with hx | hx
    · exact iff_of_false (hneg φ x hx).not_gt (hneg ψ x hx).not_gt
    · rw [hval x hx]
  have hzero : ∀ x, Complex.normSq (φ x - 1) * h x - δ = 0 ↔
      Complex.normSq (ψ x - 1) * h x - δ = 0 := fun x => by
    rcases le_or_gt (h x) 0 with hx | hx
    · exact iff_of_false (hneg φ x hx).ne (hneg ψ x hx).ne
    · rw [hval x hx]
  have hcut : ∀ x, Complex.normSq (φ x - 1) * h x - δ = 0 → 0 < h x := fun x hx =>
    not_le.1 fun hle => (hneg φ x hle).ne hx
  have hr : ∀ (v : N → ℂ → ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) x, 0 < h x →
      rateAlong X (fun y => v y (ψ y)) x = rateAlong X (fun y => v y (φ y)) x := fun v X x hx => by
    have e : (fun y => v y (ψ y)) =ᶠ[𝓝 x] fun y => v y (φ y) :=
      (hev x hx).mono fun y hy => by simp only [hy]
    rw [rateAlong, e.mfderiv_eq]
    rfl
  obtain ⟨c, hc, hcF⟩ := F₀.rate_edge
  have hsign : ∀ x, Complex.normSq (φ x - 1) * h x - δ = 0 →
      (0 < Complex.normSq (φ x - 1) * s x - h x * (φ x).im ↔
        0 < Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im) ∧
      (Complex.normSq (φ x - 1) * s x - h x * (φ x).im = 0 ↔
        Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im = 0) := fun x hx => by
    rw [hval x (hcut x hx)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hedge : ∃ c : N → ℝ, Continuous c ∧ ∀ x, Complex.normSq (ψ x - 1) * h x - δ = 0 →
      0 < c x ∧ rateAlong F₀.field (fun y => Complex.normSq (ψ y - 1) * h y - δ) x =
        -(c x * (Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im)) := by
    refine ⟨c, hc, fun x hx => ⟨(hcF x ((hzero x).2 hx)).1, ?_⟩⟩
    have hx' := (hzero x).2 hx
    rw [hr (fun y z => Complex.normSq (z - 1) * h y - δ) _ x (hcut x hx'), (hcF x hx').2,
      hval x (hcut x hx')]
  have hrate : ∀ x, Complex.normSq (ψ x - 1) * h x - δ = 0 →
      Complex.normSq (ψ x - 1) * s x - h x * (ψ x).im = 0 →
        0 < rateAlong F₀.field
          (fun y => Complex.normSq (ψ y - 1) * s y - h y * (ψ y).im) x := fun x hx hsx => by
    have hx' := (hzero x).2 hx
    rw [hr (fun y z => Complex.normSq (z - 1) * s y - h y * z.im) _ x (hcut x hx')]
    exact F₀.rate_sign x hx' ((hsign x hx').2.2 hsx)
  refine ⟨⟨?_, fun x hx => ?_, ?_⟩, hpos, hzero, hsign, hedge, hrate⟩
  · have h1 : ContDiff ℝ ∞ fun z : ℂ => (z.re - 1) * (z.re - 1) + z.im * z.im :=
      ((Complex.reCLM.contDiff.sub contDiff_const).mul
        (Complex.reCLM.contDiff.sub contDiff_const)).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact (((h1.contMDiff.comp hψ).congr fun y => by simp [Complex.normSq_apply]).mul hh).sub
      contMDiff_const
  · have hx' := (hzero x).2 hx
    have e : (fun y => Complex.normSq (ψ y - 1) * h y - δ) =ᶠ[𝓝 x]
        fun y => Complex.normSq (φ y - 1) * h y - δ :=
      (hev x (hcut x hx')).mono fun y hy => by simp only [hy]
    rw [e.mfderiv_eq]
    exact hh₀.regular x hx'
  · have : {x | 0 ≤ Complex.normSq (ψ x - 1) * h x - δ} =
        {x | 0 ≤ Complex.normSq (φ x - 1) * h x - δ} := ext fun x => by
      simp only [mem_ofPred]
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hpos x, eq_comm, ← hzero x, eq_comm]
    rw [this]
    exact hh₀.isCompact

/-- A reading of the slab by the flow along the sheet for a map that is the same on the side is
one by the flow along the sheet. -/
theorem IsSlabReading.of_ofMap {F : SideFlow o h s} {G : SheetFlow o h s φ}
    {hside : ∀ x, 0 ≤ h x → ψ x = φ x}
    {him : ∀ x, 0 ≤ h x → φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x} {d : ℕ}
    {lo hi : SlabIndex d G.size ≃ Fin F.size} {c : ℝ}
    (hR : F.IsSlabReading (G.ofMap hside him) lo hi c) : F.IsSlabReading G lo hi c := by
  have hφ : ∀ {x}, 0 < h x → ψ x = φ x := fun hx => hside _ hx.le
  exact
    { angle_mem := hR.angle_mem
      notMem_upper := fun x hx he => hR.notMem_upper x hx ((hφ hx).trans he)
      notMem_lower := fun x hx he => hR.notMem_lower x hx ((hφ hx).trans he)
      middle_iff := fun i j x hx => by
        have hpos : 0 < h x := by
          obtain ⟨γ, -, hp, rfl, -⟩ := hx.1
          exact hp 0 Set.self_mem_Iic
        rw [← hφ hpos]
        exact hR.middle_iff i j x hx
      rise := fun x hx he => by
        rw [show rateAlong F.field (fun y => (φ y).im) x = rateAlong F.field (fun y => (ψ y).im) x
          by rw [rateAlong, rateAlong, him x hx.le he]; rfl]
        exact hR.rise x hx ((hφ hx).trans he)
      once := fun γ t ht hγ hp h0 => by
        rw [← hφ (hp t ⟨ht.le, le_rfl⟩)]
        exact hR.once γ t ht hγ hp ((hφ (hp 0 ⟨le_rfl, ht.le⟩)).trans h0)
      notMem_stableIn_low := fun x hx he => hR.notMem_stableIn_low x hx ((hφ hx).trans he)
      notMem_unstableIn_high := fun x hx he => hR.notMem_unstableIn_high x hx ((hφ hx).trans he)
      regular_eq := by
        rw [← G.regular_ofMap hside him, hR.regular_eq]
        ext x
        exact and_congr_right fun hx => by
          show ψ x = 1 ↔ φ x = 1
          rw [hφ hx.1]
      mem_unstableIn := fun x hx he => hR.mem_unstableIn x hx ((hφ hx).trans he)
      mem_stableIn := fun x hx he => hR.mem_stableIn x hx ((hφ hx).trans he) }

end Canon.Sutured.SideFlow

end
