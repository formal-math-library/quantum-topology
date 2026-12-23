/-
The Euler characteristic of a region from a height function.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.IND.RegionEuler
import Canon.Lemmas.FloerAnalysis.IND.RegionHeight

/-!
# The Euler characteristic of a region

On a compact surface let `h` be a non-negative smooth function that vanishes exactly on the
curves and whose other critical points are finitely many, each exactly quadratic in a chart.  In
a region, a component of the complement of the curves, the sets on which `h` is at least a given
positive number are compact, so the Euler characteristic of the region is the sum of the indices
of the critical points in it.

## Main results

* `FloerAnalysis.RegionIndex.eulerCharacteristic_region`: the count in one region.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter
open scoped Manifold ContDiff Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

omit [RiemannSurface S] in
/-- The differential of a differentiable function vanishes exactly when its flat gradient does. -/
theorem chartGradient_eq_zero_iff {f : S → ℝ} {x : S}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x) :
    chartGradient f x = 0 ↔ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x = 0 := by
  rw [chartGradient, dualVector_eq_zero, hf.mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, chartAt_self_eq]
  rfl

open scoped Classical in
/-- **The Euler characteristic of a region.** -/
theorem eulerCharacteristic_region [CompactSpace S] {A B : Fin d → Set S} {h : S → ℝ}
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x, 0 ≤ h x)
    (hz : ∀ x, h x = 0 ↔ x ∈ curveUnion A ∪ curveUnion B) {C : Finset S}
    {ψ : S → OpenPartialHomeomorph S ℂ} {ε₁ ε₂ : S → ℝ}
    (hcrit : ∀ x ∉ curveUnion A ∪ curveUnion B, chartGradient h x = 0 ↔ x ∈ C)
    (hq : ∀ p ∈ C, IsQuadraticAt h p (ψ p) (ε₁ p) (ε₂ p)) {sgn : S → ℤ}
    (hs : ∀ p ∈ C, (sgn p : ℝ) = ε₁ p * ε₂ p) {R : Set S} (hR : R ∈ regions A B) :
    AlgebraicTopology.eulerCharacteristic R = ∑ p ∈ C with p ∈ R, sgn p := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨y, hy, rfl⟩ := hR
  set O := offCurves A B with hOdef
  have hoff : ∀ x, x ∈ O ↔ 0 < h x := fun x => by
    rw [hOdef, offCurves, mem_compl_iff, ← hz]
    exact ⟨fun hne => (h0 x).lt_of_ne (Ne.symm hne), fun hlt => hlt.ne'⟩
  have hO : IsOpen O := by
    rw [show O = h ⁻¹' Ioi 0 from ext hoff]
    exact isOpen_Ioi.preimage hh.continuous
  set R := connectedComponentIn O y with hRdef
  have hK : ∀ a, 0 < a → IsCompact {x | x ∈ R ∧ a ≤ h x} := by
    intro a ha
    have heq : {x | x ∈ R ∧ a ≤ h x} = closure R ∩ h ⁻¹' Ici a := by
      refine Subset.antisymm (fun x hx => ⟨subset_closure hx.1, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
      have hxO : x ∈ O := (hoff x).2 (ha.trans_le hx.2)
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hx.1 _ hO.connectedComponentIn
        (mem_connectedComponentIn hxO)
      rw [hRdef, connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
      exact mem_connectedComponentIn hxO
    rw [heq]
    exact (isClosed_closure.inter (isClosed_Ici.preimage hh.continuous)).isCompact
  obtain ⟨N, -, hN⟩ := MorseCount.exists_euler_eq_sum (R := R) hO.connectedComponentIn hh
    (fun x hx => (hoff x).1 (connectedComponentIn_subset _ _ hx)) hK
    (C := C.filter (· ∈ R)) (sgn := sgn) (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun x hx hx0 => Finset.mem_filter.2 ⟨(hcrit x (connectedComponentIn_subset _ _ hx)).1
      ((chartGradient_eq_zero_iff ((hh x).mdifferentiableAt (by simp))).2 hx0), hx⟩)
    fun p hp => by
      obtain ⟨hψ, hps, hp0, hε, hf⟩ := hq p (Finset.mem_filter.1 hp).1
      exact ⟨ψ p, hψ, hps, hp0, ε₁ p, ε₂ p,
        by simpa [IsSignPair, MorseCount.IsModel] using hε, hs p (Finset.mem_filter.1 hp).1,
        ((ψ p).open_source.eventually_mem hps).mono fun x hx => by
          rw [hf x hx, MorseCount.quad]; ring⟩
  exact hN

end RegionIndex

end FloerAnalysis

end
