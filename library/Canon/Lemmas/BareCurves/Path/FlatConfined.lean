/-
Lemmas only: curves at the start of a path to the structure of a tube.
-/
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.BareCurves.Path.FlatPhase
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.BareCurves.TubePath

/-!
# Curves in the flat part of the cotangent bundle

The symplectic form of the cotangent bundle is exact, so its curves have no closed components.  At
the start of a path to the structure of a tube the curves lie in a compact subset of the flat part.

## Main results

* `BareCurves.mem_reduced_of_phaseForm`: there are no closed components.
* `BareCurves.IsTubePath.exists_isConfined_flatPart`: the curves lie in the flat part.
-/

open KnotContact Manifold Set SkeinCount TopologicalSpace

namespace BareCurves

/-- **Curves in the cotangent bundle have no closed components.** -/
theorem mem_reduced_of_phaseForm {L : Set Phase} {u : BareMap L}
    {J' : u.carrier → EndoField Phase Phase} (hu : u.IsHolomorphic J')
    (hJ' : ∀ p v, v ≠ 0 → 0 < phaseForm ![v, J' p (u.toFun p) v]) : u ∈ BareMap.reduced L := by
  intro p
  by_contra! h
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let U : Opens u.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let v : BareMap {q : Phase | q.2 = 0} :=
    part u U isClosed_connectedComponent fun q hq hb => absurd hb (h q hq)
  exact (isEmpty_of_boundary_zeroSection (u := v) (isHolomorphic_part hu) fun q => hJ' q.1).false
    ⟨p, mem_connectedComponent⟩

/-- **The curves at the start of the path** lie in a compact subset of the flat part. -/
theorem IsTubePath.exists_isConfined_flatPart {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ}
    {N N' : ℝ → Space} {β r κ h R A s δ : ℝ} {J : ℝ → EndoField Phase Phase} {W : Set Phase}
    (hp : IsTubePath K b g N N' φ K₁ β r κ h A s δ J W) (hκ : 0 < κ) (hh : 0 < h)
    (hR : r + 2 / κ ≤ R) {A' : ℝ} (hA' : A' ≤ A) (n : ℤ) :
    ∃ S : Set Phase, IsCompact S ∧ S ⊆ flatPart R h ∧ ∃ ε > 0, IsConfined
      (L := range (phaseBrane K b g N N')) phase (J 0) (areaClass phase A') n S A' ε := by
  obtain ⟨K₀, hK₀, ε, hε, h1⟩ := hp.exists_isCompact
  refine ⟨K₀ ∩ {q | ‖q.1‖ ≤ r + 1 / κ ∧ 2 * h ≤ ‖q.2‖}, hK₀.inter_right
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_const continuous_snd.norm)), fun q hq => ⟨?_, ?_⟩, ε, hε,
    fun u J' h2 h3 _ h4 => ?_⟩
  · have h2 : 1 / κ < 2 / κ := by gcongr; norm_num
    linarith [hq.2.1]
  · linarith [hq.2.2]
  · obtain ⟨B, hB, hu⟩ := h4
    have h5 := hB u h3.1 hu
    refine ⟨fun p => ?_, h5.le⟩
    obtain ⟨h6, h7, -⟩ := h1 0 (left_mem_Icc.2 zero_le_one) u J' h2 h3 (h5.trans_le hA') p
    exact ⟨h6, (h7 rfl).1, (h7 rfl).2.le⟩

end BareCurves
