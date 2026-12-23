/-
Topological coordinates of strata.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.Basic
import Canon.Lemmas.OrientedStratified.Isotopy

/-!
# Topological coordinates

Topological coordinates of a stratum may be followed by a map of the coordinate space that has a
local degree, and they are carried along by isomorphisms of the stratum.

## Main definition and results

* `OrientedStratified.Stratification.topAtlas`: the oriented topological manifold of a stratum.
* `OrientedStratified.Stratification.HasTopCoordinates.change`
* `OrientedStratified.Stratification.HasTopCoordinates.map`
* `OrientedStratified.Stratification.HasCoordinates.sign_eq`
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

noncomputable section

universe u

namespace OrientedStratified.Stratification

variable {X : Type u} [TopologicalSpace X] {n j : ℕ} {M : Stratification fullSpace n X}
  {σ τ : ℤˣ} {q q' : X → Fin j → ℝ} {x : X}

variable (M j) in
/-- The oriented topological manifold of the strata of dimension `j`. -/
def topAtlas : MaximalAtlas (degreeGroupoid (fullSpace j)) (M.stratum j) :=
  MaximalAtlas.generate (M.strataAtlas j).charts (M.strataAtlas j).exists_mem_source
    fun e he e' he' => smoothGroupoid_le_degreeGroupoid ((M.strataAtlas j).compatible e he e' he')

theorem mem_topAtlas {c : OpenPartialHomeomorph (M.stratum j) (SignedModel (fullSpace j))}
    (hc : c ∈ (M.strataAtlas j).charts) : c ∈ (M.topAtlas j).charts :=
  MaximalAtlas.subset_generate _ _ hc

/-- Topological coordinates followed by a map that has a local degree. -/
theorem HasTopCoordinates.change {C : ∀ j, Set (Fin j → ℝ)} {M : Stratification C n X}
    {k : (Fin j → ℝ) → Fin j → ℝ} (h : M.HasTopCoordinates j σ q x)
    (hk : HasLocalDegree τ k (q x)) (hq' : ∀ᶠ y in 𝓝 x, y ∈ M.stratum j → q' y = k (q y)) :
    M.HasTopCoordinates j (σ * τ) q' x := by
  obtain ⟨hx, c, hc, hxc, g, hg, hq⟩ := h
  refine ⟨hx, c, hc, hxc, k ∘ g, ?_, ?_⟩
  · rw [mul_right_comm]
    exact hg.comp (hq.self_of_nhds ▸ hk)
  · filter_upwards [hq, continuous_subtype_val.continuousAt.eventually hq'] with y hy hy'
    rw [hy' y.2, hy]
    rfl

/-- Isomorphisms of a stratum carry topological coordinates along. -/
theorem HasTopCoordinates.map (h : M.HasTopCoordinates j σ q x) {φ : M.stratum j → M.stratum j}
    (hφ : ∀ hx : x ∈ M.stratum j, (M.topAtlas j).IsIsoAt (M.topAtlas j) φ ⟨x, hx⟩) {x' : X}
    (hx' : ∀ hx : x ∈ M.stratum j, (φ ⟨x, hx⟩ : X) = x')
    (hq' : ∀ y : M.stratum j, q' (φ y) = q y) : M.HasTopCoordinates j σ q' x' := by
  obtain ⟨hx, c, hc, hxc, g, hg, hq⟩ := h
  obtain rfl := hx' hx
  obtain ⟨ψ, hψ, hψx, hright, -⟩ := (hφ hx).exists_inverse
  obtain ⟨c', hc', hxc'⟩ := (M.strataAtlas j).exists_mem_source (φ ⟨x, hx⟩)
  have h1 := hψ.hasLocalDegree (mem_topAtlas hc') hxc' (mem_topAtlas hc) (by rwa [hψx])
  have hread : MaximalAtlas.readIn c' c (c' (φ ⟨x, hx⟩)).1 ψ (c' (φ ⟨x, hx⟩)).2 =
      ((c ⟨x, hx⟩).2 : Fin j → ℝ) := by
    show ((c (ψ (c'.symm (c' (φ ⟨x, hx⟩))))).2 : Fin j → ℝ) = _
    rw [c'.left_inv hxc', hψx]
  rw [hψx] at h1
  refine ⟨(φ ⟨x, hx⟩).2, c', hc', hxc', g ∘ MaximalAtlas.readIn c' c (c' (φ ⟨x, hx⟩)).1 ψ, ?_, ?_⟩
  · have h2 := h1.comp (hread.symm ▸ hg)
    rwa [mul_comm σ, ← mul_assoc, mul_assoc _ _ (c ⟨x, hx⟩).1, Int.units_mul_self, mul_one,
      mul_comm] at h2
  · have hψc : Tendsto ψ (𝓝 (φ ⟨x, hx⟩)) (𝓝 ⟨x, hx⟩) := by
      simpa only [ContinuousAt, hψx] using hψ.continuousAt
    filter_upwards [hright, hψc.eventually hq, c'.open_source.mem_nhds hxc',
      (continuous_fst.continuousAt.comp (c'.continuousAt hxc')).preimage_mem_nhds
        ((isOpen_discrete {(c' (φ ⟨x, hx⟩)).1}).mem_nhds rfl)] with y h3 h4 h5 h6
    have h7 : ((c' (φ ⟨x, hx⟩)).1, (c' y).2) = c' y := Prod.ext h6.symm rfl
    show q' y = g (c (ψ (c'.symm ((c' (φ ⟨x, hx⟩)).1, (c' y).2)))).2
    rw [h7, c'.left_inv h5, ← h4, ← hq', h3]

/-- Smooth coordinates have the sign that they have as topological coordinates. -/
theorem HasCoordinates.sign_eq (h : M.HasCoordinates j σ q x) (h' : M.HasTopCoordinates j τ q x) :
    σ = τ := by
  obtain ⟨hx, c, hc, hxc, hq⟩ := h
  obtain ⟨_, c', hc', hxc', g, hg, hq'⟩ := h'
  have h1 := (MaximalAtlas.isIsoAt_id (M.topAtlas j) ⟨x, hx⟩).hasLocalDegree (mem_topAtlas hc')
    hxc' (mem_topAtlas hc) hxc
  have hι : Continuous fun w : Fin j → ℝ => (((c' ⟨x, hx⟩).1, ⟨w, trivial⟩) :
      SignedModel (fullSpace j)) := continuous_const.prodMk (continuous_id.subtype_mk _)
  have hc's : Tendsto c'.symm (𝓝 (c' ⟨x, hx⟩)) (𝓝 ⟨x, hx⟩) := by
    simpa only [ContinuousAt, c'.left_inv hxc'] using c'.symm.continuousAt (c'.map_source hxc')
  have h2 := h1.congr (g' := g) (by
    filter_upwards [hι.continuousAt.eventually (hc's.eventually (hq.and hq')),
      hι.continuousAt.preimage_mem_nhds (c'.open_target.mem_nhds (c'.map_source hxc'))]
      with w hw hw'
    show ((c (c'.symm ((c' ⟨x, hx⟩).1, ⟨w, trivial⟩))).2 : Fin j → ℝ) = g w
    rw [hw.1.2, hw.2, c'.right_inv hw'])
  have h3 := h2.unique hg
  rw [id, hq.self_of_nhds.1, mul_comm] at h3
  exact mul_right_cancel h3

end OrientedStratified.Stratification
