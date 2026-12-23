/-
Relatively simply connected sets and semilocally simply connected spaces.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Semilocally simply connected spaces

A set `U` of a topological space `X` is *relatively simply connected* when any two paths inside
`U` with the same end points are homotopic in `X` relative to the end points.  A space is
*semilocally simply connected* when every point has such a neighbourhood.  These are the
hypotheses under which coverings of `X` are classified by the fundamental group.

Main results:

* `SemilocallySimplyConnected.exists_isOpen_isPathConnected`: in a locally path-connected
  semilocally simply connected space, the open path-connected relatively simply connected sets
  form a basis.
* `ChartedSpace.semilocallySimplyConnected`: a space modelled on a real normed space (a
  topological manifold without boundary) is semilocally simply connected.
-/

open Topology Set unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- A set `U` of a topological space `X` is *relatively simply connected* when any two paths
that stay inside `U` and share their end points are homotopic in `X` relative to the end
points. -/
def IsRelSimplyConnected (U : Set X) : Prop :=
  ∀ ⦃x y : X⦄ (γ γ' : Path x y), (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) → γ.Homotopic γ'

/-- A subset of a relatively simply connected set is relatively simply connected. -/
theorem IsRelSimplyConnected.mono {U V : Set X} (hV : IsRelSimplyConnected V) (h : U ⊆ V) :
    IsRelSimplyConnected U :=
  fun _ _ γ γ' hγ hγ' => hV γ γ' (fun t => h (hγ t)) (fun t => h (hγ' t))

/-- A space is *semilocally simply connected* when every point has a neighbourhood in which
any two paths with the same end points are homotopic in the whole space. -/
def SemilocallySimplyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, IsRelSimplyConnected U

/-- In a locally path-connected, semilocally simply connected space every neighbourhood of a
point contains an open, path-connected, relatively simply connected neighbourhood of it. -/
theorem SemilocallySimplyConnected.exists_isOpen_isPathConnected [LocallyPathConnectedSpace X]
    (h : SemilocallySimplyConnected X) {x : X} {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsPathConnected U ∧ IsRelSimplyConnected U := by
  obtain ⟨W, hW, hWs⟩ := h x
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.mp (Filter.inter_mem hN hW)
  refine ⟨pathComponentIn O x, hO.pathComponentIn x, mem_pathComponentIn_self hxO,
    (pathComponentIn_subset).trans (hON.trans inter_subset_left),
    isPathConnected_pathComponentIn hxO,
    hWs.mono ((pathComponentIn_subset).trans (hON.trans inter_subset_right))⟩

/-- A space modelled on a real normed space, that is, a topological manifold without boundary,
is semilocally simply connected: in a chart, two paths inside the preimage of a ball are
homotopic by the straight-line homotopy. -/
theorem ChartedSpace.semilocallySimplyConnected (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :
    SemilocallySimplyConnected M := by
  intro x
  set φ := chartAt E x with hφ
  have hx : x ∈ φ.source := mem_chart_source E x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hx)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, ?_, ?_⟩
  · exact Filter.inter_mem (φ.open_source.mem_nhds hx)
      (φ.continuousAt hx (Metric.ball_mem_nhds _ hr))
  · intro a b γ γ' hγ hγ'
    have hc : Continuous fun t : I => φ (γ t) :=
      φ.continuousOn.comp_continuous γ.continuous fun t => (hγ t).1
    have hc' : Continuous fun t : I => φ (γ' t) :=
      φ.continuousOn.comp_continuous γ'.continuous fun t => (hγ' t).1
    have hmem : ∀ p : I × I,
        (1 - (p.1 : ℝ)) • φ (γ p.2) + (p.1 : ℝ) • φ (γ' p.2) ∈ Metric.ball (φ x) r := fun p =>
      convex_ball (φ x) r (hγ p.2).2 (hγ' p.2).2 (by unit_interval) (by unit_interval) (by ring)
    refine ⟨{ toFun := fun p => φ.symm ((1 - (p.1 : ℝ)) • φ (γ p.2) + (p.1 : ℝ) • φ (γ' p.2))
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · refine φ.continuousOn_symm.comp_continuous ?_ fun p => hball (hmem p)
      have h₁ : Continuous fun p : I × I => φ (γ p.2) := hc.comp continuous_snd
      have h₂ : Continuous fun p : I × I => φ (γ' p.2) := hc'.comp continuous_snd
      have h₀ : Continuous fun p : I × I => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h₀).smul h₁).add (h₀.smul h₂)
    · intro t
      simp [φ.left_inv (hγ t).1]
    · intro t
      simp [φ.left_inv (hγ' t).1]
    · rintro s t (rfl | rfl)
      · have := φ.left_inv (hγ 0).1
        simp only [Path.source] at this
        simp [← add_smul, this]
      · have := φ.left_inv (hγ 1).1
        simp only [Path.target] at this
        simp [← add_smul, this]
