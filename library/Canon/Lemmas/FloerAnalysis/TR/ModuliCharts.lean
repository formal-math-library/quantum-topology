/-
Charts of moduli spaces from regular zeros of maps of Banach spaces.
-/
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Charts from regular zeros

Near a regular zero of a map of Banach spaces whose derivative has an `n`-dimensional kernel the
zero set is homeomorphic to an open subset of `ℝ^n`, and a space with such charts about each of
its points is a charted space over `ℝ^n`.

## Main results

* `FloerAnalysis.exists_zeroSet_chart`: the chart of a zero set.
* `FloerAnalysis.exists_chart_of_zeroSet`: the chart transported to a space that is locally
  homeomorphic to the zero set.
* `FloerAnalysis.nonempty_chartedSpace`: the charted space from the charts.
-/

open Set Topology
open scoped ContDiff

namespace FloerAnalysis

/-- A space with a chart in `E` about each of its points is a charted space over `E`. -/
theorem nonempty_chartedSpace {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, x ∈ e.source) :
    Nonempty (ChartedSpace E M) :=
  ⟨{ atlas := range fun x => (h x).choose
     chartAt := fun x => (h x).choose
     mem_chart_source := fun x => (h x).choose_spec
     chart_mem_atlas := fun x => mem_range_self x }⟩

/-- An open set that is homeomorphic to an open subset of `E` gives a chart in `E`. -/
theorem exists_chart_of_homeomorph {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    {V : Set M} (hV : IsOpen V) {O : Set E} (hO : IsOpen O) (h : V ≃ₜ O) {x : M} (hx : x ∈ V) :
    ∃ e : OpenPartialHomeomorph M E, x ∈ e.source ∧ e.source ⊆ V := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have hf : IsOpenEmbedding fun v : V => (h v : E) :=
    hO.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
  refine ⟨((⟨V, hV⟩ : TopologicalSpace.Opens M).openPartialHomeomorphSubtypeCoe this).symm.trans
    (hf.toOpenPartialHomeomorph _), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by simpa using hx, by simp⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact fun y hy => by simpa using hy.1

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **Chart of a zero set.**  At a zero at which the derivative is onto with an `n`-dimensional
kernel the zero set has a chart in `ℝ^n`. -/
theorem exists_zeroSet_chart {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set W} (hU : IsOpen U)
    {F : W → L} (hF : ContDiffOn ℝ r F U) (z₀ : {z // z ∈ U ∧ F z = 0})
    (hsurj : Function.Surjective (fderiv ℝ F z₀.1))
    [FiniteDimensional ℝ (fderiv ℝ F z₀.1).ker] {n : ℕ}
    (hn : Module.finrank ℝ (fderiv ℝ F z₀.1).ker = n) :
    ∃ e : OpenPartialHomeomorph {z // z ∈ U ∧ F z = 0} (EuclideanSpace ℝ (Fin n)),
      z₀ ∈ e.source := by
  obtain ⟨Φ, hz₀, hsub, -, -, hfst, -, -⟩ := exists_straightening hr hU hF z₀.2.1
    (LinearMap.range_eq_top.2 hsurj) (Submodule.ClosedComplemented.of_finiteDimensional _)
  let K := (fderiv ℝ F z₀.1).ker
  let L' : K ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin]; exact hn)
  let O : Set (EuclideanSpace ℝ (Fin n)) := {v | ((0 : L), L'.symm v) ∈ Φ.target}
  have hO : IsOpen O := Φ.open_target.preimage (by fun_prop)
  have hΦ : ∀ z : {z // z ∈ U ∧ F z = 0}, z.1 ∈ Φ.source → Φ z.1 = (0, (Φ z.1).2) := fun z hz =>
    Prod.ext ((hfst _ hz).trans z.2.2) rfl
  have hmem : ∀ v ∈ O, Φ.symm (0, L'.symm v) ∈ U ∧ F (Φ.symm (0, L'.symm v)) = 0 := fun v hv =>
    ⟨hsub (Φ.map_target hv), by rw [← hfst _ (Φ.map_target hv), Φ.right_inv hv]⟩
  let V : Set {z // z ∈ U ∧ F z = 0} := {z | z.1 ∈ Φ.source}
  have hto : ∀ z : V, L' (Φ z.1.1).2 ∈ O := fun z => by
    change ((0 : L), L'.symm (L' (Φ z.1.1).2)) ∈ Φ.target
    rw [L'.symm_apply_apply, ← hΦ z.1 z.2]
    exact Φ.map_source z.2
  let inv : O → V := fun v =>
    ⟨⟨Φ.symm (0, L'.symm v.1), hmem v.1 v.2⟩, Φ.map_target v.2⟩
  let h : V ≃ₜ O :=
    { toFun := fun z => ⟨L' (Φ z.1.1).2, hto z⟩
      invFun := inv
      left_inv := fun z => Subtype.ext (Subtype.ext (by
        change Φ.symm (0, L'.symm (L' (Φ z.1.1).2)) = z.1.1
        rw [L'.symm_apply_apply, ← hΦ z.1 z.2, Φ.left_inv z.2]))
      right_inv := fun v => Subtype.ext (by
        change L' (Φ (Φ.symm (0, L'.symm v.1))).2 = v.1
        rw [Φ.right_inv v.2, L'.apply_symm_apply])
      continuous_toFun := ((L'.continuous.comp continuous_snd).comp
        (Φ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun z => z.2)).subtype_mk hto
      continuous_invFun := ((Φ.continuousOn_symm.comp_continuous
        (continuous_const.prodMk (L'.symm.continuous.comp continuous_subtype_val))
          fun v => v.2).subtype_mk fun v => hmem v.1 v.2).subtype_mk fun v => (inv v).2 }
  obtain ⟨e, he, -⟩ :=
    exists_chart_of_homeomorph (Φ.open_source.preimage continuous_subtype_val) hO h
      (show z₀ ∈ V from hz₀)
  exact ⟨e, he⟩

/-- A space that near `u` is homeomorphic to the zero set near a regular zero with an
`n`-dimensional kernel has a chart in `ℝ^n` about `u`. -/
theorem exists_chart_of_zeroSet {M : Type*} [TopologicalSpace M] {r : WithTop ℕ∞} (hr : r ≠ 0)
    {U : Set W} (hU : IsOpen U) {F : W → L} (hF : ContDiffOn ℝ r F U)
    (θ : OpenPartialHomeomorph M {z // z ∈ U ∧ F z = 0}) {u : M} (hu : u ∈ θ.source)
    (hsurj : Function.Surjective (fderiv ℝ F (θ u).1))
    [FiniteDimensional ℝ (fderiv ℝ F (θ u).1).ker] {n : ℕ}
    (hn : Module.finrank ℝ (fderiv ℝ F (θ u).1).ker = n) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  obtain ⟨e, he⟩ := exists_zeroSet_chart hr hU hF (θ u) hsurj hn
  exact ⟨θ.trans e, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hu, he⟩⟩

end FloerAnalysis
