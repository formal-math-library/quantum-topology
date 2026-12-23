/-
Cells of a CW structure on a manifold have dimension at most the dimension of the manifold.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# A CW structure on a 3-manifold has no cells of dimension above three

The characteristic map of an `n`-cell is continuous and injective on the open unit ball of `ℝⁿ`.
Followed by a coordinate system around the image of the centre, it gives a continuous injective
map from a nonempty open subset of `ℝⁿ` to `ℝᵈ`, where `d` is the dimension of the manifold.
By invariance of dimension `n ≤ d`.  Neither finiteness of the complex nor the Hausdorff
property is needed.

## Main results

* `Topology.RelCWComplex.isEmpty_cell_of_forall_exists_injOn`: if every point of a relative
  CW complex has an open neighbourhood that injects continuously into `ℝᵈ`, there are no cells
  of dimension above `d`.
* `Topology.CWComplex.isEmpty_cell_of_lt_of_chartedSpace_halfSpace`: a CW structure on a
  manifold with boundary of dimension `d` has no cells of dimension above `d`.
* `Topology.CWComplex.isEmpty_cell_of_three_lt`: the case of a 3-manifold.
-/

open Set Metric Module

universe u

namespace Topology

variable {X : Type u} [TopologicalSpace X]

/-- **Cells have at most the local dimension.**  Let `C` be a CW complex relative to `D` in a
space `X`, and suppose that every point of `C` has an open neighbourhood in `X` with a
continuous injective map to `ℝᵈ`.  Then `C` has no cells of dimension above `d`: the
characteristic map of an `n`-cell followed by such a map is a continuous injective map from a
nonempty open subset of `ℝⁿ` to `ℝᵈ`, so `n ≤ d` by invariance of dimension. -/
theorem RelCWComplex.isEmpty_cell_of_forall_exists_injOn {C D : Set X} [RelCWComplex C D]
    {d : ℕ}
    (hX : ∀ x ∈ C, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ f : X → EuclideanSpace ℝ (Fin d), ContinuousOn f U ∧ InjOn f U)
    (n : ℕ) (hn : d < n) : IsEmpty (RelCWComplex.cell C n) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨U, hU, hxU, f, hf, hinj⟩ := hX (RelCWComplex.map n e 0)
    (RelCWComplex.openCell_subset_complex n e (RelCWComplex.map_zero_mem_openCell n e))
  -- the part of the open unit ball that is sent into `U`
  have hcont : ContinuousOn (RelCWComplex.map n e) (ball (0 : Fin n → ℝ) 1) :=
    (RelCWComplex.continuousOn n e).mono ball_subset_closedBall
  have hW : IsOpen (ball (0 : Fin n → ℝ) 1 ∩ RelCWComplex.map n e ⁻¹' U) :=
    hcont.isOpen_inter_preimage isOpen_ball hU
  have h0 : (0 : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 ∩ RelCWComplex.map n e ⁻¹' U :=
    ⟨mem_ball_self one_pos, hxU⟩
  have hmapinj : InjOn (RelCWComplex.map n e) (ball (0 : Fin n → ℝ) 1) := by
    rw [← RelCWComplex.source_eq n e]
    exact (RelCWComplex.map n e).injOn
  have hle := Brouwer.finrank_le_of_continuousOn_injOn hW ⟨0, h0⟩
    (f := fun v => f (RelCWComplex.map n e v))
    (hf.comp (hcont.mono inter_subset_left) fun v hv => hv.2)
    (fun v hv w hw hvw => hmapinj hv.1 hw.1 (hinj hv.2 hw.2 hvw))
  rw [finrank_fin_fun, finrank_euclideanSpace_fin] at hle
  omega

/-- **A CW structure on a manifold with boundary of dimension `d` has no cells of dimension
above `d`.**  The manifold is a space with charts in the closed half-space of `ℝᵈ`; no
smoothness, compactness or finiteness is needed. -/
theorem CWComplex.isEmpty_cell_of_lt_of_chartedSpace_halfSpace {d : ℕ} [NeZero d]
    [ChartedSpace (EuclideanHalfSpace d) X] [CWComplex (univ : Set X)] (n : ℕ) (hn : d < n) :
    IsEmpty (RelCWComplex.cell (univ : Set X) n) := by
  refine RelCWComplex.isEmpty_cell_of_forall_exists_injOn (C := (univ : Set X)) (d := d)
    (fun x _ => ?_) n hn
  refine ⟨(chartAt (EuclideanHalfSpace d) x).source, (chartAt (EuclideanHalfSpace d) x).open_source,
    mem_chart_source _ x, fun y => (chartAt (EuclideanHalfSpace d) x y).1, ?_, ?_⟩
  · exact continuous_subtype_val.comp_continuousOn (chartAt (EuclideanHalfSpace d) x).continuousOn
  · exact fun y hy z hz hyz => (chartAt (EuclideanHalfSpace d) x).injOn hy hz (Subtype.ext hyz)

/-- **A CW structure on a 3-manifold has no cells of dimension above three.** -/
theorem CWComplex.isEmpty_cell_of_three_lt {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [CWComplex (univ : Set M)] (n : ℕ) (hn : 3 < n) :
    IsEmpty (RelCWComplex.cell (univ : Set M) n) :=
  CWComplex.isEmpty_cell_of_lt_of_chartedSpace_halfSpace n hn

end Topology
