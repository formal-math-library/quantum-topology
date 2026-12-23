/-
The metric completion of a hyperbolic manifold of any dimension.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Hyperbolic.SegmentPath
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Connected.Clopen

/-!
# The metric completion of a hyperbolic manifold

A hyperbolic manifold `M` of dimension `d`, given by a hyperbolic structure `S`, is a metric
space: the distance of two points is the infimum of the lengths of the paths that join them.
The length of a path that lies in the domain of one chart is the hyperbolic length of its image
under the chart, and a path is cut into finitely many pieces of this kind. This file defines
this distance and the completion of `M` for it.

## Main definitions

* `Hyperbolic.ManifoldStructure.chartEDist S x y`: the infimum of the lengths of the paths from
  `x` to `y` that lie in the domain of one chart.
* `Hyperbolic.ManifoldStructure.pathEDist S x y`: the distance of `x` and `y` in the hyperbolic
  manifold.
* `Hyperbolic.ManifoldStructure.Metrized S`: the space `M` with this distance.
* `Hyperbolic.ManifoldStructure.MetricCompletion S`: the metric completion of the hyperbolic
  manifold.
* `Hyperbolic.ManifoldStructure.MetricCompletion.of S`: the canonical map from `M` to its
  metric completion.
-/

open Set
open scoped ENNReal

noncomputable section

namespace Hyperbolic

namespace ManifoldStructure

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The infimum of the lengths of the paths from `x` to `y` in the hyperbolic manifold `M` that
lie in the domain of one chart `φ` of its structure `S`. The length of such a path `γ` is the
hyperbolic length of its image under the chart: the total variation of `φ ∘ γ` for the distance
of hyperbolic space. The value is `∞` when no path from `x` to `y` lies in the domain of a
chart. -/
def chartEDist (S : ManifoldStructure d M) (x y : M) : ℝ≥0∞ :=
  ⨅ (φ : OpenPartialHomeomorph M (Space d)) (_ : φ ∈ S.atlas) (γ : Path x y)
    (_ : range γ ⊆ φ.source), eVariationOn (fun t => φ (γ t)) univ

/-- The distance of the points `x` and `y` of the hyperbolic manifold `M` with structure `S`:
the infimum of the lengths of the paths from `x` to `y`. A path is given in finitely many
pieces, each in the domain of a chart: the distance is the infimum, over all finite chains of
points `x = x₀, x₁, …, xₖ = y` of `M`, of the sum of the numbers `S.chartEDist xᵢ₋₁ xᵢ`, each
the infimum of the hyperbolic lengths of the paths from `xᵢ₋₁` to `xᵢ` in the domain of one
chart. The value is `∞` when no path joins `x` to `y`.

See more: thurston-gt3m-notes p.51 ; entries p.9955
Convention: lengths are total variations in charts, a path being cut into finitely many pieces that each lie in the domain of one chart; the value is `∞` when no path joins the two points. -/
def pathEDist (S : ManifoldStructure d M) (x y : M) : ℝ≥0∞ :=
  ⨅ l : List M, ((x :: l).zipWith S.chartEDist (l ++ [y])).sum

theorem chartEDist_self (S : ManifoldStructure d M) (x : M) : S.chartEDist x x = 0 := by
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_atlas x
  refine le_antisymm (iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le (Path.refl x)
    (iInf_le_of_le ?_ ?_)))) bot_le
  · rintro _ ⟨t, rfl⟩
    exact hx
  · refine le_of_eq (eVariationOn.constant_on ?_)
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl

theorem chartEDist_comm (S : ManifoldStructure d M) (x y : M) :
    S.chartEDist x y = S.chartEDist y x := by
  have key : ∀ x y : M, S.chartEDist y x ≤ S.chartEDist x y := fun x y =>
    le_iInf fun φ => le_iInf fun hφ => le_iInf fun γ => le_iInf fun hγ =>
      iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le γ.symm (iInf_le_of_le
        (by
          rintro _ ⟨t, rfl⟩
          exact hγ ⟨unitInterval.symm t, rfl⟩)
        (by
          have h := eVariationOn.comp_eq_of_antitoneOn (fun t => φ (γ t)) (t := univ)
            unitInterval.symm fun a _ b _ hab => unitInterval.symm_le_symm.2 hab
          rw [image_univ, unitInterval.symm_bijective.surjective.range_eq] at h
          exact le_of_eq h))))
  exact le_antisymm (key y x) (key x y)

theorem pathEDist_self (S : ManifoldStructure d M) (x : M) : S.pathEDist x x = 0 :=
  le_antisymm ((iInf_le _ []).trans_eq (by simp [chartEDist_self])) bot_le

theorem pathEDist_comm (S : ManifoldStructure d M) (x y : M) :
    S.pathEDist x y = S.pathEDist y x := by
  refine List.reverse_surjective.iInf_congr _ fun l => ?_
  rw [← List.sum_reverse, List.reverse_zipWith, List.reverse_append, List.reverse_reverse,
    List.reverse_singleton, List.singleton_append, List.reverse_cons, List.reverse_reverse,
    List.zipWith_comm_of_comm (chartEDist_comm S)]
  simp only [List.length, List.length_append]

theorem pathEDist_triangle (S : ManifoldStructure d M) (x y z : M) :
    S.pathEDist x z ≤ S.pathEDist x y + S.pathEDist y z := by
  unfold pathEDist
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun lyz => le_iInf fun lxy => ?_
  calc ⨅ l, ((x :: l).zipWith S.chartEDist (l ++ [z])).sum
      ≤ ((x :: (lxy ++ y :: lyz)).zipWith S.chartEDist ((lxy ++ y :: lyz) ++ [z])).sum :=
        iInf_le _ (lxy ++ y :: lyz)
    _ = ((x :: lxy).zipWith S.chartEDist (lxy ++ [y])).sum +
          ((y :: lyz).zipWith S.chartEDist (lyz ++ [z])).sum := by
        rw [← List.sum_append, ← List.zipWith_append, List.cons_append,
          ← @List.singleton_append _ y, List.append_assoc, List.append_assoc,
          List.append_assoc]
        rw [List.length_cons, List.length_append, List.length_singleton]

theorem pathEDist_le_chartEDist (S : ManifoldStructure d M) (x y : M) :
    S.pathEDist x y ≤ S.chartEDist x y :=
  (iInf_le _ []).trans_eq (by simp)

/-- In a connected hyperbolic manifold the distance of two points is finite. -/
theorem pathEDist_ne_top [ConnectedSpace M] (S : ManifoldStructure d M) (x y : M) :
    S.pathEDist x y ≠ ⊤ := by
  -- near each point the distance from the point is finite
  have hloc : ∀ q : M, ∃ W ∈ nhds q, ∀ q' ∈ W, S.pathEDist q q' < ⊤ := by
    intro q
    obtain ⟨φ, hφ, hq⟩ := S.exists_mem_atlas q
    obtain ⟨V, hVo, hqV, hVsub, hV⟩ :=
      Space.exists_isOpen_forall_exists_path φ.open_target (φ.map_source hq)
    refine ⟨φ.source ∩ φ ⁻¹' V, Filter.inter_mem (φ.open_source.mem_nhds hq)
      ((φ.continuousAt hq).preimage_mem_nhds (hVo.mem_nhds hqV)), fun q' hq' => ?_⟩
    obtain ⟨c, hcV, hc⟩ := hV (φ q') hq'.2
    have hmem : ∀ t, c t ∈ φ.target := fun t => hVsub (hcV ⟨t, rfl⟩)
    let γ : Path q q' :=
      { toFun := fun t => φ.symm (c t)
        continuous_toFun := φ.continuousOn_symm.comp_continuous c.continuous hmem
        source' := by rw [c.source, φ.left_inv hq]
        target' := by rw [c.target, φ.left_inv hq'.1] }
    have hγ : range γ ⊆ φ.source := by
      rintro _ ⟨t, rfl⟩
      exact φ.map_target (hmem t)
    have hφγ : (fun t => φ (γ t)) = c := funext fun t => φ.right_inv (hmem t)
    refine lt_of_le_of_lt ((pathEDist_le_chartEDist S q q').trans
      (iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le γ (iInf_le_of_le hγ le_rfl))))) ?_
    rw [hφγ]
    exact lt_top_iff_ne_top.2 hc
  have hopen : IsOpen {q | S.pathEDist x q < ⊤} := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨W, hW, hWq⟩ := hloc q
    exact Filter.mem_of_superset hW fun q' hq' =>
      lt_of_le_of_lt (pathEDist_triangle S x q q') (ENNReal.add_lt_top.2 ⟨hq, hWq q' hq'⟩)
  have hclosed : IsClosed {q | S.pathEDist x q < ⊤} := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain ⟨W, hW, hWq⟩ := hloc q
    refine Filter.mem_of_superset hW fun q' hq' hq'' => hq ?_
    refine lt_of_le_of_lt (pathEDist_triangle S x q' q) (ENNReal.add_lt_top.2 ⟨hq'', ?_⟩)
    rw [pathEDist_comm]
    exact hWq q' hq'
  have huniv : {q | S.pathEDist x q < ⊤} = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, by
      change S.pathEDist x x < ⊤
      rw [pathEDist_self]
      exact ENNReal.zero_lt_top⟩
  exact (huniv ▸ mem_univ y : y ∈ {q | S.pathEDist x q < ⊤}).ne

/-- The hyperbolic manifold `M` with structure `S`, as a space of its own that carries the
distance of `S`. -/
def Metrized (_S : ManifoldStructure d M) : Type _ := M

/-- The distance of the hyperbolic manifold: the distance of two points is `S.pathEDist`, the
infimum of the lengths of the paths that join them; it is `∞` when no path joins them. -/
instance instPseudoEMetricSpace (S : ManifoldStructure d M) : PseudoEMetricSpace S.Metrized where
  edist := fun x y : M => S.pathEDist x y
  edist_self := fun x : M => pathEDist_self S x
  edist_comm := fun x y : M => pathEDist_comm S x y
  edist_triangle := fun x y z : M => pathEDist_triangle S x y z

/-- A connected hyperbolic manifold is a metric space for the distance `S.pathEDist`, which is
then finite. -/
instance instPseudoMetricSpace [ConnectedSpace M] (S : ManifoldStructure d M) :
    PseudoMetricSpace S.Metrized :=
  PseudoEMetricSpace.toPseudoMetricSpace fun x y : M => pathEDist_ne_top S x y

/-- The *metric completion* `M̄` of the hyperbolic manifold `M` with structure `S`: the
completion of `M` regarded as a metric space with the distance of its hyperbolic structure, for
which the distance of two points is the infimum of the lengths of the paths that join them. It
is the completion `UniformSpace.Completion` of this metric space, the space of classes of its
Cauchy filters, with the distance that extends the distance of `M`: a complete metric space in
which `M`, by the canonical map, sits isometrically as a dense subset. It need not be a
manifold.

See more: thurston-gt3m-notes p.51
Convention: the value is the space of the completion, with the distance Mathlib gives the completion of a metric space; lengths are total variations in charts, limits are classes of Cauchy filters; if `M` is not connected, points joined by no path are at distance `∞` and the uniform structure is completed. -/
abbrev MetricCompletion (S : ManifoldStructure d M) : Type _ :=
  UniformSpace.Completion S.Metrized

/-- The canonical map from a hyperbolic manifold to its metric completion. -/
def MetricCompletion.of (S : ManifoldStructure d M) (x : M) : S.MetricCompletion :=
  (↑(show S.Metrized from x) : UniformSpace.Completion S.Metrized)

end ManifoldStructure

end Hyperbolic
