/-
The strata of the largest functions on a manifold with its orientation reversed.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Basic
import Canon.Lemmas.OrientedStratified.ManifoldAtlas

/-!
# Strata of the largest functions under reversal of the orientation

If the orientation of a manifold is reversed, so are those of the strata of the largest functions.

## Main definition and results

* `MaximalAtlas.rev`: an oriented smooth manifold with its orientation reversed.
* `MaximalAtlas.rev_ofOrientation`: this is the reversal of orientations in the sense of Mathlib.
* `OrientedStratified.isOrientedIsoAt_rev_ofLargest`: the strata of the largest functions.
-/

open Set Filter Topology SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u v

namespace MaximalAtlas

open OrientedStratified Stratification

variable {n : ℕ}

/-- The orientation of a smooth manifold reversed. -/
def rev {M : Type*} [TopologicalSpace M] (a : MaximalAtlas (smoothGroupoid (fullSpace n)) M) :
    MaximalAtlas (smoothGroupoid (fullSpace n)) M :=
  a.push (mulSign (-1)).toOpenPartialHomeomorph rfl rev_mem_smoothGroupoid

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

theorem signedEuclidean_neg (n : ℕ) (σ : ℤˣ) : signedEuclidean n (-σ) = -signedEuclidean n σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [signedEuclidean, Manifold.Orientation.neg_neg]

theorem rev_ofOrientation (o : Manifold.Orientation (𝓡 n) M) :
    (ofOrientation o).rev = ofOrientation (-o) := by
  refine ext_of_isIsoAt fun x => ?_
  obtain ⟨c, hc, hx⟩ := exists_mem_manifoldCharts o x
  have h1 : c ≫ₕ (mulSign (-1)).toOpenPartialHomeomorph ∈ (ofOrientation (-o)).charts := by
    refine subset_generate _ _ fun y hy => ⟨(hc y hy.1).1, ?_⟩
    have h2 := (hc y hy.1).2.neg_neg
    rw [← signedEuclidean_neg] at h2
    show (-o).PreservesAt (signedEuclidean n (-1 * (c y).1)) _ y
    rwa [neg_one_mul]
  exact ⟨_, trans_mem_push _ _ rfl rev_mem_smoothGroupoid (subset_generate _ _ hc), _, h1,
    ⟨hx, trivial⟩, fun _ hy => hy, fun _ _ => rfl⟩

end MaximalAtlas

namespace OrientedStratified

open Stratification

variable {n j : ℕ} {M : Type u} [TopologicalSpace M] {V : Type v} [Fintype V] {l : M → V → ℝ}
  {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}

theorem IsTransverseAt.rev {x : M} (h : IsTransverseAt a l x) : IsTransverseAt a.rev l x :=
  let ⟨hV, _, hc, hx, h⟩ := h
  ⟨hV, _, MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid hc, ⟨hx, trivial⟩, h⟩

variable [LinearOrder V] [T2Space M] [SecondCountableTopology M] {s : ℤˣ}

theorem isOrientedIsoAt_rev_ofLargest (h : ∀ x, IsTransverseAt a l x) (x : M) :
    (ofLargest s a l h).rev.IsOrientedIsoAt (ofLargest s a.rev l fun x => (h x).rev) id x := by
  have hl x := (h x).card_largest_le
  refine ⟨?_, .of_forall fun _ _ => Iff.rfl, fun j hx => ?_⟩
  · obtain ⟨c, hc, hxc⟩ := a.exists_mem_source x
    exact ⟨_, MaximalAtlas.trans_mem_push _ _ rfl rev_mem_degreeGroupoid (a.subset_topological hc),
      _, a.rev.subset_topological (MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid hc),
      ⟨hxc, trivial⟩, fun _ hy => hy, fun _ _ => rfl⟩
  · obtain ⟨c, ⟨hc, hca⟩, hxc⟩ := (isSlice s h j).exists_mem_source x hx
    let c' := c ≫ₕ (mulSign (-1)).toOpenPartialHomeomorph
    have hc' : c' ∈ a.rev.charts := MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid hc
    have hca' : IsAdapted s l j c' :=
      let ⟨hj, e, μ, he, h⟩ := hca
      ⟨hj, e, μ, he, fun y hy => h y hy.1⟩
    let d := MaximalAtlas.sliceChart hca.1 (hca.isSliceChart hl) ⟨x, hx⟩
    let d' := MaximalAtlas.sliceChart hca'.1 (hca'.isSliceChart hl) ⟨x, hx⟩
    have hd : d ∈ (MaximalAtlas.slice (isSlice s h j)).charts :=
      MaximalAtlas.subset_generate _ _ ⟨c, ⟨hc, hca⟩, fun _ hy => hy, fun _ _ => rfl⟩
    have hd' : d' ∈ (MaximalAtlas.slice (isSlice s (fun x => (h x).rev) j)).charts :=
      MaximalAtlas.subset_generate _ _ ⟨c', ⟨hc', hca'⟩, fun _ hy => hy, fun _ _ => rfl⟩
    exact ⟨id, .of_forall fun _ => rfl, _, MaximalAtlas.trans_mem_push _ _ rfl
      rev_mem_smoothGroupoid hd, d', hd', ⟨hxc, trivial⟩, fun _ hy => hy, fun _ _ => rfl⟩

end OrientedStratified

end
