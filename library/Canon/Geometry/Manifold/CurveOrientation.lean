import Canon.Geometry.Manifold.CurveParam
import Canon.Lemmas.Geometry.Manifold.CurveParam.Basic

/-!
# Orientations of a curve in a manifold

An orientation of a smooth curve `C` lying in a manifold is recorded as in the definition of an
oriented manifold by an atlas: as the maximal family of local parametrisations of `C` any two of
which run in the same direction wherever they meet. Reversing every parametrisation gives the
opposite orientation.

## Main definitions

* `Manifold.CurveOrientation`: an orientation of a subset of a manifold, which is a smooth curve
  without ends as soon as it has an orientation.
* `Manifold.CurveOrientation.reverse`: the opposite orientation.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

/-- An orientation of the subset `C` of the manifold `M`, meant for a smooth curve without ends
such as an edge or a loop of a graph in `M`: a set `charts` of maps of the real line into `M`,
the parametrisations in the direction of the orientation, such that

* every chart is a local parametrisation of `C`, a smooth embedded arc on the open interval from
  `-1` to `1` whose image is a relatively open subset of `C`;
* every point of `C` is the value at `0` of some chart;
* any two charts run in the same direction wherever they meet;
* every local parametrisation of `C` which runs in the same direction as each chart wherever it
  meets it is itself a chart.

See more: sikora-westbury-confluence p.8
Convention: an orientation is recorded as the maximal atlas of the local parametrisations which run in its direction, each a map of the real line that is read on the open interval from `-1` to `1` only; two parametrisations run in the same direction at a common point when their velocities there are positive multiples of one another. A subset which is not a smooth curve without ends has no orientation, except the empty subset, which has one. -/
structure CurveOrientation (C : Set M) where
  /-- The local parametrisations which run in the direction of the orientation. -/
  charts : Set (ℝ → M)
  /-- Every chart is a local parametrisation of the curve. -/
  isLocalParam : ∀ γ ∈ charts, IsLocalParam I C γ
  /-- Every point of the curve is the centre of a chart. -/
  exists_mem : ∀ x ∈ C, ∃ γ ∈ charts, γ 0 = x
  /-- Any two charts run in the same direction wherever they meet. -/
  isCodirectedAt : ∀ γ ∈ charts, ∀ γ' ∈ charts, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
    γ s = γ' t → IsCodirectedAt I γ γ' s t
  /-- A local parametrisation which runs in the same direction as every chart wherever it meets
  it is a chart. -/
  mem_charts : ∀ γ, IsLocalParam I C γ → (∀ γ' ∈ charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
    ∀ t ∈ Ioo (-1 : ℝ) 1, γ s = γ' t → IsCodirectedAt I γ γ' s t) → γ ∈ charts

namespace CurveOrientation

variable {I} {C : Set M}

/-- The opposite of the orientation `o` of the curve `C`: its charts are the maps `γ` whose
reverse `t ↦ γ (-t)` is a chart of `o`. -/
def reverse (o : CurveOrientation I C) : CurveOrientation I C where
  charts := {γ | (fun t => γ (-t)) ∈ o.charts}
  isLocalParam γ hγ := by
    have h := (o.isLocalParam _ hγ).comp_neg
    simp only [neg_neg] at h
    exact h
  exists_mem x hx := by
    obtain ⟨γ, hγ, h0⟩ := o.exists_mem x hx
    refine ⟨fun t => γ (-t), ?_, by simpa using h0⟩
    change (fun t => γ (- -t)) ∈ o.charts
    simp only [neg_neg]
    exact hγ
  isCodirectedAt γ hγ γ' hγ' s hs t ht hst := by
    have hs' : -s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := o.isCodirectedAt _ hγ _ hγ' (-s) hs' (-t) ht' (by simpa using hst)
    have h2 := h.comp_neg (s := s) (t := t)
      ((o.isLocalParam _ hγ).mdifferentiableAt (by simpa using hs'))
      ((o.isLocalParam _ hγ').mdifferentiableAt (by simpa using ht'))
    simp only [neg_neg] at h2
    exact h2
  mem_charts γ hγ h := by
    refine o.mem_charts _ hγ.comp_neg fun γ' hγ' s hs t ht hst => ?_
    have hs' : -s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmem : (fun t => (fun u => γ' (-u)) (-t)) ∈ o.charts := by
      simp only [neg_neg]
      exact hγ'
    have h1 := h (fun u => γ' (-u)) hmem (-s) hs' (-t) ht' (by simpa using hst)
    have h2 := h1.comp_neg (s := s) (t := t) (hγ.mdifferentiableAt hs')
      ((o.isLocalParam _ hγ').comp_neg.mdifferentiableAt ht')
    simp only [neg_neg] at h2
    exact h2

end CurveOrientation

end Manifold
