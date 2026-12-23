/-
Plane curves as Lagrangian branes, and the constant pin structures of families of them.
-/
import Canon.Geometry.Manifold.Symplectic.LagrangianBrane
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Background
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Interval

/-!
# Families of branes in the cotangent bundle of the line

## Main definitions

* `ComplementaryLemmas.LineBrane.lagrangianBrane`: a closed plane curve that moves to the right, as a
  brane.
* `ComplementaryLemmas.LineBrane.intervalBrane`: the graph of the differential of `log |x (1 - x)|` over
  the interval from `0` to `1`.
* `ComplementaryLemmas.LineBrane.pinFamily`: the constant family of pin structures.
-/

open Function Manifold MicrolocalSheaf Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.LineBrane

/-- A closed embedded plane curve that moves to the right is a Lagrangian brane. -/
def lagrangianBrane {c : ℝ → ℝ × ℝ} {a b : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (he : Topology.IsClosedEmbedding c) (ha : Continuous a) (hb : Continuous b) (h : ∀ u, 0 < a u)
    (hd : ∀ u, HasDerivAt c (a u, b u) u) :
    LagrangianBrane background 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) where
  toFun := curve c
  isLagrangianEmbedding := isLagrangianEmbedding_curve hc (fun u h0 => (h u).ne'
    (congrArg Prod.fst ((hd u).deriv.symm.trans h0))) he.isEmbedding
  isClosed_range := isClosed_range_curve he.isClosed_range
  brane := braneStructureOfPos ha hb h hd

/-- The graph of the differential of `log |x (1 - x)|` over the interval from `0` to `1`. -/
def intervalBrane : LagrangianBrane background 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1)) :=
  lagrangianBrane contDiff_intervalCurve ⟨isEmbedding_intervalCurve, isClosed_range_intervalCurve⟩
    (continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid))
    (continuous_const.mul Real.continuous_cosh) deriv_sigmoid_pos hasDerivAt_intervalCurve

/-- The constant family of pin structures of maps of a Euclidean space. -/
def pinFamily {n : ℕ} {M : Type*} [TopologicalSpace M] (i : ℝ → EuclideanSpace ℝ (Fin n) → M) :
    RelativePinFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) one i where
  U _ := univ
  isOpen_U _ := isOpen_univ
  mem_U _ := mem_univ _
  chart a := achart _ a.2
  U_subset _ := by simp [one, chartAt_self_eq]
  frame _ _ := 1
  continuousOn_frame _ := continuousOn_const
  transition _ _ _ := 1
  continuousOn_transition _ _ := @continuousOn_const _ _ (_) (_) _ _
  twistedAd a b y _ _ := (pin (i 0)).twistedAd a.2 b.2 y.2 (mem_univ _) (mem_univ _)
  twisted_cocycle _ _ _ _ _ _ _ := by
    simp [one]

/-- The members of the constant family are the trivial pin structures. -/
theorem restrict_pinFamily {n : ℕ} {M : Type*} [TopologicalSpace M]
    (i : ℝ → EuclideanSpace ℝ (Fin n) → M) (t : ℝ) : (pinFamily i).restrict t = pin (i t) :=
  rfl

end ComplementaryLemmas.LineBrane
