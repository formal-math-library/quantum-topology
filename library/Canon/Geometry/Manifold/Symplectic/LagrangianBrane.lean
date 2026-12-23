/-
Lagrangian branes in a cotangent bundle and relative pin structures on families of submanifolds.
-/
import Canon.Geometry.Manifold.CotangentBundle.BraneBackground
import Canon.Geometry.Manifold.Symplectic.Tame

/-!
# Lagrangian branes

## Main definitions

* `ComplementaryLemmas.LagrangianBrane b IL L`: the closed Lagrangian submanifolds of `T*M` that are images
  of the manifold `L`, with a brane structure.
* `ComplementaryLemmas.RelativePinFamily IL w i`: relative pin structures on a continuous family of
  submanifolds `i t`, and `ComplementaryLemmas.RelativePinFamily.restrict`, those of its members.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

section Brane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (b : BraneBackground I M n) {HL : Type*} [TopologicalSpace HL]
  (IL : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HL) (L : Type*) [TopologicalSpace L]
  [ChartedSpace HL L] [IsManifold IL ∞ L]

/-- A Lagrangian brane in the cotangent bundle `T*M`: a closed Lagrangian submanifold, the image of
an embedding of a manifold `L`, with a brane structure. A brane structure is a grading for the
canonical trivialization `η²` of the bicanonical bundle and a pin structure relative to the
background class `π*(w₂(M))`. The source also asks that the closure of the Lagrangian in the
compactification of `T*M` belongs to a fixed analytic-geometric category.

See more: nadler-zaslow-constructible-fukaya p.33
See more: nadler-zaslow-constructible-fukaya p.25
Convention: no analytic-geometric category is fixed, so the behaviour at infinity is free; the Lagrangian is closed, as p.25 says; exactness, flat bundles and perturbations belong to the objects of the Fukaya category, not to a brane. -/
structure LagrangianBrane [FiniteDimensional ℝ E] where
  /-- The embedding `L → T*M`. -/
  toFun : L → CotangentBundle I M
  /-- The image is a Lagrangian submanifold for the canonical symplectic form. -/
  isLagrangianEmbedding : (cotangentSymplecticForm I M).IsLagrangianEmbedding IL toFun
  /-- The Lagrangian is a closed subset of `T*M`. -/
  isClosed_range : IsClosed (range toFun)
  /-- The grading and the relative pin structure. -/
  brane : BraneStructure IL (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) b.η b.cocycle toFun

end Brane

section Pin

attribute [local instance]
  Manifold.instTopologicalSpaceCliffordAlgebraRealForallFinWeightedSumSquaresOfNat_canon

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) {L : Type*} [TopologicalSpace L]
  [ChartedSpace H L] [IsManifold I 1 L] {M : Type*} [TopologicalSpace M] {T : Type*}
  [TopologicalSpace T]

/-- A relative pin structure on a continuous family of submanifolds `i t : L → M`, where `t` runs
over a space `T`: a pin structure on the tangent spaces of all members that is twisted by the
pull-back of the cocycle `w` to `T × L`. For a space `T` with one point this is a relative pin
structure on one submanifold (`Manifold.RelativePinStructure`).

See more: nadler-zaslow-constructible-fukaya p.32
See more: nadler-zaslow-constructible-fukaya p.36
Convention: the source has one submanifold; this is the case of a point `T`. Families of branes are those of p.36, with the line for `T`. -/
structure RelativePinFamily (w : CechTwoCocycle M) (i : T → L → M) where
  /-- The open sets of a cover of `T × L`. -/
  U : T × L → Set (T × L)
  isOpen_U : ∀ a, IsOpen (U a)
  mem_U : ∀ a, a ∈ U a
  /-- The charts of `L` over these sets. -/
  chart : T × L → atlas H L
  U_subset : ∀ a, ∀ q ∈ U a, i q.1 q.2 ∈ w.V (i a.1 a.2) ∧ q.2 ∈ (chart a).1.source
  /-- The frames, in the charts. -/
  frame : T × L → T × L → (Matrix (Fin n) (Fin n) ℝ)ˣ
  continuousOn_frame : ∀ a, ContinuousOn (frame a) (U a)
  /-- The lifts to the pin group of the changes of frame. -/
  transition : T × L → T × L → T × L → Lorentz.pinPlusGroup n
  continuousOn_transition : ∀ a b, ContinuousOn (transition a b) (U a ∩ U b)
  twistedAd : ∀ a b q, q ∈ U a → q ∈ U b → pinPlusTwistedAd n (transition a b q) =
    (frame b q)⁻¹.val * tangentCoordMatrix I L (chart a) (chart b) q.2 * (frame a q).val
  twisted_cocycle : ∀ a b c q, q ∈ U a → q ∈ U b → q ∈ U c →
    (transition b c q * transition a b q).val.val =
      ((w.toFun (i a.1 a.2) (i b.1 b.2) (i c.1 c.2) (i q.1 q.2) : ℤ) : CliffordAlgebra _) *
        (transition a c q).val.val

variable {I}

/-- The relative pin structure on the member at `t` of a family. -/
def RelativePinFamily.restrict {w : CechTwoCocycle M} {i : T → L → M}
    (P : RelativePinFamily I w i) (t : T) : RelativePinStructure I w (i t) where
  U a := {y | (t, y) ∈ P.U (t, a)}
  isOpen_U a := (P.isOpen_U (t, a)).preimage (Continuous.prodMk_right t)
  mem_U a := P.mem_U (t, a)
  chart a := P.chart (t, a)
  U_subset a _ hy := P.U_subset (t, a) _ hy
  frame a y := P.frame (t, a) (t, y)
  continuousOn_frame a := (P.continuousOn_frame (t, a)).comp
    (Continuous.prodMk_right t).continuousOn fun _ hy => hy
  transition a b y := P.transition (t, a) (t, b) (t, y)
  continuousOn_transition a b := (P.continuousOn_transition (t, a) (t, b)).comp
    (Continuous.prodMk_right t).continuousOn fun _ hy => hy
  twistedAd a b y := P.twistedAd (t, a) (t, b) (t, y)
  twisted_cocycle a b c y := P.twisted_cocycle (t, a) (t, b) (t, c) (t, y)

end Pin

end ComplementaryLemmas
