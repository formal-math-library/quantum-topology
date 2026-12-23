/-
The Maslov index of a class of triangles spliced with a class of disks at a vertex.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSpliceIndex

/-!
# Indices of spliced classes

For three families of curves that cross pairwise the Maslov index of a class of triangles spliced
with a class of disks at any of the three vertices is the sum of the two Maslov indices.

## Main results

* `FloerAnalysis.Polygon.isTriangleIndex_spliceFirst`,
  `FloerAnalysis.Polygon.isTriangleIndex_spliceSecond`,
  `FloerAnalysis.Polygon.isTriangleIndex_spliceThird`.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' y y' v v' : SymmetricProductSpace S d}
  {μ ν : ℤ}

/-- The point `i` of the circle group is the exponential of `π / 2`. -/
theorem circleI_eq_exp : circleI = Circle.exp (π / 2) :=
  Subtype.ext (by rw [Circle.coe_exp, exp_pi_div_two]; rfl)

/-- The point `-i` of the circle group is the exponential of `-π / 2`. -/
theorem circleNegI_eq_exp : circleNegI = Circle.exp (-(π / 2)) :=
  Subtype.ext (by rw [Circle.coe_exp, exp_neg_pi_div_two]; rfl)

/-- The index adds when a class of disks is spliced at the first vertex. -/
theorem isTriangleIndex_spliceFirst (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x x'}
    {ψ : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x' y v}
    (hφ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ)
    (hψ : IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ ν) :
    IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (spliceFirst φ ψ) (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨u₁, h₁, rfl, e₁⟩ := hφ
  obtain ⟨u₂, h₂, rfl, e₂⟩ := hψ
  have N := isIncomingNeck_standard
  have hn := N.fits_first.eq_node (boundaryIn_discBoundary.2 h₁)
    (boundaryIn_triangleBoundary.2 h₂)
  refine ⟨_, N.isWhitneyTriangle_first h₁ h₂ hn, (spliceFirst_eq N h₁ h₂ hn).symm, ?_⟩
  exact hasTriangleIndex_splice_incoming SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac h₁ h₂ e₁ e₂ ⟨by norm_num, by norm_num⟩ N.fst_eq N.snd_eq
    (fun t _ => N.nonneg t) (fun t ht => (N.eq_zero t ht).le) hn

/-- The index adds when a class of disks is spliced at the second vertex. -/
theorem isTriangleIndex_spliceSecond (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {φ : WhitneyClass (torus fun k => range (b k)) (torus fun k => range (c k)) y y'}
    {ψ : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y' v}
    (hφ : IsMaslovIndex (fun k => range (b k)) (fun k => range (c k)) φ μ)
    (hψ : IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ ν) :
    IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (spliceSecond φ ψ) (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨u₁, h₁, rfl, e₁⟩ := hφ
  obtain ⟨u₂, h₂, rfl, e₂⟩ := hψ
  have N := isIncomingNeck_standard
  have hn := N.fits_second.eq_node (boundaryIn_discBoundary.2 h₁)
    (boundaryIn_triangleBoundary.2 h₂)
  refine ⟨_, N.isWhitneyTriangle_second h₁ h₂ hn, (spliceSecond_eq N h₁ h₂ hn).symm, ?_⟩
  revert hn
  unfold IsIncomingNeck.pinch
  rw [circleI_eq_exp, circleNegI_eq_exp]
  intro hn
  exact hasTriangleIndex_splice_side SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac h₁ h₂ e₁ e₂ ⟨by norm_num, by norm_num⟩ N.fst_eq N.snd_eq
    (fun t _ => N.nonneg t) (fun t ht => (N.eq_zero t ht).le) hn

/-- The index adds when a class of disks is spliced at the third vertex. -/
theorem isTriangleIndex_spliceThird (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {ψ : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v'}
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (c k)) v' v}
    (hψ : IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ μ)
    (hφ : IsMaslovIndex (fun k => range (a k)) (fun k => range (c k)) φ ν) :
    IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (spliceThird ψ φ) (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨u₁, h₁, rfl, e₁⟩ := hψ
  obtain ⟨u₂, h₂, rfl, e₂⟩ := hφ
  have N := isOutgoingNeck_standard
  have hn := N.fits_third.eq_node (boundaryIn_triangleBoundary.2 h₁)
    (boundaryIn_discBoundary.2 h₂)
  refine ⟨_, N.isWhitneyTriangle_third h₁ h₂ hn, (spliceThird_eq N h₁ h₂ hn).symm, ?_⟩
  exact hasTriangleIndex_splice_outgoing SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac h₁ h₂ e₁ e₂ ⟨by norm_num, by norm_num⟩ N.fst_eq N.snd_eq
    (fun t ht => (N.eq_zero t ht).ge) (fun t _ => N.nonpos t) hn

end FloerAnalysis.Polygon
