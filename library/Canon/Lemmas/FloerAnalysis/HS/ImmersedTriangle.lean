/-
Immersed triangles of the symmetric product have index zero and are regular.
-/
import Canon.Lemmas.FloerAnalysis.HS.ProductRegular
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.TRI.ComplexStructureFamily
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularOpen

/-!
# Immersed triangles

Let a map of the disc to the symmetric product be a tuple of maps to the surface with disjoint
images, each immersed in coordinates of the surface, with the three edges on circles of three
families.  Let the directions of these circles turn by less than a half turn at the vertices, with
turns that add up as for straight sides.  Then its class has index zero, and when the map is
holomorphic for the complex structure it is a regular triangle.

## Main definitions and results

* `FloerAnalysis.ImmersedTriangle`: the coordinates, the sides and their directions.
* `FloerAnalysis.ImmersedTriangle.isTriangleIndex`: index zero.
* `FloerAnalysis.ImmersedTriangle.isRegularTriangle`: regularity.
-/

open Set Metric Complex HeegaardFloer SymmetricProductSpace
open HeegaardFloer.ClassMaslov (turn)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerAnalysis

/-- An *immersed triangle* with its edges on the circles `α`, `β`, `γ`: the map `u` is the tuple of
the maps `factor k ∘ lift k`. -/
structure ImmersedTriangle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (α β γ : Fin d → Circle → S)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) where
  /-- The factors on open sets of the plane. -/
  factor : Fin d → ℂ → S
  /-- The open sets. -/
  domain : Fin d → Set ℂ
  /-- The charts in which the factors are the identity. -/
  chart : Fin d → ℂ → OpenPartialHomeomorph S ℂ
  isImmersedChart : ∀ k, IsImmersedChart (factor k) (domain k) (chart k)
  /-- The maps of the disc to the plane. -/
  lift : Fin d → ℂ → ℂ
  continuousOn_lift : ∀ k, ContinuousOn (lift k) (closedBall 0 1)
  mapsTo_lift : ∀ k, MapsTo (lift k) (closedBall 0 1) (domain k)
  pairwise_disjoint :
    Pairwise (Function.onFun Disjoint fun k => (factor k ∘ lift k) '' closedBall 0 1)
  apply_eq : ∀ z, u z = mk fun k => factor k (lift k z)
  /-- The points of the first circles along the right half of the circle. -/
  sideA : ℝ → Fin d → Circle
  /-- The points of the second circles along the lower left quarter. -/
  sideB : ℝ → Fin d → Circle
  /-- The points of the third circles along the upper left quarter. -/
  sideC : ℝ → Fin d → Circle
  sideA_eq : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
    α k (sideA t k) = factor k (lift k (exp (t * I)))
  sideB_eq : ∀ t ∈ Icc π (3 * π / 2), ∀ k, β k (sideB t k) = factor k (lift k (exp (t * I)))
  sideC_eq : ∀ t ∈ Icc (π / 2) π, ∀ k, γ k (sideC t k) = factor k (lift k (exp (t * I)))
  /-- The arguments of the directions of the first circles. -/
  argA : ℝ → Fin d → ℝ
  /-- The arguments of the directions of the second circles. -/
  argB : ℝ → Fin d → ℝ
  /-- The arguments of the directions of the third circles. -/
  argC : ℝ → Fin d → ℝ
  continuousOn_argA : ∀ k, ContinuousOn (fun t => argA t k) (Icc (-(π / 2)) (π / 2))
  continuousOn_argB : ∀ k, ContinuousOn (fun t => argB t k) (Icc π (3 * π / 2))
  continuousOn_argC : ∀ k, ContinuousOn (fun t => argC t k) (Icc (π / 2) π)
  turn_sideA : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
    turn (chartVelocity (chart k (lift k (exp (t * I)))) (α k) (sideA t k)) =
      exp ((2 * argA t k : ℝ) * I)
  turn_sideB : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
    turn (chartVelocity (chart k (lift k (exp (t * I)))) (β k) (sideB t k)) =
      exp ((2 * argB t k : ℝ) * I)
  turn_sideC : ∀ t ∈ Icc (π / 2) π, ∀ k,
    turn (chartVelocity (chart k (lift k (exp (t * I)))) (γ k) (sideC t k)) =
      exp ((2 * argC t k : ℝ) * I)
  /-- The half turns at the first vertex. -/
  turnsAB : Fin d → ℤ
  /-- The half turns at the second vertex. -/
  turnsBC : Fin d → ℤ
  angleAB : ∀ k, argB (3 * π / 2) k - argA (-(π / 2)) k + turnsAB k * π ∈ Ioo 0 π
  angleBC : ∀ k, argC π k - argB π k + turnsBC k * π ∈ Ioo 0 π
  angleAC : ∀ k, argC (π / 2) k - argA (π / 2) k + ((turnsAB k + turnsBC k : ℤ) : ℝ) * π ∈ Ioo 0 π

namespace ImmersedTriangle

/-- **An immersed triangle has index zero.** -/
theorem isTriangleIndex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {α β γ : Fin d → Circle → S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (Λ : ImmersedTriangle α β γ u)
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hγ : CurveFamily.IsCurveFamily γ) {x y v : SymmetricProductSpace S d}
    (hu : IsWhitneyTriangle (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v u) :
    IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ)
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
        (torus (range ∘ γ)) x y v) 0 :=
  isTriangleIndex_immersedTriangle Λ.isImmersedChart Λ.continuousOn_lift Λ.mapsTo_lift
    Λ.pairwise_disjoint Λ.apply_eq hu hα hβ hγ 1 1 1 Λ.sideA_eq Λ.sideC_eq Λ.sideB_eq
    Λ.continuousOn_argA Λ.continuousOn_argC Λ.continuousOn_argB Λ.turn_sideA Λ.turn_sideC
    Λ.turn_sideB Λ.angleAB Λ.angleBC Λ.angleAC fun _ => rfl

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {x y v : SymmetricProductSpace D.Surface D.d}
  {k : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (Λ : ImmersedTriangle (D.curve i) (D.curve j) (D.curve l) u)
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
    (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) k)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include Δ hij hjl hil Λ hu hp hp' in
/-- **The linearised equation at an immersed triangle is an isomorphism** in every chart family. -/
theorem bijective_fderiv {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    Punctured.puncturedMap (triangleLead Φ (smulIFamily D.Surface D.d))
        (triangleZero Φ (smulIFamily D.Surface D.d)) (0, ξ) = 0 ∧
      DifferentiableAt ℝ (Punctured.puncturedMap (triangleLead Φ (smulIFamily D.Surface D.d))
        (triangleZero Φ (smulIFamily D.Surface D.d))) (0, ξ) ∧
      Function.Bijective (fderiv ℝ (fun η => Punctured.puncturedMap
        (triangleLead Φ (smulIFamily D.Surface D.d)) (triangleZero Φ (smulIFamily D.Surface D.d))
        (0, η)) ξ) := by
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hJ := Δ.isNearlySymmetricPathFor_complexStructurePath
  let J₀ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric _ _ _ 1 := ⟨_, Δ.isTriangleFamily_complexStructure i j l⟩
  have hW := hu.1
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hJ hJ hJ (J := J₀) hu
  obtain ⟨_, hco⟩ := (Δ.hasTriangleCoefficients hij hjl _ _ _ 1).exists_const hΦ J₀ 0
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (v : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J₀.1 z q (J₀.1 z q v) = -v :=
    fun _ _ q v => hJ.1.1 0 ⟨le_rfl, zero_le_one⟩ q v
  have hzero := puncturedMap_eq_zero_of_section hΦ (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀.1)
    (c := 0) hsq hsm.2.1 hsm.2.2 hξ
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hco).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hF := Δ.hasTriangleFredholm hij hjl hil hJ hJ hJ hp hp' 1 J₀ _ _ _ u hsm Φ Ψ V W ρ R hΦ ξ hξ
  have hI := Δ.hasTriangleFredholmIndex hij hjl hil hJ hJ hJ hp hp' 1 J₀ _ _ _ u hsm hW 0
    (Λ.isTriangleIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) hW) Φ Ψ V W ρ R hΦ ξ hξ
  rw [fderiv_comp_inr_eq_slice hd₀] at hF hI
  exact ⟨hzero, hd₀, bijective_fderiv_slice_productTriangle hp hp' Λ.isImmersedChart
    Λ.continuousOn_lift Λ.mapsTo_lift Λ.pairwise_disjoint (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) 1 1 1 Λ.sideA_eq Λ.sideC_eq Λ.sideB_eq
    Λ.continuousOn_argA Λ.continuousOn_argC Λ.continuousOn_argB Λ.turn_sideA Λ.turn_sideC
    Λ.turn_sideB Λ.angleAB Λ.angleBC Λ.angleAC (fun _ => rfl) hΦ hco Λ.apply_eq hξ hzero hF hI⟩

include Δ hij hjl hil Λ hu hp hp' in
/-- **An immersed triangle of the complex structure is regular.** -/
theorem isRegularTriangle : IsRegularTriangle (d := D.d) p
    (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v u := by
  have hJ := Δ.isNearlySymmetricPathFor_complexStructurePath
  let J₀ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric _ _ _ 1 := ⟨_, Δ.isTriangleFamily_complexStructure i j l⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := Δ.hasTriangleCharts hij hjl hil hJ hJ hJ hp' 1 J₀ _ _ _ u
    (Δ.isSmoothTriangle_of_mem hij hjl hil hJ hJ hJ (J := J₀) hu)
  obtain ⟨hzero, hd₀, hbij⟩ := bijective_fderiv Δ hij hjl hil Λ hu hp hp' hΦ hξ
  exact ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hzero, fderiv_comp_inr_eq_slice hd₀ ▸ hbij.2⟩

end ImmersedTriangle

end FloerAnalysis

end
