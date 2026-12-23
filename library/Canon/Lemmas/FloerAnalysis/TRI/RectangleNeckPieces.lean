/-
Two regular rigid triangles with a common vertex as pieces for the gluing of a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.GluePieces
import Canon.Lemmas.FloerAnalysis.TRI.GlueZeroPiece
import Canon.Lemmas.FloerAnalysis.TRI.JoinedPairCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndModels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedZeros
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckRegular
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceSection
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Two rigid triangles as pieces of a rectangle

A regular triangle of index zero has bijective linearisation in every chart family in which it is
a small section.  So two regular rigid triangles with a common vertex are two nondegenerate pieces
in joined chart families, and for long necks the equation of the plumbed family has exactly one
small solution near their splice, and it is regular.

## Main definitions

* `FloerAnalysis.IsNeckPieces`: two triangles as pieces in joined charts.

## Main results

* `FloerAnalysis.IsTriangleChart.triangleZero_eq_zero_top`: no term of order zero high up.
* `FloerAnalysis.bijective_fderiv_of_regular_triangle`: the linearisation at one triangle.
* `FloerAnalysis.exists_piece_of_regular_triangle`: the piece of one triangle.
* `FloerAnalysis.IsNeckPieces.exists_zeros`, `FloerAnalysis.IsNeckPieces.exists_bijective`: the
  glued zeros and their regularity.
* `FloerAnalysis.MultiAnalyticData.exists_neckPieces`: the pieces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured

/-- A family plumbable at a time is plumbable at every later one. -/
theorem IsPlumbable.mono {α : Type*} {T R : ℝ} {D₁ D₂ : Set ℂ} {F₁ F₂ : ℂ → α} {P : ℝ → α}
    (h : IsPlumbable T D₁ D₂ F₁ F₂ P) (hTR : T ≤ R) : IsPlumbable R D₁ D₂ F₁ F₂ P := by
  have key : ∀ a b : ℝ, 0 ≤ a → Real.exp (Real.pi * R) * a < b →
      Real.exp (Real.pi * T) * a < b := fun a b ha hb => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hTR Real.pi_pos.le)) ha) hb
  exact ⟨fun ζ hζ hh => h.left ζ hζ (key _ _ (norm_nonneg _) hh),
    fun ζ hζ hh => h.right ζ hζ (key _ _ (norm_nonneg _) hh)⟩

/-- High up the term of order zero vanishes at the zero section. -/
theorem IsTriangleChart.triangleZero_eq_zero_top {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {P : Type*}
    (J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (c : P) {q : ℝ × ℝ} (hq : q ∈ triangleStrip)
    (hR : R < q.2) : triangleZero Φ J q (c, 0) = 0 := by
  have hV : (q, (0 : Fin d → ℂ)) ∈ V := h.subset_source ⟨hq, mem_ball_self h.radius_pos⟩
  refine GLUB.chartB_eq_zero (y := v)
    ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp)) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hR,
    (h.isOpen_source.preimage (Continuous.prodMk_left (0 : Fin d → ℂ))).mem_nhds hV] with p hp hpV
  exact h.zero_pos p hpV hp

/-- **A regular triangle of index zero has bijective linearisation** in every chart family in
which it is a section. -/
theorem bijective_fderiv_of_regular_triangle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    (hindex : HasTriangleFredholmIndex a b c B V g Jab Jbc Jac T p)
    (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u)
    (hreg : IsRegularTriangle p J.1 (torus a) (torus b) (torus c) x y v u)
    (hμ : IsTriangleIndex a b c
      (Quot.mk _ ⟨u, hu.1⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) 0)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    {ξ : PuncturedSections d isSpaced_zero p} (hξ : IsTriangleSection Φ ρ (rep ξ) u) :
    Function.Bijective ((fderiv ℝ (puncturedMap
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (PuncturedSections d isSpaced_zero p))) :=
  bijective_of_surjective_of_index_eq_zero
    (isRegularZero_of_isRegularTriangle hp hp' (fun _ _ _ _ _ _ h' => hcoef.exists_const h' J 0)
      (hu.2.1.mono fun _ hz => mem_puncturedTriangle_of_mem_ball hz) hreg h hξ).2
    (hfred J x y v u hu _ _ _ _ _ _ h ξ hξ) (hindex J x y v u hu hu.1 0 hμ _ _ _ _ _ _ h ξ hξ)

/-- **The piece of a regular triangle of index zero.**  In a chart family in which it is a small
section its linearisation is bijective. -/
theorem exists_piece_of_regular_triangle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    (hindex : HasTriangleFredholmIndex a b c B V g Jab Jbc Jac T p)
    (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u)
    (hreg : IsRegularTriangle p J.1 (torus a) (torus b) (torus c) x y v u)
    (hμ : IsTriangleIndex a b c
      (Quot.mk _ ⟨u, hu.1⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) 0)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    {ξ : PuncturedSections d isSpaced_zero p} (hξ : IsTriangleSection Φ ρ (rep ξ) u)
    (hsmall : ∀ q, ‖rep ξ q‖ ≤ ρ / 4) :
    ∃ Q : PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ),
      Q.IsNondegenerate ∧ Q.coeff.radius = ρ / 2 ∧
      (∀ q w, Q.coeff.a q w =
        triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J.1) q (0, w)) ∧
      (∀ q w, Q.coeff.b q w =
        scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1) q (0, w)) ∧
      ∀ q ∈ triangleStrip, stripForm u q = Φ (q, rep Q.sol q) := by
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace S d)
      (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q), J.1 z q (J.1 z q t) = -t := fun z hz =>
    (J.2.2.1 z (hball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨_, hab⟩ := hcoef.exists_const h J 0
  have hbij := bijective_fderiv_of_regular_triangle hp hp' hcoef hfred hindex J hu hreg hμ h hξ
  obtain ⟨Q, hQ, hsol, hQr, hQa, hQb, -⟩ := exists_piece_of_bijective hp hp' hab (mem_univ 0)
    (half_pos h.radius_pos) (half_lt_self h.radius_pos)
    (fun q => by linarith [hsmall q]) (puncturedMap_eq_zero_of_section h hsq hu.2.1 hu.2.2 hξ)
    hbij
  exact ⟨Q, hQ, hQr, hQa, hQb, fun q hq => hsol.symm ▸ hξ.2 q hq⟩

section Pieces

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X}
  {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₀ : ℝ}
  {P : Bool → PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ)}

/-- The triangles `u₁`, `u₂` of the families `F₁`, `F₂` are the two nondegenerate pieces `P` in
joined chart families. -/
structure IsNeckPieces (Tα Tβ Tγ Tδ : Set X) (x₁ y₁ w y₂ v : X)
    (F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (u₁ u₂ : C(closedBall (0 : ℂ) 1, X)) (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ) (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W₁ W₂ : Set ((ℝ × ℝ) × X)) (ρ R : ℝ)
    (P : Bool → PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ)) : Prop where
  /-- The chart families are joined. -/
  joined : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R
  /-- The radius of the pieces. -/
  radius_eq : ∀ k, (P k).coeff.radius = ρ / 2
  /-- The pieces are nondegenerate. -/
  nondegenerate : ∀ k, (P k).IsNondegenerate
  /-- The leading coefficient of the first piece. -/
  lead_fst : ∀ q z, (P false).coeff.a q z =
    triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => F₁) q (0, z)
  /-- The term of order zero of the first piece. -/
  zero_fst : ∀ q z, (P false).coeff.b q z =
    scaledZero {0} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => F₁) q (0, z)
  /-- The leading coefficient of the second piece. -/
  lead_snd : ∀ q z, (P true).coeff.a q z =
    triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => F₂) q (0, z)
  /-- The term of order zero of the second piece. -/
  zero_snd : ∀ q z, (P true).coeff.b q z =
    scaledZero {0} (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => F₂) q (0, z)
  /-- The first triangle is the zero of the first piece. -/
  sol_fst : ∀ q ∈ triangleStrip, stripForm u₁ q = Φ₁ (q, rep (P false).sol q)
  /-- The second triangle is the zero of the second piece. -/
  sol_snd : ∀ q ∈ triangleStrip, stripForm u₂ q = Φ₂ (q, rep (P true).sol q)

namespace IsNeckPieces

variable (h : IsNeckPieces Tα Tβ Tγ Tδ x₁ y₁ w y₂ v F₁ F₂ u₁ u₂ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R P)
include h

/-- High up the first piece has no term of order zero at the zero section. -/
theorem zero_top (hR₀ : R + 1 ≤ R₀) : ∀ q ∈ triangleStrip, R₀ ≤ q.2 →
    triangleZero Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => F₁) q (0, 0) = 0 :=
  fun _ hq hR => h.joined.fst.triangleZero_eq_zero_top _ _ hq (by linarith)

/-- **The plumbed family** has the coefficients of the pieces on their sides. -/
theorem hasNeckCoefficients
    {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
    (hplumb : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ J) :
    HasNeckCoefficients P Φ₁ Φ₂ (fun T => rectangleFamily T F₁ F₂) (R + 1)
      (max (P false).coeff.bound (P true).coeff.bound) :=
  h.joined.hasNeckCoefficients h.radius_eq h.zero_fst hplumb
    (half_lt_self h.joined.fst.radius_pos) (lt_add_one R) h.lead_fst h.lead_snd h.zero_snd

/-- **The glued zeros**: for every long neck exactly one small solution of the equation of a
family with the coefficients of the pieces near the splice. -/
theorem exists_zeros (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hR₀ : R + 1 ≤ R₀) {B : ℝ} (hK : HasNeckCoefficients P Φ₁ Φ₂ K R₀ B) :
    ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∃ η : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        (∀ q, ‖rep η q‖ ≤ ε) ∧ (∀ q, ‖rep (gluedSection P hN + η) q‖ ≤ ρ / 2) ∧
        gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + η) = 0 ∧
        ∀ ζ, gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + ζ) = 0 →
          (∀ q, ‖rep ζ q‖ ≤ m) → ζ = η :=
  hK.exists_glued_zero h.radius_eq hp hp'
    (Punctured.exists_glued_zero P hp'
      (isClosed_stripBoundarySpace hp hp' (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
        fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      (IsJoinedPair.isJoinedPieces h.radius_eq h.zero_fst hp hp' (h.zero_top hR₀)) h.nondegenerate _)

/-- **The glued zeros are regular.** -/
theorem exists_bijective (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hR₀ : R + 1 ≤ R₀) {B : ℝ} (hK : HasNeckCoefficients P Φ₁ Φ₂ K R₀ B) :
    ∃ m > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∀ ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
      (∀ q, ‖rep ξ q‖ ≤ ρ / 2) → gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 →
      (∀ q, ‖rep (ξ - gluedSection P hN) q‖ ≤ m) →
      Function.Bijective ((fderiv ℝ (puncturedMap
          (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p))) :=
  hK.exists_bijective_linearisation h.radius_eq hp hp' h.nondegenerate
    (IsJoinedPair.isJoinedPieces h.radius_eq h.zero_fst hp hp' (h.zero_top hR₀))

end IsNeckPieces

end Pieces

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jil Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- A holomorphic triangle of a family lies in a piece. -/
theorem exists_pieceTriangle_of_mem (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJil : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jil)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) e)
    {F : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T}
    {x y v : SymmetricProductSpace D.Surface D.d}
    {k : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F.1 k) :
    ∃ K > 0, IsPieceTriangle e x y v K u := by
  obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
  obtain ⟨n, hn⟩ := Δ.exists_mem_trianglePieceSet hij hjl hil hJij hJjl hJil F.2
    he.contMDiff (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) hu
  obtain ⟨a, -, b, -, c, -, hW, -, -, hpc⟩ := hn
  obtain rfl : a = x := (hW.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hu.1.1 _ rfl)
  obtain rfl : b = y := (hW.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hu.1.2.1 _ rfl)
  obtain rfl : c = v := (hW.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hu.1.2.2.1 _ rfl)
  exact ⟨_, by positivity, hpc⟩

/-- **The pieces of a neck.**  Two regular triangles of index zero with a common vertex are
nondegenerate pieces in joined chart families. -/
theorem exists_neckPieces (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJil : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jil)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₁ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T}
    {F₂ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef₁ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T)
    (hcoef₂ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T)
    (hfred₁ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hfred₂ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    (hindex₁ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hindex₂ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
    {k₁ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w}
    {k₂ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v}
    (hμ₁ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k₁ 0)
    (hμ₂ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) k₂ 0)
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₁ : u₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁.1 k₁)
    (hu₂ : u₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂.1 k₂)
    (hreg₁ : IsRegularTriangle p F₁.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w u₁)
    (hreg₂ : IsRegularTriangle p F₂.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v u₂) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R,
    ∃ P : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ),
      IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁.1 F₂.1 u₁ u₂
        Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R P ∧
      IsPlumbable R puncturedTriangle puncturedTriangle F₁.1 F₂.1 Jil := by
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hs₁ := Δ.isSmoothTriangle_of_mem hij hjl hil hJij hJjl hJil hu₁
  have hs₂ := Δ.isSmoothTriangle_of_mem hil hlo hio hJil hJlo hJio hu₂
  obtain ⟨K₁, hK₁, hpc₁⟩ := Δ.exists_pieceTriangle_of_mem hij hjl hil hJij hJjl hJil
    (he j i hij.symm) hu₁
  obtain ⟨K₂, hK₂, hpc₂⟩ := Δ.exists_pieceTriangle_of_mem hil hlo hio hJil hJlo hJio
    (he l i hil.symm) hu₂
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hTR, h, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    Δ.exists_joinedPair hij hjl hil hlo hio hJil (he i l hil) (he i o hio) (p := p) hp'
      hs₁.1 hs₁.2.1 hK₁ hpc₁ hs₂.1 hs₂.2.1 hK₂ hpc₂ T
  obtain ⟨hW₁', hk₁, -⟩ := id hu₁
  obtain ⟨hW₂', hk₂, -⟩ := id hu₂
  subst hk₁ hk₂
  obtain ⟨Q₁, hQ₁, hr₁, ha₁, hb₁', hsol₁⟩ := exists_piece_of_regular_triangle hp hp' hcoef₁
    hfred₁ hindex₁ F₁ hs₁ hreg₁ hμ₁ h.fst hξ₁ hb₁
  obtain ⟨Q₂, hQ₂, hr₂, ha₂, hb₂', hsol₂⟩ := exists_piece_of_regular_triangle hp hp' hcoef₂
    hfred₂ hindex₂ F₂ hs₂ hreg₂ hμ₂ h.snd hξ₂ hb₂
  exact ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, fun k => match k with
    | false => Q₁
    | true => Q₂, ⟨h, fun k => by cases k <;> assumption, fun k => by cases k <;> assumption,
      ha₁, hb₁', ha₂, hb₂', hsol₁, hsol₂⟩, (isPlumbable_firstPair F₁.2 F₂.2).mono hTR⟩

end MultiAnalyticData

end FloerAnalysis
