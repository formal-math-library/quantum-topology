/-
Near every triangle of a piece finitely many directions make the singular parameters null.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FloerAnalysis.TRI.AugmentedTriangle
import Canon.Lemmas.FloerAnalysis.TRI.GenericTriangles
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCovering
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSetting
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Singular parameters of families over the triangle

Let every triangle have a chart family with coefficients and Fredholm linearisation.  At a
triangle finitely many directions of perturbation make the derivative of the equation in
parameters and sections onto; they do so at the sections of the triangles near it, so does every
family in directions that contain them, and for such families the singular parameters are null.
So regularity of all triangles is generic once it persists in compact pieces.

## Main results

* `FloerAnalysis.surjective_fderiv_triangleDirectionFamily_of_subset`: more directions keep
  ontoness.
* `FloerAnalysis.isNullSingularAt_triangle_of_surjective`: null singular parameters at one
  triangle.
* `FloerAnalysis.exists_finset_isNullSingularAt_triangle`: near every triangle of a piece.
* `FloerAnalysis.holdsForGenericTriangleFamily_of_inputs`: generic regularity from the inputs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

/-- The values of a section of a triangle stay in a ball of radius less than `ρ` on the whole
plane. -/
theorem IsTriangleSection.exists_norm_le {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {ξ : PuncturedSections d isSpaced_zero p} {u : C(closedBall (0 : ℂ) 1, X)}
    (h : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r := by
  obtain ⟨r, hr, hle⟩ := h.1
  have hmem : ((1 / 2 : ℝ), (1 : ℝ)) ∈ triangleStrip :=
    ⟨⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, fun h => by simp [Prod.ext_iff] at h⟩
  refine ⟨r, hr, fun q => ?_⟩
  by_cases hq : q ∈ triangleStrip
  · exact hle q hq
  · rw [Punctured.rep_of_notMem ξ (puncturedStrip_zero ▸ hq), norm_zero]
    exact (norm_nonneg _).trans (hle _ hmem)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}

omit [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A Whitney triangle of three tori without common point is not constant. -/
theorem exists_ne_of_isWhitneyTriangle (htriple : torus a ∩ torus b ∩ torus c = ∅)
    {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) : ∃ z z', u z ≠ u z' := by
  by_contra h
  push Not at h
  obtain ⟨-, -, -, ha, hb, hc⟩ := hu
  have h1 := ha ⟨-Complex.I, by simp⟩ (by simp) (by simp)
  have h2 := hb ⟨-Complex.I, by simp⟩ (by simp) (by simp) (by simp)
  have h3 := hc ⟨-1, by simp⟩ (by simp) (by simp) (by simp)
  rw [h _ ⟨-Complex.I, by simp⟩] at h3
  have hmem : u ⟨-Complex.I, by simp⟩ ∈ torus a ∩ torus b ∩ torus c := ⟨⟨h1, h2⟩, h3⟩
  rw [htriple] at hmem
  exact hmem

omit [CompactSpace S] [Nonempty S] in
/-- Whitney triangles near a given one have its vertices. -/
theorem eventually_vertices_eq (hab : (torus a ∩ torus b).Finite)
    (hbc : (torus b ∩ torus c).Finite) (hac : (torus a ∩ torus c).Finite)
    {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    ∀ᶠ w in 𝓝 u, ∀ x' y' v', IsWhitneyTriangle (torus a) (torus b) (torus c) x' y' v' w →
      x' = x ∧ y' = y ∧ v' = v := by
  have key : ∀ (F : Set (SymmetricProductSpace S d)), F.Finite → ∀ z : closedBall (0 : ℂ) 1,
      ∀ᶠ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) in 𝓝 u,
        w z ∈ F → w z = u z := by
    intro F hF z
    refine ((continuous_eval_const z).continuousAt.eventually_mem
      ((hF.sdiff (t := {u z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)).mono ?_
    intro w hw hmem
    by_contra hne
    exact hw ⟨hmem, hne⟩
  filter_upwards [key _ hab ⟨-Complex.I, by simp⟩, key _ hbc ⟨-1, by simp⟩,
    key _ hac ⟨Complex.I, by simp⟩] with w h₁ h₂ h₃ x' y' v' hw
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := hw
  obtain ⟨hx₀, hy₀, hv₀, -⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · rw [← hx ⟨-Complex.I, by simp⟩ rfl, ← hx₀ ⟨-Complex.I, by simp⟩ rfl]
    exact h₁ ⟨ha _ (by simp) (by simp), hb _ (by simp) (by simp) (by simp)⟩
  · rw [← hy ⟨-1, by simp⟩ rfl, ← hy₀ ⟨-1, by simp⟩ rfl]
    exact h₂ ⟨hb _ (by simp) (by simp) (by simp), hc _ (by simp) (by simp) (by simp)⟩
  · rw [← hv ⟨Complex.I, by simp⟩ rfl, ← hv₀ ⟨Complex.I, by simp⟩ rfl]
    exact h₃ ⟨ha _ (by simp) (by simp), hc _ (by simp) (by simp) (by simp)⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y v : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}

omit [CompactSpace S] in
/-- One family gives coefficients of the equation with any finitely many idle parameters. -/
theorem HasTriangleCoefficients.exists_const
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) (m : ℕ) :
    ∃ R', IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin m))) ρ R'
      (triangleLead Φ fun _ => J.1) (triangleZero Φ fun _ => J.1) :=
  hcoef x y v Φ Ψ V₀ W₀ ρ R h univ (fun _ => J) isOpen_univ fun x₀ =>
    (contDiffOn_coefficients_family J.2.1 x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2

/-- In a chart family the family in given directions gives coefficients of the equation. -/
theorem exists_isPuncturedCoeff_directionFamily
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) {m : ℕ}
    (Y : Fin m → TriangleDirection V T) :
    ∃ R', IsPuncturedCoeff ({0} : Finset ℝ) (triangleDirectionDomain J Y) ρ R'
      (triangleLead Φ fun r => (triangleDirectionFamily J Y r).1)
      (triangleZero Φ fun r => (triangleDirectionFamily J Y r).1) :=
  hcoef x y v Φ Ψ V₀ W₀ ρ R h _ _ (triangleDirectionFamily_spec J Y).1
    (triangleDirectionFamily_spec J Y).2.2.2.2.1

/-- At a section of a triangle the derivative of a family in the section is Fredholm, so its
kernel is finite-dimensional. -/
theorem finiteDimensional_ker_slice_triangleDirectionFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    {J : TriangleFamilySpace a b c B V g Jab Jbc Jac T}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u)
    {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {m : ℕ}
    (Y : Fin m → TriangleDirection V T) :
    FiniteDimensional ℝ ((fderiv ℝ (puncturedMap
      (triangleLead Φ fun r => (triangleDirectionFamily J Y r).1)
      (triangleZero Φ fun r => (triangleDirectionFamily J Y r).1)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m))
          (PuncturedSections d isSpaced_zero p))).ker := by
  obtain ⟨R', hsc⟩ := exists_isPuncturedCoeff_directionFamily hcoef h J Y
  obtain ⟨R₀, hab⟩ := hcoef.exists_const h J 0
  obtain ⟨-, h0, hJ, -⟩ := triangleDirectionFamily_spec J Y
  have hrep := hξ.exists_norm_le
  have hdom : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈
      puncturedDomain (p := p) (triangleDirectionDomain J Y) ρ := ⟨h0, hrep⟩
  have hdom₀ : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈
      puncturedDomain (p := p) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ := ⟨mem_univ _, hrep⟩
  have hd := ((Punctured.contDiffOn_puncturedMap (p := p) hp hp' hsc).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' hsc.isOpen ρ).mem_nhds hdom)).differentiableAt
      (by simp)
  have hd' := ((Punctured.contDiffOn_puncturedMap (p := p) hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom₀)).differentiableAt
      (by simp)
  rw [← fderiv_puncturedMap_const Φ (fun r => (triangleDirectionFamily J Y r).1) 0
    (0 : EuclideanSpace ℝ (Fin 0)) ξ hd (by rw [hJ]; exact hd'), hJ]
  exact (hfred J x y v u hu Φ Ψ V₀ W₀ ρ R h ξ hξ).finite_ker

/-- A family in directions that contain those of another has an onto derivative where that one
has. -/
theorem surjective_fderiv_triangleDirectionFamily_of_subset (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) {m₀ : ℕ}
    {Y₀ : Fin m₀ → TriangleDirection V T} {m : ℕ} {Y : Fin m → TriangleDirection V T}
    (hcov : ∀ i, ∃ j, Y j = Y₀ i) {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ
      (puncturedMap (triangleLead Φ fun r => (triangleDirectionFamily J Y₀ r).1)
        (triangleZero Φ fun r => (triangleDirectionFamily J Y₀ r).1)) (0, ξ))) :
    Function.Surjective (fderiv ℝ
      (puncturedMap (triangleLead Φ fun r => (triangleDirectionFamily J Y r).1)
        (triangleZero Φ fun r => (triangleDirectionFamily J Y r).1)) (0, ξ)) := by
  classical
  obtain ⟨R₁, hF⟩ := exists_isPuncturedCoeff_directionFamily hcoef h J Y₀
  obtain ⟨R₂, hG⟩ := exists_isPuncturedCoeff_directionFamily hcoef h J Y
  obtain ⟨-, h0₀, hJ₀, -, -, hder₀⟩ := triangleDirectionFamily_spec J Y₀
  obtain ⟨-, h0, hJ, -, -, hder⟩ := triangleDirectionFamily_spec J Y
  choose σ hσ using hcov
  refine surjective_fderiv_puncturedMap_of_covering hp hp' hF hG h0₀ h0 (by rw [hJ₀, hJ])
    (fun a => WithLp.toLp 2 fun j => ∑ i ∈ Finset.univ.filter (σ · = j), a i)
    (fun r z hz q => ?_) hξ hsurj
  have hzq : (z, extChartAt 𝓘(ℝ, Fin d → ℂ) q q) ∈
      puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) q).target :=
    ⟨⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩,
      mem_extChartAt_target q⟩
  have hself : ∀ K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      GLUB.flatPath K 0 q = coefficients K q ((0 : ℝ), extChartAt 𝓘(ℝ, Fin d → ℂ) q q) :=
    fun K => (coefficients_self K 0 q).symm
  refine ⟨_, (hder₀ q _ hzq r).congr_of_eventuallyEq (Eventually.of_forall fun t => hself _),
    ((hder q _ hzq _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hself _)).congr_deriv ?_⟩
  set A : TriangleDirection V T → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun Z =>
    Z.cutoff z • ((coefficients Z.field q (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)).comp
        (coefficients (fun _ => J.1 z) q (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)) -
      (coefficients (fun _ => J.1 z) q (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)).comp
        (coefficients Z.field q (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)))
  simp only [mul_smul]
  show (∑ j, (∑ i ∈ Finset.univ.filter (σ · = j), r i) • A (Y j)) = ∑ i, r i • A (Y₀ i)
  rw [← Finset.sum_fiberwise Finset.univ σ fun i => r i • A (Y₀ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_smul (f := fun i => r i) (x := A (Y j))).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hσ i, (Finset.mem_filter.1 hi).2]

/-- Where a family in given directions has an onto derivative at the section of a triangle of a
piece, its small singular parameters near this triangle are null. -/
theorem isNullSingularAt_triangle_of_surjective (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : (torus a ∩ torus b).Finite) (hfbc : (torus b ∩ torus c).Finite)
    (hfac : (torus a ∩ torus c).Finite)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    {piece : TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y v,
      IsSmoothTriangle (torus a) (torus b) (torus c) K.1 x y v w)
    (hsec : HasNearbySections a b c B V g Jab Jbc Jac T p piece)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    {J : TriangleFamilySpace a b c B V g Jab Jbc Jac T}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hup : u ∈ piece J)
    (hu : IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u)
    {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {m : ℕ}
    (Y : Fin m → TriangleDirection V T)
    (hsurj : Function.Surjective (fderiv ℝ
      (puncturedMap (triangleLead Φ fun r => (triangleDirectionFamily J Y r).1)
        (triangleZero Φ fun r => (triangleDirectionFamily J Y r).1)) (0, ξ))) :
    TR.IsNullSingularAt piece (fun K => IsRegularPieceTriangle a b c p K.1)
      (triangleDirectionFamily J Y) u := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨R', hsc⟩ := exists_isPuncturedCoeff_directionFamily hcoef h J Y
  obtain ⟨-, h0, hFJ, hFc, -⟩ := triangleDirectionFamily_spec J Y
  have := finiteDimensional_ker_slice_triangleDirectionFamily hp hp' hcoef hfred h hu hξ Y
  set F := triangleDirectionFamily J Y
  set U := triangleDirectionDomain J Y
  have hξD : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ puncturedDomain (p := p) U ρ :=
    ⟨h0, hξ.exists_norm_le⟩
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) hp hp' hsc.isOpen ρ
  have hsm := Punctured.contDiffOn_puncturedMap (hC := isSpaced_zero) hp hp' hsc
  obtain ⟨O, hO, hzO, hOD, hnull⟩ :=
    exists_nhds_null_singular_parameters volume hopen hsm hξD hsurj
  obtain ⟨U₁, hU₁, O', hO', hsub⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hzO)
  have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin m) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) => (F q.1, q.2))
      (𝓝 0 ×ˢ 𝓝 u) (𝓝 (J, u)) := by
    rw [nhds_prod_eq]
    exact (hFJ ▸ hFc.tendsto).prodMap tendsto_id
  obtain ⟨s, hs, N, hN, hsubN⟩ := mem_prod_iff.1
    (ht.eventually (hsec J x y v u hup hu Φ Ψ V₀ W₀ ρ R h ξ hξ O' hO'))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hU₁)
  refine ⟨_, inter_mem hN (eventually_vertices_eq hfab hfbc hfac hu.1), δ, hδ,
    measure_mono_null ?_ hnull⟩
  rintro r ⟨hr, w, ⟨hwp, hwN, hwv⟩, hnot⟩
  obtain ⟨x', y', v', hw⟩ := hmem _ w hwp
  obtain ⟨rfl, rfl, rfl⟩ := hwv x' y' v' hw.1
  obtain ⟨hrs, hrU⟩ := hball (mem_ball_zero_iff.2 hr)
  obtain ⟨η, hη, hwη, hzero⟩ := hsubN (mk_mem_prod hrs hwN) hwp hw
  have hmemO : (r, η) ∈ O := hsub ⟨hrU, hη⟩
  obtain ⟨R₀, hab⟩ := hcoef.exists_const h (F r) 0
  have hdom₀ : ((0 : EuclideanSpace ℝ (Fin 0)), η) ∈
      puncturedDomain (p := p) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ :=
    ⟨mem_univ _, (hOD hmemO).2⟩
  have hd := (hsm.contDiffAt (hopen.mem_nhds (hOD hmemO))).differentiableAt (by simp)
  have hd' := ((Punctured.contDiffOn_puncturedMap (p := p) hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom₀)).differentiableAt
      (by simp)
  have hz : puncturedMap (triangleLead Φ fun r => (F r).1) (triangleZero Φ fun r => (F r).1)
      (r, η) = 0 :=
    (puncturedMap_const Φ (fun r => (F r).1) r (0 : EuclideanSpace ℝ (Fin 0)) η).symm.trans hzero
  exact ⟨(r, η), ⟨hmemO, hz, fun hs' => hnot ⟨x', y', v', hw.1,
    isRegularTriangle_of_family h hwη (J := fun r => (F r).1) ⟨hz, hs'⟩ hd hd'⟩⟩, rfl⟩

/-- Near a non-constant triangle finitely many directions give, at the sections of the triangles
of the piece of the same family, an onto derivative in every family in directions containing
them. -/
theorem exists_finset_surjective_triangle (hp : 2 < p) (hp' : p ≠ ⊤) (hT : 0 < T)
    (htriple : torus a ∩ torus b ∩ torus c = ∅) (hdisj : Disjoint (closure V) (torus a))
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    {piece : TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hsec : HasNearbySections a b c B V g Jab Jbc Jac T p piece)
    (h : IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R)
    {J : TriangleFamilySpace a b c B V g Jab Jbc Jac T}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hup : u ∈ piece J)
    (hu : IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u)
    {ξ₀ : PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u) :
    ∃ Ys : Finset (TriangleDirection V T), ∀ᶠ w in 𝓝 u, w ∈ piece J →
      IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v w →
        ∃ ξ : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ ρ (Punctured.rep ξ) w ∧
          ∀ {m : ℕ} (Y : Fin m → TriangleDirection V T), ↑Ys ⊆ range Y →
            Function.Surjective (fderiv ℝ
              (puncturedMap (triangleLead Φ fun r => (triangleDirectionFamily J Y r).1)
                (triangleZero Φ fun r => (triangleDirectionFamily J Y r).1)) (0, ξ)) := by
  classical
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hJs, hJn, -⟩ := J.2
  have hballP : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have h1 : diskExtension u 1 ∉ closure V := by
    have hmem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    rw [show diskExtension u 1 = u ⟨1, hmem⟩ by simp [diskExtension]]
    exact fun h => disjoint_left.1 hdisj h (hu.1.2.2.2.1 ⟨1, hmem⟩ (by simp) (by simp))
  obtain ⟨R₀, hab⟩ := hcoef.exists_const h J 0
  obtain ⟨m₀, ψ, Z, hZs, hZ0, hψs, hψI, hψc, hψP, hψ0, hdir⟩ :=
    exists_triangle_directions hp hp' (hJs.mono (prod_mono hballP Subset.rfl))
      (fun z hz q w => (hJn z (hballP hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
      (hu.2.1.mono hballP) hu.2.2 (exists_ne_of_isWhitneyTriangle htriple hu.1) hT
      isClosed_closure h1 h hξ₀ hab (hfred J x y v u hu Φ Ψ V₀ W₀ ρ R h ξ₀ hξ₀)
  set Y₀ : Fin m₀ → TriangleDirection V T := fun i =>
    ⟨ψ i, Z i, hZs i, fun q hq => hZ0 i q (subset_closure hq), hψs i, hψI i, hψc i, hψP i, hψ0 i⟩
  obtain ⟨-, h0, hJ, -, -, hder⟩ := triangleDirectionFamily_spec J Y₀
  obtain ⟨R', hsc⟩ := exists_isPuncturedCoeff_directionFamily hcoef h J Y₀
  have hsurj := hdir ψ Z (fun i => ⟨i, rfl, rfl⟩) _ _ R' h0 (congrArg Subtype.val hJ) hsc hder
  set f₀ := puncturedMap (hC := isSpaced_zero) (p := p)
    (triangleLead Φ fun r => (triangleDirectionFamily J Y₀ r).1)
    (triangleZero Φ fun r => (triangleDirectionFamily J Y₀ r).1)
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) hp hp' hsc.isOpen ρ
  have hmem : ((0 : EuclideanSpace ℝ (Fin m₀)), ξ₀) ∈
      puncturedDomain (p := p) (triangleDirectionDomain J Y₀) ρ := ⟨h0, hξ₀.exists_norm_le⟩
  have hι : ContinuousAt (fun ξ : PuncturedSections d isSpaced_zero p =>
      ((0 : EuclideanSpace ℝ (Fin m₀)), ξ)) ξ₀ :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hfd : ContinuousAt (fun ξ => fderiv ℝ f₀ (0, ξ)) ξ₀ :=
    (((Punctured.contDiffOn_puncturedMap hp hp' hsc).continuousOn_fderiv_of_isOpen hopen
      (by simp)).continuousAt (hopen.mem_nhds hmem)).comp_of_eq hι rfl
  have := finiteDimensional_ker_slice_triangleDirectionFamily hp hp' hcoef hfred h hu hξ₀ Y₀
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f₀ (0, ξ₀))
  have hO : ∀ᶠ ξ in 𝓝 ξ₀, Function.Surjective (fderiv ℝ f₀ (0, ξ)) :=
    hfd.eventually (eventually_surjective_of_closedComplemented hsurj
      (Submodule.ClosedComplemented.of_finiteDimensional _))
  have hnear := hsec J x y v u hup hu Φ Ψ V₀ W₀ ρ R h ξ₀ hξ₀ _ hO
  rw [nhds_prod_eq] at hnear
  refine ⟨Finset.univ.image Y₀, hnear.curry.self_of_nhds.mono fun w hw hwp hwt => ?_⟩
  obtain ⟨ξ, hξO, hξ, -⟩ := hw hwp hwt
  exact ⟨ξ, hξ, fun {m} Y hY => surjective_fderiv_triangleDirectionFamily_of_subset hp hp' hcoef
    h J (fun i => hY (Finset.mem_image_of_mem Y₀ (Finset.mem_univ i))) hξ.exists_norm_le hξO⟩

/-- **Null sets of singular parameters.**  Every triangle of a piece has a neighbourhood and
finitely many directions so that for all families in directions containing these the singular
parameters are null at every triangle of the piece near it. -/
theorem exists_finset_isNullSingularAt_triangle (hp : 2 < p) (hp' : p ≠ ⊤) (hT : 0 < T)
    (hfab : (torus a ∩ torus b).Finite) (hfbc : (torus b ∩ torus c).Finite)
    (hfac : (torus a ∩ torus c).Finite)
    (htriple : torus a ∩ torus b ∩ torus c = ∅) (hdisj : Disjoint (closure V) (torus a))
    (hcharts : HasTriangleCharts a b c B V g Jab Jbc Jac T p)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    {piece : TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y v,
      IsSmoothTriangle (torus a) (torus b) (torus c) K.1 x y v w)
    (hsec : HasNearbySections a b c B V g Jab Jbc Jac T p piece)
    (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : u ∈ piece J) :
    ∃ Ys : Finset (TriangleDirection V T), ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (Y : Fin m → TriangleDirection V T), ↑Ys ⊆ range Y → ∀ w ∈ piece J ∩ N,
        TR.IsNullSingularAt piece (fun K => IsRegularPieceTriangle a b c p K.1)
          (triangleDirectionFamily J Y) w := by
  obtain ⟨x, y, v, hd⟩ := hmem J u hu
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ₀, hξ₀⟩ := hcharts J x y v u hd
  obtain ⟨Ys, hev⟩ := exists_finset_surjective_triangle hp hp' hT htriple hdisj hcoef hfred hsec
    h hu hd hξ₀
  refine ⟨Ys, _, hev.and (eventually_vertices_eq hfab hfbc hfac hd.1), fun {m} Y hY w hw => ?_⟩
  obtain ⟨hwp, hsurj, hends⟩ := hw
  obtain ⟨x', y', v', hdw⟩ := hmem J w hwp
  obtain ⟨rfl, rfl, rfl⟩ := hends x' y' v' hdw.1
  obtain ⟨ξ, hξ, hs⟩ := hsurj hwp hdw
  exact isNullSingularAt_triangle_of_surjective hp hp' hfab hfbc hfac hcoef hfred hmem hsec h
    hwp hdw hξ Y (hs Y hY)

/-- **Generic regularity from the inputs.**  With chart families, coefficients, Fredholm
linearisations and nearby sections, over pieces that are compact and in which regularity
persists, a property that follows from regularity of all triangles of all pieces holds for a
generic family. -/
theorem holdsForGenericTriangleFamily_of_inputs
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : (torus a ∩ torus b).Finite) (hfbc : (torus b ∩ torus c).Finite)
    (hfac : (torus a ∩ torus c).Finite)
    (htriple : torus a ∩ torus b ∩ torus c = ∅) (hdisj : Disjoint (closure V) (torus a))
    {P : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (pieces : ∀ T : ℝ, ℕ → TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (hmem : ∀ T k K, ∀ w ∈ pieces T k K, ∃ x y v,
      IsSmoothTriangle (torus a) (torus b) (torus c) K.1 x y v w)
    (hcharts : ∀ T, 1 ≤ T → HasTriangleCharts a b c B V g Jab Jbc Jac T p)
    (hcoef : ∀ T, 1 ≤ T → HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    (hsec : ∀ T, 1 ≤ T → ∀ k, HasNearbySections a b c B V g Jab Jbc Jac T p (pieces T k))
    (hcpt : ∀ T, 1 ≤ T → ∀ k, TR.IsSeqCompactFamily (pieces T k))
    (hopen : ∀ T, 1 ≤ T → ∀ k,
      TR.IsRegularityOpen (pieces T k) fun K => IsRegularPieceTriangle a b c p K.1)
    (hP : ∀ T, 1 ≤ T → ∀ J : TriangleFamilySpace a b c B V g Jab Jbc Jac T,
      (∀ k, ∀ u ∈ pieces T k J, IsRegularPieceTriangle a b c p J.1 u) → P J.1) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P :=
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  holdsForGenericTriangleFamily_of_pieces hdab hdbc hab hbc hac pieces
    (IsRegularPieceTriangle a b c p) (Y := fun T => TriangleDirection V T)
    (fun _ J {_} y => triangleDirectionFamily J y)
    (fun _ _ J _ y => (triangleDirectionFamily_spec J y).2.2.1)
    (fun _ _ J _ y => (triangleDirectionFamily_spec J y).2.2.2.1) hcpt hopen
    (fun T hT k J _ hu => exists_finset_isNullSingularAt_triangle hp hp'
      (zero_lt_one.trans_le hT) hfab hfbc hfac htriple hdisj (hcharts T hT) (hcoef T hT)
      (hfred T hT) (hmem T k) (hsec T hT k) J hu) hP

end FloerAnalysis
