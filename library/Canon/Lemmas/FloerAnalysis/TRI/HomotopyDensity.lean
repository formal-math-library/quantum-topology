/-
Generic parameters of a perturbed path of families over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyMoved
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Regular pairs for generic parameters of a path

In a piece of the pairs of a time and a triangle of a perturbed path of families let every pair at
a time outside the interior of the interval be regular.  Then regularity of pairs is open in the
parameters of the perturbation, near every pair finitely many parameters make the singular
parameters null, and so, when countably many pieces are sequentially compact over the parameters,
the parameters at which all pairs of all of them are regular are dense (Ozsváth and Szabó, proof
of Proposition 8.13).

## Main definitions and results

* `FloerAnalysis.TriangleHomotopy.IsRegularPiecePair`: the regular pairs.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.isRegularityOpen_pairs`: openness.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.exists_finset_isNullSingularAt_pairs`: null sets.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.dense_regular_pairs`: density.
-/

open MeasureTheory Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.Continuation FloerAnalysis.FamilySpace

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

/-- **Regular parameters with a line.**  Near a zero at which the derivative of a map of a
parameter, a real number and a further variable is onto and at fixed parameter has finite
dimensional kernel, the parameters with a zero at which the derivative at fixed parameter is not
onto form a null set. -/
theorem exists_nhds_null_singular_parameters_line {P E L : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {D : Set ((P × ℝ) × E)}
    (hD : IsOpen D) {F : (P × ℝ) × E → L} (hF : ContDiffOn ℝ ∞ F D) {a₀ : P} {t₀ : ℝ} {e₀ : E}
    (hz₀ : ((a₀, t₀), e₀) ∈ D) (hsurj : Function.Surjective (fderiv ℝ F ((a₀, t₀), e₀)))
    (hker : FiniteDimensional ℝ
      (fderiv ℝ (fun w : ℝ × E => F ((a₀, w.1), w.2)) (t₀, e₀)).ker) :
    ∃ N ⊆ D, IsOpen N ∧ ((a₀, t₀), e₀) ∈ N ∧ μ {a | ∃ w : ℝ × E, ((a, w.1), w.2) ∈ N ∧
      F ((a, w.1), w.2) = 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun w : ℝ × E => F ((a, w.1), w.2)) w)} = 0 := by
  set e : (P × (ℝ × E)) ≃L[ℝ] (P × ℝ) × E := (ContinuousLinearEquiv.prodAssoc ℝ P ℝ E).symm
  have hsm : ContDiffOn ℝ ∞ (F ∘ e) (e ⁻¹' D) := hF.comp e.contDiff.contDiffOn fun z hz => hz
  have hdiff : ∀ z ∈ e ⁻¹' D, DifferentiableAt ℝ (F ∘ e) z := fun z hz =>
    (hsm.contDiffAt ((hD.preimage e.continuous).mem_nhds hz)).differentiableAt (by simp)
  have hslice : ∀ a w, (a, w) ∈ e ⁻¹' D →
      (fderiv ℝ (F ∘ e) (a, w)).comp (ContinuousLinearMap.inr ℝ P (ℝ × E)) =
        fderiv ℝ (fun w : ℝ × E => F ((a, w.1), w.2)) w := fun a w hw =>
    fderiv_comp_inr_eq_slice (hdiff _ hw)
  have hz : (a₀, (t₀, e₀)) ∈ e ⁻¹' D := hz₀
  have hs : Function.Surjective (fderiv ℝ (F ∘ e) (a₀, (t₀, e₀))) := by
    rw [((((hF.contDiffAt (hD.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt.comp
      (a₀, (t₀, e₀)) e.hasFDerivAt).fderiv)]
    exact hsurj.comp e.surjective
  have : FiniteDimensional ℝ ((fderiv ℝ (F ∘ e) (a₀, (t₀, e₀))).comp
      (ContinuousLinearMap.inr ℝ P (ℝ × E))).ker := by
    rw [hslice _ _ hz]
    exact hker
  obtain ⟨N, hN, hzN, hND, hnull⟩ :=
    exists_nhds_null_singular_parameters μ (hD.preimage e.continuous) hsm hz hs
  refine ⟨e.symm ⁻¹' N, fun z hz => by simpa using hND hz, hN.preimage e.symm.continuous,
    by simpa [e] using hzN, measure_mono_null ?_ hnull⟩
  rintro a ⟨w, hwN, hw0, hws⟩
  refine ⟨(a, w), ⟨hwN, hw0, ?_⟩, rfl⟩
  rw [hslice a w (hND hwN)]
  exact hws

namespace TriangleHomotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a₁ a₂ a₃ : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {T : ℝ} {m : ℕ} {J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace S d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (a₁ a₂ a₃) in
/-- A pair of a time and a triangle of a path that is regular, for some vertices. -/
def IsRegularPiecePair (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d))
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop :=
  ∃ x y v, IsWhitneyTriangle (torus a₁) (torus a₂) (torus a₃) x y v q.2 ∧
    IsRegularPathTriangle p F (torus a₁) (torus a₂) (torus a₃) x y v q.1 q.2

namespace IsPerturbation

variable [CompactSpace S]
  (H : IsPerturbation a₁ a₂ a₃ B V g Jab Jbc Jac T J Y δ h O) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hfab : (torus a₁ ∩ torus a₂).Finite) (hfbc : (torus a₂ ∩ torus a₃).Finite)
  (hfac : (torus a₁ ∩ torus a₃).Finite)
  (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
  (hfred : HasTriangleFredholm a₁ a₂ a₃ B V g Jab Jbc Jac T p)
  {piece : TriangleFamilySpace a₁ a₂ a₃ B V g Jab Jbc Jac T →
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y v,
    IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) K.1 x y v w)
  (hsec : HasNearbySections a₁ a₂ a₃ B V g Jab Jbc Jac T p piece)
  {P : (ℕ → Fin m → ℝ) → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  (hP : ∀ θ, ∀ q ∈ P θ,
    q.2 ∈ piece ⟨member J Y h θ q.1, H.isTriangleFamily_member θ q.1⟩)

include H hp hp' hcoef hfred

omit hp hp' hcoef [CompactSpace S] in
/-- At a triangle of a member the part in the section has finite dimensional kernel. -/
theorem finiteDimensional_ker_slice_member {θ : ℕ → Fin m → ℝ} {τ : ℝ}
    {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) (member J Y h θ τ) x y v u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {ξ : PuncturedSections d isSpaced_zero p} (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hd : DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)) (0, ξ)) :
    FiniteDimensional ℝ (fderiv ℝ (fun η => puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ)) (τ, η)) ξ).ker := by
  have e := (hfred ⟨member J Y h θ τ, H.isTriangleFamily_member θ τ⟩ x y v u hu Φ Ψ V₀ W₀ ρ R hc ξ
    hξ).finite_ker
  rw [fderiv_comp_inr_eq_slice hd] at e
  rw [show (fun η : PuncturedSections d isSpaced_zero p =>
      puncturedMap (hC := isSpaced_zero) (p := p) (triangleLead Φ (member J Y h θ))
        (triangleZero Φ (member J Y h θ)) (τ, η)) = fun η =>
      puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ) (0, η) from
      funext fun η => (puncturedMap_const Φ (member J Y h θ) τ 0 η).symm]
  exact e

omit hfred [CompactSpace S] in
/-- The equation of one member at a bounded section is differentiable. -/
theorem differentiableAt_const_member (θ : ℕ → Fin m → ℝ) (τ : ℝ)
    {x y v : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {ξ : PuncturedSections d isSpaced_zero p} (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)) (0, ξ) := by
  obtain ⟨R₀, hab⟩ := hcoef.exists_const hc
    ⟨member J Y h θ τ, H.isTriangleFamily_member θ τ⟩ 0
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ puncturedDomain (hC := isSpaced_zero) (p := p)
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ := ⟨mem_univ _, hξ⟩
  exact ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
      (by simp)

omit [CompactSpace S] in
/-- At a triangle of a member the derivative in the time and the section has finite dimensional
kernel. -/
theorem finiteDimensional_ker_member {θ : ℕ → Fin m → ℝ} {τ : ℝ}
    {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) (member J Y h θ τ) x y v u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {ξ : PuncturedSections d isSpaced_zero p} (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    FiniteDimensional ℝ (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ))) (τ, ξ)).ker := by
  obtain ⟨R₁, hab⟩ := H.exists_isPuncturedCoeff_member θ hcoef hc
  have hb := hξ.exists_norm_le
  have hdom : (τ, ξ) ∈ puncturedDomain (hC := isSpaced_zero) (p := p) (univ : Set ℝ) ρ :=
    ⟨mem_univ _, hb⟩
  have hd := ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
      (by simp)
  have hk := H.finiteDimensional_ker_slice_member hfred hu hc hξ
    (H.differentiableAt_const_member hp hp' hcoef θ τ hc hb)
  rw [← fderiv_comp_inr_eq_slice hd] at hk
  exact finiteDimensional_ker_of_comp_inr _

omit H hp hp' hcoef hfred [CompactSpace S] in
/-- At a fixed motion the joint equation is that of the moved path. -/
theorem jointMember_slice_eq (θ : ℕ → Fin m → ℝ) {n : ℕ} (ys : Fin n → ℕ × Fin m)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (a : EuclideanSpace ℝ (Fin n)) :
    (fun z : ℝ × PuncturedSections d isSpaced_zero p =>
      puncturedMap (hC := isSpaced_zero) (p := p) (triangleLead Φ (jointMember J Y h θ ys))
        (triangleZero Φ (jointMember J Y h θ ys)) ((a, z.1), z.2)) =
      puncturedMap (triangleLead Φ (member J Y h (movedFamily θ ys a)))
        (triangleZero Φ (member J Y h (movedFamily θ ys a))) :=
  funext fun z => (puncturedMap_const Φ (jointMember J Y h θ ys) (a, z.1) (0 : ℝ) z.2).symm.trans
    (puncturedMap_const Φ (member J Y h (movedFamily θ ys a)) z.1 0 z.2)

include hfab hfbc hfac hmem hsec hP

/-- **Regularity of pairs is open** in the parameters. -/
theorem isRegularityOpen_pairs :
    TR.IsRegularityOpen P fun θ => IsRegularPiecePair a₁ a₂ a₃ p (member J Y h θ) := by
  rintro θ θ₀ hθ q q₀ hq hq₀ hlim ⟨x, y, v, hW, hreg⟩
  obtain ⟨x₀, y₀, v₀, hd⟩ := hmem _ _ (hP θ₀ q₀ hq₀)
  obtain ⟨rfl, rfl, rfl⟩ := (eventually_vertices_eq hfab hfbc hfac hW).self_of_nhds x₀ y₀ v₀ hd.1
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, hc, ξ₀, hξ₀, -, hsurj⟩ := hreg
  have hb := hξ₀.exists_norm_le
  have hker := H.finiteDimensional_ker_slice_member hfred hd hc hξ₀
    (H.differentiableAt_const_member hp hp' hcoef θ₀ q₀.1 hc hb)
  obtain ⟨U₁, hU₁, O', hO', hsub⟩ := mem_nhds_prod_iff.1
    (H.eventually_surjective_fderiv_time hp hp' hcoef hc hb hker hsurj)
  have hpair : Tendsto (fun n => (θ n, (q n).1)) atTop (𝓝 (θ₀, q₀.1)) :=
    hθ.prodMk_nhds ((continuous_fst.tendsto q₀).comp hlim)
  have hu : Tendsto (fun n => (q n).2) atTop (𝓝 q₀.2) := (continuous_snd.tendsto q₀).comp hlim
  have hJ := ((H.continuous_member_subtype.tendsto (θ₀, q₀.1)).comp hpair).prodMk_nhds hu
  filter_upwards [hJ.eventually
      (hsec _ x₀ y₀ v₀ q₀.2 (hP θ₀ q₀ hq₀) hd Φ Ψ V₀ W₀ ρ R hc ξ₀ hξ₀ O' hO'),
    hpair.eventually_mem hU₁, hu.eventually (eventually_vertices_eq hfab hfbc hfac hW)]
    with n hn hnU hnv
  obtain ⟨x', y', v', hdn⟩ := hmem _ _ (hP (θ n) (q n) (hq n))
  obtain ⟨rfl, rfl, rfl⟩ := hnv x' y' v' hdn.1
  obtain ⟨ξ, hξO, hξ, hzero⟩ := hn (hP (θ n) (q n) (hq n)) hdn
  refine ⟨x', y', v', hdn.1, Φ, Ψ, V₀, W₀, ρ, R, hc, ξ, hξ, ?_, ?_⟩
  · rw [← puncturedMap_const Φ (member J Y h (θ n)) (q n).1 (0 : EuclideanSpace ℝ (Fin 0)) ξ]
    exact hzero
  · have hz : (((θ n, (q n).1) : (ℕ → Fin m → ℝ) × ℝ), ξ) ∈ U₁ ×ˢ O' := mk_mem_prod hnU hξO
    have hs := hsub hz
    simp only [mem_ofPred_eq] at hs
    exact hs

omit [CompactSpace S] in
/-- **Null sets of singular parameters at a pair** where moved parameters give an onto joint
derivative. -/
theorem isNullSingularAt_pairs_of_surjective {θ : ℕ → Fin m → ℝ}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hq : q ∈ P θ)
    {x y v : SymmetricProductSpace S d}
    (hu : IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) (member J Y h θ q.1) x y v q.2)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) q.2) {n : ℕ} (ys : Fin n → ℕ × Fin m)
    (hsurj : Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (jointMember J Y h θ ys)) (triangleZero Φ (jointMember J Y h θ ys)))
      ((0, q.1), ξ))) :
    TR.IsNullSingularAt P (fun θ => IsRegularPiecePair a₁ a₂ a₃ p (member J Y h θ))
      (movedFamily θ ys) q := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hb := hξ.exists_norm_le
  obtain ⟨R', hab⟩ := H.exists_isPuncturedCoeff_jointMember θ hcoef hc ys
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) (p := p) hp hp'
    (isOpen_univ (X := EuclideanSpace ℝ (Fin n) × ℝ)) ρ
  have hz₀ : (((0 : EuclideanSpace ℝ (Fin n)), q.1), ξ) ∈
      puncturedDomain (p := p) (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ρ := ⟨mem_univ _, hb⟩
  have hk := H.finiteDimensional_ker_member hp hp' hcoef hfred hu hc hξ
  obtain ⟨N, -, hN, hzN, hnull⟩ := exists_nhds_null_singular_parameters_line volume hopen
    (Punctured.contDiffOn_puncturedMap hp hp' hab) hz₀ hsurj (by
      rw [jointMember_slice_eq θ ys Φ 0, movedFamily_zero]
      exact hk)
  have hN' : {z : EuclideanSpace ℝ (Fin n) × (ℝ × PuncturedSections d isSpaced_zero p) |
      ((z.1, z.2.1), z.2.2) ∈ N} ∈ 𝓝 (0, (q.1, ξ)) :=
    (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto _).eventually_mem (hN.mem_nhds hzN)
  obtain ⟨U₁, hU₁, Q, hQ, hsub⟩ := mem_nhds_prod_iff.1 hN'
  obtain ⟨U₂, hU₂, O', hO', hsub'⟩ := mem_nhds_prod_iff.1 hQ
  have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ×
      (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) =>
        ((⟨member J Y h (movedFamily θ ys z.1) z.2.1,
          H.isTriangleFamily_member (movedFamily θ ys z.1) z.2.1⟩ :
            TriangleFamilySpace a₁ a₂ a₃ B V g Jab Jbc Jac T), z.2.2))
      (𝓝 (0, q)) (𝓝 (⟨member J Y h θ q.1, H.isTriangleFamily_member θ q.1⟩, q.2)) := by
    have hcm := H.continuous_member_subtype.comp
      (((continuous_movedFamily θ ys).comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd) : Continuous fun z : EuclideanSpace ℝ (Fin n) ×
          (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) =>
            (movedFamily θ ys z.1, z.2.1))
    refine (hcm.prodMk (continuous_snd.comp continuous_snd)).tendsto' (0, q) _ ?_
    simp [movedFamily_zero]
  obtain ⟨s, hs, M, hM, hsubM⟩ := mem_nhds_prod_iff.1
    (ht.eventually (hsec _ x y v q.2 (hP θ q hq) hu Φ Ψ V₀ W₀ ρ R hc ξ hξ O' hO'))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hU₁)
  refine ⟨M ∩ Prod.fst ⁻¹' U₂ ∩ Prod.snd ⁻¹' {w | ∀ x' y' v',
      IsWhitneyTriangle (torus a₁) (torus a₂) (torus a₃) x' y' v' w → x' = x ∧ y' = y ∧ v' = v},
    inter_mem (inter_mem hM (continuous_fst.continuousAt.preimage_mem_nhds hU₂))
      (continuous_snd.continuousAt.preimage_mem_nhds (eventually_vertices_eq hfab hfbc hfac hu.1)),
    ε, hε, measure_mono_null ?_ hnull⟩
  rintro a ⟨ha, w, ⟨hwP, ⟨hwM, hwU⟩, hwv⟩, hnot⟩
  obtain ⟨x', y', v', hw⟩ := hmem _ _ (hP _ w hwP)
  obtain ⟨rfl, rfl, rfl⟩ := hwv x' y' v' hw.1
  obtain ⟨has, haU⟩ := hball (mem_ball_zero_iff.2 ha)
  obtain ⟨η, hη, hwη, hzero⟩ := hsubM (mk_mem_prod has hwM) (hP _ w hwP) hw
  have hz : ((a, w.1), η) ∈ N :=
    hsub (mk_mem_prod haU (hsub' (mk_mem_prod hwU hη)))
  refine ⟨(w.1, η), hz, ?_, fun hs' => hnot
    ⟨x', y', v', hw.1, Φ, Ψ, V₀, W₀, ρ, R, hc, η, hwη, ?_, ?_⟩⟩
  · rw [← puncturedMap_const Φ (jointMember J Y h θ ys) (a, w.1)
      (0 : EuclideanSpace ℝ (Fin 0)) η]
    exact hzero
  · rw [← puncturedMap_const Φ (member J Y h (movedFamily θ ys a)) w.1
      (0 : EuclideanSpace ℝ (Fin 0)) η]
    exact hzero
  · rw [← jointMember_slice_eq θ ys Φ a]
    exact hs'

variable (hT : 0 < T) (htriple : torus a₁ ∩ torus a₂ ∩ torus a₃ = ∅) (hO : torus a₁ ⊆ O)
  (hcharts : HasTriangleCharts a₁ a₂ a₃ B V g Jab Jbc Jac T p)
  (hend : ∀ θ, ∀ q ∈ P θ,
    q.1 ∈ Ioo (0 : ℝ) 1 ∨ IsRegularPiecePair a₁ a₂ a₃ p (member J Y h θ) q)

include hT htriple hO hcharts hend

omit [CompactSpace S] hmem hsec hP hcharts in
/-- At a pair finitely many moved parameters make the joint derivative onto. -/
theorem exists_moved_surjective {θ : ℕ → Fin m → ℝ}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hq : q ∈ P θ)
    {x y v : SymmetricProductSpace S d}
    (hu : IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) (member J Y h θ q.1) x y v q.2)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) q.2) :
    ∃ Ys : Finset (ℕ × Fin m), ∀ {n : ℕ} (ys : Fin n → ℕ × Fin m), ↑Ys ⊆ range ys →
      Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ (jointMember J Y h θ ys)) (triangleZero Φ (jointMember J Y h θ ys)))
        ((0, q.1), ξ)) := by
  have hb := hξ.exists_norm_le
  rcases hend θ q hq with hτ | ⟨x', y', v', hW, hreg⟩
  · obtain ⟨Ys, hYs⟩ := H.exists_finset_surjective_fderiv θ q.1 hp hp' hcoef hfred hT hO hτ hu
      (exists_ne_of_isWhitneyTriangle htriple hu.1) hc hξ
    exact ⟨Ys, fun {n} ys hy =>
      H.surjective_jointMember_of_movedMember hp hp' θ hcoef hc hb (hYs n ys hy)⟩
  · obtain ⟨rfl, rfl, rfl⟩ :=
      (eventually_vertices_eq hfab hfbc hfac hW).self_of_nhds x y v hu.1
    refine ⟨∅, fun {n} ys _ => H.surjective_jointMember_of_member hp hp' θ hcoef hc ys hb ?_⟩
    exact (hreg.surjective hp hp'
      (fun Φ Ψ V W ρ R h => H.exists_isPuncturedCoeff_member θ hcoef h)
      (hu.2.1.mono fun z hz => ⟨ball_subset_closedBall hz,
        fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩) hc hξ).2

/-- **Near every pair finitely many parameters make the singular parameters null.** -/
theorem exists_finset_isNullSingularAt_pairs (θ : ℕ → Fin m → ℝ)
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hq : q ∈ P θ) :
    ∃ Ys : Finset (ℕ × Fin m), ∃ N ∈ 𝓝 q, ∀ {n : ℕ} (ys : Fin n → ℕ × Fin m),
      ↑Ys ⊆ range ys → ∀ w ∈ P θ ∩ N,
        TR.IsNullSingularAt P (fun θ => IsRegularPiecePair a₁ a₂ a₃ p (member J Y h θ))
          (movedFamily θ ys) w := by
  classical
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨x, y, v, hu⟩ := hmem _ _ (hP θ q hq)
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, hc, ξ₀, hξ₀⟩ := hcharts _ x y v q.2 hu
  obtain ⟨Ys, hYs⟩ := H.exists_moved_surjective hp hp' hfab hfbc hfac hcoef hfred hT
    htriple hO hend hq hu hc hξ₀
  set ys₀ : Fin Ys.card → ℕ × Fin m := fun i => (Ys.equivFin.symm i).1 with hys₀
  have hs₀ := hYs ys₀ fun z hz => ⟨Ys.equivFin ⟨z, hz⟩, by simp [hys₀]⟩
  have hb := hξ₀.exists_norm_le
  obtain ⟨R', hab⟩ := H.exists_isPuncturedCoeff_jointMember θ hcoef hc ys₀
  set f : (EuclideanSpace ℝ (Fin Ys.card) × ℝ) × PuncturedSections d isSpaced_zero p →
      Lp (Fin d → ℂ) p (puncturedMeasure {0}) :=
    puncturedMap (triangleLead Φ (jointMember J Y h θ ys₀))
      (triangleZero Φ (jointMember J Y h θ ys₀)) with hf
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) (p := p) hp hp'
    (isOpen_univ (X := EuclideanSpace ℝ (Fin Ys.card) × ℝ)) ρ
  have hmem₀ : (((0 : EuclideanSpace ℝ (Fin Ys.card)), q.1), ξ₀) ∈
      puncturedDomain (p := p) (univ : Set (EuclideanSpace ℝ (Fin Ys.card) × ℝ)) ρ :=
    ⟨mem_univ _, hb⟩
  have hι : Continuous fun z : ℝ × PuncturedSections d isSpaced_zero p =>
      (((0 : EuclideanSpace ℝ (Fin Ys.card)), z.1), z.2) := by fun_prop
  have hfd : ContinuousAt (fun z : ℝ × PuncturedSections d isSpaced_zero p =>
      fderiv ℝ f (((0 : EuclideanSpace ℝ (Fin Ys.card)), z.1), z.2)) (q.1, ξ₀) :=
    (((Punctured.contDiffOn_puncturedMap hp hp' hab).continuousOn_fderiv_of_isOpen hopen
      (by simp)).continuousAt (hopen.mem_nhds hmem₀)).comp_of_eq hι.continuousAt rfl
  have hk := H.finiteDimensional_ker_slice_member hfred hu hc hξ₀
    (H.differentiableAt_const_member hp hp' hcoef θ q.1 hc hb)
  have : FiniteDimensional ℝ ((fderiv ℝ f ((0, q.1), ξ₀)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin Ys.card) × ℝ)
        (PuncturedSections d isSpaced_zero p))).ker := by
    rw [fderiv_comp_inr_eq_slice (H.differentiableAt_jointMember hp hp' θ hcoef hc ys₀ hb _)]
    rw [show (fun η => f ((0, q.1), η)) = fun η => puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ)) (q.1, η) from
      funext fun η => puncturedMap_jointMember_zero θ ys₀ (q.1, η)]
    exact hk
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f ((0, q.1), ξ₀))
  obtain ⟨U₂, hU₂, O', hO', hsub⟩ := mem_nhds_prod_iff.1
    (hfd.eventually (eventually_surjective_of_closedComplemented hs₀
      (Submodule.ClosedComplemented.of_finiteDimensional _)))
  have ht : Tendsto (fun w : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) =>
      ((⟨member J Y h θ w.1, H.isTriangleFamily_member θ w.1⟩ :
        TriangleFamilySpace a₁ a₂ a₃ B V g Jab Jbc Jac T), w.2)) (𝓝 q)
      (𝓝 (⟨member J Y h θ q.1, H.isTriangleFamily_member θ q.1⟩, q.2)) :=
    ((H.continuous_member_subtype.comp (continuous_const.prodMk continuous_fst)).prodMk
      continuous_snd).tendsto q
  refine ⟨Ys, _, inter_mem (inter_mem
    (ht.eventually (hsec _ x y v q.2 (hP θ q hq) hu Φ Ψ V₀ W₀ ρ R hc ξ₀ hξ₀ O' hO'))
    ((continuous_fst.tendsto q).eventually_mem hU₂))
    ((continuous_snd.tendsto q).eventually (eventually_vertices_eq hfab hfbc hfac hu.1)),
    fun {n} ys hy w hw => ?_⟩
  obtain ⟨hwP, ⟨hwsec, hwU⟩, hwv⟩ := hw
  obtain ⟨x', y', v', hdw⟩ := hmem _ _ (hP θ w hwP)
  obtain ⟨rfl, rfl, rfl⟩ := hwv x' y' v' hdw.1
  obtain ⟨ξ, hξO, hξ, -⟩ := hwsec (hP θ w hwP) hdw
  exact H.isNullSingularAt_pairs_of_surjective hp hp' hfab hfbc hfac hcoef hfred hmem hsec hP
    hwP hdw hc hξ ys (H.surjective_jointMember_of_subset hp hp' θ hcoef hc
      (fun i => hy (Finset.coe_mem _)) hξ.exists_norm_le (hsub (mk_mem_prod hwU hξO)))

omit hmem hsec hP hend in
/-- **The parameters at which all pairs of all pieces are regular are dense.** -/
theorem dense_regular_pairs
    {pieces : ℕ → TriangleFamilySpace a₁ a₂ a₃ B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {pairs : ℕ → (ℕ → Fin m → ℝ) →
      Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    (hmems : ∀ k K, ∀ w ∈ pieces k K, ∃ x y v,
      IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) K.1 x y v w)
    (hsecs : ∀ k, HasNearbySections a₁ a₂ a₃ B V g Jab Jbc Jac T p (pieces k))
    (hPs : ∀ k θ, ∀ q ∈ pairs k θ,
      q.2 ∈ pieces k ⟨member J Y h θ q.1, H.isTriangleFamily_member θ q.1⟩)
    (hcpt : ∀ k, TR.IsSeqCompactFamily (pairs k))
    (hends : ∀ k θ, ∀ q ∈ pairs k θ,
      q.1 ∈ Ioo (0 : ℝ) 1 ∨ IsRegularPiecePair a₁ a₂ a₃ p (member J Y h θ) q) :
    Dense {θ : ℕ → Fin m → ℝ |
      ∀ k, ∀ q ∈ pairs k θ, IsRegularPiecePair a₁ a₂ a₃ p (member J Y h θ) q} := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S d)
  set G : ℕ → Set (ℕ → Fin m → ℝ) := fun k =>
    {θ | ∀ q ∈ pairs k θ, IsRegularPiecePair a₁ a₂ a₃ p (member J Y h θ) q}
  have hG : ∀ k, IsOpen (G k) ∧ Dense (G k) := fun k =>
    ⟨TR.isOpen_setOf_forall_regular (hcpt k)
      (H.isRegularityOpen_pairs hp hp' hfab hfbc hfac hcoef hfred (hmems k) (hsecs k) (hPs k)),
    TR.dense_setOf_forall_regular (hcpt k) (fun θ {n} ys => movedFamily θ (n := n) ys)
      (fun θ _ ys => movedFamily_zero θ ys)
      (fun θ _ ys => (continuous_movedFamily θ ys).continuousAt)
      fun θ q hq => H.exists_finset_isNullSingularAt_pairs hp hp' hfab hfbc hfac hcoef hfred
        (hmems k) (hsecs k) (hPs k) hT htriple hO hcharts (hends k) θ hq⟩
  exact (dense_iInter_of_isOpen (fun k => (hG k).1) fun k => (hG k).2).mono
    fun θ hθ k q hq => (show ∀ q ∈ pairs k θ, _ from mem_iInter.1 hθ k) q hq

end IsPerturbation

end TriangleHomotopy

end FloerAnalysis
