/-
The fibre integral of a glued state against the state of the glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.GaugeFixingChange
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ResidualShape
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.UnipotentSolution
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Average
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.ExactVectors
import Canon.Lemmas.FieldTheory.BVBFV.Glued.AdaptedIdentification
import Canon.Lemmas.FieldTheory.BVBFV.Glued.FibreKernel
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedKernels
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedSolution
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ReversedFrame

/-!
# Comparison of the glued state with the state of the glued manifold

The exponential of the exponent of the fibre integral of a glued state is cohomologous to the
exponential of the action of any gauge fixing of the glued manifold.

Route: a unipotent change moves the identification to an adapted one.  The average of the
exponents of a frame and of its reversal has as boundary part that of a kernel, its linear terms
have the periods of the representatives on the glued manifold, and it has period vectors for all
closed forms, so the comparison by period vectors applies.

## Main results

* `BVBFV.BoundaryGluing.areCohomologous_fibreExponent_gluedExponent`
* `BVBFV.BoundaryGluing.areEquivalent_fibreExponent_gluedExponent`
-/

open scoped Manifold ContDiff
open Module Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A frame adapted to an embedding is adapted to the embedding after a change of its source. -/
theorem IsAdapted.comp_source {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀}
    {e f : Fin m → Σ g, V g} {v : GradedBasis V} (h : IsAdapted b Φ L u e f v)
    (W : ∀ g, V₀ g ≃ₗ[ℝ] V₀ g) :
    IsAdapted b (fun g => (Φ g).comp (W g).toLinearMap) L
      (fun g => (u g).map (W g).symm) e f v where
  mem := h.mem
  span_eq := h.span_eq
  orth r := by
    simpa only [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top] using h.orth r
  dual := h.dual
  range_iff k x := (h.range_iff k x).trans (or_congr (exists_congr fun i => by simp) Iff.rfl)

/-- A residual field fixed by the sign change has no part of the second kind. -/
theorem snd_eq_zero_iff_classReversal {g : ℤ} (v : ResidualFields P g) :
    v.2 = 0 ↔ classReversal P g v = v := by
  refine ⟨fun h => Prod.ext rfl (show -v.2 = v.2 by rw [h, neg_zero]), fun h => ?_⟩
  have h2 : -v.2 = v.2 := congrArg Prod.snd h
  have h3 : (2 : ℝ) • v.2 = 0 := by
    nth_rw 1 [two_smul, ← h2]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- A residual field reversed by the sign change has no part of the first kind. -/
theorem fst_eq_zero_iff_classReversal {g : ℤ} (v : ResidualFields P g) :
    v.1 = 0 ↔ classReversal P g v = -v := by
  refine ⟨fun h => Prod.ext (show v.1 = -v.1 by rw [h, neg_zero]) rfl, fun h => ?_⟩
  have h2 : v.1 = -v.1 := congrArg Prod.fst h
  have h3 : (2 : ℝ) • v.1 = 0 := by
    nth_rw 1 [two_smul, h2]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- A closed field of `∂₂M` has vanishing boundary derivative. -/
theorem apply_boundaryDerivative_bField {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] {q : ℕ} (ψ : formsOn P P.bPart q)
    (hψ : Manifold.extDeriv (𝓡 n) ψ.1 = 0) :
    ∀ z ∈ (boundaryDerivative (V := V) P).apply
      (⟨Sum.inr (Sum.inr q), ψ⟩ : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point),
      z.2 = 0 := by
  intro z hz
  simp only [GradedMap.apply, boundaryDerivative, List.map_cons, List.map_nil,
    List.mem_singleton] at hz
  subst hz
  have h0 : formsOnDeriv P P.bPart P.isClopen_aPart.compl q ψ = 0 := Subtype.ext hψ
  show (((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) •
    formsOnDeriv P P.bPart P.isClopen_aPart.compl q) ψ = 0
  rw [LinearMap.smul_apply, h0, smul_zero]

/-- A closed field of `∂₁M` has vanishing boundary derivative. -/
theorem apply_boundaryDerivative_aField {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] {r : ℕ} (φ : formsOn P P.aPart r)
    (hφ : Manifold.extDeriv (𝓡 n) φ.1 = 0) :
    ∀ z ∈ (boundaryDerivative (V := V) P).apply
      (⟨Sum.inr (Sum.inl r), φ⟩ : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point),
      z.2 = 0 := by
  intro z hz
  simp only [GradedMap.apply, boundaryDerivative, List.map_cons, List.map_nil,
    List.mem_singleton] at hz
  subst hz
  have h0 : formsOnDeriv P P.aPart P.isClopen_aPart r φ = 0 := Subtype.ext hφ
  show (((((1 : ℤ) - r).negOnePow : ℤˣ) : ℤ) • formsOnDeriv P P.aPart P.isClopen_aPart r) φ = 0
  rw [LinearMap.smul_apply, h0, smul_zero]

/-- The derivative of an average of two fibre exponents along the source. -/
theorem insertion_average_fibreExponent {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
    {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {m : ℕ}
    {e e' : Fin m → Σ g, V g} {q q' : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ}
    (hS : S ∈ formalFunctionals _ ℂ) (h2 : ∀ l, l.length ≠ 2 → S l = 0) (hdeg : HasDegree 0 S)
    (hħ : ħ ≠ 0) (hdet : q.det ≠ 0) (hdet' : q'.det ≠ 0)
    (hqS : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = Complex.I / ħ * (q r s : ℂ))
    (hqS' : ∀ r s, S [leftPoint B (e' r).2, leftPoint B (e' s).2] = Complex.I / ħ * (q' r s : ℂ))
    (hrad : ∀ g (z : V g) h (x : V₀ h), S [leftPoint B z, leftPoint B (Φ h x)] = 0)
    {g : ℤ} (x : V₀ g) :
    insertion (leftPoint B x)
        ((1 / 2 : ℂ) • (fibreExponent S Φ e q ħ + fibreExponent S Φ e' q' ħ)) =
      sourceFunctional S Φ (Φ g x) := by
  funext l
  show (1 / 2 : ℂ) * (fibreExponent S Φ e q ħ (leftPoint _ x :: l) +
    fibreExponent S Φ e' q' ħ (_ :: l)) = _
  rw [show fibreExponent S Φ e q ħ (leftPoint _ x :: l) = sourceFunctional S Φ (Φ g x) l from
      congrFun (insertion_fibreExponent hS h2 hdeg hħ hdet hqS x fun r => hrad _ _ g x) l,
    show fibreExponent S Φ e' q' ħ (leftPoint _ x :: l) = sourceFunctional S Φ (Φ g x) l from
      congrFun (insertion_fibreExponent hS h2 hdeg hħ hdet' hqS' x fun r => hrad _ _ g x) l]
  ring

namespace BoundaryGluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁)
  (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)

include hb₁ hb₂ in
/-- Vectors which differ by a boundary of the differential of the seam agree on closed fields. -/
theorem gluedExponent_congr_closed {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D) {g : ℤ}
    {v w : PairResidual P₁ P₂ g} (h : v - w ∈ LinearMap.range (D (g + 1) g))
    {y : (gluedFields G).Point}
    (hy : ∀ z ∈ (boundaryDerivative (V := PairResidual P₁ P₂) P).apply y, z.2 = 0) :
    G.gluedExponent G₁ G₂ hħ [leftPoint _ v, y] = G.gluedExponent G₁ G₂ hħ [leftPoint _ w, y] := by
  obtain ⟨u, hu⟩ := h
  have hS := G.isSolution_gluedExponent G₁ G₂ hħ hb₁ hb₂
  have h0 := hS.apply_differential_closed
    (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic) hħ
    (fun g k x z => G.gluedExponent_residual G₁ G₂ hħ x z) hD (k := g) u hy
  rw [hu, pair_leftPoint_sub hS.mem] at h0
  exact sub_eq_zero.1 h0

variable {Φ Φ₀ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D)
  (hrad : ∀ g (v : PairResidual P₁ P₂ g) h (x : ResidualFields P h),
    G.gluedExponent G₁ G₂ hħ [leftPoint _ v, leftPoint _ (Φ h x)] = 0)
  (hdiff : ∀ g x, Φ g x - Φ₀ g x ∈ LinearMap.range (D (g + 1) g))

include hb₁ hb₂ hD hrad hdiff in
/-- **The derivative along a class relative to `∂₁M`** for an identification which differs from an
adapted one by boundaries: the functional of a form with the periods of a representative. -/
theorem exists_linearB_identification (hkind : ∀ g v, v.2 = 0 → (Φ g v).1.2 = 0 ∧ (Φ g v).2.2 = 0)
    {p : ℕ} (α' : P.closedA p)
    (hper : IsPeriodVector (P := P) (V := PairResidual P₁ P₂) ħ (G.gluedExponent G₁ G₂ hħ)
      (0 : formsOn P P.aPart p) α'.1.1 (Φ₀ _ (residualA P p (P.classA p α')))) :
    ∃ α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) α ∧ (∀ x ∉ P.bPart, α x = 0) ∧
      sourceFunctional (G.gluedExponent G₁ G₂ hħ) Φ (Φ _ (residualA P p (P.classA p α'))) =
        (Complex.I / ħ) • linearB (ResidualFields P) α ∧
      ∀ {q : ℕ} (ψ : formsOn P P.bPart q), q + p = n → Manifold.extDeriv (𝓡 n) ψ.1 = 0 →
        boundaryWedgeIntegral ψ.1 α = (-1) ^ (1 + p + n * p) * boundaryWedgeIntegral ψ.1
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl α'.1.1) := by
  set a := residualA P p (P.classA p α')
  have hS := G.isSolution_gluedExponent G₁ G₂ hħ hb₁ hb₂
  obtain ⟨hk₁, hk₂⟩ := hkind _ a rfl
  obtain ⟨p₀, α₀, hs₀, hz₀, hdeg, hα₀⟩ :=
    G.exists_linearB_gluedExponent G₁ G₂ hħ (Φ _ a) hk₁ hk₂
  obtain ⟨α, hs, hz, hα⟩ : ∃ α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) α ∧ (∀ x ∉ P.bPart, α x = 0) ∧
      ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
        G.gluedExponent G₁ G₂ hħ [leftPoint _ (Φ _ a), ⟨Sum.inr j, w⟩] =
          Complex.I / ħ * linearB (PairResidual P₁ P₂) α [⟨Sum.inr j, w⟩] := by
    rcases hdeg with hp | hv
    · obtain rfl : p₀ = p := by omega
      exact ⟨α₀, hs₀, hz₀, hα₀⟩
    · refine ⟨0, isSmoothForm_zero, fun _ _ => rfl, fun j w => ?_⟩
      rw [hv, show G.gluedExponent G₁ G₂ hħ [leftPoint _ (0 : PairResidual P₁ P₂ (1 - (p : ℤ))),
        ⟨Sum.inr j, w⟩] = 0 from apply_zero_entry hS.mem [] _ rfl]
      have h0 : ∀ {r : ℕ} (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ),
          boundaryWedgeIntegral θ (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ) = 0 :=
        fun θ => BoundaryKernel.integral_eq_zero _ fun _ =>
          BoundaryKernel.wedgeForms_eq_zero_right rfl
      rcases j with j | j <;> simp [linearB, h0]
  refine ⟨α, hs, hz, sourceFunctional_eq_linearB hS.length (hrad _ _) hα, fun {q} ψ hq hψ => ?_⟩
  have hy : ∀ z ∈ (boundaryDerivative (V := PairResidual P₁ P₂) P).apply
      (⟨Sum.inr (Sum.inr q), ψ⟩ : (gluedFields G).Point), z.2 = 0 :=
    apply_boundaryDerivative_bField ψ hψ
  have hval := (hα (Sum.inr q) ψ).symm.trans
    (G.gluedExponent_congr_closed G₁ G₂ hħ hb₁ hb₂ hD (hdiff _ a) hy)
  have h2 := hper.2 q hq ψ hψ
  rw [show G.gluedExponent G₁ G₂ hħ [⟨Sum.inr (Sum.inr q), ψ⟩,
      ⟨Sum.inr (Sum.inl p), (0 : formsOn P P.aPart p)⟩] = 0 from
    apply_zero_entry hS.mem [_] [] rfl, zero_add] at h2
  rw [show G.gluedExponent G₁ G₂ hħ [leftPoint _ (Φ₀ _ a), ⟨Sum.inr (Sum.inr q), ψ⟩] = _ from
    hS.mem.2.2 [] [] _ _] at hval
  have hc : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  rw [← GaugeFixing.koszulSign_residual_bField hq, mul_assoc]
  refine Complex.ofReal_injective (mul_left_cancel₀ hc (hval.trans ?_))
  rw [show G.gluedExponent G₁ G₂ hħ ([] ++ ⟨Sum.inr (Sum.inr q), ψ⟩ ::
    [leftPoint (boundaryFields P) (Φ₀ _ a)]) = _ from h2]
  simp only [koszulSign, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, pow_add]
  change ((((1 : ℤ) - p) * ((n : ℤ) - 1 - q)).negOnePow : ℂ) * _ = _
  ring

include hb₁ hb₂ hD hrad hdiff in
/-- **The derivative along a class relative to `∂₂M`** for an identification which differs from an
adapted one by boundaries. -/
theorem exists_linearA_identification (hkind : ∀ g v, v.1 = 0 → (Φ g v).1.1 = 0 ∧ (Φ g v).2.1 = 0)
    {k : ℕ} (β' : P.closedB k)
    (hper : ∀ (r : ℕ) (φ : formsOn P P.aPart r), k + r = n → Manifold.extDeriv (𝓡 n) φ.1 = 0 →
      G.gluedExponent G₁ G₂ hħ [leftPoint (boundaryFields P)
          (Φ₀ _ (residualB P k (P.classB k β'))), ⟨Sum.inr (Sum.inl r), φ⟩] =
        Complex.I / ħ * (((-1 : ℝ) ^ (n + 1 + k * (1 + r)) * boundaryWedgeIntegral
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β'.1.1) φ.1 : ℝ) : ℂ)) :
    ∃ β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) β ∧ (∀ x ∉ P.aPart, β x = 0) ∧
      sourceFunctional (G.gluedExponent G₁ G₂ hħ) Φ (Φ _ (residualB P k (P.classB k β'))) =
        (Complex.I / ħ) • linearA (ResidualFields P) β ∧
      ∀ {r : ℕ} (φ : formsOn P P.aPart r), k + r = n → Manifold.extDeriv (𝓡 n) φ.1 = 0 →
        boundaryWedgeIntegral β φ.1 = (-1) ^ (n + 1 + k * n) * boundaryWedgeIntegral
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β'.1.1) φ.1 := by
  set y := residualB P k (P.classB k β')
  have hS := G.isSolution_gluedExponent G₁ G₂ hħ hb₁ hb₂
  obtain ⟨hk₁, hk₂⟩ := hkind _ y rfl
  obtain ⟨q₀, β₀, hs₀, hz₀, hdeg, hβ₀⟩ :=
    G.exists_linearA_gluedExponent G₁ G₂ hħ (Φ _ y) hk₁ hk₂
  obtain ⟨β, hs, hz, hβ⟩ : ∃ β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) β ∧ (∀ x ∉ P.aPart, β x = 0) ∧
      ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
        G.gluedExponent G₁ G₂ hħ [leftPoint _ (Φ _ y), ⟨Sum.inr j, w⟩] =
          Complex.I / ħ * linearA (PairResidual P₁ P₂) β [⟨Sum.inr j, w⟩] := by
    rcases hdeg with hq | hv
    · obtain rfl : q₀ = k := by omega
      exact ⟨β₀, hs₀, hz₀, hβ₀⟩
    · refine ⟨0, isSmoothForm_zero, fun _ _ => rfl, fun j w => ?_⟩
      rw [hv, show G.gluedExponent G₁ G₂ hħ
        [leftPoint _ (0 : PairResidual P₁ P₂ ((n : ℤ) - 1 - k)), ⟨Sum.inr j, w⟩] = 0 from
          apply_zero_entry hS.mem [] _ rfl]
      have h0 : ∀ {r : ℕ} (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ),
          boundaryWedgeIntegral (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) θ = 0 :=
        fun θ => BoundaryKernel.integral_eq_zero _ fun _ =>
          BoundaryKernel.wedgeForms_eq_zero_left rfl
      rcases j with j | j <;> simp [linearA, h0]
  refine ⟨β, hs, hz, sourceFunctional_eq_linearA hS.length (hrad _ _) hβ, fun {r} φ hr hφ => ?_⟩
  have hval := ((hβ (Sum.inl r) φ).symm.trans
    (G.gluedExponent_congr_closed G₁ G₂ hħ hb₁ hb₂ hD (hdiff _ y)
      (apply_boundaryDerivative_aField φ hφ))).trans (hper r φ hr hφ)
  have hc : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have h3 := Complex.ofReal_injective (mul_left_cancel₀ hc hval)
  rw [h3]
  refine congrArg (· * _) ?_
  subst hr
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k + r + 1 + k * (k + r))]
  congr 1
  have := Nat.even_mul_succ_self k
  simp [Nat.add_mod, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [h, h']

/-- **The boundary part of the average of the exponents of a frame and of its reversal** is that
of a kernel. -/
theorem exists_kernel_average {m : ℕ} {e : Fin m → Σ g, PairResidual P₁ P₂ g}
    (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)
    (hS : IsSolution (pairForm b₁ b₂) ħ (G.gluedExponent G₁ G₂ hħ))
    {q : Matrix (Fin m) (Fin m) ℝ} (hdet : q.det ≠ 0)
    (hqS : ∀ r s, G.gluedExponent G₁ G₂ hħ [leftPoint _ (e r).2, leftPoint _ (e s).2] =
      Complex.I / ħ * (q r s : ℂ))
    (hqS' : ∀ r s, G.gluedExponent G₁ G₂ hħ [leftPoint _ (pairReversal P₁ P₂ _ (e r).2),
      leftPoint _ (pairReversal P₁ P₂ _ (e s).2)] = Complex.I / ħ * ((-q) r s : ℂ)) :
    ∃ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm ((𝓡 n).prod (𝓡 n)) k ∧ (∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0) ∧
      ∀ (j j' : (boundaryFields P).Index) (x : (boundaryFields P).space j)
        (y : (boundaryFields P).space j'),
        ((1 / 2 : ℂ) • (fibreExponent (G.gluedExponent G₁ G₂ hħ) Φ e q ħ +
          fibreExponent (G.gluedExponent G₁ G₂ hħ) Φ
            (fun r => ⟨(e r).1, pairReversal P₁ P₂ _ (e r).2⟩) (-q) ħ))
          [⟨Sum.inr j, x⟩, ⟨Sum.inr j', y⟩] = Complex.I / ħ *
            kernelTermFunctional (ResidualFields P) k [⟨Sum.inr j, x⟩, ⟨Sum.inr j', y⟩] := by
  obtain ⟨k₀, hk₀, hk₀0, hk₀S⟩ := G.exists_gluedKernel G₁ G₂ hħ
  choose eA eB heA heB hsplit hJsplit using fun r => exists_kinds_pairReversal (e r).2
  choose pA αA hαA hαA0 hαAd hαAS using fun r =>
    G.exists_linearB_gluedExponent G₁ G₂ hħ (eA r) (heA r).1 (heA r).2
  choose pB βB hβB hβB0 hβBd hβBS using fun r =>
    G.exists_linearA_gluedExponent G₁ G₂ hħ (eB r) (heB r).1 (heB r).2
  have hframe : (fun r => ⟨(e r).1, pairReversal P₁ P₂ _ (e r).2⟩ :
      Fin m → Σ g, PairResidual P₁ P₂ g) = fun r => ⟨(e r).1, eA r - eB r⟩ :=
    funext fun r => by rw [hJsplit r]
  refine ⟨fibreKernel k₀ q αA βB, isSmoothForm_fibreKernel hαA hβB hk₀,
    fun z hz => fibreKernel_eq_zero hz hk₀0 hαA0 hβB0, fun j j' x y => ?_⟩
  rw [hframe]
  exact fibreExponent_average_boundary hS.mem hS.length hS.degree hħ hdet hqS
    (fun r s => by rw [← hJsplit r, ← hJsplit s]; exact hqS' r s) hsplit hαA hβB hk₀ hαAS hβBS
    hk₀S j j' x y

variable {L L' : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)} {m : ℕ}
  {u u' : GradedBasis (ResidualFields P)} {e f f' : Fin m → Σ g, PairResidual P₁ P₂ g}
  {v v' : GradedBasis (PairResidual P₁ P₂)}

include hb₁ hb₂ hD hrad hdiff in
/-- **The comparison for an identification which differs from an adapted one by boundaries.** -/
theorem areCohomologous_fibreExponent_of_adapted (hb : IsResidualPairing P b)
    (hΦb : ∀ g h x y, pairForm b₁ b₂ g h (Φ g x) (Φ h y) = b g h x y)
    (hkA : ∀ g v, v.2 = 0 → (Φ g v).1.2 = 0 ∧ (Φ g v).2.2 = 0)
    (hkB : ∀ g v, v.1 = 0 → (Φ g v).1.1 = 0 ∧ (Φ g v).2.1 = 0)
    (hperA : ∀ (p : ℕ) (α : P.closedA p), IsPeriodVector (P := P) (V := PairResidual P₁ P₂) ħ
      (G.gluedExponent G₁ G₂ hħ) (0 : formsOn P P.aPart p) α.1.1
      (Φ₀ _ (residualA P p (P.classA p α))))
    (hperB : ∀ (k : ℕ) (β : P.closedB k) (r : ℕ) (φ : formsOn P P.aPart r), k + r = n →
      Manifold.extDeriv (𝓡 n) φ.1 = 0 → G.gluedExponent G₁ G₂ hħ [leftPoint (boundaryFields P)
          (Φ₀ _ (residualB P k (P.classB k β))), ⟨Sum.inr (Sum.inl r), φ⟩] =
        Complex.I / ħ * (((-1 : ℝ) ^ (n + 1 + k * (1 + r)) * boundaryWedgeIntegral
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β.1.1) φ.1 : ℝ) : ℂ))
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    (had : IsAdapted (pairForm b₁ b₂) Φ L u e f v)
    (hLJ : IsLagrangianIn (pairForm b₁ b₂) L'
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hadJ : IsAdapted (pairForm b₁ b₂) Φ L' u'
      (fun r => ⟨(e r).1, pairReversal P₁ P₂ _ (e r).2⟩) f' v')
    (G₀ : GaugeFixing P) {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) :
    AreCohomologous b ħ (perturbativeState G₀ ħ T) fun a => T a •
      exp (fibreExponent (G.gluedExponent G₁ G₂ hħ) Φ e
        (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ) := by
  classical
  let S := G.gluedExponent G₁ G₂ hħ
  have hpf := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have hS := G.isSolution_gluedExponent G₁ G₂ hħ hb₁ hb₂
  have hker : ∀ g k (x : ResidualFields P g) (z : PairResidual P₁ P₂ k),
      S [leftPoint _ (Φ g x), leftPoint _ z] = 0 := fun g k x z =>
    (hS.mem.2.2 [] [] _ _).trans (mul_eq_zero_of_right _ (hrad k z g x))
  have hres : ∀ g k (x : PairResidual P₁ P₂ g) (y : PairResidual P₁ P₂ k),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
        Complex.I / ħ * (G.seamBilin g k x y : ℂ) := fun g k x y =>
    (G.gluedExponent_residual G₁ G₂ hħ x y).trans
      (congrArg (fun t : ℝ => Complex.I / (ħ : ℂ) * (t : ℂ)) (G.seamForm_eq G₁ G₂ g k x y))
  have hndB : ∀ g, ∀ x ∈ L g, (∀ k, ∀ y ∈ L k, G.seamBilin g k x y = 0) → x = 0 :=
    fun g x hx h => hnd g x hx fun k y hy => (G.seamForm_eq G₁ G₂ g k x y).trans (h k y hy)
  let q : Matrix (Fin m) (Fin m) ℝ := fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2
  have hdet : q.det ≠ 0 := hS.det_fibreMatrix_ne_zero hħ hres had hndB
  have hq : ∀ r s, q r s = G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2 := fun _ _ => rfl
  let e' : Fin m → Σ g, PairResidual P₁ P₂ g :=
    fun r => ⟨(e r).1, pairReversal P₁ P₂ _ (e r).2⟩
  have hq' : ∀ r s, (-q) r s = G.seamBilin (e' r).1 (e' s).1 (e' r).2 (e' s).2 := fun r s =>
    (G.seamBilin_classReversal (e r).1 (e s).1 (e r).2 (e s).2).symm
  have hdet' : (-q).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hdet
  have hqS : ∀ r s, S [leftPoint _ (e r).2, leftPoint _ (e s).2] = Complex.I / ħ * (q r s : ℂ) :=
    fun r s => hres _ _ _ _
  have hqS' : ∀ r s,
      S [leftPoint _ (e' r).2, leftPoint _ (e' s).2] = Complex.I / ħ * ((-q) r s : ℂ) :=
    fun r s => (hres _ _ _ _).trans
      (congrArg (fun t : ℝ => Complex.I / (ħ : ℂ) * (t : ℂ)) (hq' r s).symm)
  have hA := hS.average_fibreExponent hpf hb.isOddSymplectic hΦb hL hLJ hħ hres hker had hadJ
    hdet hq hdet' hq'
  let A := (1 / 2 : ℂ) • (fibreExponent S Φ e q ħ + fibreExponent S Φ e' (-q) ħ)
  have hins : ∀ g (x : ResidualFields P g),
      insertion (leftPoint (boundaryFields P) x) A = sourceFunctional S Φ (Φ g x) := fun g x =>
    insertion_average_fibreExponent hS.mem hS.length hS.degree hħ hdet hdet' hqS hqS' hrad x
  have hcrit : ∀ g (x : ResidualFields P g) k (z : ResidualFields P k),
      A [leftPoint _ x, leftPoint _ z] = 0 := fun g x k z =>
    (congrFun (hins g x) [leftPoint _ z]).trans (hrad _ _ k z)
  have hc : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  -- the linear terms
  have hlinB : ∀ p (a : P.cohomologyA p), ∃ α ∈ supportedCocycles (a := n) P.bPart p,
      insertion (leftPoint (boundaryFields P) (residualA P p a)) A =
        (Complex.I / (ħ : ℂ)) • linearB (ResidualFields P) α ∧
      ∀ {r : ℕ} (θ : formsOn P P.bPart r), r + p = n → Manifold.extDeriv (𝓡 n) θ.1 = 0 →
        boundaryWedgeIntegral θ.1 α = (-1) ^ (1 + p + n * p) * boundaryWedgeIntegral θ.1
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G₀.repA p a).1.1) := by
    intro p a
    obtain ⟨α, hs, hz, hsrc, hp⟩ := G.exists_linearB_identification G₁ G₂ hħ hb₁ hb₂ hD hrad
      hdiff hkA (G₀.repA p a) (hperA p _)
    have hi := (hins _ (residualA P p a)).trans ((congrArg
      (fun z => sourceFunctional S Φ (Φ _ (residualA P p z))) (G₀.classA_repA p a)).symm.trans hsrc)
    exact ⟨α, mem_supportedCocycles_of_linearB hb.isOddSymplectic hħ hA (hcrit _ _) hs hz hc hi,
      hi, hp⟩
  have hlinA : ∀ k (c : P.cohomologyB k), ∃ β ∈ supportedCocycles (a := n) P.aPart k,
      insertion (leftPoint (boundaryFields P) (residualB P k c)) A =
        (Complex.I / (ħ : ℂ)) • linearA (ResidualFields P) β ∧
      ∀ {r : ℕ} (φ : formsOn P P.aPart r), k + r = n → Manifold.extDeriv (𝓡 n) φ.1 = 0 →
        boundaryWedgeIntegral β φ.1 = (-1) ^ (n + 1 + k * n) * boundaryWedgeIntegral
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G₀.repB k c).1.1) φ.1 := by
    intro k c
    obtain ⟨β, hs, hz, hsrc, hp⟩ := G.exists_linearA_identification G₁ G₂ hħ hb₁ hb₂ hD hrad
      hdiff hkB (G₀.repB k c) (hperB k _)
    have hi := (hins _ (residualB P k c)).trans ((congrArg
      (fun z => sourceFunctional S Φ (Φ _ (residualB P k z))) (G₀.classB_repB k c)).symm.trans hsrc)
    exact ⟨β, mem_supportedCocycles_of_linearA hb.isOddSymplectic hħ hA (hcrit _ _) hs hz hc hi,
      hi, hp⟩
  -- the kernel of the average
  obtain ⟨k, hk, hk0, hAk⟩ := G.exists_kernel_average G₁ G₂ hħ Φ hS hdet hqS hqS'
  -- the comparison
  have hcmp := G₀.areCohomologous_exp_of_periods hb hħ hT hA hlinB hlinA
    hk hk0 hAk
    fun r φ Ξ hΞ hΞd hΞφ => by
      obtain ⟨w, -, -, hw⟩ := G.exists_isPeriodVector_gluedExponent G₁ G₂ hħ φ hΞ hΞd hΞφ
      obtain ⟨w', hw', -⟩ := hw.exists_average hpf hb.isOddSymplectic hΦb hL hLJ hħ hS hres
        hker had hadJ hdet hq hdet' hq'
      exact ⟨w', hw'⟩
  have havg := hS.areCohomologous_average hpf hb.isOddSymplectic hΦb hL hLJ hħ hres hker had
    hadJ hdet hq hdet' hq' hT
  exact hcmp.trans hb.isOddSymplectic havg

/-- **The fibre integral of the glued exponent is cohomologous to the action of the glued
manifold.** -/
theorem areCohomologous_fibreExponent_gluedExponent (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    (had : IsAdapted (pairForm b₁ b₂) Φ L u e f v)
    (G₀ : GaugeFixing P) {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) :
    AreCohomologous b ħ (perturbativeState G₀ ħ T) fun a => T a •
      exp (fibreExponent (G.gluedExponent G₁ G₂ hħ) Φ e
        (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ) := by
  classical
  set S := G.gluedExponent G₁ G₂ hħ with hSdef
  have hpf := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have hS := G.isSolution_gluedExponent G₁ G₂ hħ hb₁ hb₂
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential hb₁ hb₂ G₁ G₂
  obtain ⟨Φ₀, hΦ₀, hperA, hperB⟩ := G.exists_adaptedIdentification G₁ G₂ hħ hb₁ hb₂ hb
  obtain ⟨N, hN, hU, hNJ, hdiff⟩ :=
    G.exists_unipotent_of_compatible_kinds G₁ G₂ hb₁ hb₂ hb hD hΦ₀ hΦ
  -- the identification after the change
  let W : ∀ g, ResidualFields P g ≃ₗ[ℝ] ResidualFields P g := fun g =>
    LinearEquiv.ofLinearMap (LinearMap.id - N g) (LinearMap.id + N g)
      (LinearMap.ext fun x => by simp [hN]) (LinearMap.ext fun x => by simp [hN])
  set Φ' : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g :=
    fun g => (Φ g).comp (W g).toLinearMap with hΦ'def
  have hΦ'b : ∀ g h x y, pairForm b₁ b₂ g h (Φ' g x) (Φ' h y) = b g h x y := fun g h x y => by
    rw [show Φ' g x = Φ g (x - N g x) from rfl, show Φ' h y = Φ h (y - N h y) from rfl, hΦ.1,
      ← hU]
    simp [hN]
  have hdiff' : ∀ g x, Φ' g x - Φ₀ g x ∈ LinearMap.range (D (g + 1) g) := fun g x => by
    have h := hdiff g (x - N g x)
    rwa [show x - N g x + N g (x - N g x) = x by simp [hN]] at h
  have hkA : ∀ g x, x.2 = 0 → (Φ' g x).1.2 = 0 ∧ (Φ' g x).2.2 = 0 := fun g x hx => by
    refine hΦ.2.1 g _ ((snd_eq_zero_iff_classReversal _).2 ?_)
    show classReversal P g (x - N g x) = x - N g x
    rw [map_sub, ← hNJ, (snd_eq_zero_iff_classReversal x).1 hx]
  have hkB : ∀ g x, x.1 = 0 → (Φ' g x).1.1 = 0 ∧ (Φ' g x).2.1 = 0 := fun g x hx => by
    refine hΦ.2.2.1 g _ ((fst_eq_zero_iff_classReversal _).2 ?_)
    show classReversal P g (x - N g x) = -(x - N g x)
    rw [map_sub, ← hNJ, (fst_eq_zero_iff_classReversal x).1 hx, map_neg]
    abel
  have hrad : ∀ g (z : PairResidual P₁ P₂ g) h (x : ResidualFields P h),
      S [leftPoint _ z, leftPoint _ (Φ' h x)] = 0 := fun g z h x =>
    G.gluedExponent_identification G₁ G₂ hħ hb₁ hb₂ hΦ z _
  have hrange : (fun g => LinearMap.range (Φ' g)) = fun g => LinearMap.range (Φ g) :=
    funext fun g => by simp [Φ', LinearMap.range_comp]
  -- the two Lagrangians with their frames
  obtain ⟨v', had₂⟩ := G.exists_isAdapted_pairReversal hb₁ hb₂ hb hΦ hL had
  have hL' : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ' g)) := by rwa [hrange]
  have hLJ : IsLagrangianIn (pairForm b₁ b₂) (fun g => (L g).map (pairReversal P₁ P₂ g))
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ' g)) := by
    rw [hrange]; exact G.isLagrangianIn_map_pairReversal hb₁ hb₂ hΦ hL
  have had' := had.comp_source W
  have hadJ := had₂.comp_source W
  have hcmp := G.areCohomologous_fibreExponent_of_adapted G₁ G₂ hħ hb₁ hb₂ hD hrad hdiff' hb hΦ'b
    hkA hkB hperA (fun k β => (hperB k β).2) hL' hnd had' hLJ hadJ G₀ hT
  set q : Matrix (Fin m) (Fin m) ℝ :=
    fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2 with hqdef
  have hres : ∀ g k (x : PairResidual P₁ P₂ g) (y : PairResidual P₁ P₂ k),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
        Complex.I / ħ * (G.seamBilin g k x y : ℂ) := fun g k x y => by
    rw [hSdef, G.gluedExponent_residual, G.seamForm_eq]
  have hE := hS.fibreExponent_of_nondegenerate hpf hL' hħ hres had'
    (fun g x hx h => hnd g x hx fun k y hy => by rw [G.seamForm_eq]; exact h k y hy)
    hb.isOddSymplectic hΦ'b
  have hback := hE.areCohomologous_comap_unipotent hb.isOddSymplectic hħ hN hU hT
  have hΦU : (fun g => (Φ' g).comp (LinearMap.id + N g)) = Φ :=
    funext fun g => LinearMap.ext fun x => by simp [Φ', W, hN]
  rw [show comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g)
      (fibreExponent S Φ' e q ħ) = fibreExponent S Φ e q ħ by
    rw [comap_fibreExponent, hΦU]] at hback
  exact hcmp.trans hb.isOddSymplectic hback

/-- **The fibre integral of the glued exponent is equivalent to the action of the glued
manifold.** -/
theorem areEquivalent_fibreExponent_gluedExponent (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    (had : IsAdapted (pairForm b₁ b₂) Φ L u e f v)
    (G₀ : GaugeFixing P) {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) :
    AreEquivalent b ħ (perturbativeState G₀ ħ T) fun a => T a •
      exp (fibreExponent (G.gluedExponent G₁ G₂ hħ) Φ e
        (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ) :=
  (G.areCohomologous_fibreExponent_gluedExponent G₁ G₂ hħ hb₁ hb₂ hb hΦ hL hnd had G₀
    hT).areEquivalent

end BoundaryGluing

end BVBFV
