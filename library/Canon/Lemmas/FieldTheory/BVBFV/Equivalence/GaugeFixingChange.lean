/-
The state of abelian BF theory does not depend on the gauge fixing up to exact terms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ClosedExtension
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.DualCoordinates
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.GaugeFixingShape
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.PeriodVectorComparison
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.RepresentativePeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.PeriodVector

/-!
# Changes of gauge fixing

The actions of two gauge fixings have derivatives with the same periods along every residual
field, and every closed `𝔸`-field orthogonal to those of `B` kind is the restriction of a closed
form on the manifold, for which both actions have period vectors.  Hence the two states are
cohomologous.

## Main results

* `BVBFV.GaugeFixing.areCohomologous_exp_of_periods`: comparison with the state of a gauge fixing.
* `BVBFV.areCohomologous_perturbativeState`, `BVBFV.areEquivalent_perturbativeState`
-/

open scoped Manifold ContDiff
open Module Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} {ħ : ℝ}

/-- A residual field named with another degree gives the same derivative. -/
theorem insertion_congr_sigma {g g' : ℤ} {v : ResidualFields P g} {v' : ResidualFields P g'}
    (hv : (⟨g, v⟩ : Σ e, ResidualFields P e) = ⟨g', v'⟩)
    (f : List (stateFields P).Point → ℂ) :
    insertion (leftPoint (boundaryFields P) v) f =
      insertion (leftPoint (boundaryFields P) v') f := by
  cases hv
  rfl

/-- An `𝔸`-field orthogonal to the linear terms along spanning residual fields is orthogonal to
all representatives of `H(M, ∂₂M)`. -/
theorem boundaryWedgeIntegral_repB_eq_zero_of_span (G : GaugeFixing P) {r : ℕ}
    (φ : formsOn P P.aPart r) {s : ∀ d, Set (ResidualFields P d)}
    (hspan : ∀ d, Submodule.span ℝ (s d) = ⊤)
    (h : ∀ d, ∀ v ∈ s d,
      complexAction G [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inl r), φ⟩] = 0)
    (k : ℕ) (x : P.cohomologyB k) :
    boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) φ.1 = 0 := by
  have hS := complexAction_mem G
  have hv : residualB P k x ∈ Submodule.span ℝ (s ((n : ℤ) - 1 - k)) :=
    (hspan _).symm ▸ trivial
  have h0 : complexAction G
      [leftPoint (boundaryFields P) (residualB P k x), ⟨Sum.inr (Sum.inl r), φ⟩] = 0 := by
    refine Submodule.span_induction (p := fun v _ =>
      complexAction G [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inl r), φ⟩] = 0)
      (fun v hv => h _ v hv) ?_ ?_ ?_ hv
    · have h := hS.2.1 [] [⟨Sum.inr (Sum.inl r), φ⟩] (Sum.inl ⟨(n : ℤ) - 1 - k⟩) (0 : ℝ)
        (0 : ResidualFields P ((n : ℤ) - 1 - k))
      exact (congrArg (fun v => complexAction G [⟨Sum.inl ⟨(n : ℤ) - 1 - k⟩, v⟩,
        ⟨Sum.inr (Sum.inl r), φ⟩])
          (zero_smul ℝ (0 : ResidualFields P ((n : ℤ) - 1 - k))).symm).trans
          (h.trans (zero_smul ℝ _))
    · intro v w _ _ hv hw
      refine (hS.1 [] [⟨Sum.inr (Sum.inl r), φ⟩] (Sum.inl ⟨(n : ℤ) - 1 - k⟩) v w).trans ?_
      rw [show complexAction G ([] ++ (⟨Sum.inl ⟨(n : ℤ) - 1 - k⟩, v⟩ :
          (stateFields P).Point) :: [⟨Sum.inr (Sum.inl r), φ⟩]) = 0 from hv,
        show complexAction G ([] ++ (⟨Sum.inl ⟨(n : ℤ) - 1 - k⟩, w⟩ :
          (stateFields P).Point) :: [⟨Sum.inr (Sum.inl r), φ⟩]) = 0 from hw, add_zero]
    · intro c v _ hv
      refine (hS.2.1 [] [⟨Sum.inr (Sum.inl r), φ⟩] (Sum.inl ⟨(n : ℤ) - 1 - k⟩) c v).trans ?_
      rw [show complexAction G ([] ++ (⟨Sum.inl ⟨(n : ℤ) - 1 - k⟩, v⟩ :
          (stateFields P).Point) :: [⟨Sum.inr (Sum.inl r), φ⟩]) = 0 from hv, smul_zero]
  have h1 : effectiveAction G
      [leftPoint (boundaryFields P) (residualB P k x), ⟨Sum.inr (Sum.inl r), φ⟩] = 0 :=
    Complex.ofReal_eq_zero.1 h0
  rw [effectiveAction_residualB_inl] at h1
  exact (mul_eq_zero.1 h1).resolve_left
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))

/-- **A solution with the periods and period vectors of a gauge fixing gives a cohomologous
state.** -/
theorem GaugeFixing.areCohomologous_exp_of_periods
    {A : List (stateFields P).Point → ℂ}
    {k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ}
    (G₀ : GaugeFixing P) (hb : IsResidualPairing P b) (hħ : ħ ≠ 0)
    {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) (hA : IsSolution b ħ A)
    (hlinB : ∀ p (a : P.cohomologyA p), ∃ α ∈ supportedCocycles (a := n) P.bPart p,
      insertion (leftPoint (boundaryFields P) (residualA P p a)) A =
        (Complex.I / (ħ : ℂ)) • linearB (ResidualFields P) α ∧
      ∀ {r : ℕ} (θ : formsOn P P.bPart r), r + p = n → Manifold.extDeriv (𝓡 n) θ.1 = 0 →
        boundaryWedgeIntegral θ.1 α = (-1) ^ (1 + p + n * p) * boundaryWedgeIntegral θ.1
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G₀.repA p a).1.1))
    (hlinA : ∀ k (c : P.cohomologyB k), ∃ β ∈ supportedCocycles (a := n) P.aPart k,
      insertion (leftPoint (boundaryFields P) (residualB P k c)) A =
        (Complex.I / (ħ : ℂ)) • linearA (ResidualFields P) β ∧
      ∀ {r : ℕ} (φ : formsOn P P.aPart r), k + r = n → Manifold.extDeriv (𝓡 n) φ.1 = 0 →
        boundaryWedgeIntegral β φ.1 = (-1) ^ (n + 1 + k * n) * boundaryWedgeIntegral
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G₀.repB k c).1.1) φ.1)
    (hk : IsSmoothForm ((𝓡 n).prod (𝓡 n)) k) (hk0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0)
    (hAk : ∀ (j j' : (boundaryFields P).Index) (x : (boundaryFields P).space j)
      (y : (boundaryFields P).space j'), A [⟨Sum.inr j, x⟩, ⟨Sum.inr j', y⟩] = Complex.I / ħ *
        kernelTermFunctional (ResidualFields P) k [⟨Sum.inr j, x⟩, ⟨Sum.inr j', y⟩])
    (hper : ∀ (r : ℕ) (φ : formsOn P P.aPart r)
      (Ξ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ),
      IsSmoothForm (𝓡∂ (n + 1)) Ξ → Manifold.extDeriv (𝓡∂ (n + 1)) Ξ = 0 →
      (∀ y ∈ P.aPart, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ξ y) →
        ∃ w, IsPeriodVector ħ A φ Ξ w) :
    AreCohomologous b ħ (perturbativeState G₀ ħ T) (fun a => T a • exp A) := by
  classical
  have hc : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  rw [perturbativeState_eq]
  obtain ⟨ι, _, _, p, a, c, y, hp, hy, -, hxx, hyy, hxy, hspan⟩ := hb.exists_dualCoordinates
  choose α₀ hα₀ hS₀x hα₀per using fun i => G₀.exists_linearB_residualA ħ (p i) (a i)
  choose α hα hAx hαper using fun i => hlinB (p i) (a i)
  choose β₀ hβ₀ hS₀y hβ₀per using fun i => G₀.exists_linearA_residualB ħ (n + 1 - p i) (c i)
  choose β hβ hAy hβper using fun i => hlinA (n + 1 - p i) (c i)
  refine areCohomologous_exp_of_periodVectors hb.isOddSymplectic hħ hT
    (G₀.isSolution_complexAction hb hħ) hA
    (g := fun i => 1 - (p i : ℤ)) (p := p) (q := fun i => n + 1 - p i)
    (fun i => residualA P (p i) (a i)) y hxx hyy hxy hspan (fun i => by omega)
    (fun i => by have := hp i; omega) hα₀ hα hβ₀ hβ hS₀x hAx
    (fun i => (insertion_congr_sigma (hy i) _).trans (hS₀y i))
    (fun i => (insertion_congr_sigma (hy i) _).trans (hAy i))
    (fun i r hr θ hθ => ?_) (fun i r hr φ hφ => ?_)
    G₀.isPropagator.isSmoothForm_boundaryPart hk
    (fun z hz => boundaryPart_of_not_mem _ fun h => hz h)
    hk0
    (fun j j' x z => congrArg (Complex.I / (ħ : ℂ) * ·)
      (G₀.complexAction_eq_kernelTermFunctional j j' x z)) hAk
    (fun r φ hd hφ => ?_)
  · obtain ⟨hθm, hθd⟩ := mem_formsOn_of_mem_supportedCocycles hθ
    exact (hαper i ⟨θ, hθm⟩ (by omega) hθd).trans (hα₀per i ⟨θ, hθm⟩).symm
  · obtain ⟨hφm, hφd⟩ := mem_formsOn_of_mem_supportedCocycles hφ
    exact (hβper i ⟨φ, hφm⟩ hr hφd).trans (hβ₀per i ⟨φ, hφm⟩).symm
  · have hlin : ∀ d, ∀ z ∈ ({z : ResidualFields P d |
          ∃ i, (⟨1 - (p i : ℤ), residualA P (p i) (a i)⟩ : Σ e, ResidualFields P e) = ⟨d, z⟩} ∪
        {z : ResidualFields P d |
          ∃ i, (⟨-1 - (1 - (p i : ℤ)), y i⟩ : Σ e, ResidualFields P e) = ⟨d, z⟩}),
        complexAction G₀ [leftPoint (boundaryFields P) z, ⟨Sum.inr (Sum.inl r), φ⟩] = 0 := by
      intro d z hz
      refine (mul_eq_zero.1 ?_).resolve_left hc
      rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩ <;> cases hi
      · exact (congrFun (hS₀x i) [⟨Sum.inr (Sum.inl r), φ⟩]).trans (by simp [linearB])
      · refine (congrFun ((insertion_congr_sigma (hy i) _).trans (hS₀y i))
          [⟨Sum.inr (Sum.inl r), φ⟩]).trans ?_
        simp [linearA, hφ i]
    obtain ⟨Ξ, hΞ, hΞd, hΞφ⟩ := G₀.exists_closed_extension φ hd
      (boundaryWedgeIntegral_repB_eq_zero_of_span G₀ φ hspan hlin)
    obtain ⟨w₀, -, hw₀⟩ := G₀.exists_isPeriodVector ħ φ hΞ hΞd hΞφ
    exact ⟨Ξ, ⟨w₀, hw₀⟩, hper r φ Ξ hΞ hΞd hΞφ⟩

/-- **Two gauge fixings give cohomologous states.** -/
theorem areCohomologous_perturbativeState (hb : IsResidualPairing P b) (hħ : ħ ≠ 0)
    {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) (G G' : GaugeFixing P) :
    AreCohomologous b ħ (perturbativeState G ħ T) (perturbativeState G' ħ T) := by
  rw [perturbativeState_eq G']
  refine G.areCohomologous_exp_of_periods hb hħ hT (G'.isSolution_complexAction hb hħ)
    (fun p a => ?_) (fun k c => ?_) G'.isPropagator.isSmoothForm_boundaryPart
    (fun z hz => boundaryPart_of_not_mem _ fun h => hz h)
    (fun j j' v w => congrArg (Complex.I / (ħ : ℂ) * ·)
      (G'.complexAction_eq_kernelTermFunctional j j' v w))
    fun r φ Ξ hΞ hΞd hΞφ =>
      (G'.exists_isPeriodVector ħ φ hΞ hΞd hΞφ).elim fun w hw => ⟨w, hw.2⟩
  · obtain ⟨α, hα, hS, hper⟩ := G'.exists_linearB_residualA ħ p a
    exact ⟨α, hα, hS, fun θ _ hθ => (hper θ).trans
      (congrArg _ (G'.boundaryWedgeIntegral_repA_congr G θ.2.1 hθ _ _))⟩
  · obtain ⟨β, hβ, hS, hper⟩ := G'.exists_linearA_residualB ħ k c
    refine ⟨β, hβ, hS, fun φ _ hφ => (hper φ).trans (congrArg _ ?_)⟩
    rw [boundaryWedgeIntegral_comm _ φ.1, boundaryWedgeIntegral_comm
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB _ c).1.1) φ.1,
      G'.boundaryWedgeIntegral_repB_congr G φ.2.1 hφ]

/-- **Two gauge fixings give equivalent states.** -/
theorem areEquivalent_perturbativeState (hb : IsResidualPairing P b) (hħ : ħ ≠ 0)
    {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsHalfDensity T) (G G' : GaugeFixing P) :
    AreEquivalent b ħ (perturbativeState G ħ T) (perturbativeState G' ħ T) :=
  (areCohomologous_perturbativeState hb hħ hT G G').areEquivalent

end BVBFV
