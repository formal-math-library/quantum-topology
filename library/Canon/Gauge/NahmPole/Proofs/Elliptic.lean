/-
The ellipticity theorem of Mazzeo and Witten.
-/
import Canon.Gauge.NahmPole.Proofs.NoKnot
import Canon.Gauge.NahmPole.Statements
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGauge
import Canon.Lemmas.FurtherNotions.NahmPole.KernelRegularity
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.BoundaryRoots
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Estimates
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Fields
import Canon.Lemmas.FurtherNotions.NahmPole.OffLink
import Canon.Lemmas.FurtherNotions.NahmPole.RegularGaugeOff
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Elliptic
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Instance
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Fredholm
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Export
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique

/-!
# Ellipticity of the Nahm pole boundary condition: proof

Without knots the ellipticity, the weights and the Fredholm property are in `NoKnot`, and the
regularity at the boundary holds in a gauge put together from gauges near boundary points.  Along a
link `y · L` is elliptic iterated-edge, and the system of the model of each label has estimates at
all weights up to the next indicial roots, which give the Fredholm property on the iterated-edge
spaces; off the link the condition is that of the Nahm pole, and so is the regularity.

## Main results

* `KapustinWitten.nahm_pole_elliptic_proved`: the theorem.
-/

open FurtherTheorems.NahmPole FurtherNotions.NahmPole
open scoped Manifold ContDiff Bundle Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

-- so that the instances in the type are found as in the statement
attribute [local instance 1100] Module.Free.of_divisionRing FiniteDimensional.rclike_to_real
  ChainCompletePartialOrder.toPartialOrder HeytingAlgebra.toOrderBot

universe u v w

/-- **Mazzeo–Witten.**  The knot clause is read from the models of the labels.

Route: The proof departs from the parametrix constructions of the uniformly degenerate and the
iterated-edge calculus.  Without knots, in `isElliptic_and_isFredholm_of_isNahmPole`, the indicial
roots are minus the eigenvalues of the pole, which the Casimir keeps away from zero
(`isGreatest_and_isLeast_isIndicialRoot`); the normal operator is inverted without the Fourier
transform (`isEllipticWeight_of_model`): an inequality from an integration by parts gives solutions
(`exists_model_solution`), and they are unique because the formal adjoint is of the same form
(`eq_zero_of_model`); plane waves that are cut off refute the weights outside `(-1, 1)`
(`abs_lt_of_isEllipticWeight`); the Fredholm property comes from a collar inequality at the pole and
a compact bound on the annihilator (`isFredholm_of_model`).  For the regularity:
`exists_regular_gauge` (interior bounds by maximum principles, gauges given algebraically by the
triple near boundary points, cut off and composed, tangential difference quotients in weighted
spaces, a bootstrap of the expansions) and, for the kernel, `isPolyhomogeneousIn_kernel`.  Along a
link: `exists_unique_modelKnotSolution` for the models,
`KnotElliptic.isEllipticIteratedEdge_of_isKnotPole` for the symbol, and, in place of the normal
operator at the knot, the estimates `KnotEstimate.System.exists_estimates_of_not_hasRoot` for the
models, whose roots are those at the knot, all of them real, by `isKnotIndicialRoot_iff_hasRoot` (a
gap of the angular operator from a minimising sequence, the bound it gives at one weight, a gain in
the weight of the normal coordinate, and duality), carried to the manifold by
`exists_isFredholm_of_knotEstimates` through conjugation with a power of the distance to the link.
Off the link the regularity is local as before, and `exists_regular_gauge_off` puts infinitely many
gauges together. -/
theorem nahm_pole_elliptic_proved {n : Type u} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℂ)) (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (t : Fin 3 → Matrix n n ℂ) (ht : Gauge.IsPrincipalTriple G t) :
    (∀ {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (o : Manifold.Orientation (𝓡∂ 4) W), IsProductNearBoundary g →
      ∀ (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (F : Fields P),
      IsSolution g o F → IsNahmPole g o t F →
      IsEllipticUniformlyDegenerate P o (scaledLinearization g F) ∧
      (∀ x ∈ (𝓡∂ 4).boundary W,
        IsGreatest {r | r < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x r} (-1) ∧
          IsLeast {r | 0 < r ∧ IsIndicialRoot P o (scaledLinearization g F) x r} 1) ∧
      (∀ lam ∈ Set.Ioo (-1 : ℝ) 1, IsEllipticWeight P o (scaledLinearization g F) lam) ∧
      (∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam →
        (∀ lam', (∀ x ∈ (𝓡∂ 4).boundary W, ∀ r ∈ Set.uIcc lam lam',
            ¬IsIndicialRoot P o (scaledLinearization g F) x r) →
          IsEllipticWeight P o (scaledLinearization g F) lam') ∧
        ∀ 𝒰 : Atlas P o, ∃ T : EdgeSobolev 𝒰 (lam + 1 / 2) →L[ℝ] EdgeLebesgue 𝒰 (lam + 1 / 2 - 1),
          IsLinearisationOn g F T ∧ T.IsFredholm) ∧
      ∃ F' : Fields P, IsGaugeEquivalent F F' ∧ IsNahmPole g o t F' ∧
        ((∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), F.IsPolyhomogeneousIn 𝒰 c) → F' = F) ∧
        ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), F'.IsPolyhomogeneousIn 𝒰 c ∧
          ∀ lam ∈ Set.Ioo (-1 : ℝ) 1,
            ∀ ψ : Fin 𝒰.size → (Fin 4 → ℝ) → (Fin 4 → Matrix n n ℂ) × (Fin 4 → Matrix n n ℂ),
              IsKernelElement g F' 𝒰 (lam + 1 / 2) ψ → 𝒰.IsPolyhomogeneousIn c (ψ c)) ∧
    ∀ (k : ℕ) (H : Fin k → Matrix n n ℂ), (∀ j, IsKnotLabel G t (H j)) →
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧
        (∃ c, ∀ μ ν, (μ, ν) ∈ U ↔ ν - 1 / 2 ∈ Set.Ioo (-1) 1 ∧
          ∃ a b, c ∈ Set.Ioo a b ∧ μ - 3 / 2 ∈ Set.Ioo a b ∧
            ∀ (j : Fin k) (A Φ : (Fin 4 → ℝ) → Fin 4 → Matrix n n ℂ) (γ : ℂ),
              γ.re ∈ Set.Ioo a b → ¬IsKnotIndicialRoot G t (H j) A Φ γ) ∧
        ∀ {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
          [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
          (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
            (fun x : W => TangentSpace (𝓡∂ 4) x))
          (o : Manifold.Orientation (𝓡∂ 4) W), IsProductNearBoundary g →
          ∀ (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (F : Fields P) (K : Fin k → Set W)
          (d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x),
          IsBoundaryLink K → IsSolution g o F → IsKnotPole g o t K d H F →
          IsEllipticIteratedEdge P o (⋃ j, K j) (scaledLinearization g F) ∧
          (∀ x ∈ (𝓡∂ 4).boundary W, x ∉ ⋃ j, K j →
            IsGreatest {r | r < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x r} (-1) ∧
              IsLeast {r | 0 < r ∧ IsIndicialRoot P o (scaledLinearization g F) x r} 1) ∧
          (∀ (𝒰 : Atlas P o) (ρ : W → ℝ) (hρ : IsKnotDistance K ρ) (μ ν : ℝ),
            (μ, ν) ∈ U →
            ∃ T : IteratedEdgeSobolev 𝒰 hρ μ ν →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (μ - 1) (ν - 1),
              IsIteratedLinearisationOn g F T ∧ T.IsFredholm) ∧
          ∃ F' : Fields P, IsGaugeEquivalent F F' ∧
            ((∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), Disjoint (closure (𝒰.core c)) (⋃ j, K j) →
              F.IsPolyhomogeneousIn 𝒰 c) → F' = F) ∧
            ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), Disjoint (closure (𝒰.core c)) (⋃ j, K j) →
              F'.IsPolyhomogeneousIn 𝒰 c ∧
                ∀ (ρ : W → ℝ) (hρ : IsKnotDistance K ρ) (μ ν : ℝ), (μ, ν) ∈ U →
                  ∀ ψ : Fin 𝒰.size → (Fin 4 → ℝ) →
                      (Fin 4 → Matrix n n ℂ) × (Fin 4 → Matrix n n ℂ),
                    IsKnotKernelElement g F' 𝒰 hρ μ ν ψ → 𝒰.IsPolyhomogeneousIn c (ψ c) := by
  refine ⟨fun g o _ P F hsol hpole => ?_, fun k H hH => ?_⟩
  · obtain ⟨hell, hroot, hweight, hfred⟩ := isElliptic_and_isFredholm_of_isNahmPole hG ht hpole
    refine ⟨hell, hroot, hweight, hfred, ?_⟩
    have hker : ∀ F' : Fields P, IsSolution g o F' → IsNahmPole g o t F' →
        (∀ x ∈ (𝓡∂ 4).boundary _, IsRegularAt F' x) → ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size),
          F'.IsPolyhomogeneousIn 𝒰 c ∧ ∀ lam ∈ Set.Ioo (-1 : ℝ) 1, ∀ ψ,
            IsKernelElement g F' 𝒰 (lam + 1 / 2) ψ → 𝒰.IsPolyhomogeneousIn c (ψ c) :=
      fun F' hsol' hpole' hreg 𝒰 c => ⟨isPolyhomogeneousIn_of_isRegularAt fun x _ => hreg x,
        fun lam hlam ψ hψ => isPolyhomogeneousIn_kernel hG ht
          (fun x _ hx => ⟨hasPoleWindow_of_isNahmPole hG hsol' hpole' hx, hreg x hx⟩)
          ⟨by linarith [hlam.1], by linarith [hlam.2]⟩ hψ (hψ.memLp c)⟩
    by_cases hF : ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), F.IsPolyhomogeneousIn 𝒰 c
    · exact ⟨F, .refl F, hpole, fun _ => rfl, fun 𝒰 => hker F hsol hpole (fun x _ =>
        (𝒰.exists_mem_core x).elim fun c => isRegularAt_of_isPolyhomogeneousIn (hF 𝒰 c)) 𝒰⟩
    · obtain ⟨F', hF', hpole', hreg⟩ := exists_regular_gauge hG ht hsol hpole
      exact ⟨F', hF', hpole', fun h => absurd h hF, hker F' (hF'.isSolution hsol) hpole' hreg⟩
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl, hskew, htr, hC⟩ := exists_poleModel hG ht
  choose A Φ hM huniq using fun j => exists_unique_modelKnotSolution hG ht (hH j)
  choose S hsymb hzero using fun j =>
    KnotEstimate.exists_system G hG t ht (H j) (hH j) (A j) (Φ j) (hM j) proj hproj
  have hiff := fun j => isKnotIndicialRoot_iff_hasRoot hG (hM j) hproj (hsymb j) (hzero j)
  refine ⟨{p | p.2 - 1 / 2 ∈ Set.Ioo (-1) 1 ∧ ∃ a b, -1 ∈ Set.Ioo a b ∧ p.1 - 3 / 2 ∈ Set.Ioo a b ∧
      ∀ j A Φ, ∀ γ : ℂ, γ.re ∈ Set.Ioo a b → ¬IsKnotIndicialRoot G t (H j) A Φ γ}, ?_,
    ⟨(1 / 2, 1 / 2), by norm_num, -3 / 2, -1 / 2, by norm_num, by norm_num, fun j A Φ γ hγ =>
      not_isKnotIndicialRoot hG ht (hH j) ⟨hγ.1.le, hγ.2.le⟩⟩, ⟨-1, fun μ ν => Iff.rfl⟩, ?_⟩
  · refine (isOpen_Ioo.preimage (continuous_snd.sub continuous_const)).and
      (isOpen_iff_mem_nhds.2 fun p ⟨a, b, hab, hp, h⟩ => ?_)
    filter_upwards [(continuous_fst.sub continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hp)] with q hq using ⟨a, b, hab, hq, h⟩
  intro W _ _ _ _ _ g o _ P F K d hK hsol hpole
  refine ⟨KnotElliptic.isEllipticIteratedEdge_of_isKnotPole hlie hK hpole fun j _ _ hmod =>
      exists_scaled_modelKnotSolution hG ht (hH j) hmod, fun x hx hxK =>
        isGreatest_and_isLeast_isIndicialRoot_of_isKnotPole hG ht hpole hx hxK,
    fun 𝒰 ρ hρ μ ν hU => ?_, ?_⟩
  · have hν : ν ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2) := ⟨by linarith [hU.1.1], by linarith [hU.1.2]⟩
    refine exists_isFredholm_of_knotEstimates hG (Submodule.range_subtype _) hproj hlie hcl hskew
      htr hC hν (fun j => ?_) hpole 𝒰 hρ
    obtain ⟨a, b, hab, hμ, hroot⟩ := hU.2
    refine ⟨S j, hsymb j, fun A' Φ' hM' z hz x => ?_,
      (S j).exists_estimates_of_not_hasRoot hab hμ hν fun γ hγ h =>
        hroot j (A j) (Φ j) γ hγ ((hiff j γ).2 ⟨rfl, h⟩)⟩
    rw [hzero j z hz x, (huniq j A' Φ' hM' z hz).1, (huniq j A' Φ' hM' z hz).2]
  have hZ : IsClosed (⋃ j, K j) := isClosed_iUnion_of_finite fun j => (hK.2 j).1
  have hwin : ∀ x ∈ (𝓡∂ 4).boundary W, x ∉ ⋃ j, K j → HasPoleWindow g o t F x :=
    fun x hx hxK => hasPoleWindow_of_isKnotPole hG hsol hpole hx hxK
  have hker : ∀ F' : Fields P, (∀ x ∈ (𝓡∂ 4).boundary W, x ∉ ⋃ j, K j →
      HasPoleWindow g o t F' x ∧ IsRegularAt F' x) → ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size),
        Disjoint (closure (𝒰.core c)) (⋃ j, K j) → F'.IsPolyhomogeneousIn 𝒰 c ∧
          ∀ (ρ : W → ℝ) (hρ : IsKnotDistance K ρ) (μ ν : ℝ), ν - 1 / 2 ∈ Set.Ioo (-1 : ℝ) 1 →
            ∀ ψ, IsKnotKernelElement g F' 𝒰 hρ μ ν ψ → 𝒰.IsPolyhomogeneousIn c (ψ c) :=
    fun F' hF' 𝒰 c hc =>
      have hx : ∀ x ∈ closure (𝒰.core c), x ∈ (𝓡∂ 4).boundary W →
          HasPoleWindow g o t F' x ∧ IsRegularAt F' x :=
        fun x hx hxb => hF' x hxb (Set.disjoint_left.1 hc hx)
      ⟨isPolyhomogeneousIn_of_isRegularAt fun x h hxb => (hx x h hxb).2, fun ρ hρ μ ν hν ψ hψ =>
        hψ.1.elim fun _ h => isPolyhomogeneousIn_kernel hG ht hx
          ⟨by linarith [hν.1], by linarith [hν.2]⟩ h (memLp_of_radialPower_smul hρ hc (hψ.2 c))⟩
  by_cases hF : ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), Disjoint (closure (𝒰.core c)) (⋃ j, K j) →
      F.IsPolyhomogeneousIn 𝒰 c
  · refine ⟨F, .refl F, fun _ => rfl, fun 𝒰 c hc => ?_⟩
    have h := hker F (fun x hx hxK => ⟨hwin x hx hxK,
      isRegularAt_of_forall_isPolyhomogeneousIn hZ 𝒰 hF hxK⟩) 𝒰 c hc
    exact ⟨h.1, fun ρ hρ μ ν hU => h.2 ρ hρ μ ν hU.1⟩
  · obtain ⟨F', hF', hreg⟩ := exists_regular_gauge_off hG ht hsol hZ hwin
    exact ⟨F', hF', fun h => absurd h hF, fun 𝒰 c hc => ⟨(hker F' hreg 𝒰 c hc).1,
      fun ρ hρ μ ν hU => (hker F' hreg 𝒰 c hc).2 ρ hρ μ ν hU.1⟩⟩

end KapustinWitten

end
