/-
Lemmas only: the signed hat differential of a based diagram squares to zero.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Moves
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.OrbitSquare
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedBalance
import Canon.Lemmas.FloerApplications.Signs.SquareZero

/-!
# The square of the signed hat differential

At a path regular for the hat complex the pairs of hat orbits over any class have cancelling
signs, if at every broken pair over a class of index two that avoids the basepoints the half line
runs in the direction of minus the product of the signs.  So, on an admissible diagram, the signed
hat differential squares to zero (Ozsváth and Szabó, proof of Theorem 4.1).

## Main results

* `FarFloer.Based.finsum_hatOrbitPairs_eq_zero`: the pairs over a class.
* `FarFloer.Based.hatSigned_comp_self_eq_zero`: the square.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.Based.GLUB (BrokenPair)
open FarFloer.Signs (HatOrbit Avoids)

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
  (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
  (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hJ : A.IsPath J) (hreg : D.IsHatRegular p J)

include h𝒥 hp hp' hJ hreg in
/-- **The pairs of hat orbits over a class cancel.** -/
theorem finsum_hatOrbitPairs_eq_zero (x v : D.Generator)
    (χ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 v.1)
    (hend : letI := T.isClosedEmbedding.isEmbedding.comapMetricSpace e
      Avoids 2 χ → ∀ (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace D.Surface D.d)), w₁ ∈ b.2.2.2.1.1 → w₂ ∈ b.2.2.2.2.1 →
        ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
          (TR.upperTorus D) x.1 v.1 χ, ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
            (TR.upperTorus D) x.1 v.1 χ,
          UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
            x.1 v.1 χ u = γ t ∧
          FloerAnalysis.GLUB.IsNearBroken (FloerAnalysis.GLUB.stripCurve e w₁)
            (FloerAnalysis.GLUB.stripCurve e w₂) ε (FloerAnalysis.GLUB.stripCurve e u.1)) →
        ∀ᶠ t in atTop, FloerAnalysis.GLUB.IsDirectedAt
          {c | Signs.IsPositiveCoordinate (x := x) (y := v) o J χ c} γ
          (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
            o.diskSign (x := b.1) (y := v) J b.2.2.1.1 b.2.2.2.2.1)) t) :
    ∑ᶠ t : {t : Σ y : D.Generator, HatOrbit J x y × HatOrbit J y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      o.diskSign (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
        o.diskSign (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1 = 0 := by
  by_cases hχ : Avoids 2 χ
  · obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x v χ
    have h := finsum_diskSign_mul_diskSign_eq_zero A T.isClosedEmbedding.isEmbedding h𝒥 o hp hp'
      hJ hreg hχ.1 hχ.2
      (fun u => A.hasChainSubseq hJ T (fun _ => hχ.1) (fun n => (u n).2) fun n => hB _ (u n).2)
      (hend hχ)
    let E : BrokenPair D J χ ≃ {t : Σ y : D.Generator, HatOrbit J x y × HatOrbit J y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
      { toFun := fun b => ⟨⟨b.1, ⟨⟨b.2.1.1, b.2.1.2⟩, b.2.2.2.1⟩,
          ⟨⟨b.2.2.1.1, b.2.2.1.2.1, b.2.2.1.2.2.1⟩, b.2.2.2.2⟩⟩, b.2.2.1.2.2.2⟩
        invFun := fun t => ⟨t.1.1, ⟨t.1.2.1.1.1, t.1.2.1.1.2⟩,
          ⟨t.1.2.2.1.1, t.1.2.2.1.2.1, t.1.2.2.1.2.2, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (finsum_comp_equiv E).symm.trans h
  · have : IsEmpty {t : Σ y : D.Generator, HatOrbit J x y × HatOrbit J y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
      ⟨fun t => hχ (t.2 ▸ (by simpa using Signs.avoids_juxtapose t.1.2.1.1.2 t.1.2.2.1.2))⟩
    exact finsum_of_isEmpty _

include hp hp' hJ hreg in
/-- **The signed hat differential squares to zero** at a regular path of an admissible diagram. -/
theorem hatSigned_comp_self_eq_zero (hD : D.IsAdmissible) (o : Systems A)
    (hend : letI := T.isClosedEmbedding.isEmbedding.comapMetricSpace e
      ∀ (x v : D.Generator) (χ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 v.1),
        Avoids 2 χ → ∀ (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace D.Surface D.d)), w₁ ∈ b.2.2.2.1.1 → w₂ ∈ b.2.2.2.2.1 →
        ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
          (TR.upperTorus D) x.1 v.1 χ, ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
            (TR.upperTorus D) x.1 v.1 χ,
          UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
            x.1 v.1 χ u = γ t ∧
          FloerAnalysis.GLUB.IsNearBroken (FloerAnalysis.GLUB.stripCurve e w₁)
            (FloerAnalysis.GLUB.stripCurve e w₂) ε (FloerAnalysis.GLUB.stripCurve e u.1)) →
        ∀ᶠ t in atTop, FloerAnalysis.GLUB.IsDirectedAt
          {c | Signs.IsPositiveCoordinate (x := x) (y := v) o J χ c} γ
          (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
            o.diskSign (x := b.1) (y := v) J b.2.2.1.1 b.2.2.2.2.1)) t) :
    o.signedDifferential J (IsHatClass D) univ ∘ₗ
      o.signedDifferential J (IsHatClass D) univ = 0 := by
  have := D.finite_generator
  have hP : ∀ {a b : D.Generator} {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1},
      IsHatClass D a b φ ↔ Avoids 1 φ := fun {a b φ} => by
    refine ⟨fun h => ⟨h.2, (h.1 1).2 rfl⟩, fun h => ⟨fun μ => ?_, h.1⟩⟩
    obtain ⟨ν, hν, huniq⟩ := TR.existsUnique_isMaslovIndex φ
    exact ⟨fun hμ => (huniq μ hμ).trans (huniq 1 h.2).symm, fun hμ => hμ ▸ h.2⟩
  have hfin : ∀ a b : D.Generator, Finite (Σ φ : {φ // IsHatClass D a b φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
        a.1 b.1 φ.1)) := fun a b =>
    Signs.finite_sigma_of_classes ((A.finite_classes_of_isPath hJ hD a b 1).subset
      fun φ hφ => ⟨(hP.1 hφ.1).1, (hP.1 hφ.1).2, hφ.2⟩)
      fun φ hφ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hreg (hP.1 hφ).1
        (hP.1 hφ).2
  refine LinearMap.ext fun c => Signs.signedDifferential_signedDifferential_eq_zero o
    (fun a b => hfin a.1 b.1) (fun x v χ => ?_) c
  have h := finsum_hatOrbitPairs_eq_zero A T (fun _ hK => hK) o hp hp' hJ hreg x.1 v.1 χ
    (hend x.1 v.1 χ)
  let E : {t : Σ y : ↥(univ : Set D.Generator), (Σ φ : {φ // IsHatClass D x.1 y.1 φ},
          ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
            x.1.1 y.1.1 φ.1)) × Σ φ : {φ // IsHatClass D y.1 v.1 φ},
          ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
            y.1.1 v.1.1 φ.1) //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃
      {t : Σ y : D.Generator, HatOrbit J x.1 y × HatOrbit J y v.1 //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
    { toFun := fun t => ⟨⟨t.1.1.1, ⟨⟨t.1.2.1.1.1, hP.1 t.1.2.1.1.2⟩, t.1.2.1.2⟩,
        ⟨⟨t.1.2.2.1.1, hP.1 t.1.2.2.1.2⟩, t.1.2.2.2⟩⟩, t.2⟩
      invFun := fun t => ⟨⟨⟨t.1.1, trivial⟩, ⟨⟨t.1.2.1.1.1, hP.2 t.1.2.1.1.2⟩, t.1.2.1.2⟩,
        ⟨⟨t.1.2.2.1.1, hP.2 t.1.2.2.1.2⟩, t.1.2.2.2⟩⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (finsum_comp_equiv E).trans h

end FarFloer.Based
