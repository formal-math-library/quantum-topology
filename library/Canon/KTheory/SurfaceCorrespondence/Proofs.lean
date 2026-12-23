/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Statements
import Canon.Lemmas.Bordism.TwoDim.ClosedComponents
import Canon.Lemmas.Bordism.TwoDim.ComplexCurves
import Canon.Lemmas.KTheory.FHT.Twisting.Exists
import Canon.Lemmas.KTheory.LineBundleIndex
import Canon.Lemmas.FurtherNotions.SurfaceComponents.PushPull
import Canon.Lemmas.FurtherProofs.PushPull.Factor
import Canon.Lemmas.FurtherProofs.PushPull.Normalised
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Pairing
import Canon.Lemmas.Surface.DiscType

/-!
# The field theory of Freed, Hopkins and Teleman: proof

## Main results

* `KTheory.ConjugationTwisting.exists_tqft_pushPull_proved`: the theorem.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup CategoryTheory MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal AlgebraicGeometry ClassicalLanglands BordismB
open scoped Matrix.Norms.L2Operator TensorProduct

namespace BordismB.TQFT

universe u

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) {A : Type*} [AddCommGroup A]
  [Module k A] (φ : A ≃ₗ[k] Z.obj circle) {p q : ℕ}
  (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q))

/-- The operation of a surface on a module, on tensors carried to it. -/
theorem operationOn_map_symm (v : ⨂[k]^p (Z.obj circle)) :
    Z.operationOn φ W (PiTensorProduct.map (fun _ => φ.symm.toLinearMap) v) =
      PiTensorProduct.map (fun _ => φ.symm.toLinearMap) (Z.surfaceOperation W v) := by
  have h : PiTensorProduct.map (fun _ => φ.toLinearMap)
      (PiTensorProduct.map (fun _ => φ.symm.toLinearMap) v) = v := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp
  exact congrArg (fun x => PiTensorProduct.map (fun _ => φ.symm.toLinearMap)
    (Z.surfaceOperation W x)) h

end BordismB.TQFT

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

/-- **The field theory of Freed, Hopkins and Teleman.**

Route: the published proof orients the moduli of flat connections of all surfaces at once and gets
the laws of the theory from the composition of correspondences; here the theory is that of the
Frobenius algebra of the Verlinde ring (`FurtherProofs.VerlindeRow.exists_verlindeTheory`), and
`(π₊)_* π₋^*` is computed for each surface (`FurtherNotions.SurfaceComponents.exists_pushPull`), with
twistings multiplied by twistings of a point. That the twisted K-theory of the group is the Verlinde
ring, the theorem of Freed, Hopkins and Teleman, is proved in
`FurtherProofs.PushForward.exists_powers`, which also makes the classes of circles multiples of
push-forwards from the units; localisation at the regular elements of the maximal torus gives the
values of a connected surface on them up to a sign
(`FurtherProofs.PushForward.exists_isCharacterSign`), which does not depend on the level and goes
into the orientation (`FurtherProofs.PushForward.exists_orientations`). Several components are put
together by products of tubes (`FurtherNotions.SurfaceComponents.exists_surfaceTube`) and of operations
(`SurfaceType.IsTypeOf.operationOn_eq_join`). The index formula of Teleman and Woodward, which the
source cites for the closed surfaces, is not used: the index of `O(h)`, read off its Hilbert
polynomial, is the number of its sections, since the Verlinde numbers are polynomial along multiples
of a level (`lineBundleIndex_eq_conformalBlockDim`); this replaces the vanishing theorem of Kumar
and Narasimhan. The sections are counted by the Verlinde formula (`conformalBlockDim_eq_number`). -/
theorem exists_tqft_pushPull_proved {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) :
    (∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base) (N : ℕ)
      (C : CartanDatum (Fin N)) (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e ∧ ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot a : H) ∈
          Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) ∧
    ∃ O : ∀ {p q : ℕ} (T : SurfaceType p q), KOrientation (T.outMap G) (finrank ℂ L * p)
      (finrank ℂ L * q),
    ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
      (b : (rootSystem H).Base) (N : ℕ) (C : CartanDatum (Fin N))
      (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e →
      (∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
        Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) →
    ∀ h : ℕ,
      (∃ τ : Twisting G (Conjugation G),
        HasLevel φ H (fun _ => C) e τ.bundle (fun _ => (h : ℤ) + C.dualCoxeterNumber)) ∧
      ∀ τ : Twisting G (Conjugation G),
        HasLevel φ H (fun _ => C) e τ.bundle (fun _ => (h : ℤ) + C.dualCoxeterNumber) →
        (∀ k, Function.Bijective (PiTensorProduct.lift (τ.powerProduct (finrank ℂ L) k))) ∧
        (∀ {p q : ℕ} (T : SurfaceType p q), Nonempty ((O T).Identification (T.inMap G)
          (τ.power p).bundle (τ.power q).bundle)) ∧
        ∃ (R : TQFT 1 (ModuleCat.{0} ℤ))
          (χ : τ.bundle.TwistedKDegree (finrank ℂ L) ≃ₗ[ℤ] R.obj circle)
          (ψ : Verlinde.ring C h ≃+ R.obj circle),
          ψ 1 = R.circleUnit 1 ∧
          (∀ u v, ψ (u * v) = R.circleMul (ψ u ⊗ₜ ψ v)) ∧
          (∀ u, ((R.circleCounit (ψ u) : ℤ) : ℂ) = Coalgebra.counit (R := ℂ) u.1) ∧
          (∀ {p q : ℕ} (T : SurfaceType p q)
            (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)),
            T.IsTypeOf W → ∀ θ v,
              PiTensorProduct.lift (τ.powerProduct (finrank ℂ L) q)
                  (PiTensorProduct.map (fun _ => χ.symm.toLinearMap) (R.surfaceOperation W v)) =
                (O T).pushPull (T.inMap G) θ
                  (PiTensorProduct.lift (τ.powerProduct (finrank ℂ L) p)
                    (PiTensorProduct.map (fun _ => χ.symm.toLinearMap) v))) ∧
          (∀ W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold 1)) (circle ⊗ circle),
            Surface.IsOfType W.carrier 0 2 0 →
            let A := R.obj circle
            let ω : 𝟙_ (ModuleCat.{0} ℤ) ⟶ A ⊗ A :=
              ε R.toFunctor ≫ R.map (Hom.mk W) ≫ δ R.toFunctor circle circle
            let e : A ⊗ A ⟶ 𝟙_ (ModuleCat.{0} ℤ) :=
              ModuleCat.homEquiv.symm (R.circleCounit.comp R.circleMul)
            ω.hom = R.circleComul.comp R.circleUnit ∧
            ∃ P : ExactPairing A A, P.coevaluation' = ω ∧ P.evaluation' = e) ∧
          ∀ W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold 1))
              (𝟙_ (BordismB.ClosedOrientedManifold 1)),
            (∃ (r : ℕ) (X : Fin r → Over (Spec (CommRingCat.of ℂ))),
              (∀ i, IsSmoothProjectiveCurve (X i).hom) ∧
                Nonempty ((Σ i, analyticPoints (X i)) ≃ₜ W.carrier)) ∧
            ∀ (r : ℕ) (X : Fin r → Over (Spec (CommRingCat.of ℂ)))
              [∀ i, IsSmoothProjectiveCurve (X i).hom],
              Nonempty ((Σ i, analyticPoints (X i)) ≃ₜ W.carrier) →
                R.partitionFunction W = ∏ i, lineBundleIndex hG (X i) h := by
  refine ⟨FurtherProofs.VerlindeRow.exists_isFactorDecomposition_unit G L φ hG, ?_⟩
  have hO := FurtherNotions.SurfaceComponents.exists_pushPull G L φ hG
  obtain ⟨O, hO⟩ := hO
  refine ⟨O, fun H _ _ b N C e hC hcor h => ⟨?_, fun τ hτ => ?_⟩⟩
  · obtain ⟨K, _, _, _, _, P, _, _, τ, -, -, hτ⟩ :=
      exists_twisting_hasLevel ⟨hC, fun x => hcor _ (e x).2⟩ hG fun _ =>
        (h : ℤ) + C.dualCoxeterNumber
    exact ⟨⟨K, P, τ⟩, hτ⟩
  have hp := hO H b N C e hC hcor h τ hτ
  obtain ⟨hb, hid, hp⟩ := hp
  have hR := FurtherProofs.VerlindeRow.exists_verlindeTheory (h := h) (hC.isFiniteType ())
    (hC.isIndecomposable ())
  obtain ⟨R, ψ, h1, h2, h3, h4, h5⟩ := hR
  have hχ := hp R ψ fun A _ Φ g b p m W hW v => h5 A Φ g b p m W hW v
  obtain ⟨χ, hχ⟩ := hχ
  refine ⟨hb, hid, R, χ, ψ, h1, h2, h3, fun {p q} T W hW θ v => ?_,
    fun W hW => R.exists_exactPairing_circle W hW, fun W => ⟨exists_curves W, ?_⟩⟩
  · have hv := hχ T W hW θ (PiTensorProduct.map (fun _ => χ.symm.toLinearMap) v)
    with_reducible exact (congrArg (PiTensorProduct.lift (τ.powerProduct (finrank ℂ L) q))
      (R.operationOn_map_symm χ W v)).symm.trans hv
  rintro r X _ ⟨e'⟩
  choose g hg using fun i => exists_isOfType_analyticPoints (X i)
  have hf (g : ℕ) (m : ℤ) (hm : (m : ℂ) = Verlinde.number C h g) :
      Function.invFun (Int.cast : ℤ → ℂ) (Verlinde.number C h g) = m :=
    hm ▸ Function.leftInverse_invFun Int.cast_injective m
  exact (R.partitionFunction_eq_prod (fun g W hW => (hf g _ (h4 g W hW)).symm) hg W e').trans
    (Finset.prod_congr rfl fun i _ => hf _ _ (lineBundleIndex_eq_number hG hC hcor (hg i) h))

end KTheory.ConjugationTwisting
