/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.Analytic.ComplexPoints
import Canon.Bordism.PartitionFunction
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Bordism.TwoDim.SurfaceOperation
import Canon.ClassicalLanglands.Curve
import Canon.KTheory.FreedHopkinsTeleman
import Canon.KTheory.SurfaceCorrespondence.Components
import Canon.KTheory.SurfaceCorrespondence.LineBundleIndex
import Canon.KTheory.ThomClass.PushPull
import Canon.KTheory.TwistingPower.Product
import Canon.Surface.Basic
import Canon.TensorCat.Coordinate
import Canon.Verlinde.Basic

/-!
# The field theory of Freed, Hopkins and Teleman

The twisted equivariant `K`-theory of a simple, simply connected compact group acting on itself by
conjugation is the value on the circle of a two-dimensional field theory, whose operations are
pull-back and push-forward along the flat connections of surfaces.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup CategoryTheory MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal AlgebraicGeometry ClassicalLanglands BordismB
open scoped Matrix.Norms.L2Operator TensorProduct

namespace KTheory.ConjugationTwisting

/-- **The field theory of Freed, Hopkins and Teleman.**  Its values on closed surfaces are Euler
characteristics of line bundles on moduli spaces of bundles
(`KTheory.ConjugationTwisting.lineBundleIndex_eq_eulerCharacteristic`).

Let `G` be a simply connected group of unitary matrices with simple complexified Lie algebra `L` and
Cartan datum `C`, let `h ≥ 0`, and let `τ` be a twisting of `G`, acting on itself by conjugation, of
level `h + h^∨`; one exists.  Let `d = dim G` and `A = K^τ_G(G)` in degree `d`.  The restriction
`π₊` of the flat connections on a surface to the outgoing circles has a `K`-orientation `O T`, for
each type `T` of surfaces, chosen before the level and the twisting.  Products of `k` classes
identify `A^{⊗k}` with the twisted `K`-theory of `(G/G)^k`, the twistings `π₋^* τ` and `π₊^* τ` of
the flat connections on a surface can be identified, and some two-dimensional theory `R` over `ℤ`
has the following properties.

1. `R(S¹)` is `A`, and also the Verlinde ring with its unit, product and trace.
2. A surface with `p` incoming and `q` outgoing circles, connected or not, acts as `(π₊)_* π₋^*` for
   the orientation `O T` of its type, whichever identification of the twistings is used.
3. The cylinder with two outgoing ends gives the coproduct of the unit, and with the trace
   pairing it makes `A` its own exact dual: the trace pairing is inverse to it on both sides.
4. A closed surface goes to the index of `O(h)` on the moduli of its flat connections, the Euler
   characteristic (see `lineBundleIndex`).  The index needs a complex structure, with which the
   surface is a union of complex curves `X i`; there is one, and for each of them the index is the
   product of those of the curves.

Catalogue: qt-thm-freed-hopkins-teleman-theorem-2
First proved or stated (we believe): Freed, Hopkins, Teleman (2010), Consistent orientation of moduli spaces; Freed, Hopkins, Teleman (2011), Loop groups and twisted K-theory III; Teleman, Woodward (2009), The index formula on the moduli of G-bundles.
See more: teleman-five-lectures-tft p.12; teleman-five-lectures-tft p.9
Convention: in 2 each component has an outgoing circle, without which `π₊` is not representable and has no `(π₊)_*`; `O`, unnamed in the source, is chosen once, before levels, twistings and theories, so no sign is fitted to a level or theory; degree `d` is `-d` by periodicity. -/
theorem exists_tqft_pushPull {n : Type} [Fintype n] [DecidableEq n]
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
          (∀ W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (circle ⊗ circle),
            Surface.IsOfType W.carrier 0 2 0 →
            let A := R.obj circle
            let ω : 𝟙_ (ModuleCat.{0} ℤ) ⟶ A ⊗ A :=
              ε R.toFunctor ≫ R.map (Hom.mk W) ≫ δ R.toFunctor circle circle
            let e : A ⊗ A ⟶ 𝟙_ (ModuleCat.{0} ℤ) :=
              ModuleCat.homEquiv.symm (R.circleCounit.comp R.circleMul)
            ω.hom = R.circleComul.comp R.circleUnit ∧
            ∃ P : ExactPairing A A, P.coevaluation' = ω ∧ P.evaluation' = e) ∧
          ∀ W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1)),
            (∃ (r : ℕ) (X : Fin r → Over (Spec (CommRingCat.of ℂ))),
              (∀ i, IsSmoothProjectiveCurve (X i).hom) ∧
                Nonempty ((Σ i, analyticPoints (X i)) ≃ₜ W.carrier)) ∧
            ∀ (r : ℕ) (X : Fin r → Over (Spec (CommRingCat.of ℂ)))
              [∀ i, IsSmoothProjectiveCurve (X i).hom],
              Nonempty ((Σ i, analyticPoints (X i)) ≃ₜ W.carrier) →
                R.partitionFunction W = ∏ i, lineBundleIndex hG (X i) h :=
  sorry

end KTheory.ConjugationTwisting

end
