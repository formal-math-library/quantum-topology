/-
The skein algebra of the torus acting on the skein of the solid torus.
-/
import Canon.Homfly.SolidTorusSkein.Statements
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Fundamental
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Independence.CoreClosure
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.Independence.OrderedProducts
import Canon.Lemmas.SkeinStructure.Meridian.ClosureEigen
import Canon.Lemmas.SkeinStructure.SolidTorus.CollarAction
import Canon.Lemmas.SkeinStructure.SolidTorus.Generation
import Canon.Lemmas.SkeinStructure.SolidTorus.HorizontalProducts
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique
import Canon.Lemmas.SkeinStructure.SolidTorus.Polynomial
import Canon.Lemmas.SkeinStructure.SolidTorus.Split
import Canon.Lemmas.SkeinStructure.TorusLoops.Relations
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# The skein of the solid torus as a module over the skein algebra of the torus

The brackets of the slope elements make their action on the skein of the solid torus a Fock
representation on the closed idempotents, the images of the Schur functions.  So the operators of
the longitudes are independent, and the curves `A_m` freely generate the skein, `C⁺` being the
algebra of symmetric functions.

## Main results

* `Homfly.FramedAnnulus.torusAlgebra_action_proved`: the theorem.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open SymmetricFunction
open scoped TensorProduct

/-- Gluing onto the boundary makes the skein of the solid torus a module over the skein algebra of
the torus and over the elliptic Hall algebra; `C⁺` is the algebra of symmetric functions, with
`Q_λ` going to `s_λ`, and `C` is the polynomial algebra on the curves `A_m`, the tensor product of
its two halves.

Route: gluing is a homomorphism by `SkeinStructure.exists_algHom_collarAction`, and the pullback
is along `FurtherTheory.existsUnique_algEquiv_w`.  Lukac's isomorphism is
`SkeinStructure.exists_schurEmbedding_parameters`, from the closure map of the Hecke algebras and
the map to the skein of the planar annulus, with `SkeinStructure.isIdempotentClosure_unique`, and
the fundamental theorem `FurtherTheory.SymmetricLimit.bijective_ofComplete`; the
eigenvalues of the meridian are `SkeinStructure.Meridian.boundaryAction_meridian_schur`, and
reversal of the strings gives `C⁻` by `SkeinStructure.nonempty_algEquiv_negativeSubalgebra`.
Turaev's basis is not cited: the `A_m` generate by resolution of diagrams and are free by
`SkeinStructure.exists_algEquiv_windingClosure`, as the operators of the longitudes are
independent in the Fock representation `SkeinStructure.isFockAction_boundaryAction`; the split
into the two halves is `SkeinStructure.bijective_lift_mul`. -/
theorem torusAlgebra_action_proved {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    (∃ ρ : TorusAlgebra v s →ₐ[K] Module.End K (AnnulusAlgebra v s),
      ρ.toLinearMap = boundaryAction v s) ∧
    (∃ (Ψ : EllipticHall.DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s)
      (ρ' : EllipticHall.DiagonalAlgebra s →ₐ[K] Module.End K (AnnulusAlgebra v s)),
      Ψ = (TorusAlgebra.mortonSamuelsonIso s v hs hv).symm ∧
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s),
        TorusAlgebra.IsSlopePowerSum v s x P →
          Ψ (((s : K)⁻¹ ^ Int.gcd x.1 x.2 - (s : K) ^ Int.gcd x.1 x.2) •
            EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) = P) ∧
      ∀ (y : EllipticHall.DiagonalAlgebra s) (c : AnnulusAlgebra v s),
        ρ' y c = boundaryAction v s (Ψ y) c) ∧
    (∃ Φ : positiveSubalgebra v s ≃ₐ[K] SymmetricFunctionRing K,
      ∀ μ : YoungDiagram, (∃ Q, IsIdempotentClosure v s μ Q) ∧
        ∀ Q, IsIdempotentClosure v s μ Q → ∃ hQ : Q ∈ positiveSubalgebra v s,
          Φ ⟨Q, hQ⟩ = SymmetricFunctionRing.ofComplete K (SymmetricFunction.schur K μ)) ∧
    (∀ a b : AnnulusAlgebra v s, a * b = b * a) ∧
    (∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} K ≃ₐ[K] AnnulusAlgebra v s,
      ∀ m, Θ (MvPolynomial.X m) = windingClosure v s m) ∧
    Function.Bijective (TensorProduct.lift
      (((Algebra.lmul K (AnnulusAlgebra v s)).toLinearMap.comp
        (positiveSubalgebra v s).val.toLinearMap).compl₂
          (negativeSubalgebra v s).val.toLinearMap)) ∧
    Nonempty (negativeSubalgebra v s ≃ₐ[K] SymmetricFunctionRing K) ∧
    Nonempty (AnnulusAlgebra v s ≃ₐ[K] SymmetricFunctionRing K ⊗[K] SymmetricFunctionRing K) := by
  have : CharZero K := SkeinStructure.charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨τ, hτ, htr, hblock⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ρ, hρ⟩ := SkeinStructure.exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell
  obtain ⟨W, -, hWs, hP, hW⟩ := SkeinStructure.TorusLoops.exists_bracketFamily_torus (v := v) hs'
  obtain ⟨ι, hι, hrange, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  have hcore := SkeinStructure.map_complete_one_eq_core τ hτ hschur
  -- `C⁺` is the algebra of symmetric functions
  let Φ : positiveSubalgebra v s ≃ₐ[K] MvPolynomial ℕ K :=
    ((AlgEquiv.ofInjective ι hι).trans (Subalgebra.equivOfEq _ _ hrange)).symm
  let e : MvPolynomial ℕ K ≃ₐ[K] SymmetricFunctionRing K :=
    AlgEquiv.ofBijective _ (FurtherTheory.SymmetricLimit.bijective_ofComplete K)
  have hΦ : ∀ μ : YoungDiagram, (∃ Q, IsIdempotentClosure v s μ Q) ∧
      ∀ Q, IsIdempotentClosure v s μ Q → ∃ hQ : Q ∈ positiveSubalgebra v s,
        Φ.trans e ⟨Q, hQ⟩ = SymmetricFunctionRing.ofComplete K (SymmetricFunction.schur K μ) :=
    fun μ => by
      refine ⟨⟨_, hschur μ⟩, fun Q hQ => ?_⟩
      obtain rfl := SkeinStructure.isIdempotentClosure_unique (τ _) (hτ _) hQ (hschur μ)
      refine ⟨hrange ▸ AlgHom.mem_range_self ι _, congrArg e ?_⟩
      exact (AlgEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  -- the curves `A_m` are free
  have hFock := SkeinStructure.isFockAction_boundaryAction hs'
    (q := s ^ (-2 : ℤ)) (fun n hn h => hs' ((-2) * n) (by omega) (by rw [zpow_mul, h])) hW
    (hP _ _ (SkeinStructure.isSlopePowerSum_decorate_one v s hs')).symm hι hcore
    (neg_ne_zero.2 (mul_ne_zero (EllipticHall.qDiff_ne_zero s hs' one_ne_zero) (Units.ne_zero v)))
    (SkeinStructure.Meridian.boundaryAction_meridian_schur τ hτ hs' hP hW ι hcore hschur)
  obtain ⟨Θ, hΘ⟩ := SkeinStructure.exists_algEquiv_windingClosure v s τ hτ htr hblock
    (fun n h => by_contra fun hn => hs' n hn h) (fun m => W (m, 0))
    (fun m hm => hWs (m, 0) (by simp [hm])) hFock.linearIndependent_horizontal
  rw [← boundaryAction_eq_collarAction] at hρ
  have hiso (x : EllipticHall.Index) (P : TorusAlgebra v s)
      (hP : TorusAlgebra.IsSlopePowerSum v s x P) :
      (TorusAlgebra.mortonSamuelsonIso s v hs hv).symm (EllipticHall.DiagonalAlgebra.w s x) = P :=
    (AlgEquiv.symm_apply_eq _).2
      (((FurtherTheory.existsUnique_algEquiv_w s v hs hv).choose_spec.1.1 x x.2).2 P hP).symm
  refine ⟨⟨ρ, hρ⟩, ⟨_, ρ.comp (TorusAlgebra.mortonSamuelsonIso s v hs hv).symm.toAlgHom, rfl,
      fun x hx => hiso ⟨x, hx⟩,
      fun y c => LinearMap.congr_fun (LinearMap.congr_fun hρ _) c⟩,
    ⟨Φ.trans e, hΦ⟩, fun a b => FramedSkeinAlgebra.mul_comm_annulus _ _ _ a b, ⟨Θ, hΘ⟩,
    SkeinStructure.bijective_lift_mul Θ hΘ
      (SkeinStructure.positiveSubalgebra_eq_adjoin v s τ hτ htr hblock),
    (SkeinStructure.nonempty_algEquiv_negativeSubalgebra v s ⟨Φ⟩).map (·.trans e),
    (SkeinStructure.nonempty_algEquiv_tensor Θ).map (·.trans (Algebra.TensorProduct.congr e e))⟩

end Homfly.FramedAnnulus
