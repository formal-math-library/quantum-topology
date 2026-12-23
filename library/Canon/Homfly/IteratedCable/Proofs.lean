/-
Proof of the deformation of the coloured HOMFLYPT invariants of iterated cables.
-/
import Canon.Homfly.IteratedCable.Statements
import Canon.Lemmas.FurtherTheory.AlgebraicCable.Iterated
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Deformation.CableInvariants
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage
import Canon.Lemmas.SkeinStructure.TorusLoops.Relations
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue

/-!
# The deformed invariants of iterated cables of the unknot

The proof of `Homfly.FramedAnnulus.exists_deformation_eval_cable`.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra SkeinStructure
open SkeinStructure.UnknotEvaluation SkeinStructure.TorusLoops

/-- Route: the evaluation and the traces of closed braids come from
`SkeinStructure.UnknotEvaluation.existsUnique_isUnknotEvaluation`, through the planar map of the
twist and circle relations `SkeinStructure.BandBridge.exists_planeMap`, and give
`SkeinStructure.UnknotEvaluation.apply_powerSum_of_skeinTrace`; the embedding of the symmetric
functions with `s_μ` at `Q_μ` is `SkeinStructure.exists_schurEmbedding_parameters`, and takes `p_k`
to `P_k` by `SkeinStructure.map_powerSum` over `SkeinStructure.AnnulusClosure.exists_closureMap`;
the torus skein algebra satisfies the brackets of the specialised elliptic Hall algebra by
`SkeinStructure.TorusLoops.exists_bracketFamily_torus`; the specialisation at `σ = σ̄ = s`, with the
representation of Macdonald operators and its ray maps, is
`SkeinStructure.Deformation.exists_deformation_of_skein`.  In it the representation on symmetric
functions is `SkeinStructure.Deformation.exists_isMacdonaldRepresentation`, its value at
`σ = σ̄ = s`, where the Macdonald polynomials become Schur functions, is
`SkeinStructure.Deformation.exists_specialisedRepresentation`, it agrees with gluing on the two axes
by `SkeinStructure.Deformation.boundaryAction_one_zero` and
`SkeinStructure.Deformation.exists_boundaryAction_zero_left`, hence on the glued curves by
`SkeinStructure.foldr_cableMap_eq`, and the evaluations agree by
`SkeinStructure.Deformation.eval_symmetric`.  The cabling lemma, that gluing the curves one after
the other is the map of the inclusions, is `FurtherTheory.foldr_boundaryAction_eq`.  Departures: the
source compares the evaluations on Schur functions, by the hook formula for the unknot and
Macdonald's evaluation formula; here they are compared on power sums, so neither is used.  The
action of SL₂(ℤ) on the elliptic Hall algebra is not used either: the symmetric functions map to
every ray by `SkeinStructure.existsUnique_isRayMap`. -/
theorem exists_deformation_eval_cable_proved {R L : Type} [Field R] [Field L]
    [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
    [Algebra (MvPolynomial (Fin 3) ℚ) L] [IsFractionRing (MvPolynomial (Fin 3) ℚ) L]
    (s v : Rˣ) (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
    (σ σ' w : Lˣ) (hσ : (σ : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 0))
    (hσ' : (σ' : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 1))
    (hw : (w : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 2)) :
    let q : L := (σ : L) ^ 2
    let t : L := (σ' : L) ^ 2
    let c : ℕ → L := fun k => (σ : L)⁻¹ ^ k - (σ : L) ^ k
    let ε : MvPolynomial ℕ L →ₐ[L] L := principalSpecialization t⁻¹ ((w : L) ^ 2)
    let atS : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 0, X 1]
    (∃! ev, IsUnknotEvaluation v s ev) ∧
    (∀ μ : YoungDiagram, ∃ Q, IsIdempotentClosure v s μ Q) ∧
    (∀ x : {x : ℤ × ℤ // x ≠ 0}, 0 < (x : ℤ × ℤ).1 → Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1 →
      ∃! φ : MvPolynomial ℕ L →ₐ[L] nonnegative q t, IsRayMap c x φ) ∧
    (∃! ρ, IsMacdonaldRepresentation q t ρ) ∧
    ∀ ρ, IsMacdonaldRepresentation q t ρ → ∀ ev, IsUnknotEvaluation v s ev →
    ∀ xs : List {x : ℤ × ℤ // x ≠ 0},
      (∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1) →
      ∀ d : ℕ, ∃ a b : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
        ∀ φ : {x : ℤ × ℤ // x ≠ 0} → MvPolynomial ℕ L →ₐ[L] nonnegative q t,
          (∀ x ∈ xs, IsRayMap c x (φ x)) →
          let G := xs.foldr (fun x G => ρ (φ x G) 1) (schur L μ)
          ∃ P D : MvPolynomial (Fin 3) ℚ, atS D ≠ 0 ∧
            ε G * algebraMap _ L D = algebraMap _ L P ∧
            ∀ Q, IsIdempotentClosure v s μ Q →
            ∀ γs δs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
              γs.map (fun γ => (γ 0 0, γ 1 0)) = xs.map Subtype.val →
              δs.map (fun δ => (δ 0 0, -δ 1 0)) = xs.map Subtype.val →
              let F := γs.foldr
                (fun γ F => boundaryAction v s (TorusAlgebra.decorate _ _ _ γ F) 1) Q
              F = δs.foldr (fun δ F => FurtherTheory.algebraicCableMap v s δ F) Q ∧
                ((s ^ a * v ^ b : Rˣ) : R) * (algebraMap _ R (atS P) / algebraMap _ R (atS D)) =
                  ev F := by
  have hsne : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1 := fun n hn =>
    zpow_parameter_ne_one hs hn
  have hz : (s : R) - ↑s⁻¹ ≠ 0 := fun h => by
    refine hsne 2 two_ne_zero (Units.ext ?_)
    have h' : (s : R) = (↑s⁻¹ : R) := sub_eq_zero.1 h
    simp only [zpow_two, Units.val_mul, Units.val_one]
    nth_rw 2 [h']
    exact s.mul_inv
  have hv2 : (v : R) ^ 2 ≠ 1 := fun h => by
    have h' : s ^ (0 : ℤ) * v ^ (2 : ℤ) = 1 := Units.ext (by simpa [zpow_two, pow_two] using h)
    exact two_ne_zero ((zpow_mul_zpow_eq_one_iff hs hv).1 h').2
  have := charZero_of_algebra_mvPolynomial R
  have hst := (exists_subfield_transcendental_parameters hs hv).1
  obtain ⟨hev, hclos⟩ := existsUnique_isUnknotEvaluation hz hv2
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  obtain ⟨T, -, -, hT, hbracket⟩ := exists_bracketFamily_torus hsne
  obtain ⟨h₁, h₂, h₃, h₄, h⟩ := Deformation.exists_deformation_of_skein s v hs hv σ σ' w hσ hσ' hw
    hev (fun ev h k hk => apply_powerSum_of_skeinTrace hsne hv2 (hclos ev h) hk) ι
    (fun k hk => SkeinStructure.map_powerSum τ hτ htr hblock ι hschur hst k hk) hschur T hT
    hbracket
  refine ⟨h₁, h₂, h₃, h₄, fun ρ hρ ev hev xs hxs d => ?_⟩
  obtain ⟨a, b, hab⟩ := h ρ hρ ev hev xs hxs d
  refine ⟨a, b, fun μ hμ φ hφ => ?_⟩
  obtain ⟨P, D, hD, hPD, hval⟩ := hab μ hμ φ hφ
  exact ⟨P, D, hD, hPD, fun Q hQ γs δs hγs hδs =>
    ⟨FurtherTheory.foldr_boundaryAction_eq v s Q (hγs.trans hδs.symm), hval Q hQ γs hγs⟩⟩

end Homfly.FramedAnnulus

end
