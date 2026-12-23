/-
State spaces at opposite parameters.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SignTwist

/-!
# State spaces at opposite parameters

* `Canon.bhmvStateSpace.exists_signTwist`: a flip sign of space identifies the state spaces at
  the parameters `A` and `-A`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Canon.Skein (IsFlipSign IsTrivialCircleExtension)

variable {genera : List ℕ}

/-- A flip sign of space identifies the state spaces at opposite parameters. -/
theorem bhmvStateSpace.exists_signTwist
    {ε : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → ℤˣ}
    (hε : IsFlipSign (standardOrientation 3) ε)
    (hcirc : ∀ L L', IsTrivialCircleExtension (standardOrientation 3) L L' → ε L' = ε L)
    {A B : ℂˣ} (hAB : B = -A) :
    ∃ T : bhmvStateSpace ℂ A genera →ₗ[ℂ] bhmvStateSpace ℂ B genera, Surjective T ∧
      ∀ K, T (bhmvStateSpace.vector ℂ A K) =
        ((ε (K.map (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
          Subtype.val_injective
          (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv) :
            ℤ) : ℂ) • bhmvStateSpace.vector ℂ B K := by
  have hv := isOrientationPreserving_standardHandlebodyOrientation genera
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hε' := hε.comap (o := standardHandlebodyOrientation genera) hE
    contMDiff_subtype_val Subtype.val_injective hv.injective_mfderiv
  obtain ⟨T, hT⟩ := hε'.exists_negHom
    (Skein.comap_trivialCircle hcirc hE contMDiff_subtype_val Subtype.val_injective
      hv.injective_mfderiv) hAB
  obtain ⟨S, hS⟩ := hε.exists_negHom hcirc hAB
  refine ⟨Submodule.mapQ _ _ T fun x hx =>
    hε.mem_pairingRadical_negHom hS (ho := hv) hT hx, ?_, fun K => ?_⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with | H z => ?_
    induction z using SkeinModule.induction_on with
    | h0 => exact ⟨0, by rw [map_zero]; rfl⟩
    | hadd x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    | hmk r K =>
      refine ⟨Submodule.Quotient.mk ((r * (ε (K.map contMDiff_subtype_val Subtype.val_injective
        hv.injective_mfderiv) : ℤ)) • SkeinModule.mk _ ℂ A K), ?_⟩
      rw [Submodule.mapQ_apply, map_smul, hT, smul_smul, mul_assoc, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, mul_one]
  · show Submodule.mapQ _ _ T _ (Submodule.Quotient.mk _) = _
    rw [Submodule.mapQ_apply, hT, Submodule.Quotient.mk_smul]
    rfl

end Canon

end
