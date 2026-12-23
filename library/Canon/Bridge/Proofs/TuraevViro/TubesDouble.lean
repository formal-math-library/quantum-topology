/-
The double of the exterior of tubes in the 3-sphere as a glued bordism.
-/
import Canon.Bridge.Proofs.TuraevViro.DoubleCopies
import Canon.Bridge.Proofs.TuraevViro.TubesExterior
import Canon.Bridge.Proofs.TuraevViro.TubesStretching
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Double.Proofs

/-!
# The double of the exterior of tubes in the 3-sphere

The exterior of framed tubes in the 3-sphere, read as a bordism out of their tori and glued to
itself reversed, is connected, and as a closed oriented manifold it is the double of the space
outside the open unit tubes.  So its value at an odd level is the state sum of that space.

## Main results

* `Canon.TubeExterior.exists_tubesDouble`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

variable {k : ℕ} [Nonempty (Fin k)]

/-- **The double of the exterior of tubes in the 3-sphere.**  The exterior as a bordism out of the
tori, composed with its reverse, is connected; as a closed oriented manifold it has, for odd
`r ≥ 3`, as value of the invariant the state sum of every triangulation of the space outside the
open unit tubes. -/
theorem exists_tubesDouble {t : Fin k → Circle × ℂ → orientedSphereThree.carrier}
    (h : IsFramedLinkTubes orientedSphereThree.orientation t) :
    ConnectedSpace ((closedTubesExterior h).reverse.comp
      (closedTubesExterior h).reverse.reverse).carrier ∧
    ∃ (N : ClosedOrientedManifold 3)
      (κ : N.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ ((closedTubesExterior h).reverse.comp
        (closedTubesExterior h).reverse.reverse).carrier),
      IsOrientationPreserving N.orientation ((closedTubesExterior h).reverse.comp
        (closedTubesExterior h).reverse.reverse).orientation κ ∧
      ∀ r : ℕ, 3 ≤ r → Odd r →
        ∀ q a : ℂˣ, (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r) →
          (a : ℂ) = Complex.exp (Real.pi * Complex.I / r) →
          ∀ x, N.IsSO3RTInvariant r a x →
            ∀ G : GluedTriangulation ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ,
              G.so3TuraevViroSum r q = x := by
  set B := closedTubesExterior h
  set G := B.reverse.gluing B.reverse.reverse
  obtain ⟨hcomp, hpc, hχ, -, cs, hM, o, hbd⟩ :=
    IsFramedLinkTubes.exists_orientedAtlas_exterior (t := t) h
  obtain ⟨σ, hσ⟩ := exists_homeomorph_closedTubesExterior h
  have hseam : ∀ a b : B.carrier, G.inl a = G.inr b ↔
      a = b ∧ σ a ∈ (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun a b => by
    rw [hbd, hσ]
    exact inl_eq_inr_iff_mem_torus h a b
  have hBc : ConnectedSpace B.carrier :=
    σ.symm.surjective.connectedSpace σ.symm.continuous
  obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
  let y₀ : (tori k).carrier := toriIncl i₀ (FlatTorus.quot 0)
  have hconn : ConnectedSpace (B.reverse.comp B.reverse.reverse).carrier := by
    show ConnectedSpace G.Space
    have : ConnectedSpace B.reverse.carrier := hBc
    have : ConnectedSpace B.reverse.reverse.carrier := hBc
    have hu : range G.inl ∪ range G.inr = univ := eq_univ_of_forall G.exists_inl_or_inr
    rw [connectedSpace_iff_univ, ← hu]
    exact (isConnected_range G.continuous_inl).union
      ⟨G.inl (B.inCollar (y₀, 0)), mem_range_self _, B.inCollar (y₀, 0),
        (G.inl_collar_zero y₀).symm⟩
      (isConnected_range G.continuous_inr)
  obtain ⟨N, κ, hκ⟩ := (B.reverse.comp B.reverse.reverse).exists_closedOrientedManifold_diffeomorph
  refine ⟨hconn, N, κ, hκ, fun r hr hodd q a hq ha x hx T => ?_⟩
  let g₁ : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → N.carrier := fun z => κ.symm (G.inl (σ.symm z))
  let g₂ : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → N.carrier := fun z => κ.symm (G.inr (σ.symm z))
  have h₁ : IsClosedEmbedding g₁ :=
    (κ.symm.continuous.comp (G.continuous_inl.comp σ.symm.continuous)).isClosedEmbedding
      (κ.symm.injective.comp (G.inl_injective.comp σ.symm.injective))
  have h₂ : IsClosedEmbedding g₂ :=
    (κ.symm.continuous.comp (G.continuous_inr.comp σ.symm.continuous)).isClosedEmbedding
      (κ.symm.injective.comp (G.inr_injective.comp σ.symm.injective))
  have hun : range g₁ ∪ range g₂ = univ := eq_univ_of_forall fun z => by
    rcases G.exists_inl_or_inr (κ z) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl ⟨σ w, ((congrArg (fun v => κ.symm (G.inl v)) (σ.symm_apply_apply w)).trans
        (congrArg κ.symm hw)).trans (κ.symm_apply_apply z)⟩
    · exact .inr ⟨σ w, ((congrArg (fun v => κ.symm (G.inr v)) (σ.symm_apply_apply w)).trans
        (congrArg κ.symm hw)).trans (κ.symm_apply_apply z)⟩
  have heq : ∀ z z', g₁ z = g₂ z' ↔
      z = z' ∧ z ∈ (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun z z' => by
    refine κ.symm.injective.eq_iff.trans ((hseam _ _).trans ?_)
    rw [σ.symm.injective.eq_iff, σ.apply_symm_apply]
  have hne : ((𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ).Nonempty :=
    ⟨σ (B.inCollar (y₀, 0)),
      (hbd _).2 ((hσ _).symm ▸ (tubesStretching_mem_torus_iff h _).2 ⟨y₀, rfl⟩)⟩
  obtain ⟨o', D, hD, hDN⟩ := exists_isDouble_of_copies o hne N h₁ h₂ hun heq
  obtain ⟨-, -, -, hall⟩ :=
    so3TuraevViroSum_eq_rtInvariant_double_proved _ o' r hr hodd q hq a ha
  obtain ⟨z, -, hz⟩ := hall D hD
  rw [hz _ (.of_isSO3RTInvariant (hx.of_areOrientedHomeomorphic hDN.symm)) T, hχ, neg_zero,
    zpow_zero, one_mul]

end Canon.TubeExterior

end
