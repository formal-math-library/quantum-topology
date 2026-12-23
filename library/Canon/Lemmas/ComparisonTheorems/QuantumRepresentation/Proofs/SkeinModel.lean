/-
The skein space of a Heegaard splitting is the vector space of the splitting surface.
-/
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyVector
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SplittingSpace

/-!
# The skein space of a splitting and the vector space of the surface

Let the surface of `S` split the 3-sphere.  The skein module of the first handlebody modulo the
kernel of the Hopf pairing is the space `V_p(S)`: a framed link in the handlebody goes to the vector
of the closed handlebody with this link.  A framed link of the thickened surface acts on `V_p(S)` by
gluing the cylinder with this link, and on the skein space by pushing the link into the handlebody.

## Main result

* `ComparisonTheorems.QuantumRepresentation.exists_linearEquiv_handlebodyVector`: the identification.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions FurtherNotions.QuantumAction

noncomputable section

namespace ComparisonTheorems.QuantumRepresentation

variable {S : ExtendedSurface} {g : ℕ} (s : HeegaardSplitting S.surface.orientation g)
  {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)

include hp hA

/-- **The skein space of a splitting is the vector space of its surface.**  The skein space is
identified with `V_p(S)` such that the class of a framed link of the first handlebody is the vector
of every closed first handlebody with this link, and that the operator of a framed link of the
thickened surface is the map of the cylinder with the squeezed link. -/
theorem exists_linearEquiv_linkMap :
    ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S,
      (∀ (H : BordismB (ClosedOrientedManifold.empty 2) S.surface)
        (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j →
          ∀ (L : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡∂ (2 + 1)) H.carrier),
            j '' (K : Set H.carrier) = Subtype.val '' (L : Set s.lower) →
              Θ (BHMVSpace.ofLink s ℂ A L) =
                StateSpace.mk p A (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty S) K) ∧
      ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ))
        (K : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier),
        (K : Set (BordismB.cylinder S.surface).carrier) =
          squeeze S.surface '' (L : Set (S.surface.carrier × ℝ)) →
        Θ.conj (skeinOperator s ℂ A
          (SkeinModule.mk (thickenedOrientation S.surface.orientation) ℂ A L)) =
            (theory hp hA).linkMap (cylinder S) K := by
  let e := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  have he : S.surface.orientation.Preserves S.surface.orientation e :=
    Manifold.Orientation.Preserves.id _
  obtain ⟨H₀, j₀, ι, ε, hj₀, hji₀, hjo₀, hjr₀, hjb₀, hjι, hι, hε, hcol⟩ :=
    exists_handlebody_isInside s S.surface he
  obtain ⟨Θ, hΘ, hop⟩ := exists_linearEquiv_of_collar s hp hA he hε
    (H := (⟨H₀, 0⟩ : ExtendedBordismB ExtendedSurface.empty S)) hι hcol
  refine ⟨Θ, fun H j ⟨_, hj, hji, hjo, hjr, hjb⟩ L K hL => (hΘ L).trans (mk_eq_mk_of_image_eq
    (H := (⟨H₀, 0⟩ : ExtendedBordismB ExtendedSurface.empty S))
    (H' := (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty S))
    (hasUniqueValues hp (IsPrimitiveRoot.coe_units_iff.2
      (hA ▸ IsPrimitiveRoot.orderOf A))).hasInvariantVectors rfl hj₀ hji₀ hjo₀ hj hji hjo
    (hjr₀.trans hjr.symm) (fun y => (hjb₀ y).trans (hjb y).symm) ?_), fun L K hK => ?_⟩
  · rw [hL, FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves,
      image_image]
    exact image_congr fun y _ => hjι y
  · have h := hop (SkeinModule.mk (thickenedOrientation S.surface.orientation) ℂ A L)
    rw [SkeinModule.map_mk_of_coe_eq (L' := L) (e.contMDiff.prodMap contMDiff_id)
      (e.injective.prodMap injective_id) (preserves_prodMap_id he) (by simp [e])] at h
    rw [← surfaceMap_mk hp hA hK]
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply]
    refine (LinearMap.congr_fun h (Θ.symm v)).symm.trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Θ.apply_symm_apply]

/-- **The identification by vectors.**  The skein space of a splitting is identified with `V_p(S)`
such that a framed link of the first handlebody has exactly one vector, the image of its class, and
that the operator of a framed link of the thickened surface acts by gluing the cylinder with this
link. -/
theorem exists_linearEquiv_handlebodyVector :
    ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S,
      (∀ (L : FramedLink (𝓡 3) s.lower) (x : StateSpace p A S),
        (∃ (H : BordismB (ClosedOrientedManifold.empty 2) S.surface)
          (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (K : FramedLink (𝓡∂ (2 + 1)) H.carrier),
          IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j ∧
            j '' (K : Set H.carrier) = Subtype.val '' (L : Set s.lower) ∧
            x = StateSpace.mk p A (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty S) K) ↔
          x = Θ (BHMVSpace.ofLink s ℂ A L)) ∧
      ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)) ⦃E : ExtendedSurface⦄
        [IsEmpty E.surface.carrier] (M X : ExtendedBordismB E S)
        (K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
        (J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
        (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : (cylinder S).toBordismB.carrier → X.toBordismB.carrier),
        M.IsGluing (cylinder S) X j₁ j₂ →
          (J : Set X.toBordismB.carrier) = j₁ '' (K : Set M.toBordismB.carrier) ∪
            j₂ '' (squeeze S.surface '' (L : Set (S.surface.carrier × ℝ))) →
          Θ.conj (skeinOperator s ℂ A
            (SkeinModule.mk (thickenedOrientation S.surface.orientation) ℂ A L))
              (StateSpace.mk p A M K) = StateSpace.mk p A X J := by
  obtain ⟨Θ, hΘ, hop⟩ := exists_linearEquiv_linkMap s hp hA
  refine ⟨Θ, fun L x => ⟨?_, ?_⟩, fun L E _ M X K J j₁ j₂ hg hJ => ?_⟩
  · rintro ⟨H, j, K, hH, hK, rfl⟩
    exact (hΘ H j hH L K hK).symm
  · rintro rfl
    obtain ⟨H, j, ι, -, hj, hji, hjo, hjr, hjb, hjι, hι, -⟩ :=
      exists_handlebody_isInside s (e := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) S.surface
        (Manifold.Orientation.Preserves.id _)
    have hH : IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j :=
      ⟨Manifold.Orientation.Preserves.id _, hj, hji, hjo, hjr, hjb⟩
    have hL : j '' (L.map ι : FramedLink (𝓡∂ (2 + 1)) H.carrier) =
        Subtype.val '' (L : Set s.lower) := by
      rw [FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves, image_image]
      exact image_congr fun y _ => hjι y
    exact ⟨H, j, L.map ι, hH, hL, hΘ H j hH L _ hL⟩
  · have hL := FramedLink.coe_map (contMDiff_squeeze S.surface) (injective_squeeze S.surface)
      (preserves_squeeze S.surface) L
    rw [hop L _ hL]
    exact theory_linkMap_mk hp hA hg
      (hJ.trans (congrArg (fun C => j₁ '' (K : Set M.toBordismB.carrier) ∪ j₂ '' C) hL.symm))

end ComparisonTheorems.QuantumRepresentation
