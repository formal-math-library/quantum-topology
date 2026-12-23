/-
Collared two-dimensional bordisms are squares of 2-bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedTwoSurface
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedSquare

/-!
# Bordisms between bordisms as squares

A bordism between bordisms of signed points, whose source and target are slabs of Moore bordisms,
is the square of a 2-bordism between them, by an orientation-preserving diffeomorphism which
respects the four collars near the faces.

## Main results

* `Bridge.Bord2.exists_twoBordism`.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

variable {P Q : BordismPoints ℤˣ} {M N : ClosedOrientedManifold 0}

/-- A bordism between bordisms whose faces are slabs of Moore bordisms is the square of a
2-bordism between these, rel collars. -/
theorem exists_twoBordism {Mo No : MooreBordism P Q}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space) {S T : BordismB M N}
    (W : BordismB.TwoBordism S T)
    (ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo)
    (hoS : ∀ x, S.orientation.PreservesAt
      (Manifold.Orientation.ofOther (normalise Mo).toSubmanifold.orientation) (slabPoint ∘ ψS) x)
    (hinS : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψS (S.inCollar p) = slabInCollar Mo (p.1, eM p.2))
    (houtS : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψS (S.outCollar p) = slabOutCollar Mo (p.1, eN p.2))
    (ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No)
    (hoT : ∀ x, T.orientation.PreservesAt
      (Manifold.Orientation.ofOther (normalise No).toSubmanifold.orientation) (slabPoint ∘ ψT) x)
    (hinT : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψT (T.inCollar p) = slabInCollar No (p.1, eM p.2))
    (houtT : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψT (T.outCollar p) = slabOutCollar No (p.1, eN p.2)) :
    ∃ (R : Canon.TwoBordism Mo No)
      (Φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ Square R),
      W.orientation.Preserves (squareOrientation R) Φ ∧ ∃ η : ℝ, 0 < η ∧
        (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < η →
          Φ (W.sourceCollar p) = squareSourceCollar R (p.1, ψS p.2)) ∧
        (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < η →
          Φ (W.targetCollar p) = squareTargetCollar R (p.1, ψT p.2)) ∧
        (∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < η →
          Φ (W.inCollar p) = squareInCollar R (p.1, sideDiffeomorph (M := M.forget) eM p.2)) ∧
        ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < η →
          Φ (W.outCollar p) = squareOutCollar R (p.1, sideDiffeomorph (M := N.forget) eN p.2) := by
  obtain ⟨R, F, ε, hsurf, hor⟩ :=
    exists_square_surface eM eN W ψS hoS hinS houtS ψT hoT hinT houtT
  obtain ⟨Φ₀, hval₀, η, hη, cs, ct, ci, co⟩ := exists_diffeomorph_square hsurf
  let Φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ Square R := Φ₀
  have hval : ∀ x : W.carrier, squareVal (Φ x) = F x := hval₀
  have hsq := contMDiff_squarePoint (S := R) |>.comp Φ.contMDiff
  refine ⟨R, Φ, fun x => ?_, η, hη, cs, ct, ci, co⟩
  refine preservesAt_square (Φ.mdifferentiable (by simp) x) ?_
  refine preservesAt_of_forall_interior (hsq.of_le (by simp)) (fun y => ?_)
    (fun y hy => hor (squarePoint ∘ Φ) hval y hy) x
  refine SignedSubmanifold.bijective_mfderiv_of_incl ((hsq y).mdifferentiableAt (by simp))
    (by rw [finrank_prod, finrank_euclideanSpace_fin]) ?_
  rw [show (normaliseSurface R).toSubmanifold.incl ∘ (squarePoint ∘ Φ) = F from funext hval]
  exact hsurf.injective_mfderiv y

end Bridge.Bord2
