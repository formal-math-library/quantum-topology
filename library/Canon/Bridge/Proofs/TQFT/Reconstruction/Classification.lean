/-
The classification of extended surfaces in the category of weighted bordisms.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Dagger
import Canon.Other.Proofs.Lemmas.Category.Monoidal.ClosedComposites
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# The classification of extended surfaces

In the category of weighted bordism classes an orientation preserving diffeomorphism gives a
unitary isomorphism of extended surfaces whatever their Lagrangians are, as the round trip is a
self-adjoint class and so has weight zero.  Hence every extended surface is unitarily isomorphic
to a nested product of chosen connected surfaces, one of each Euler characteristic.

## Main results

* `Canon.ExtendedSurface.exists_unitary_iso_nest`.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.ExtendedSurface

variable {S T : ExtendedSurface}

/-- An orientation preserving diffeomorphism composed with the reversed one is the identity. -/
theorem ofDiffeomorph_comp_symm (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    ofDiffeomorph φ hφ ≫ ofDiffeomorph φ.symm hφ.symm_diffeomorph = 𝟙 S := by
  refine hom_ext (Bord.isoOfDiffeomorph (X := S.toBord) (Y := T.toBord) φ hφ).hom_inv_id ?_
  have h : dag (ofDiffeomorph φ hφ ≫ ofDiffeomorph φ.symm hφ.symm_diffeomorph) =
      ofDiffeomorph φ hφ ≫ ofDiffeomorph φ.symm hφ.symm_diffeomorph := by
    rw [dag_comp, ← dag_ofDiffeomorph φ hφ, dag_dag]
  have hw := congrArg (fun f : S ⟶ S => f.weight) h
  simp only [dag_weight] at hw
  show _ = (0 : ℤ)
  omega

/-- Surfaces diffeomorphic with their orientations are unitarily isomorphic, whatever their
Lagrangians. -/
theorem exists_unitary_iso_of_diffeomorph (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    ∃ e : S ≅ T, dag e.hom = e.inv :=
  ⟨{ hom := ofDiffeomorph φ hφ
     inv := ofDiffeomorph φ.symm hφ.symm_diffeomorph
     hom_inv_id := ofDiffeomorph_comp_symm φ hφ
     inv_hom_id := ofDiffeomorph_comp_symm φ.symm hφ.symm_diffeomorph },
    dag_ofDiffeomorph φ hφ⟩

/-- **Every extended surface is unitarily isomorphic to a product of the chosen connected
surfaces**, one for each Euler characteristic. -/
theorem exists_unitary_iso_nest (X : ℕ → ExtendedSurface)
    (hX : ∀ g, ConnectedSpace (X g).surface.carrier ∧
      HasEulerChar (X g).surface.carrier (2 - 2 * (g : ℤ))) (A : ExtendedSurface) :
    ∃ (L : List ℕ) (e : A ≅ MonoidalElbows.nest X L), dag e.hom = e.inv := by
  suffices H : ∀ M : ClosedOrientedManifold 2, ∀ A : ExtendedSurface, A.surface = M →
      ∃ (L : List ℕ) (e : A ≅ MonoidalElbows.nest X L), dag e.hom = e.inv from H _ A rfl
  intro M
  induction M using ClosedOrientedManifold.induction_components with
  | hempty M hM =>
    rintro A rfl
    let φ : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.empty 2).carrier :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun x => isEmptyElim x
        contMDiff_invFun := fun x => isEmptyElim x }
    exact ⟨[], exists_unitary_iso_of_diffeomorph (S := A) (T := ExtendedSurface.empty) φ
      fun x => isEmptyElim x⟩
  | hunion M Y Z hY ih f hf =>
    rintro A rfl
    have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology Y
    have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology Z
    obtain ⟨LY, hLY⟩ := Canon.exists_isLagrangian Y.cupForm_isAlt
    obtain ⟨LZ, hLZ⟩ := Canon.exists_isLagrangian Z.cupForm_isAlt
    obtain ⟨L, e, he⟩ := ih ⟨Z, LZ, hLZ⟩ rfl
    obtain ⟨g, e₀, -⟩ := StandardSurface.exists_diffeomorph_standardSurface Y
    have : ConnectedSpace (X g).surface.carrier := (hX g).1
    obtain ⟨φ, hφ⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar (S := Y)
      (S' := (X g).surface)
      ((StandardSurface.hasEulerChar_surface g).of_homeomorph e₀.toHomeomorph.symm) (hX g).2
    obtain ⟨a, ha⟩ := exists_unitary_iso_of_diffeomorph (S := ⟨Y, LY, hLY⟩) (T := X g) φ hφ
    obtain ⟨b, hb⟩ := exists_unitary_iso_of_diffeomorph (S := A)
      (T := (⟨Y, LY, hLY⟩ : ExtendedSurface) ⊗ ⟨Z, LZ, hLZ⟩) f.symm hf.symm_diffeomorph
    refine ⟨g :: L, b ≪≫ MonoidalCategory.tensorIso a e, ?_⟩
    show dag (b.hom ≫ (a.hom ⊗ₘ e.hom)) = (a.inv ⊗ₘ e.inv) ≫ b.inv
    rw [dag_comp, dag_tensorHom, ha, hb, he]

end Canon.ExtendedSurface

end
