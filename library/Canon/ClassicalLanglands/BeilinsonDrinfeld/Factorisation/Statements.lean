/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BeilinsonDrinfeld.Factorisation
import Canon.ClassicalLanglands.IndScheme
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Beilinson–Drinfeld Grassmannians factorise
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.BeilinsonDrinfeld

/-- Let `k` be an algebraically closed field of characteristic zero, `X` a smooth connected curve
over `k` and `G = Spec H` a connected reductive group over `k`. For every finite non-empty `I`,
`Gr_I` is ind-projective over `X^I` and the trivial torsor is a section of it. For a surjection
`φ : J → I`, the map `Δ_φ` exhibits `Gr_I` as the base change of `Gr_J` along the diagonal
`X^I → X^J`, there is exactly one factorisation isomorphism `c_φ` over `U_φ`, and both respect
the unit sections. For a further surjection `ψ : K → J`, (a) `Δ_ψ ∘ Δ_φ = Δ_{φ ∘ ψ}`, and (b)
`Δ_ψ` maps `Gr_J` over `U_φ` into `Gr_K` over `U_{φ ∘ ψ}`, where
`c_{φ ∘ ψ} ∘ Δ_ψ = (∏ Δ_{ψ_i}) ∘ c_φ`.

Catalogue: qt-thm-w-gl-beilinson-drinfeld-grassmannian-factorisation
First proved or stated (we believe): Beilinson, Drinfeld (1990s), Quantization of Hitchin's integrable system and Hecke eigensheaves. -/
theorem indProjective_and_factorisation
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [ConnectedSpace X.left]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) :
    let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
    (∀ (I : Type u) [Finite I] [Nonempty I],
      IsIndProjectiveOnAlgebras (proj X G I) ∧ unit X G I ≫ proj X G I = 𝟙 _) ∧
    (∀ (I J : Type u) [Finite I] [Nonempty I] [Finite J] (φ : J → I) (hφ : Function.Surjective φ),
      IsPullback (proj X G I) (diagonal X G I hφ)
          (Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X φ))
            uliftFunctor.{u + 1})
          (proj X G J) ∧
        unit X G I ≫ diagonal X G I hφ =
          Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X φ))
            uliftFunctor.{u + 1} ≫ unit X G J ∧
        (∃! c : separatedGrassmannian X G φ ≅ blockProduct X G φ, IsFactorisation c) ∧
        ∀ c : separatedGrassmannian X G φ ≅ blockProduct X G φ, IsFactorisation c →
          ∀ (R : CommAlgCat.{u} (CommRingCat.of k))
            (x : ((algSpec (CommRingCat.of k)).rightOp.obj R).unop ⟶ power X J)
            (hx : IsBlockSeparated φ x) (i : I),
            (c.hom.app R ⟨(unit X G J).app R ⟨x⟩, hx⟩).1 i =
              (unit X G {j // φ j = i}).app R ⟨x ≫ powerMap X Subtype.val⟩) ∧
    ∀ (I J K : Type u) [Finite I] [Nonempty I] [Finite J] [Finite K] (φ : J → I) (ψ : K → J)
      (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ),
      diagonal X G I hφ ≫ diagonal X G J hψ = diagonal X G I (hφ.comp hψ) ∧
        ∀ (c : separatedGrassmannian X G φ ≅ blockProduct X G φ)
          (c' : separatedGrassmannian X G (φ ∘ ψ) ≅ blockProduct X G (φ ∘ ψ)),
          IsFactorisation c → IsFactorisation c' →
          ∀ (R : CommAlgCat.{u} (CommRingCat.of k))
            (a : (separatedGrassmannian X G φ).obj R),
            ∃ h : IsBlockSeparated (φ ∘ ψ) ((diagonal X G J hψ).app R a.1).x,
            ∀ i : I, (c'.hom.app R ⟨(diagonal X G J hψ).app R a.1, h⟩).1 i =
              (diagonal X G {j // φ j = i}
                  (show Function.Surjective (Subtype.map ψ (fun _ hl => hl) :
                      {l // (φ ∘ ψ) l = i} → {j // φ j = i}) from
                    fun ⟨j, hj⟩ => by obtain ⟨l, rfl⟩ := hψ j; exact ⟨⟨l, hj⟩, rfl⟩)).app R
                ((c.hom.app R a).1 i) := sorry

end AlgebraicGeometry.BeilinsonDrinfeld
