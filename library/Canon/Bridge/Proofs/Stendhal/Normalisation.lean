/-
Shifted identifications that turn an action of the Kac–Moody 2-category into induction and
restriction.
-/
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Lemmas.KacMoody.ShiftedLowerAdjunction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Normalisation
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Normalising an action of Khovanov and Lauda's 2-category on the modules over `T^λ`

Suppose that a pseudofunctor on the shifted 1-morphisms of `KacMoody.U` is identified, content by
content, with the finite-dimensional graded modules over the blocks of `T^λ`, so that the shifted
identities are shifts and the shifts of `E_i` are shifted restrictions along a black strand.
Shifting the identification of each content by a potential makes `F_i` without shift left adjoint
to restriction and `E_i` without shift the restriction shifted by `d_i (1 - ⟨h_i, wt ν⟩)`.

## Main statements

* `KacMoody.exists_normalised_identification`: the shifted identification.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

universe u v w

open Canon.GradedLeftModule Canon.TensorProductAlgebra
open Canon.Stendhal.Components (loopIndex exists_shiftPotential)

variable {I : Type u} {X : Type w} [AddCommGroup X] {k : Type v} [Field k]
  {C : QuantumGroup.CartanDatum I} {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  {P : Canon.KLRParameters C.toOther k} {ℓ : ℕ} {lam : Fin ℓ → I → ℕ}

variable [Fact (IsBubbleCompatible α h Q c)]

/-- An identification shifted at each content by a potential turns `F_i` into a left adjoint of
restriction and `E_i` into a shifted restriction. -/
theorem exists_normalised_identification :
    letI := U.grading k α h Q c C hα hQ₀ hQ
    ∀ (Φ : Pseudofunctor (Shifted (U k α h Q c)) Cat.{max u v, max u v + 1})
      [∀ x, Preadditive (Φ.obj x)] [∀ x, Linear k (Φ.obj x)] {wt : (I →₀ ℕ) → X},
      (∀ ν i, h i (wt ν) = loopIndex C.toOther lam ν i) →
      ∀ (e₀ : ∀ (μ : X) (ν : I →₀ ℕ), wt ν = μ → (Φ.obj ⟨U.obj k α h Q c μ⟩ ≌
          (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory)),
      (∀ μ ν hν, (e₀ μ ν hν).functor.Additive ∧ Functor.Linear k (e₀ μ ν hν).functor) →
      (∀ μ ν hν (t : ℤ), Nonempty ((e₀ μ ν hν).inverse ⋙
        (Φ.map (Shifted.shift (𝟙 (U.obj k α h Q c μ)) t)).toFunctor ⋙ (e₀ μ ν hν).functor ≅
          finiteShiftFunctor t)) →
      (∀ (μ μ' : X) (i : I) (hμ : μ + α i = μ') (ν : I →₀ ℕ)
          (hν : wt (ν + Finsupp.single i 1) = μ) (hν' : wt ν = μ') (t : ℤ),
        Nonempty ((e₀ μ _ hν).inverse ⋙
          (Φ.map (Shifted.shift (U.E k α h Q c i μ μ' hμ) t)).toFunctor ⋙ (e₀ μ' ν hν').functor ≅
            restrictAt P lam ν i ⋙ finiteShiftFunctor t)) →
      ∃ Θ : ∀ (μ : X) (ν : I →₀ ℕ), wt ν = μ → (Φ.obj ⟨U.obj k α h Q c μ⟩ ≌
          (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory),
        (∀ μ ν hν, (Θ μ ν hν).functor.Additive ∧ Functor.Linear k (Θ μ ν hν).functor) ∧
        (∀ μ ν hν (t : ℤ), Nonempty ((Θ μ ν hν).inverse ⋙
          (Φ.map (Shifted.shift (𝟙 (U.obj k α h Q c μ)) t)).toFunctor ⋙ (Θ μ ν hν).functor ≅
            finiteShiftFunctor t)) ∧
        (∀ (μ μ' : X) (i : I) (hμ : μ - α i = μ') (ν : I →₀ ℕ) (hν : wt ν = μ)
            (hν' : wt (ν + Finsupp.single i 1) = μ'),
          Nonempty ((Θ μ ν hν).inverse ⋙
            (Φ.map (Shifted.shift (U.F k α h Q c i μ μ' hμ) 0)).toFunctor ⋙
              (Θ μ' _ hν').functor ⊣ restrictAt P lam ν i)) ∧
        ∀ (μ μ' : X) (i : I) (hμ : μ + α i = μ') (ν : I →₀ ℕ)
            (hν : wt (ν + Finsupp.single i 1) = μ) (hν' : wt ν = μ'),
          Nonempty ((Θ μ _ hν).inverse ⋙
            (Φ.map (Shifted.shift (U.E k α h Q c i μ μ' hμ) 0)).toFunctor ⋙
              (Θ μ' ν hν').functor ≅
            restrictAt P lam ν i ⋙
              finiteShiftFunctor ((C.d i : ℤ) * (1 - loopIndex C.toOther lam ν i))) := by
  let _ := U.grading k α h Q c C hα hQ₀ hQ
  intro Φ _ _ wt hcoroot e₀ hlinear hshift hE
  obtain ⟨pot, hpot⟩ := exists_shiftPotential C.toOther lam fun i => -(C.d i : ℤ)
  have hpot' : ∀ ν i, pot (ν + Finsupp.single i 1) - pot ν =
      (C.d i : ℤ) * (loopIndex C.toOther lam ν i - 1) := fun ν i => by
    rw [hpot, QuantumGroup.CartanDatum.toOther_d]
    ring
  let Θ := fun μ ν hν => (e₀ μ ν hν).trans (finiteShiftEquivalence.{max u v} (pot ν))
  -- `E_i` with any shift, in the shifted identification
  have key : ∀ (μ μ' : X) (i : I) (hμ : μ + α i = μ') (ν : I →₀ ℕ)
      (hν : wt (ν + Finsupp.single i 1) = μ) (hν' : wt ν = μ') (t : ℤ),
      Nonempty ((Θ μ _ hν).inverse ⋙
        (Φ.map (Shifted.shift (U.E k α h Q c i μ μ' hμ) t)).toFunctor ⋙ (Θ μ' ν hν').functor ≅
          restrictAt P lam ν i ⋙
            finiteShiftFunctor (-pot (ν + Finsupp.single i 1) + t + pot ν)) := by
    intro μ μ' i hμ ν hν hν' t
    obtain ⟨e⟩ := hE μ μ' i hμ ν hν hν' t
    exact ⟨shiftConjugateRestrictIso _ e _ _⟩
  refine ⟨Θ, fun μ ν hν => ?_, fun μ ν hν t => ?_, fun μ μ' i hμ ν hν hν' => ?_,
    fun μ μ' i hμ ν hν hν' => ?_⟩
  · obtain ⟨_, _⟩ := hlinear μ ν hν
    exact ⟨inferInstanceAs ((e₀ μ ν hν).functor ⋙ finiteShiftFunctor _).Additive,
      inferInstanceAs (Functor.Linear k ((e₀ μ ν hν).functor ⋙ finiteShiftFunctor _))⟩
  · obtain ⟨e⟩ := hshift μ ν hν t
    exact ⟨Functor.isoWhiskerLeft (finiteShiftFunctor (-pot ν))
        (Functor.isoWhiskerRight e (finiteShiftFunctor (pot ν)) ≪≫ finiteShiftAdd _ _) ≪≫
      finiteShiftAdd _ _ ≪≫ finiteShiftCongr (by abel)⟩
  · have hμ' : μ' + α i = μ := by rw [← hμ, sub_add_cancel]
    obtain ⟨adj⟩ := U.nonempty_adjunction_map_shift C hα hQ₀ hQ i hμ hμ' Φ
    obtain ⟨e⟩ := key μ' μ i hμ' ν hν' hν ((C.d i : ℤ) * (h i μ - 1))
    have ht : -pot (ν + Finsupp.single i 1) + (C.d i : ℤ) * (h i μ - 1) + pot ν = 0 := by
      subst hν
      rw [hcoroot]
      linear_combination -(hpot' ν i)
    exact ⟨((Θ μ ν hν).symm.toAdjunction.comp (adj.comp (Θ μ' _ hν').toAdjunction)).ofNatIsoRight
      (Functor.associator _ _ _ ≪≫ e ≪≫ Functor.isoWhiskerLeft _ (finiteShiftCongr ht ≪≫
        finiteShiftZero) ≪≫ Functor.rightUnitor _)⟩
  · obtain ⟨e⟩ := key μ μ' i hμ ν hν hν' 0
    exact ⟨e ≪≫ Functor.isoWhiskerLeft _ (finiteShiftCongr (by
      linear_combination -(hpot' ν i)))⟩

end KacMoody

end
