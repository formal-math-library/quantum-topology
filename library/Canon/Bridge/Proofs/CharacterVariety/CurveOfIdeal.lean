import Canon.Bridge.Proofs.CharacterVariety.Curve
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.LiftedIdealPoint

/-!
# Curves of characters from prime ideals

For a finitely generated group the ideal of a curve of characters in the sense of
`Canon.CharacterVariety.IsCurve` is the vanishing ideal of a curve of the character variety, and
an ideal point of it is an ideal point of that curve.

## Main statement

* `CharacterVariety.exists_curve_isIdealPoint`: the curve and the point of an ideal point of a
  prime ideal, with the same regular trace functions.
-/

open AlgebraicSet

namespace CharacterVariety

variable {G : Type*} [Group G]

/-- An ideal point of a prime ideal of the character ring of a finitely generated group is an
ideal point of a curve of characters, with the same function field and trace functions. -/
theorem exists_curve_isIdealPoint [Group.FG G]
    {P : Ideal (Canon.CharacterVariety.coordinateRing G)} [P.IsPrime]
    {x : ValuationSubring P.ResidueField} (hx : Canon.CharacterVariety.IsIdealPoint P x) :
    ∃ (C : Curve (characterCoordinateRing G)) (x' : Place ℂ C.functionField)
      (e : C.functionField →ₐ[ℂ] P.ResidueField),
      C.IsIdealPoint x' ∧ (∀ z, z ∈ x'.ring ↔ e z ∈ x) ∧ ∀ γ : G, e (curveTrace C γ) =
        algebraMap _ P.ResidueField (Canon.CharacterVariety.regularTraceFunction G γ) := by
  have hft : Algebra.FiniteType ℂ (characterCoordinateRing G) :=
    Canon.CharacterVariety.finiteType_coordinateRing_of_fg (G := G)
  have hdim : ringKrullDim (Canon.CharacterVariety.coordinateRing G ⧸ P) = 1 :=
    hx.isCurve.dim_eq_one
  have hmax : ∀ Q : Ideal (Canon.CharacterVariety.coordinateRing G), Q.IsPrime →
      P < Q → Q.IsMaximal := by
    intro Q hQ hlt
    have : Ring.KrullDimLE 1 (Canon.CharacterVariety.coordinateRing G ⧸ P) :=
      Ring.krullDimLE_iff.2 hdim.le
    have hPQ : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := by
      rw [Ideal.mk_ker]; exact hlt.le
    have hp : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hPQ
    have hne : Q.map (Ideal.Quotient.mk P) ≠ ⊥ := fun h => hlt.not_ge fun a ha => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← h]
      exact Ideal.mem_map_of_mem _ ha
    have := Ideal.isMaximal_of_isPrime_of_ne_bot (Q.map (Ideal.Quotient.mk P)) hne
    have h := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (K := Q.map (Ideal.Quotient.mk P))
    rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hPQ] at h
  have hnot : ¬ P.IsMaximal := fun h => by
    have h0 := ringKrullDim_eq_zero_of_isField
      (F := Canon.CharacterVariety.coordinateRing G ⧸ P)
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).1 h)
    rw [h0] at hdim
    exact zero_ne_one hdim
  obtain ⟨C, -, hC⟩ := exists_curve_of_isPrime (characterCoordinateRing G)
    characterCoordinateRing.exists_forall_eq_apply
    characterCoordinateRing.eq_of_forall_apply_eq P (hQ := ‹P.IsPrime›) hnot hmax
  refine ⟨C, ?_⟩
  subst hC
  exact ⟨⟨x, hx.algebraMap_mem, hx.toIsSmoothModelPoint.isDiscreteValuationRing⟩,
    AlgHom.id ℂ _, hx.exists_pole, fun z => Iff.rfl, fun γ => rfl⟩

end CharacterVariety
