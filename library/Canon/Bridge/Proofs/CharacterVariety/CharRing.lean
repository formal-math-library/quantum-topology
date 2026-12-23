import Canon.CharacterVariety.Abelian
import Canon.Lemmas.AlgebraicSet.Components
import Canon.Lemmas.CharacterVariety.CharRing
import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Other.Proofs.CharacterVariety.NonabelianPart
import Canon.Other.Proofs.Lemmas.CharacterVariety.UniversalProperty
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Universal character rings and components of characters in the two parts of the library

`CharacterVariety.CharRing ℂ G`, the invariants of `GL₂(ℂ)`, is isomorphic to
`Canon.CharacterVariety.characterRing G`, the invariants of `SL₂(ℂ)`.  The minimal primes of the
ring of functions on the characters of a finitely generated group are the ideals of its
irreducible components, so `Canon.CharacterVariety.HasAbelianAndNonabelianComponent` says that the
components are the abelian characters and one further set.

## Main results

* `CharacterVariety.isReduced_charRing_iff`
* `CharacterVariety.hasAbelianAndNonabelianComponent_iff`
* `CharacterVariety.ncard_componentIdeals`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace CharacterVariety

variable (G : Type*) [Group G]

/-- The two universal representation algebras are isomorphic. -/
def repRingEquiv : RepRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.representationRing G :=
  AlgEquiv.ofAlgHom (RepRing.liftHom (Canon.CharacterVariety.universalRepresentation G))
    (Canon.CharacterVariety.evalRepresentation (RepRing.univRep ℂ G))
    (Canon.CharacterVariety.map_universalRepresentation_injective fun g => by
      rw [Canon.CharacterVariety.map_comp_apply, Canon.CharacterVariety.map_evalRepresentation]
      exact Subtype.ext (RepRing.map_liftHom_univMatrix _ g))
    (RepRing.algHom_ext_univMatrix ℂ G fun g => by
      ext i j
      have h := congrFun (congrFun (RepRing.map_liftHom_univMatrix (k := ℂ)
        (Canon.CharacterVariety.universalRepresentation G) g) i) j
      simp only [Matrix.map_apply, AlgHom.comp_apply, AlgHom.id_apply] at h ⊢
      rw [h]
      exact Canon.CharacterVariety.evalRepresentation_universalMatrix (RepRing.univRep ℂ G) g i j)

/-- The isomorphism sends universal matrices to universal matrices. -/
theorem map_repRingEquiv_univMatrix (g : G) :
    (RepRing.univMatrix ℂ G g).map (repRingEquiv G) =
      Canon.CharacterVariety.universalMatrix G g :=
  RepRing.map_liftHom_univMatrix (Canon.CharacterVariety.universalRepresentation G) g

/-- Conjugation by a matrix of `SL₂(ℂ)` corresponds to the endomorphism of its inverse. -/
theorem repRingEquiv_conjHom (A : SL(2, ℂ)) (x : RepRing ℂ G) :
    repRingEquiv G (RepRing.conjHom ℂ G (Matrix.SpecialLinearGroup.toGL A⁻¹) x) =
      Canon.CharacterVariety.conjugationAction G A (repRingEquiv G x) := by
  refine DFunLike.congr_fun (RepRing.algHom_ext_univMatrix ℂ G (f :=
      (repRingEquiv G).toAlgHom.comp
        (RepRing.conjHom ℂ G (Matrix.SpecialLinearGroup.toGL A⁻¹)))
    (g := (Canon.CharacterVariety.conjugationAction G A).comp (repRingEquiv G).toAlgHom)
    fun g => ?_) x
  rw [RepRing.map_comp_conjHom_univMatrix]
  have h2 : (RepRing.univMatrix ℂ G g).map
      ((Canon.CharacterVariety.conjugationAction G A).comp (repRingEquiv G).toAlgHom) =
      (Canon.CharacterVariety.universalMatrix G g).map
        (Canon.CharacterVariety.conjugationAction G A) := by
    rw [← map_repRingEquiv_univMatrix, Matrix.map_map]
    rfl
  have h3 := congrArg Subtype.val (Canon.CharacterVariety.map_conjugationAction G A g)
  rw [h2]
  refine Eq.trans ?_ h3.symm
  rw [← map_inv, ← map_inv, inv_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  congr 1
  congr 1
  exact map_repRingEquiv_univMatrix G g

/-- An element is fixed by `GL₂(ℂ)` exactly when its image is fixed by `SL₂(ℂ)`. -/
theorem repRingEquiv_mem_characterRing_iff (x : RepRing ℂ G) :
    repRingEquiv G x ∈ Canon.CharacterVariety.characterRing G ↔ x ∈ CharRing ℂ G := by
  rw [Canon.CharacterVariety.mem_characterRing]
  refine ⟨fun h P => ?_, fun h A => ?_⟩
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self P.1.det
    have hc0 : c ≠ 0 := fun h0 => (P.isUnit.map Matrix.detMonoidHom).ne_zero (by
      simp [hc, h0])
    let A : SL(2, ℂ) := ⟨c⁻¹ • P.1, by
      rw [Matrix.det_smul, Fintype.card_fin, hc]
      field_simp⟩
    have hP : RepRing.conjHom ℂ G P =
        RepRing.conjHom ℂ G (Matrix.SpecialLinearGroup.toGL A⁻¹⁻¹) := by
      refine RepRing.conjHom_eq_of_smul ℂ G P _ c ?_
      rw [inv_inv]
      show P.1 = c • c⁻¹ • P.1
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [hP]
    exact (repRingEquiv G).injective ((repRingEquiv_conjHom G A⁻¹ x).trans (h A⁻¹))
  · rw [← repRingEquiv_conjHom, h]

/-- The two universal character rings are isomorphic. -/
def charRingEquiv : CharRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.characterRing G :=
  AlgEquiv.ofBijective
    (((repRingEquiv G).toAlgHom.comp (CharRing ℂ G).val).codRestrict _ fun x =>
      (repRingEquiv_mem_characterRing_iff G x.1).2 x.2)
    ⟨fun x y h => Subtype.ext ((repRingEquiv G).injective (congrArg Subtype.val h)),
      fun y => ⟨⟨(repRingEquiv G).symm y.1, (repRingEquiv_mem_characterRing_iff G _).1
          (by rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩,
        Subtype.ext ((repRingEquiv G).apply_symm_apply y.1)⟩⟩

/-- The universal character ring is reduced in one library exactly when it is in the other. -/
theorem isReduced_charRing_iff :
    IsReduced (CharRing ℂ G) ↔ IsReduced (Canon.CharacterVariety.characterRing G) :=
  ⟨fun _ => isReduced_of_injective (charRingEquiv G).symm (charRingEquiv G).symm.injective,
    fun _ => isReduced_of_injective (charRingEquiv G) (charRingEquiv G).injective⟩

variable [Group.FG G]

/-- The component ideals are as many as the irreducible components. -/
theorem ncard_componentIdeals :
    (Canon.CharacterVariety.componentIdeals G).ncard =
      (AlgebraicSet.irreducibleComponents (characterCoordinateRing G)).ncard :=
  (AlgebraicSet.ncard_irreducibleComponents (characterCoordinateRing G)
    characterCoordinateRing.exists_forall_eq_apply).symm

/-- Abelian characters and one further component: the two formulations agree. -/
theorem hasAbelianAndNonabelianComponent_iff :
    Canon.CharacterVariety.HasAbelianAndNonabelianComponent G ↔
      ∃ C : Set (characterSet G), C ≠ abelianCharacters G ∧
        AlgebraicSet.irreducibleComponents (characterCoordinateRing G) =
          {abelianCharacters G, C} := by
  have hZ := AlgebraicSet.irreducibleComponents_eq_image_minimalPrimes
    (characterCoordinateRing G) characterCoordinateRing.exists_forall_eq_apply
  have hinj := AlgebraicSet.zeroLocus_injOn_minimalPrimes
    (characterCoordinateRing G) characterCoordinateRing.exists_forall_eq_apply
  let Z : Ideal (characterCoordinateRing G) → Set (characterSet G) :=
    fun P => AlgebraicSet.zeroLocus (characterCoordinateRing G) (P : Set _)
  constructor
  · rintro ⟨P, Q, hPQ, hP, χ, hχ, hna⟩
    have hab : Z P = abelianCharacters G := Set.ext fun χ => hP χ
    refine ⟨Z Q, fun h => ?_, ?_⟩
    · exact hna (h ▸ hχ : χ ∈ abelianCharacters G)
    · rw [hZ, show minimalPrimes (characterCoordinateRing G) =
          ({P, Q} : Set (Ideal (characterCoordinateRing G))) from hPQ]
      exact (Set.image_pair Z P Q).trans (by rw [hab])
  · rintro ⟨C, hne, hC⟩
    rw [hZ] at hC
    have hab : abelianCharacters G ∈ Z '' minimalPrimes (characterCoordinateRing G) :=
      hC ▸ Set.mem_insert _ _
    have hC' : C ∈ Z '' minimalPrimes (characterCoordinateRing G) :=
      hC ▸ Set.mem_insert_of_mem _ rfl
    obtain ⟨P, hP, hPab⟩ := hab
    obtain ⟨Q, hQ, hQC⟩ := hC'
    refine ⟨P, Q, Set.Subset.antisymm (fun R hR => ?_) ?_, fun χ => ?_, ?_⟩
    · have hR' := hC ▸ Set.mem_image_of_mem _ hR
      rcases hR' with h | h
      · exact Or.inl (hinj hR hP (h.trans hPab.symm))
      · exact Or.inr (hinj hR hQ ((Set.mem_singleton_iff.1 h).trans hQC.symm))
    · rintro R (rfl | rfl)
      exacts [hP, hQ]
    · exact Set.ext_iff.1 hPab χ
    · by_contra hall
      push Not at hall
      refine hne ?_
      -- a component inside another is equal to it
      have hsub : C ⊆ abelianCharacters G := fun χ hχ =>
        hall χ ((Set.ext_iff.1 hQC χ).2 hχ)
      have h1 : C ∈ AlgebraicSet.irreducibleComponents (characterCoordinateRing G) := by
        rw [hZ, hC]; exact Set.mem_insert_of_mem _ rfl
      have h2 : abelianCharacters G ∈
          AlgebraicSet.irreducibleComponents (characterCoordinateRing G) := by
        rw [hZ, hC]; exact Set.mem_insert _ _
      exact hsub.antisymm (h1.2 h2.1 hsub)

end CharacterVariety

end
