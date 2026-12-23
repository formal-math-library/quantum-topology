/-
The maps of a relabelling and of the relabelling read backwards.
-/
import Canon.Bridge.Proofs.BarNatan.BigonStates
import Canon.Bridge.Proofs.BarNatan.MoveReading
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedMorse
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieStack

/-!
# Relabellings read backwards

The disoriented map of a relabelling followed by that of its inverse is the identity: the signs
agree and the cylinders cancel.

## Main result

* `Canon.ClarkMorrisonWalker.relabelMap_comp_inverse`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology Sum
open LinkHomology.MovieStep (disorientedRelabelEntry relabelSign)

variable {R : Type} [CommRing R] {ω : Rˣ} {D E : LinkDiagram}

/-- A relabelling and its inverse have one sign. -/
theorem relabelSign_inverse (M : D.Relabelling E) (B : Finset (Fin D.numCrossings)) :
    relabelSign M.inverse.crossing (B.image M.crossing) = relabelSign M.crossing B := by
  refine congrArg (fun n => (-1 : ℤ) ^ n) ?_
  have hf : Finset.univ.filter (IsDisorientedAt E (B.image M.crossing)) =
      (Finset.univ.filter (IsDisorientedAt D B)).image M.crossing := by
    ext c
    obtain ⟨c, rfl⟩ := M.crossing.surjective c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.crossing.injective.mem_finset_image]
    exact isDisorientedAt_crossing M (fun x => M.crossing.injective.mem_finset_image) c
  rw [hf]
  exact inversionsOn_symm_image M.crossing _

/-- The entry of a relabelling followed by that of its inverse is that of the identity. -/
theorem relabelEntry_comp_inverse (M : D.Relabelling E) (B : Finset (Fin D.numCrossings)) :
    disorientedRelabelEntry R ω M B (B.image M.crossing) ≫
        disorientedRelabelEntry R ω M.inverse (B.image M.crossing) B = 𝟙 _ := by
  have hB : ∀ c, M.crossing c ∈ B.image M.crossing ↔ c ∈ B := fun c =>
    M.crossing.injective.mem_finset_image
  have hC : B = (B.image M.crossing).image M.inverse.crossing := by
    ext c
    simp [Finset.mem_image]
  have hC' : ∀ c, M.inverse.crossing c ∈ B ↔ c ∈ B.image M.crossing := fun c => by
    obtain ⟨c, rfl⟩ := M.crossing.surjective c
    simp
  rw [← Category.id_comp (disorientedRelabelEntry R ω M.inverse (B.image M.crossing) B),
    ← stateHom_crossingMate_refl (R := R) (ω := ω) E (B.image M.crossing),
    ← one_smul R (stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) (B.image M.crossing)
      (B.image M.crossing)) (samePoint E)),
    relabelEntry_comp_smul_comp M M.inverse rfl hC 1
      (isSeamPairing_crossingMate (D := D) (D' := D) (Equiv.refl _) B B)
      (isSeamPairing_crossingMate (D := E) (D' := E) (Equiv.refl _) _ _)
      (crossingMate_dressed M M.inverse (Equiv.refl _) (Equiv.refl _)
        (fun c => (M.crossing.symm_apply_apply c).symm) hB hC' (fun _ => Iff.rfl) fun _ => rfl)
      (join := samePoint D) fun p q => ?_,
    relabelSign_inverse, mul_one, ← Int.cast_mul]
  · rw [stateHom_crossingMate_refl, relabelSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      Int.cast_one, one_smul]
  · have key : ∀ x, (pointEquiv M).symm x = pointEquiv M.inverse x := fun x => by
      rcases x with ⟨c, i⟩ | k <;> rfl
    constructor
    · rintro ⟨x, hp, hq⟩
      obtain ⟨y, rfl⟩ : ∃ y, p = inl y := by
        rcases p with y | y
        exacts [⟨y, rfl⟩, absurd hp inr_ne_inl]
      obtain ⟨w, rfl⟩ : ∃ w, q = inr w := by
        rcases q with w | w
        exacts [absurd hq inl_ne_inr, ⟨w, rfl⟩]
      refine ⟨y, rfl, congrArg inr ((pointEquiv M).symm.injective ?_)⟩
      exact ((key w).trans (inr_injective hq)).trans (inl_injective hp).symm
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨_, rfl, congrArg inr (key x).symm⟩

/-- **The map of a relabelling followed by that of its inverse is the identity.** -/
theorem relabelMap_comp_inverse (M : D.Relabelling E) {hD : IsSquareZero R ω D}
    {hE : IsSquareZero R ω E} {φ : disorientedComplex D hD ⟶ disorientedComplex E hE}
    {ψ : disorientedComplex E hE ⟶ disorientedComplex D hD}
    (hφ : (LinkHomology.MovieStep.relabel M).IsDisorientedStepMap φ)
    (hψ : (LinkHomology.MovieStep.relabel M.inverse).IsDisorientedStepMap ψ) : φ ≫ ψ = 𝟙 _ := by
  refine eq_id_of_isDisorientedStepMap_relabel (identityRelabelling D) rfl rfl fun B B' => ?_
  rw [mapEntry_comp, Finset.sum_eq_single (B.image M.crossing), hφ, hψ]
  · by_cases h : B' = B
    · subst h
      rw [relabelEntry_comp_inverse, disorientedRelabelEntry,
        if_pos (show B' = B'.image (identityRelabelling D).crossing by simp [identityRelabelling])]
      have h1 : relabelSign (identityRelabelling D).crossing B' = 1 :=
        relabelSign_of_strictMono (fun _ _ h => h) B'
      rw [h1, Int.cast_one, one_smul]
      refine (Eq.trans ?_ (stateHom_crossingMate_refl D B')).symm
      refine congrArg (stateHom R ω _) ?_
      funext p q
      have hp : ∀ x, (identityRelabelling D).point x = x := fun x => by
        rcases x with ⟨c, s⟩ | i <;> rfl
      simp only [alongMap, samePoint, hp]
    · have h₁ : disorientedRelabelEntry R ω M.inverse (B.image M.crossing) B' = 0 := if_neg fun e =>
        h (e.trans (by ext c; simp [Finset.mem_image]))
      rw [h₁, Limits.comp_zero]
      exact (if_neg fun e => h (e.trans (by simp [identityRelabelling]))).symm
  · intro B₁ _ hne
    rw [hφ, disorientedRelabelEntry, if_neg hne, Limits.zero_comp]
  · exact fun hn => absurd (Finset.mem_univ _) hn

end Canon.ClarkMorrisonWalker

end
