import Canon.Lemmas.ComplementaryLemmas.Quasicategory.HomotopyType
import Canon.Lemmas.ComplementaryLemmas.Spectral.PairingAddition

/-!
# Extending biextensions to all stacks

If all stacks are spectra of algebras, a biextension extends to all stacks.
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet
open AlgebraicGeometry.Spectral ComplementaryLemmas.Spectral.PairingAddition

noncomputable section

namespace ComplementaryLemmas.Spectral.UnderlyingBundle

section

variable {Q Q' T T' T'' : SSet.{w}} (G : Q' ⟶ Q) [IsIso G]
  {X : T ⟶ Q ⊗ nerve (AsSmall.{w} FinBasedSet.Skel)}
  {Y : T' ⟶ Q ⊗ nerve (AsSmall.{w} FinBasedSet.Skel)}
  {Z : T'' ⟶ Q ⊗ nerve (AsSmall.{w} FinBasedSet.Skel)}

instance : IsIso (pairingSourceRestrict G X Y) := by
  unfold pairingSourceRestrict
  infer_instance

omit [IsIso G] in
/-- The base of the restriction of a pairing. -/
theorem pairingSourceRestrict_comp_pairingBase :
    pairingSourceRestrict G X Y ≫ pairingBase X Y =
      pairingBase (restrictCMon G X) (restrictCMon G Y) ≫ G ▷ _ := by
  let ι : CMonPairing X Y (𝟙 _) := ⟨pairingBase X Y, Category.comp_id _⟩
  have h : (ι.restrict G).map ≫ pullback.fst _ _ ≫ 𝟙 _ = _ :=
    congrArg (_ ≫ ·) pullback.condition
  rw [Category.comp_id] at h
  exact (pullback.lift_fst _ _ _).symm.trans (h.trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι.restrict G).map_proj)))

/-- A pairing of restrictions along an isomorphism is the restriction of a pairing. -/
theorem exists_restrict_eq
    (μ : CMonPairing (restrictCMon G X) (restrictCMon G Y) (restrictCMon G Z)) :
    ∃ ν : CMonPairing X Y Z, (ν.restrict G).map = μ.map := by
  refine ⟨⟨inv (pairingSourceRestrict G X Y) ≫ μ.map ≫ pullback.fst _ _, ?_⟩, ?_⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, pairingSourceRestrict_comp_pairingBase, Category.assoc,
      pullback.condition, ← μ.map_proj, Category.assoc]
    rfl
  · refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans ?_)
      ((pullback.lift_snd _ _ _).trans μ.map_proj.symm)
    exact IsIso.hom_inv_id_assoc _ _

end

end ComplementaryLemmas.Spectral.UnderlyingBundle
