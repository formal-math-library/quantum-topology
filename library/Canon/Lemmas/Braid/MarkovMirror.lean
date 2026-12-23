import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.Mirror
import Canon.Lemmas.Braid.Stabilisation

/-!
# Markov equivalence and mirror images

The mirror images of two Markov equivalent braids are Markov equivalent
(`Braid.MarkovEquiv.mirror`).
-/

namespace Braid

/-- Reading a braid on one more strand commutes with the mirror image. -/
theorem BraidGroup.mirror_inclSucc (n : ℕ) (β : BraidGroup n) :
    mirror (n + 1) (inclSucc n β) = inclSucc n (mirror n β) := by
  have h : (mirror (n + 1)).comp (inclSucc n) = (inclSucc n).comp (mirror n) :=
    hom_ext fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, inclSucc_σ, mirror_σ, mirror_σ, map_inv,
        inclSucc_σ]
  exact DFunLike.congr_fun h β

/-- The mirror image of a stabilisation is a stabilisation of the mirror image. -/
theorem IsStabilisation.mirror {x y : Σ n, BraidGroup n} (h : IsStabilisation x y) :
    IsStabilisation ⟨x.1, BraidGroup.mirror x.1 x.2⟩ ⟨y.1, BraidGroup.mirror y.1 y.2⟩ := by
  obtain ⟨i, hi, rfl | rfl⟩ := h
  · refine ⟨i, hi, Or.inr ?_⟩
    simp only [map_mul, BraidGroup.mirror_inclSucc, BraidGroup.mirror_σ]
  · refine ⟨i, hi, Or.inl ?_⟩
    simp only [map_mul, map_inv, BraidGroup.mirror_inclSucc, BraidGroup.mirror_σ, inv_inv]

/-- The mirror images of Markov equivalent braids are Markov equivalent. -/
theorem MarkovEquiv.mirror {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    MarkovEquiv ⟨x.1, BraidGroup.mirror x.1 x.2⟩ ⟨y.1, BraidGroup.mirror y.1 y.2⟩ := by
  induction h with
  | rel x y h =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases h with ⟨α, rfl⟩ | h | h
    · exact Or.inl ⟨BraidGroup.mirror x.1 α, by simp only [map_mul, map_inv]⟩
    · exact Or.inr (Or.inl h.mirror)
    · exact Or.inr (Or.inr h.mirror)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Braid
