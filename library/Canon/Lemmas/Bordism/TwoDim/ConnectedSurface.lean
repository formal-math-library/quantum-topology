/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BordismModel

/-!
# Connected surfaces with given circles

There is a connected surface of each genus with any number of incoming circles and any positive
number of outgoing circles: the incoming circles are merged by pairs of pants, then come handles,
and reversed pairs of pants split the last circle.

## Main results

* `BordismB.exists_isOfType_tensorPow`: these surfaces.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

variable {M N L M' N' : ClosedOrientedManifold 1}

/-- If every component of each of two bordisms contains an outgoing circle, the same holds for
their disjoint union. -/
theorem surjective_compOut_sum {W : BordismB M N} {W' : BordismB M' N'}
    (h : Function.Surjective W.compOut) (h' : Function.Surjective W'.compOut) :
    Function.Surjective (W.sum W').compOut := fun c => by
  obtain ⟨a, ha⟩ := (Sum.map_surjective.2 ⟨h, h'⟩)
    (ConnectedComponents.equivSum W.carrier W'.carrier c)
  refine ⟨(ConnectedComponents.equivSum N.carrier N'.carrier).symm a,
    (ConnectedComponents.equivSum W.carrier W'.carrier).injective ?_⟩
  rw [compOut_sum, _root_.Equiv.apply_symm_apply, ha]

/-- The components of a connected surface with an outgoing circle contain it. -/
theorem surjective_compOut_of_compCount {W : BordismB M N} [Nonempty N.carrier]
    (h : Hom.compCount (Hom.mk W : M ⟶ N) = 1) : Function.Surjective W.compOut := fun c => by
  obtain ⟨y⟩ : Nonempty N.carrier := inferInstance
  obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.1 h
  exact ⟨ConnectedComponents.mk y, (hc₀ _).trans (hc₀ c).symm⟩

/-- A bordism all of whose components contain an outgoing circle, followed by a connected class, is
connected. -/
theorem compCount_mk_comp_eq_one {W : BordismB M N} (hW : Function.Surjective W.compOut)
    {g : N ⟶ L} (hg : Hom.compCount g = 1) : Hom.compCount ((Hom.mk W : M ⟶ N) ≫ g) = 1 := by
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W W₂
  have hcomp : ((Hom.mk W : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ L) : M ⟶ L) = (Hom.mk X : M ⟶ L) :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  obtain ⟨c₂, hc₂⟩ := Fintype.card_eq_one_iff.1 hg
  rw [hcomp]
  refine Fintype.card_eq_one_iff.2 ⟨hX.compMap (.inr c₂), fun x => ?_⟩
  obtain ⟨v | v, rfl⟩ := hX.compMap_surjective x
  · obtain ⟨e, rfl⟩ := hW v
    rw [hX.compMap_edge, hc₂ (W₂.compIn e)]
  · rw [hc₂ v]

/-- Any number of circles can be merged by a connected surface of genus zero. -/
theorem exists_merge (p : ℕ) : ∃ f : BraidRep.tensorPow circle p ⟶ circle,
    Hom.compCount f = 1 ∧ Hom.genusSum f = 0 := by
  induction p with
  | zero => exact ⟨Hom.mk disc, compCount_mk_disc, genusSum_mk_disc⟩
  | succ p ih =>
    obtain ⟨f, hf, hg⟩ := ih
    obtain ⟨V, rfl⟩ := Hom.exists_rep f
    obtain ⟨W, hW⟩ := Hom.exists_rep (𝟙 circle)
    have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
    have h1 : Hom.compCount (Hom.mk W : circle ⟶ circle) = 1 := by
      rw [hW, Hom.compCount_id, card_circles_circle]
    have h2 : Hom.genusSum (Hom.mk W : circle ⟶ circle) = 0 := by
      rw [hW, Hom.genusSum_id]
    have h3 : Hom.compCount (Hom.mk (W.sum V) : circle ⊗ BraidRep.tensorPow circle p ⟶ _) = 2 := by
      exact (Hom.compCount_tensorHom (Hom.mk W : circle ⟶ circle) (Hom.mk V)).trans (by rw [h1, hf])
    have h4 : Hom.genusSum (Hom.mk (W.sum V) : circle ⊗ BraidRep.tensorPow circle p ⟶ _) = 0 := by
      exact (Hom.genusSum_tensorHom (Hom.mk W : circle ⟶ circle) (Hom.mk V)).trans (by rw [h2, hg])
    have h5 : Hom.compCount ((Hom.mk (W.sum V) : circle ⊗ BraidRep.tensorPow circle p ⟶
        circle ⊗ circle) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle)) = 1 :=
      compCount_mk_comp_eq_one (surjective_compOut_sum (surjective_compOut_of_compCount h1)
        (surjective_compOut_of_compCount hf)) compCount_mk_pants
    have key := Hom.genusSum_comp (Hom.mk (W.sum V) : circle ⊗ BraidRep.tensorPow circle p ⟶
      circle ⊗ circle) (Hom.mk pants : circle ⊗ circle ⟶ circle)
    rw [h3, h4, h5, compCount_mk_pants, genusSum_mk_pants, card_circles_tensorObj,
      card_circles_circle] at key
    exact ⟨_, h5, Nat.add_right_cancel (m := 3) (k := 0) key⟩

/-- **Connected surfaces** of each genus with any number of incoming circles and any positive number
of outgoing circles. -/
theorem exists_isOfType_tensorPow (g p m : ℕ) :
    ∃ W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle (m + 1)),
      Surface.IsOfType W.carrier g (p + (m + 1)) 0 := by
  obtain ⟨f, hf, hg⟩ := exists_merge p
  have h1 := Hom.compCount_comp_eq_one hf (isInSurjective_handlePow g)
  have h2 := Hom.genusSum_comp f (handlePow g)
  have h3 := Hom.compCount_comp_eq_one h1 (isInSurjective_coprodIter m)
  have h4 := Hom.genusSum_comp (f ≫ handlePow g) (coprodIter m)
  rw [h1, hf, hg, compCount_handlePow, genusSum_handlePow, card_circles_circle] at h2
  rw [h3, h1, compCount_coprodIter, genusSum_coprodIter, card_circles_circle] at h4
  obtain ⟨W, hW⟩ := Hom.exists_rep ((f ≫ handlePow g) ≫ coprodIter m)
  rw [← hW] at h3 h4
  have := connectedSpace_of_card_connectedComponents_eq_one W h3
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 h3
  have h5 := isOfType_carrier_of_connectedSpace W c
  have h6 : genus W c = g := by
    have h7 : ∑ c, genus W c = genus W c := Fintype.sum_eq_single c fun x hx => absurd (hc x) hx
    rw [Hom.genusSum_mk, h7] at h4
    omega
  rw [h6, card_circles_tensorPow_circle, card_circles_tensorPow_circle] at h5
  exact ⟨W, h5⟩

end BordismB
