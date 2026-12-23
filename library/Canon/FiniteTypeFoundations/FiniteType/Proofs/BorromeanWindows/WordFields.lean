/-
Presentations by words satisfy the laws of word presentations.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.ClaspLine
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Word
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordTensor
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedSlots
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Exists
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.Pairs

/-!
# Classes presented by morphisms

A morphism presents a class when it is that of a word that does.  Every class is presented by a
word, and this relation has the laws of `WordPresentation`.

## Main results

* `FiniteTypeFoundations.exists_presentsWord`.
* `FiniteTypeFoundations.presentsWord_nil`.
* `FiniteTypeFoundations.wordPresentation_presentsHom`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.CylinderLie (leftBracketedWord length_word)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- Every class is presented by a word. -/
theorem exists_presentsWord (x : LagrangianClass g f) :
    ∃ W, PresentsWord (pairSigns f) (pairSigns g) W x.1 := by
  obtain ⟨M, hx, hM⟩ := x.2
  obtain ⟨T, hT, hTM⟩ := hM.exists_presents_isHomologyCube
  obtain ⟨T', -, hP, k, S, -, hS, -⟩ := exists_straightPresentation T hT
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hS.isSurgeryPresentation
    (leftBracketedWord g) (leftBracketedWord f) (length_word g) (length_word f)
  have h := PresentsWord.of_diagram (x := x.1) hS.isSurgeryPresentation.hasStandardEnds hD
    ⟨T', M, hS.isSurgeryPresentation, hP M hTM, hx⟩
  rw [hb, ht, boundarySigns_bulletWord, boundarySigns_bulletWord, length_word, length_word] at h
  exact ⟨_, h⟩

/-- The empty word presents the class of the cube. -/
theorem presentsWord_nil : PresentsWord [] [] [] (idClass 0).1 := by
  obtain ⟨c, hc, -⟩ := exists_presentsWord_of_readWord (n := 0) (m := 0) [] rfl (new := [])
    (acc := []) (A := 0) (B := 0) rfl (List.Perm.refl _) (fun u => u.elim finZeroElim finZeroElim)
  obtain ⟨W, hW⟩ := exists_presentsWord (idClass 0)
  have h : PresentsWord [] [] (W.map (Slab.addLeft [])) (LagrangianClass.tensor c (idClass 0)).1 :=
    (List.append_nil (W.map (Slab.addLeft []))) ▸ PresentsWord.tensor hc hW
  rw [Slab.addLeft_nil, List.map_id] at h
  have e₁ : (LagrangianClass.tensor c (idClass 0)).1 = (idClass 0).1 := h.unique hW
  have e₂ : LagrangianClass.tensor c (idClass 0) = c := by
    rw [idClass_zero]; exact LagrangianClass.tensor_cube c
  rw [e₂] at e₁
  exact e₁ ▸ hc

/-- **Presentations by words have the laws of word presentations.** -/
theorem wordPresentation_presentsHom :
    WordPresentation (fun φ c => PresentsHom φ c.1) where
  linkedPair := presentsHom_linkedPair
  unique := by
    rintro n φ c c' ⟨W, h, e, hc⟩ ⟨W', h', e', hc'⟩
    exact Subtype.ext (hc.eq_of_ofWord_eq hc' fun _ _ => e.trans e'.symm)
  comp := by
    rintro n m ψ φ c d ⟨W, h, e, hc⟩ ⟨W', h', e', hd⟩
    have hm := isPath_claspSlabs m
    refine ⟨_, (h'.append hm).append h, ?_, hc.comp hd⟩
    rw [ofWord_append (h'.append hm) h, ofWord_append h' hm, e, e', ofWord_claspSlabs m hm]
    exact Category.assoc _ _ _
  tensor := by
    rintro ψ ψ' d d' ⟨W, h, e, hd⟩ ⟨W', h', e', hd'⟩
    have p₁ := h'.addLeft (pairSigns 0)
    have p₂ := h.addRight (pairSigns 3)
    refine ⟨_, p₁.append p₂, ?_, hd.tensor hd'⟩
    refine (ofWord_append p₁ p₂).trans ?_
    rw [ofWord_map_addLeft _ h' p₁, ofWord_map_addRight _ h p₂, e, e']
    exact (tensorHom_def' _ _).symm
  idTensor := by
    rintro ψ d ⟨W, h, e, hd⟩
    have := (List.append_nil (W.map (Slab.addLeft []))) ▸
      presentsWord_nil.tensor (x := idClass 0) hd
    rw [Slab.addLeft_nil, List.map_id] at this
    exact ⟨W, h, e, this⟩
  linking := by
    intro n m W h new acc A B hread hperm hw
    obtain ⟨c, hc, hL⟩ := exists_presentsWord_of_readWord W h hread hperm hw
    exact ⟨c, ⟨W, h, rfl, hc⟩, hL⟩

end FiniteTypeFoundations

end
