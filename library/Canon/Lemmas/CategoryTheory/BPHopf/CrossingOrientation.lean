/-
The orientation of the crossings in the axioms (r8) and (r9) of a BP Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Universal
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.BPHopf

/-!
# The orientation of the crossings in (r8) and (r9)

Interpreted in the relations between crossed sets of the symmetric group on three letters, whose
braiding is not symmetric, the axioms (r8) and (r9) with a crossing in place of its inverse fail.
So neither follows from the relations of the free category on a BP Hopf algebra, and the crossing
of two generators is not its inverse there.

* `CategoryTheory.FreeBPHopfCat.braid_not_congr_braidInv`: the crossing differs from its inverse.
* `CategoryTheory.FreeBPHopfCat.ribbonInv_comul_braid_not_congr`: (r8) with the crossing.
* `CategoryTheory.FreeBPHopfCat.braiding_eq_braid_not_congr`: (r9) with the crossing.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

open PROB FreeBPHopfCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

namespace BPHopfObj

/-- If the crossing is congruent to its inverse, the braiding of any BP Hopf algebra with itself
is its own inverse. -/
theorem braiding_eq_inv_of_congr (H : BPHopfObj X)
    (h : Congr FreeBPHopfCat.Relation (.braid 1 1) (.braidInv 1 1)) :
    (β_ X X).hom = (β_ X X).inv := by
  have e := Word.interp_congr X H.opInterp (fun hr => H.interp_relation _ _ _ _ hr) h
  rw [interp_braid_one, interp_braidInv_one] at e
  exact (cancel_mono _).1 ((cancel_epi _).1 e)

/-- If (r8) with the crossing is a congruence of words, it holds in every BP Hopf algebra. -/
theorem ribbonInv_comul_braid_of_congr (H : BPHopfObj X)
    (h : Congr FreeBPHopfCat.Relation (v'w.comp Δw)
      (Δw.comp ((Word.braid 1 1).comp (monodromyWord.comp (v'w.tensor v'w))))) :
    letI := H.hopf
    H.ribbon.inv ≫ Δ[X] =
      Δ[X] ≫ (β_ X X).hom ≫ monodromy H.copairing ≫ (H.ribbon.inv ⊗ₘ H.ribbon.inv) := by
  let := H.hopf
  refine (cancel_epi (λ_ X).hom).1 ((cancel_mono ((λ_ X).inv ▷ X)).1 ?_)
  refine (?_ : _ = Word.interp X H.opInterp (v'w.comp Δw)).trans
    ((Word.interp_congr X H.opInterp (fun hr => H.interp_relation _ _ _ _ hr) h).trans ?_)
  all_goals simp only [↓interp_braid_one, monodromy, insertCopairing, Word.interp, opInterp,
    tpowAdd, tpow, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  all_goals monoidal

/-- If (r9) with the crossing in the middle is a congruence of words, it holds in every BP Hopf
algebra. -/
theorem braiding_eq_braid_of_congr (H : BPHopfObj X)
    (h : Congr FreeBPHopfCat.Relation
      ((((ww.tensor iw).comp (iw.tensor μw)).tensor ((iw.tensor ww).comp (μw.tensor iw))).comp
        (((Sw.tensor (monodromyWord.comp ((Word.braid 1 1).comp monodromyWord))).tensor Sw).comp
          (μw.tensor μw)))
      (.braid 1 1)) :
    letI := H.hopf
    (leftCoaction H.copairing ⊗ₘ rightCoaction H.copairing) ≫ (α_ X X (X ⊗ X)).hom ≫
      X ◁ (α_ X X X).inv ≫ (HopfObj.antipode ⊗ₘ
        ((monodromy H.copairing ≫ (β_ X X).hom ≫ monodromy H.copairing) ⊗ₘ HopfObj.antipode)) ≫
        X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]) =
      (β_ X X).hom := by
  let := H.hopf
  refine (cancel_epi ((λ_ X).hom ▷ X)).1 ((cancel_mono ((λ_ X).inv ▷ X)).1 ?_)
  refine (?_ : _ = Word.interp X H.opInterp _).trans
    ((Word.interp_congr X H.opInterp (fun hr => H.interp_relation _ _ _ _ hr) h).trans ?_)
  all_goals simp only [↓interp_braid_one, leftCoaction, rightCoaction, monodromy, insertCopairing,
    Word.interp, opInterp, tpowAdd, tpow, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  all_goals try simp only [MonoidalCategory.tensorHom_def]
  all_goals monoidal

end BPHopfObj

namespace FreeBPHopfCat

open CrossedSetRel

/-- The crossing of two generators is not congruent to its inverse. -/
theorem braid_not_congr_braidInv :
    ¬ Congr FreeBPHopfCat.Relation (.braid 1 1) (.braidInv 1 1) := fun h =>
  pairs_braiding_ne_inv ((pairBP (Equiv.Perm (Fin 3))).braiding_eq_inv_of_congr h)

/-- Axiom (r8) with the crossing in place of its inverse does not follow from the relations. -/
theorem ribbonInv_comul_braid_not_congr :
    ¬ Congr FreeBPHopfCat.Relation (v'w.comp Δw)
      (Δw.comp ((Word.braid 1 1).comp (monodromyWord.comp (v'w.tensor v'w)))) := fun h =>
  not_ribbonInv_comul_braiding
    ((pairBP (Equiv.Perm (Fin 3))).ribbonInv_comul_braid_of_congr h)

/-- Axiom (r9) with the crossing in place of its inverse does not follow from the relations. -/
theorem braiding_eq_braid_not_congr :
    ¬ Congr FreeBPHopfCat.Relation
      ((((ww.tensor iw).comp (iw.tensor μw)).tensor ((iw.tensor ww).comp (μw.tensor iw))).comp
        (((Sw.tensor (monodromyWord.comp ((Word.braid 1 1).comp monodromyWord))).tensor Sw).comp
          (μw.tensor μw)))
      (.braid 1 1) := fun h =>
  not_braiding_eq_braiding ((pairBP (Equiv.Perm (Fin 3))).braiding_eq_braid_of_congr h)

end FreeBPHopfCat

end CategoryTheory
