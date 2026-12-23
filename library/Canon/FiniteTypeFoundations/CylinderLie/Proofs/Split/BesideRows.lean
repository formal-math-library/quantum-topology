/-
Two rows of arcs side by side.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Split
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms

/-!
# Rows side by side

Two pure braids side by side act side by side on two lists of bands, and two rows of arcs side by
side are one row.

## Main results

* `FiniteTypeFoundations.LinkedRings.braidMap_besideBraid`: the braids side by side.
* `FiniteTypeFoundations.LinkedRings.arcsObj_add`: the rows side by side.
-/

open CategoryTheory MonoidalCategory Braid
open TangleB TangleB.RibbonCat

universe v u

noncomputable section

namespace FiniteTypeFoundations

namespace LinkedRings

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Braids side by side act side by side. -/
theorem braidMap_besideBraid (A B : List C) (c : ↥(PureBraidGroup A.length))
    (d : ↥(PureBraidGroup B.length)) :
    braidMap (A ++ B) List.length_append (besideBraid c d) =
      (appendIso A B).inv ≫ (braidMap A rfl c ⊗ₘ braidMap B rfl d) ≫ (appendIso A B).hom := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk A.length (FreeGroup.mk v) = c := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective A.length c
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  obtain ⟨w, rfl⟩ : ∃ w, BraidGroup.mk B.length (FreeGroup.mk w) = d := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective B.length d
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  let u := v.map (shiftLetter 0 (by omega : 0 + A.length ≤ A.length + B.length)) ++
    w.map (shiftLetter A.length (le_refl (A.length + B.length)))
  have hu : BraidGroup.mk (A.length + B.length) (FreeGroup.mk u) =
      (besideBraid ⟨_, hc⟩ ⟨_, hd⟩).1 := by
    show _ = _ * _
    rw [← FreeGroup.mul_mk, map_mul, mk_map_shiftLetter, mk_map_shiftLetter]
  have hpos : positions u = shiftBy A.length (positions w) ++ positions v := by
    simp [u, positions, shiftBy, ← List.map_reverse, shiftLetter, Function.comp_def, add_comm]
  rw [show besideBraid (⟨_, hc⟩ : ↥(PureBraidGroup A.length)) ⟨_, hd⟩ =
    ⟨_, hu ▸ (besideBraid ⟨_, hc⟩ ⟨_, hd⟩).2⟩ from Subtype.ext hu.symm]
  simp only [braidMap, bandsHom_mk, hpos]
  refine wordMap_eq ?_
  have k := congrArg (fun y : Σ M : List C, prodList (A ++ B) ⟶ prodList M =>
      afterTo y.2 (crossTo (positions v) y.1))
    ((crossTo_shiftBy A (positions w) B).trans
      (congrArg (preTo A) (crossTo_eq_wordMap (permuteBy_positions_of_mem hd rfl))))
  rw [crossTo_append]
  refine k.trans ?_
  show afterTo _ (crossTo (positions v) (A ++ B)) = _
  rw [crossTo_appendTo B (positions v) A fun x hx => lt_of_mem_positions hx,
    crossTo_eq_wordMap (permuteBy_positions_of_mem hc rfl)]
  refine Sigma.ext rfl (heq_of_eq ?_)
  show ((appendIso A B).inv ≫ prodList A ◁ wordMap (positions w) B ≫ (appendIso A B).hom) ≫
    (appendIso A B).inv ≫ wordMap (positions v) A ▷ prodList B ≫ (appendIso A B).hom = _
  simp [MonoidalCategory.tensorHom_def']

end Generic

section Ribbon

variable {s s' : RibbonCat}

/-- Rows of arcs of signs side by side are a row. -/
theorem arcsObj_add : ∀ m n, arcsObj s s' m ⊗ arcsObj s s' n = arcsObj s s' (m + n)
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by
    rw [Nat.add_right_comm]
    exact (associator_eq (s ⊗ s') _ _).trans (congrArg ((s ⊗ s') ⊗ ·) (arcsObj_add m n))

end Ribbon

end LinkedRings

end FiniteTypeFoundations

end
