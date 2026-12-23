/-
The morphisms of the coupons at the sites of a figure inside a band.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFill

/-!
# The coupons at the sites

A piece inside a band without inner ribbons and insertions, whose ribbons all go out at the bottom
and the top and all come in at the other two sites, has the coupon of the picture at that site: a
vertex or an edge.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.BandFill.morph_site_of_isEmpty`: the morphism.
-/

open CategoryTheory Set

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Z : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}
  {B : BandLayout hf D} {P : SheetPart X Z} {hc : range B.collar.map ⊆ P.toPart.source}

omit [RightRigidCategory C] in
/-- A piece with no inner ribbon and no insertion, all ribbons of which go out at the sites `0` and
`1` and come in at the others, has the morphism of the site. -/
theorem BandFill.morph_site_of_isEmpty (F : BandFill B P hc) {m : F.Inner} {i : Fin 4}
    (hinner : IsEmpty (F.piece m).part.Inner) (hmarks : F.marks m = ∅)
    (hout : ∀ j, (F.piece m).out j = decide (i = 0 ∨ i = 1)) (d : (F.piece m).part.Coupon) :
    (F.piece m).part.morph d = siteMorphism A i := by
  obtain ⟨hbot, htop, hmor⟩ := (F.piece m).shapes d
  have hbulk : ∀ b, ¬ ((F.piece m).part.kind d = .bulkField b ∨
      (F.piece m).part.kind d = .pair b) := fun b h => by
    have hb := (F.piece m).bulk_at b d h
    rw [hmarks] at hb
    exact hb
  have hline : ¬ ((F.piece m).part.kind d).IsOnLine := fun h => by
    obtain ⟨j, -, hj⟩ := (F.piece m).line_bottom d h
    exact disjoint_left.1 (F.disc_outside m)
      ((F.star m).rayCurve_mem (Ioo_subset_Icc_self ((F.piece m).a_mem j))).2
      (P.boundary_target hj)
  have hleg : ∀ top, (F.piece m).part.legs d top ≠ [] → top = decide (i = 0 ∨ i = 1) :=
    fun top hne => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      rcases x with r | j
      · exact (hinner.false r).elim
      · exact ((F.piece m).part.legs_out d top j hx).trans (hout j)
  rw [hmor]
  rcases hk : (F.piece m).part.kind d with _ | _ | b | b | x | b
  · have h := hleg true fun e => by simp [e, hk, CouponKind.top] at htop
    rw [siteMorphism, if_pos (of_decide_eq_true h.symm)]
    rfl
  · have h := hleg false fun e => by simp [e, hk, CouponKind.bottom] at hbot
    rw [siteMorphism, if_neg (of_decide_eq_false h.symm)]
    rfl
  · exact (hbulk b (Or.inr hk)).elim
  · exact (hbulk b (Or.inl hk)).elim
  · exact (hline (Or.inl ⟨x, hk⟩)).elim
  · exact (hline (Or.inr ⟨b, hk⟩)).elim

end DefectTQFT.FRS

end
