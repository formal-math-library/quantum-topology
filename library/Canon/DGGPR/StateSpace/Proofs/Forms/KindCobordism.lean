import Canon.DGGPR.StateSpace.Proofs.Forms.KindColours
import Canon.DGGPR.StateSpace.Proofs.Forms.KindTurn

/-!
# The bichrome cobordisms of words

## Main results

* `DGGPR.isBichrome_kindGraph`: a word in which some cycles have turned blue is bichrome.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
  Canon.SpinTQFT
open RibbonDiagramB (couponRows ends obj)

universe v u

noncomputable section

namespace DGGPR

open LabelColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Preadditive C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {A G : C} {g : ℕ}

/-- **A word in which some cycles have turned blue is bichrome.** -/
theorem isBichrome_kindGraph {cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit}
    (hcap : ∀ z ∈ cap.figure.1, z.2.2.2 = blue A) (hcap' : cap.figure.2 = ∅)
    (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C) (m : ℕ)
    {s : Shrink} {δ : ℝ} {T : CobordismGraph
      (S := ((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
      (S' := DecoratedSurface.empty.labelled (Fin (g + 1) → C)) (Complement.bordism g)}
    (hT : T.figure = kindFigure i cap f x m s δ)
    (hrow : ∀ c, T.diagram.couponRow c ∈ couponRows (kindWord i cap f x m)) :
    IsBichrome i ((⟨_, T, 0⟩ : DecoratedCobordism
      (((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
      (DecoratedSurface.empty.labelled (Fin (g + 1) → C))).read
        fun X => turnedLabel G m fun _ => X).graph.diagram := by
  refine isBichrome_read i x (fun j => ?_) (couponRows_eq_empty cap hcap')
    (fun j hj r hr => ?_) hrow fun z hz => colour_kindFigure i hcap f x m s δ z (hT ▸ hz)
  · unfold turnedLabel
    split_ifs
    exacts [.inr ⟨G, fun _ => rfl⟩, .inl fun _ => rfl, .inl fun _ => rfl]
  · unfold turnedPieces at hr
    split_ifs at hr with h
    · obtain rfl := hr
      have e : ((Fin.ofNat (g + 1) j : Fin (g + 1)) : ℕ) = j := Nat.mod_eq_of_lt hj
      have hl : ∀ X, turnedLabel G m (fun _ => X) (Fin.ofNat (g + 1) j) = G := fun X =>
        if_pos (e.symm ▸ h)
      refine ⟨fun a ha => ?_, _, fun X => arrow_turnCoupon _ f (hl X)⟩
      have ha' : a ∈ [((blue A : LabelColour (Fin (g + 1)) C), true),
        (red C (Fin.ofNat (g + 1) j), false), (red C (Fin.ofNat (g + 1) j), true),
        (blue A, true)] := ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl | rfl
      exacts [⟨A, rfl⟩, ⟨G, relabel_red_eq_blue hl⟩, ⟨G, relabel_red_eq_blue hl⟩, ⟨A, rfl⟩]
    · simp [littleArc, RibbonDiagramB.nestedCup, couponRows] at hr

end DGGPR

end
