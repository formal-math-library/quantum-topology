/-
The saddle between equal states is the identity.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn

/-!
# The saddle between equal states

Between equal states the saddle surface has vertical seams and one strip or annulus over each piece
of the smoothing, so it is the product and its morphism is the identity.

## Main results

* `Diagram.PD.SaddleSelf.ofSurface_saddleSurface_self`: that morphism is the identity.
-/

noncomputable section

namespace Diagram.PD.SaddleSelf

open ClarkMorrisonWalker CategoryTheory Function Sum

variable (D : PD) (o : D.Orientation) (s : D.State)

/-- The smoothing at the state. -/
abbrev Sm : DisorientedSmoothing := D.disorientedSmoothing o s

/-- The seams of the saddle between equal states are named by their marks. -/
def seamEquiv : PairingSeam (Sm D o s) (Sm D o s) ≃ (Sm D o s).Mark where
  toFun z := Sum.elim id id z.1
  invFun
    | .inl c => ⟨.inr (.inl c), rfl⟩
    | .inr c => ⟨.inl (.inr c), rfl⟩
  left_inv := by
    rintro ⟨(c | c) | (c | c), h⟩ <;>
      first
        | rfl
        | exact absurd h Bool.false_ne_true
  right_inv := by rintro (c | c) <;> rfl

/-- The saddle between equal states pairs the two marks over each other. -/
theorem stateMate_saddleMate_self (m : (Sm D o s).Mark) :
    stateMate (D.saddleMate o s s) (.inl m) = .inr m ∧
      stateMate (D.saddleMate o s s) (.inr m) = .inl m := by
  obtain ⟨⟨⟨c, hc⟩, t⟩, rfl⟩ := (D.markEquiv o s).surjective m
  simp [stateMate, saddleMate, hc]

/-- The seam at an end is named by its mark. -/
theorem seamEquiv_seamOf (m : EndMark (Sm D o s) (Sm D o s)) :
    seamEquiv D o s ((D.isSeamPairing_saddleMate o s s).seamOf m) = Sum.elim id id m := by
  rcases m with (c | c) | (c | c)
  · exact (congrArg (Sum.elim id id) (stateMate_saddleMate_self D o s (.inl c)).1 :)
  · rfl
  · rfl
  · exact (congrArg (Sum.elim id id) (stateMate_saddleMate_self D o s (.inr c)).2 :)

/-- The pieces of the boundary of the regions of the saddle and of the product. -/
def pieceEquiv :
    BoundaryPiece (Sm D o s) (Sm D o s) (PairingSeam (Sm D o s) (Sm D o s)) ≃
      BoundaryPiece (Sm D o s) (Sm D o s) (Sm D o s).Mark :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr ((seamEquiv D o s).prodCongr (Equiv.refl _)))

/-- The renaming of boundary pieces carries sides of seams to sides of seams. -/
theorem pieceEquiv_sidePiece (m : EndMark (Sm D o s) (Sm D o s)) (b : Bool) :
    pieceEquiv D o s (sidePiece (D.isSeamPairing_saddleMate o s s).seamOf m b) =
      sidePiece (DisorientedSurface.product (Sm D o s)).seamOf m b := by
  simp [pieceEquiv, sidePiece, seamEquiv_seamOf, DisorientedSurface.product]

/-- The renaming of boundary pieces keeps steps along intervals. -/
theorem intervalStep_iff
    (p q : BoundaryPiece (Sm D o s) (Sm D o s) (PairingSeam (Sm D o s) (Sm D o s))) :
    IntervalStep (D.isSeamPairing_saddleMate o s s).seamOf p q ↔
      IntervalStep (DisorientedSurface.product (Sm D o s)).seamOf (pieceEquiv D o s p)
        (pieceEquiv D o s q) := by
  have e : ∀ p m b, p = sidePiece (D.isSeamPairing_saddleMate o s s).seamOf m b ↔
      pieceEquiv D o s p = sidePiece (DisorientedSurface.product (Sm D o s)).seamOf m b
          := fun p m b =>
    (pieceEquiv D o s).injective.eq_iff.symm.trans
      (Iff.of_eq (congrArg (pieceEquiv D o s p = ·) (pieceEquiv_sidePiece D o s m b)))
  unfold IntervalStep
  simp only [e]
  rfl

/-- The region of the product at a piece of the boundary of the saddle. -/
noncomputable def toProduct : (D.saddleSurface o s s).Region → Piece (Sm D o s) :=
  Quot.lift (fun p => productRegionOf (Sm D o s) (pieceEquiv D o s p)) (by
    rintro p q (h | ⟨a, b, ⟨u, v, ⟨x, rfl, rfl⟩, ha, hb⟩, rfl, rfl⟩)
    · exact (DisorientedSurface.product (Sm D o s)).regionOf_step _ _
        ((intervalStep_iff D o s p q).1 h)
    · cases ha with
      | inl ha =>
        cases hb with
        | inr hb =>
          obtain rfl := liesOn_unique ha hb
          rename_i a
          rcases a with c | y
          · rfl
          · simp only [endPiece, pieceEquiv_sidePiece]
            rfl)

/-- Every piece at the target is on one region with the same piece at the source. -/
theorem mk_endPiece (a : Piece (Sm D o s)) :
    (Quot.mk _ (endPiece (D.isSeamPairing_saddleMate o s s).seamOf (.inr a)) :
        (D.saddleSurface o s s).Region) =
      Quot.mk _ (endPiece (D.isSeamPairing_saddleMate o s s).seamOf (.inl a)) := by
  obtain ⟨p, hp⟩ := exists_liesOn_piece a
  exact (Quot.sound (.inr ⟨_, _, ⟨_, _, ⟨p, rfl, rfl⟩,
    .inl hp, .inr hp⟩, rfl, rfl⟩)).symm

/-- The regions of the saddle between equal states are the pieces of the smoothing. -/
noncomputable def regionEquiv : (D.saddleSurface o s s).Region ≃ Piece (Sm D o s) where
  toFun := toProduct D o s
  invFun a := Quot.mk _ (endPiece (D.isSeamPairing_saddleMate o s s).seamOf (.inl a))
  left_inv := by
    refine Quot.ind ?_
    rintro (c | c | ⟨z, b⟩)
    · rfl
    · exact (mk_endPiece D o s (.inl c)).symm
    · obtain ⟨z, rfl⟩ : ∃ m, (D.isSeamPairing_saddleMate o s s).seamOf m = z :=
        ⟨z.1, ((D.isSeamPairing_saddleMate o s s).seamOf_eq_iff _ z).2 (.inl rfl)⟩
      show _ = (Quot.mk _ (sidePiece _ z b) : (D.saddleSurface o s s).Region)
      have hT : ∀ m, toProduct D o s (Quot.mk _ (sidePiece
          (D.isSeamPairing_saddleMate o s s).seamOf m b)) = productRegionOf (Sm D o s)
            (sidePiece (DisorientedSurface.product (Sm D o s)).seamOf m b) :=
        fun m => congrArg (productRegionOf (Sm D o s)) (pieceEquiv_sidePiece D o s m b)
      show Quot.mk _ (endPiece _ (.inl (toProduct D o s (Quot.mk _ (sidePiece _ z b))))) = _
      rw [hT]
      rcases z with (c | t) | (c | t)
      · rfl
      · exact Quot.sound (.inl (.inl ⟨(Sm D o s).interval.symm (t, b), rfl, by simp⟩))
      · exact (mk_endPiece D o s (.inr (c, b))).symm
      · exact ((mk_endPiece D o s (.inr ((Sm D o s).interval.symm (t, b)))).symm).trans
          (Quot.sound (.inl (.inr ⟨(Sm D o s).interval.symm (t, b), rfl, by simp⟩)))
  right_inv a := by
    rcases a with c | y
    · rfl
    · show productRegionOf (Sm D o s) (pieceEquiv D o s (sidePiece _ _ _)) = _
      rw [pieceEquiv_sidePiece]
      rfl

/-- The saddle between equal states is the product with the interval. -/
theorem saddleSurface_self :
    (D.saddleSurface o s s).IsHomeomorphic (DisorientedSurface.product (Sm D o s)) := by
  refine ⟨seamEquiv D o s, regionEquiv D o s, seamEquiv_seamOf D o s, fun p => ?_, fun r => ?_,
    fun _ => rfl⟩
  · rcases p with c | c | ⟨z, b⟩ <;> rfl
  · obtain ⟨g, hg⟩ := (DisorientedSurface.product (Sm D o s)).exists_genus
      (regionEquiv D o s r)
    have hcard : Nat.card ((D.saddleSurface o s s).BoundaryCurve r) =
        Nat.card ((DisorientedSurface.product (Sm D o s)).BoundaryCurve (regionEquiv D o s r)) := by
      refine Nat.card_congr (Quot.congr
        ((pieceEquiv D o s).subtypeEquiv fun p => ?_) fun p q => intervalStep_iff D o s p.1 q.1)
      refine ⟨fun h => h ▸ rfl, fun h => (regionEquiv D o s).injective ?_⟩
      exact h
    have hg0 : (g : ℤ) = 0 := by
      rcases h : regionEquiv D o s r with c | x
      · have := natCard_boundaryCurve_annulus (Sm D o s) c
        rw [h] at hg
        simp only [DisorientedSurface.product] at hg
        rw [this] at hg
        simp only [Sum.elim_inl] at hg
        omega
      · have := natCard_boundaryCurve_strip (Sm D o s) x
        rw [h] at hg
        simp only [DisorientedSurface.product] at hg
        rw [this] at hg
        simp only [Sum.elim_inr] at hg
        omega
    rw [hg0] at hg
    show (DisorientedSurface.product (Sm D o s)).euler _ =
      2 - (Nat.card ((D.saddleSurface o s s).BoundaryCurve r) : ℤ)
    rw [hcard]
    simp only [DisorientedSurface.product, mul_zero, sub_zero] at hg
    exact hg

/-- **The saddle between equal states is the identity.** -/
theorem ofSurface_saddleSurface_self {R : Type} [CommRing R] {ω : Rˣ} :
    (DisCob.ofSurface (D.saddleSurface o s s) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      𝟙 (DisCob.of (D.disorientedSmoothing o s)) :=
  (congrArg DisCob.ofCobordism (Quotient.sound (saddleSurface_self D o s))).trans
    DisCob.ofSurface_product

end Diagram.PD.SaddleSelf

end
