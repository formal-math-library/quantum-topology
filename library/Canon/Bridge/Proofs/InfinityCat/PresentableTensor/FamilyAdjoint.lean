import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Naturality
import Canon.InfinityCat.PresentableTensor.Proofs.Representable
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial

/-!
# The arrows of a universal family

For `f : Y ⟶ X` and `g : A ⊗ Yᵒᵖ ⟶ X` let `V : Y ⟶ A` be a functor with a universal family of
arrows.  By the Yoneda lemma the arrows from the values of `f` to those of `g` are the arrows
out of the values of `V`.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11; *Higher topos theory*,
Proposition 5.2.4.2.

## Main results

* `InfinityCat.IsUniversalFamily.isStronglyInitial_fibre`: they are initial in their fibres.
* `InfinityCat.IsUniversalFamily.exists_isEquivalenceOver`: the arrows of a universal family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.edgewiseSubdivision (toOp toSelf)

noncomputable section

namespace InfinityCat

open SSet.TwistedArrow

variable {A X Y : SSet.{u}} [Quasicategory A] [Quasicategory X] [Quasicategory Y]

variable {f : Y ⟶ X} {g : A ⊗ Y.op ⟶ X}

omit [Quasicategory Y] in
/-- The arrows at a vertex of a universal family are strongly initial in their fibre over it. -/
theorem IsUniversalFamily.isStronglyInitial_fibre {V : Y ⟶ A}
    {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X} (hu : IsUniversalFamily f g V φ)
    (hφ : IsArrowFamily f g V φ) (y : Y _⦋0⦌)
    (v : (pullback (arrowsBetween.proj f g ≫ (β_ A Y.op).hom)
      (lift (SSet.const (opObjEquiv.symm y)) (𝟙 A))) _⦋0⦌)
    (η : (arrowsBetween f g) _⦋0⦌)
    (hv : (pullback.fst (arrowsBetween.proj f g ≫ (β_ A Y.op).hom)
      (lift (SSet.const (opObjEquiv.symm y)) (𝟙 A))).app _ v = η)
    (hη : (pullback.fst _ _ : arrowsBetween f g ⟶ _).app _ η = φ.app _ (idArrow y))
    (hη' : (arrowsBetween.proj f g).app _ η = (V.app _ y, opObjEquiv.symm y)) :
    IsStronglyInitial v := by
  obtain ⟨e, he⟩ := hφ.exists_edge y
  obtain ⟨e', he₁, he₂⟩ : ∃ e' : Edge (f.app _ y)
      ((sliceAt g y).app _ ((arrowsBetween.proj f g ≫ fst A Y.op).app _ η)),
      e'.edge = e.edge ∧ IsUniversalArrow (sliceAt g y) e' := by
    rw [show (arrowsBetween.proj f g ≫ fst A Y.op).app _ η = V.app _ y from
      congrArg Prod.fst hη']
    exact ⟨e, rfl, hu y e he⟩
  have hinit := isFibrewiseInitialOver_arrowsBetween η y (congrArg Prod.snd hη') e'
    (he₁.trans (he.trans hη.symm)) he₂
  let G : A ⟶ Y.op ⊗ A := lift (SSet.const (opObjEquiv.symm y)) (𝟙 A)
  let q := arrowsBetween.proj f g ≫ (β_ A Y.op).hom
  intro n σ hσ
  obtain ⟨l, hl, hlc⟩ := hinit n (σ ≫ pullback.fst q G) (SSet.const (opObjEquiv.symm y)) (by
    have h : σ ≫ pullback.fst q G ≫ q ≫ fst _ _ = σ ≫ pullback.snd q G ≫ G ≫ fst _ _ := by
      rw [pullback.condition_assoc]
    simp only [G, q, lift_fst, Category.assoc, braiding_hom_fst, comp_const] at h ⊢
    exact h) ((congrArg ((pullback.fst q G).app _) hσ).trans hv) (by
    rw [Category.comp_id]
    exact congrArg SSet.const (congrArg Prod.snd hη').symm)
  refine ⟨pullback.lift l (l ≫ q ≫ snd _ _) ?_, pullback.hom_ext ?_ ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [q, Category.assoc, lift_fst, braiding_hom_fst, comp_const]
      exact hlc
    · simp only [q, Category.assoc, lift_snd, Category.comp_id]
  · rw [Category.assoc, pullback.lift_fst, hl]
  · rw [Category.assoc, pullback.lift_snd, reassoc_of% hl, pullback.condition_assoc]
    simp only [G, lift_snd, Category.comp_id]
    rfl

/-- The arrows out of the values of the functor of a universal family are those of the family:
they are equivalent over `Yᵒᵖ ⊗ A`. -/
theorem IsUniversalFamily.exists_isEquivalenceOver {V : Y ⟶ A}
    {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X} (hu : IsUniversalFamily f g V φ)
    (hφ : IsArrowFamily f g V φ) :
    ∃ χ : pullback A.twistedDiagonal (opFunctor.map V ▷ A) ⟶ arrowsBetween f g,
      IsEquivalenceOver (pullback.snd A.twistedDiagonal (opFunctor.map V ▷ A))
        (arrowsBetween.proj f g ≫ (β_ A Y.op).hom) χ := by
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  let q := arrowsBetween.proj f g ≫ (β_ A Y.op).hom
  have hq : leftFibrations q :=
    (MorphismProperty.cancel_right_of_respectsIso leftHornInclusions.{u}.rlp _ _).2
      leftFibrations_arrowsBetween
  let e : edgewiseSubdivision.obj Y ⟶ arrowsBetween f g :=
    pullback.lift φ (lift (toSelf Y ≫ V) (toOp Y)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, twistedDiagonal_fst, Category.assoc, lift_fst, lift_snd_assoc]
        exact hφ.1
      · rw [Category.assoc, twistedDiagonal_snd, Category.assoc, lift_snd]
        exact hφ.2)
  have he : e ≫ q = Y.twistedDiagonal ≫ (Y.op ◁ V) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [e, q, Category.assoc, braiding_hom_fst, pullback.lift_snd_assoc, lift_snd,
        whiskerLeft_fst, twistedDiagonal_fst]
    · simp only [e, q, Category.assoc, braiding_hom_snd, pullback.lift_snd_assoc, lift_fst,
        whiskerLeft_snd]
      rw [← twistedDiagonal_snd, Category.assoc]
  obtain ⟨χ, hχ, -⟩ := exists_isEquivalenceOver_of_isStronglyInitial V hq e he fun c v hv => by
    refine hu.isStronglyInitial_fibre hφ (opObjEquiv c) v _ hv ?_ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
        e ≫ pullback.fst _ _ = φ) _) _
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
        e ≫ arrowsBetween.proj f g = _) _) _).trans (Prod.ext ?_ ?_)
      · exact congrArg (V.app _) (target_idArrow' _)
      · exact toOp_idArrow _
  exact ⟨χ, hχ⟩

end InfinityCat
