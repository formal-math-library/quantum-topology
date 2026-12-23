/-
The two orders of two linked saddles in the free fully dual pair.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ChainNormal
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.TurnClasses

/-!
# Two linked saddles

Two inserted pairs, a 2-morphism of the pair on the first one, the exchange of the positive points,
a 2-morphism of the pair on the first one again and the crossed removal form a closed context of
two 2-morphisms, which commute by the exchange law. Either 2-morphism before the other is, up to
pastings, separate between a twisted state and a twisted evaluation; after the other, if that is a
saddle to the evaluation followed by its right adjoint, it is crossed.

## Main definitions

* `CobordismLow.FreeFramed.exchangePair`: the exchange of the positive points of two pairs.
* `CobordismLow.FreeFramed.lowerCell`, `upperCell`: the two 2-morphisms in the context.

## Main results

* `CobordismLow.FreeFramed.lowerCell_upperCell`: they commute.
* `CobordismLow.FreeFramed.isConjugate_lowerCell`, `isConjugate_upperCell`: each before the other.
* `CobordismLow.FreeFramed.isConjugate_lowerCell_saddle`, `isConjugate_upperCell_saddle`: each
  after the other.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 (ElbowCells.foldLeft)

/-- The positive points of two pairs change places. -/
abbrev exchangePair : tensorObj pairPt pairPt ⟶ tensorObj pairPt pairPt :=
  (SymmetricMonoidalBicategoryData.associator pairPt posPt negPt).inv ≫
    tensorHom (braiding pairPt posPt ≫ tensorHom (𝟙 posPt) (braiding posPt negPt) ≫
      (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).inv) (𝟙 negPt) ≫
    (SymmetricMonoidalBicategoryData.associator pairPt posPt negPt).hom

/-- Two inserted pairs with an endomorphism on the second positive point. -/
abbrev turnBottom (h : posPt ⟶ posPt) :
    (unit : presentation.Free) ⟶ tensorObj pairPt pairPt :=
  doubleCoevHom ≫ tensorHom (𝟙 pairPt) (tensorHom h (𝟙 negPt))

/-- The context of two linked 2-morphisms of the pair. -/
abbrev linkedHom (h g f : posPt ⟶ posPt) (u v : pairPt ⟶ pairPt) :
    (unit : presentation.Free) ⟶ unit :=
  turnBottom h ≫ tensorHom u (𝟙 pairPt) ≫ exchangePair ≫ tensorHom v (𝟙 pairPt) ≫ crossedWith g f

variable (h g f : posPt ⟶ posPt)

/-- The 2-morphism below the exchange. -/
abbrev lowerCell {u v : pairPt ⟶ pairPt} (η : u ⟶ v) (w : pairPt ⟶ pairPt) :
    linkedHom h g f u w ⟶ linkedHom h g f v w :=
  inContext pairPt (turnBottom h) (exchangePair ≫ tensorHom w (𝟙 pairPt) ≫ crossedWith g f) η

/-- The 2-morphism above the exchange. -/
abbrev upperCell (w : pairPt ⟶ pairPt) {u v : pairPt ⟶ pairPt} (η : u ⟶ v) :
    linkedHom h g f w u ⟶ linkedHom h g f w v :=
  turnBottom h ◁ (tensorHom w (𝟙 pairPt) ◁
    (exchangePair ◁ (tensorHom₂ η (𝟙 (𝟙 pairPt)) ▷ crossedWith g f)))

/-- The two 2-morphisms commute. -/
theorem lowerCell_upperCell {u v u' v' : pairPt ⟶ pairPt} (η : u ⟶ v) (θ : u' ⟶ v') :
    lowerCell h g f η u' ≫ upperCell h g f v θ = upperCell h g f u θ ≫ lowerCell h g f η v' := by
  simp only [lowerCell, upperCell, inContext, ← Bicategory.whiskerLeft_comp]
  rw [whisker_exchange]

/-- Above the exchange is a closing further up. -/
theorem isConjugate_upperCell_inContext (w : pairPt ⟶ pairPt) {u v : pairPt ⟶ pairPt}
    (η : u ⟶ v) : IsConjugate cusps (upperCell h g f w η)
      (inContext pairPt (turnBottom h ≫ tensorHom w (𝟙 pairPt) ≫ exchangePair) (crossedWith g f)
        η) :=
  ((IsConjugate.comp_whiskerLeft _ _ _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).whiskerLeft _)).symm

/-- A 2-morphism on the first pair slides below an endomorphism of the second. -/
theorem isConjugate_slide {H : (unit : presentation.Free) ⟶ tensorObj pairPt pairPt}
    {m : pairPt ⟶ pairPt} {i : H ≅ doubleCoevHom ≫ tensorHom (𝟙 pairPt) m}
    (hi : IsPastingIso cusps i) {K K' : tensorObj pairPt pairPt ⟶ (unit : presentation.Free)}
    {j : tensorHom (𝟙 pairPt) m ≫ K ≅ K'} (hj : IsPastingIso cusps j)
    {u v : pairPt ⟶ pairPt} (η : u ⟶ v) :
    IsConjugate cusps (inContext pairPt H K η) (inContext pairPt doubleCoevHom K' η) :=
  (IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
    ((((IsConjugate.whisker_assoc _ _ _).symm.trans
      (((IsConjugate.tensor_id_slide η m).whiskerRight K).trans
        (IsConjugate.whiskerRight_comp _ _ _))).trans
          (IsConjugate.congr_whiskerRight _ hj)).whiskerLeft _))

open MonoidalCategory in
/-- A 2-morphism on the first pair over two separate states is between the first state and a
morphism to the unit. -/
theorem isConjugate_separateBottom {H : (unit : presentation.Free) ⟶ tensorObj pairPt pairPt}
    {K : tensorObj pairPt pairPt ⟶ (unit : presentation.Free)} {Y : pairPt ⟶ unit}
    {X X' : (unit : presentation.Free) ⟶ pairPt}
    (hH : classOf cusps H = classOf cusps
      ((SymmetricMonoidalBicategoryData.leftUnitor unit).inv ≫ tensorHom X X'))
    (hY : classOf cusps ((SymmetricMonoidalBicategoryData.rightUnitor pairPt).hom ≫
      tensorHom (𝟙 pairPt) X' ≫ K) = classOf cusps Y)
    {u v : pairPt ⟶ pairPt} (η : u ⟶ v) :
    IsConjugate cusps (inContext pairPt H K η) (X ◁ (η ▷ Y)) := by
  let ρ := SymmetricMonoidalBicategoryData.rightUnitor pairPt
  obtain ⟨i, hi⟩ : ∃ i : H ≅ X ≫ ρ.hom ≫ tensorHom (𝟙 pairPt) X', IsPastingIso cusps i := by
    refine exists_isPastingIso_of_cls (hH.trans ?_)
    let A := cuspLetter .plus
    let B := cuspLetter .minus
    let a : 𝟙_ (ClassCategory CuspFree) ⟶ A ⊗ B := classOf cusps X
    let b : 𝟙_ (ClassCategory CuspFree) ⟶ A ⊗ B := classOf cusps X'
    change (λ_ (𝟙_ (ClassCategory CuspFree))).inv ≫ (a ⊗ₘ b) =
      a ≫ (ρ_ (A ⊗ B)).inv ≫ (𝟙 (A ⊗ B) ⊗ₘ b)
    simp [MonoidalCategory.tensorHom_def, MonoidalCategory.unitors_inv_equal]
  obtain ⟨y, hy⟩ := exists_isPastingIso_of_cls hY
  exact (IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
    (((IsConjugate.comp_whiskerLeft _ _ _).trans
      ((((IsConjugate.whisker_assoc _ _ _).symm.trans
        ((IsConjugate.tensor_id_slide η X').whiskerRight K |>.trans
          (IsConjugate.whiskerRight_comp _ _ _))).whiskerLeft _).trans
        ((IsConjugate.whisker_assoc _ _ _).symm.trans
          ((IsConjugate.rightUnitor_whiskerRight η).symm.whiskerRight _ |>.trans
            ((IsConjugate.whiskerRight_comp _ _ _).trans
              (IsConjugate.congr_whiskerRight _ hy)))))).whiskerLeft _))

open MonoidalCategory TwistedComposites in
/-- Below the exchange, before the other: between a twisted state and a twisted evaluation. -/
theorem isConjugate_lowerCell {u v : pairPt ⟶ pairPt} (η : u ⟶ v) :
    IsConjugate cusps (lowerCell h g f η (𝟙 pairPt))
      ((coevHom ≫ tensorHom (h ≫ g) (𝟙 negPt)) ◁ (η ▷ (tensorHom f (𝟙 negPt) ≫ evHom))) := by
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  let H : A ⟶ A := classOf cusps h
  let G : A ⟶ A := classOf cusps g
  let F : A ⟶ A := classOf cusps f
  refine isConjugate_separateTop (Y' := tensorHom g (𝟙 negPt) ≫ evHom) ?_ ?_ η
  · change ((α_ (A ⊗ B) A B).inv ≫ (((β_ (A ⊗ B) A).hom ≫ (𝟙 A ⊗ₘ (β_ A B).hom) ≫
        (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom) ≫
      (𝟙 (A ⊗ B) ⊗ₘ 𝟙 (A ⊗ B)) ≫ ((α_ (A ⊗ B) A B).inv ≫
        (((𝟙 (A ⊗ B) ⊗ₘ F) ≫ ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫
          (ρ_ A).hom) ≫ G) ⊗ₘ 𝟙 B) ≫ evClass) =
      (((F ⊗ₘ 𝟙 B) ≫ evClass) ⊗ₘ ((G ⊗ₘ 𝟙 B) ≫ evClass)) ≫ (λ_ (𝟙_ (ClassCategory CuspFree))).hom
    simp +zetaDelta only [id_tensorHom, tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
    exact exchangePlus_crossed evClass F G
  · change ((coevClass ≫ ((((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (coevClass ≫ (β_ A B).hom)) ≫
        (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom)) ≫ (𝟙 (A ⊗ B) ⊗ₘ (H ⊗ₘ 𝟙 B))) ≫
      (𝟙 (A ⊗ B) ⊗ₘ ((G ⊗ₘ 𝟙 B) ≫ evClass)) ≫ (ρ_ (A ⊗ B)).hom =
      coevClass ≫ ((H ≫ G) ⊗ₘ 𝟙 B)
    have e := lower_state isZigzag_cusps H G
    simp only [MonoidalElbows.doubleCoev, ← tensorHom_id, ← id_tensorHom, Category.assoc] at e ⊢
    exact e

open MonoidalCategory TwistedComposites in
/-- Above the exchange, before the other: between a twisted state and a twisted evaluation. -/
theorem isConjugate_upperCell {u v : pairPt ⟶ pairPt} (η : u ⟶ v) :
    IsConjugate cusps (upperCell h g f (𝟙 pairPt) η)
      ((coevHom ≫ tensorHom h (𝟙 negPt)) ◁ (η ▷ (tensorHom (g ≫ f) (𝟙 negPt) ≫ evHom))) := by
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  let H : A ⟶ A := classOf cusps h
  let G : A ⟶ A := classOf cusps g
  let F : A ⟶ A := classOf cusps f
  refine (isConjugate_upperCell_inContext h g f _ η).trans
    (isConjugate_separateBottom (X' := coevHom) ?_ ?_ η)
  · change ((coevClass ≫ ((((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (coevClass ≫ (β_ A B).hom)) ≫
        (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom)) ≫ (𝟙 (A ⊗ B) ⊗ₘ (H ⊗ₘ 𝟙 B))) ≫
      (𝟙 (A ⊗ B) ⊗ₘ 𝟙 (A ⊗ B)) ≫ ((α_ (A ⊗ B) A B).inv ≫ (((β_ (A ⊗ B) A).hom ≫
        (𝟙 A ⊗ₘ (β_ A B).hom) ≫ (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom) =
      (λ_ (𝟙_ (ClassCategory CuspFree))).inv ≫ ((coevClass ≫ (H ⊗ₘ 𝟙 B)) ⊗ₘ coevClass)
    have e := upper_separate (c := coevClass) (A := A) (B := B) H
    simp only [MonoidalElbows.doubleCoev, exchangePlus, exchangeOuter, ← tensorHom_id,
      ← id_tensorHom, Category.assoc] at e ⊢
    simp only [id_tensorHom_id, Category.id_comp]
    exact e
  · change (ρ_ (A ⊗ B)).inv ≫ (𝟙 (A ⊗ B) ⊗ₘ coevClass) ≫ ((α_ (A ⊗ B) A B).inv ≫
        (((𝟙 (A ⊗ B) ⊗ₘ F) ≫ ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫
          (ρ_ A).hom) ≫ G) ⊗ₘ 𝟙 B) ≫ evClass) =
      ((G ≫ F) ⊗ₘ 𝟙 B) ≫ evClass
    simp +zetaDelta only [id_tensorHom, tensorHom_id]
    exact insertSnd_crossed isZigzag_cusps G F

open MonoidalCategory TwistedComposites in
/-- Below the exchange, after the other: crossed. -/
theorem isConjugate_lowerCell_saddle {u v : pairPt ⟶ pairPt} (η : u ⟶ v) :
    IsConjugate cusps (lowerCell h g f η (evHom ≫ evRightHom))
      (inContext pairPt doubleCoevHom (crossedWith (f ≫ rightTwist ≫ g) h) η) := by
  obtain ⟨j, hj⟩ : ∃ j : tensorHom (𝟙 pairPt) (tensorHom h (𝟙 negPt)) ≫ exchangePair ≫
      tensorHom (evHom ≫ evRightHom) (𝟙 pairPt) ≫ crossedWith g f ≅
      crossedWith (f ≫ rightTwist ≫ g) h, IsPastingIso cusps j := by
    refine exists_isPastingIso_of_cls ?_
    let A := cuspLetter .plus
    let B := cuspLetter .minus
    let H : A ⟶ A := classOf cusps h
    let G : A ⟶ A := classOf cusps g
    let F : A ⟶ A := classOf cusps f
    let R : A ⟶ A := classOf cusps rightTwist
    let r : 𝟙_ (ClassCategory CuspFree) ⟶ A ⊗ B := classOf cusps evRightHom
    change (𝟙 (A ⊗ B) ⊗ₘ (H ⊗ₘ 𝟙 B)) ≫ ((α_ (A ⊗ B) A B).inv ≫ (((β_ (A ⊗ B) A).hom ≫
        (𝟙 A ⊗ₘ (β_ A B).hom) ≫ (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom) ≫
        ((evClass ≫ r) ⊗ₘ 𝟙 (A ⊗ B)) ≫ ((α_ (A ⊗ B) A B).inv ≫
        (((𝟙 (A ⊗ B) ⊗ₘ F) ≫ ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫
          (ρ_ A).hom) ≫ G) ⊗ₘ 𝟙 B) ≫ evClass) =
      (α_ (A ⊗ B) A B).inv ≫
        (((𝟙 (A ⊗ B) ⊗ₘ H) ≫ ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫
          (ρ_ A).hom) ≫ (F ≫ R ≫ G)) ⊗ₘ 𝟙 B) ≫ evClass
    rw [show r = coevClass ≫ R ▷ B from classOf_adjoints_eq.1.trans
      (congrArg (fun x ↦ coevClass ≫ x ▷ B) (Category.comp_id R))]
    simp +zetaDelta only [id_tensorHom, tensorHom_id]
    exact lower_crossed isZigzag_cusps H R G F
  exact isConjugate_slide (.refl _) hj η

open MonoidalCategory TwistedComposites in
/-- Above the exchange, after the other: crossed. -/
theorem isConjugate_upperCell_saddle {u v : pairPt ⟶ pairPt} (η : u ⟶ v) :
    IsConjugate cusps (upperCell h g f (evHom ≫ evRightHom) η)
      (inContext pairPt doubleCoevHom (crossedWith (g ≫ h) (rightTwist ≫ f)) η) := by
  refine (isConjugate_upperCell_inContext h g f _ η).trans ?_
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  let H : A ⟶ A := classOf cusps h
  let G : A ⟶ A := classOf cusps g
  let F : A ⟶ A := classOf cusps f
  let R : A ⟶ A := classOf cusps rightTwist
  obtain ⟨m, hm, hm'⟩ := upper_crossed isZigzag_cusps H R G F
  obtain ⟨m, rfl⟩ := Quotient.exists_rep m
  obtain ⟨i, hi⟩ : ∃ i : turnBottom h ≫ tensorHom (evHom ≫ evRightHom) (𝟙 pairPt) ≫
      exchangePair ≅ doubleCoevHom ≫ tensorHom (𝟙 pairPt) m, IsPastingIso cusps i := by
    refine exists_isPastingIso_of_cls ?_
    let r : 𝟙_ (ClassCategory CuspFree) ⟶ A ⊗ B := classOf cusps evRightHom
    let m' : A ⊗ B ⟶ A ⊗ B := classOf cusps m
    change ((coevClass ≫ ((((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (coevClass ≫ (β_ A B).hom)) ≫
        (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom)) ≫ (𝟙 (A ⊗ B) ⊗ₘ (H ⊗ₘ 𝟙 B))) ≫
      ((evClass ≫ r) ⊗ₘ 𝟙 (A ⊗ B)) ≫ ((α_ (A ⊗ B) A B).inv ≫ (((β_ (A ⊗ B) A).hom ≫
        (𝟙 A ⊗ₘ (β_ A B).hom) ≫ (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom) =
      (coevClass ≫ ((((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (coevClass ≫ (β_ A B).hom)) ≫
        (α_ A B A).inv) ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ B) A B).hom)) ≫ (𝟙 (A ⊗ B) ⊗ₘ m')
    rw [show r = coevClass ≫ R ▷ B from classOf_adjoints_eq.1.trans
      (congrArg (fun x ↦ coevClass ≫ x ▷ B) (Category.comp_id R))]
    simp only [MonoidalElbows.doubleCoev, exchangePlus, exchangeOuter, ← tensorHom_id,
      ← id_tensorHom, Category.assoc] at hm ⊢
    exact hm
  obtain ⟨j, hj⟩ : ∃ j : tensorHom (𝟙 pairPt) m ≫ crossedWith g f ≅
      crossedWith (g ≫ h) (rightTwist ≫ f), IsPastingIso cusps j := by
    refine exists_isPastingIso_of_cls ?_
    let m' : A ⊗ B ⟶ A ⊗ B := classOf cusps m
    change (𝟙 (A ⊗ B) ⊗ₘ m') ≫ ((α_ (A ⊗ B) A B).inv ≫
        (((𝟙 (A ⊗ B) ⊗ₘ F) ≫ ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫
          (ρ_ A).hom) ≫ G) ⊗ₘ 𝟙 B) ≫ evClass) =
      (α_ (A ⊗ B) A B).inv ≫
        (((𝟙 (A ⊗ B) ⊗ₘ (R ≫ F)) ≫ ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫
          (ρ_ A).hom) ≫ (G ≫ H)) ⊗ₘ 𝟙 B) ≫ evClass
    simp +zetaDelta only [id_tensorHom, tensorHom_id]
    exact hm'
  exact isConjugate_slide hi hj η

end CobordismLow.FreeFramed
