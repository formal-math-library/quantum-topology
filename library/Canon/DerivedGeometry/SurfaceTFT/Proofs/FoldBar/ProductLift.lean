import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ProductSquares
import Canon.InfinityCat.ExteriorProduct

/-!
# Squares over families in the bar construction of two pullbacks

A family in the bar construction of pullback to `A` and to `B` whose two edges are the edges of
the actions on sheaves of tuples lifts, by the squares at a stack `P` with maps to both, to a
family with squares.  The value of the squares is the map of an exterior product.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.productLift`, `FieldTheoryResults.SurfaceTFT.productLift_natural`
* `FieldTheoryResults.SurfaceTFT.squaresValue`, `FieldTheoryResults.SurfaceTFT.productLift_squaresValue`
* `FieldTheoryResults.SurfaceTFT.areNaturallyEquivalent_squaresValue`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

section Value

variable {E : SSet.{u}} (qE : E ⟶ NDelta.{u} 1)

/-- The value of squares, in the underlying infinity-category. -/
def squaresValue : exteriorSquares qE ⟶ (deltaUnderlying 1 qE : SSet.{u}) :=
  Subcomplex.lift (exteriorSquares.value qE)
    (range_le_fibre _ _ _ (exteriorSquares.value_qE qE))

/-- The underlying value, included. -/
theorem squaresValue_ι : squaresValue qE ≫ (deltaUnderlying 1 qE).ι = exteriorSquares.value qE :=
  Subcomplex.lift_ι _ _

variable {qE} {A B C : SSet.{u}} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {p : A ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- **An exterior product is, on families with squares, the value of the squares.** -/
theorem areNaturallyEquivalent_squaresValue (hE : IsDeltaMonoidal 1 qE)
    {Q : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hQ : IsExteriorProduct qB qC qE f g hB hC p Q) :
    AreNaturallyEquivalent
      (pullback.fst (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE) ≫ Q)
      (pullback.snd (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE) ≫
        squaresValue qE) := by
  refine areNaturallyEquivalent_of_comp_deltaUnderlying_ι hE ?_
  rw [Category.assoc, Category.assoc, squaresValue_ι]
  exact hQ.2.2.2.2.2

end Value

/-- A side of a lift. -/
theorem side {A₀ A₁ A₂ A₃ A₄ W W' W'' U : SSet.{u + 1}} {t : W ⊗ U ⟶ A₁} {p : A₁ ⟶ A₂}
    {w : A₂ ⟶ A₃} {m : A₃ ⟶ A₄} {r : W ⟶ W'} {e : W' ⊗ U ⟶ A₃} {c : W' ⟶ W''}
    {e' : W'' ⊗ U ⟶ A₄} {r₀ : W ⟶ A₀} {c₀ : A₀ ⟶ W''}
    (ht : t ≫ p ≫ w = r ▷ U ≫ e) (he : c ▷ U ≫ e' = e ≫ m) (hc : r ≫ c = r₀ ≫ c₀) :
    t ≫ p ≫ w ≫ m = r₀ ▷ U ≫ c₀ ▷ U ≫ e' := by
  rw [reassoc_of% ht, ← he, ← MonoidalCategory.comp_whiskerRight_assoc, hc,
    MonoidalCategory.comp_whiskerRight_assoc]

variable {k : Type u} [CommRing k] {S : Prestack k} {A B P : PerfectOver S}
  {φA : P ⟶ A} {φB : P ⟶ B} {X : (DeltaN.{u + 1} 1)ᵒᵖ} {G : SSet.{u + 1}}
  {T : SSet.{u + 1}}
  {f : T ⟶ associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj A))}
  {g : T ⟶ associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj B))}
  {τ : G ⊗ nerve (Under X) ⟶ functorBar
    (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
    (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g}
  {rA : G ⟶ deltaSheaves A (DeltaN.addMarkedFirst.op.obj X)}
  {rB : G ⟶ deltaSheaves B (DeltaN.addMarked.op.obj X)} (rP : G ⟶ doubleSheaves P X)
  (hτA : τ ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.arrow _ f = rA ▷ _ ≫ rightEdge A X)
  (hτB : τ ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow _ g = rB ▷ _ ≫ leftEdge B X)
  (hA : rA ≫ (sheaves S).map (constantPullback φA _) =
    rP ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
      (forgetLast.app (DeltaN.addMarkedFirst.op.obj X)))))
  (hB : rB ≫ (sheaves S).map (constantPullback φB _) =
    rP ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
      (DeltaN.addMarked.op.map (forgetFirst.app X)))))

include hτA hτB hA hB in
/-- The sides of the family are those of the squares. -/
theorem productLift_condition :
    τ ≫ functorBar.sides _ _ f g (qcMonoidalPullback ((PerfectOver.forget S).map φA))
        (qcMonoidalPullback ((PerfectOver.forget S).map φB)) =
      (rP ▷ _ ≫ productSquares P X) ≫ exteriorSquares.sides _ := by
  refine Eq.trans ?_ ((congrArg (rP ▷ _ ≫ ·) (productSquares_sides P X)).symm.trans
    (Category.assoc _ _ _).symm)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [functorBar.sides, Category.assoc, lift_fst]
    exact side hτA (alongEdge_deltaAction_pullback φA forgetFirst X) hA
  · simp only [functorBar.sides, Category.assoc, lift_snd]
    exact side hτB (alongEdge_deltaAction_pullback φB forgetLast X) hB

/-- **The lift of a family to one with squares.** -/
def productLift : G ⊗ nerve (Under X) ⟶ pullback
    (functorBar.sides (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g
      (qcMonoidalPullback ((PerfectOver.forget S).map φA))
      (qcMonoidalPullback ((PerfectOver.forget S).map φB)))
    (exteriorSquares.sides (associativeMonoidal (qcProj ((PerfectOver.forget S).obj P)))) :=
  pullback.lift τ (rP ▷ _ ≫ productSquares P X) (productLift_condition rP hτA hτB hA hB)

/-- The lift lies over the family. -/
theorem productLift_fst : productLift rP hτA hτB hA hB ≫ pullback.fst _ _ = τ :=
  pullback.lift_fst _ _ _

/-- **The value of the lift tensors all entries.** -/
theorem productLift_squaresValue :
    productLift rP hτA hτB hA hB ≫ pullback.snd _ _ ≫ squaresValue _ =
      fst _ _ ≫ (rP ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
        (tensorAll.app X)))) ≫ underlyingValue P := by
  rw [productLift, pullback.lift_snd_assoc]
  refine (cancel_mono (deltaUnderlying 1 _).ι).1 ?_
  simp only [Category.assoc, squaresValue_ι]
  refine (congrArg (_ ≫ ·) (productSquares_value P X)).trans ?_
  simp only [Category.assoc, whiskerRight_fst_assoc]

/-- **The lifts are natural in the object.** -/
theorem productLift_natural {X' : (DeltaN.{u + 1} 1)ᵒᵖ} {h : X ⟶ X'} {G' : SSet.{u + 1}}
    {R : G ⟶ G'} {τ' : G' ⊗ nerve (Under X') ⟶ functorBar
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
      (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) f g}
    {rA' : G' ⟶ deltaSheaves A (DeltaN.addMarkedFirst.op.obj X')}
    {rB' : G' ⟶ deltaSheaves B (DeltaN.addMarked.op.obj X')} (rP' : G' ⟶ doubleSheaves P X')
    (hτA' : τ' ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.arrow _ f = rA' ▷ _ ≫ rightEdge A X')
    (hτB' : τ' ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow _ g = rB' ▷ _ ≫ leftEdge B X')
    (hA' : rA' ≫ (sheaves S).map (constantPullback φA _) =
      rP' ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
        (forgetLast.app (DeltaN.addMarkedFirst.op.obj X')))))
    (hB' : rB' ≫ (sheaves S).map (constantPullback φB _) =
      rP' ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
        (DeltaN.addMarked.op.map (forgetFirst.app X')))))
    (hτ : R ▷ _ ≫ τ' = G ◁ nerveMap (Under.map h) ≫ τ)
    (hr : R ≫ rP' = rP ≫ (sheaves S).map ((constantAt P).map ((DeltaN.cut 1).map
      ((DeltaN.addMarkedFirst.{u + 1} ⋙ DeltaN.addMarked).op.map h)))) :
    R ▷ _ ≫ productLift rP' hτA' hτB' hA' hB' =
      G ◁ nerveMap (Under.map h) ≫ productLift rP hτA hτB hA hB := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, productLift_fst, productLift_fst, hτ]
  · rw [Category.assoc, Category.assoc, productLift, productLift, pullback.lift_snd,
      pullback.lift_snd, ← MonoidalCategory.comp_whiskerRight_assoc, hr,
      MonoidalCategory.comp_whiskerRight_assoc, productSquares_natural,
      MonoidalCategory.whisker_exchange_assoc]

end FieldTheoryResults.SurfaceTFT

end
