/-
The half-braidings of the action of loops at the target as interchanges.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopAction
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopCrossing

/-!
# The action of loops and the interchange

The endomorphisms of an arrow `f` in the homotopy bicategory of cells exhibit its category of
endomorphisms.  For them the half-braiding that a lifted loop has through the action of the loops
at the target is the interchange with the loop, and the object acting is the value of the loop.

* `HigherFusion.markedComparisons`: the endomorphisms of an object.
* `HigherFusion.loopValue`: the value of a loop.
* `HigherFusion.exists_crossingData_loopAction`: the half-braiding and the interchange.
-/

universe u v w v' w'

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

section Comparisons

variable {n : ℕ} {V : NUpleSimplicialSpace.{u} (n + 2)} (hV : IsCompleteNFoldSegal V)

/-- The endomorphisms of an object in the homotopy bicategory of cells, as its category of
endomorphisms. -/
def markedComparisons (f : V.Obj) : EndComparisons V f (EndMonoidal (pt hV f))ᴹᵒᵖ :=
  { markedReading hV f (pt hV f) rfl with
    isEquivalence := markedReading_realize_isEquivalence hV f (pt hV f) rfl }

/-- The category of endomorphisms of an object is read by the identity. -/
theorem markedComparisons_toReading (f : V.Obj) :
    (markedComparisons hV f).toReading = markedReading hV f (pt hV f) rfl :=
  rfl

/-- The value in a reading of an endomorphism of an object. -/
def markedValue {q : V.Obj} {B : Type w} [Category.{v} B] [MonoidalCategory B]
    (R : EndReading V q B) : (pt hV q ⟶ pt hV q) ⥤ B :=
  mopFunctor (EndMonoidal (pt hV q)) ⋙ markedTransfer hV (pt hV q) rfl R

/-- The transfer along an equality of marks has the same values. -/
theorem nonempty_markedTransfer_obj {q : V.Obj} {B : Type w} [Category.{v} B] [MonoidalCategory B]
    (R : EndReading V q B) (m : MarkedBicat (isMarked_cells hV)) (hm : m.mark = objMark V q)
    (e : m = pt hV q) (g : m ⟶ m) (ℓ : pt hV q ⟶ pt hV q)
    (i : CategoryStruct.comp g (eqToHom e) ≅ CategoryStruct.comp (eqToHom e) ℓ) :
    Nonempty ((markedTransfer hV m hm R).obj (MonoidalOpposite.mop (g : EndMonoidal m)) ≅
      (markedValue hV R).obj ℓ) := by
  subst e
  exact ⟨(markedTransfer hV _ hm R).mapIso
    ((Bicategory.rightUnitor g).symm ≪≫ i ≪≫ Bicategory.leftUnitor ℓ).mop⟩

end Comparisons

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {u x : X.Obj} {f : (X.homSpace u x).Obj}
  (hX : IsCompleteNFoldSegal X) {B : Type w} [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B] (LC : GridComparisons X x B)
  (h : (ArrowOver u x).Obj) (hh : objMap (arrowOverFst u x) h = f)

/-- The value of an endomorphism of the identity. -/
abbrev loopValue : (idPt x hX ⟶ idPt x hX) ⥤ B :=
  markedValue (isCompleteNFoldSegal_homSpace hX x x) LC.toEndComparisons.toReading

/-- The object over the arrow. -/
abbrev arrowPt : OverWitnesses u x hX :=
  pt (isCompleteNFoldSegal_arrowOver u x hX) h

include hh in
/-- The first leg at the object over the arrow is the arrow. -/
theorem overFirst_arrowPt :
    (overFirst u x hX).obj (arrowPt hX h) = pt (isCompleteNFoldSegal_homSpace hX u x) f :=
  markedBicat_ext (markedMap_mark (witnessFirst u x) (objMap_witnessFirst_base h hh) _ _
    (markedMap_mark (overWitness u x) rfl _ _ rfl))

include hh in
/-- The composite leg at the object over the arrow is the arrow. -/
theorem overComposite_arrowPt :
    (overComposite u x hX).obj (arrowPt hX h) = pt (isCompleteNFoldSegal_homSpace hX u x) f :=
  markedBicat_ext (markedMap_mark (witnessComposite u x) (objMap_witnessComposite_base h hh) _ _
    (markedMap_mark (overWitness u x) rfl _ _ rfl))

/-- The action on the endomorphisms of the arrow. -/
abbrev arrowAction :
    (EndMonoidal (pt (isCompleteNFoldSegal_homSpace hX u x) f))ᴹᵒᵖ × B ⥤
      (EndMonoidal (pt (isCompleteNFoldSegal_homSpace hX u x) f))ᴹᵒᵖ :=
  loopAction (markedComparisons (isCompleteNFoldSegal_homSpace hX u x) f) LC h hh hX

attribute [local instance] loopActionMonoidal

set_option maxHeartbeats 800000 in
-- the legs at the arrows with a contraction are unfolded
/-- **The half-braiding of the action at a lifted loop is the interchange of the loop.** -/
theorem exists_crossingData_loopAction
    (i : ∀ φ, (arrowAction hX LC h hh).obj (φ, 𝟙_ B) ≅ φ)
    (hi : ∀ {φ ψ : (EndMonoidal (pt (isCompleteNFoldSegal_homSpace hX u x) f))ᴹᵒᵖ} (g : φ ⟶ ψ),
      actionMapLeft (arrowAction hX LC h hh) g ≫ (i ψ).hom = (i φ).hom ≫ g)
    {a : MarkedBicat (isMarked_cells (isCompleteNFoldSegal_homSpace hX u x))}
    {t : OverWitnesses u x hX} (eb : (overComposite u x hX).obj t = a)
    {ℓ : idPt x hX ⟶ idPt x hX}
    (l : Lift.Loop (overFirst u x hX) (overSecond u x hX) (overBase u x hX) ℓ (arrowPt hX h))
    (m : Lift.Loop (overFirst u x hX) (overSecond u x hX) (overBase u x hX) ℓ t) :
    HasInterchange (arrowAction hX LC h hh) i
      (loopImage (overComposite u x hX) (overComposite_arrowPt hX h hh) l.hom)
      (loopImage (overComposite u x hX) eb m.hom) ((loopValue hX LC).obj ℓ) := by
  obtain ⟨v⟩ := nonempty_markedTransfer_obj (isCompleteNFoldSegal_homSpace hX x x)
    LC.toEndComparisons.toReading ((secondLeg u x hX).obj ((overMap u x hX).obj (arrowPt hX h)))
    (markedMap_mark (witnessSecond u x) (objMap_witnessSecond_base h) _ _
      (markedMap_mark (overWitness u x) rfl _ _ rfl))
    (overSecond_obj u x hX (arrowPt hX h)) _ ℓ l.second
  have hN := isReadingFactor_loopAction (markedComparisons (isCompleteNFoldSegal_homSpace hX u x) f)
    LC h hh hX
  unfold sourceReading firstReading secondReading compositeReading at hN
  rw [markedComparisons_toReading] at hN
  have key := exists_crossingData_of_reading (n := n) (W := WitnessSpace u x) (V := X.homSpace u x)
    (V' := X.homSpace x x) (α := witnessFirst u x) (β := witnessSecond u x)
    (γ := witnessComposite u x) (isCompleteNFoldSegal_witness u x hX)
    (isCompleteNFoldSegal_homSpace hX u x) (isCompleteNFoldSegal_homSpace hX x x)
    (overMap u x hX).obj (r := idPt x hX) (overSecond_obj u x hX)
    (isJointlyFullyFaithful_overWitnesses u x hX)
    (isSurjectiveOnTrivialised_overWitnesses u x hX) (arrowPt hX h) t
    (w₀ := objMap (overWitness u x) h) (markedMap_mark (overWitness u x) rfl _ _ rfl)
    (f := f) (q := X.idHom x) (objMap_witnessFirst_base h hh) (objMap_witnessSecond_base h)
    (objMap_witnessComposite_base h hh) (overFirst_arrowPt hX h hh)
    (overComposite_arrowPt hX h hh) eb LC.toEndComparisons.toReading
    (N := arrowAction hX LC h hh) hN i hi l m v
  exact key

end HigherFusion
