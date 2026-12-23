/-
The 2-morphisms of the loops of a family with trivial kernel.
-/
import Canon.FusionFieldTheory.Proofs.Powers.FamilyRealisers

/-!
# The 2-morphisms of loops with trivial kernel

Where only the trivial loop of a group of loops of parameters gives a family of 1-morphisms a
2-morphism isomorphic to the identity, its loops are 2-morphisms composing like the loops and
isomorphic only along equal loops.

## Main results

* `FusionFieldTheory.Extension.exists_familyRealisers_of_kernel`: **the 2-morphisms.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart (oneLabel)
open FusionFieldTheory.Dualizable (arr arrFunctor arrIdIso pt zeroArrow zeroFunctor
  arrow_zeroFunctor_map_homMk exists_comp_arr_iso nonempty_arr_iso)

noncomputable section

namespace FusionFieldTheory.Extension

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2 + 1)} {x y : X.Obj}

/-- **The 2-morphisms.** When only the trivial loop gives a family a 2-morphism isomorphic to the
identity, its loops are 2-morphisms composing like the loops and isomorphic only along equal
loops. -/
theorem exists_familyRealisers_of_kernel [SSet.KanComplex ((X.homSpace x y).zeroSlice _⦋0⦌)]
    (hX : IsCompleteNFoldSegal X) {S : SSet.{0}}
    (w : S ⟶ (X.homSpace x y).core) {s : S _⦋0⦌} {G : Type*} [Group G] (f : G → (circle ⟶ S))
    (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ f g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ f g))
      (pathArrow (circleProj ≫ f h)) (pathArrow (circleProj ≫ f (g * h))))
    (hker : ∀ g (a : ((X.homSpace x y).homSpace
        (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w)))
        (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w)))).Obj),
      zeroArrow a = (pathSpaceArrow (L := (X.homSpace x y).zeroSlice _⦋0⦌)
        ((pathUple (X.homSpace x y)).objZero (objMap (restrictArrows x y)
          (objMap (restrictFamily (f g)) (objMap (powerHomSpace S X x y)
            (Canon.ihomVertex w)))))).map (constMap (X.homSpace x y).zeroSlice) →
      Nonempty (arr (isCompleteNFoldSegal_homSpace hX x y) a ≅
        𝟙 (pt (isCompleteNFoldSegal_homSpace hX x y)
          (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w))))) →
      g = 1) :
    ∃ a : G → ((X.homSpace x y).homSpace
        (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w)))
        (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w)))).Obj,
      (∀ g, zeroArrow (a g) = (pathSpaceArrow (L := (X.homSpace x y).zeroSlice _⦋0⦌)
        ((pathUple (X.homSpace x y)).objZero (objMap (restrictArrows x y)
          (objMap (restrictFamily (f g)) (objMap (powerHomSpace S X x y)
            (Canon.ihomVertex w)))))).map (constMap (X.homSpace x y).zeroSlice)) ∧
      (∀ g h, Nonempty (arr (isCompleteNFoldSegal_homSpace hX x y) (a g) ≫
        arr (isCompleteNFoldSegal_homSpace hX x y) (a h) ≅
          arr (isCompleteNFoldSegal_homSpace hX x y) (a (g * h)))) ∧
      Nonempty (arr (isCompleteNFoldSegal_homSpace hX x y) (a 1) ≅
        𝟙 (pt (isCompleteNFoldSegal_homSpace hX x y)
          (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w))))) ∧
      ∀ g h, Nonempty (arr (isCompleteNFoldSegal_homSpace hX x y) (a g) ≅
        arr (isCompleteNFoldSegal_homSpace hX x y) (a h)) → g = h := by
  let hH := isCompleteNFoldSegal_homSpace hX x y
  obtain ⟨a, ha, -, hmk⟩ := exists_familyLoops hH w f hl hmul
  -- the realiser of the trivial loop
  obtain ⟨a₁, ha₁, -, ⟨i₁⟩, -⟩ := exists_familyRealisers hX w (G := PUnit.{1}) (fun _ ↦ f 1)
    (fun _ ↦ hl 1) (fun _ _ ↦ by simpa only [mul_one] using hmul 1 1)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
  have h₁ : hoCat.homMk (a 1) = hoCat.homMk (a₁ 1) := (zeroFunctor hH).map_injective
    (HoPoint.arrow_injective ((arrow_zeroFunctor_map_homMk hH (a 1)).trans
      (((ha 1).trans (ha₁ 1).symm).trans (arrow_zeroFunctor_map_homMk hH (a₁ 1)).symm)))
  obtain ⟨j₁⟩ := nonempty_arr_iso hH h₁
  have hcomp : ∀ g h, Nonempty (arr hH (a g) ≫ arr hH (a h) ≅ arr hH (a (g * h))) := fun g h ↦ by
    obtain ⟨c, hc, ⟨i⟩⟩ := exists_comp_arr_iso hH (a g) (a h)
    obtain ⟨j⟩ := nonempty_arr_iso hH (hc.trans (hmk g h))
    exact ⟨i ≪≫ j⟩
  refine ⟨a, ha, hcomp, ⟨j₁ ≪≫ i₁⟩, fun g h ⟨e⟩ ↦ ?_⟩
  obtain ⟨cg⟩ := hcomp g⁻¹ g
  obtain ⟨ch⟩ := hcomp g⁻¹ h
  have : g⁻¹ * h = 1 := hker _ (a (g⁻¹ * h)) (ha _) ⟨ch.symm ≪≫
    Bicategory.whiskerLeftIso _ e.symm ≪≫ cg ≪≫
      eqToIso (congrArg (fun t ↦ arr hH (a t)) (inv_mul_cancel g)) ≪≫ j₁ ≪≫ i₁⟩
  exact inv_mul_eq_one.1 this

end FusionFieldTheory.Extension
