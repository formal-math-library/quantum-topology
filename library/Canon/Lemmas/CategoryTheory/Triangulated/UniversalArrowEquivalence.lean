import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.CorepresentedCompact
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingEquivalence

/-!
# Equivalences detected on the target of a universal arrow

Let `L : C ⥤ D` preserve coproducts and be conservative, and let `W` be the target of a universal
arrow `U ⟶ L.obj W` from a compact generator `U` of `D`.  Then `W` lies in no proper localizing
subcategory of `C`.  A functor `F : C ⥤ C'` of triangulated categories that preserves coproducts is
an equivalence if it is bijective on maps out of `W` and `F.obj W` is of the same kind.

## Main results

* `CategoryTheory.Triangulated.prop_of_universal`: generation;
* `CategoryTheory.Triangulated.isEquivalence_of_universal`: the criterion.
-/

universe w v v' v₁' u u' u₁ u₁'

namespace CategoryTheory.Triangulated

open Category Limits CompactThick Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
  [HasCoproducts.{w} D] {L : C ⥤ D} [L.CommShift ℤ] [L.Additive] [L.ReflectsIsomorphisms]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) L] {W : C} {U : D} {η : U ⟶ L.obj W}

/-- **The target of a universal arrow from a compact generator** to a conservative functor that
preserves coproducts lies in no proper localizing subcategory. -/
theorem prop_of_universal [∀ (n : ℤ) (Y : D), Small.{w} (U⟦n⟧ ⟶ Y)]
    (hη : ∀ b, Function.Bijective fun f : W ⟶ b => η ≫ L.map f)
    (hc : ∀ n : ℤ, factorsFiniteSums.{w} D (U⟦n⟧))
    (hU : ∀ y : D, (∀ (n : ℤ) (g : U⟦n⟧ ⟶ y), g = 0) → IsZero y) (Q : ObjectProperty C)
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)] (hW : Q W) (X : C) : Q X := by
  have (n : ℤ) (Y : C) : Small.{w} (W⟦n⟧ ⟶ Y) :=
    small_of_injective (bijective_shift_comp_map L η hη n Y).1
  refine CompactLocalizing.prop_of_compact_generators_of_small Q (fun _ : PUnit.{w + 1} => W)
    (fun _ n J Y f => ?_) (fun _ => hW) (fun X hX => isZero_of_universal L η hη hU (hX ⟨⟩)) X
  obtain ⟨s, hs⟩ := factorsFiniteSums_shift_of_universal L η hη (hc n) Y f
  refine ⟨s, hs.symm.trans ?_⟩
  rw [sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun _ _ => (assoc _ _ _).symm

variable {C' : Type u₁} [Category.{v} C'] [Preadditive C'] [HasShift C' ℤ] [HasZeroObject C']
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] [HasCoproducts.{w} C']
  [IsTriangulated C'] {D' : Type u₁'} [Category.{v₁'} D'] [Preadditive D'] [HasShift D' ℤ]
  [HasCoproducts.{w} D'] {L' : C' ⥤ D'} [L'.CommShift ℤ] [L'.Additive] [L'.ReflectsIsomorphisms]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) L']

/-- **A functor of triangulated categories that preserves coproducts is an equivalence** if it is
bijective on maps out of the target `W` of a universal arrow from a compact generator and takes `W`
to such a target. -/
theorem isEquivalence_of_universal [∀ (n : ℤ) (Y : D), Small.{w} (U⟦n⟧ ⟶ Y)]
    (hη : ∀ b, Function.Bijective fun f : W ⟶ b => η ≫ L.map f)
    (hc : ∀ n : ℤ, factorsFiniteSums.{w} D (U⟦n⟧))
    (hU : ∀ y : D, (∀ (n : ℤ) (g : U⟦n⟧ ⟶ y), g = 0) → IsZero y)
    (F : C ⥤ C') [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] (hF : F.homBijective W)
    {U' : D'} {η' : U' ⟶ L'.obj (F.obj W)} [∀ (n : ℤ) (Y : D'), Small.{w} (U'⟦n⟧ ⟶ Y)]
    (hη' : ∀ b, Function.Bijective fun f : F.obj W ⟶ b => η' ≫ L'.map f)
    (hc' : ∀ n : ℤ, factorsFiniteSums.{w} D' (U'⟦n⟧))
    (hU' : ∀ y : D', (∀ (n : ℤ) (g : U'⟦n⟧ ⟶ y), g = 0) → IsZero y) : F.IsEquivalence := by
  have : ∀ J : Type w, F.homBijective.IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => F.isClosedUnderColimitsOfShape_homBijective (Discrete J)
  have h : ∀ X, F.homBijective X := prop_of_universal hη hc hU F.homBijective hF
  have : F.Full := ⟨fun {X Y} => (h X Y).2⟩
  have : F.Faithful := ⟨fun {X Y} => @(h X Y).1⟩
  have : ∀ J : Type w, F.essImage.IsClosedUnderColimitsOfShape (Discrete J) := fun J => by
    refine ⟨fun Z hZ => ?_⟩
    obtain ⟨hZ⟩ := hZ
    choose X e using fun j : J => hZ.prop_diag_obj ⟨j⟩
    let i : Discrete.functor X ⋙ F ≅ hZ.diag := Discrete.natIso fun j => (e j.as).some
    exact ⟨colimit (Discrete.functor X), ⟨IsColimit.coconePointsIsoOfNatIso
      (isColimitOfPreserves F (colimit.isColimit _)) hZ.isColimit i⟩⟩
  exact { essSurj := ⟨prop_of_universal hη' hc' hU' F.essImage (F.obj_mem_essImage W)⟩ }

end CategoryTheory.Triangulated
