import Canon.HigherFusion.Ribbon.TruncatedCategory
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Handedness
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Truncation
import Canon.Lemmas.HigherFusion.Ribbon.LineSquares
import Canon.Lemmas.HigherFusion.Ribbon.TruncationExists
import Canon.Lemmas.HigherFusion.Ribbon.TruncationUnique

/-!
# Tests of the truncated category of a twice delooped category

The ordered monoid `ℕ` is a symmetric monoidal category, delooped twice by the ordered bar
construction.  Its truncation is the order of `ℕ`: it has morphisms that are not invertible.

A triple Segal space connected in the delooping directions has a truncation that is braided
monoidal by the two products.  The two products determine that structure: any other one with
comparisons differs from it only by a monoidal structure on the identity functor, and the
comparisons tell a braiding from its reverse.  Every small braided monoidal category is the
truncation of such a space, with exactly that structure.  Outside these spaces there need be no
monoidal structure at all.
-/

noncomputable section

namespace HigherFusion.TruncatedCategory.Sanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

/-- The levels `(1, 1, •)` of the twice delooped order of `ℕ` are the nerve of that order. -/
theorem nonempty_natLevelsIso :
    Nonempty ((firstDirection (orderedBar.{0} 2 ℕ) ⦋1⦌).obj (op ⦋1⦌) ≅
      discreteSpace.obj (nerve ℕ)) := by
  have e : ∀ k : Fin 1 → SimplexCategory,
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, k)) =
        (sliceFunctor (Fin.last 2) fun _ => ⦋1⦌).obj (k 0) := fun k => by
    funext i
    fin_cases i <;> rfl
  refine ⟨?_ ≪≫ NUpleSimplicialSpace.ofSimplicial.mapIso (orderedBarSliceCubeIso (k := 2) ℕ)⟩
  let E : ∀ k : Fin 1 → SimplexCategory,
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, k)) ≅
        (sliceFunctor (Fin.last 2) fun _ => ⦋1⦌).obj (k 0) := fun k =>
    { hom := fun i => eqToHom (congrFun (e k) i)
      inv := fun i => eqToHom (congrFun (e k).symm i)
      hom_inv_id := funext fun i => by simp
      inv_hom_id := funext fun i => by simp }
  refine NatIso.ofComponents
    (fun k => (orderedBar.{0} 2 ℕ).mapIso (E k.unop).symm.op) fun {k l} f => ?_
  change (orderedBar.{0} 2 ℕ).map _ ≫ (orderedBar.{0} 2 ℕ).map _ =
    (orderedBar.{0} 2 ℕ).map _ ≫ (orderedBar.{0} 2 ℕ).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (Quiver.Hom.unop_inj (funext fun i => ?_))
  fin_cases i
  · exact (Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory))).trans
      (Category.comp_id (𝟙 (⦋1⦌ : SimplexCategory))).symm
  · exact (Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory))).trans
      (Category.comp_id (𝟙 (⦋1⦌ : SimplexCategory))).symm
  · exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm

/-- The truncation of the twice delooped ordered monoid `ℕ` is the order of `ℕ`. -/
theorem nonempty_equivalence_nat : Nonempty (BraidedTruncation (orderedBar.{0} 2 ℕ) ≌ ℕ) := by
  obtain ⟨h⟩ := nonempty_natLevelsIso
  have : (hoCat.ofNerve ℕ).IsEquivalence := (hoCat.ofNerve_isEquivalence ℕ).1
  exact ⟨(CategoryTheory.Equivalence.mk (hoCat.map h.hom) (hoCat.map h.inv)
    (eqToIso (by rw [← hoCat.map_comp, h.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, h.inv_hom_id, hoCat.map_id]))).trans
      (hoCat.ofNerve ℕ).asEquivalence⟩

/-- Morphisms of the truncation need not be invertible: it is no groupoid of objects. -/
theorem exists_not_isIso :
    ∃ (a b : BraidedTruncation (orderedBar.{0} 2 ℕ)) (f : a ⟶ b), ¬ IsIso f ∧ IsEmpty (b ⟶ a) := by
  obtain ⟨E⟩ := nonempty_equivalence_nat
  refine ⟨E.inverse.obj 0, E.inverse.obj 1, E.inverse.map (homOfLE zero_le_one), fun h => ?_,
    ⟨fun g => ?_⟩⟩
  · have : IsIso (homOfLE zero_le_one : (0 : ℕ) ⟶ 1) := isIso_of_reflects_iso _ E.inverse
    exact absurd (leOfHom (inv (homOfLE zero_le_one : (0 : ℕ) ⟶ 1))) (by decide)
  · exact absurd (leOfHom (E.inverse.preimage g)) (by decide)
/-- The truncation of the twice delooped `ℕ` has more than the base point as an object. -/
theorem not_subsingleton_nat : ¬ Subsingleton (BraidedTruncation (orderedBar.{0} 2 ℕ)) := by
  intro h
  obtain ⟨E⟩ := nonempty_equivalence_nat
  have e : E.inverse.obj 1 = E.inverse.obj 0 := h.elim _ _
  exact absurd (leOfHom (E.inverse.preimage (eqToHom e))) (by decide)

open LineSquares in
/-- The truncation of the twice delooped lines has only the two lines as objects. -/
theorem eq_or_eq_or_eq_lineSquares (x y z : BraidedTruncation lineSquares) :
    x = y ∨ y = z ∨ x = z := by
  have h : ∀ a b : BraidedTruncation lineSquares,
      lineDeg (truncationToLines.obj a) = lineDeg (truncationToLines.obj b) → a = b := by
    intro a b e
    refine eq_of_toLines (congrArg (hoCat.mk (X := lineGamma.obj (1 : ℕ))) (funext fun i => ?_))
    fin_cases i
    exact Prod.ext e ((signCocycles.eq_zero _).trans (signCocycles.eq_zero _).symm)
  have hc : ∀ a b c : ZMod 2, a = b ∨ b = c ∨ a = c := by decide
  exact (hc _ _ _).imp (h _ _) fun e => e.imp (h _ _) (h _ _)

/-- **The source's case**: the truncation of a triple Segal space connected in the delooping
directions is braided monoidal by the two products. -/
theorem exists_braided {Y : NUpleSimplicialSpace.{0} (2 + 1)} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) :
    ∃ (m : MonoidalCategory (BraidedTruncation Y))
      (br : @BraidedCategory (BraidedTruncation Y) _ m),
      Nonempty (@BraidedTruncationComparisons Y m br) :=
  exists_braidedTruncationComparisons hY hc

/-- Every small braided monoidal category, symmetric or not, is the truncation of a space that is
weakly equivalent to a 2-monoidal one, as braided monoidal categories. -/
theorem exists_braided_equivalence (E : Type) [SmallCategory E] [MonoidalCategory E]
    [BraidedCategory E] : ∃ (Y T : NUpleSimplicialSpace.{0} (2 + 1)) (φ : Y ⟶ T),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal 2 0 T ∧
        ∃ (_ : MonoidalCategory (BraidedTruncation Y)) (_ : BraidedCategory (BraidedTruncation Y))
          (F : E ⥤ BraidedTruncation Y) (_ : F.Braided),
          F.IsEquivalence ∧ Nonempty (BraidedTruncationComparisons Y) := by
  obtain ⟨m, b, _, F, hF, he, -, hB⟩ := exists_braided_gridValue E
  obtain ⟨T, φ, hφ, hT⟩ := exists_isKMonoidal_of_isHybrid (isKMonoidal_gridDelooping E).1
    (isKMonoidal_gridDelooping E).2
  exact ⟨gridDelooping E, T, φ, hφ, hT, m, b, F, hF, he, hB⟩

/-- **The structure is built from the two products and is the only one**: a triple Segal space
connected in the delooping directions has a braided structure on its truncation with comparisons
to its products, and every such structure is braided equivalent to it by the identity functor. -/
theorem exists_unique_braided {Y : NUpleSimplicialSpace.{0} (2 + 1)} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) :
    ∃ (m : MonoidalCategory (BraidedTruncation Y))
      (br : @BraidedCategory (BraidedTruncation Y) _ m),
      Nonempty (@BraidedTruncationComparisons Y m br) ∧
        ∀ (m' : MonoidalCategory (BraidedTruncation Y))
          (br' : @BraidedCategory (BraidedTruncation Y) _ m'),
          Nonempty (@BraidedTruncationComparisons Y m' br') →
            Nonempty (@Functor.Braided (BraidedTruncation Y) _ m br (BraidedTruncation Y) _ m' br'
              (𝟭 (BraidedTruncation Y))) := by
  obtain ⟨m, br, ⟨B⟩⟩ := exists_braidedTruncationComparisons hY hc
  exact ⟨m, br, ⟨B⟩, fun m' br' ⟨B'⟩ =>
    BraidedTruncationComparisons.exists_braided_id hY hc B B'⟩

/-- **The truncation of the delooping of a braided category is that category and no other**:
whichever braided structure has comparisons with the two products, the category is braided
equivalent to the truncation with it. -/
theorem exists_braided_equivalence_of_comparisons (E : Type) [SmallCategory E]
    [MonoidalCategory E] [BraidedCategory E] :
    ∃ (Y T : NUpleSimplicialSpace.{0} (2 + 1)) (φ : Y ⟶ T),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal 2 0 T ∧
        ∃ F : E ⥤ BraidedTruncation Y, F.IsEquivalence ∧
          ∀ (m : MonoidalCategory (BraidedTruncation Y))
            (br : @BraidedCategory (BraidedTruncation Y) _ m),
            Nonempty (@BraidedTruncationComparisons Y m br) →
              Nonempty (@Functor.Braided E _ _ _ (BraidedTruncation Y) _ m br F) := by
  obtain ⟨m, br, _, F, hF, he, -, ⟨B⟩⟩ := exists_braided_gridValue E
  have hk := isKMonoidal_gridDelooping E
  obtain ⟨T, φ, hφ, hT⟩ := exists_isKMonoidal_of_isHybrid hk.1 hk.2
  refine ⟨gridDelooping E, T, φ, hφ, hT, F, he, fun m' br' ⟨B'⟩ => ?_⟩
  obtain ⟨hI⟩ := BraidedTruncationComparisons.exists_braided_id hk.1.1 (hk.2 1 rfl) B B'
  let := m'
  let := br'
  let h : (F ⋙ 𝟭 (BraidedTruncation (gridDelooping E))).Braided :=
    @Functor.Braided.instComp E _ _ _ (BraidedTruncation (gridDelooping E)) _ m br
      (BraidedTruncation (gridDelooping E)) _ m' br' F (𝟭 _) hF hI
  exact ⟨h⟩

open CategoryTheory.RibbonBalancedSanity in
/-- **Not every braiding qualifies**: on the truncation of the delooping of the integer graded
lines with the braiding `2 ^ (x y)` one braiding has comparisons and its reverse has none. -/
theorem exists_braiding_not_induced :
    ∃ (m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))))
      (b : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m),
      Nonempty (@BraidedTruncationComparisons _ m b) ∧
        IsEmpty (@BraidedTruncationComparisons _ m
          (@reverseBraiding (BraidedTruncation (gridDelooping (Ln ℤ))) _ m b)) := by
  obtain ⟨m, b, hb, hrev, -⟩ := exists_handed_comparisons
  exact ⟨m, b, hb, hrev _ fun p q => rfl⟩

/-- **Non-example**: for the empty space, which is not connected, the truncation is empty and
has no monoidal structure. -/
theorem isEmpty_monoidal_empty : IsEmpty (MonoidalCategory (BraidedTruncation.{0}
    ((Functor.const _).obj ((Functor.const _).obj PEmpty.{1})))) :=
  ⟨fun m => (@MonoidalCategoryStruct.tensorUnit _ _ m.toMonoidalCategoryStruct).as.elim⟩

end HigherFusion.TruncatedCategory.Sanity

end
