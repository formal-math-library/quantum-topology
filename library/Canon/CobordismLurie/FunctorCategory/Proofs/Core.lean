import Canon.CobordismLurie.FunctorCategory.Proofs.Directions
import Canon.CobordismLurie.FunctorCategory.Proofs.GenericCell
import Canon.CobordismLurie.FunctorCategory.Proofs.Restriction

/-!
# The functor category as a core

Let `C` be a functor from Segal's category `Γ` to complete n-fold Segal spaces. The functor category
`Fun⊗(A, C)` is made of the transformations out of the products of `A` with the walking cells, and
its variant of those out of the products with the representables. The variant is complete in every
direction, and the comparison map identifies the functor category with its core. So an n-fold Segal
space has the same maps to both.

## Main results

* `CobordismLurie.FunctorCategory.exists_isWeakEquivalence_comp_coreι`
* `CobordismLurie.FunctorCategory.isWeakEquivalence_toUncollapsedMaps_of_isNFoldSegal`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLurie.FunctorCategory

open HigherCat
open Canon (mapSpace IsInjectivelyFibrant)
open Canon.MultiSimplicialSpace (core coreι)

variable {n : ℕ}

/-- Let `ι : V ⟶ U` be a monomorphism through which all maps from the walking cell `Θ(k)` to `U`
factor. A map to the level `k` of `V` whose composite with `ι` is evaluation at the generic cell,
under an equivalence of its source with the maps `Θ(k) ⟶ U`, is a weak equivalence. -/
theorem isWeakEquivalence_of_comp_eq_evalCell {U V : NUpleSimplicialSpace.{u} n} {ι : V ⟶ U}
    [Mono ι] (hV : IsInjectivelyFibrant V) (hS : IsNFoldSegal V) {k : Fin n → SimplexCategory}
    [IsIso (mapSpace.postcomp ((NUpleSimplicialSpace.cell.{u} n).obj k) ι)] {W : SSet.{u}}
    {w : W ⟶ V.obj (op k)} {r : W ⟶ mapSpace ((NUpleSimplicialSpace.cell.{u} n).obj k) U}
    (hr : IsWeakEquivalence r) (h : w ≫ ι.app (op k) = r ≫ mapsToCoherent _ U ≫ evalCell U k) :
    IsWeakEquivalence w := by
  have key : w = (r ≫ inv (mapSpace.postcomp _ ι)) ≫ mapsToCoherent _ V ≫ evalCell V k := by
    refine (cancel_mono (ι.app (op k))).1 ?_
    rw [h, Category.assoc, Category.assoc, Category.assoc, ← postcomp_evalCell,
      reassoc_of% (mapsToCoherent_comp_postcomp _ ι), IsIso.inv_hom_id_assoc]
  rw [key]
  exact (hr.comp (isWeakEquivalence_of_isIso _)).comp (((Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_mapsToCoherent _ hV)).comp
      (isWeakEquivalence_evalCell k hV.kanComplex_obj hS))

variable (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- Restriction along the representables of a walking cell, read at the generic cell, is restriction
along the quotient map onto the cell. -/
theorem restrictAlongSimplices_evalCell (k : (Fin n → SimplexCategory)ᵒᵖ) :
    restrictAlongSimplices A C ((NUpleSimplicialSpace.cell.{u} n).obj k.unop) ≫
      evalCell (uncollapsedFun A C) k.unop = (toUncollapsedFun A C).app k := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  refine Eq.trans (b := (restrictAt A C ((NUpleSimplicialSpace.cell.{u} n).obj k.unop) k).app l
    ((ULift.up (Quot.mk _ (𝟙 k.unop)) : ULift.{u} _), SSet.yonedaEquiv (SSet.yonedaEquiv.symm φ)))
      rfl ?_
  rw [SSet.yonedaEquiv.apply_symm_apply φ]
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun r => ?_)
  ext ⟨⟨a, ⟨f⟩⟩, t, s⟩
  exact congrArg (fun g => (φ.1 m σ).app r ((a, (ULift.up (Quot.mk _ g) : ULift.{u} _)), t, s))
    (Category.comp_id f)

variable {C}

/-- **The functor category is the core** of its variant with representables: the comparison map
factors through the core by a levelwise weak equivalence. -/
theorem exists_isWeakEquivalence_comp_coreι (hC : ∀ m, IsCompleteNFoldSegal (C.obj m)) :
    ∃ c : symmMonoidalFun A C ⟶ core (uncollapsedFun A C),
      c ≫ coreι (uncollapsedFun A C) = toUncollapsedFun A C ∧ ∀ k, IsWeakEquivalence (c.app k) := by
  have hU : IsInjectivelyFibrant (uncollapsedFun A C) :=
    isInjectivelyFibrant_uncollapsedFun fun d => (hC d.1).2.1 d.2.unop
  have hF := Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun A hC
  obtain ⟨c, hc⟩ := Canon.MultiSimplicialSpace.exists_comp_coreι_of_nFold _
    (Bridge.canon_isNFoldSegalSpace hF.1 fun k => hF.2.1 k.unop) (toUncollapsedFun A C)
  refine ⟨c, hc, fun k => ?_⟩
  have := isIso_postcomp_coreι_of_surjective
    (surjective_mapπ₀_cell_toZeroAbove k.unop) (uncollapsedFun A C)
  have := isIso_restrictMaps A C ((NUpleSimplicialSpace.cell.{u} n).obj k.unop)
  refine isWeakEquivalence_of_comp_eq_evalCell (ι := coreι (uncollapsedFun A C)) (k := k.unop)
    (Canon.MultiSimplicialSpace.isInjectivelyFibrant_core hU)
    (Bridge.isNFoldSegal_of_canon (Canon.MultiSimplicialSpace.isCompleteNFoldSegalSpace_core
      (fun i l => isCompleteSegalSpace_direction_uncollapsedFun i l A hC) hU).1)
    (isWeakEquivalence_of_isIso (restrictMaps A C ((NUpleSimplicialSpace.cell.{u} n).obj k.unop)))
    ?_
  exact (NatTrans.congr_app hc k).trans ((restrictAlongSimplices_evalCell A C k).symm.trans
    ((congrArg (· ≫ evalCell _ _) (restrictAlongSimplices_eq A C _)).trans (Category.assoc _ _ _)))

/-- **The backward map.** From an n-fold Segal space the coherent maps to the functor category are
those to its variant with representables. -/
theorem isWeakEquivalence_toUncollapsedMaps_of_isNFoldSegal
    (hC : ∀ m, IsCompleteNFoldSegal (C.obj m)) {E : NUpleSimplicialSpace.{u} n}
    (hE : IsNFoldSegal E) : IsWeakEquivalence (toUncollapsedMaps A C E) := by
  have hU : IsInjectivelyFibrant (uncollapsedFun A C) :=
    isInjectivelyFibrant_uncollapsedFun fun d => (hC d.1).2.1 d.2.unop
  have hV := Canon.MultiSimplicialSpace.isInjectivelyFibrant_core hU
  obtain ⟨c, hc, hw⟩ := exists_isWeakEquivalence_comp_coreι A hC
  have := isIso_postcomp_coreι_of_surjective (surjective_mapπ₀_toZeroAbove hE) (uncollapsedFun A C)
  rw [toUncollapsedMaps, ← hc, coherentNat.postcomp_comp]
  exact (Bridge.isWeakEquivalence_postcomp E hw
    (fun _ => Bridge.kanComplex_coherentNat _ fun d => (hC d.1).2.1 d.2.unop)
    hV.kanComplex_obj).comp ((Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_coherentNat_postcomp_of_mapSpace E _ hV hU
        (Canon.IsWeakEquivalence.of_isIso _)))

end CobordismLurie.FunctorCategory
