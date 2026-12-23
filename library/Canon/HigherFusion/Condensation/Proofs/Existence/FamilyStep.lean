import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.HigherFusion.Condensation.Proofs.Existence.Homotopic
import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Condensation.Proofs.Presheaves.Reindex
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceNerve

/-!
# Enlarging a base by a family over it

Let a family over a complete (n+1)-fold Segal space `B` contain the slices, and let the objects of
morphisms of its underlying category be complete and condensation complete. The completion of
the nerve of that category is then locally condensation complete, and as the nerve of slices is
Dwyer–Kan equivalent to `B` it receives a fully faithful functor from `B`, compatible with the
inclusion of slices into the family.

## Main definitions

* `HigherFusion.Condensation.withSlices B Q`: the slices together with a family over `B`.

## Main results

* `HigherFusion.Condensation.isLocallyCondensationComplete_of_nerve`
* `HigherFusion.Condensation.exists_completion_withSlices`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

open Canon (IsInjectiveFibration IsInjectivelyFibrant MultiSimplicialSpace)

variable {n : ℕ}

/-- A functor followed by another is fully faithful when both are. -/
theorem isFullyFaithful_comp {X Y Z : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hZ : IsNFoldSegal Z) (hf : IsFullyFaithful f) (hg : IsFullyFaithful g) :
    IsFullyFaithful (f ≫ g) := fun x x' => by
  rw [homSpaceMap_comp]
  exact IsDwyerKanEquivalence.comp_of_isNFoldSegal (hf x x') (hg _ _) (hZ.homSpace _ _)

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  {Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The completion of the nerve is locally condensation complete when the objects of morphisms
are complete and condensation complete. -/
theorem isLocallyCondensationComplete_of_nerve {c : enrichedNerve (n := n) C ⟶ Y}
    (hc : IsCompletion c) (hC : ∀ x y : C, IsCompleteNFoldSegal (enrichedHom (n := n) x y))
    (hC' : ∀ x y : C, IsCondensationComplete (enrichedHom (n := n) x y)) :
    IsLocallyCondensationComplete Y := by
  intro z z'
  have hY := hc.2.1
  obtain ⟨p, hp⟩ := hc.2.2.1 z
  obtain ⟨q, hq⟩ := hc.2.2.1 z'
  obtain ⟨x, rfl⟩ := exists_enrichedNerveObj_eq p
  obtain ⟨y, rfl⟩ := exists_enrichedNerveObj_eq q
  refine (isCondensationComplete_homSpace_iff_of_π₀ hY
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hp)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hq)).1 ?_
  have kA := fun K => (hC x y).2.1 (unop K)
  have kH := kanComplex_homSpace_obj hc.1.kanComplex_level (enrichedNerveObj x) (enrichedNerveObj y)
  have hH : IsCompleteNFoldSegal (homSpace (enrichedNerve (n := n) C) (enrichedNerveObj x)
      (enrichedNerveObj y)) :=
    (isCompleteNFoldSegal_iff_of_levelwise (homToHomSpace x y) kA kH
      (isWeakEquivalence_homToHomSpace x y)).1 (hC x y)
  exact (isCondensationComplete_iff_of_isDwyerKanEquivalence (hc.2.2.2 _ _) hH
    (isCompleteNFoldSegal_homSpace hY _ _)).1
    ((isCondensationComplete_iff_of_levelwise _ (hC x y) hH
      (isWeakEquivalence_homToHomSpace x y)).1 (hC' x y))

variable (B : NUpleSimplicialSpace.{u} (n + 1)) {J : Type u}

/-- The slices at all objects, together with a family. -/
def withSlices (Q : J → Over (B : MultiSimplicialSpace.{u} (n + 1))) :
    B.Obj ⊕ J → Over (B : MultiSimplicialSpace.{u} (n + 1)) :=
  Sum.elim (slices (B := B) fun x => x) Q

variable {B} {Q : J → Over (B : MultiSimplicialSpace.{u} (n + 1))}

/-- **Enlargement by a family.** The completion of the nerve of the slices and a family with
complete, condensation complete morphisms is locally condensation complete and receives a fully
faithful functor from the base which restricts along the nerve of slices to the inclusion. -/
theorem exists_completion_withSlices (hB : IsCompleteNFoldSegal B) (fB : IsInjectivelyFibrant B)
    (hP : ∀ i, IsInjectiveFibration (withSlices B Q i).hom)
    (hPS : ∀ i, IsNUpleSegal (n := n + 1) (withSlices B Q i).left)
    (hσ : IsDwyerKanEquivalence (enrichedNerveMap (underlyingCounit (n := n)
      (FamilyOver (slices (B := B) fun x => x))) ≫ sliceNerveMap B fun x => x))
    (hc : ∀ i j, IsCompleteNFoldSegal
      ((underlyingSegal n).obj (mapsAlongLevels (withSlices B Q i) (withSlices B Q j))))
    (hc' : ∀ i j, IsCondensationComplete
      ((underlyingSegal n).obj (mapsAlongLevels (withSlices B Q i) (withSlices B Q j)))) :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1))
      (c : enrichedNerve (n := n) (Underlying (n := n) (FamilyOver (withSlices B Q))) ⟶ Y)
      (g : B ⟶ Y), IsCompletion c ∧ IsInjectivelyFibrant Y ∧ IsLocallyCondensationComplete Y ∧
        IsFullyFaithful g ∧
        SSet.π₀.mk (coherentNat.ofNatTrans ((enrichedNerveMap (underlyingCounit (n := n)
            (FamilyOver (slices (B := B) fun x => x))) ≫ sliceNerveMap B fun x => x) ≫ g)) =
          SSet.π₀.mk (coherentNat.ofNatTrans (enrichedNerveMap (underlyingFunctor
            (reindexFunctor (n := n) (withSlices B Q) Sum.inl)) ≫ c)) := by
  let P := withSlices B Q
  have hP' : ∀ x : B.Obj, IsInjectiveFibration (slices (B := B) (fun x => x) x).hom :=
    fun x => hP (Sum.inl x)
  have hX := isNFoldSegal_enrichedNerve_underlying (P := P) hP fB hPS hB.1.1
  have hN := isNFoldSegal_enrichedNerve_underlying (n := n)
    (P := slices (B := B) fun x => x) hP' fB (fun x => hPS (Sum.inl x)) hB.1.1
  obtain ⟨Y, c, hcY, fY⟩ := exists_isCompletion_isInjectivelyFibrant hX
  let σ := enrichedNerveMap (underlyingCounit (n := n)
    (FamilyOver (slices (B := B) fun x => x))) ≫ sliceNerveMap B fun x => x
  let r := enrichedNerveMap (underlyingFunctor (reindexFunctor (n := n) P Sum.inl))
  obtain ⟨γ, hγ⟩ := (isWeakEquivalence_precomp_of_isDwyerKanEquivalence hσ hN hB.1
    hcY.2.1).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans (r ≫ c)))
  obtain ⟨g, rfl⟩ := exists_ofNatTrans_eq fY γ
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hγ
  refine ⟨Y, c, g, hcY, fY, isLocallyCondensationComplete_of_nerve hcY hc hc', ?_, hγ⟩
  refine isFullyFaithful_of_comp σ g hσ hN hB hcY.2.1 ?_
  exact (isFullyFaithful_iff_of_π₀_eq hN hcY.2.1.1 fY hγ).2
    (isFullyFaithful_comp hcY.2.1.1 (isFullyFaithful_reindex (P := P) hP fB Sum.inl) hcY.2.2.2)

end HigherFusion.Condensation
