import Canon.HigherFusion.Condensation.Proofs.Existence.ReplacementFamily
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceDwyerKan
import Canon.HigherFusion.Condensation.Proofs.Restriction.Absolute
import Canon.HigherFusion.Condensation.Proofs.Restriction.Condensate
import Canon.HigherFusion.Condensation.Proofs.Restriction.CondensationWitness
import Canon.HigherFusion.Condensation.Proofs.Restriction.PairsEquivalence
import Canon.HigherFusion.Condensation.Proofs.Restriction.Part

/-!
# Trivial restriction along the parts of slices

Let a full subobject of `T` meet, up to condensation, every object. Restriction along the
inclusion of the part of the slice at an object into the slices of a locally condensation complete
space is an equivalence on underlying morphisms: it is one at chosen objects, and passes to their
condensates.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_underlying_precomp_partι`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace HigherFusion.Condensation

open Canon HigherCat HigherCat.NUpleSimplicialSpace

attribute [local implicit_reducible] FamilyOver

variable {n : ℕ}

/-- **Trivial restriction along parts of slices.** -/
theorem isWeakEquivalence_underlying_precomp_partι
    (hU : ∀ m, m < n → RestrictionEquivalence.{u} m)
    {T B : NUpleSimplicialSpace.{u} (n + 1)} (hT : IsCompleteNFoldSegal T)
    (fT : IsInjectivelyFibrant T) (hB : IsCompleteNFoldSegal B) (fB : IsInjectivelyFibrant B)
    (hBl : IsLocallyCondensationComplete B)
    (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1))))))
    (hS : ∀ t : T.Obj, ∃ s, SSet.π₀.mk s ∈ S ∧ Condenses T s t)
    (h : T ⟶ B) (z : B.Obj) (t : T.Obj) (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal n).map (mapsAlongLevels.precomp
      ((Over.map h).map (partι S (sliceOver T t))) (sliceOver B z))).app k) := by
  let P := slices (B := T) fun x : T.Obj => x
  let φy := (FamilyAction.self (n := n) P).push h
  let φu := ((FamilyAction.parts S P).push (fullSubι T S)).push h
  let ι := fun i : FamilyOver P => (Over.map h).map (partι S (P i))
  have hι : ∀ i j, φy.map i j ≫ mapsAlongLevels.precomp (ι i) ((Over.map h).obj (P j)) =
      φu.map i j ≫ mapsAlongLevels.postcomp _ (ι j) := fun i j => by
    ext k l f
    exact Subtype.ext (mapsAlongLevels.restrictAlong_partι S (P i) (P j) f).symm
  have hP : ∀ i, IsInjectiveFibration (P i).hom := fun i => isInjectiveFibration_sliceProj T i fT
  have hE := isLocalFibration_sliceProj (B := B) hB fB hBl z
  have hC : ∀ i j : FamilyOver P,
      IsCompleteNFoldSegal ((underlyingSegal n).obj (enrichedHom (n := n) i j)) := fun i j =>
    isCompleteNFoldSegal_underlyingSegal_mapsAlongLevels (x := P i) (y := P j) fT hT
      (isRightFibration_sliceProj T j fT hT.1.1) fun _ => isCompleteNFoldSegal_sliceFibre fT hT
  have kC := fun i j : FamilyOver P =>
    kanComplex_mapsAlongLevels_obj (x := P i) (hP j) fT
  obtain ⟨s, hs, hst⟩ := hS t
  let σ := enrichedNerveMap (underlyingCounit (n := n) (FamilyOver P)) ≫
    sliceNerveMap T fun x : T.Obj => x
  have hσ₀ : ∀ x : Underlying (n := n) (FamilyOver P),
      objMap σ (enrichedNerveObj x) = (x : T.Obj) := fun x =>
    (congrArg (objMap (sliceNerveMap T fun x : T.Obj => x))
      (objMap_enrichedNerveMap (underlyingCounit (n := n) (FamilyOver P)) x)).trans
        (objMap_sliceNerveMap (B := T) (fun x => x) x)
  have hσ : IsDwyerKanEquivalence σ :=
    isDwyerKanEquivalence_sliceNerveMap (y := fun x : T.Obj => x) fT hT.1
      fun w => ⟨w, isEquivalentObj_self _ _⟩
  obtain ⟨g, f, hgf⟩ := exists_condenses_comp_of_condenses
    (C := Underlying (n := n) (FamilyOver P)) σ hT.1 (X := s) (Y := t) (hC t t).1
    (fun k => kanComplex_underlyingSegal_obj n _ (kC t t) k)
    (fun x y k => (isWeakEquivalence_homToHomSpace x y k).comp
      ((hσ.2 _ _).isWeakEquivalence_app_of_isCompleteNFoldSegal
        ((isCompleteNFoldSegal_iff_of_levelwise (homToHomSpace x y) (fun K => (hC x y).2.1 K.unop)
          (kanComplex_homSpace_obj (kanComplex_enrichedNerve_obj
            (kanComplex_enrichedHom_underlying hP fT)) _ _)
          (isWeakEquivalence_homToHomSpace x y)).1 (hC x y))
        (isCompleteNFoldSegal_homSpace hT _ _) k))
    (by rw [hσ₀ s, hσ₀ t]; exact hst)
  refine isWeakEquivalence_underlying_precomp_of_condenses φu φy ι hι (X := s) (Y := t)
    (hC t t).1 (fun k => kanComplex_underlyingSegal_obj n _ (kC t t) k)
    (fun i => hE.isCompleteNFoldSegal_underlyingMaps (y := sliceOver B z) hB fB)
    (fun i => hE.isCompleteNFoldSegal_underlyingMaps (y := sliceOver B z) hB fB)
    (isAbsolute_of_restrictionEquivalence _
      (hE.isCompleteNFoldSegal_underlyingMaps (y := sliceOver B z) hB fB)
      (hE.isCondensationComplete_underlyingMaps (y := sliceOver B z) hB fB hU
        (isInnerConstant_slice fT hT.1 t)) hU)
    (hE.isCondensationComplete_underlyingMaps (y := sliceOver B z) hB fB hU
      (isInnerConstant_part_slice fT hT.1 S t)) (g := g) (f := f) hgf (fun k => ?_) k
  exact isWeakEquivalence_underlying_precomp (ι s) (z := sliceOver B z)
    (isInjectiveFibration_sliceProj B z fB) fB
    (fun R => hE.isRightFibration.restrictsTrivially_partι_whiskerRight S s hs fB R) k

end HigherFusion.Condensation
