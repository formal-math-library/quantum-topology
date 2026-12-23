import Canon.HigherFusion.Condensation.Proofs.Existence.FamilyStep
import Canon.HigherFusion.Condensation.Proofs.Locality.MonadStep
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceDwyerKan

/-!
# The splitting step for monomorphic monads from a family over the base

Let a family over an injectively fibrant complete (n+1)-fold Segal space `B` have one member for
each monomorphic monad in `B` and each object of the walking condensation, so that in every
completion of the nerve of the slices and this family each such monad splits, the splitting
taking an object to the member it labels. Then this completion is exhausted by condensates of
`B`, every object of the walking condensation being a condensate of the monad's.

## Main results

* `HigherFusion.Condensation.exists_monoStep_of_family`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

open Canon (IsInjectiveFibration IsInjectivelyFibrant MultiSimplicialSpace)

variable {n : ℕ}

variable {R₀ : NUpleSimplicialSpace.{u} (n + 1)} {i₀ : condensationPresentation.{u} (n + 1) ⟶ R₀}
  {B : NUpleSimplicialSpace.{u} (n + 1)}

/-- The index set of the family: monomorphic monads and objects of the walking condensation. -/
abbrev MonadLabel (i₀ : condensationPresentation.{u} (n + 1) ⟶ R₀)
    (B : NUpleSimplicialSpace.{u} (n + 1)) : Type u :=
  {φ : modelMonad i₀ ⟶ B // Mono φ} × R₀.Obj

/-- **The step for monomorphic monads.** -/
theorem exists_monoStep_of_family (hi₀ : IsFreeOn i₀)
    (hB : IsCompleteNFoldSegal B) (fB : IsInjectivelyFibrant B)
    (Q : MonadLabel i₀ B → Over (B : MultiSimplicialSpace.{u} (n + 1)))
    (hP : ∀ i, IsInjectiveFibration (withSlices B Q i).hom)
    (hPS : ∀ i, IsNUpleSegal (n := n + 1) (withSlices B Q i).left)
    (hσ : IsDwyerKanEquivalence (enrichedNerveMap (underlyingCounit (n := n)
      (FamilyOver (slices (B := B) fun x => x))) ≫ sliceNerveMap B fun x => x))
    (hc : ∀ i j, IsCompleteNFoldSegal
      ((underlyingSegal n).obj (mapsAlongLevels (withSlices B Q i) (withSlices B Q j))))
    (hc' : ∀ i j, IsCondensationComplete
      ((underlyingSegal n).obj (mapsAlongLevels (withSlices B Q i) (withSlices B Q j))))
    (hext : ∀ (Y : NUpleSimplicialSpace.{u} (n + 1))
      (c : enrichedNerve (n := n) (Underlying (n := n) (FamilyOver (withSlices B Q))) ⟶ Y)
      (g : B ⟶ Y), IsCompletion c → IsInjectivelyFibrant Y →
      SSet.π₀.mk (coherentNat.ofNatTrans ((enrichedNerveMap (underlyingCounit (n := n)
            (FamilyOver (slices (B := B) fun x => x))) ≫ sliceNerveMap B fun x => x) ≫ g)) =
          SSet.π₀.mk (coherentNat.ofNatTrans (enrichedNerveMap (underlyingFunctor
            (reindexFunctor (n := n) (withSlices B Q) Sum.inl)) ≫ c)) →
      ∀ (φ : modelMonad i₀ ⟶ B) (hφ : Mono φ), ∃ ψ : R₀ ⟶ Y,
        SSet.π₀.mk (coherentNat.ofNatTrans (modelMonadι i₀ ≫ ψ)) =
            SSet.π₀.mk (coherentNat.ofNatTrans (φ ≫ g)) ∧
          ∀ t, SSet.π₀.mk (objMap ψ t) = SSet.π₀.mk (objMap c
            (enrichedNerveObj (C := Underlying (n := n) (FamilyOver (withSlices B Q)))
              (Sum.inr (⟨φ, hφ⟩, t))))) :
    ∃ (B' : NUpleSimplicialSpace.{u} (n + 1)) (g : B ⟶ B'), IsCompleteNFoldSegal B' ∧
      IsInjectivelyFibrant B' ∧ IsLocallyCondensationComplete B' ∧ IsFullyFaithful g ∧
      CondensatesExhaust g ∧ ∀ φ : modelMonad i₀ ⟶ B, Mono φ →
        SplitsIn i₀ (coherentNat.ofNatTrans (φ ≫ g)) := by
  obtain ⟨Y, c, g, hcY, fY, lY, hg, e⟩ := exists_completion_withSlices hB fB hP hPS hσ hc hc'
  have hY := hcY.2.1
  have kY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hY.2.1 K.unop
  refine ⟨Y, g, hY, fY, lY, hg, fun z => ?_, fun φ hφ => ?_⟩
  · obtain ⟨p, hp⟩ := hcY.2.2.1 z
    obtain ⟨i, rfl⟩ := exists_enrichedNerveObj_eq p
    have hz := (isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hp
    rcases (i : B.Obj ⊕ MonadLabel i₀ B) with x | ⟨⟨φ, hφ⟩, t⟩
    · refine ⟨x, condenses_of_π₀_mk_eq hY.1 kY (Eq.trans ?_ hz)⟩
      have h := (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)).symm.trans
        ((π₀_mk_evalAt_congr (enrichedNerveObj
          (C := Underlying (n := n) (FamilyOver (slices (B := B) fun x => x))) x) e).trans
            (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)))
      refine Eq.trans ?_ (h.trans ?_)
      · change _ = SSet.π₀.mk (objMap g (objMap (sliceNerveMap B fun x => x)
          (objMap (enrichedNerveMap _) _)))
        exact congrArg (fun t => SSet.π₀.mk (objMap g t)) (Eq.symm
          ((congrArg (objMap (sliceNerveMap B fun x => x)) (objMap_enrichedNerveMap _ _)).trans
            (objMap_sliceNerveMap (B := B) (fun x => x) x)))
      · exact congrArg (fun t => SSet.π₀.mk (objMap c t)) (objMap_enrichedNerveMap _ _)
    · obtain ⟨ψ, hψ, hψt⟩ := hext Y c g hcY fY e φ hφ
      obtain ⟨m, hm⟩ : ∃ m : (modelMonad i₀).Obj,
          objMap (modelMonadι i₀) m = objMap i₀ (condensationPresentationX (n + 1)) :=
        ⟨⟨objMap i₀ (condensationPresentationX (n + 1)), fun v => by
          rw [hom_zeroIndex_ext v (𝟙 _), op_id, R₀.map_id]
          exact mem_componentsSubcomplex_zero.2 rfl⟩, rfl⟩
      have h := (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)).symm.trans
        ((π₀_mk_evalAt_congr m hψ).trans
          (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)))
      refine ⟨objMap φ m, condenses_congr hY.1 kY (x := objMap ψ (objMap i₀ _)) ?_
        ((hψt t).trans hz) (condenses_map ψ (condenses_X_of_isFreeOn hi₀ t))⟩
      rw [← hm]
      exact h
  · obtain ⟨ψ, hψ, -⟩ := hext Y c g hcY fY e φ hφ
    exact ⟨coherentNat.ofNatTrans ψ, by rw [coherentNat.precomp_ofNatTrans, hψ]⟩

end HigherFusion.Condensation
