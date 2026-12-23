/-
Every cocone on the round discs of a gluing pattern is read from a cocone on disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Essential
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.TameFactor
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Universal

/-!
# Cocones on the round discs of a pattern

The families of discs of the surface of a gluing pattern form path connected spaces, so the round
discs inside one round disc generate. With tame paths this makes every cocone on the round discs
one read from a cocone on disks, and the universal cocone gives factorization homology.

## Main results

* `FactorizationHomology.Bridge.exists_generating_roundDisc`
* `FactorizationHomology.Bridge.tameness_pattern`
* `FactorizationHomology.Bridge.exists_iso_cocone_pattern`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

universe w u

open DiskFunctor

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- Some round disc has every round family joined to discs inside it. -/
theorem exists_generating_roundDisc :
    ∃ e₁ : (patternModel.{u} P).system.Y 1,
      ∀ (r : ℕ) (y : (patternModel.{u} P).system.Y r), ∃ c : Canon.DiscConfiguration r 1,
        Joined ((patternModel.{u} P).system.pre c e₁) y := by
  have hint := (isDevelopingMap_planeDevelop P).manifoldInterior_eq
  let φ := DiscSystem.roundMap (ofPattern P).orientation (planeDevelop P)
  have hφ := fun r => DiscSystem.isEquivalence_roundMap P r
  have := Canon.pathConnectedSpace_discEmbeddings hint (ofPattern P).orientation 1
  obtain ⟨e⟩ := (inferInstance : PathConnectedSpace
    (Canon.DiscEmbeddings (ofPattern P).orientation 1)).nonempty
  refine ⟨((FundamentalGroupoid.map (φ.toMap 1)).objPreimage ⟨e⟩).as, fun r y => ?_⟩
  obtain ⟨c, -⟩ := exists_target_eq (fun _ : Fin r => (0 : Fin 1))
  refine ⟨c, ?_⟩
  have := Canon.pathConnectedSpace_discEmbeddings hint (ofPattern P).orientation r
  obtain ⟨q⟩ := Path.Homotopic.Quotient.mk_surjective
    ((FundamentalGroupoid.map (φ.toMap r)).preimage
      (X := ⟨(patternModel.{u} P).system.pre c
        ((FundamentalGroupoid.map (φ.toMap 1)).objPreimage ⟨e⟩).as⟩) (Y := ⟨y⟩)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)))
  exact ⟨q⟩

/-- The tame paths of a pattern satisfy what is asked of them. -/
theorem tameness_pattern :
    (patternModel.{u} P).Tameness (Surface.continuous_comp.{u} false)
      (fun _ _ _ γ => IsTamePatternPath P γ) (fun _ _ _ _ α => IsTameUnionPath α) where
  straightening := straightening_pattern P
  self := straightening_self
  faithful := faithful_patternModel_map P
  tame_map := isTamePatternPath_map P
  tame_factor {_ _ _ _} α f {_ _} w w' h := isTameUnionPath_of_postcomp_pattern P α f w w' h

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} (Surface.continuous_comp.{u} false) (Surface.IsDiskUnion false)}
  {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [Canon.BalancedBraided A.carrier] {L : F.LinearStructure k}
  {Q : PlaneProducts F unionModel.{u} A.carrier} (hQ : Q.IsUniversal L) (hl : Q.Laws)

/-- Every cocone on the round discs of a pattern is read from one on disks. -/
theorem exists_iso_cocone_pattern (E : Canon.PresentableLinearCategory.{w, w, w + 1} k)
    (σ : DiscSystem.Cocone (patternModel.{u} P).system A.carrier E.carrier k) :
    ∃ (G : F.PathCocone (GluingPattern.markedInterval.surface.{u} P) E.carrier)
      (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)),
      Nonempty (PlaneProducts.cocone (patternModel.{u} P) hQ hl G hG ≅ σ) :=
  let ⟨e₁, hgen⟩ := exists_generating_roundDisc.{u} P
  PlaneProducts.exists_iso_cocone hQ hl (tameness_pattern P) (diskShrinkSystem F _)
    unionModel_covers e₁ hgen σ

end FactorizationHomology.Bridge

end
