import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedModule
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# The product of a pair in the fibrant model

The fold of a symmetric monoidal space is, up to homotopy, a strict map from the square of the
fibrant model to the model, read along the Segal pair. A strict module paired by it with an arrow
out of the unit has the monad of the module.

## Main definitions

* `HigherFusion.segalPairToModels`: the Segal pair in the fibrant models.

## Main results

* `HigherFusion.exists_pairProduct`: the strict product.
* `HigherFusion.π₀_mk_lift_comp_pairProduct`: its value on the components of a coherent pair.
* `HigherFusion.π₀_mk_lift_const_pairProduct`: a unit object is neutral.
* `HigherFusion.π₀_mk_monad_pairProduct`: pairing with an arrow out of the unit keeps the monad.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismProgram TensorCat HigherFusion.BarResolution

noncomputable section

namespace HigherFusion

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The Segal pair, read in the fibrant models. -/
def segalPairToModels (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    D.obj (2 : ℕ) ⟶ fibrantModel (D.obj (1 : ℕ)) ⊗ fibrantModel (D.obj (1 : ℕ)) :=
  lift (D.map (SegalGamma.segalMorphism 2 0)) (D.map (SegalGamma.segalMorphism 2 1)) ≫
    (toFibrantModel _ ⊗ₘ toFibrantModel _)

variable (hD : IsSymmetricMonoidalComplete D)
include hD

/-- **The fold as a strict product** of the fibrant model. -/
theorem exists_pairProduct :
    ∃ G : fibrantModel (D.obj (1 : ℕ)) ⊗ fibrantModel (D.obj (1 : ℕ)) ⟶
        fibrantModel (D.obj (1 : ℕ)),
      SSet.π₀.mk (coherentNat.ofNatTrans (segalPairToModels D ≫ G)) =
        SSet.π₀.mk (coherentNat.ofNatTrans
          (D.map foldMorphism ≫ toFibrantModel (D.obj (1 : ℕ)))) := by
  have h₁ := hD.2 (1 : ℕ)
  have fX := isInjectivelyFibrant_fibrantModel h₁
  have hW : ∀ K, IsWeakEquivalence ((segalPairToModels D).app K) := fun K =>
    ((isPairSpan_segal hD).weak K).comp (isWeakEquivalence_tensorHom
      (isWeakEquivalence_toFibrantModel _ K) (isWeakEquivalence_toFibrantModel _ K))
  obtain ⟨c, hc⟩ := (HigherFusion.coherentNat.isWeakEquivalence_precomp (segalPairToModels D) hW
    fX.kanComplex_obj).bijective_mapπ₀.2
      (SSet.π₀.mk (coherentNat.ofNatTrans (D.map foldMorphism ≫ toFibrantModel (D.obj (1 : ℕ)))))
  obtain ⟨G, rfl⟩ := Condensation.exists_ofNatTrans_eq fX c
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hc
  exact ⟨G, hc⟩

variable {G : fibrantModel (D.obj (1 : ℕ)) ⊗ fibrantModel (D.obj (1 : ℕ)) ⟶
    fibrantModel (D.obj (1 : ℕ))}
  (hG : SSet.π₀.mk (coherentNat.ofNatTrans (segalPairToModels D ≫ G)) =
    SSet.π₀.mk (coherentNat.ofNatTrans (D.map foldMorphism ≫ toFibrantModel (D.obj (1 : ℕ)))))
include hG

/-- **The product of the components of a pair is the fold.** -/
theorem π₀_mk_lift_comp_pairProduct {S : NUpleSimplicialSpace.{0} 3}
    (R : CoherentMap S (D.obj (2 : ℕ))) {a b : S ⟶ fibrantModel (D.obj (1 : ℕ))}
    (ha : SSet.π₀.mk (coherentNat.ofNatTrans a) = SSet.π₀.mk ((coherentNat.postcomp S
      (D.map (SegalGamma.segalMorphism 2 0) ≫ toFibrantModel _)).app (op ⦋0⦌) R))
    (hb : SSet.π₀.mk (coherentNat.ofNatTrans b) = SSet.π₀.mk ((coherentNat.postcomp S
      (D.map (SegalGamma.segalMorphism 2 1) ≫ toFibrantModel _)).app (op ⦋0⦌) R)) :
    SSet.π₀.mk (coherentNat.ofNatTrans (lift a b ≫ G)) = SSet.π₀.mk ((coherentNat.postcomp S
      (D.map foldMorphism ≫ toFibrantModel (D.obj (1 : ℕ)))).app (op ⦋0⦌) R) := by
  have fX := isInjectivelyFibrant_fibrantModel (hD.2 (1 : ℕ))
  have h₂ := hD.2 (2 : ℕ)
  obtain ⟨R', hR'⟩ := exists_π₀_mk_ofNatTrans_eq h₂ R
  have fXX := Canon.isInjectivelyFibrant_tensor fX fX
  let i := toFibrantModel (D.obj (2 : ℕ))
  have hi : Canon.IsLevelwiseWeakEquivalence i :=
    Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _
  obtain ⟨W, hW⟩ := fXX i inferInstance hi (segalPairToModels D)
  obtain ⟨F, hF⟩ := fX i inferInstance hi (D.map foldMorphism ≫ toFibrantModel _)
  -- a map out of the pairs, at a strict representative
  have read : ∀ {T : NUpleSimplicialSpace.{0} 3} (γ' : fibrantModel (D.obj (2 : ℕ)) ⟶ T),
      SSet.π₀.mk (coherentNat.ofNatTrans (R' ≫ γ')) =
        SSet.π₀.mk ((coherentNat.postcomp S (i ≫ γ')).app (op ⦋0⦌) R) := fun γ' => by
    have h := congrArg (SSet.mapπ₀ (coherentNat.postcomp S γ')) hR'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans, ← NatTrans.comp_app_apply,
      ← coherentNat.postcomp_comp] at h
    exact h
  have hWF : SSet.π₀.mk (coherentNat.ofNatTrans (W ≫ G)) =
      SSet.π₀.mk (coherentNat.ofNatTrans F) := by
    refine (HigherFusion.coherentNat.isWeakEquivalence_precomp i
      (isWeakEquivalence_toFibrantModel _) fX.kanComplex_obj).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
      coherentNat.precomp_ofNatTrans, ← Category.assoc, hW, hF]
    exact hG
  have hab : SSet.π₀.mk (coherentNat.ofNatTrans (lift a b)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (R' ≫ W)) := by
    refine π₀_mk_ofNatTrans_eq_of_components fX fX ?_ ?_
    · rw [lift_fst, Category.assoc, read, ← Category.assoc, hW]
      simpa [segalPairToModels] using ha
    · rw [lift_snd, Category.assoc, read, ← Category.assoc, hW]
      simpa [segalPairToModels] using hb
  have h := congrArg (SSet.mapπ₀ (coherentNat.postcomp S G)) hab
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
    coherentNat.postcomp_ofNatTrans, Category.assoc] at h
  have h' := congrArg (SSet.mapπ₀ (coherentNat.precomp R' _)) hWF
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans] at h'
  exact h.trans (h'.trans (by rw [read, hF]))

/-- **A unit object is neutral** for the product: a map paired with a constant one at a unit
multiplies to itself. -/
theorem π₀_mk_lift_const_pairProduct {S : NUpleSimplicialSpace.{0} 3}
    (a b : S ⟶ fibrantModel (D.obj (1 : ℕ))) {u : (D.obj (1 : ℕ)).Obj} (hu : IsUnitObj D u)
    (hb : SSet.π₀.mk (coherentNat.ofNatTrans b) =
      SSet.π₀.mk (constDiagram S _ (objMap (toFibrantModel (D.obj (1 : ℕ))) u))) :
    SSet.π₀.mk (coherentNat.ofNatTrans (lift a b ≫ G)) =
      SSet.π₀.mk (coherentNat.ofNatTrans a) := by
  have h₁ := hD.2 (1 : ℕ)
  let w := toFibrantModel (D.obj (1 : ℕ))
  obtain ⟨c, hc⟩ := (Bridge.isWeakEquivalence_postcomp S
    (isWeakEquivalence_toFibrantModel (D.obj (1 : ℕ))) (fun K => h₁.2.1 K.unop)
      (isInjectivelyFibrant_fibrantModel h₁).kanComplex_obj).bijective_mapπ₀.2
        (SSet.π₀.mk (coherentNat.ofNatTrans a))
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  let R := (coherentNat.postcomp S (D.map inclFirst)).app (op ⦋0⦌) x
  have compose : ∀ {i : SegalGamma} {Z : NUpleSimplicialSpace.{0} 3}
      (g : @Quiver.Hom SegalGamma _ (2 : ℕ) i)
      (γ : D.obj i ⟶ Z),
      (coherentNat.postcomp S (D.map g ≫ γ)).app (op ⦋0⦌) R =
        (coherentNat.postcomp S γ).app (op ⦋0⦌)
          ((coherentNat.postcomp S (D.map (inclFirst ≫ g))).app (op ⦋0⦌) x) := fun g γ => by
    rw [D.map_comp, coherentNat.postcomp_comp, coherentNat.postcomp_comp]
    rfl
  have e₀ : inclFirst ≫ SegalGamma.segalMorphism 2 0 = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have e₁ : inclFirst ≫ SegalGamma.segalMorphism 2 1 = toZeroHom ≫ SegalGamma.unitHom (1 : ℕ) :=
    SegalGamma.hom_ext (by decide)
  have ef : inclFirst ≫ foldMorphism = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have hid : (coherentNat.postcomp S (D.map (@CategoryStruct.id SegalGamma _ (1 : ℕ)))).app
      (op ⦋0⦌) x = x := by
    rw [D.map_id, coherentNat.postcomp_id]
    rfl
  refine (π₀_mk_lift_comp_pairProduct hD hG R (a := a) (b := b) ?_ ?_).trans ?_
  · rw [compose, e₀, hid]
    exact hc.symm
  · rw [compose, e₁]
    refine hb.trans ?_
    obtain ⟨e, -⟩ := hu.2
    rw [← postcomp_constDiagram w u]
    refine ((SSet.mapπ₀_mk _ _).symm.trans
      (congrArg (SSet.mapπ₀ (coherentNat.postcomp S w)) ?_)).trans (SSet.mapπ₀_mk _ _)
    refine (π₀_constDiagram_congr (π₀_eq_unitHom_of_isUnitObj h₁ hu e)).trans ?_
    rw [← postcomp_constDiagram, D.map_comp, coherentNat.postcomp_comp]
    exact ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ (coherentNat.postcomp S
      (D.map (SegalGamma.unitHom (1 : ℕ))))) (π₀_obj_zero_eq hD.1 _ _ _))).trans
        (SSet.mapπ₀_mk _ _)
  · rw [compose, ef, hid]
    exact hc

/-- **Pairing with an arrow out of the unit keeps the monad.** -/
theorem π₀_mk_monad_pairProduct (μ κ : rightModuleShape ⟶ fibrantModel (D.obj (1 : ℕ)))
    (v : ((D.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌)
    (hv : IsUnitObj D ((sourceMap (D.obj (1 : ℕ))).app (op ⦋0⦌) v))
    (hκ : SSet.π₀.mk (coherentNat.ofNatTrans κ) =
      SSet.π₀.mk (coherentNat.ofNatTrans (collapseModule v ≫ toFibrantModel (D.obj (1 : ℕ))))) :
    SSet.π₀.mk (coherentNat.ofNatTrans (monadToRightModule ≫ lift μ κ ≫ G)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (monadToRightModule ≫ μ)) := by
  have h₁ := hD.2 (1 : ℕ)
  obtain ⟨c, hc⟩ := (Bridge.isWeakEquivalence_postcomp rightModuleShape
    (isWeakEquivalence_toFibrantModel (D.obj (1 : ℕ))) (fun K => h₁.2.1 K.unop)
      (isInjectivelyFibrant_fibrantModel h₁).kanComplex_obj).bijective_mapπ₀.2
        (SSet.π₀.mk (coherentNat.ofNatTrans μ))
  obtain ⟨a, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨R, h₀, hsnd, hR⟩ := exists_pairedModule hD a v hv
  -- the components of the pair in the model
  have side : ∀ (i : Fin 2) (b : CoherentMap rightModuleShape (D.obj (1 : ℕ))),
      SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
        (D.map (SegalGamma.segalMorphism 2 i))).app (op ⦋0⦌) R) = SSet.π₀.mk b →
      SSet.π₀.mk ((coherentNat.postcomp rightModuleShape (D.map (SegalGamma.segalMorphism 2 i) ≫
          toFibrantModel _)).app (op ⦋0⦌) R) =
        SSet.π₀.mk ((coherentNat.postcomp rightModuleShape (toFibrantModel _)).app (op ⦋0⦌) b) :=
    fun i b hb => by
    rw [coherentNat.postcomp_comp]
    exact congrArg (SSet.mapπ₀ (coherentNat.postcomp rightModuleShape (toFibrantModel _))) hb
  have hab := π₀_mk_lift_comp_pairProduct hD hG R (a := μ) (b := κ)
    (hc.symm.trans (side 0 a h₀).symm)
    (hκ.trans (((side 1 _ hsnd).trans (congrArg SSet.π₀.mk
      (coherentNat.postcomp_ofNatTrans _ _))).symm))
  let w := toFibrantModel (D.obj (1 : ℕ))
  let r := (coherentNat.postcomp rightModuleShape (D.map foldMorphism)).app (op ⦋0⦌) R
  have hr : SSet.π₀.mk ((coherentNat.postcomp rightModuleShape (D.map foldMorphism ≫ w)).app
      (op ⦋0⦌) R) = SSet.π₀.mk ((coherentNat.postcomp rightModuleShape w).app (op ⦋0⦌) r) :=
    congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) R)) (coherentNat.postcomp_comp _ _ _)
  refine (π₀_mk_precomp_eq monadToRightModule r (hab.trans hr)).trans ?_
  refine Eq.trans ?_ (π₀_mk_precomp_eq monadToRightModule a hc.symm).symm
  refine (SSet.mapπ₀_mk (coherentNat.postcomp monadShape w) _).symm.trans ?_
  exact (congrArg (SSet.mapπ₀ (coherentNat.postcomp monadShape w)) hR).trans (SSet.mapπ₀_mk _ _)

end HigherFusion
