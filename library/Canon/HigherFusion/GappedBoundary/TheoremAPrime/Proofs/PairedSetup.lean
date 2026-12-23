/-
Strict adjunctions at a nonzero arrow and at its dual, with a unital product pairing them.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingPair
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairProduct
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictAdjunction
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.UnitClassSummand
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.UnitalPairProduct
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ArrowPaths
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.DualArrow
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.SplitsOverFus

/-!
# The paired adjunctions of a nonzero arrow

A nonzero 1-morphism out of a unit into an object gives one into its dual. Both are the left
adjoints of strict adjunctions in the fibrant model, and the product of the targets of these, for
a strict product that is unital at the source of the second, is the product of the object with its
dual.

* `HigherFusion.subsingleton_end_idHom_congr`: being zero is a property of the component of edges.
* `HigherFusion.targetObject_lift_collapseModule`: the target of a paired module.
* `HigherFusion.FusEmbedding.exists_pairedSetup`: the adjunctions and the product.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismProgram TensorCat HigherFusion.BarResolution
open TensorCat.TCPresentation (homSpaceArrow)
open HigherFusion.AdjunctionCells (one two)
open HigherFusion.SplitColimits (exists_iso_leftArrow leftArrow)

noncomputable section

namespace HigherFusion

/-- An equivalence keeps whether an object has only one endomorphism. -/
theorem subsingleton_end_map_iff {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    [F.IsEquivalence] (c : A) : Subsingleton (End (F.obj c)) ↔ Subsingleton (End c) :=
  ⟨fun h => ⟨fun s t => F.map_injective (@Subsingleton.elim _ h (F.map s) (F.map t))⟩,
    fun h => @Function.Surjective.subsingleton (c ⟶ c) _ _ h F.map_surjective⟩

variable {X : NUpleSimplicialSpace.{0} 3}

/-- **Whether a 1-morphism is zero depends only on its component of edges.** -/
theorem subsingleton_end_idHom_congr (hX : IsCompleteNFoldSegal X) {x y x' y' : X.Obj}
    {f : (X.homSpace x y).Obj} {f' : (X.homSpace x' y').Obj}
    (h : SSet.π₀.mk (X := (X.curry _⦋1⦌).core) (objMap (homSpaceArrow X x y) f) =
      SSet.π₀.mk (objMap (homSpaceArrow X x' y') f')) :
    Subsingleton (End (hoCat.mk ((X.homSpace x y).idHom f))) ↔
      Subsingleton (End (hoCat.mk ((X.homSpace x' y').idHom f'))) := by
  obtain ⟨γ, δ, hγ, hδ, hγ', hδ', w, hw, hw'⟩ :=
    exists_arrowPath hX (K := zeroIndex 2) f f' h
  have hP := FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX
  have hW := isCompleteNFoldSegal_homSpace hP γ δ
  have key : ∀ (i : Fin 2) {a b : X.Obj} (ha : objMap (pathUple.ev X i) γ = a)
      (hb : objMap (pathUple.ev X i) δ = b) {g : (X.homSpace a b).Obj}
      (_ : objMap (homSpaceMapOfEq (pathUple.ev X i) ha hb) w = g),
      Subsingleton (End (hoCat.mk ((X.homSpace a b).idHom g))) ↔
        Subsingleton (End (hoCat.mk (((pathUple X).homSpace γ δ).idHom w))) := by
    intro i a b ha hb g hg
    let F := hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X i) ha hb) hg hg)
    have : F.IsEquivalence := FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq hW
      (isCompleteNFoldSegal_homSpace hX a b)
      (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev hX i ha hb) _ _
    have e : F.obj (hoCat.mk (((pathUple X).homSpace γ δ).idHom w)) =
        hoCat.mk ((X.homSpace a b).idHom g) :=
      congrArg hoCat.mk
        (objMap_homSpaceMapOfEq_idHom (homSpaceMapOfEq (pathUple.ev X i) ha hb) hg)
    rw [← e]
    exact subsingleton_end_map_iff F _
  exact (key 0 hγ hδ hw).trans (key 1 hγ' hδ' hw').symm

/-- Any two objects are the two entries of a point over `⟨2⟩`, up to paths. -/
theorem exists_entries {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidal A)
    (x y : (A.obj (1 : ℕ)).Obj) :
    ∃ p : (A.obj (2 : ℕ)).Obj,
      SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) = SSet.π₀.mk x ∧
        SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) = SSet.π₀.mk y := by
  let F : Fin 2 → SSet.{0} := fun _ => (A.obj (1 : ℕ)).obj (op (zeroIndex 3))
  let xy : Fin 2 → (A.obj (1 : ℕ)).Obj := ![x, y]
  obtain ⟨c, hc⟩ := (hA.2 2 (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (Limits.Pi.lift fun i => SSet.yonedaEquiv.symm (xy i) :
      Δ[0] ⟶ ∏ᶜ F)))
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  have key (i : Fin 2) :
      SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism 2 i)) p) = SSet.π₀.mk (xy i) := by
    have h := congrArg (SSet.mapπ₀ (Limits.Pi.π F i)) hc
    rwa [← SSet.mapπ₀_comp_apply, Limits.Pi.lift_π, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
      ← SSet.yonedaEquiv_comp, Limits.Pi.lift_π, Equiv.apply_symm_apply] at h
  exact ⟨p, key 0, key 1⟩

/-- **The target of a module paired with an arrow** is the product of the two targets. -/
theorem targetObject_lift_collapseModule (a b : adjunctionShape ⟶ X) (G : X ⊗ X ⟶ X) :
    targetObject (by simp) (lift (rightModuleIncl ≫ moduleToAdjunction ≫ a)
        (collapseModule ((b.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
          FreeAdjunctionCell.leftAdjoint)) ≫ G) =
      pairValue G (objMap a two) (objMap b two) := by
  refine (lift_collapseModule_app _ G _ _).trans (congrArg₂ (pairValue G) ?_ ?_)
  · refine congrArg ((a.app (op (zeroIndex 3))).app (op ⦋0⦌)) ?_
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality _) (op ⦋0⦌)) _).symm.trans
      (congrArg ((b.app (op (zeroIndex 3))).app (op ⦋0⦌)) ?_)
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An arrow of the part is the left adjoint of a strict adjunction with ends equivalent to its
ends, and zero exactly when the arrow is. -/
theorem exists_adjunction_arrow {u z : (E.part.obj (1 : ℕ)).Obj}
    (g : ((E.part.obj (1 : ℕ)).homSpace u z).Obj) :
    ∃ a : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)),
      SSet.π₀.mk ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
        FreeAdjunctionCell.leftAdjoint) =
          SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app
            (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            (objMap (homSpaceArrow _ u z) g)) ∧
        SSet.π₀.mk (objMap a one) = SSet.π₀.mk (objMap (toFibrantModel _) u) ∧
        SSet.π₀.mk (objMap a two) = SSet.π₀.mk (objMap (toFibrantModel _) z) ∧
        (Subsingleton (End (hoCat.mk (((fibrantModel (E.part.obj (1 : ℕ))).homSpace _ _).idHom
            (leftArrow a (u := objMap a one) (z := objMap a two) rfl rfl)))) →
          Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u z).idHom g)))) := by
  have hP := E.part_complete.2 (1 : ℕ)
  have hQ := isCompleteNFoldSegal_fibrantModel hP
  let q := toFibrantModel (E.part.obj (1 : ℕ))
  obtain ⟨a, ha⟩ := E.exists_strictAdjunction_part
    ((q.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) (objMap (homSpaceArrow _ u z) g))
  have harr : objMap (homSpaceArrow _ (objMap q u) (objMap q z)) (objMap (homSpaceMap q u z) g) =
      (q.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) (objMap (homSpaceArrow _ u z) g) :=
    congrArg (fun t => objMap t g) (homSpaceMap_comp_homSpaceArrow q _ _)
  have h := ha.trans (congrArg SSet.π₀.mk harr).symm
  obtain ⟨i, j, -⟩ := exists_iso_leftArrow hQ a (u := objMap a one) (z := objMap a two) rfl rfl
    (objMap (homSpaceMap q u z) g) h
  refine ⟨a, ha, (isEquivalentObj_iff_of_isCompleteNFoldSegal hQ _ _).1
      (isEquivalentObj_of_hoCat_iso hQ i),
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hQ _ _).1
      (isEquivalentObj_of_hoCat_iso hQ j.symm), fun hs => ?_⟩
  have hcell : objMap (homSpaceArrow _ _ _)
      (leftArrow a (u := objMap a one) (z := objMap a two) rfl rfl) =
      (a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint := by
    refine (SplitColimits.homCell_arrowAt _ _).trans ?_
    exact congrArg ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌))
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide) :
        AdjunctionCells.segCell 0 1 (by decide) = FreeAdjunctionCell.leftAdjoint)
  rw [subsingleton_end_idHom_congr hQ ((congrArg SSet.π₀.mk hcell).trans h)] at hs
  have := isEquivalence_map_homSpaceMap₂ hP hQ q (isWeakEquivalence_toFibrantModel _) u z g g
  refine (subsingleton_end_map_iff (hoCat.map (homSpaceMap (homSpaceMap q u z) g g)) _).1 ?_
  have e : (hoCat.map (homSpaceMap (homSpaceMap q u z) g g)).obj
      (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u z).idHom g)) =
      hoCat.mk (((fibrantModel (E.part.obj (1 : ℕ))).homSpace _ _).idHom
        (objMap (homSpaceMap q u z) g)) :=
    congrArg hoCat.mk (objMap_homSpaceMap_idHom (homSpaceMap q u z) g)
  rw [e]
  exact hs

/-- **The paired setup**: strict adjunctions at a nonzero arrow out of a unit and at a nonzero
arrow into the dual of its target, and a product unital at the source of the second, such that the
first module paired with the second arrow has target the product of the object with its dual. -/
theorem exists_pairedSetup
    {z z' d : (E.part.obj (1 : ℕ)).Obj} {e : (E.model.obj (1 : ℕ)).Obj}
    (hd : IsUnitObj E.part d)
    (hzz : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk z) (hoCat.mk z'))
    (he : letI := tensorCategory E.part_complete
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk z ⊗ hoCat.mk z'))
    (f : ((E.part.obj (1 : ℕ)).homSpace d z).Obj)
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace d z).idHom f)))) :
    ∃ (G : fibrantModel (E.part.obj (1 : ℕ)) ⊗ fibrantModel (E.part.obj (1 : ℕ)) ⟶
        fibrantModel (E.part.obj (1 : ℕ)))
      (aL av : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ))),
      SSet.π₀.mk ((aL.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
        FreeAdjunctionCell.leftAdjoint) =
          SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app
            (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            (objMap (homSpaceArrow _ d z) f)) ∧
        IsUnitObj (fibrantGamma E.part) (m := (1 : ℕ)) (objMap aL one) ∧
        IsUnitObj (fibrantGamma E.part) (m := (1 : ℕ)) (objMap av one) ∧
        ¬ Subsingleton (End (hoCat.mk (((fibrantModel (E.part.obj (1 : ℕ))).homSpace _ _).idHom
          (leftArrow aL (u := objMap aL one) (z := objMap aL two) rfl rfl)))) ∧
        ¬ Subsingleton (End (hoCat.mk (((fibrantModel (E.part.obj (1 : ℕ))).homSpace _ _).idHom
          (leftArrow av (u := objMap av one) (z := objMap av two) rfl rfl)))) ∧
        lift (𝟙 _) (toPointShape _ ≫
          pointMap (fibrantModel (E.part.obj (1 : ℕ))) (objMap av one)) ≫ G = 𝟙 _ ∧
        Nonempty (hoCat.mk (objMap (E.fibrantPart.incl.app (1 : ℕ)) e) ≅
          hoCat.mk (targetObject (by simp) (lift (rightModuleIncl ≫ moduleToAdjunction ≫ aL)
            (collapseModule ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
              FreeAdjunctionCell.leftAdjoint)) ≫ G))) := by
  have hD := E.part_complete
  have hP := hD.2 (1 : ℕ)
  have hQ := isCompleteNFoldSegal_fibrantModel hP
  let q := toFibrantModel (E.part.obj (1 : ℕ))
  obtain ⟨u, z₂, v, hu, ⟨iz⟩, hv⟩ := E.exists_nonzero_arrow_dual hzz hd f hf
  obtain ⟨aL, hL, hL₁, hL₂, hLz⟩ := E.exists_adjunction_arrow f
  obtain ⟨av, -, hv₁, hv₂, hvz⟩ := E.exists_adjunction_arrow v
  obtain ⟨G, hG, hfold⟩ := exists_unitalPairProduct hD hu hv₁
  have unit : ∀ {a : (fibrantModel (E.part.obj (1 : ℕ))).Obj} {a₀ : (E.part.obj (1 : ℕ)).Obj},
      IsUnitObj E.part a₀ → SSet.π₀.mk a = SSet.π₀.mk (objMap q a₀) →
      IsUnitObj (fibrantGamma E.part) (m := (1 : ℕ)) a := fun {a a₀} h₀ h =>
    E.isUnitObj_fibrantGamma h₀ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hQ _ _).2 h.symm)
  refine ⟨G, aL, av, hL, unit hd hL₁, unit hu hv₁, fun h => hf (hLz h), fun h => hv (hvz h), hG,
    ?_⟩
  rw [targetObject_lift_collapseModule]
  obtain ⟨p, hpz, hpz₂⟩ := exists_entries hD.1 z z₂
  obtain ⟨it⟩ := nonempty_iso_tensor_of_isTensorObj hD
    (x := z) (y := z₂) (z := objMap (E.part.map foldMorphism) p)
    ⟨p, (isEquivalentObj_iff_of_isCompleteNFoldSegal hP _ _).2 hpz,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal hP _ _).2 hpz₂, IsEquivalentObj.refl _ _⟩
  have hval : SSet.π₀.mk (pairValue G (objMap aL two) (objMap av two)) =
      SSet.π₀.mk (objMap q (objMap (E.part.map foldMorphism) p)) := by
    have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := fibrantModel (E.part.obj (1 : ℕ)))
      (op (zeroIndex 3)) p)) hfold
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine Eq.trans ?_ (((congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _).symm).trans
      h).trans (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)))
    refine Bridge.π₀_mk_app_eq (G.app (op (zeroIndex 3))) ?_
    exact (π₀_mk_prod_eq
      (hL₂.trans (Bridge.π₀_mk_app_eq (q.app (op (zeroIndex 3))) hpz.symm))
      (hv₂.trans (Bridge.π₀_mk_app_eq (q.app (op (zeroIndex 3))) hpz₂.symm)))
  obtain ⟨iv⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hQ _ _).2 hval.symm)
  obtain ⟨ie⟩ := he
  let _ := tensorCategory hD
  exact ⟨(hoCat.map q).mapIso (ie ≪≫ tensorIso (Iso.refl _) iz.symm ≪≫ it) ≪≫ iv⟩

end FusEmbedding

end HigherFusion

end
