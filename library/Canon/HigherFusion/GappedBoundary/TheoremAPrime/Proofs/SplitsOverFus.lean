/-
Idempotents split over `Fus` in a cocomplete target when monads agree with regular ones.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FibrantPart
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AdjointArrows
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ColimitClause
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LeftAdjointZero
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.SharedMonadSplitting
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.RegularValue
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.SimplicialColimit

/-!
# Splitting over `Fus` from agreement of monads

An arrow into a unit out of an object whose product with its dual lies in `Fus` has a left
adjoint. If the monad of this adjunction is that of the adjunction at an arrow with regular value,
whenever the left adjoint is nonzero, then in a fusion tensor cocomplete target the classes of
retracts of the identity of the arrow split.

* `HigherFusion.FusEmbedding.splitsOverFus_of_agreement`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open BraidedDualizability.Reading FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

namespace SplitColimits

open AdjunctionCells (one two)

/-- The left arrow of a strict adjunction with the component of edges of an arrow differs from it
by invertible classes at the ends. -/
theorem exists_iso_leftArrow {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    (a : adjunctionShape ⟶ X) {u z x y : X.Obj} (hu : objMap a one = u) (hz : objMap a two = z)
    (g : (X.homSpace x y).Obj)
    (h : SSet.π₀.mk ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint) =
      SSet.π₀.mk (objMap (homSpaceArrow X x y) g)) :
    ∃ (i : hoCat.mk u ≅ hoCat.mk x) (j : hoCat.mk y ≅ hoCat.mk z),
      hoCat.homMk (leftArrow a hu hz) = i.hom ≫ hoCat.homMk g ≫ j.hom := by
  have e : objMap (homSpaceArrow X u z) (leftArrow a hu hz) =
      (a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint := by
    refine (homCell_arrowAt _ _).trans ?_
    exact congrArg ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌))
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide) :
        AdjunctionCells.segCell 0 1 (by decide) = FreeAdjunctionCell.leftAdjoint)
  exact exists_iso_of_arrowClass_eq hX _ _ ((arrowClass_homMk hX g).trans
    (h.symm.trans ((congrArg SSet.π₀.mk e).symm.trans (arrowClass_homMk hX _).symm)))

/-- Splitting passes back along a square whose far side is an equivalence on arrows. -/
theorem splitsAt_of_square {A B A' B' : NUpleSimplicialSpace.{0} 3} (ι : A ⟶ B) (p : A ⟶ A')
    (p' : B ⟶ B') (ι' : A' ⟶ B') (sq : p ≫ ι' = ι ≫ p') {z d : A.Obj}
    [(hoCat.map (homSpaceMap p' (objMap ι z) (objMap ι d))).IsEquivalence] {x : hoCat (A.homSpace z d)}
    (φ : x ⟶ x) (h : SplitsAt ((hoCat.map (homSpaceMap ι' (objMap p z) (objMap p d))).map
      ((hoCat.map (homSpaceMap p z d)).map φ))) :
    SplitsAt ((hoCat.map (homSpaceMap ι z d)).map φ) := by
  have key : ∀ g : A ⟶ B', g = ι ≫ p' → SplitsAt ((hoCat.map (homSpaceMap g z d)).map φ) →
      SplitsAt ((hoCat.map (homSpaceMap (ι ≫ p') z d)).map φ) := by
    rintro g rfl hg
    exact hg
  have of_eq : ∀ {𝒞 𝒟 : Type} [Category.{0} 𝒞] [Category.{0} 𝒟] {F G : 𝒞 ⥤ 𝒟}, F = G →
      ∀ {x : 𝒞} {φ : x ⟶ x}, SplitsAt (F.map φ) → SplitsAt (G.map φ) := by
    intro 𝒞 𝒟 _ _ F G e x φ hF
    subst e
    exact hF
  refine SplitsAt.of_map (hoCat.map (homSpaceMap p' (objMap ι z) (objMap ι d))) ?_
  refine of_eq ((congrArg hoCat.map (homSpaceMap_comp ι p' z d)).trans (hoCat.map_comp _ _))
    (key _ sq (of_eq ((congrArg hoCat.map (homSpaceMap_comp p ι' z d)).trans
      (hoCat.map_comp _ _)).symm h))

end SplitColimits

namespace FusEmbedding

open AdjunctionCells (one two)
open SplitColimits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Units of the part lie in the image of the model. -/
theorem exists_iso_incl_of_isUnitObj {a : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
    (e : (E.model.obj (0 : ℕ)).Obj) :
    Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ))
      (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)) ≅ hoCat.mk a) := by
  have hP := E.part_complete.2 (1 : ℕ)
  refine hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hP _ _).2 ?_)
  exact (congrArg SSet.π₀.mk (congrArg (fun t => objMap t e)
    (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))).trans
    (BarResolution.π₀_eq_unitHom_of_isUnitObj hP ha (objMap (E.incl.app (0 : ℕ)) e)).symm

/-- The image of a unit of the part is a unit. -/
theorem isUnitObj_partι {a : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a) :
    IsUnitObj C (objMap (E.partι.app (1 : ℕ)) a) := by
  obtain ⟨-, e, he⟩ := ha
  refine ⟨E.isPart.1.1, objMap (E.partι.app (0 : ℕ)) e, ?_⟩
  have h := IsEquivalentObj.map (E.partι.app (1 : ℕ)) he
  have hn : objMap (E.partι.app (1 : ℕ)) (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e) =
      objMap (C.map (SegalGamma.unitHom (1 : ℕ))) (objMap (E.partι.app (0 : ℕ)) e) :=
    congrArg (fun t => objMap t e) (E.partι.naturality (SegalGamma.unitHom (1 : ℕ)))
  rwa [hn] at h

/-- **Idempotents split over `Fus`** in a fusion tensor cocomplete target, if the monad of the
adjunction at every nonzero arrow out of a unit into such an object is that of an adjunction at an
arrow with regular value. -/
theorem splitsOverFus_of_agreement (hco : E.IsFusionTensorCocomplete)
    (hagree : ∀ (z z' d : (E.part.obj (1 : ℕ)).Obj) (e : (E.model.obj (1 : ℕ)).Obj),
      IsUnitObj E.part d →
      ∀ (_ : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk z) (hoCat.mk z')),
      (letI := tensorCategory E.part_complete;
        Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk z ⊗ hoCat.mk z')) →
      ∀ f : ((E.part.obj (1 : ℕ)).homSpace d z).Obj,
        ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace d z).idHom f))) →
      ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (a p : (E.part.obj (1 : ℕ)).Obj)
        (r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj)
        (aL aP : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ))),
        IsFusionCat Ψ ∧ IsUnitObj E.part a ∧
        E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)) ∧
        SSet.π₀.mk ((aL.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint) =
          SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            (objMap (homSpaceArrow _ d z) f)) ∧
        SSet.π₀.mk ((aP.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint) =
          SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            (objMap (homSpaceArrow _ a p) r)) ∧
        monadToAdjunction ≫ aL = monadToAdjunction ≫ aP ∧
        ∃ α, E.IsFusionAlgebra Ψ α ∧
          SSet.π₀.mk (coherentNat.ofNatTrans
            (monadToAdjunction ≫ aP ≫ Canon.InjectiveReplacement.map (E.partι.app (1 : ℕ)))) =
            SSet.π₀.mk ((coherentNat.postcomp monadShape (toFibrantModel (C.obj (1 : ℕ)))).app
              (op ⦋0⦌) α)) :
    E.SplitsOverFus := by
  intro z z' d e hd hzz he l φ hφ _
  have hP := E.part_complete.2 (1 : ℕ)
  have hC := E.isPart.1.2 (1 : ℕ)
  have hQ := isCompleteNFoldSegal_fibrantModel hP
  have hZ := isCompleteNFoldSegal_fibrantModel hC
  have hB := isInjectivelyFibrant_fibrantModel hC
  let ι := E.partι.app (1 : ℕ)
  let ι' := Canon.InjectiveReplacement.map ι
  let q := toFibrantModel (E.part.obj (1 : ℕ))
  obtain ⟨f, ⟨adj⟩⟩ := exists_leftAdjoint_arrow hP
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2) l
  suffices hs : SplitsAt ((hoCat.map (homSpaceMap ι z d)).map φ) by
    obtain ⟨⟨k⟩, π, j, h⟩ := hs
    exact ⟨k, π, j, h⟩
  by_cases hf : Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace d z).idHom f)))
  · rw [eq_id_of_subsingleton_leftAdjoint hP adj hφ, CategoryTheory.Functor.map_id]
    exact ⟨_, 𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _⟩
  obtain ⟨Ψ, a, p, r, aL, aP, hΨ, ha, hr, hLf, hPr, hμ, α, hα, hαP⟩ :=
    hagree z z' d e hd hzz he f hf
  have hq := isWeakEquivalence_toFibrantModel (C.obj (1 : ℕ))
  have := isEquivalence_map_homSpaceMap hC hZ (toFibrantModel (C.obj (1 : ℕ))) hq
    (objMap ι z) (objMap ι d)
  refine splitsAt_of_square ι q (toFibrantModel (C.obj (1 : ℕ))) ι'
    (Canon.InjectiveReplacement.unit_map ι) φ ?_
  have onArrow : ∀ {x y : (E.part.obj (1 : ℕ)).Obj} (g : ((E.part.obj (1 : ℕ)).homSpace x y).Obj),
      objMap (homSpaceArrow _ (objMap q x) (objMap q y)) (objMap (homSpaceMap q x y) g) =
        (q.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) (objMap (homSpaceArrow _ x y) g) := fun g =>
    congrArg (fun t => objMap t g) (homSpaceMap_comp_homSpaceArrow q _ _)
  have huP : objMap aP one = objMap aL one := (objMap_one_eq hμ).symm
  obtain ⟨i, j, hij⟩ := exists_iso_leftArrow hQ aL (u := objMap aL one) (z := objMap aL two)
    rfl rfl (objMap (homSpaceMap q d z) f) (hLf.trans (congrArg SSet.π₀.mk (onArrow f)).symm)
  have hR : hoCat.homMk (rightArrow aL (u := objMap aL one) (z := objMap aL two) rfl rfl) =
      j.symm.hom ≫ hoCat.homMk (objMap (homSpaceMap q z d) l) ≫ i.symm.hom := by
    have h : IsAdjointPair (n := 1) hQ (hoCat.homMk (objMap (homSpaceMap q d z) f))
        (hoCat.homMk (objMap (homSpaceMap q z d) l)) :=
      isAdjointPair_congr (hoCat.map_map_homMk q f).symm (hoCat.map_map_homMk q l).symm
        (isAdjointPair_map hP hQ q ⟨f, l, rfl, rfl, ⟨adj⟩⟩)
    have h' := h.conj i j.symm
    rw [Iso.symm_inv, ← hij] at h'
    exact (isAdjointPair_arrows hQ aL rfl rfl).unique h'
  obtain ⟨i₁, j₁, -⟩ := exists_iso_leftArrow hQ aP (u := objMap aL one) (z := objMap aP two)
    huP rfl (objMap (homSpaceMap q a p) r) (hPr.trans (congrArg SSet.π₀.mk (onArrow r)).symm)
  obtain ⟨x, -, hx⟩ := E.isObjValue_of_isArrowValue (regularFromVect Ψ) _ hr
  obtain ⟨ix⟩ := E.nonempty_iso_incl_of_isEquivalentObj hx
  obtain ⟨e₀, -⟩ := exists_regularArrow_model E hΨ
  obtain ⟨iy⟩ := E.exists_iso_incl_of_isUnitObj ha e₀
  have hsplit : SplitsRetractsAt (fun _ => True) (rightArrow aP huP rfl) :=
    E.fibrantPart.splitsRetractsAt_part (x := x)
      (y := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e₀)
      (isEquivalentObj_of_hoCat_iso hQ ((hoCat.map q).mapIso ix ≪≫ j₁))
      (isEquivalentObj_of_hoCat_iso hQ ((hoCat.map q).mapIso iy ≪≫ i₁.symm)) _
  have huu : SSet.π₀.mk (objMap (toFibrantModel (C.obj (1 : ℕ))) (objMap ι a)) =
      SSet.π₀.mk (objMap ι' (objMap aL one)) :=
    (congrArg SSet.π₀.mk
      (Canon.InjectiveReplacement.map_unit_apply ι (op (zeroIndex 3)) a).symm).trans
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hZ _ _).1
          (isEquivalentObj_of_hoCat_iso hZ ((hoCat.map ι').mapIso i₁.symm)))
  exact splitsAt_map_of_conj hQ hZ ι' j.symm i.symm hR
    (fun ψ hψ => splitsAt_map_of_shared_monad ι' hQ hZ hB aL aP hμ rfl rfl rfl huP hsplit
      (fun GR hGm _ hGt h => exists_colimit_arrowsLift hC
        (fun _ _ _ _ _ => exists_isColimitOf_of_isBarDiagram hco hΨ) hα (aP ≫ ι') hαP.symm
        (congrArg (objMap ι') huP) (E.isUnitObj_partι ha) huu GR hGm hGt h) ψ hψ)
    _ (keepsIdRetracts_map _ _ φ hφ)

end FusEmbedding

end HigherFusion

end
