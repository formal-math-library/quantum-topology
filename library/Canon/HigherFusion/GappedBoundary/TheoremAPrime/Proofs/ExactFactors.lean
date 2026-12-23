/-
Exact factors of boundary values over modular circle values.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CornerAssembly
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CorneredUnit
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.IdempotentEnds
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RegularFactorSection
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SplitRetractClass
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.UnitCornerExistence
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitGenerates
import Canon.HigherFusion.GappedBoundary.TheoremA.Proofs.CentreInput
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.EndOfRegular
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.FusPairs
import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# Exact factors of boundary values

A boundary value over a modular circle value has a section and, the product of its target with a
dual lying in `Fus`, a unit corner there. With a supply of regular factors of the images of its
endomorphisms it has an exact factor of regular value.

* `HigherFusion.FusEmbedding.exists_exactFactor_of_regularFactors`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram TensorCat
open BraidedDualizability.Reading FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An arrow whose endomorphisms are a fusion category has non-zero endomorphisms. -/
theorem not_subsingleton_end_of_isEndCategory {a b : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) (hf : E.IsEndCategory Φ.carrier f) :
    ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f))) := fun h => by
  obtain ⟨o, φ, hφ⟩ := E.exists_isScalar 0
  exact E.not_isNullCell_idHom hΦ hf hφ (IsNullCell.of_subsingleton E.part_complete (φ := φ)
    (o := o) (Iso.refl _) (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))

-- The implicit arguments of the general lemmas at `n := 0` are slow to unify with `3`.
set_option maxHeartbeats 1600000 in
/-- **Exact factors of boundary values with regular value**, from regular factors of fully
faithful multiplicative images of their endomorphisms. -/
theorem exists_exactFactor_of_regularFactors {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {s : (C.obj (1 : ℕ)).Obj} {Ξ : FinTensorCat.{0, 0, 1} ℂ}
    (hs : IsTensorObj C
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s)
    (hv : E.IsObjValue Ξ s) {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (hcv : E.IsCircleValue F B)
    (hmod : ∃ (_ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B), IsModular ℂ θ)
    {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (ha : IsUnitObj E.part a)
    (hb : E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (hΦ : IsFusionCat Φ) (hEnd : E.IsEndCategory Φ.carrier f)
    (hregular : ∀ {u x : (E.part.obj (1 : ℕ)).Obj} (_ : IsUnitObj E.part u)
    (m : (E.model.obj (1 : ℕ)).Obj) {f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj}
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (_ : IsFusionCat Φ) (_ : E.IsEndCategory Φ.carrier f)
    {W : ((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).Obj}
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace u x).homSpace f f) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W))
    [G.Full] [G.Faithful]
    (_ : ∀ t t', hoCat.homMk (G.obj ((compFunctor
        (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u x) f f f).obj
          (t, t'))).as =
      hoCat.homMk (G.obj t).as ≫ hoCat.homMk (G.obj t').as)
    (_ : hoCat.homMk (G.obj (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u x).idHom f))).as =
      𝟙 _),
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
      (r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj)
      (π : ((E.part.obj (1 : ℕ)).homSpace p (objMap (E.incl.app (1 : ℕ)) m)).Obj)
      (φ : CategoryStruct.comp
        ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u p).obj (hoCat.mk r))
        ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) p _).obj (hoCat.mk π)) ≅
        (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u _).obj (hoCat.mk W))
      (H : hoCat (((E.part.obj (1 : ℕ)).homSpace u p).homSpace r r) ⥤
        hoCat (((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W)),
      IsFusionCat Ψ ∧ E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) ∧ H.Full ∧ H.Faithful ∧
      ReadsWhiskering (n := 0) (E.part_complete.2 (1 : ℕ)) φ H ∧
      (∀ t, ∃ y, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as) ∧
      (∀ y, ∃ t, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as)) :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
      (r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj), IsFusionCat Ψ ∧
        E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)) ∧
        IsExactFactor (n := 0) (E.part_complete.2 (1 : ℕ)) f r := by
  obtain ⟨_, θ, hθ⟩ := hmod
  have := hθ.1.1
  have hB : HasTrivialMugerCenter B :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hθ.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).mp hθ).2
  have := simple_unit_drinfeldCenter_of_isCentreOf (E.isCentreOf_endCategory hcv hB ha hb hΦ hEnd)
  have hnz := E.not_subsingleton_end_of_isEndCategory hΦ hEnd
  obtain ⟨g, adjf, -, -, hsec⟩ :=
    E.exists_hasSection hΦ hEnd (hcv.isLoopCategory hb)
  have hd : HasDuals E.part :=
    ((isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1 E.isPart.2.1.2).2
  obtain ⟨b', ⟨hbb⟩⟩ := exists_exactPairing_left E.part_complete hd b
  obtain ⟨m, hm⟩ := E.exists_obj_iso_tensor_of_isObjLift hs hv hb hbb
  obtain ⟨k, hk⟩ := E.exists_hasUnitCorner ha hbb m hm f hnz
  have h₁ := admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2
  have h₂ := admitsAdjointCells_homSpace E.isPart.2.1.2
  obtain ⟨p, r, ⟨Ψ, hΨ, hr⟩, h⟩ := exists_exactFactor_of_factors (n := 0)
    (E.part_complete.2 (1 : ℕ)) adjf hsec h₁ h₂
    (fun K => E.isIdempotentComplete_hoCat_end hbb m hm K)
    (fun _ _ _ h => E.comp_eq_id_symm_hom ha h)
    (fun h => E.eq_of_forall_unit_whiskerRight ha h) hk
    (fun h => E.exists_split_idRetractClass ha m h)
    (fun p r => ∃ Ψ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Ψ ∧
      E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)))
    (fun W G hG hG' hmul hone => by
      dsimp only [Nat.reduceAdd] at W G hG hG' hmul hone ⊢
      obtain ⟨Ψ, p, r, π, φ, H, hΨ, hr, hF, hF', hH, hi, hi'⟩ :=
        hregular ha m hΦ hEnd G hmul hone
      exact ⟨p, r, π, φ, H, ⟨Ψ, hΨ, hr⟩, hF, hF', hH, hi, hi'⟩)
    (fun p r hP K hK hKm hK₁ => by
      dsimp only [Nat.reduceAdd] at p r K hK hKm hK₁ ⊢
      obtain ⟨Ψ, hΨ, hr⟩ := hP
      exact E.exists_hasSection_of_classes hΦ hEnd hΨ hr K hKm hK₁)
    fun p r π π' adjπ hu W φ H hF hF' hH => E.exists_exact_unit ha adjπ hu φ H hH
  exact ⟨Ψ, p, r, hΨ, hr, h⟩

end HigherFusion.FusEmbedding

end
