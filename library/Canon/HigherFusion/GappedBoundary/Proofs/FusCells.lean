import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusLabels
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main

/-!
# The objects and 1-morphisms of `Fus`

A fusion category is a finite tensor category with duals that is semisimple and nonzero. In every
presentation of the 3-category of finite tensor categories the objects of `Fus` are the fusion
categories, and its 1-morphisms are the semisimple bimodule categories between them. Under an
embedding of `Fus` in a 3-category the same categories and bimodule categories have an image.

## Main results

* `HigherFusion.isFusionCat_iff_isSemisimple`: fusion categories, as in the source.
* `HigherFusion.exists_fusGamma_obj_iff`, `HigherFusion.exists_fusGamma_arrow_iff`: the objects and
  the 1-morphisms of `Fus`.
* `HigherFusion.FusEmbedding.exists_isObjValue_iff`,
  `HigherFusion.FusEmbedding.exists_isArrowValue_iff`: what has an image under an embedding.
* `HigherFusion.FusEmbedding.exists_forall_isObjValue_iff`: the image is unique up to equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace TensorCat CobordismProgram FusionFieldTheory.Dualizable

open TensorCat.TCPresentation (homSpaceArrow)

universe w u

noncomputable section

namespace HigherFusion

/-- **A fusion category is a finite tensor category with duals that is semisimple** and nonzero. -/
theorem isFusionCat_iff_isSemisimple {k : Type w} [Field k] {Φ : FinTensorCat.{w, w, u} k} :
    IsFusionCat Φ ↔ IsSemisimple Φ.carrier ∧ ¬ IsZero (𝟙_ Φ.carrier) :=
  ⟨fun h => ⟨h.1.toIsSemisimple, h.2⟩, fun ⟨_, h⟩ => ⟨Φ.isMultifusion_of_isSemisimple, h⟩⟩

/-- A regular module of a fusion category is nonzero. -/
theorem IsRegularModule.exists_not_isZero {k : Type w} [Field k] {Φ : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k (FinTensorCat.vect k) Φ} (h : IsRegularModule M) (hΦ : IsFusionCat Φ) :
    ∃ m : M.carrier, ¬ IsZero m := by
  obtain ⟨e, _, _, -⟩ := h
  exact ⟨e.inv.obj (𝟙_ Φ.carrier), fun hz => hΦ.2 <|
    (e.map_isZero hz).of_iso (e.asEquivalence.counitIso.app (𝟙_ Φ.carrier)).symm⟩

section Presentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- **The objects of `Fus` are the fusion categories.** -/
theorem exists_fusGamma_obj_iff (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    (∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
      objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj Φ) ↔ IsFusionCat Φ := by
  refine ⟨fun ⟨x, hx⟩ => (mem_fusLabelObjects_obj_iff P Φ).1 (hx ▸ ?_), fun hΦ => ?_⟩
  · show x.1 ∈ fusLabelObjects P.obj
    simpa using (x.2 (𝟙 _) (𝟙 _)).1 (𝟙 _)
  · have h := map_mem_subGammaLevel A _ _ (1 : ℕ) (sourceHom 2).op
      (labelPoint_mem_fusGamma P hΦ hΦ (FinBimodCat.regular Φ) hΦ.1.toIsSemisimple)
    exact ((isComponentInclusion_fusGamma P (1 : ℕ) _).mem_range_of_π₀_eq
      (π₀_mk_sourceMap_labelPoint P (FinBimodCat.regular Φ))).1 ⟨⟨_, h⟩, rfl⟩

/-- **The 1-morphisms of `Fus` are the semisimple bimodule categories** between fusion
categories. -/
theorem exists_fusGamma_arrow_iff {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) (M : FinBimodCat ℂ Φ Ψ) :
    (∃ f : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) f =
        objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M)) ↔ IsSemisimple M.carrier := by
  refine ⟨fun ⟨f, hf⟩ => (mem_fusArrows_homSpaceArrow_iff P hΦ hΨ M).1 (hf ▸ ?_),
    fun hM => ⟨⟨_, labelPoint_mem_fusGamma P hΦ hΨ M hM⟩, rfl⟩⟩
  show f.1 ∈ fusArrows P
  simpa using (f.2 (𝟙 _) (𝟙 _)).2 (𝟙 _)

end Presentation

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **The finite tensor categories with an image under an embedding of `Fus` are the fusion
categories.** -/
theorem exists_isObjValue_iff (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    (∃ x, E.IsObjValue Φ x) ↔ IsFusionCat Φ := by
  rw [← exists_fusGamma_obj_iff E.pres]
  have hι := isComponentInclusion_fusGamma E.pres (1 : ℕ) (op (zeroIndex 3))
  constructor
  · rintro ⟨-, y, hy, -⟩
    exact (hι.mem_range_of_π₀_eq
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).1 hy)).1 ⟨_, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨c, hc⟩ := (E.toFus_weakEquivalence (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.2
      (SSet.π₀.mk z)
    induction c with
    | _ y =>
      refine ⟨_, y, (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_,
        IsEquivalentObj.refl _ _⟩
      exact (congrArg (SSet.mapπ₀ (((fusGamma.ι E.pres).app (1 : ℕ)).app (op (zeroIndex 3))))
        hc).trans (congrArg SSet.π₀.mk hz)

/-- **An embedding of `Fus` takes a fusion category to one object**, up to equivalence: its images
are exactly the objects of one equivalence class. -/
theorem exists_forall_isObjValue_iff {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ x, ∀ x', E.IsObjValue Φ x' ↔ IsEquivalentObj (C.obj (1 : ℕ)) x x' := by
  have hC := isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ))
  have hT := isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete
  obtain ⟨x, y, hy, hx⟩ := (E.exists_isObjValue_iff Φ).2 hΦ
  refine ⟨x, fun x' => ⟨fun ⟨y', hy', hx'⟩ => (hC _ _).2 ?_, fun h =>
    ⟨y, hy, (hC _ _).2 (((hC _ _).1 hx).trans ((hC _ _).1 h))⟩⟩⟩
  have hyy : SSet.π₀.mk y = SSet.π₀.mk y' :=
    (E.toFus_weakEquivalence (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1
      (π₀_mk_fusGamma_obj_eq E.pres (((hT _ _).1 hy).trans ((hT _ _).1 hy').symm))
  exact ((hC _ _).1 hx).symm.trans ((congrArg (SSet.mapπ₀ (((E.incl ≫ E.partι).app (1 : ℕ)).app
    (op (zeroIndex 3)))) hyy).trans ((hC _ _).1 hx'))

/-- **The bimodule categories between fusion categories with an image under an embedding of `Fus`
are the semisimple ones.** -/
theorem exists_isArrowValue_iff {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) (M : FinBimodCat ℂ Φ Ψ) :
    (∃ f, E.IsArrowValue M f) ↔ IsSemisimple M.carrier := by
  rw [← exists_fusGamma_arrow_iff E.pres hΦ hΨ]
  have hι := isComponentInclusion_fusGamma E.pres (1 : ℕ) (op (arrowIndex 2))
  have hc := isCompleteNFoldSegal_firstArrows E.pres.complete
  constructor
  · rintro ⟨-, y, hy, -⟩
    exact (hι.mem_range_of_π₀_eq
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hy)).1 ⟨_, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨c, hc'⟩ := (E.toFus_weakEquivalence (1 : ℕ) (op (arrowIndex 2))).bijective_mapπ₀.2
      (SSet.π₀.mk z)
    induction c with
    | _ y =>
      refine ⟨_, y, (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 ?_,
        IsEquivalentObj.refl _ _⟩
      exact (congrArg (SSet.mapπ₀ (((fusGamma.ι E.pres).app (1 : ℕ)).app (op (arrowIndex 2))))
        hc').trans (congrArg SSet.π₀.mk hz)

end FusEmbedding

end HigherFusion
