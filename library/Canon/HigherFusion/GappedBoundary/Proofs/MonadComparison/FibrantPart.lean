import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.DualsInvariance
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.Lemmas.HigherCat.FullyDualizablePart
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals

/-!
# The fibrant model of the part as an embedding of its own

The fibrant models of the levels of a fully dualizable part form a symmetric monoidal 3-category
with duals, which is then its own fully dualizable part, and `Fus` embeds in it. The lemmas on
`Fus` and the part hence apply to cells of the fibrant models.

## Main definitions

* `HigherFusion.fibrantGamma`, `HigherFusion.toFibrantGamma`: the levelwise fibrant models.
* `HigherFusion.FusEmbedding.fibrantPart`: the embedding in them.

## Main results

* `HigherFusion.hasDuals_of_weakEquivalence_source`: duals push along levelwise weak equivalences.
* `HigherFusion.FusEmbedding.isArrowValue_of_fibrantPart`: values read in the models are values.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open TensorCat

noncomputable section

namespace HigherFusion

/-- **Duals push along levelwise weak equivalences** of symmetric monoidal complete `n`-fold
Segal spaces. -/
theorem hasDuals_of_weakEquivalence_source {n : ℕ}
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hn : 0 < n) (τ : A ⟶ B)
    (hA : IsSymmetricMonoidalComplete A) (hB : IsSymmetricMonoidalComplete B)
    (hτ : ∀ m K, HigherCat.IsWeakEquivalence ((τ.app m).app K)) (h : HasDuals A) :
    HasDuals B := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) :=
    fun m K => (hA.2 m).2.1 K.unop
  have kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K) :=
    fun m K => (hB.2 m).2.1 K.unop
  have push : ∀ {N j : ℕ} {X Y : NUpleSimplicialSpace.{u} N} (hj : j < N) (φ : X ⟶ Y)
      (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
      (_ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) (_ : SatisfiesCSS X ⟨j, hj⟩)
      (_ : AdmitsAdjoints j X), AdmitsAdjoints j Y := fun {N j X Y} hj φ kX kY hφ hX hadj =>
    AdmitsAdjointCells.admitsAdjoints kY ((admitsAdjointCells_cells_iff j φ kX kY hφ).1
      (CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
        (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj hX (op ⦋1⦌)) hadj))
  refine ⟨push (Nat.succ_lt_succ hn) ((deloopingSpaceFunctor n).map τ) (fun K => kA _ _)
    (fun K => kB _ _) (fun K => hτ _ _)
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ
      (i := ⟨0, hn⟩) fun m => (hA.2 m).2.2 _) h.1, fun j hj hjn => ?_⟩
  exact push hjn (τ.app _) (kA _) (kB _) (hτ _) ((hA.2 _).2.2 _) (h.2 j hj hjn)

/-- The levelwise fibrant models of a functor from Segal's category. -/
abbrev fibrantGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 where
  obj m := fibrantModel (A.obj m)
  map h := Canon.InjectiveReplacement.map (A.map h)
  map_id m := by rw [A.map_id]; exact Canon.InjectiveReplacement.map_id _
  map_comp f g := by rw [A.map_comp]; exact Canon.InjectiveReplacement.map_comp _ _

/-- The map into the fibrant models. -/
def toFibrantGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : A ⟶ fibrantGamma A where
  app m := toFibrantModel (A.obj m)
  naturality _ _ h := (Canon.InjectiveReplacement.unit_map (A.map h)).symm

/-- The fibrant models are symmetric monoidal and complete. -/
theorem isSymmetricMonoidalComplete_fibrantGamma {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) : IsSymmetricMonoidalComplete (fibrantGamma A) :=
  CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise (toFibrantGamma A) hA
    (fun m => (isInjectivelyFibrant_fibrantModel (hA.2 m)).kanComplex_obj)
    fun m => isWeakEquivalence_toFibrantModel (A.obj m)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The fibrant models of the part have duals. -/
theorem isFullyDualizableCategory_fibrantGamma :
    IsFullyDualizableCategory (fibrantGamma E.part) := by
  obtain ⟨hP, hd⟩ := (isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1
    E.isPart.2.1.2
  have hX := isSymmetricMonoidalComplete_fibrantGamma hP
  exact (isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).2
    ⟨hX, hasDuals_of_weakEquivalence_source (by decide) (toFibrantGamma E.part) hP hX
      (fun m => isWeakEquivalence_toFibrantModel (E.part.obj m)) hd⟩

/-- **`Fus` in the fibrant models of the part**, which are their own fully dualizable part. -/
abbrev fibrantPart : FusEmbedding (fibrantGamma E.part) where
  part := fibrantGamma E.part
  partι := 𝟙 _
  isPart := ⟨isSymmetricMonoidalComplete_fibrantGamma E.part_complete,
    IsFullyDualizablePart.isSubcategory_id E.isFullyDualizableCategory_fibrantGamma,
      fun _ ι' _ => ⟨ι', Category.comp_id ι'⟩⟩
  tc := E.tc
  pres := E.pres
  embedding :=
    { model := E.model
      model_complete := E.model_complete
      toBase := E.toFus
      toBase_weakEquivalence := E.toFus_weakEquivalence
      incl := E.incl ≫ toFibrantGamma E.part
      fullyFaithful := fun x y => by
        have hP := E.part_complete.2 (1 : ℕ)
        have hX := (isSymmetricMonoidalComplete_fibrantGamma E.part_complete).2 (1 : ℕ)
        rw [show (E.incl ≫ toFibrantGamma E.part).app (1 : ℕ) =
          E.incl.app (1 : ℕ) ≫ toFibrantModel _ from rfl, homSpaceMap_comp]
        exact IsDwyerKanEquivalence.comp_of_isNFoldSegal (E.embedding.fullyFaithful x y)
          ((SplitColimits.isDwyerKanEquivalence_of_levels _ (fun K => hP.2.1 K.unop)
            (fun K => hX.2.1 K.unop) (isWeakEquivalence_toFibrantModel _)).2 _ _)
          (hX.1.homSpace _ _) }

/-- **Values read in the fibrant models** are values. -/
theorem isArrowValue_of_fibrantPart {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M : FinBimodCat ℂ Φ Ψ}
    {f : ((E.part.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    {f' : ((fibrantModel (E.part.obj (1 : ℕ))).curry _⦋1⦌).Obj}
    (hf : SSet.π₀.mk (objMap ((curryMap (toFibrantModel (E.part.obj (1 : ℕ)))).app (op ⦋1⦌)) f) =
      SSet.π₀.mk f')
    (h : E.fibrantPart.IsArrowValue M f') :
    E.IsArrowValue M (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) f) := by
  obtain ⟨y, hy, hyf⟩ := h
  have hP := E.part_complete.2 (1 : ℕ)
  have hX := isCompleteNFoldSegal_fibrantModel hP
  have e : SSet.π₀.mk (objMap ((curryMap (E.incl.app (1 : ℕ))).app (op ⦋1⦌)) y) =
      SSet.π₀.mk f := by
    refine ((isWeakEquivalence_toFibrantModel (E.part.obj (1 : ℕ))) _).bijective_mapπ₀.1 ?_
    exact ((SSet.mapπ₀_mk _ _).trans
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_firstArrows hX) _ _).1
        hyf).trans hf.symm)).trans (SSet.mapπ₀_mk _ _).symm
  refine ⟨y, hy, (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows (E.isPart.1.2 (1 : ℕ))) _ _).2 ?_⟩
  exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
    (((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)).app _)) e))).trans (SSet.mapπ₀_mk _ _)

end FusEmbedding

end HigherFusion
