import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.DualsInvariance
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrowModel
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.TwoShape
import Canon.TangleGeneral.Targets.Proofs.Adjunction
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# A fusion category is an algebra object, from extensions in two dimensions

Suppose that in an injectively fibrant complete 2-fold Segal space every 1-morphism with adjoints
is the left adjoint of a coherent walking adjunction. In the model of `Fus` the regular module of
a fusion category is a 1-morphism out of the unit and has adjoints, as `Fus` has duals. Forgetting
the third direction of the model turns the walking adjunctions in it into those of a 2-fold space,
so the fusion category is an algebra object among the endomorphisms of the unit.

## Main results

* `HigherFusion.exists_coherentMap_leftAdjoint`
* `HigherFusion.exists_isFusionAlgebra_leftAdjoint`
* `HigherFusion.isAlgebraObjectAtUnit_of_adjunctionExtension`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- The index of the 1-morphisms, in two directions. -/
abbrev edgeIndex₂ : Fin 2 → SimplexCategory :=
  (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)

/-- Every 1-morphism with adjoints of an injectively fibrant complete 2-fold Segal space is the
left adjoint of a coherent walking adjunction. -/
def AdjunctionExtension : Prop :=
  ∀ B : Canon.MultiSimplicialSpace.{0} 2, Canon.IsInjectivelyFibrant B →
    IsCompleteNFoldSegal (n := 2) B →
    ∀ f : ((NUpleSimplicialSpace.cells 1 (N := 2) B _⦋1⦌) _⦋0⦌) _⦋0⦌,
      HasAdjointCells (NUpleSimplicialSpace.cells 1 (N := 2) B) f →
      ∃ a : CoherentMap (n := 2) adjunctionShape₂ B,
        SSet.π₀.mk ((coherentNat.evalAt (G := B) (op edgeIndex₂)
            (FreeAdjunctionCell.leftAdjoint :
              adjunctionCells₂.obj (op edgeIndex₂))).app (op ⦋0⦌) a) =
          SSet.π₀.mk f

/-- The values of a coherent map follow the structure maps up to paths. -/
theorem π₀_mk_evalAt_map {n : ℕ} {F G : NUpleSimplicialSpace.{0} n}
    (kG : ∀ K, SSet.KanComplex (G.obj K)) (φ : coherentNat F G _⦋0⦌)
    {d d' : (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d') (x : F.obj d _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt d' ((F.map g).app (op ⦋0⦌) x)).app (op ⦋0⦌) φ) =
      SSet.mapπ₀ (G.map g) (SSet.π₀.mk ((coherentNat.evalAt d x).app (op ⦋0⦌) φ)) := by
  let G' : NUpleSimplicialSpace.{0} n := Canon.InjectiveReplacement.obj G
  let w : G ⟶ G' := Canon.InjectiveReplacement.unit G
  have fG : Canon.IsInjectivelyFibrant G' := Canon.InjectiveReplacement.isInjectivelyFibrant kG
  have hw : ∀ K, IsWeakEquivalence (w.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G K)
  obtain ⟨α, hα⟩ := Condensation.exists_ofNatTrans_eq fG
    (SSet.π₀.mk ((coherentNat.postcomp F w).app (op ⦋0⦌) φ))
  have key : ∀ (e : (Fin n → SimplexCategory)ᵒᵖ) (y : F.obj e _⦋0⦌),
      SSet.mapπ₀ (w.app e) (SSet.π₀.mk ((coherentNat.evalAt e y).app (op ⦋0⦌) φ)) =
        SSet.π₀.mk ((α.app e).app (op ⦋0⦌) y) := fun e y => by
    have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := G') e y)) hα
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans] at h
    rw [SSet.mapπ₀_mk, h]
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) φ)
      (coherentNat.postcomp_evalAt w e y)).symm
  refine (hw d').bijective_mapπ₀.1 ?_
  rw [key, ← SSet.mapπ₀_comp_apply, w.naturality, SSet.mapπ₀_comp_apply, key, SSet.mapπ₀_mk]
  exact congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) x)) (α.naturality g)

/-- The cell of a transpose at an index has the value of the map at the appended index. -/
theorem transpose_evalAt {X : NUpleSimplicialSpace.{0} 3} (a : CoherentMap adjunctionShape X)
    (d : (Fin 2 → SimplexCategory)ᵒᵖ) (x : adjunctionShape₂.obj d _⦋0⦌) :
    (coherentNat.evalAt (G := (truncation 2 1).obj X) d x).app (op ⦋0⦌)
        ((TangleGeneral.transpose (CobordismLow.Slices.initAppendAdjunction 2).op
          adjunctionShape₂ X).app (op ⦋0⦌) a) =
      (coherentNat.evalAt (F := adjunctionShape) (G := X) ((appendZeroFunctor 2 1).op.obj d)
        ((Functor.whiskerRight (CobordismLow.Slices.initAppendAdjunction 2).op.unit
          adjunctionShape₂).app d |>.app (op ⦋0⦌) x)).app (op ⦋0⦌) a := by
  have h := coherentNat.precomp_evalAt (G := (appendZeroFunctor 2 1).op ⋙ X)
    (Functor.whiskerRight (CobordismLow.Slices.initAppendAdjunction 2).op.unit adjunctionShape₂)
    d x
  refine (congrArg (fun t => t.app (op ⦋0⦌) ((coherentNat.reindex (appendZeroFunctor 2 1).op
    ((initFunctor 2).op ⋙ adjunctionShape₂) X).app (op ⦋0⦌) a)) h).trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) a)
    (coherentNat.reindex_evalAt (appendZeroFunctor 2 1).op
      ((initFunctor 2).op ⋙ adjunctionShape₂) X d _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The index of 1-morphisms in two directions with a zero appended is that in three. -/
def appendEdgeIso : (appendZeroFunctor 2 1).obj edgeIndex₂ ⟶ arrowIndex 2 :=
  fun i => match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋0⦌
    | 2 => 𝟙 ⦋0⦌

/-- Appending zero and forgetting it again moves nothing. -/
theorem counit_app_edge (j : Fin 2) :
    (CobordismLow.Slices.initAppendAdjunction 2).counit.app edgeIndex₂ j =
      eqToHom (congrFun (Functor.congr_obj (appendZeroFunctor_comp_initFunctor 2) edgeIndex₂) j) :=
  (congrFun (eqToHom_app (appendZeroFunctor_comp_initFunctor 2) edgeIndex₂) j).trans
    (Functor.eqToHom_proj _ _)

/-- The left adjoint is the same cell at the appended index. -/
theorem map_appendEdgeIso_leftAdjoint :
    (adjunctionShape.map appendEdgeIso.op).app (op ⦋0⦌)
        (FreeAdjunctionCell.leftAdjoint :
          (adjunctionShape.obj (op (arrowIndex 2))) _⦋0⦌) =
      ((Functor.whiskerRight (CobordismLow.Slices.initAppendAdjunction 2).op.unit
          adjunctionShape₂).app (op edgeIndex₂)).app (op ⦋0⦌)
        (FreeAdjunctionCell.leftAdjoint : adjunctionCells₂.obj (op edgeIndex₂)) := by
  change FreeAdjunctionCell.restrict (appendEdgeIso 0) (appendEdgeIso 1)
      FreeAdjunctionCell.leftAdjoint =
    FreeAdjunctionCell.restrict
      ((CobordismLow.Slices.initAppendAdjunction 2).counit.app edgeIndex₂ 0)
      ((CobordismLow.Slices.initAppendAdjunction 2).counit.app edgeIndex₂ 1)
      FreeAdjunctionCell.leftAdjoint
  rw [counit_app_edge, counit_app_edge]
  rfl

/-- Once left adjoints of 2-fold spaces extend to coherent walking adjunctions, every 1-morphism
of a complete 3-fold Segal space in which 1-morphisms have adjoints is the left adjoint of one. -/
theorem exists_coherentMap_leftAdjoint (h : AdjunctionExtension) {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) (hX₁ : AdmitsAdjoints 1 X)
    (a₀ : (X.obj (op (arrowIndex 2))) _⦋0⦌) :
    ∃ a : CoherentMap adjunctionShape X,
      SSet.π₀.mk ((coherentNat.evalAt (G := X) (op (arrowIndex 2))
        (FreeAdjunctionCell.leftAdjoint :
          (adjunctionShape.obj (op (arrowIndex 2))) _⦋0⦌)).app (op ⦋0⦌) a) =
        SSet.π₀.mk a₀ := by
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  let Y : NUpleSimplicialSpace.{0} 2 := (truncation 2 1).obj X
  have hY : IsCompleteNFoldSegal Y :=
    ⟨TangleGeneral.isNFoldSegal_truncation hX.1, fun _ => hX.2.1 _,
      fun i => TangleGeneral.satisfiesCSS_truncation (hX.2.2 i.castSucc)⟩
  have kY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hY.2.1 K.unop
  have hY₁ : AdmitsAdjointCells (Y.cells 1) :=
    CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by decide)
        (hY.2.2 (1 : Fin 2)) (op ⦋1⦌))
      (TangleGeneral.admitsAdjoints_truncation (by decide) hX₁)
  -- a fibrant 2-fold space
  let B : NUpleSimplicialSpace.{0} 2 := Canon.InjectiveReplacement.obj Y
  let w : Y ⟶ B := Canon.InjectiveReplacement.unit Y
  have fB : Canon.IsInjectivelyFibrant B := Canon.InjectiveReplacement.isInjectivelyFibrant kY
  have hw : ∀ K, IsWeakEquivalence (w.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y K)
  have hB : IsCompleteNFoldSegal B :=
    (isCompleteNFoldSegal_iff_of_levelwise w kY fB.kanComplex_obj hw).1 hY
  let f : (Y.obj (op edgeIndex₂)) _⦋0⦌ := ((X.map appendEdgeIso.op).app (op ⦋0⦌) a₀ :)
  obtain ⟨b, hb⟩ := h B fB hB ((w.app (op edgeIndex₂)).app (op ⦋0⦌) f)
    ((hY₁ f).map (Bridge.cellsMap 1 w))
  obtain ⟨c, hc⟩ := (Bridge.isWeakEquivalence_postcomp adjunctionShape₂ hw kY
    fB.kanComplex_obj).bijective_mapπ₀.2 (SSet.π₀.mk b)
  obtain ⟨b₀, rfl⟩ := c.mk_surjective
  have hb₀ : SSet.π₀.mk ((coherentNat.evalAt (G := Y) (op edgeIndex₂)
      (FreeAdjunctionCell.leftAdjoint : adjunctionCells₂.obj (op edgeIndex₂))).app
        (op ⦋0⦌) b₀) = SSet.π₀.mk f := by
    refine (hw (op edgeIndex₂)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine Eq.trans ?_ hb
    refine (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) b₀)
      (coherentNat.postcomp_evalAt w _ _)).symm).trans ?_
    have h' := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := B) (op edgeIndex₂)
      (FreeAdjunctionCell.leftAdjoint : adjunctionCells₂.obj (op edgeIndex₂)))) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    exact h'
  obtain ⟨d, hd⟩ := (TangleGeneral.isWeakEquivalence_transpose
    (CobordismLow.Slices.initAppendAdjunction 2).op adjunctionShape₂ X).bijective_mapπ₀.2
      (SSet.π₀.mk b₀)
  obtain ⟨a, rfl⟩ := d.mk_surjective
  rw [SSet.mapπ₀_mk] at hd
  -- the values of the adjunction in three directions
  let la : (adjunctionShape.obj (op (arrowIndex 2))) _⦋0⦌ :=
    FreeAdjunctionCell.leftAdjoint
  refine ⟨a, ?_⟩
  have : IsIso appendEdgeIso := (isIso_pi_iff _).2 fun i => by
    fin_cases i <;> exact IsIso.id _
  refine (isWeakEquivalence_of_isIso (X.map appendEdgeIso.op)).bijective_mapπ₀.1 ?_
  refine (π₀_mk_evalAt_map kX a appendEdgeIso.op la).symm.trans ?_
  refine Eq.trans ?_ (hb₀.trans (SSet.mapπ₀_mk _ _).symm)
  refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
    (coherentNat.evalAt (G := Y) (op edgeIndex₂) (F := adjunctionShape₂) _)) hd).trans
      (SSet.mapπ₀_mk _ _)))
  exact congrArg SSet.π₀.mk ((congrArg (fun x =>
    (coherentNat.evalAt (F := adjunctionShape) (G := X) _ x).app (op ⦋0⦌) a)
      map_appendEdgeIso_leftAdjoint).trans (transpose_evalAt a _ _).symm)

/-- An arrow of the model of `Fus` labelled by the regular module of a fusion category is the
left adjoint of a coherent adjunction whose monad is that fusion category as an algebra. -/
theorem exists_isFusionAlgebra_leftAdjoint (h : AdjunctionExtension) (E : FusEmbedding C)
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {a₀ : ((E.model.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌}
    (ha : SSet.π₀.mk ((((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app (op (arrowIndex 2))).app
      (op ⦋0⦌) a₀) = SSet.π₀.mk (labelPoint E.pres (regularFromVect Φ))) :
    ∃ a : CoherentMap adjunctionShape (E.model.obj (1 : ℕ)),
      SSet.π₀.mk ((coherentNat.evalAt (G := E.model.obj (1 : ℕ)) (op (arrowIndex 2))
        (FreeAdjunctionCell.leftAdjoint :
          (adjunctionShape.obj (op (arrowIndex 2))) _⦋0⦌)).app (op ⦋0⦌) a) = SSet.π₀.mk a₀ ∧
      E.IsFusionAlgebra Φ ((coherentNat.postcomp monadShape ((E.incl ≫ E.partι).app (1 : ℕ))).app
        (op ⦋0⦌) ((coherentNat.precomp monadToAdjunction _).app (op ⦋0⦌) a)) := by
  obtain ⟨e, a₁, hs, ha₁, -⟩ := exists_regularArrow_model E hΦ
  let X : NUpleSimplicialSpace.{0} 3 := E.model.obj (1 : ℕ)
  have hM := E.model_complete
  have hX : IsCompleteNFoldSegal X := hM.2 (1 : ℕ)
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  -- the label determines the arrow up to a path
  have h₁ : SSet.π₀.mk a₀ = SSet.π₀.mk a₁ := by
    have : SSet.KanComplex ((E.tc.obj (1 : ℕ)).obj (op (arrowIndex 2))) :=
      (E.pres.monoidal.2 (1 : ℕ)).2.1 _
    refine (E.toFus_weakEquivalence (1 : ℕ) _).bijective_mapπ₀.1 ?_
    refine CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion
      (isComponentInclusion_fusGamma (P := E.pres) (1 : ℕ) (op (arrowIndex 2))) ?_
    exact ha.trans ha₁.symm
  obtain ⟨hF, hFd⟩ := (isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1
    (isFullyDualizableCategory_fusGamma E.pres)
  have hX₁ : AdmitsAdjoints 1 X :=
    (hasDuals_of_weakEquivalence (by decide) E.toFus hM hF E.toFus_weakEquivalence hFd).2 1
      (by decide) (by decide)
  obtain ⟨a, hla⟩ := exists_coherentMap_leftAdjoint h hX hX₁ a₀
  let la : (adjunctionShape.obj (op (arrowIndex 2))) _⦋0⦌ :=
    FreeAdjunctionCell.leftAdjoint
  refine ⟨a, hla, hΦ, a, ?_, ⟨regularFromVect Φ, isRegularModule_regularFromVect Φ, ?_⟩, rfl⟩
  · refine ⟨hM.1, e, ?_⟩
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).2 (hs.symm.trans ?_)
    refine Eq.trans ?_ (π₀_mk_evalAt_map kX a (sourceHom 2).op la).symm
    exact ((congrArg (SSet.mapπ₀ _) (hla.trans h₁)).trans (SSet.mapπ₀_mk _ _)).symm
  · refine isEquivalentObj_arrows_of_π₀_mk_eq E.pres.monoidal ?_
    refine Eq.trans ?_ ha
    exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hla).trans (SSet.mapπ₀_mk _ _))

/-- **A fusion category is an algebra object among the endomorphisms of the unit**, once left
adjoints of 2-fold spaces extend to coherent walking adjunctions. -/
theorem isAlgebraObjectAtUnit_of_adjunctionExtension (h : AdjunctionExtension)
    (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    E.IsAlgebraObjectAtUnit Φ := by
  obtain ⟨-, a₀, -, ha, -⟩ := exists_regularArrow_model E hΦ
  obtain ⟨a, -, hα⟩ := exists_isFusionAlgebra_leftAdjoint h E hΦ ha
  exact ⟨hΦ, _, hα⟩

end HigherFusion
