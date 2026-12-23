/-
Tests for Turaev–Viro theories.
-/
import Canon.Bordism.Higher.PointEvaluation.Sanity
import Canon.Bordism.Higher.RelativeTheory.Sanity
import Canon.Bordism.Higher.SignedPoint.Sanity
import Canon.HigherFusion.GappedBoundary.CircleValue.Sanity
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusLabels
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory.Witnesses.FullyFaithful
import Canon.Lemmas.FurtherTheory.ImageTheory
import Canon.Lemmas.FurtherTheory.TuraevViroTheory.MoritaVect
import Canon.Lemmas.FurtherTheory.TuraevViroTheory.UnitComponent
import Canon.Lemmas.HigherCat.EquivalentObj

/-!
# Tests for Turaev–Viro theories

* The value is read at the positive point: the identity theory of the framed bordisms has the
  positive point as value and not the negative one.
* The unit theory is the theory of vector spaces, and of exactly the fusion categories that are
  Morita equivalent to them.
* The theories of a fusion category are those with one 3-dualizable object as value at the point.
  The graded vector spaces of a nontrivial finite group, twisted or not, are an example: gauge
  theory, which is not the unit theory.
* Composing a theory with values in `Fus` and value `Φ` at the point with the inclusion gives the
  Turaev–Viro theory of `Φ`. With `Fus` itself as codomain the theories of `Φ` are those with value
  `Φ` at the point.
* A theory is the Turaev–Viro theory of some category exactly when its value at the point lies in
  the image of `Fus`. The category is a fusion category, so no theory is that of the zero category,
  and in a 3-category with duals it is unique up to Morita equivalence.
* Being the theory of `Φ` passes to the theories in the same component and to the categories
  Morita equivalent to `Φ`.
* The choices are harmless: two embeddings of `Fus` that give `Φ` a common value have the same
  theories of `Φ`, and the fully dualizable part may be replaced by any other.
-/

namespace HigherFusion.TuraevViroTheoryTests

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord TensorCat

open FurtherTheory.UnitObjects (units π₀_mk_eq_of_isFullyDualizablePart)

/-- The value is read at the positive point. The theory given by a map `F` from the framed bordisms
to `C` is the Turaev–Viro theory of `Φ` exactly when `F` sends the positive point to the image of
`Φ`. Read in the same way the identity of the framed bordisms has as value the positive point, and
not the negative one. -/
theorem isTuraevViroTheory_ofNatTrans_iff_and_hasValueAtPoint_id :
    (∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
        (Φ : FinTensorCat.{0, 0, 1} ℂ) (F : PBordFrGamma 3 3 ⟶ C),
      E.IsTuraevViroTheory Φ (symmMonoidalFun.ofNatTrans F) ↔
        E.IsObjValue Φ (objMap (F.app (1 : ℕ)) (PBordFrGamma.point 3))) ∧
      HasValueAtPoint (C := PBordFrGamma 3 3) (fun a x => x = a) (PBordFrGamma.point 3)
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma 3 3))) ∧
        ¬ HasValueAtPoint (C := PBordFrGamma 3 3) (fun a x => x = a)
          (PBordFrGamma.signedPoint 3 (-1))
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma 3 3))) := by
  refine ⟨fun E Φ F => iff_of_eq (congrArg (E.IsObjValue Φ)
    (PointEvaluationSanity.evalPoint_ofNatTrans 3 F)),
    PointEvaluationSanity.evalPoint_ofNatTrans_id 3, fun h => ?_⟩
  exact SignedPointSanity.signedPoint_neg_one_ne 3
    (h.symm.trans (PointEvaluationSanity.evalPoint_ofNatTrans_id 3))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The theory of the category of vector spaces is the unit theory. -/
theorem isTuraevViroTheory_vect_unitTheory :
    E.IsTuraevViroTheory (FinTensorCat.vect ℂ) (unitTheory (PBordFrGamma 3 3) E.isPart.1) := by
  obtain ⟨x, ⟨-, e, he⟩, hl⟩ := CircleValueTests.exists_isUnitObj_isObjLift_unitTheory E
  have hC := E.isPart.1.2 (1 : ℕ)
  let t : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := toZeroHom
  let z := (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (unitTheory (PBordFrGamma 3 3) E.isPart.1)
  obtain ⟨y, hy₁, hy₂⟩ := FusTests.isObjValue_vect_unit E t z
  refine ⟨y, hy₁, isEquivalentObj_trans_of_isCompleteNFoldSegal hC hy₂ ?_⟩
  have h0 : ∀ a b : (C.obj (0 : ℕ)).Obj, SSet.π₀.mk a = SSet.π₀.mk b := fun a b => by
    refine (E.isPart.1.1.2 0 (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (SSet.yonedaEquiv.symm.injective (Limits.Pi.hom_ext _ _ fun β => β.elim0))
  have hpart := congrArg (SSet.mapπ₀ ((E.partι.app (1 : ℕ)).app (op (zeroIndex 3))))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.2.1.2.1.2 _) _ _).1 he)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hpart
  have hn := congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (E.partι.naturality (SegalGamma.unitHom (1 : ℕ))) (op (zeroIndex 3))) (op ⦋0⦌)) e)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).2 ?_
  rw [C.map_comp]
  refine ((congrArg (SSet.mapπ₀ ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
    (h0 (objMap (C.map t) z) (objMap (E.partι.app (0 : ℕ)) e))).trans
      ((SSet.mapπ₀_mk _ _).trans hn.symm)).trans (hpart.trans
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).1 hl))

/-- Theories in one component are the Turaev–Viro theories of the same categories. -/
theorem isTuraevViroTheory_of_π₀_mk_eq {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {T T' : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (e : SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) C).core) T = SSet.π₀.mk T')
    (h : E.IsTuraevViroTheory Φ T) : E.IsTuraevViroTheory Φ T' := by
  obtain ⟨y, hy₁, hy₂⟩ := h
  have hC := E.isPart.1.2 (1 : ℕ)
  exact ⟨y, hy₁, isEquivalentObj_trans_of_isCompleteNFoldSegal hC hy₂
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).2
      (congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 3 C)) e))⟩

/-- Morita equivalent categories have the same Turaev–Viro theories. -/
theorem isTuraevViroTheory_of_isEquivalentObj {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ}
    (e : IsEquivalentObj (E.tc.obj (1 : ℕ)) (E.pres.obj Φ) (E.pres.obj Ψ))
    {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (h : E.IsTuraevViroTheory Φ T) : E.IsTuraevViroTheory Ψ T := by
  obtain ⟨y, hy₁, hy₂⟩ := h
  exact ⟨y, isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete hy₁ e, hy₂⟩

/-- Objects of the model of `Fus` with equivalent images in the fully dualizable part belong to
Morita equivalent fusion categories. -/
theorem exists_composites_of_isEquivalentObj {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ}
    {y y' : (E.model.obj (1 : ℕ)).Obj}
    (hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ))
    (hy' : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y') (E.pres.obj Ψ))
    (h : IsEquivalentObj (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) y)
      (objMap (E.incl.app (1 : ℕ)) y')) :
    ∃ (M : FinBimodCat ℂ Φ Ψ) (N : FinBimodCat ℂ Ψ Φ),
      Nonempty (FinBimodCat.Composite M N (.regular Φ)) ∧
        Nonempty (FinBimodCat.Composite N M (.regular Ψ)) := by
  have ht := E.pres.complete
  exact E.pres.obj_equiv_iff.1 (isEquivalentObj_trans_of_isCompleteNFoldSegal ht
    (isEquivalentObj_symm hy) (isEquivalentObj_trans_of_isCompleteNFoldSegal ht
      (isEquivalentObj_objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
        (isEquivalentObj_of_isDwyerKanEquivalence_homSpaceMap (E.model_complete.2 _)
          (E.isPart.2.1.2.1.2 _) (E.incl.app (1 : ℕ)) E.fullyFaithful h)) hy'))

/-- The unit theory is the Turaev–Viro theory of exactly the categories that are Morita equivalent
to vector spaces. -/
theorem isTuraevViroTheory_unitTheory_iff (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    E.IsTuraevViroTheory Φ (unitTheory (PBordFrGamma 3 3) E.isPart.1) ↔
      ∃ (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ) (N : FinBimodCat ℂ Φ (FinTensorCat.vect ℂ)),
        Nonempty (FinBimodCat.Composite M N (.regular (FinTensorCat.vect ℂ))) ∧
          Nonempty (FinBimodCat.Composite N M (.regular Φ)) := by
  have hv := isTuraevViroTheory_vect_unitTheory E
  refine ⟨fun ⟨y', hy', hT'⟩ => ?_, fun h =>
    isTuraevViroTheory_of_isEquivalentObj E (E.pres.obj_equiv_iff.2 h) hv⟩
  obtain ⟨y, hy, hT⟩ := id hv
  have hC := isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ))
  let z := (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (unitTheory (PBordFrGamma 3 3) E.isPart.1)
  let t : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := toZeroHom
  have hu : z ∈ units (objMap (C.map t) z) (1 : ℕ) := by
    have h := (hC _ _).1 (FusTests.isEquivalentObj_of_isObjValue E hv
      (FusTests.isObjValue_vect_unit E t z))
    rwa [C.map_comp] at h
  exact exists_composites_of_isEquivalentObj E hy hy'
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.2.1.2.1.2 _) _ _).2
      (π₀_mk_eq_of_isFullyDualizablePart _ E.isPart
        (((hC _ _).1 hT).trans hu) (((hC _ _).1 hT').trans hu)))

/-- The Turaev–Viro theories of a fusion category are those with one 3-dualizable object of `C` as
value at the point, so by the cobordism hypothesis there is one, unique up to equivalence. -/
theorem exists_isKDualizableObject_forall_iff {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ x : (C.obj (1 : ℕ)).Obj, IsKDualizableObject 3 C x ∧
      ∀ T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj, E.IsTuraevViroTheory Φ T ↔
        IsEquivalentObj (C.obj (1 : ℕ)) x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) := by
  obtain ⟨x, hx, -⟩ := FusTests.exists_isObjValue_and_isArrowValue_regular E hΦ
  exact ⟨x, FusTests.isKDualizableObject_of_isObjValue E hx, fun T =>
    ⟨fun h => FusTests.isEquivalentObj_of_isObjValue E hx h,
      fun h => (FusTests.exists_fusionCat_of_isObjValue E hx h).1⟩⟩

/-- Gauge theory of a nontrivial finite group `G`, with any 3-cocycle as twist: the theories of the
`G`-graded vector spaces are those with one 3-dualizable object of `C` as value at the point, and
the unit theory is none of them. -/
theorem exists_forall_isTuraevViroTheory_vecG_iff {G : Type} [Group G] [Finite G] [Nontrivial G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) :
    (∃ x : (C.obj (1 : ℕ)).Obj, IsKDualizableObject 3 C x ∧
      ∀ T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj,
        E.IsTuraevViroTheory (FinTensorCat.vecG ℂ ω) T ↔
          IsEquivalentObj (C.obj (1 : ℕ)) x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) ∧
      ¬ E.IsTuraevViroTheory (FinTensorCat.vecG ℂ ω)
        (unitTheory (PBordFrGamma 3 3) E.isPart.1) := by
  refine ⟨exists_isKDualizableObject_forall_iff E (FusTests.isFusionCat_twistedVecG ω), fun h => ?_⟩
  obtain ⟨M, N, -, ⟨c⟩⟩ := (isTuraevViroTheory_unitTheory_iff E _).1 h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : Simple (𝟙_ (FinTensorCat.vecG ℂ ω).carrier) := VecG.single_simple (k := ℂ) (ω := ω) 1
  have hX : Simple (C := (FinTensorCat.vecG ℂ ω).carrier) (VecG.single ℂ ω g) :=
    VecG.single_simple (k := ℂ) (ω := ω) g
  exact hg (VecG.single_iso_iff.1 (c.nonempty_iso_unit (VecG.single ℂ ω g)))

/-- Non-example: no theory is the Turaev–Viro theory of the zero category. -/
theorem not_isTuraevViroTheory_zero (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) :
    ¬ E.IsTuraevViroTheory (FinTensorCat.zero ℂ) T := fun ⟨y, hy, _⟩ =>
  FusTests.not_isEquivalentObj_obj_zero E.pres (objMap (E.toFus.app (1 : ℕ)) y)
    (isEquivalentObj_symm hy)

/-- A theory with values in `Fus` and value `Φ` at the point gives, composed with the inclusions,
the Turaev–Viro theory of `Φ`. -/
theorem isTuraevViroTheory_theoryIn {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (T₀ : (symmMonoidalFun (PBordFrGamma 3 3) E.embedding.model).Obj)
    (h : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
        ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T₀)) (E.pres.obj Φ)) :
    E.IsTuraevViroTheory Φ (E.theoryIn T₀) :=
  ⟨_, h, (isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 _) _ _).2
    (congrArg SSet.π₀.mk (evalPoint_imageTheory (E.incl ≫ E.partι) T₀).symm)⟩

/-- With `Fus` itself as codomain the Turaev–Viro theories of `Φ` are the theories with values in
`Fus` whose value at the point is `Φ`. That `Fus` has duals, as asked here, is
`HigherFusion.isFullyDualizableCategory_fusGamma`. -/
theorem isTuraevViroTheory_selfEmbedding_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) (h : IsFullyDualizableCategory (fusGamma P))
    (Φ : FinTensorCat.{0, 0, 1} ℂ)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) (fusGamma P)).Obj) :
    (FusTests.selfEmbedding P h).IsTuraevViroTheory Φ T ↔
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap ((fusGamma.ι P).app (1 : ℕ))
        ((PBordFrGamma.evalPoint 3 (fusGamma P)).app (op ⦋0⦌) T)) (P.obj Φ) :=
  ⟨fun ⟨_, hy, hyT⟩ => isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
    (isEquivalentObj_objMap _ (isEquivalentObj_symm hyT)) hy,
    fun hT => ⟨_, hT, IsEquivalentObj.refl _ _⟩⟩

/-- The category of a Turaev–Viro theory is a fusion category, not merely a finite tensor one. -/
theorem isFusionCat_of_isTuraevViroTheory {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (h : E.IsTuraevViroTheory Φ T) :
    IsFusionCat Φ := by
  obtain ⟨y, hy, -⟩ := h
  obtain ⟨Ψ, hΨ, e⟩ := FusTests.objMap_ι_mem E.tc _ _ (objMap (E.toFus.app (1 : ℕ)) y)
  exact (mem_fusLabelObjects_obj_iff E.pres Φ).1 ⟨Ψ, hΨ,
    isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete e hy⟩

/-- A theory is the Turaev–Viro theory of some category exactly when its value at the point lies in
the image of `Fus`, however its objects are presented. -/
theorem exists_isTuraevViroTheory_iff (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) :
    (∃ Φ, E.IsTuraevViroTheory Φ T) ↔ ∃ y : (E.model.obj (1 : ℕ)).Obj,
      IsEquivalentObj (C.obj (1 : ℕ)) (objMap (E.embedding.toAmbient.app (1 : ℕ)) y)
        ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) := by
  refine ⟨fun ⟨_, y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨Φ, -, -, h⟩ := FusTests.exists_fusionCat_of_obj E.pres (objMap (E.toFus.app (1 : ℕ)) y)
  exact ⟨Φ, y, isEquivalentObj_symm h, hy⟩

/-- In a 3-category with duals a theory is the Turaev–Viro theory of only one category up to Morita
equivalence. -/
theorem exists_composites_of_isTuraevViroTheory (hC : IsFullyDualizableCategory C)
    {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (h : E.IsTuraevViroTheory Φ T) (h' : E.IsTuraevViroTheory Ψ T) :
    ∃ (M : FinBimodCat ℂ Φ Ψ) (N : FinBimodCat ℂ Ψ Φ),
      Nonempty (FinBimodCat.Composite M N (.regular Φ)) ∧
        Nonempty (FinBimodCat.Composite N M (.regular Ψ)) := by
  obtain ⟨y, hy, hT⟩ := h
  obtain ⟨y', hy', hT'⟩ := h'
  have := E.isPart.isIso_of_hasDuals hC
  have hp := isEquivalentObj_objMap ((inv E.partι).app (1 : ℕ))
    (isEquivalentObj_trans_of_isCompleteNFoldSegal (E.isPart.1.2 _) hT (isEquivalentObj_symm hT'))
  have hi : ∀ z, objMap ((inv E.partι).app (1 : ℕ)) (objMap (E.partι.app (1 : ℕ)) z) = z :=
    fun z => congrArg (fun f : E.part ⟶ E.part => objMap (f.app (1 : ℕ)) z) (IsIso.hom_inv_id _)
  exact exists_composites_of_isEquivalentObj E hy hy'
    (hi (objMap (E.incl.app (1 : ℕ)) y) ▸ hi (objMap (E.incl.app (1 : ℕ)) y') ▸ hp)

/-- The choice of the embedding is harmless: two embeddings of `Fus` that give `Φ` a common value
have the same Turaev–Viro theories of `Φ`. -/
theorem isTuraevViroTheory_iff_of_isObjValue (E' : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {x : (C.obj (1 : ℕ)).Obj} (h : E.IsObjValue Φ x) (h' : E'.IsObjValue Φ x)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) :
    E.IsTuraevViroTheory Φ T ↔ E'.IsTuraevViroTheory Φ T :=
  ⟨fun hT => (FusTests.exists_fusionCat_of_isObjValue E' h'
      (FusTests.isEquivalentObj_of_isObjValue E h hT)).1,
    fun hT => (FusTests.exists_fusionCat_of_isObjValue E h
      (FusTests.isEquivalentObj_of_isObjValue E' h' hT)).1⟩

/-- The choice of the fully dualizable part is harmless: `Fus` embeds in any other part of `C` with
the same Turaev–Viro theories. -/
theorem exists_fusEmbedding_of_fdPart (Q : FdPart C) : ∃ E' : FusEmbedding C, E'.toFdPart = Q ∧
    ∀ Φ T, E'.IsTuraevViroTheory Φ T ↔ E.IsTuraevViroTheory Φ T := by
  obtain ⟨e, he⟩ := FusTests.exists_iso_fdPart E.toFdPart Q
  let E' : FusEmbedding C :=
    { toFdPart := Q
      tc := E.tc
      pres := E.pres
      embedding :=
        { model := E.model
          model_complete := E.model_complete
          toBase := E.toFus
          toBase_weakEquivalence := E.toFus_weakEquivalence
          incl := E.incl ≫ e.hom
          fullyFaithful := fun x y => by
            rw [NatTrans.comp_app, homSpaceMap_comp]
            exact @IsDwyerKanEquivalence.comp_isIso _ _ _ _ _ _
              (isIso_homSpaceMap (e.hom.app (1 : ℕ)) _ _) (E.fullyFaithful x y) } }
  have h : E'.embedding.toAmbient = E.embedding.toAmbient :=
    (Category.assoc _ _ _).trans (congrArg (E.incl ≫ ·) he)
  refine ⟨E', rfl, fun Φ T => ?_⟩
  change IsImageAlong _ (E'.embedding.toAmbient.app (1 : ℕ)) _ _ ↔ _
  rw [h]
  rfl

end HigherFusion.TuraevViroTheoryTests
