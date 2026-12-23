/-
Tests for the value at the bounding circle.
-/
import Canon.Bordism.Higher.RelativeTheory.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.CircleValue
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusLabels
import Canon.HigherFusion.GappedBoundary.LoopValues.Sanity
import Canon.HigherFusion.GappedBoundary.Scalars.Sanity
import Canon.Lemmas.FurtherTheory.FusionLoops.CentreValue
import Canon.Lemmas.FurtherTheory.FusionLoops.UnitArrow
import Canon.Lemmas.FurtherTheory.TuraevViroTheory.UnitComponent
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherFusion.GappedBoundary.JoinedPoints
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopPush
import Canon.Lemmas.HigherFusion.GappedBoundary.PointModels
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitPoints
import Canon.Lemmas.FurtherNotions.CircleModels.Double
import Canon.Lemmas.FurtherNotions.CircleModels.LineValues
import Canon.TensorCat.TC.Presentation.Sanity
import Canon.HigherCat.HoCat.Sanity
import Canon.Lemmas.CircleCore.Labels.UnitStates
import Canon.Lemmas.CircleCore.Uniqueness.UnderlyingCategory
import Canon.Lemmas.FurtherTheory.ImageTheory
import Canon.Lemmas.FurtherNotions.CircleModels.LineComparisons
import Canon.Lemmas.FurtherNotions.CircleModels.LineModel
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.HigherCat.FullyDualizablePart

/-!
# Tests for the value at the bounding circle

* Any two values of a theory are braided linearly equivalent, and every braided category equivalent
  to a value is a value.
* The linear category of a value underlies the 1-morphism that the theory assigns to the circle. So
  it is finite and semisimple, and the modules over the dual numbers are the value of no theory.
* The values of a Turaev–Viro theory are the categories equivalent to the Drinfeld centre of the
  fusion category at the point, and so are those of every theory with a fusion category at the
  point if the target has duals: the toric code for vector spaces graded by `ℤ/2`, and the product
  of the category and its reverse if it has a non-degenerate braiding. So the semion category is
  never the value of such a theory, nor is the toric code with a symmetric braiding, nor a category
  in which all parallel morphisms agree.
* The values of the unit theory are the categories equivalent to that of vector spaces.
* In the 3-category with the even and the odd line as its only 2-morphisms the value of the constant
  theory is the category of the two lines. The super lines, the same tensor category with another
  braiding, are not, nor are the lines when `-1` acts as the identity, nor is the trivial category.
* A theory that is not the image of one with values in `D` has no value that is read in `D`.
-/

namespace HigherFusion.CircleValueTests

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord TensorCat
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs FurtherNotions.CircleModels
open FurtherTheory.FusionLoops.HigherFusion (IsUnitMultiple.conj)

universe v w v' w'

section Models

/-- A theory that is not the image of one with values in `D` has no value that is read in `D`: the
theory constant at one of two inequivalent points has none in any 3-category over the other. -/
theorem not_isCircleModel_splitPoints (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (B : Type w)
    [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] :
    ¬ IsCircleModel (PointModels.splitConst false D) B (fun _ => fun _ => True)
      (PointModels.splitTheory true) := by
  rintro ⟨T, -, -, -, -, h, -⟩
  have e := congrArg ((PBordFrGamma.evalPoint 3 _).app (op ⦋0⦌)) h
  rw [PointModels.evalPoint_splitTheory, evalPoint_imageTheory] at e
  exact Bool.false_ne_true (congrFun e 0)

/-- A notion of linear functor to `B` from the categories of 2-morphisms of the models of `D`. -/
abbrev LinearNotion (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (B : Type w) [Category.{v} B] :
    Type _ :=
  ∀ {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (_ : D ⟶ R)
    {x y : (R.obj (1 : ℕ)).Obj} {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj},
      (FusEmbedding.IsCircleValue.TwoMorphisms f f' ⥤ B) → Prop

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ C}
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']
  {L : LinearNotion D B} {L' : LinearNotion D B'}
  {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}

/-- Two braided categories that are values of one theory are equivalent. -/
theorem exists_braided_of_isCircleModel [Mono ι] (hD : IsSymmetricMonoidal D)
    (kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K)) (h : IsCircleModel ι B L F)
    (h' : IsCircleModel ι B' L' F) : ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence := by
  obtain ⟨T, R, j, f, c, hT, hm, -⟩ := h
  obtain ⟨T', R', j', f', c', rfl, hm', -⟩ := h'
  obtain rfl := imageTheory_injective ι hT
  obtain ⟨Q, i, g, p, p', hg, -, -, rfl, rfl, rfl, rfl⟩ := hm.exists_refinement hm'
  have hs {Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {i : D ⟶ Q} {g : PBordFrGamma 3 3 ⟶ Q}
      (h : IsStrictModel T i g) : IsSymmetricMonoidal Q :=
    (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise i kD h.kanComplex
      h.weakEquivalence).1 hD
  obtain ⟨S⟩ := DiscFamily.nonempty_states (f := g) hg.point hg.fibrant (hs hg)
  obtain ⟨d, -⟩ := exists_comparisons_of_comp p hg.point
    (isEquivalence_map_twoHomImage (hg.kanComplex _) (hm.kanComplex _)
      (hg.isWeakEquivalence_app hm rfl (1 : ℕ)) ((hs hm).1 (1 : ℕ))) S c
        (P := fun _ => True) trivial
  obtain ⟨d', -⟩ := exists_comparisons_of_comp p' hg.point
    (isEquivalence_map_twoHomImage (hg.kanComplex _) (hm'.kanComplex _)
      (hg.isWeakEquivalence_app hm' rfl (1 : ℕ)) ((hs hm').1 (1 : ℕ))) S c'
        (P := fun _ => True) trivial
  obtain ⟨H, i, _, -⟩ := exists_braided hg.point hg.fibrant (hs hg) d d'
  exact ⟨H, i, ‹_›⟩

/-- The two lines are the value of the constant theory in their 3-category. -/
theorem isCircleModel_lines
    {L : LinearNotion gradedLines (Labelled (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2))}
    (hL : L (𝟙 _) lineComparisons.functor) :
    IsCircleModel (𝟙 gradedLines) (Labelled 0) L (symmMonoidalFun.ofNatTrans lineTheory) :=
  ⟨_, gradedLines, 𝟙 _, lineTheory, lineComparisons, imageTheory_lineTheory,
    isStrictModel_lineTheory, hL⟩

/-- The 3-category of the even and the odd line has one object, one 1-morphism, the two lines as its
2-morphisms and their signs as its 3-morphisms. The value of the constant theory in it is the
category of the two lines with the symmetric braiding without signs, not the super lines, in which
the braiding of two odd lines is `-1`; and `-1` acts on the value as the sign does, not as the
identity. -/
theorem isCircleModel_gradedLines_iff {b : ZMod 2 →+ ZMod 2 →+ ZMod 2} {s : ZMod 2} :
    IsCircleModel (𝟙 gradedLines) (Labelled b) (fun _ => fun V => IsSignLinear s V)
      (symmMonoidalFun.ofNatTrans lineTheory) ↔ b = 0 ∧ s = 1 := by
  have := lineComparisons.isEquivalence
  refine ⟨fun h => ?_, fun ⟨hb, hs⟩ => hb ▸ hs ▸ isCircleModel_lines (isSignLinear_one _)⟩
  obtain ⟨H, _, _⟩ := exists_braided_of_isCircleModel isSymmetricMonoidal_gradedLines
    (fun _ _ => discrete_kanComplex _) h (isCircleModel_lines (L := fun _ => fun _ => True) trivial)
  obtain ⟨_, _, _, _, c, -, -, hc⟩ := h
  have := c.isEquivalence
  exact ⟨eq_of_braided H, hc.eq_one⟩

/-- The trivial category is not the value of the constant theory in the two lines. -/
theorem not_isCircleModel_trivial :
    ¬ IsCircleModel (𝟙 gradedLines) PointModels.Trivial (fun _ => fun _ => True)
      (symmMonoidalFun.ofNatTrans lineTheory) := fun h => by
  obtain ⟨H, _, _⟩ := exists_braided_of_isCircleModel isSymmetricMonoidal_gradedLines
    (fun _ _ => discrete_kanComplex _) (isCircleModel_lines (L := fun _ => fun _ => True) trivial) h
  exact zero_ne_one (H.preimageIso (X := ⟨0⟩) (Y := ⟨1⟩) (eqToIso (Subsingleton.elim _ _))).hom.2

end Models

section Fusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}

/-- The value at the bounding circle is unique up to braided linear equivalence, and every braided
category equivalent to it is a value. -/
theorem isCircleValue_iff_isBraidedEquivalent {B : Type w} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [Limits.HasBinaryProducts B]
    {B' : Type w'} [Category.{v'} B'] [Preadditive B'] [Linear ℂ B'] [MonoidalCategory B']
    [BraidedCategory B'] {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (h : E.IsCircleValue F B) : E.IsCircleValue F B' ↔ IsBraidedEquivalent ℂ B B' :=
  ⟨isBraidedEquivalent_of_isCircleValue h, h.of_isBraidedEquivalent⟩

/-- On 2-morphisms of the part a functor is linear when it carries multiples to multiples. -/
theorem isLinear_id_iff {x y : (E.part.obj (1 : ℕ)).Obj}
    {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj} {B : Type w} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] (V : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B) :
    FusEmbedding.IsCircleValue.IsLinear E (𝟙 _) V ↔ E.PreservesScalarMultiples V := by
  have e : hoCat.map (closedTwoMap ((𝟙 E.part : E.part ⟶ E.part).app (0 : ℕ))
      ((𝟙 E.part : E.part ⟶ E.part).app (1 : ℕ))
      ((𝟙 E.part : E.part ⟶ E.part).naturality (SegalGamma.unitHom (1 : ℕ)))) = 𝟭 _ :=
    (congrArg hoCat.map ((relHomMap_congr _ (relHomMap_id _) (relHomMap_id _)).trans
      (relHomMap_id _))).trans (hoCat.map_id _)
  refine ⟨fun h z g g' η θ ⟨a, φ, hφ, H⟩ => h z φ η θ hφ ?_, fun h z a φ g g' η θ hφ H =>
    h z η θ ⟨a, φ, hφ, ?_⟩⟩
  · rw [Functor.congr_hom e φ]
    exact IsUnitMultiple.conj H (eqToIso (Functor.congr_obj e a))
  · rw [Functor.congr_hom e φ] at H
    simpa using IsUnitMultiple.conj H (eqToIso (Functor.congr_obj e a)).symm

/-- The value at the bounding circle underlies the 1-morphism `F(S¹_b)` from the unit to itself. -/
theorem isUnderlyingCategory_of_isCircleValue {B : Type w} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (h : E.IsCircleValue F B) :
    E.IsUnderlyingCategory B
      ((symmMonoidalFun.evalAt C (op arrowLevel) boundingCircle).app (op ⦋0⦌) F) := by
  obtain ⟨T, R, j, f, ⟨v, g, k, s, hs, V, hV, _⟩, rfl, hm, hl⟩ := h
  have h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L) :=
    fun K L => (hm.point K L).some.instSubsingleton
  obtain ⟨S⟩ := DiscFamily.nonempty_states (f := f) hm.point hm.fibrant
    hm.isSymmetricMonoidalComplete.1
  obtain ⟨e⟩ := nonempty_obj_zero E.isPart.2.1.2.1.1
  obtain ⟨rfl, h₁, h₂, -⟩ := strict_eq S _ hs (exists_isStrict_fillToTwoHom (f := f) h₀
    (objMap (j.app (0 : ℕ)) e) (bordLoop boundingCircle hasEmptyEnds_boundingCircle))
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  refine isUnderlyingCategory_of_isStrictModel hm (u := gammaBase E.part e (1 : ℕ))
    ⟨E.isPart.2.1.2.1.1, e, IsEquivalentObj.refl _ _⟩ (objMap_app_gammaBase j e (1 : ℕ))
      (objMap_loopCellsToHom_unitLoop _ _).symm ?_ V hl
  obtain ⟨b, hb, H⟩ := isStrict_loopCellsToHom (m := (1 : ℕ)) h₀ (objMap (j.app (0 : ℕ)) e)
    (op (zeroIndex 2))
  have h₃ : (loopCellsToHom (m := (1 : ℕ)) h₀ (objMap (j.app (0 : ℕ)) e)).app (op (zeroIndex 2)) ≫
      (TCPresentation.homSpaceArrow _ _ _).app _ = (loopCellsι R (1 : ℕ)).app _ := by
    rw [H]
    exact hoPullback.lift_fst _
  exact congrArg (fun t => t.app (op ⦋0⦌) (objMap (loopCellsMap f)
    (bordLoop boundingCircle hasEmptyEnds_boundingCircle))) h₃

/-- Every category that underlies a 1-morphism is a finite semisimple abelian category. -/
theorem isSemisimple_of_isUnderlyingCategory {A : Type 1} [Category.{0} A] [Preadditive A]
    [Linear ℂ A] {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj} (h : E.IsUnderlyingCategory A p) :
    IsFiniteAbelian ℂ A ∧ IsSemisimple A := by
  obtain ⟨u, w, hu, -, K, hK, hlin⟩ := h
  obtain ⟨M, hM, G, hG, hl⟩ := FurtherTheory.exists_linearComparison_unitArrow E hu w
  have hM := (mem_fusArrows_homSpaceArrow_iff E.pres FusTests.isFusionCat_vect
    FusTests.isFusionCat_vect M).1 hM
  have := M.isFiniteAbelian
  have : Limits.HasFiniteBiproducts M.carrier :=
    @Abelian.hasFiniteBiproducts _ _ (IsLocallyFinite.toAbelian ℂ M.carrier)
  have := Limits.hasBinaryBiproducts_of_finite_biproducts M.carrier
  obtain ⟨H, _, _, _⟩ := LoopValuesTests.exists_linear_equivalence_of_hom E hl hlin
  have : H.asEquivalence.functor.Additive := ‹H.Additive›
  have : H.asEquivalence.functor.Linear ℂ := ‹H.Linear ℂ›
  exact ⟨IsFiniteAbelian.of_equivalence ℂ H.asEquivalence, IsSemisimple.of_isEquivalence H⟩

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- Every value at the bounding circle is a finite semisimple abelian category. -/
theorem isSemisimple_of_isCircleValue {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (h : E.IsCircleValue F B) : IsFiniteAbelian ℂ B ∧ IsSemisimple B :=
  isSemisimple_of_isUnderlyingCategory (isUnderlyingCategory_of_isCircleValue h)

/-- The finitely generated modules over the dual numbers are the value of no theory. -/
theorem not_isCircleValue_dualNumber {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} :
    ¬ E.IsCircleValue F (FGModuleCat.{0} (DualNumber ℂ)) := fun h =>
  FiniteModules.not_isSemisimple_dualNumber ℂ (isSemisimple_of_isCircleValue h).2

/-- The value of a theory in the part with the fusion category `Φ` at the point is the Drinfeld
centre of `Φ`. -/
theorem isCircleValue_imageTheory_iff {T : (symmMonoidalFun (PBordFrGamma 3 3) E.part).Obj}
    (hΦ : IsFusionCat Φ) {y : (E.model.obj (1 : ℕ)).Obj} (hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ))
    (hT : IsEquivalentObj (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) y)
      ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T)) :
    E.IsCircleValue (imageTheory E.partι T) B ↔ IsCentreOf B Φ := by
  have := hΦ.1
  have : Limits.HasFiniteBiproducts Φ.carrier :=
    @Abelian.hasFiniteBiproducts _ _ (IsLocallyFinite.toAbelian ℂ Φ.carrier)
  have : Limits.HasFiniteBiproducts (DrinfeldCenter Φ.carrier) :=
    CenterBiproduct.hasFiniteBiproducts
  have := Limits.hasBinaryBiproducts_of_finite_biproducts (DrinfeldCenter Φ.carrier)
  rw [isCircleValue_iff_isBraidedEquivalent (isCircleValue_imageTheory E hT
    (FurtherTheory.isLoopCategory_drinfeldCenter E hy))]
  exact ⟨IsBraidedEquivalent.symm, IsBraidedEquivalent.symm⟩

/-- **The value of a Turaev–Viro theory**, that is one with values in `Fus`, at the bounding circle
is the Drinfeld centre of the fusion category at the point. -/
theorem isCircleValue_theoryIn_iff
    {T : (symmMonoidalFun (PBordFrGamma 3 3) E.embedding.model).Obj} (hΦ : IsFusionCat Φ)
    (hT : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T)) (E.pres.obj Φ)) :
    E.IsCircleValue (E.theoryIn T) B ↔ IsCentreOf B Φ := by
  rw [show E.theoryIn T = imageTheory E.partι (imageTheory E.incl T) from
    (postcomp_postcomp T E.incl E.partι).symm]
  exact isCircleValue_imageTheory_iff hΦ hT
    (evalPoint_imageTheory E.incl T ▸ IsEquivalentObj.refl _ _)

variable (E) in
/-- The objects of the part over one object of `C` are equivalent in the part. -/
theorem isEquivalentObj_of_isObjLift {x y : (E.part.obj (1 : ℕ)).Obj}
    {p : (C.obj (1 : ℕ)).Obj} (hx : E.IsObjLift x p) (hy : E.IsObjLift y p) :
    IsEquivalentObj (E.part.obj (1 : ℕ)) x y := by
  have hC := isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ))
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.2.1.2.1.2 (1 : ℕ)) _ _).2
    (E.isPart.2.1.π₀_mk_eq E.isPart.1 (((hC _ _).1 hx).trans ((hC _ _).1 hy).symm))

section Duals

variable (E) (hC : IsFullyDualizableCategory C)
include hC

variable {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}

/-- In a 3-category with duals, such as `Fus`, the value of a theory with the fusion category `Φ` at
the point is the Drinfeld centre of `Φ`. -/
theorem isCircleValue_iff_isCentreOf (hΦ : IsFusionCat Φ)
    (hF : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    E.IsCircleValue F B ↔ IsCentreOf B Φ := by
  have := E.isPart.isIso_of_hasDuals hC
  obtain ⟨T, rfl⟩ : ∃ T, imageTheory E.partι T = F := ⟨imageTheory (inv E.partι) F,
    (postcomp_postcomp F _ _).trans (by rw [IsIso.inv_hom_id]; rfl)⟩
  obtain ⟨y, hy, hp⟩ := hF
  exact isCircleValue_imageTheory_iff hΦ hy (isEquivalentObj_of_isObjLift E hp
    (evalPoint_imageTheory E.partι T ▸ LoopValuesTests.isObjLift_objMap E _))

/-- Every value of a theory with the fusion category `Φ` at the point is the Drinfeld centre of `Φ`.
-/
theorem isCentreOf_of_isCircleValue (hΦ : IsFusionCat Φ)
    (hF : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (h : E.IsCircleValue F B) : IsCentreOf B Φ :=
  (isCircleValue_iff_isCentreOf E hC hΦ hF).1 h

open TensorCat.VecG groupCohomology in
/-- The toric code is the value of a theory with vector spaces graded by `ℤ/2` at the point. -/
theorem isCircleValue_toricCode (hF : E.IsObjValue
      (FinTensorCat.vecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    E.IsCircleValue F (VecG ℂ (mulAbelianCocycles₃.toCocycle centerToricCocycle)) :=
  (isCircleValue_iff_isCentreOf E hC (FusTests.isFusionCat_twistedVecG 1) hF).2
    LoopValuesTests.isCentreOf_toricCode

open TensorCat.VecG groupCohomology in
/-- The toric code is the only possible value of a theory with vector spaces graded by `ℤ/2` at the
point. -/
theorem isBraidedEquivalent_toricCode_of_isCircleValue (hF : E.IsObjValue
      (FinTensorCat.vecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) (h : E.IsCircleValue F B) :
    IsBraidedEquivalent ℂ B (VecG ℂ (mulAbelianCocycles₃.toCocycle centerToricCocycle)) :=
  (isCentreOf_of_isCircleValue E hC (FusTests.isFusionCat_twistedVecG 1) hF h).trans
    (IsBraidedEquivalent.symm LoopValuesTests.isCentreOf_toricCode)

/-- **The double of a Reshetikhin–Turaev theory.** Let the value at the point be a fusion category
with a non-degenerate braiding. Then the value at the bounding circle is the Deligne product of this
braided category and its reverse. -/
theorem exists_isDeligneProduct_of_isCircleValue [BraidedCategory Φ.carrier] [IsFusion ℂ Φ.carrier]
    (hM : HasTrivialMugerCenter Φ.carrier)
    (hF : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (h : E.IsCircleValue F B) :
    ∃ (G : Φ.carrier × RevBraided Φ.carrier ⥤ B) (_ : G.Monoidal),
      IsDeligneProduct ℂ G ∧ IsProdBraided G := by
  have := simple_unit_of_isSemisimple (C := Φ.carrier) ℂ
  exact exists_isDeligneProduct_of_drinfeldCenter hM (IsBraidedEquivalent.symm
    (isCentreOf_of_isCircleValue E hC ⟨inferInstance, Simple.not_isZero (𝟙_ Φ.carrier)⟩ hF h))

/-- A category in which all parallel morphisms agree is no value of a theory with a fusion category
at the point. -/
theorem not_isCircleValue_of_subsingleton (hΦ : IsFusionCat Φ)
    (hF : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    [∀ X Y : B, Subsingleton (X ⟶ Y)] : ¬ E.IsCircleValue F B := fun h => by
  obtain ⟨H, -, -, _⟩ := isCentreOf_of_isCircleValue E hC hΦ hF h
  let i := H.objObjPreimageIso (𝟙_ (DrinfeldCenter Φ.carrier))
  have hz : Limits.IsZero (𝟙_ (DrinfeldCenter Φ.carrier)) := by
    refine Limits.IsZero.of_iso ((Limits.IsZero.iff_id_eq_zero _).2 ?_) i.symm
    exact (H.map_id _).symm.trans ((congrArg H.map (Subsingleton.elim _ (H.preimage 0))).trans
      (H.map_preimage 0))
  exact hΦ.2 ((DrinfeldCenter.forget Φ.carrier).map_isZero hz)

open TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃ in
/-- The semion category is no value of a theory with a fusion category at the point. -/
theorem not_isCircleValue_semion (hΦ : IsFusionCat Φ)
    (hF : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    ¬ E.IsCircleValue F (VecG ℂ (toCocycle semion)) := fun h =>
  LoopValuesTests.not_isCentreOf_semion Φ hΦ (isCentreOf_of_isCircleValue E hC hΦ hF h)

open TensorCat.VecG groupCohomology in
/-- Vector spaces graded by `ℤ/2 × ℤ/2` with the symmetric braiding, as a tensor category the toric
code, are no value of a theory with a fusion category at the point. -/
theorem not_isCircleValue_symmetric (hΦ : IsFusionCat Φ)
    (hF : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    ¬ E.IsCircleValue F (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ))) := fun h =>
  LoopValuesTests.not_isCentreOf_symmetric Φ hΦ (isCentreOf_of_isCircleValue E hC hΦ hF h)

end Duals

end Fusion

section Unit

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The double loops at a unit of the part are the vector spaces. -/
theorem isLoopCategory_vect_of_isUnitObj {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : IsUnitObj E.part x) : E.IsLoopCategory (FinTensorCat.vect ℂ).carrier x := by
  have hD := E.isPart.2.1.2.1
  let t : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := toZeroHom
  let y := objMap (E.part.map (t ≫ SegalGamma.unitHom (1 : ℕ))) x
  have hy : IsUnitObj E.part y := by
    refine ⟨hD.1, objMap (E.part.map t) x, ?_⟩
    show IsEquivalentObj _ _ (objMap (E.part.map (t ≫ _)) x)
    rw [E.part.map_comp]
    exact IsEquivalentObj.refl _ _
  have hp : E.IsObjValue (FinTensorCat.vect ℂ) (objMap (E.partι.app (1 : ℕ)) y) :=
    (congrArg (fun f => objMap f x) (E.partι.naturality (t ≫ SegalGamma.unitHom (1 : ℕ)))) ▸
      FusTests.isObjValue_vect_unit E t (objMap (E.partι.app (1 : ℕ)) x)
  have := FusTests.isFusionCat_vect.1
  obtain ⟨z, hz, hl⟩ := FurtherTheory.exists_isLoopCategory_drinfeldCenter E hp
  have e := isEquivalentObj_of_isObjLift E (LoopValuesTests.isObjLift_objMap E y) hz
  exact LoopValuesTests.isLoopCategory_of_isBraidedEquivalent E _
    (IsBraidedEquivalent.symm LoopValuesTests.isCentreOf_vect)
    (FurtherTheory.isLoopCategory_of_isEquivalentObj E
      (isEquivalentObj_trans_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) (isEquivalentObj_symm e)
        (hy.isEquivalentObj hD.1 (hD.2 (1 : ℕ)) hx)) hl)

/-- The unit theory is the image of the theory constant at a unit of the part, whose value at the
point is a unit. -/
theorem exists_imageTheory_eq_unitTheory :
    ∃ T, imageTheory E.partι T = unitTheory (PBordFrGamma 3 3) E.isPart.1 ∧
      IsUnitObj E.part ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T) := by
  let v : (C.obj (0 : ℕ)).Obj := Classical.choice (nonempty_obj_zero E.isPart.1.1)
  obtain ⟨u, hu⟩ := E.isPart.2.1.exists_app_zero_eq E.isPart.1.1 (op (zeroIndex 3)) v
  refine ⟨symmMonoidalFun.unitObj _ _ u, ?_, E.isPart.2.1.2.1.1, u, ?_⟩
  · refine (FurtherTheory.postcompObj_ofNatTrans _ E.partι).trans (congrArg _ ?_)
    rw [unitTransFrom_comp, show objMap (E.partι.app (0 : ℕ)) u = v from hu]
  · exact (symmMonoidalFun.evalAt_unitObj _ _ u _ (PBordFrGamma.point 3)).trans
      (unitCell_zeroIndex _ u _) ▸ IsEquivalentObj.refl _ _

/-- Over the value of the unit theory at the point lies a unit of the part. -/
theorem exists_isUnitObj_isObjLift_unitTheory :
    ∃ x : (E.part.obj (1 : ℕ)).Obj, IsUnitObj E.part x ∧ E.IsObjLift x
      ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (unitTheory (PBordFrGamma 3 3) E.isPart.1)) := by
  obtain ⟨T, hT, hx⟩ := exists_imageTheory_eq_unitTheory E
  exact ⟨_, hx, hT ▸ evalPoint_imageTheory E.partι T ▸ LoopValuesTests.isObjLift_objMap E _⟩

/-- The value of the unit theory at the bounding circle is the category of vector spaces. -/
theorem isCircleValue_unitTheory_iff {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] :
    E.IsCircleValue (unitTheory (PBordFrGamma 3 3) E.isPart.1) B ↔
      IsBraidedEquivalent ℂ (FinTensorCat.vect ℂ).carrier B := by
  obtain ⟨T, hT, hx⟩ := exists_imageTheory_eq_unitTheory E
  rw [← hT]
  exact isCircleValue_iff_isBraidedEquivalent (isCircleValue_imageTheory E
    (IsEquivalentObj.refl _ _) (isLoopCategory_vect_of_isUnitObj E hx))

end Unit

end HigherFusion.CircleValueTests
