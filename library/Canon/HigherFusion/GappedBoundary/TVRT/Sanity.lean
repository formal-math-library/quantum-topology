import Canon.Bordism.Higher.SignedPoint.Sanity
import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.GappedBoundary.CircleValue.Sanity
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.HigherFusion.GappedBoundary.NonBoundingValue.Sanity
import Canon.HigherFusion.GappedBoundary.TVRT
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory.Sanity
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.CobordismLurie.Framed.Indiscrete
import Canon.Lemmas.HigherFusion.GappedBoundary.PointEmbedding
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTheory
import Canon.Lemmas.FurtherNotions.FramedPoints.IntegersEmbedding
import Canon.Lemmas.FurtherNotions.FramedPoints.Theory
import Canon.Lemmas.ShortProofs.HigherFusion.FusValuedTheories
import Canon.Lemmas.ComplementaryLemmas.FramedTheories.MonoidEmbedding
import Canon.Lemmas.Supplements.FramedPoints.Uniqueness
import Canon.HigherFusion.GappedBoundary.CocentreModule.Sanity
import Canon.Lemmas.Links.TensorCategory.AlgebraTrace

/-!
# Tests for Turaev–Viro theories

* For `Fus` inside itself the Turaev–Viro theories are the framed theories with values in `Fus`. For
  every embedding they are so up to equivalence: the model is a harmless choice.
* Every Turaev–Viro theory is that of a fusion category, also in the sense of
  `Bordism.TuraevViroTheory`. In a 3-category with duals only the Drinfeld centre of this category
  is its value at the bounding circle, so only the toric code for vector spaces graded by `ℤ/2` and
  never the semion category. The value at the non-bounding circle is finite and semisimple.
* The constant theory at the unit is one, for every embedding of `Fus`. It has vector spaces at the
  point and at both circles, as they are their own centre and cocentre. No theory has the zero
  category at the point.
* There is one theory with values in one of two points, though there are two with values in both. So
  a theory is more than its value at the point.
* The value at the empty set is the unit object, so for a Turaev–Viro theory the category of vector
  spaces. Framings matter: some theory tells the positive point from the negative one.
* With values in the integers there is a theory for every integer: it counts framed points with
  their signs. Without framings, or with surfaces in place of 3-manifolds, there would be one.
* The cobordism hypothesis holds for commutative monoids: the value at the point is any invertible
  element, and it determines the theory. So there is one theory with values in the natural numbers;
  functors that need not respect disjoint unions would be many.

That every fusion category is the value at the point of a Turaev–Viro theory is proved as
`FieldTheoryResults.TVRT.exists_theoryIn_isObjValue`, with the theorem on these theories.
-/

noncomputable section

namespace HigherFusion.TVRTSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat TensorCat.VecG groupCohomology

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- For `Fus` inside itself the Turaev–Viro theories are the framed theories with values in
`Fus`. -/
theorem turaevViroTheory_selfEmbedding {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) (h : IsFullyDualizableCategory (fusGamma P)) :
    TVRT.TuraevViroTheory (FusTests.selfEmbedding P h) =
      (symmMonoidalFun (PBordFrGamma 3 3) (fusGamma P)).Obj := rfl

/-- **The model is a harmless choice.** Every framed theory with values in `Fus` is, up to
equivalence, a Turaev–Viro theory, for one class of these. -/
theorem existsUnique_turaevViroTheory
    (F : (symmMonoidalFun (PBordFrGamma 3 3) (fusGamma E.pres)).Obj) :
    ∃ T : TVRT.TuraevViroTheory E,
      SSet.π₀.mk (imageTheory E.toFus T) = SSet.π₀.mk F ∧ ∀ T' : TVRT.TuraevViroTheory E,
        SSet.π₀.mk (imageTheory E.toFus T') = SSet.π₀.mk F → SSet.π₀.mk T' = SSet.π₀.mk T := by
  have h : IsWeakEquivalence (symmMonoidalFun.postcomp (PBordFrGamma 3 3) E.toFus) :=
    coherentNat.isWeakEquivalence_postcomp_of_levelwise _ (β := Functor.uncurry.map E.toFus)
      (fun d => E.toFus_weakEquivalence d.1 d.2) (fun d => (E.model_complete.2 d.1).2.1 d.2.unop)
        fun _ => FurtherTheory.FusionLoops.HigherFusion.kanComplex_fusGamma _ _ _
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk F)
  obtain ⟨T, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨T, hc, fun T' hT' => h.bijective_mapπ₀.1 (hT'.trans hc.symm)⟩

/-- **A theory with values in `Fus`** has a fusion category `Φ` as value at the point, so it is the
Turaev–Viro theory of `Φ`. Its value at the bounding circle is the Drinfeld centre of `Φ`. -/
theorem exists_isTuraevViroTheory (T : TVRT.TuraevViroTheory E) :
    ∃ Φ, IsFusionCat Φ ∧ E.IsTuraevViroTheory Φ (E.theoryIn T) ∧
      ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
        [BraidedCategory B], E.IsCircleValue (E.theoryIn T) B ↔ IsCentreOf B Φ := by
  obtain ⟨Φ, hΦ, he⟩ := ((((E.toFus.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
    ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T)).2 (𝟙 _) (𝟙 _)).1 (𝟙 _)
  simp only [CategoryTheory.Functor.map_id] at he
  exact ⟨Φ, hΦ, ⟨_, isEquivalentObj_symm he,
    evalPoint_imageTheory (E.incl ≫ E.partι) T ▸ IsEquivalentObj.refl _ _⟩,
      fun B _ _ _ _ _ => CircleValueTests.isCircleValue_theoryIn_iff hΦ (isEquivalentObj_symm he)⟩

/-- In a 3-category with duals the value at the bounding circle is the toric code if vector spaces
graded by `ℤ/2` are the value at the point. -/
theorem isBraidedEquivalent_toricCode (hC : IsFullyDualizableCategory C)
    (T : TVRT.TuraevViroTheory E) (hT : E.IsTuraevViroTheory
      (FinTensorCat.vecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) (E.theoryIn T))
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] (h : E.IsCircleValue (E.theoryIn T) B) :
    IsBraidedEquivalent ℂ B (VecG ℂ (mulAbelianCocycles₃.toCocycle centerToricCocycle)) :=
  CircleValueTests.isBraidedEquivalent_toricCode_of_isCircleValue E hC hT h

open groupCohomology.mulAbelianCocycles₃ in
/-- Non-example: no Turaev–Viro theory has the semion category at the bounding circle. -/
theorem not_isCircleValue_semion (T : TVRT.TuraevViroTheory E) :
    ¬ E.IsCircleValue (E.theoryIn T) (VecG ℂ (toCocycle semion)) := fun h =>
  have ⟨Φ, hΦ, _, hB⟩ := exists_isTuraevViroTheory E T
  LoopValuesTests.not_isCentreOf_semion Φ hΦ ((hB _).1 h)

/-- The value at the non-bounding circle is finite and semisimple. -/
theorem exists_isNonBoundingCircleValue (T : TVRT.TuraevViroTheory E) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      IsSemisimple M.carrier ∧ E.IsNonBoundingCircleValue (E.theoryIn T) M.carrier :=
  NonBoundingValueSanity.exists_isNonBoundingCircleValue E T

/-- A theory with values in `Fus`, sent to the presented 3-category of finite tensor categories,
is a `Bordism.TuraevViroTheory` of a fusion category, and in the ambient 3-category it is the
Turaev–Viro theory of that category. -/
theorem exists_bordismTuraevViroTheory (T : TVRT.TuraevViroTheory E) :
    ∃ (Φ : FinTensorCat.{0, 0, 1} ℂ) (_ : IsMultifusion ℂ Φ.carrier), IsFusionCat Φ ∧
      E.IsTuraevViroTheory Φ (E.theoryIn T) ∧
        ∃ Z : Bordism.TuraevViroTheory E.pres Φ,
          Z.toFieldTheory = imageTheory (E.toFus ≫ fusGamma.ι E.pres) T :=
  ShortProofs.HigherFusion.exists_bordismTuraevViroTheory E T

/-- The theory constant at the unit has values in `Fus`, so a Turaev–Viro theory exists for every
embedding. -/
theorem nonempty_turaevViroTheory : Nonempty (TVRT.TuraevViroTheory E) :=
  (nonempty_obj_zero E.model_complete.1).map fun em => symmMonoidalFun.ofNatTrans (unitTrans _ em)

/-- Non-example: no theory with values in `Fus` has the zero category at the point. -/
theorem not_isTuraevViroTheory_zero (T : TVRT.TuraevViroTheory E) :
    ¬ E.IsTuraevViroTheory (FinTensorCat.zero ℂ) (E.theoryIn T) :=
  TuraevViroTheoryTests.not_isTuraevViroTheory_zero E _

/-- There is one theory with values in one of two points. -/
theorem subsingleton_framedTheory_point :
    Subsingleton (TVRT.FramedTheory PointModels.pointEmbedding) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun _ =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

section Bordisms

variable {B D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Disjoint unions go to monoidal products: every theory has a unit object as a value, that at the
empty set. -/
theorem exists_isUnitObj_value (F : FullEmbedding B D) (T : TVRT.FramedTheory F) :
    ∃ p x, (symmMonoidalFun.evalObj _ p).app (op ⦋0⦌) T = x ∧ IsUnitObj F.model x := by
  obtain ⟨e⟩ := nonempty_obj_zero F.model_complete.1
  exact ⟨_, _, rfl, F.model_complete.1, e, (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (F.model_complete.2 _) _ _).2 (MonoidalFunSanity.π₀_mk_evalObj_fromZero F.model_complete.1 T
      (PBordStrGamma.empty _ _ 3 3 0) e).symm⟩

/-- The value of a Turaev–Viro theory at the empty set is the category of vector spaces. -/
theorem isObjValue_vect_empty (T : TVRT.TuraevViroTheory E)
    {p : NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (1 : ℕ))} (hp : p.1.2 (0 : Fin 1) = ∅) :
    E.IsObjValue (FinTensorCat.vect ℂ)
      ((symmMonoidalFun.evalObj C p).app (op ⦋0⦌) (E.theoryIn T)) := by
  let t : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := toZeroHom
  let x := (symmMonoidalFun.evalObj C p).app (op ⦋0⦌) (E.theoryIn T)
  obtain ⟨y, hy, hyx⟩ := FusTests.isObjValue_vect_unit E t x
  have hC := E.isPart.1
  refine ⟨y, hy, isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) hyx
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_)⟩
  have hq : p = (((PBordFrGamma 3 3).map SegalGamma.fromZero).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0 p.1.1) :=
    Subtype.ext (Prod.ext rfl (funext fun β => by
      rw [Subsingleton.elim β 0]
      exact hp.trans (Set.iUnion_eq_empty.2 fun b => b.elim0).symm))
  have h := MonoidalFunSanity.π₀_mk_evalObj_fromZero hC.1 (E.theoryIn T)
    (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0 p.1.1) (objMap (C.map t) x)
  rw [← hq] at h
  refine Eq.trans ?_ h.symm
  rw [C.map_comp]
  rfl

/-- The framings matter: some theory has different values at the two points of opposite sign. -/
theorem exists_value_signedPoint_ne :
    ∃ (B D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (F : FullEmbedding B D)
      (T : TVRT.FramedTheory F),
      (symmMonoidalFun.evalObj F.model (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌)
          (T : (symmMonoidalFun (PBordFrGamma 3 3) F.model).Obj) ≠
        (symmMonoidalFun.evalObj F.model (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌)
          (T : (symmMonoidalFun (PBordFrGamma 3 3) F.model).Obj) := by
  classical
  obtain ⟨Z, hZ⟩ := CobordismLurie.exists_indiscreteTheory (PBordFrGamma 3 3) (T := Bool)
    fun p => decide (p = PBordFrGamma.signedPoint 3 1)
  refine ⟨_, _, FusTests.idEmbedding (CobordismLurie.isSymmetricMonoidalComplete_indiscrete 3 Bool),
    Z, fun h => ?_⟩
  have h1 := congrArg Codiscrete.as
    (nerveEquiv.symm.injective ((hZ _).symm.trans (h.trans (hZ _))))
  simp only [decide_true] at h1
  exact absurd (SignedPointSanity.signedPoint_injective _ (of_decide_eq_true h1.symm)) (by decide)

/-- A theory is more than its value at the point: some target has more theories than objects. -/
theorem exists_forall_not_surjective :
    ∃ (B D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (F : FullEmbedding B D),
      ∀ f : (F.model.obj (1 : ℕ)).Obj → TVRT.FramedTheory F, ¬ Function.Surjective f := by
  classical
  refine ⟨_, _, FusTests.idEmbedding (CobordismLurie.isSymmetricMonoidalComplete_indiscrete 3 Bool),
    fun f hf => ?_⟩
  choose Z hZ using fun g : Bool → Bool => CobordismLurie.exists_indiscreteTheory
    (PBordFrGamma 3 3) fun q => g (decide (q = PBordFrGamma.signedPoint 3 1))
  have hZ' : Function.Injective Z := fun g g' h => by
    have h0 (q) := congrArg Codiscrete.as
      (nerveEquiv.symm.injective ((hZ g q).symm.trans (h ▸ hZ g' q)))
    have h1 : PBordFrGamma.signedPoint 3 (-1) ≠ PBordFrGamma.signedPoint 3 1 :=
      (SignedPointSanity.signedPoint_injective 3).ne (by decide)
    exact funext (Bool.rec (by simpa [h1] using h0 (PBordFrGamma.signedPoint 3 (-1)))
      (by simpa using h0 (PBordFrGamma.signedPoint 3 1)))
  let e (x : (nerve (Codiscrete Bool)) _⦋0⦌) : Bool := (nerveEquiv x).as
  have he : Function.Injective e := fun x y h => nerveEquiv.injective (Codiscrete.ext h)
  exact absurd (Fintype.card_le_of_injective _
    (he.comp ((Function.injective_surjInv hf).comp hZ'))) (by decide)

end Bordisms

end HigherFusion.TVRTSanity

namespace Supplements.TVRTSanity

open HigherFusion CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord

/-- **Counting points.** For every integer `a` some theory with values in the integers takes the
point of the sign `ε` to `ε a`. -/
theorem exists_value_signedPoint_eq (a : ℤ) :
    ∃ T : TVRT.FramedTheory (ComplementaryLemmas.monoidEmbedding ℤ), ∀ ε : ℤˣ,
      gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst 3).obj (AddCommMonCat.of ℤ))
        (PBordFrGamma.signedPoint 3 ε)).app (op ⦋0⦌) (T : (symmMonoidalFun (PBordFrGamma 3 3)
          ((gammaConst 3).obj (AddCommMonCat.of ℤ))).Obj)) = ε * a := by
  let f := (gammaConst 3).map (AddCommMonCat.ofHom (AddMonoidHom.mulRight a))
  refine ⟨symmMonoidalFun.ofNatTrans (pointCountGamma ≫ f), fun ε => ?_⟩
  exact (congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)).trans
    (congrArg (fun x => gammaConst.toElement
      (((f.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x)) (pointCountGamma_signedPoint ε))

/-- So there are infinitely many theories with values in the integers. -/
theorem infinite_framedTheory_integers :
    Infinite (TVRT.FramedTheory (ComplementaryLemmas.monoidEmbedding ℤ)) := by
  choose T hT using exists_value_signedPoint_eq
  refine Infinite.of_injective T fun a b h => ?_
  have := (hT a 1).symm.trans (h ▸ hT b 1)
  simpa using this

end Supplements.TVRTSanity

namespace ComplementaryLemmas.TVRTSanity

open HigherFusion CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord TensorCat Supplements.FramedPoints

section TrivialTheory

attribute [local instance] FieldTheoryResults.TVRT.cocentrePreadditive FieldTheoryResults.TVRT.cocentreLinear in
/-- Vector spaces are their own Drinfeld cocentre. -/
theorem isCocentreModule_vect :
    ∃ m, IsCocentreModule (FinTensorCat.vect ℂ).carrier (FinTensorCat.vect ℂ).carrier
      (FinTensorCat.vect ℂ) m := by
  let : RightRigidCategory (FinTensorCat.vect ℂ).carrier :=
    inferInstanceAs (RightRigidCategory (FGModuleCat.{0} ℂ))
  let : PivotalCategoryB (FinTensorCat.vect ℂ).carrier := Published.Links.AlgebraTrace.vecPivotal ℂ
  obtain ⟨-, r, e, _, _⟩ := CocentreModuleSanity.exists_isCocentreModule_iff.1
    ⟨_, CocentreModuleSanity.isCocentreModule_drinfeldCenter _ FusTests.isFusionCat_vect⟩
  obtain ⟨G, _, ⟨_, _, _, _, _⟩, _⟩ := LoopValuesTests.isCentreOf_vect
  exact CocentreModuleSanity.exists_isCocentreModule_iff.2 ⟨LoopValuesTests.isCentreOf_vect, r,
    G.asEquivalence.trans e, inferInstanceAs (G ⋙ e.functor).Additive,
      inferInstanceAs ((G ⋙ e.functor).Linear ℂ)⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  (e : (E.model.obj (0 : ℕ)).Obj)

/-- The theory constant at the unit gives to every bordism the degenerate cell on the unit. -/
private theorem evalAt_unit (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt C K p).app (op ⦋0⦌)
        (E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ e))) =
      (((E.incl ≫ E.partι).app (1 : ℕ)).app K).app (op ⦋0⦌)
        (((E.model.obj (1 : ℕ)).map (toZero K.unop).op).app (op ⦋0⦌)
          (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)) :=
  (NonBoundingValueSanity.evalAt_theoryIn E _ K p).trans
    (congrArg ((((E.incl ≫ E.partι).app (1 : ℕ)).app K).app (op ⦋0⦌))
      ((MonoidalFunSanity.evalAt_ofNatTrans _ K p).trans (unitTrans_app_one _ e K p)))

/-- Its value at the point is the unit. -/
private theorem evalPoint_unit :
    (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌)
        (E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ e))) =
      objMap (E.partι.app (1 : ℕ)) (NonBoundingValueSanity.partUnit E e) := by
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (E.theoryIn (symmMonoidalFun.ofNatTrans
    (unitTrans _ e)))) (symmMonoidalFun.evalObj_eq C (PBordFrGamma.point 3))).trans
      ((evalAt_unit E e _ _).trans ?_)
  rw [show (toZero (op (zeroIndex 3)).unop).op = 𝟙 _ from
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _), CategoryTheory.Functor.map_id]
  exact congrArg (objMap (E.partι.app (1 : ℕ)))
    (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))

/-- **The trivial theory.** Some theory has the category of vector spaces at the point and at both
circles: this category is its own centre and its own cocentre. -/
theorem exists_turaevViroTheory_vect_circles :
    ∃ T : TVRT.TuraevViroTheory E,
      E.IsTuraevViroTheory (FinTensorCat.vect ℂ) (E.theoryIn T) ∧
        E.IsCircleValue (E.theoryIn T) (FinTensorCat.vect ℂ).carrier ∧
        E.IsNonBoundingCircleValue (E.theoryIn T) (FinTensorCat.vect ℂ).carrier := by
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete.1
  have h : E.IsNonBoundingCircleValue (E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ e)))
      (FinTensorCat.vect ℂ).carrier := by
    convert NonBoundingValueSanity.isNonBoundingCircleValue_vect E e using 4
    exact NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => congrArg SSet.const
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((E.model.map (SegalGamma.unitHom m)).naturality (toZero K.unop).op) (op ⦋0⦌)) e)))
  have hx : IsUnitObj E.part (NonBoundingValueSanity.partUnit E e) :=
    ⟨ScalarsTests.isSymmetricMonoidal_part E, _, IsEquivalentObj.refl _ _⟩
  have hp : (PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌)
      (imageTheory E.incl (symmMonoidalFun.ofNatTrans (unitTrans _ e))) =
        NonBoundingValueSanity.partUnit E e := by
    refine (evalPoint_imageTheory _ _).trans ((congrArg (objMap (E.incl.app (1 : ℕ)))
      ?_).trans (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))))
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (unitTrans _ e)))
      (symmMonoidalFun.evalObj_eq _ (PBordFrGamma.point 3))).trans
        ((MonoidalFunSanity.evalAt_ofNatTrans _ _ _).trans ((unitTrans_app_one _ e _ _).trans ?_))
    rw [show (toZero (op (zeroIndex 3)).unop).op = 𝟙 _ from
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _), CategoryTheory.Functor.map_id]
    rfl
  have hc : E.IsCircleValue (E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ e)))
      (FinTensorCat.vect ℂ).carrier := by
    rw [show E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ e)) = imageTheory E.partι
      (imageTheory E.incl _) from (AdditionalLemmas.CircleCore.postcomp_postcomp _ E.incl E.partι).symm]
    exact AdditionalLemmas.CircleCore.isCircleValue_imageTheory E (hp.symm ▸ IsEquivalentObj.refl _ _)
      (CircleValueTests.isLoopCategory_vect_of_isUnitObj E hx)
  refine ⟨_, ?_, hc, h⟩
  let u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.unitHom (1 : ℕ)
  let x := objMap (E.partι.app (0 : ℕ)) (objMap (E.incl.app (0 : ℕ)) e)
  have hv : objMap (E.partι.app (1 : ℕ)) (NonBoundingValueSanity.partUnit E e) =
      objMap (C.map (toZeroHom ≫ u)) (objMap (C.map u) x) :=
    (congrArg (fun s => objMap s (objMap (E.incl.app (0 : ℕ)) e)) (E.partι.naturality u)).trans
      ((congrArg (fun s => objMap (C.map s) x) (SegalGamma.hom_zero_ext _ _)).trans
        (congrArg (fun s => objMap s x) (C.map_comp u (toZeroHom ≫ u))))
  show E.IsObjValue _ _
  rw [evalPoint_unit, hv]
  exact FusTests.isObjValue_vect_unit E _ _

end TrivialTheory

variable {M : Type} [AddCommMonoid M]

/-- The value at the point of a theory with values in a commutative monoid. -/
def pointValue (T : TVRT.FramedTheory (monoidEmbedding M)) : M :=
  gammaConst.toElement
    ((PBordFrGamma.evalPoint 3 ((gammaConst 3).obj (AddCommMonCat.of M))).app (op ⦋0⦌) T)

/-- The theory given by a map of `Γ`-objects. -/
private def ofMap (f : PBordFrGamma 3 3 ⟶ (gammaConst 3).obj (AddCommMonCat.of M)) :
    TVRT.FramedTheory (monoidEmbedding M) :=
  symmMonoidalFun.ofNatTrans f

/-- Every theory with values in a commutative monoid is given by a map. -/
private theorem ofMap_surjective : Function.Surjective (ofMap (M := M)) :=
  FurtherNotions.FramedPoints.exists_ofNatTrans_eq

/-- Its value at the point. -/
private theorem pointValue_ofMap (f : PBordFrGamma 3 3 ⟶ (gammaConst 3).obj (AddCommMonCat.of M)) :
    pointValue (ofMap f) = value f _ (PBordFrGamma.signedPoint 3 1) := by
  rw [signedPoint_one]
  exact (congrArg (fun t => gammaConst.toElement (t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans f)))
    (symmMonoidalFun.evalObj_eq _ _)).trans
      (congrArg gammaConst.toElement (coherentNat.evalAt_ofNatTrans _ _ _))

/-- **The cobordism hypothesis for a commutative monoid.** An element is the value at the point of a
framed theory if and only if it is invertible, and then of one theory only. -/
theorem existsUnique_pointValue_eq_iff (a : M) :
    (∃! T : TVRT.FramedTheory (monoidEmbedding M), pointValue T = a) ↔ IsAddUnit a := by
  constructor
  · rintro ⟨T, rfl, -⟩
    obtain ⟨f, rfl⟩ := ofMap_surjective T
    rw [pointValue_ofMap]
    exact isAddUnit_iff_exists_neg.2 ⟨_, value_signedPoint_add f⟩
  · rintro ⟨u, rfl⟩
    let f := (gammaConst 3).map
      (AddCommMonCat.ofHom ((AddUnits.coeHom M).comp (zmultiplesHom (AddUnits M) u)))
    have h : pointValue (ofMap (pointCountGamma ≫ f)) = u := by
      refine (pointValue_ofMap _).trans ((congrArg (fun x => gammaConst.toElement
        (((f.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x))
          (pointCountGamma_signedPoint 1)).trans ?_)
      exact congrArg AddUnits.val (one_zsmul u)
    refine ⟨_, h, fun T hT => evalPoint_injective 2 M (funext fun i => ?_)⟩
    obtain rfl := Subsingleton.elim i 0
    exact hT.trans h.symm

/-- With values in the natural numbers there is one theory, as `0` alone is invertible. -/
theorem subsingleton_framedTheory_naturals :
    Subsingleton (TVRT.FramedTheory (monoidEmbedding ℕ)) where
  allEq T T' := by
    have h (T) : pointValue (M := ℕ) T = 0 := by
      obtain ⟨f, rfl⟩ := ofMap_surjective T
      exact (pointValue_ofMap f).trans (Nat.eq_zero_of_add_eq_zero_right (value_signedPoint_add f))
    exact ((existsUnique_pointValue_eq_iff (0 : ℕ)).2 isAddUnit_zero).unique (h T) (h T')

end ComplementaryLemmas.TVRTSanity

end
