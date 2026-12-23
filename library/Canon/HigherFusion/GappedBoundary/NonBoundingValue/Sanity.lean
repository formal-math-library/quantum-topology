import Canon.HigherFusion.GappedBoundary.CircleValue.Sanity
import Canon.HigherFusion.GappedBoundary.NonBoundingValue
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory.Witnesses.FullyFaithful
import Canon.Lemmas.FurtherTheory.HalfIntervalValues
import Canon.Lemmas.FurtherTheory.ImageTheory
import Canon.Lemmas.HigherFusion.GappedBoundary.JoinedPoints
import Canon.Lemmas.HigherFusion.GappedBoundary.SignTheory
import Canon.Lemmas.FurtherNotions.FusTheories.UnderlyingLabel

/-!
# Tests for values at the non-bounding circle

* Over the point the trivial category is the value at the non-bounding circle and a category with
  two non-isomorphic objects is none; nothing is when nothing lies over the value at the circle.
* The two framed circles are told apart: the trivial category lies over the value at the bounding
  circle of the theory that gives the signs of closed 1-manifolds, and nothing is its value at the
  non-bounding one.
* The image of a theory has the images of its values: under the identity, the identity theory of
  the framed bordisms keeps every bordism with its framing.
* A theory in `Fus` has in `C` the values that it has in `Fus`: the fusion category at the point,
  and the bimodule categories at the 1-dimensional bordisms.
* Every theory in `Fus` has a value at the non-bounding circle. Every value is a finite semisimple
  category, so the modules over the dual numbers are none, and in a 3-category with duals it is
  unique up to linear equivalence.
* The values of the theory constant at the unit are the categories linearly equivalent to that of
  vector spaces. A bimodule category that is the value as a 1-morphism is so as a linear category.
* The value passes along linear equivalences and to theories in the same component.

That the value of the theory of a fusion category is its Drinfeld cocentre is proved with the
theorem on it.
-/

noncomputable section

namespace HigherFusion.NonBoundingValueSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
  TensorCat FurtherTheory.FusionLoops FurtherNotions.FusTheories

universe v w

section Models

open PointModels

/-- The point. -/
private abbrev point : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 (Δ[0] : SSet.{0}))

/-- The spaces of the point are terminal. -/
private theorem nonempty_isTerminal_point (n : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Nonempty (Limits.IsTerminal ((point.obj n).obj K)) :=
  ⟨SSet.stdSimplex.isTerminalObj₀⟩

/-- The trivial category underlies every 1-morphism over which all 1-morphisms of the point lie. -/
private theorem isUnderlyingModel_point {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (ι : point ⟶ C) {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (h : ∀ (u : (point.obj (1 : ℕ)).Obj) (w : ((point.obj (1 : ℕ)).homSpace u u).Obj),
      ArrowLiesOver ι w p) :
    IsUnderlyingModel ι Trivial (fun _ => True) p :=
  let x : (point.obj (1 : ℕ)).Obj :=
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})) : (Δ[0] : SSet.{0}) _⦋0⦌)
  let c := PointModels.loopComparisons _ x (nonempty_isTerminal_point (1 : ℕ))
  ⟨x, (point.obj (1 : ℕ)).idHom x,
    ⟨isSymmetricMonoidal_const_stdSimplex 3, x,
      isEquivalentObj_of_isTerminal _ (nonempty_isTerminal_point (1 : ℕ)) _ _⟩,
    h _ _, c.realize, c.isEquivalence, trivial⟩

/-- The trivial category is the value at the non-bounding circle of every theory in the point. -/
theorem isNonBoundingModel_point (F : (symmMonoidalFun (PBordFrGamma 3 3) point).Obj) :
    IsNonBoundingModel (𝟙 point) Trivial (fun _ => True) F :=
  isUnderlyingModel_point _ fun _ _ => isEquivalentObj_of_isTerminal _
    (fun K => nonempty_isTerminal_arrowsFunctor_obj _ (nonempty_isTerminal_point (1 : ℕ)) K) _ _

/-- A category with two non-isomorphic objects is the value of no theory in the point. -/
theorem not_isNonBoundingModel_point_fin_two
    (F : (symmMonoidalFun (PBordFrGamma 3 3) point).Obj) :
    ¬ IsNonBoundingModel (𝟙 point) (Discrete (Fin 2)) (fun _ => True) F := by
  rintro ⟨u, w, -, -, G, hG, -⟩
  have hs := hoCat.subsingleton_of_isTerminal _
    (nonempty_isTerminal_homSpace_obj _
      (nonempty_isTerminal_homSpace_obj _ (nonempty_isTerminal_point (1 : ℕ)) u u)
      (NUpleSimplicialSpace.idHom _ u) w)
  obtain ⟨a, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := G) ⟨0⟩
  obtain ⟨b, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := G) ⟨1⟩
  obtain rfl : a = b := hs.elim _ _
  exact absurd (Discrete.eq_of_hom (i.inv ≫ j.hom)) (by decide)

/-- When nothing lies over the value at the circle nothing is the value there: in two points the
theory constant at one has no value read along the map to the other. -/
theorem not_isNonBoundingModel_twoPoints (A : Type w) [Category.{v} A] :
    ¬ IsNonBoundingModel (PointModels.joinedConst false point) A (fun _ => True)
      (PointModels.joinedTheory true) := by
  rintro ⟨u, w, -, hw, -⟩
  unfold ArrowLiesOver at hw
  rw [PointModels.evalAt_joinedTheory] at hw
  exact Bool.false_ne_true
    (congrFun (PointModels.eq_of_isEquivalentObj_arrows_joinedPoints hw) 0)

/-- In the theory that gives the signs of closed framed 1-manifolds the trivial category lies over
the value at the bounding circle. -/
theorem isUnderlyingModel_boundingCircle :
    IsUnderlyingModel (signConst point) Trivial (fun _ => True)
      ((symmMonoidalFun.evalAt signGamma (op _) boundingCircle).app (op ⦋0⦌) signTheory) :=
  isUnderlyingModel_point _ fun _ x => by
    unfold ArrowLiesOver
    rw [evalAt_signTheory, arrowSigns_boundingCircle]
    exact isEquivalentObj_self _ _

/-- **The two circles.** That theory has no value at the non-bounding circle, read in the point. -/
theorem not_isNonBoundingModel_signTheory (A : Type w) [Category.{v} A] :
    ¬ IsNonBoundingModel (signConst point) A (fun _ => True) signTheory := by
  rintro ⟨_, _, _, hw, _⟩
  unfold ArrowLiesOver at hw
  rw [evalAt_signTheory] at hw
  exact arrowSigns_nonBoundingCircle_ne (eq_of_isEquivalentObj_arrows_signGamma hw).symm

/-- The image of the identity theory of the framed bordisms under the identity gives every bordism,
with its framing, as its own value. -/
theorem evalAt_imageTheory_id (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt (PBordFrGamma 3 3) k p).app (op ⦋0⦌)
      (imageTheory (𝟙 _) (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma 3 3)))) = p := by
  first
  | exact (congrArg (fun φ => φ.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma 3 3))))
      (MonoidalFunSanity.postcomp_evalAt (A := PBordFrGamma 3 3) (𝟙 _) k p)).trans
        (MonoidalFunSanity.evalAt_ofNatTrans_id _ k p)
  | rfl

/-- A symmetric monoidal functor sends a framed bordism with empty ends to a 1-morphism with ends in
the component of the units. -/
theorem π₀_mk_end_evalAt {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidal D)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj)
    {p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌} (hp : HasEmptyEnds p)
    (e : (D.obj (0 : ℕ)).Obj) (j : Fin 2) :
    SSet.π₀.mk (((D.obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt D (op _) p).app (op ⦋0⦌) T)) =
      SSet.π₀.mk ((D.obj (1 : ℕ)).objZero (objMap (D.map (SegalGamma.unitHom (1 : ℕ))) e)) := by
  refine (FurtherTheory.FreeBoundary.π₀_mk_map_evalAt (endHom j) p T).trans ?_
  let q := (((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) p
  have hq : q = (((PBordFrGamma 3 3).map SegalGamma.fromZero).app (op endIndex)).app (op ⦋0⦌)
      (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0 q.1.1) :=
    Subtype.ext (Prod.ext rfl ((hp j).trans (funext fun β => (Set.iUnion_eq_empty.2 fun b =>
      b.elim0).symm)))
  have h : SSet.π₀.mk ((symmMonoidalFun.evalAt D (op endIndex) q).app (op ⦋0⦌) T) =
      SSet.π₀.mk (((D.map SegalGamma.fromZero).app (op endIndex)).app (op ⦋0⦌)
        (((D.obj (0 : ℕ)).map (toZero endIndex).op).app (op ⦋0⦌) e)) := by
    first
    | (have h := MonoidalFunSanity.π₀_mk_evalAt_fromZero hD (op endIndex) T
        (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0 q.1.1)
        (((D.obj (0 : ℕ)).map (toZero endIndex).op).app (op ⦋0⦌) e)
       rw [← hq] at h
       exact h)
    | (unfold symmMonoidalFun.evalAt
       rfl)
  refine h.trans (congrArg SSet.π₀.mk ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((D.map SegalGamma.fromZero).naturality (toZero endIndex).op) (op ⦋0⦌)) e

end Models

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

section Theories

variable (T : (symmMonoidalFun (PBordFrGamma 3 3) E.embedding.model).Obj)

/-- The value of the theory in `C` at a cell is the image of the value in the model. -/
theorem evalAt_theoryIn (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) (E.theoryIn T) =
      (((E.incl ≫ E.partι).app (1 : ℕ)).app k).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt E.embedding.model k p).app (op ⦋0⦌) T) := by
  first
  | exact congrArg (fun φ => φ.app (op ⦋0⦌) T)
      (MonoidalFunSanity.postcomp_evalAt (A := PBordFrGamma 3 3) (E.incl ≫ E.partι) k p)
  | rfl

/-- A theory with the fusion category `Φ` at the point in `Fus` has `Φ` at the point in `C`, and in
a 3-category with duals only then. -/
theorem isObjValue_theoryIn_iff (_hC : IsFullyDualizableCategory C) {Φ : FinTensorCat.{0, 0, 1} ℂ} :
    E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T)) ↔
      IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
        ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T)) (E.pres.obj Φ) := by
  let y := (PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T
  have hy : (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T) =
      objMap (E.embedding.toAmbient.app (1 : ℕ)) y := evalPoint_imageTheory (E.incl ≫ E.partι) T
  rw [hy]
  refine ⟨fun ⟨z, hz, hzy⟩ => ?_, fun h => ⟨y, h, IsEquivalentObj.refl _ _⟩⟩
  have h := isEquivalentObj_of_isDwyerKanEquivalence_homSpaceMap (E.model_complete.2 _)
    (E.isPart.2.1.2.1.2 _) (E.incl.app (1 : ℕ)) E.fullyFaithful
      (CircleValueTests.isEquivalentObj_of_isObjLift E (x := objMap (E.incl.app (1 : ℕ)) y)
        (y := objMap (E.incl.app (1 : ℕ)) z) (isEquivalentObj_symm hzy) (IsEquivalentObj.refl _ _))
  exact isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
    (isEquivalentObj_objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) h) hz

/-- A theory whose value in `Fus` at a 1-dimensional bordism is the bimodule category `M` has `M` as
value there in `C`. -/
theorem isArrowValue_theoryIn {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M : FinBimodCat ℂ Φ Ψ}
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌)
    (h : IsEquivalentObj ((E.tc.obj (1 : ℕ)).curry _⦋1⦌)
      (objMap ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌))
        ((symmMonoidalFun.evalAt E.model (op arrowLevel) p).app (op ⦋0⦌) T))
      (objMap (TCPresentation.homSpaceArrow _ _ _) (E.pres.one M))) :
    E.IsArrowValue M ((symmMonoidalFun.evalAt C (op _) p).app (op ⦋0⦌) (E.theoryIn T)) := by
  rw [evalAt_theoryIn]
  exact ⟨_, h, isEquivalentObj_self _ _⟩

/-- **Every theory in `Fus` has a value at the non-bounding circle**, the finite semisimple category
under a bimodule category over vector spaces. -/
theorem exists_isNonBoundingCircleValue :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      IsSemisimple M.carrier ∧ E.IsNonBoundingCircleValue (E.theoryIn T) M.carrier := by
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete.1
  have h := π₀_mk_end_evalAt E.model_complete.1 T hasEmptyEnds_nonBoundingCircle e
  obtain ⟨M, hM, -, hu⟩ := exists_label_isUnderlyingCategory E e _ (h 0) (h 1)
  refine ⟨M, (mem_fusArrows_homSpaceArrow_iff E.pres FusTests.isFusionCat_vect
    FusTests.isFusionCat_vect M).1 hM, ?_⟩
  unfold FusEmbedding.IsNonBoundingCircleValue IsNonBoundingModel
  rw [evalAt_theoryIn]
  exact hu

end Theories

section Values

variable {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}

section Universe

variable {A : Type w} [Category.{v} A] [Preadditive A] [Linear ℂ A]

/-- A linearly equivalent category is again the value. -/
theorem isNonBoundingCircleValue_of_equivalence {A' : Type w} [Category.{v} A'] [Preadditive A']
    [Linear ℂ A'] (H : A ⥤ A') [H.IsEquivalence] [H.Additive] [H.Linear ℂ]
    (h : E.IsNonBoundingCircleValue F A) : E.IsNonBoundingCircleValue F A' :=
  LoopValuesTests.isUnderlyingCategory_of_equivalence E A H h

/-- Theories in one component have the same values. -/
theorem isNonBoundingCircleValue_of_π₀_mk_eq {F' : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (e : SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) C).core) F = SSet.π₀.mk F')
    (h : E.IsNonBoundingCircleValue F A) : E.IsNonBoundingCircleValue F' A := by
  obtain ⟨u, w, hu, hw, hG⟩ := h
  have hC := E.isPart.1.2 (1 : ℕ)
  exact ⟨u, w, hu, isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hC)
    hw ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hC) _ _).2
      (congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt C (op _) nonBoundingCircle)) e)), hG⟩

end Universe

/-- A bimodule category over vector spaces that is the value at the non-bounding circle is so as a
linear category. -/
theorem isNonBoundingCircleValue_of_isArrowValue
    {Q : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (h : E.IsArrowValue Q ((symmMonoidalFun.evalAt C (op _) nonBoundingCircle).app (op ⦋0⦌) F)) :
    E.IsNonBoundingCircleValue F Q.carrier :=
  isUnderlyingCategory_of_isArrowValue E h

variable {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]

/-- Every value at the non-bounding circle is a finite semisimple abelian category. -/
theorem isSemisimple_of_isNonBoundingCircleValue (h : E.IsNonBoundingCircleValue F A) :
    IsFiniteAbelian ℂ A ∧ IsSemisimple A :=
  CircleValueTests.isSemisimple_of_isUnderlyingCategory h

/-- Non-example: the finitely generated modules over the dual numbers are the value of no theory. -/
theorem not_isNonBoundingCircleValue_dualNumber :
    ¬ E.IsNonBoundingCircleValue F (FGModuleCat.{0} (DualNumber ℂ)) := fun h =>
  FiniteModules.not_isSemisimple_dualNumber ℂ (isSemisimple_of_isNonBoundingCircleValue E h).2

/-- In a 3-category with duals the value is unique up to linear equivalence: it does not depend on
the unit, nor on the 1-morphism over the value at the circle. -/
theorem exists_linear_equivalence_of_isNonBoundingCircleValue (hC : IsFullyDualizableCategory C)
    {A' : Type 1} [Category.{0} A'] [Preadditive A'] [Linear ℂ A']
    (h : E.IsNonBoundingCircleValue F A) (h' : E.IsNonBoundingCircleValue F A') :
    ∃ (H : A ⥤ A') (_ : H.Additive), H.Linear ℂ ∧ H.IsEquivalence := by
  have := (isSemisimple_of_isNonBoundingCircleValue E h).1
  have : Limits.HasFiniteBiproducts A :=
    @Abelian.hasFiniteBiproducts _ _ (IsLocallyFinite.toAbelian ℂ A)
  have := Limits.hasBinaryBiproducts_of_finite_biproducts A
  obtain ⟨u, w, hu, hw, G, hG, hl⟩ := h
  obtain ⟨u', w', hu', hw', G', hG', hl'⟩ := h'
  obtain ⟨T, hT, hm⟩ := exists_comparison_of_isArrowLift E hC hu hu' hw hw'
  have hl'' : E.PreservesScalarMultiples (T ⋙ G') := fun z _ _ η θ hθ =>
    hl' z (T.map η) (T.map θ) (hm z η θ hθ)
  obtain ⟨H, hH, hA, hL⟩ := LoopValuesTests.exists_linear_equivalence_of_hom (G := G) E hl hl''
  exact ⟨H, hA, hL, hH⟩

end Values

/-- The degenerate cell on an object is its identity arrow. -/
theorem idArrow_eq_toZero (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    X.idArrow x =
      (X.map (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌) x := by
  unfold idArrow
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine (congrArg _ (SSet.yonedaEquiv_const _)).trans ?_
  refine (congrArg (fun t : X.obj _ ⟶ _ => t.app (op ⦋0⦌) x) (X.map_comp _ _).symm).trans ?_
  exact congrArg (fun f => (X.map f).app (op ⦋0⦌) x)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The structure maps carry degenerate cells on an object to degenerate cells on it. -/
private theorem map_toZero (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj)
    {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K') :
    (X.map φ).app (op ⦋0⦌) ((X.map (toZero K.unop).op).app (op ⦋0⦌) x) =
      (X.map (toZero K'.unop).op).app (op ⦋0⦌) x := by
  have h : (toZero K.unop).op ≫ φ = (toZero K'.unop).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have h' := congrArg (fun t : X.obj (op (zeroIndex 3)) ⟶ X.obj K' => t.app (op ⦋0⦌) x)
    ((X.map_comp (toZero K.unop).op φ).symm.trans (congrArg X.map h))
  exact h'

/-- The transformation constant at the unit. -/
private def unitTrans (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (e : (D.obj (0 : ℕ)).Obj) : A ⟶ D where
  app m :=
    { app := fun K => SSet.const (Y := (D.obj m).obj K)
        (((D.obj m).map (toZero K.unop).op).app (op ⦋0⦌)
          (objMap (D.map (SegalGamma.unitHom m)) e))
      naturality := fun K K' φ => by
        refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
        exact congrArg SSet.const (map_toZero _ _ φ).symm }
  naturality m m' g := by
    refine NatTrans.ext (funext fun K => ?_)
    have h₁ := congrArg (fun t : D.obj (0 : ℕ) ⟶ D.obj m' => objMap t e)
      ((D.map_comp (SegalGamma.unitHom m) g).symm.trans
        (congrArg D.map (SegalGamma.hom_zero_ext _ (SegalGamma.unitHom m'))))
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((D.map g).naturality (toZero K.unop).op) (op ⦋0⦌))
        (objMap (D.map (SegalGamma.unitHom m)) e)
    have h₃ := congrArg (fun y : (D.obj m').Obj =>
      ((D.obj m').map (toZero K.unop).op).app (op ⦋0⦌) y) h₁
    show (A.map g).app K ≫ SSet.const _ = SSet.const _ ≫ (D.map g).app K
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (h₂.trans h₃).symm

/-- Its values over `⟨1⟩` are the degenerate cells on the unit. -/
private theorem unitTrans_app_one (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (e : (D.obj (0 : ℕ)).Obj)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (((unitTrans A e).app (1 : ℕ)).app K).app (op ⦋0⦌) p =
      ((D.obj (1 : ℕ)).map (toZero K.unop).op).app (op ⦋0⦌)
        (objMap (D.map (SegalGamma.unitHom (1 : ℕ))) e) := by
  let y : ((D.obj (1 : ℕ)).obj K) _⦋0⦌ := ((D.obj (1 : ℕ)).map (toZero K.unop).op).app (op ⦋0⦌)
    (objMap (D.map (SegalGamma.unitHom (1 : ℕ))) e)
  first
  | exact SSet.yonedaEquiv_const y
  | simp [unitTrans, SimplexCategory.const_eq_id]

section Unit

variable (em : (E.embedding.model.obj (0 : ℕ)).Obj)

/-- The unit of the part under a point of the model over `⟨0⟩`. -/
def partUnit : (E.part.obj (1 : ℕ)).Obj :=
  objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) (objMap (E.incl.app (0 : ℕ)) em)

/-- The identity of the unit lies over the value at the non-bounding circle of the theory constant
at the unit. -/
theorem isArrowLift_idHom_unit :
    E.IsArrowLift ((E.part.obj (1 : ℕ)).idHom (partUnit E em))
      ((symmMonoidalFun.evalAt C (op _) nonBoundingCircle).app (op ⦋0⦌)
        (E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ em)))) := by
  show IsEquivalentObj _ _ _
  rw [evalAt_theoryIn, symmMonoidalFun.evalAt_ofNatTrans, unitTrans_app_one]
  let k : (Fin 3 → SimplexCategory)ᵒᵖ := op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))
  have h₁ : (((E.incl.app (1 : ℕ)).app k).app (op ⦋0⦌))
      (((E.model.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌)
        (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) em)) =
      objMap (TensorCat.TCPresentation.homSpaceArrow _ (partUnit E em) (partUnit E em))
        ((E.part.obj (1 : ℕ)).idHom (partUnit E em)) :=
    ((congrArg (fun t : (E.model.obj (1 : ℕ)).obj (op (zeroIndex 3)) ⟶ _ => t.app (op ⦋0⦌)
      (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) em))
        ((E.incl.app (1 : ℕ)).naturality (toZero k.unop).op)).trans
      (congrArg (((E.part.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌))
        (congrArg (fun t => objMap t em) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))))).trans
      ((objMap_homSpaceArrow_idHom _ _).trans (idArrow_eq_toZero _ _)).symm
  exact Eq.subst (motive := fun z => IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌) _ z)
    (congrArg (((E.partι.app (1 : ℕ)).app k).app (op ⦋0⦌)) h₁).symm (isEquivalentObj_self _ _)

/-- Vector spaces are the value of the theory constant at the unit. -/
theorem isNonBoundingCircleValue_vect :
    E.IsNonBoundingCircleValue (E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ em)))
      (FinTensorCat.vect ℂ).carrier := by
  have hx : IsUnitObj E.part (partUnit E em) :=
    ⟨ScalarsTests.isSymmetricMonoidal_part E, _, IsEquivalentObj.refl _ _⟩
  obtain ⟨c, hc⟩ := CircleValueTests.isLoopCategory_vect_of_isUnitObj E hx
  exact ⟨_, _, hx, isArrowLift_idHom_unit E em, c.realize, c.isEquivalence, hc⟩

/-- In a 3-category with duals the values of the theory constant at the unit are exactly the
categories linearly equivalent to that of vector spaces. -/
theorem isNonBoundingCircleValue_unit_iff (hC : IsFullyDualizableCategory C)
    {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A] :
    E.IsNonBoundingCircleValue (E.theoryIn (symmMonoidalFun.ofNatTrans (unitTrans _ em))) A ↔
      ∃ (H : (FinTensorCat.vect ℂ).carrier ⥤ A) (_ : H.Additive), H.Linear ℂ ∧ H.IsEquivalence :=
  ⟨exists_linear_equivalence_of_isNonBoundingCircleValue E hC (isNonBoundingCircleValue_vect E em),
    fun ⟨H, _, _, _⟩ =>
      isNonBoundingCircleValue_of_equivalence E H (isNonBoundingCircleValue_vect E em)⟩

end Unit

end HigherFusion.NonBoundingValueSanity

end
