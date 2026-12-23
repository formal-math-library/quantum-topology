/-
Tests for boundary values in the fully dualizable part and regular boundary values.
-/
import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.BoundaryTheory.Sanity
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.Bordism.Higher.RelativeTheory.Sanity
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusLabels
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.SecondEnd
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar
import Canon.Lemmas.HigherFusion.GappedBoundary.ZeroBimodule
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.SemisimpleSplitting
import Canon.Lemmas.TensorCat.ZeroBimodule

/-!
# Tests for the value at the point against `Fus`

* When `Fus` is its own fully dualizable part, the value in the part is the value at the point.
* A regular boundary value is the image of a 1-morphism of the part, which is the value there.
* The boundary theory constant at the unit of `Fus` has as value the regular module of `Vect`.
* The value in the part is one class of 1-morphisms, up to equivalence in `C`, and not every
  1-morphism: the zero bimodule category on `Vect` is not the value of the theory constant at
  the unit.
* Regularity only depends on the value at the point, up to equivalence of 1-morphisms.
* The bulk of a regular boundary theory of `Φ` is `Φ` at the point.
* No boundary theory has the zero category as regular value, and only fusion categories are
  regular values: a rigid finite tensor category Morita equivalent to a fusion category is one,
  and none has the bimodules over the dual numbers as underlying category.
* The regular value of a category is unique up to equivalence and is the image of the category
  acting on itself; a boundary theory whose value is the zero bimodule category is not regular.
* In constant spaces a constant theory has the identities of the points equivalent to it as values,
  along the identity, and no others; a regular value needs a regular module and the value itself.
* Of two endomorphisms of one object one may be the value and the other not.
* A regular value of a category runs from vector spaces to it and not back.
-/

namespace HigherFusion.BoundaryLiftSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  CobordismProgram HigherBord TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

open scoped TensorProduct MonoidalRightAction

section Constant

/-- Along the identity the value is the value at the point. -/
theorem isBoundaryValueAlong_id_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) {a b : (C.obj (1 : ℕ)).Obj}
    (f : ((C.obj (1 : ℕ)).homSpace a b).Obj) :
    IsBoundaryValueAlong (𝟙 C) Zb f ↔ IsBoundaryValue Zb f :=
  iff_of_eq (congrArg (fun g => IsBoundaryValue Zb g)
    (congrArg (fun φ => objMap φ f) (homSpaceMap_id (C.obj (1 : ℕ)) a b)))

/-- Along the identity a theory constant at one of two points has not the identity of the other as
value. -/
theorem exists_not_isBoundaryValueAlong :
    ∃ v w : Bool, ¬ IsBoundaryValueAlong (𝟙 (constSSetGamma 3 (discrete.obj Bool)))
      (symmMonoidalFun.constObj (freeBoundaryBord 2) (K := discrete.obj Bool) v)
      ((NUpleSimplicialSpace.const 3 (discrete.obj Bool)).idHom w) := by
  obtain ⟨v, w, h⟩ := BoundaryTheorySanity.exists_not_isBoundaryValue 2
  exact ⟨v, w, fun h' => h ((isBoundaryValueAlong_id_iff _ _).1 h')⟩

/-- The edges of a simplicial set as arrows: the levels are discrete and depend on the first
direction only. -/
def edgeSpace (K : SSet.{0}) : NUpleSimplicialSpace.{0} 3 :=
  (Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ K ⋙ discrete

/-- The degenerate simplex at a vertex. -/
def degenerateAt {K : SSet.{0}} (v : K _⦋0⦌) (m : SimplexCategoryᵒᵖ) : K.obj m :=
  K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v

/-- Structure maps keep the degenerate simplices. -/
theorem map_degenerateAt {K : SSet.{0}} (v : K _⦋0⦌) {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') :
    K.map f (degenerateAt v m) = degenerateAt v m' := by
  rw [degenerateAt, ← ConcreteCategory.comp_apply, ← K.map_comp]
  exact congrArg (fun g => K.map g v) (Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _))

/-- The transformation with all values degenerate at one vertex. -/
noncomputable def vertexTrans {K : SSet.{0}} (v : K _⦋0⦌) :
    freeBoundaryBord 2 ⟶ (Functor.const SegalGamma).obj (edgeSpace K) where
  app := fun j =>
    { app := fun m => SSet.const
        (Y := discrete.obj (K.obj (op (m.unop 0)))) (degenerateAt v (op (m.unop 0)))
      naturality := fun m m' f => by
        ext n x
        exact (map_degenerateAt v (f.unop 0).op).symm }
  naturality := fun _ _ _ => by
    ext _ _ _
    rfl

/-- The symmetric monoidal functor with all values degenerate at one vertex. -/
noncomputable def vertexTheory {K : SSet.{0}} (v : K _⦋0⦌) :
    (symmMonoidalFun (freeBoundaryBord 2) ((Functor.const SegalGamma).obj (edgeSpace K))).Obj :=
  symmMonoidalFun.ofNatTrans (vertexTrans v)

/-- The arrows of the space are the edges, and equivalent only when they are equal. -/
theorem eq_of_isEquivalentObj_edge {K : SSet.{0}}
    {e e' : ((edgeSpace K).curry _⦋1⦌).Obj}
    (h : IsEquivalentObj ((edgeSpace K).curry _⦋1⦌) e e') :
    (e : K _⦋1⦌) = e' := by
  let φ : (edgeSpace K).curry _⦋1⦌ ⟶ const 2 (discrete.obj (K _⦋1⦌)) :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => (Category.comp_id _).trans
        (((congrArg discrete.map (K.map_id (op ⦋1⦌))).trans (discrete.map_id _)).trans
          (Category.id_comp _).symm) }
  have h' := IsEquivalentObj.π₀_mk_eq_of_const 2 _ (h.map φ)
  exact (π₀DiscreteEquiv_mk _).symm.trans
    ((congrArg (π₀DiscreteEquiv _) h').trans (π₀DiscreteEquiv_mk _))

/-- The value of that functor at the point is the degenerate edge. -/
theorem isBoundaryValue_vertexTheory_iff {K : SSet.{0}} (v : K _⦋0⦌) {a b : (edgeSpace K).Obj}
    (f : ((edgeSpace K).homSpace a b).Obj) :
    IsBoundaryValue (C := (Functor.const SegalGamma).obj (edgeSpace K)) (vertexTheory v) f ↔
      (objMap (homSpaceArrow (edgeSpace K) a b) f : K _⦋1⦌) = degenerateAt v (op ⦋1⦌) := by
  have he := MonoidalFunSanity.evalAt_ofNatTrans (vertexTrans v) (op (arrowIndex 2))
    (halfInterval 2)
  constructor
  · exact fun h => (eq_of_isEquivalentObj_edge h).symm.trans he
  · intro h
    exact (congrArg (IsEquivalentObj ((edgeSpace K).curry _⦋1⦌) _) (h.trans he.symm)).mpr
      (IsEquivalentObj.refl _ _)

/-- An edge between equal vertices gives an arrow of the space. -/
theorem exists_arrow {K : SSet.{0}} [Subsingleton (K _⦋0⦌)] (v : K _⦋0⦌) (e : K _⦋1⦌) :
    ∃ f : ((edgeSpace K).homSpace (v : (edgeSpace K).Obj) v).Obj,
      (objMap (homSpaceArrow (edgeSpace K) _ _) f : K _⦋1⦌) = e := by
  obtain ⟨f, hf⟩ := exists_homSpaceArrow_eq_of_ends (edgeSpace K) e
    (Fin.cons (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) fun _ => 𝟙 _)
    (Fin.cons (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) fun _ => 𝟙 _) rfl rfl
  have key : ∀ (x y : (edgeSpace K).Obj) (f : ((edgeSpace K).homSpace x y).Obj),
      (objMap (homSpaceArrow (edgeSpace K) x y) f : K _⦋1⦌) = e →
      ∃ f : ((edgeSpace K).homSpace (v : (edgeSpace K).Obj) v).Obj,
        (objMap (homSpaceArrow (edgeSpace K) _ _) f : K _⦋1⦌) = e := by
    intro x y f hf
    obtain rfl : x = v := Subsingleton.elim (α := K _⦋0⦌) x v
    obtain rfl : y = x := Subsingleton.elim (α := K _⦋0⦌) y x
    exact ⟨f, hf⟩
  exact key _ _ f hf

/-- Of two endomorphisms of one object one may be the value of a theory and the other not: the value
is a 1-morphism, not the pair of its ends. -/
theorem exists_isBoundaryValueAlong_and_not :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
      (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) (a b : (C.obj (1 : ℕ)).Obj)
      (f g : ((C.obj (1 : ℕ)).homSpace a b).Obj),
      IsBoundaryValueAlong (𝟙 C) Zb f ∧ ¬ IsBoundaryValueAlong (𝟙 C) Zb g := by
  let M := Multiplicative (ZMod 2)
  let K : SSet.{0} := nerve (SingleObj M)
  have : Subsingleton (K _⦋0⦌) :=
    ⟨fun x y => ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)⟩
  let v : K _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star M)
  let e : K _⦋1⦌ := ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
    (Multiplicative.ofAdd (1 : ZMod 2) : M)
  have he : e ≠ degenerateAt v (op ⦋1⦌) := fun h => by
    have h1 := congrArg (fun F : ComposableArrows (SingleObj M) 1 => (show M from F.map' 0 1)) h
    exact absurd h1 (by decide)
  obtain ⟨f, hf⟩ := exists_arrow v (degenerateAt v (op ⦋1⦌))
  obtain ⟨g, hg⟩ := exists_arrow v e
  exact ⟨(Functor.const SegalGamma).obj (edgeSpace K), vertexTheory v, v, v, f, g,
    (isBoundaryValueAlong_id_iff _ _).2 ((isBoundaryValue_vertexTheory_iff v f).2 hf),
    fun h => he (hg.symm.trans ((isBoundaryValue_vertexTheory_iff v g).1
      ((isBoundaryValueAlong_id_iff _ _).1 h)))⟩

/-- With values in an interval a constant theory has the identities of both ends as values: values
are read up to equivalence. -/
theorem isBoundaryValueAlong_interval (v w : (Δ[1] : SSet.{0}) _⦋0⦌) :
    IsBoundaryValueAlong (𝟙 (constSSetGamma 3 (Δ[1] : SSet.{0})))
      (symmMonoidalFun.constObj (freeBoundaryBord 2) v)
      ((NUpleSimplicialSpace.const 3 (Δ[1] : SSet.{0})).idHom w) := by
  refine (isBoundaryValueAlong_id_iff _ _).2 ?_
  refine (iff_of_eq (congrArg₂ (IsEquivalentObj ((NUpleSimplicialSpace.curry
      (NUpleSimplicialSpace.const 3 (Δ[1] : SSet.{0}))).obj (op ⦋1⦌)))
    (symmMonoidalFun.evalAt_constObj (freeBoundaryBord 2) v (op (arrowIndex 2)) (halfInterval 2))
    (ColouredPointSanity.arrowVertex_idHom_const _ w))).2 ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases i <;> fin_cases j
  · exact IsEquivalentObj.refl _ _
  · exact isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.mk
      (SSet.stdSimplex.edge 1 0 1 (by decide))
      (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)
      (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)⟩
  · exact isEquivalentObj_symm (isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.mk
      (SSet.stdSimplex.edge 1 0 1 (by decide))
      (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)
      (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)⟩)
  · exact IsEquivalentObj.refl _ _

/-- Where only zero bimodules count as values, no theory is regular for vector spaces. -/
theorem not_isRegularValue_vect_of_isZero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    ¬ IsRegularValue (fun {_ _} M _ => ∀ m : M.carrier, Limits.IsZero m) Zb
      (FinTensorCat.vect ℂ) := by
  rintro ⟨x, y, f, M, -, hM, hz⟩
  obtain ⟨m, hm⟩ := FusTests.exists_not_isZero_of_isRegularModule
    ⟨TensorCat.fgModuleCat_isMultifusion, TensorCat.Witnesses.fgModuleCat_not_isZero_unit⟩ hM
  exact hm (hz m)

/-- Regular values see the action of the category: where only bimodules on which some nonzero
endomorphism of the unit acts as zero count as values, two copies of vector spaces have none,
though such a bimodule has the same underlying category. -/
theorem not_isRegularValue_of_kills_unit {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    ¬ IsRegularValue (fun {_ Ψ} M _ => ∃ p : 𝟙_ Ψ.carrier ⟶ 𝟙_ Ψ.carrier,
        p ≠ 0 ∧ ∀ m : M.carrier, m ⊴ᵣ p = 0) Zb (CommModules.commAlg ℂ (ℂ × ℂ)) := by
  rintro ⟨x, y, f, M, -, hM, p, hp, h⟩
  exact hp (FusTests.eq_zero_of_isRegularModule hM p h)

/-- Where only the identity of one of two points counts as a value, some theory is not regular. -/
theorem exists_not_isRegularValue_point :
    ∃ v w : Bool, ¬ IsRegularValue (C := constSSetGamma 3 (discrete.obj Bool))
      (fun {_ _} _ p => p = (objMap
        (homSpaceArrow (NUpleSimplicialSpace.const 3 (discrete.obj Bool))
          (w : (NUpleSimplicialSpace.const 3 (discrete.obj Bool)).Obj) w)
        ((NUpleSimplicialSpace.const 3 (discrete.obj Bool)).idHom w) :
          ((NUpleSimplicialSpace.const 3 (discrete.obj Bool)).curry _⦋1⦌).Obj))
      (symmMonoidalFun.constObj (freeBoundaryBord 2) (K := discrete.obj Bool) v)
      (FinTensorCat.vect ℂ) := by
  obtain ⟨v, w, h⟩ := BoundaryTheorySanity.exists_not_isBoundaryValue 2
  refine ⟨v, w, ?_⟩
  rintro ⟨x, y, f, M, hf, -, he⟩
  exact h (Eq.subst (motive := fun p => IsEquivalentObj _ _ p) he hf)

/-- The regular value of `Φ` runs from vector spaces to `Φ` and not back: where the bimodules whose
first category has a unit with no idempotent endomorphism besides `0` and `1` count as values, two
copies of vector spaces, whose own unit has more, have one. -/
theorem exists_isRegularValue_from_vect :
    ∃ v : Bool, IsRegularValue (C := constSSetGamma 3 (discrete.obj Bool))
      (fun {Φ _} _ _ => ∀ p : 𝟙_ Φ.carrier ⟶ 𝟙_ Φ.carrier, p ≫ p = p → p = 0 ∨ p = 𝟙 _)
      (symmMonoidalFun.constObj (freeBoundaryBord 2) (K := discrete.obj Bool) v)
      (CommModules.commAlg ℂ (ℂ × ℂ)) := by
  have : SSet.KanComplex (discrete.obj Bool) := discrete_kanComplex _
  refine ⟨true, _, _, (NUpleSimplicialSpace.const 3 (discrete.obj Bool)).idHom true,
    regularFromVect _, (BoundaryTheorySanity.isBoundaryValue_constObj_iff _ _).2 rfl,
    FusTests.isRegularModule_regularFromVect _, fun p hp => ?_⟩
  change (𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ)) at p
  let l (q : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ)) : ℂ →ₗ[ℂ] ℂ := q.hom.hom
  have h1 : l p (l p 1) = l p 1 := congrArg (fun q => l q 1) hp
  have h2 : l p 1 * l p 1 = l p 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact h1
  have key : ∀ q, l p 1 = l q 1 → p = q := fun q hq =>
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring hq))
  exact (IsIdempotentElem.iff_eq_zero_or_one.1 h2).imp (key 0) (key (𝟙 _))

end Constant

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- When `Fus` is its own fully dualizable part, the value in the part is the value at the
point. -/
theorem isPartBoundaryValue_selfEmbedding_iff (h : IsFullyDualizableCategory (fusGamma P))
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) (fusGamma P)).Obj)
    {a b : ((fusGamma P).obj (1 : ℕ)).Obj}
    (f : (((fusGamma P).obj (1 : ℕ)).homSpace a b).Obj) :
    (FusTests.selfEmbedding P h).IsPartBoundaryValue Zb f ↔ IsBoundaryValue Zb f :=
  iff_of_eq (congrArg (fun g => IsBoundaryValue Zb g)
    (congrArg (fun φ => objMap φ f) (homSpaceMap_id ((fusGamma P).obj (1 : ℕ)) a b)))

/-- The levels over `⟨0⟩` of a symmetric monoidal 3-category are connected. -/
theorem π₀_mk_zero_eq (hA : IsSymmetricMonoidal A) (e e' : (A.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk e = SSet.π₀.mk e' := by
  refine (hA.2 0 (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_)
  exact Limits.Pi.hom_ext _ _ fun i => i.elim0

/-- A functor constant at the unit cells of an object of `C⟨0⟩` sends every cell to the degenerate
cell on the image of that object under the morphism `⟨0⟩ ⟶ ⟨1⟩`. -/
theorem exists_evalAt_eq_of_eq_unitObj {n : ℕ} {B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {Z : (symmMonoidalFun B C).Obj}
    (hZ : ∃ u : (C.obj (0 : ℕ)).Obj, Z = symmMonoidalFun.unitObj B C u) :
    ∃ u : (C.obj (0 : ℕ)).Obj, ∀ (k : (Fin n → SimplexCategory)ᵒᵖ)
      (p : ((B.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) Z =
        ((C.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) (objMap (C.map unitMorphism) u) := by
  obtain ⟨u, rfl⟩ := hZ
  refine ⟨u, fun k p => ?_⟩
  open TrivialTheorySanity in
  rw [symmMonoidalFun.evalAt_unitObj, unitCell_eq_map_toZero, unitCell_zeroIndex,
    TrivialTheorySanity.unitMorphism_eq]

/-- The boundary theory constant at the unit of `Fus` has the identity of the unit as value in
the part, and this is the regular module of vector spaces: both conditions hold of an actual
theory. -/
theorem unitTheory_isRegularBoundaryValue (h : IsFullyDualizableCategory (fusGamma P)) :
    (∃ (a : ((fusGamma P).obj (1 : ℕ)).Obj),
        (FusTests.selfEmbedding P h).IsPartBoundaryValue (unitTheory (freeBoundaryBord 2) h.1)
          (((fusGamma P).obj (1 : ℕ)).idHom a)) ∧
      (FusTests.selfEmbedding P h).IsRegularBoundaryValue
        (unitTheory (freeBoundaryBord 2) h.1) (FinTensorCat.vect ℂ) := by
  obtain ⟨u, hu⟩ := exists_evalAt_eq_of_eq_unitObj (B := freeBoundaryBord 2) (C := fusGamma P)
    (Z := unitTheory (freeBoundaryBord 2) h.1) ⟨_, rfl⟩
  let x : ((fusGamma P).obj (1 : ℕ)).Obj := objMap ((fusGamma P).map unitMorphism) u
  have hv : IsBoundaryValue (unitTheory (freeBoundaryBord 2) h.1)
      (((fusGamma P).obj (1 : ℕ)).idHom x) := by
    unfold IsBoundaryValue
    rw [objMap_homSpaceArrow_idHom, ← FusTests.map_toZero_eq_idArrow, hu]
    exact IsEquivalentObj.refl _ _
  refine ⟨⟨x, (isPartBoundaryValue_selfEmbedding_iff P h _ _).2 hv⟩,
    x, x, _, FinBimodCat.regular _, hv, FusTests.isRegularModule_regular_vect, ?_⟩
  have hA := isCompleteNFoldSegal_arrows P.complete
  obtain ⟨-, e, he⟩ := P.obj_vect
  have hx : SSet.π₀.mk (objMap ((fusGamma.ι P).app (1 : ℕ)) x) =
      SSet.π₀.mk (P.obj (FinTensorCat.vect ℂ)) := by
    refine Eq.trans ?_ ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he)
    rw [← TrivialTheorySanity.unitMorphism_eq]
    exact congrArg (SSet.mapπ₀ ((A.map unitMorphism).app (op (zeroIndex 3))))
      (π₀_mk_zero_eq P.monoidal.1 (objMap ((fusGamma.ι P).app (0 : ℕ)) u) e)
  let K := (consFunctor 2).obj (⦋1⦌, zeroIndex 2)
  refine ⟨(((fusGamma P).obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌) x, ?_, ?_⟩
  · change IsEquivalentObj ((A.obj (1 : ℕ)).curry _⦋1⦌)
      (((A.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌)
        (objMap ((fusGamma.ι P).app (1 : ℕ)) x))
      (objMap (homSpaceArrow _ (P.obj (FinTensorCat.vect ℂ)) (P.obj (FinTensorCat.vect ℂ)))
        (P.one (FinBimodCat.regular _)))
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal hA
      (FusTests.isEquivalentObj_degenerate P.complete hx (toZero K).op) ?_
    rw [FusTests.map_toZero_eq_idArrow, ← objMap_homSpaceArrow_idHom]
    exact IsEquivalentObj.map _ (isEquivalentObj_symm (P.one_regular _))
  · rw [objMap_homSpaceArrow_idHom, ← FusTests.map_toZero_eq_idArrow]
    exact IsEquivalentObj.refl _ _

/-- An end of the cell under an arrow is joined to the source or to the target. -/
theorem π₀_mk_end {X : NUpleSimplicialSpace.{0} 3} {x y : X.Obj} (f : (X.homSpace x y).Obj)
    (e : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2)) (i : Fin 2)
    (he : e 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ i) :
    SSet.π₀.mk ((X.map e.op).app (op ⦋0⦌) (objMap (homSpaceArrow X x y) f)) =
      SSet.π₀.mk (if i = 0 then x else y) := by
  let θ : (consFunctor 2).obj (⦋0⦌, zeroIndex 2) ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
    (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      ((⦋0⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 2))
  let ι : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    fun _ => SimplexCategory.const _ _ 0
  have hd : ι ≫ toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) = 𝟙 _ :=
    funext fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  have hε : e = ι ≫ θ := funext fun j => by
    induction j using Fin.cases with
    | zero =>
      rw [he]
      exact ((congrArg (· ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (Subsingleton.elim
        (α := ⦋0⦌ ⟶ ⦋0⦌) (ι 0) (𝟙 _))).trans (Category.id_comp _)).symm
    | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  subst hε
  refine (congrArg SSet.π₀.mk (congrArg (fun t : X.obj (op ((consFunctor 2).obj
      (⦋1⦌, zeroIndex 2))) ⟶ X.obj (op (zeroIndex 3)) =>
      t.app (op ⦋0⦌) (objMap (homSpaceArrow X x y) f)) (X.map_comp θ.op ι.op))).trans
    ((SSet.mapπ₀_mk _ _).symm.trans ?_)
  fin_cases i
  · refine (congrArg (SSet.mapπ₀ (X.map ι.op))
      (X.π₀_mk_source_homSpaceFst x y (zeroIndex 2) f)).trans ?_
    rw [SSet.mapπ₀_mk, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← X.map_comp,
      ← op_comp, hd, op_id, X.map_id]
    rfl
  · refine (congrArg (SSet.mapπ₀ (X.map ι.op))
      (X.π₀_mk_target_homSpaceFst x y (zeroIndex 2) f)).trans ?_
    rw [SSet.mapπ₀_mk, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← X.map_comp,
      ← op_comp, hd, op_id, X.map_id]
    rfl

/-- An endomorphism of `⟨1⟩` is the identity or factors through `⟨0⟩`. -/
theorem gamma_end_eq (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :
    g = 𝟙 _ ∨ ∃ z : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ), g = z ≫ SegalGamma.unitHom _ := by
  rcases Fin.exists_fin_two.1 ⟨g.hom.toFun (1 : Fin 2), rfl⟩ with h | h
  · refine Or.inr ⟨SegalGamma.ofFun (m' := 0) ![0], ?_⟩
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j
    · exact g.hom.map_point.trans rfl
    · exact h
  · refine Or.inl ?_
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j
    · exact g.hom.map_point
    · exact h

/-- An endomorphism of the index `(1, 0, 0)` is the identity or degenerates an end. -/
theorem index_end_eq (φ : (consFunctor 2).obj (⦋1⦌, zeroIndex 2) ⟶
      (consFunctor 2).obj (⦋1⦌, zeroIndex 2)) :
    φ = 𝟙 _ ∨ ∃ e, φ = toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)) ≫ e := by
  let φ₀ : ⦋1⦌ ⟶ ⦋1⦌ := φ 0
  have hsucc : ∀ ψ : (consFunctor 2).obj (⦋1⦌, zeroIndex 2) ⟶
      (consFunctor 2).obj (⦋1⦌, zeroIndex 2), ∀ j : Fin 2, φ j.succ = ψ j.succ := fun ψ j =>
    Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  have hext : ∀ ψ, φ 0 = ψ 0 → φ = ψ := fun ψ h => funext fun j => by
    induction j using Fin.cases with
    | zero => exact h
    | succ j => exact hsucc ψ j
  by_cases h : φ₀.toOrderHom 0 = φ₀.toOrderHom 1
  · refine Or.inr ⟨fun j => SimplexCategory.const _ _ (Fin.cases
      (motive := fun j => Fin (((consFunctor 2).obj (⦋1⦌, zeroIndex 2) j).len + 1))
      (φ₀.toOrderHom 0) (fun _ => 0) j), hext _ ?_⟩
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
    fin_cases k
    · rfl
    · exact h.symm
  · refine Or.inl (hext _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))))
    have hle : φ₀.toOrderHom 0 ≤ φ₀.toOrderHom 1 := φ₀.toOrderHom.monotone (Fin.zero_le _)
    have h0 : φ₀.toOrderHom 0 = 0 ∧ φ₀.toOrderHom 1 = 1 := by
      revert h hle
      generalize φ₀.toOrderHom 0 = a
      generalize φ₀.toOrderHom 1 = b
      revert a b
      decide
    fin_cases k
    · exact h0.1
    · exact h0.2

/-- The 1-morphism of a semisimple bimodule category between vector spaces and themselves is one
of `Fus`. -/
theorem mem_fusGamma_arrow (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))
    (hM : IsSemisimple M.carrier) :
    objMap (homSpaceArrow _ (P.obj (FinTensorCat.vect ℂ)) (P.obj (FinTensorCat.vect ℂ))) (P.one M) ∈
      (subGammaLevel A {x | ∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ) x}
        (fusArrows P) (1 : ℕ) (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))).obj (op ⦋0⦌) := by
  intro g v
  obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  simp only [CategoryTheory.Functor.map_id]
  let u := P.obj (FinTensorCat.vect ℂ)
  obtain ⟨hA, w, hw⟩ := P.obj_vect
  have hu : SSet.π₀.mk (gammaBase A w (1 : ℕ)) = SSet.π₀.mk u :=
    (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 hw
  -- through `⟨0⟩` everything is joined to the degenerate unit
  have hzero : ∀ (z : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ))
      (L : (Fin 3 → SimplexCategory)ᵒᵖ) (t : ((A.obj (1 : ℕ)).obj L) _⦋0⦌),
      SSet.π₀.mk (((A.map (z ≫ SegalGamma.unitHom (1 : ℕ))).app L).app (op ⦋0⦌) t) =
        SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero L.unop).op).app (op ⦋0⦌) u) := fun z L t => by
    have hc : SSet.π₀.mk (((A.map z).app L).app (op ⦋0⦌) t) =
        SSet.π₀.mk (((A.obj (0 : ℕ)).map (toZero L.unop).op).app (op ⦋0⦌) w) := by
      refine (hA.2 0 L).bijective_mapπ₀.1 ?_
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_)
      exact Limits.Pi.hom_ext _ _ fun i => i.elim0
    rw [A.map_comp, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ← SSet.mapπ₀_mk, hc, SSet.mapπ₀_mk]
    refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
      ((A.obj (1 : ℕ)).map (toZero L.unop).op)) hu).trans (SSet.mapπ₀_mk _ _)))
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) w)
      ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero L.unop).op))
  -- the two ends
  have hend : ∀ e : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2),
      SSet.π₀.mk (((A.obj (1 : ℕ)).map e.op).app (op ⦋0⦌)
        (objMap (homSpaceArrow _ u u) (P.one M))) = SSet.π₀.mk u := fun e => by
    obtain ⟨i, hi⟩ : ∃ i, e 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
      ⟨_, SimplexCategory.eq_const_of_zero (e 0)⟩
    exact (π₀_mk_end _ e i hi).trans (congrArg SSet.π₀.mk (ite_self u))
  have hq : ∀ t : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj,
      SSet.π₀.mk t = SSet.π₀.mk (((A.obj (1 : ℕ)).map
        (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌) u) →
      t ∈ fusArrows P := fun t ht => by
    refine ⟨_, _, FinBimodCat.regular _, FusTests.isFusionCat_vect, FusTests.isFusionCat_vect,
      fgModuleCat_isSemisimple, ?_⟩
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_arrows P.complete) _ _).2 (Eq.trans ?_ ht.symm)
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_arrows P.complete) _ _).1 ?_
    rw [FusTests.map_toZero_eq_idArrow, ← objMap_homSpaceArrow_idHom]
    exact IsEquivalentObj.map _ (P.one_regular _)
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · refine ⟨_, FusTests.isFusionCat_vect,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 ?_⟩
    rcases gamma_end_eq g with rfl | ⟨z, rfl⟩
    · rw [A.map_id]
      exact (hend φ.unop).symm
    · refine ((hzero z _ _).trans (congrArg SSet.π₀.mk ?_)).symm
      rw [show toZero (zeroIndex 3) = 𝟙 _ from
        funext fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _, op_id, (A.obj _).map_id]
      rfl
  · rcases gamma_end_eq g with rfl | ⟨z, rfl⟩
    · rw [A.map_id]
      rcases index_end_eq φ.unop with hφ | ⟨e, hφ⟩
      · obtain rfl : φ = 𝟙 _ := Quiver.Hom.unop_inj hφ
        rw [(A.obj _).map_id]
        exact ⟨_, _, M, FusTests.isFusionCat_vect, FusTests.isFusionCat_vect, hM,
          IsEquivalentObj.refl _ _⟩
      · refine hq _ ?_
        obtain rfl : φ = e.op ≫ (toZero _).op := Quiver.Hom.unop_inj hφ
        refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
          ((A.obj (1 : ℕ)).map (toZero _).op)) (hend e)).trans (SSet.mapπ₀_mk _ _)))
        exact congrArg SSet.π₀.mk (congrArg (fun t : (A.obj (1 : ℕ)).obj (op ((consFunctor 2).obj
            (⦋1⦌, zeroIndex 2))) ⟶ (A.obj (1 : ℕ)).obj (op ((consFunctor 2).obj
            (⦋1⦌, zeroIndex 2))) =>
            t.app (op ⦋0⦌) (objMap (homSpaceArrow _ u u) (P.one M)))
          ((A.obj (1 : ℕ)).map_comp e.op (toZero _).op))
    · exact hq _ (hzero z _ _)

/-- In a presentation the 1-morphism of the zero bimodule category from vector spaces to
themselves is joined to no identity. -/
theorem π₀_mk_one_zero_ne (w : (A.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk (objMap (homSpaceArrow _ (P.obj (FinTensorCat.vect ℂ))
        (P.obj (FinTensorCat.vect ℂ)))
      (P.one (FinBimodCat.zero (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)))) ≠
    SSet.π₀.mk (idArrow (A.obj (1 : ℕ)) w) := by
  intro h
  let X := A.obj (1 : ℕ)
  let u := P.obj (FinTensorCat.vect ℂ)
  let e : (mapSpace X.zeroSlice (X.objZero u) (X.objZero u)) _⦋0⦌ :=
    P.one (FinBimodCat.zero (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))
  have hK : ∀ m : ℕ, SSet.KanComplex (X.zeroSlice _⦋m⦌) :=
    (isCompleteSegalSpace_zeroSlice P.complete).1.1
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, he⟩ :=
    mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm e)
  have ha : objMap (homSpaceArrow X u u) (P.one (FinBimodCat.zero _ _)) = a := by
    have e' : e = SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice a p q hp₀ hp₁ hq₀ hq₁) :=
      (SSet.yonedaEquiv.apply_symm_apply e).symm.trans (congrArg SSet.yonedaEquiv he)
    refine (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) e').trans ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [mapSpace.pathPoint, hoPullback.mk_fst, SSet.yonedaEquiv_const]
  rw [ha] at h
  have hinv : IsInvertible X.zeroSlice a :=
    (isInvertible_congr_of_π₀_mk_eq hK h).2 (by
      rw [show idArrow X w = (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero w) from
        (congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _)]
      exact isInvertible_degenerate X.zeroSlice _)
  obtain ⟨⟨g, hg⟩, -⟩ := (isInvertible_iff_pathPoint X.zeroSlice hK a p q hp₀ hp₁ hq₀ hq₁).1 hinv
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective g
  obtain ⟨t, h1, h2, h3⟩ := hg
  have he' : SSet.π₀.mk (SSet.yonedaEquiv
      (mapSpace.pathPoint X.zeroSlice a p q hp₀ hp₁ hq₀ hq₁)) = SSet.π₀.mk e :=
    congrArg SSet.π₀.mk ((congrArg SSet.yonedaEquiv he).symm.trans (Equiv.apply_symm_apply _ _))
  have hiff := fun x y => isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace P.complete x y)
  have hc : IsCompositeArrow X (x := u) (y := u) (z := u)
      (P.one (FinBimodCat.zero (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))) b (X.idHom u) :=
    ⟨t, (hiff _ _ _ _).2 (h1.trans he'), (hiff _ _ _ _).2 h2,
      (hiff _ _ _ _).2 (h3.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint u)).symm)⟩
  obtain ⟨N, hN⟩ := P.one_essSurj (C := FinTensorCat.vect ℂ) (D := FinTensorCat.vect ℂ) b
  have hc' := hc.of_isEquivalentObj P.complete (IsEquivalentObj.refl _ _) hN.symm
    (P.one_regular _).symm
  let U := FinBimodCat.zero (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)
  obtain ⟨ε⟩ := P.one_equiv_iff.1 (isEquivalentObj_of_isCompositeArrow_of_complete
    P.complete (P.one_composite (Q := FinBimodCat.zero _ _)
      { functor := FinBimodCat.zeroBalanced U N
        isRelativeDeligneProduct :=
          FinBimodCat.isRelativeDeligneProduct_zeroBalanced U N (Or.inl FinBimodCat.zero_isZero)
        leftLinear := (FinBimodCat.zeroLineators U N).leftLinear
        rightLinear := (FinBimodCat.zeroLineators U N).rightLinear
        isBimoduleBalanced := (FinBimodCat.zeroLineators U N).isBimoduleBalanced }) hc')
  exact TensorCat.Witnesses.fgModuleCat_not_isZero_unit (k := ℂ)
    (isZero_of_equivalence ε FinBimodCat.zero_isZero (𝟙_ (FGModuleCat.{0} ℂ)))

/-- A 1-morphism of the part that is not the value: for the theory constant at the unit of `Fus`,
the zero bimodule category from vector spaces to themselves. -/
theorem exists_not_isPartBoundaryValue (h : IsFullyDualizableCategory (fusGamma P)) :
    ∃ (a b : ((fusGamma P).obj (1 : ℕ)).Obj)
      (f : (((fusGamma P).obj (1 : ℕ)).homSpace a b).Obj),
      ¬ (FusTests.selfEmbedding P h).IsPartBoundaryValue
        (unitTheory (freeBoundaryBord 2) h.1) f := by
  obtain ⟨⟨x, hx⟩, -⟩ := unitTheory_isRegularBoundaryValue P h
  let U := FinBimodCat.zero (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)
  have hU : IsSemisimple U.carrier :=
    ⟨fun m => isSemisimpleObject_of_isZero (FinBimodCat.zero_isZero m)⟩
  let z : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj :=
    ⟨_, mem_fusGamma_arrow P U hU⟩
  obtain ⟨a, b, f, hf⟩ := exists_homSpaceArrow_eq ((fusGamma P).obj (1 : ℕ)) z
  refine ⟨a, b, f, fun hv => ?_⟩
  have h1 := (isPartBoundaryValue_selfEmbedding_iff P h _ _).1 hx
  have h2 := (isPartBoundaryValue_selfEmbedding_iff P h _ _).1 hv
  have e := isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows (h.1.2 (1 : ℕ))) (isEquivalentObj_symm h2) h1
  rw [hf, objMap_homSpaceArrow_idHom, ← FusTests.map_toZero_eq_idArrow] at e
  refine π₀_mk_one_zero_ne P (objMap ((fusGamma.ι P).app (1 : ℕ)) x)
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete)
      _ _).1 (IsEquivalentObj.map
        ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) e)).trans ?_)
  rw [← FusTests.map_toZero_eq_idArrow]
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A regular boundary value is the image of a 1-morphism of the fully dualizable part, which is
then the value there. -/
theorem exists_isPartBoundaryValue_of_regular
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (h : E.IsRegularBoundaryValue Zb Φ) :
    ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj),
      E.IsPartBoundaryValue Zb f := by
  obtain ⟨x, y, f, M, hf, -, a', -, ha'⟩ := h
  obtain ⟨a, b, g, hg⟩ := exists_homSpaceArrow_eq (E.part.obj (1 : ℕ))
    (objMap ((curryMap (E.incl.app (1 : ℕ))).app (op ⦋1⦌)) a')
  refine ⟨a, b, g, ?_⟩
  have he : objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) g) =
      objMap ((curryMap ((E.incl ≫ E.partι).app (1 : ℕ))).app (op ⦋1⦌)) a' := by
    refine (congrArg (fun φ => objMap φ g)
      (SplitBar.homSpaceMap_comp_homSpaceArrow (E.partι.app (1 : ℕ)) a b)).trans ?_
    exact congrArg (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))) hg
  unfold FusEmbedding.IsPartBoundaryValue IsBoundaryValueAlong IsBoundaryValue
  rw [he]
  exact isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows (E.isPart.1.2 _)) hf (isEquivalentObj_symm ha')

/-- The value in the part is determined up to equivalence in `C`, and each 1-morphism of the part
with equivalent image is a value. -/
theorem isPartBoundaryValue_iff_of_isPartBoundaryValue
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {a b a' b' : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} (h : E.IsPartBoundaryValue Zb f)
    (f' : ((E.part.obj (1 : ℕ)).homSpace a' b').Obj) :
    E.IsPartBoundaryValue Zb f' ↔ IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌)
      (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) (objMap (homSpaceArrow _ a b) f))
      (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ a' b') f')) := by
  have hC := isCompleteNFoldSegal_arrows (E.isPart.1.2 (1 : ℕ))
  have key : ∀ {c d : (E.part.obj (1 : ℕ)).Obj} (g : ((E.part.obj (1 : ℕ)).homSpace c d).Obj),
      objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (E.partι.app (1 : ℕ)) c d) g) =
        objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))
          (objMap (homSpaceArrow _ c d) g) := fun g =>
    congrArg (fun φ => objMap φ g)
      (SplitBar.homSpaceMap_comp_homSpaceArrow (E.partι.app (1 : ℕ)) _ _)
  unfold FusEmbedding.IsPartBoundaryValue IsBoundaryValueAlong IsBoundaryValue at h ⊢
  rw [key] at h
  rw [key]
  exact ⟨fun h' => isEquivalentObj_trans_of_isCompleteNFoldSegal hC (isEquivalentObj_symm h) h',
    fun e => isEquivalentObj_trans_of_isCompleteNFoldSegal hC h e⟩

/-- Regularity depends on a boundary theory only through its value at the half-interval, up to
equivalence. -/
theorem isRegularBoundaryValue_of_isEquivalentObj
    {Zb Zb' : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (e : IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌)
      ((symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb')
      ((symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb))
    (h : E.IsRegularBoundaryValue Zb Φ) : E.IsRegularBoundaryValue Zb' Φ := by
  obtain ⟨x, y, f, M, hf, hM, hv⟩ := h
  exact ⟨x, y, f, M, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows (E.isPart.1.2 _)) e hf, hM, hv⟩

/-- A regular boundary value runs to the image of the fusion category: the bulk of a regular
boundary theory of `Φ` is `Φ` at the point. -/
theorem isObjValue_target_of_regular
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (h : E.IsRegularBoundaryValue Zb Φ) :
    ∃ (x y : (C.obj (1 : ℕ)).Obj) (f : ((C.obj (1 : ℕ)).homSpace x y).Obj),
      IsBoundaryValue Zb f ∧ E.IsObjValue Φ y := by
  obtain ⟨x, y, f, M, hf, -, a, ha, ha'⟩ := h
  let θ : (consFunctor 2).obj (⦋0⦌, zeroIndex 2) ⟶
      (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
    (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 _) :
      ((⦋0⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 2))
  let ι : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    fun _ => SimplexCategory.const _ _ 0
  have key : ∀ (X : NUpleSimplicialSpace.{0} 3), IsCompleteNFoldSegal X →
      ∀ {b : (X.curry _⦋1⦌).Obj} {u v : X.Obj} (g : (X.homSpace u v).Obj),
        IsEquivalentObj (X.curry _⦋1⦌) b (objMap (homSpaceArrow X u v) g) →
          IsEquivalentObj X ((X.map (ι ≫ θ).op).app (op ⦋0⦌) b) v := by
    intro X hX b u v g he
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).2 ?_
    refine (congrArg (SSet.mapπ₀ (X.map (ι ≫ θ).op))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hX) _ _).1
        he)).trans ?_
    refine (SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk ?_).trans
      ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (X.map ι.op))
        (X.π₀_mk_target_homSpaceFst u v (zeroIndex 2) g)).trans
          ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)))))
    · exact congrArg (fun t => t.app (op ⦋0⦌) (objMap (homSpaceArrow X u v) g))
        (X.map_comp θ.op ι.op)
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← X.map_comp, ← op_comp,
        show ι ≫ toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) = 𝟙 _ from
          funext fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _, op_id, X.map_id]
      rfl
  refine ⟨x, y, f, hf, ((E.model.obj (1 : ℕ)).map (ι ≫ θ).op).app (op ⦋0⦌) a, ?_, ?_⟩
  · have hn := congrArg (fun t => t.app (op ⦋0⦌) a)
      (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).naturality (ι ≫ θ).op)
    exact Eq.subst (motive := fun z => IsEquivalentObj _ z _) hn.symm
      (key _ E.pres.complete _ ha)
  · have hn := congrArg (fun t => t.app (op ⦋0⦌) a)
      (((E.incl ≫ E.partι).app (1 : ℕ)).naturality (ι ≫ θ).op)
    exact Eq.subst (motive := fun z => IsEquivalentObj _ z _) hn.symm
      (key _ (E.isPart.1.2 _) f ha')

/-- Only tensor categories Morita equivalent to fusion categories are regular values: the extension
to finite tensor categories adds nothing outside `Fus`. -/
theorem exists_fusionCat_of_regular
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (h : E.IsRegularBoundaryValue Zb Φ) :
    ∃ Ψ : FinTensorCat.{0, 0, 1} ℂ, IsSemisimple Ψ.carrier ∧
      ¬ Limits.IsZero (𝟙_ Ψ.carrier) ∧
        IsEquivalentObj (E.tc.obj (1 : ℕ)) (E.pres.obj Ψ) (E.pres.obj Φ) := by
  obtain ⟨-, y, -, -, hy⟩ := isObjValue_target_of_regular E h
  exact (FusTests.exists_fusionCat_of_isObjValue E hy (IsEquivalentObj.refl _ y)).2

/-- No boundary theory has the zero category as regular value: the target of a 1-morphism of
`Fus` is a fusion category, which is not Morita equivalent to zero. -/
theorem not_isRegularBoundaryValue_zero (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    ¬ E.IsRegularBoundaryValue Zb (FinTensorCat.zero ℂ) := by
  intro h
  obtain ⟨-, y, -, -, hy⟩ := isObjValue_target_of_regular E h
  obtain ⟨-, Ψ, -, hΨ, hobj⟩ := FusTests.exists_fusionCat_of_isObjValue E hy
    (IsEquivalentObj.refl _ y)
  obtain ⟨U, V, hUV, -⟩ := E.pres.exists_forall_composite_equivalence_regular hobj
  have hU : ∀ m : U.carrier, Limits.IsZero m := fun m => by
    have := (U.rightAction_bilinear.2 m).1
    exact Limits.IsZero.of_iso
      (((MonoidalRightAction.curriedAction _ U.carrier).flip.obj m).map_isZero
        (FinTensorCat.isZero_zero ℂ _)) (MonoidalRightAction.actionUnitIso m).symm
  obtain ⟨e⟩ := hUV _
    { functor := FinBimodCat.zeroBalanced U V
      isRelativeDeligneProduct :=
        FinBimodCat.isRelativeDeligneProduct_zeroBalanced U V (Or.inl hU)
      leftLinear := (FinBimodCat.zeroLineators U V).leftLinear
      rightLinear := (FinBimodCat.zeroLineators U V).rightLinear
      isBimoduleBalanced := (FinBimodCat.zeroLineators U V).isBimoduleBalanced }
  exact hΨ (isZero_of_equivalence e FinBimodCat.zero_isZero _)

/-- Only fusion categories are regular values: among rigid finite tensor categories being fusion
is invariant under Morita equivalence. -/
theorem isFusionCat_of_regular
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (h : E.IsRegularBoundaryValue Zb Φ) : IsFusionCat Φ := by
  obtain ⟨Ψ, hs, hne, e⟩ := exists_fusionCat_of_regular E h
  exact (mem_fusLabelObjects_obj_iff E.pres Φ).1
    ⟨Ψ, ⟨Ψ.isMultifusion_of_isSemisimple, hne⟩, e⟩

/-- A category of modules over the dual numbers, or over any finite-dimensional algebra that is
not semisimple, is no regular value: its underlying category is not semisimple. -/
theorem not_isRegularBoundaryValue_of_not_isSemisimpleRing (R : Type) [Ring R] [Algebra ℂ R]
    [Module.Finite ℂ R] (hR : ¬ IsSemisimpleRing R) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (e : Φ.carrier ≌ FGModuleCat.{0} R)
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    ¬ E.IsRegularBoundaryValue Zb Φ := fun h => by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite ℂ R
  have := (isFusionCat_of_regular E h).1.toIsSemisimple
  exact hR (FiniteModules.isSemisimple_iff_isSemisimpleRing.1
    (IsSemisimple.of_isEquivalence e.functor))

/-- The bimodules over the dual numbers `A`, that is the modules over `A ⊗ A`, underlie no regular
value, though in the Morita 3-category of all such categories they are equivalent to vector
spaces: the bimodules are not rigid and not semisimple. -/
theorem not_isRegularBoundaryValue_dualNumberBimodules {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (e : Φ.carrier ≌ FGModuleCat.{0} (DualNumber ℂ ⊗[ℂ] DualNumber ℂ))
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    ¬ E.IsRegularBoundaryValue Zb Φ :=
  have := FiniteModules.finite_dualNumber ℂ
  not_isRegularBoundaryValue_of_not_isSemisimpleRing E _ (fun _ =>
    FiniteModules.not_isSemisimpleRing_dualNumber ℂ
      (RingHom.isSemisimpleRing_of_surjective
        (Algebra.TensorProduct.lmul' ℂ (S := DualNumber ℂ)).toRingHom
        fun a => ⟨a ⊗ₜ 1, by simp⟩)) e Zb

/-- Regular modules of one category have equivalent 1-morphisms in every presentation. -/
theorem isEquivalentObj_one_of_isRegularModule {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {M M' : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ} (h : IsRegularModule M)
    (h' : IsRegularModule M') : IsEquivalentObj _ (P.one M) (P.one M') := by
  obtain ⟨G, _, hG, hr⟩ := FusTests.exists_equivalence_of_isRegularModule h h'
  let a : M ⟶ M' := ArrowModule.homOfRightLinear G hr
  obtain ⟨a', ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence a hG
  exact P.one_equiv_iff.2 ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

/-- The value of a regular boundary theory is the image of the category as a bimodule category
from vector spaces by its own tensor product. -/
theorem exists_isArrowValue_regularFromVect
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (h : E.IsRegularBoundaryValue Zb Φ) :
    ∃ (x y : (C.obj (1 : ℕ)).Obj) (f : ((C.obj (1 : ℕ)).homSpace x y).Obj),
      IsBoundaryValue Zb f ∧
        E.IsArrowValue (regularFromVect Φ) (objMap (homSpaceArrow _ x y) f) := by
  obtain ⟨x, y, f, M, hf, hM, a, ha, ha'⟩ := h
  exact ⟨x, y, f, hf, a, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows E.pres.complete) ha (IsEquivalentObj.map _
      (isEquivalentObj_one_of_isRegularModule E.pres hM
        (FusTests.isRegularModule_regularFromVect Φ))), ha'⟩

/-- The regular value of a category is one class of 1-morphisms: two boundary theories regular
for it have equivalent values at the point. -/
theorem isEquivalentObj_evalAt_of_regular
    {Zb Zb' : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (h : E.IsRegularBoundaryValue Zb Φ) (h' : E.IsRegularBoundaryValue Zb' Φ) :
    IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌)
      ((symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb)
      ((symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb') := by
  obtain ⟨x, y, f, hf, hv⟩ := exists_isArrowValue_regularFromVect E h
  obtain ⟨x', y', f', hf', hv'⟩ := exists_isArrowValue_regularFromVect E h'
  have hC := isCompleteNFoldSegal_arrows (E.isPart.1.2 (1 : ℕ))
  exact isEquivalentObj_trans_of_isCompleteNFoldSegal hC hf
    (isEquivalentObj_trans_of_isCompleteNFoldSegal hC
      (FusTests.isEquivalentObj_of_isArrowValue E hv hv') (isEquivalentObj_symm hf'))

/-- A boundary theory whose value at the point is the zero bimodule category is not regular for
vector spaces. -/
theorem not_isRegularBoundaryValue_of_zeroBimodule (h : IsFullyDualizableCategory (fusGamma P))
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) (fusGamma P)).Obj}
    {z : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (hv : IsEquivalentObj (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌)
      ((symmMonoidalFun.evalAt (fusGamma P) (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb)
      z)
    (hz : SSet.π₀.mk (objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) z) =
      SSet.π₀.mk (objMap (homSpaceArrow _ (P.obj (FinTensorCat.vect ℂ))
          (P.obj (FinTensorCat.vect ℂ)))
        (P.one (FinBimodCat.zero (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))))) :
    ¬ (FusTests.selfEmbedding P h).IsRegularBoundaryValue Zb (FinTensorCat.vect ℂ) := by
  intro hreg
  obtain ⟨⟨x, hx⟩, hu⟩ := unitTheory_isRegularBoundaryValue P h
  have hC := isCompleteNFoldSegal_arrows (h.1.2 (1 : ℕ))
  have h1 := (isPartBoundaryValue_selfEmbedding_iff P h _ _).1 hx
  have e := isEquivalentObj_trans_of_isCompleteNFoldSegal hC (isEquivalentObj_symm hv)
    (isEquivalentObj_trans_of_isCompleteNFoldSegal hC
      (isEquivalentObj_evalAt_of_regular (FusTests.selfEmbedding P h) hreg hu) h1)
  rw [objMap_homSpaceArrow_idHom, ← FusTests.map_toZero_eq_idArrow] at e
  refine π₀_mk_one_zero_ne P (objMap ((fusGamma.ι P).app (1 : ℕ)) x)
    (hz.symm.trans ((((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_arrows P.complete) _ _).1 (IsEquivalentObj.map
        ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) e))).trans ?_))
  rw [← FusTests.map_toZero_eq_idArrow]
  rfl

end HigherFusion.BoundaryLiftSanity
