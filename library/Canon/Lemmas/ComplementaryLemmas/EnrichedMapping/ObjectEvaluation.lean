import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.FunctorSpace
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.UnitSection

/-!
# V-functors out of the unit are objects

For a monoidal infinity-category `V` the V-functors from the trivial infinity-category `E_0` with
one object to `C` are the objects of `C`: evaluation at the object is a trivial fibration from the
mapping space to the space of objects of `C` (Gepner and Haugseng, *Enriched ∞-categories via
nonsymmetric ∞-operads*, Lemma 5.1.2).

## Main definitions and results

* `ComplementaryLemmas.functorSpace.evalObject x`: evaluation at an object.
* `ComplementaryLemmas.trivialFibrations_evalObject`: it is a trivial fibration on `E_S`, for `S` a point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace ComplementaryLemmas

/-- Families of points of a one-point space are determined by the base. -/
theorem bijective_relativeExponential {V B : SSet.{u}} (q : V ⟶ B) (S : SSet.{u})
    [∀ k, Unique (S.obj k)] (k : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : (relativeExponential q S).obj k => x.1.1 := by
  classical
  refine ⟨fun x y hxy => Subtype.ext (Prod.ext hxy
    (funext fun m => funext fun f => funext fun v => ?_)), fun b => ?_⟩
  · have e : (x.1.2 m f v).isSome ↔ (y.1.2 m f v).isSome := by
      rw [x.2.1, y.2.1]
      exact iff_of_eq (congrArg (B.map f.op · = q.app m v) hxy)
    cases hx : x.1.2 m f v <;> cases hy : y.1.2 m f v <;> simp_all
    exact Subsingleton.elim _ _
  · refine ⟨⟨(b, fun m f v => if B.map f.op b = q.app m v then some default else none),
      fun m f v => ?_, fun m m' θ f v s hs => ?_⟩, rfl⟩
    · simp
    · have h : B.map f.op b = q.app m v := by
        by_contra h
        simp [h] at hs
      have h' : B.map (θ.unop ≫ f).op b = q.app m' (V.map θ v) := by
        rw [NatTrans.naturality_apply, ← h]
        exact B.map_comp_apply f.op θ b
      simp only [h', if_true]
      exact congrArg some (Subsingleton.elim _ _)

/-- For a one-point space `S` the map from `Δ_Sᵒᵖ` to `Δᵒᵖ` is an isomorphism. -/
theorem isIso_operatorsOnSpace (S : SSet.{u}) [∀ k, Unique (S.obj k)] :
    IsIso (operatorsOnSpace S) := by
  have (k : SimplexCategoryᵒᵖ) : IsIso ((operatorsOnSpace S).app k) :=
    (isIso_iff_bijective _).2 (bijective_relativeExponential _ S k)
  exact NatIso.isIso_of_isIso_app _

section Evaluation

variable {N : SSet.{u}} {ρ : N ⟶ deltaOpNerve.{u}} (C D : CategoricalAlgebraOnSpace ρ)

/-- Evaluation of V-functors at an object: a V-functor goes to the image of the object. -/
def functorSpace.evalObject (x : C.obj _⦋0⦌) : functorSpace C D ⟶ D.obj :=
  lift (SSet.const x) (𝟙 _) ≫ (universalFamily C D).map

/-- The image of an object depends on the map of spaces of objects alone. -/
theorem functorSpace.evalObject_eq (x : C.obj _⦋0⦌) : functorSpace.evalObject C D x =
    functorSpace.toMaps C D ≫ lift (SSet.const x) (𝟙 _) ≫ objectMaps C D := by
  rw [functorSpace.evalObject, ← whiskerLeft_toMaps_objectMaps, lift_whiskerLeft_assoc,
    comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id]

/-- The value of a family of V-functors at an object. -/
theorem functorSpace.evalObject_app (x : C.obj _⦋0⦌) {n : ℕ} (F : (functorSpace C D) _⦋n⦌) :
    (functorSpace.evalObject C D x).app _ F =
      yonedaEquiv (lift (SSet.const x) (𝟙 Δ[n]) ≫ (show FunctorFamily C D Δ[n] from F).map) := by
  have h : yonedaEquiv.symm F ≫ functorSpace.evalObject C D x =
      lift (SSet.const x) (𝟙 Δ[n]) ≫ (show FunctorFamily C D Δ[n] from F).map := by
    refine Eq.trans ?_ (congrArg (lift (SSet.const x) (𝟙 Δ[n]) ≫ FunctorFamily.map ·)
      (restrict_universalFamily C D F))
    rw [FunctorFamily.restrict_map, lift_whiskerLeft_assoc, functorSpace.evalObject,
      comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id]
  rw [← h, yonedaEquiv_comp, Equiv.apply_symm_apply]

end Evaluation

/-- A map out of a one-point space is a point. -/
theorem isIso_evalPoint {S : SSet.{u}} [∀ k, Unique (S.obj k)] (x : S _⦋0⦌) (T : SSet.{u}) :
    IsIso (lift (SSet.const x) (𝟙 _) ≫ (ihom.ev S).app T) := by
  have hS {K : SSet.{u}} (f g : K ⟶ S) : f = g :=
    SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
  have h (K : SSet.{u}) : snd S K ≫ lift (SSet.const x) (𝟙 K) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (hS _ _) (by simp)
  refine ⟨MonoidalClosed.curry (snd S T), MonoidalClosed.uncurry_injective ?_, ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      reassoc_of% h, MonoidalClosed.uncurry_id_eq_ev]
  · rw [comp_lift_assoc, comp_const, Category.comp_id, ← Category.id_comp (MonoidalClosed.curry _),
      ← lift_whiskerLeft_assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    exact lift_snd _ _

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- **V-functors out of the unit are objects** (Gepner and Haugseng, Lemma 5.1.2). -/
theorem trivialFibrations_evalObject (hq : IsPlanarInfinityOperad q) (I : MonoidalUnitSection q)
    (S : SSet.{u}) [S.KanComplex] [∀ k, Unique (S.obj k)] (C : CategoricalAlgebraOnSpace q)
    (x : S _⦋0⦌) :
    SSet.trivialFibrations (functorSpace.evalObject (trivialCategory I S) C x) := by
  have : InnerFibration q := ⟨hq.1⟩
  have := isIso_operatorsOnSpace S
  have hI : InfinityCat.IsStronglyInitial
      (InfinityCat.vertexOfMap (r := q) (trivialCategory I S).toHom toHom_comp) := by
    have h := isStronglyInitial_unit hq I.sec_comp I.isCocartesian (operatorsOnSpace S)
      (by rw [Category.assoc, I.sec_comp, Category.comp_id])
    have key (F : operatorsOn S ⟶ V) (hF : F ≫ q = operatorsOnSpace S)
        (hFI : F = operatorsOnSpace S ≫ I.sec) :
        InfinityCat.IsStronglyInitial (InfinityCat.vertexOfMap (r := q) F hF) := by
      subst hFI
      exact h
    exact key _ _ (toHom_trivialCategory I S)
  have h := (classifiesTransformations_functorSpace (trivialCategory I S) C).trivialFibrations
    toHom_comp (operatorsOnFamily_toHom_comp _ C _) hI
  have e : functorSpace.evalObject (trivialCategory I S) C x = functorSpace.toMaps _ C ≫
      lift (SSet.const x) (𝟙 _) ≫ (ihom.ev S).app C.obj :=
    functorSpace.evalObject_eq (trivialCategory I S) C x
  have := isIso_evalPoint x C.obj
  have h' : SSet.trivialFibrations (lift (SSet.const x) (𝟙 _) ≫ (ihom.ev S).app C.obj) :=
    MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u}).rlp _
  rw [e]
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _ h h'

/-- The mapping space from `E_0` to `C` is the space of objects of `C`. -/
theorem trivialFibrations_evalObject_zero (hq : IsPlanarInfinityOperad q)
    (I : MonoidalUnitSection q) (C : CategoricalAlgebraOnSpace q)
    (x : ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin (0 + 1))) : SSet.{u}) _⦋0⦌) :
    SSet.trivialFibrations (functorSpace.evalObject (finTrivialCategory I 0) C x) :=
  have (k : SimplexCategoryᵒᵖ) : Unique
      (((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin (0 + 1))) : SSet.{u}).obj k) :=
    inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  trivialFibrations_evalObject hq I _ C x

end ComplementaryLemmas

end
