import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.ObjectEvaluation
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.OperatorsFibration
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.ValueSpace

/-!
# V-functors out of the empty string

An object over `[0]` of a monoidal infinity-category `V` is an empty string of objects of `V`. A
V-functor from it to a V-infinity-category `C` is an object of `C`, and so is a V-functor from the
V-infinity-category `E_0` with one object whose endomorphisms are the unit.

## Main results

* `ComplementaryLemmas.isIso_objectOperators`: the operators of a space `S` over `[0]` are the points of
  `S`.
* `ComplementaryLemmas.exists_isEquivalence_emptyString`: the two kinds of V-functors agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- There is one position in `[0]`, so there is one simplex of positions over it. -/
theorem positions_ext {k : SimplexCategoryᵒᵖ}
    {v w : (uliftFunctor.{u}.obj (nerve (forget SimplexCategory).Elementsᵒᵖ)).obj k}
    (hv : ∀ i, (v.down.obj i).unop.1 = ⦋0⦌) (hw : ∀ i, (w.down.obj i).unop.1 = ⦋0⦌) : v = w := by
  have h (X Y : (forget SimplexCategory).Elements) (hX : X.1 = ⦋0⦌) (hY : Y.1 = ⦋0⦌) : X = Y := by
    obtain ⟨X, x⟩ := X
    obtain ⟨Y, y⟩ := Y
    obtain rfl : X = ⦋0⦌ := hX
    obtain rfl : Y = ⦋0⦌ := hY
    exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) x y)
  have h' (X Y : (forget SimplexCategory).Elements) (hY : Y.1 = ⦋0⦌) (f g : X ⟶ Y) : f = g := by
    obtain ⟨Y, y⟩ := Y
    obtain rfl : Y = ⦋0⦌ := hY
    exact Subtype.ext (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact ULift.ext _ _ (CategoryTheory.Functor.ext
    (fun i => unop_injective (h _ _ (hv i) (hw i)))
    fun i j f => Quiver.Hom.unop_inj (h' _ _ (hv i) _ _))

/-- The position in `[0]`. -/
def zeroPosition : (uliftFunctor.{u}.obj (nerve (forget SimplexCategory).Elementsᵒᵖ)) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (op ⟨⦋0⦌, (0 : Fin 1)⟩))

/-- The points of `S`, as operators of `S` over `[0]`. -/
def objectOperators (S : SSet.{u}) :
    S ⟶ (fibre (operatorsOnSpace S) (deltaOpVertex 0) : SSet.{u}) :=
  Subcomplex.lift (RelativeExponential.exponentialLift (b := SSet.const (deltaOpVertex.{u} 0))
    ((RelativeExponential.fibreProduct _ _).ι ≫ fst _ _)) (range_le_fibre _ _ _ rfl)

/-- **The operators of a space over `[0]` are its points.** -/
theorem isIso_objectOperators (S : SSet.{u}) : IsIso (objectOperators S) := by
  have (k : SimplexCategoryᵒᵖ) : IsIso ((objectOperators S).app k) := by
    let g := (RelativeExponential.fibreProduct (SSet.const (deltaOpVertex.{u} 0) : S ⟶ _)
      (uliftFunctor.{u}.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op))).ι ≫
        fst _ _
    let v := (uliftFunctor.{u}.obj (nerve (forget SimplexCategory).Elementsᵒᵖ)).map
      (SimplexCategory.const k.unop ⦋0⦌ 0).op zeroPosition
    have hg (s : S.obj k) : RelativeExponential.partialValue g s v = some s :=
      RelativeExponential.partialValue_of_eq g rfl
    have he (s : S.obj k) : ((objectOperators S).app k s).1.1.2 k (𝟙 _) v = some s := by
      change RelativeExponential.partialValue g (S.map (𝟙 k) s) v = some s
      rw [S.map_id_apply, hg]
    refine (isIso_iff_bijective _).2 ⟨fun s t h => Option.some.inj ?_, fun x => ?_⟩
    · rw [← he, ← he, h]
    · have hx : x.1.1.1 = (SSet.const (deltaOpVertex.{u} 0) :
          (fibre (operatorsOnSpace S) (deltaOpVertex 0) : SSet.{u}) ⟶ _).app k x := by
        have h := NatTrans.congr_app (fibre_ι_comp (operatorsOnSpace S) (deltaOpVertex 0)) k
        exact ConcreteCategory.congr_hom h x
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((x.1.2.1 k (𝟙 _) v).2
        ((deltaOpNerve.map_id_apply k _).trans hx))
      refine ⟨s, Subtype.ext (RelativeExponential.exponential_ext hx.symm fun m f w => ?_)⟩
      change RelativeExponential.partialValue g (S.map f.op s) w = x.1.1.2 m f w
      have hf : deltaOpNerve.map f.op x.1.1.1 = (SSet.const (deltaOpVertex.{u} 0) :
          S ⟶ _).app m (S.map f.op s) := by
        rw [hx]
        rfl
      by_cases hw : deltaOpNerve.map f.op x.1.1.1 = (uliftFunctor.{u}.map (nerveMap
        (CategoryOfElements.π (forget SimplexCategory)).op)).app m w
      · obtain rfl : (uliftFunctor.{u}.obj (nerve (forget SimplexCategory).Elementsᵒᵖ)).map
            f.op v = w := positions_ext (fun _ => rfl) fun i =>
          congrArg (fun z : deltaOpNerve.{u}.obj m => (z.down.obj i).unop) (hw.symm.trans hf)
        exact (RelativeExponential.partialValue_of_eq g rfl).trans
          ((x.1.2.2 k m f.op (𝟙 _) v s hs).symm.trans
            (congrArg (fun h => x.1.1.2 m h _) (Category.comp_id f)))
      · exact (RelativeExponential.partialValue_of_ne g fun h => hw (hf.trans h)).trans
          (Option.not_isSome_iff_eq_none.1 fun h => hw ((x.1.2.1 m f w).1 h)).symm
  exact NatIso.isIso_of_isIso_app _

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- The objects of a planar infinity-operad over `[0]` are initial in their fibre. -/
theorem isStronglyInitial_over_zero (hq : IsPlanarInfinityOperad q)
    (x : (fibre q (deltaOpVertex 0) : SSet.{u}) _⦋0⦌) : IsStronglyInitial x := fun n σ _ => by
  obtain ⟨τ, hτ, hτ'⟩ := exists_filler_over_zero hq n (σ ≫ (fibre q (deltaOpVertex 0)).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const])
  exact ⟨Subcomplex.lift τ (range_le_fibre _ _ _ hτ'),
    (cancel_mono (fibre q (deltaOpVertex 0)).ι).1 hτ⟩

/-- **The V-functors out of the empty string are those out of `E_0`.** -/
theorem exists_isEquivalence_emptyString (hq : IsPlanarInfinityOperad q)
    (I : MonoidalUnitSection q) (C : CategoricalAlgebraOnSpace q)
    (x : (fibre q (deltaOpVertex 0) : SSet.{u}) _⦋0⦌) :
    ∃ k : functorSpace (finTrivialCategory I 0) C ⟶
      pullback (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ fibre q (deltaOpVertex 0)))
        (fibreMap C.toHom toHom_comp (deltaOpVertex 0)), IsEquivalence k := by
  have : InnerFibration q := ⟨hq.1⟩
  have := quasicategory_fibre q (deltaOpVertex 0)
  have := C.kan
  have := isIso_objectOperators C.obj
  have h := trivialFibrations_of_isPullback (IsPullback.of_hasPullback (altSlice.forget
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ fibre q (deltaOpVertex 0)))
      (fibreMap C.toHom toHom_comp (deltaOpVertex 0)))
    (HomInitial.trivialFibrations_forget (isStronglyInitial_over_zero hq x).isHomInitial)
  have h' := trivialFibrations_comp (trivialFibrations_evalObject_zero hq I C
    (ULift.up 0)) (trivialFibrations_of_isIso (objectOperators C.obj))
  have := quasicategory_target_of_trivialFibrations
    (trivialFibrations_of_isIso (objectOperators C.obj))
  have := quasicategory_of_trivialFibrations h
  have := quasicategory_of_trivialFibrations h'
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations h
  refine ⟨(functorSpace.evalObject _ C (ULift.up 0) ≫ objectOperators C.obj) ≫ s, ?_⟩
  refine (isEquivalence_of_trivialFibration _ fun n =>
    h _ (MorphismProperty.monomorphisms.infer_property _)).of_comp_right ?_
  rw [Category.assoc, hs, Category.comp_id]
  exact isEquivalence_of_trivialFibration _ fun n =>
    h' _ (MorphismProperty.monomorphisms.infer_property _)

end ComplementaryLemmas

end
