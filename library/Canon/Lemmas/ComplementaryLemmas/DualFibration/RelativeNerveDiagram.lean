import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# Relative nerves are classified by their diagrams

Let `U : J ⥤ I` be a functor that is bijective on nerves and `F` a diagram of infinity-categories on
`I`.  The nerve of `I` relative to `F`, seen over the nerve of `J`, is classified by the strict
diagram `U ⋙ F` (Lurie, *Higher topos theory*, Proposition 3.2.5.21).  The two index categories may
have morphisms in different universes.

## Main definitions and results

* `ComplementaryLemmas.valuesAlong U F hF`: the diagram in infinity-categories.
* `ComplementaryLemmas.exists_isClassifyingEquivalence_valuesAlong`: it classifies the relative nerve.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.Monadicity
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace ComplementaryLemmas

variable {J : Type u} [Category.{0} J] {I : Type u} [SmallCategory I] (U : J ⥤ I)
  (F : I ⥤ SSet.{u}) (hF : ∀ i, Quasicategory (F.obj i))

/-- The values of a diagram of infinity-categories along a functor. -/
def valuesAlong : J ⥤ CatObj.{u} where
  obj i := ⟨F.obj (U.obj i), hF _⟩
  map f := F.map (U.map f)
  map_id i := (congrArg F.map (U.map_id i)).trans (F.map_id _)
  map_comp f g := (congrArg F.map (U.map_comp f g)).trans (F.map_comp _ _)

/-- The objects of the value at `i`, pushed along the arrows out of `i` into the relative nerve. -/
def outPush (i : J) : F.obj (U.obj i) ⊗ nerve (Under i) ⟶ relativeNerve F where
  app n := ↾fun p =>
    ({ chain := (p.2 : ComposableArrows (Under i) n.unop.len) ⋙ Under.forget i ⋙ U
       family := fun k θ => (F.map (U.map
        ((p.2 : ComposableArrows (Under i) n.unop.len).obj
          (θ.toOrderHom (Fin.last k.len))).hom)).app (op k) ((F.obj (U.obj i)).map θ.op p.1)
       compat := fun k l ψ θ => by
        refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) ψ.op _)
        refine ((Functor.map_comp_apply (F ⋙ (evaluation _ _).obj (op l)) _ _ _).symm).trans ?_
        refine congrArg₂ (fun g x => (F.map g).app (op l) x) ?_ ?_
        · exact (U.map_comp _ _).symm.trans (congrArg U.map (Under.w _))
        · exact Functor.map_comp_apply (F.obj (U.obj i)) θ.op ψ.op p.1 } :
      RelativeNerveSimplex F n.unop)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k => funext fun θ => ?_)
      exact congrArg ((F.map _).app (op k))
        (Functor.map_comp_apply (F.obj (U.obj i)) φ θ.op p.1).symm

variable {U} {e : nerve I ⟶ (nerve J : SSet.{u})}
  (he : ∀ {n : ℕ} (c : ComposableArrows J n), e.app (op ⦋n⦌) (c ⋙ U) = c)

include he in
/-- The pushed objects lie over the arrows. -/
theorem outPush_proj (i : J) :
    outPush U F i ≫ relativeNerve.proj F ≫ e = snd _ _ ≫ nerveMap (Under.forget i) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  exact he ((p.2 : ComposableArrows (Under i) n.unop.len) ⋙ Under.forget i)

variable (U) in
/-- Pushing forward is natural in the starting object. -/
theorem outPush_natural {i j : J} (f : i ⟶ j) :
    F.map (U.map f) ▷ nerve (Under j) ≫ outPush U F j =
      F.obj (U.obj i) ◁ nerveMap (Under.map f) ≫ outPush U F i := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  refine RelativeNerveSimplex.ext ?_ ?_
  · rfl
  · refine heq_of_eq (funext fun k => funext fun θ => ?_)
    refine (congrArg ((F.map _).app (op k))
      (NatTrans.naturality_apply (F.map (U.map f)) θ.op p.1).symm).trans ?_
    refine (Functor.map_comp_apply (F ⋙ (evaluation _ _).obj (op k)) _ _ _).symm.trans ?_
    exact congrArg (fun g => (F.map g).app (op k) ((F.obj (U.obj i)).map θ.op p.1))
      (U.map_comp _ _).symm

include hF in
variable (U) (e) in
/-- The arrows out of an object act on it by coCartesian edges. -/
theorem isCoCartesianEdge_outPush [IsIso e] (i : J) (x : (F.obj (U.obj i)) _⦋1⦌)
    (v : (nerve (Under i) : SSet.{u}) _⦋1⦌) (hx : (F.obj (U.obj i)).IsInvertibleEdge x) :
    IsCoCartesianEdge (relativeNerve.proj F ≫ e) ((outPush U F i).app _ (x, v)) := by
  have := hF (U.obj i)
  refine isCoCartesianEdge_comp_iso e (isCoCartesianEdge_proj hF _ ?_)
  obtain ⟨K⟩ := hx
  refine SSet.JoyalHorn.nonempty_invStruct_of_edge_eq ?_
    ⟨K.map (F.map (U.map ((v : ComposableArrows (Under i) 1).obj (Fin.last 1)).hom))⟩
  change _ = (F.map (𝟙 _)).app _ ((F.map _).app _ ((F.obj (U.obj i)).map (𝟙 _) x))
  rw [F.map_id, Functor.map_id_apply]
  rfl

variable (U) in
/-- At the identity of an object the action is the inclusion of the value. -/
theorem outPush_id (i : J) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ outPush U F i =
      valueIncl F (U.obj i) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine RelativeNerveSimplex.ext ?_ ?_
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => ?_
    change U.map (𝟙 i) = 𝟙 (U.obj i) ≫ 𝟙 (U.obj i) ≫ 𝟙 (U.obj i)
    rw [U.map_id, Category.comp_id, Category.comp_id]
  · refine heq_of_eq (funext fun k => funext fun θ => ?_)
    change (F.map (U.map (𝟙 i))).app (op k) ((F.obj (U.obj i)).map θ.op x) = _
    rw [U.map_id]
    rfl

include he hF in
/-- The value at an object is equivalent to the fibre over it. -/
theorem exists_isEquivalence_outPush [IsIso e] (i : J) :
    ∃ K : F.obj (U.obj i) ⟶
      (fibre (relativeNerve.proj F ≫ e) (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌) : SSet.{u}),
      IsEquivalence K ∧ K ≫ (fibre (relativeNerve.proj F ≫ e)
        (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌)).ι =
        lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ outPush U F i := by
  have hU : ComposableArrows.mk₀ (U.obj i) = ComposableArrows.mk₀ i ⋙ U :=
    ComposableArrows.ext₀ rfl
  have hv : e.app _ (objVertex (U.obj i)) = (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌) :=
    (congrArg (e.app (op ⦋0⦌)) hU).trans (he (ComposableArrows.mk₀ i))
  rw [← hv, outPush_id]
  exact ⟨valueToFibre F e (U.obj i),
    @isEquivalence_of_isIso _ _ _ (fibreValueIso F e (U.obj i)).isIso_hom (hF _), rfl⟩

include he in
/-- **The relative nerve of a diagram of infinity-categories is classified by the diagram.** -/
theorem exists_isClassifyingEquivalence_valuesAlong [IsIso e] :
    ∃ f : catElements (strictDiagram (valuesAlong U F hF)) ⟶ relativeNerve F,
      IsClassifyingEquivalence (strictDiagram (valuesAlong U F hF)) (relativeNerve.proj F ≫ e)
        f := by
  obtain ⟨f, hf, -⟩ := exists_isClassifyingEquivalence_strictDiagram (G := valuesAlong U F hF)
    (isCoCartesianFibration_proj_comp hF e) (outPush U F) (outPush_proj F he) (outPush_natural U F)
    (isCoCartesianEdge_outPush U F hF e) (exists_isEquivalence_outPush F hF he)
  exact ⟨f, hf⟩

end ComplementaryLemmas

end
