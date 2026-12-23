import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.ComplementaryLemmas.InftyCat.CategoryObject
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesInvariance
import Canon.Lemmas.HigherCat.DiscreteFibration
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Category objects from constant diagrams and from categories

Constant diagrams are category objects. A category gives a category object of the ∞-category of
spaces by its nerve, read as a diagram of discrete spaces. It is not constant when the category has
a morphism between two different objects.

## Main definitions

* `ComplementaryLemmas.CategoryObject.ofDiscrete`: a simplicial set as a diagram of discrete spaces.

## Main results

* `ComplementaryLemmas.CategoryObject.isSegalSquare_ofDiscrete`: the Segal condition for a category.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits HomotopicalAlgebra SSet.modelCategoryQuillen
  HigherCat

noncomputable section

namespace ComplementaryLemmas.CategoryObject

/-- A vertex of the ∞-category of category objects is a diagram with the Segal condition whose
object of objects satisfies the condition. -/
theorem mem_catObjects_iff {C : SSet.{u}} {W : C _⦋0⦌ → Prop}
    {X : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C} :
    diagramVertex X ∈ (catObjects C W).obj (op ⦋0⦌) ↔ (∀ n, IsSegalSquare X n) ∧ W (obj X 0) := by
  rw [catObjects, InfinityCat.vertex_mem_fullSubcomplex_iff, Set.mem_ofPred_eq,
    homOfVertex_diagramVertex_eq]

/-! ### Constant diagrams -/

section Constant

variable {C : SSet.{u}} (c : C _⦋0⦌)

/-- The values of a constant diagram. -/
theorem obj_const (n : ℕ) : obj (SSet.const c) n = c := by
  refine (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => C.map f.op c)
    (Subsingleton.elim _ (𝟙 _))).trans ?_
  rw [op_id, Functor.map_id_apply]

/-- A constant diagram is a constant simplicial object. -/
theorem isConstant_const : IsConstant (SSet.const c : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C) :=
  fun _ _ _ => InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.id c)
    (congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => C.map f.op c) (Subsingleton.elim _ _))
    (InfinityCat.isInvertibleEdge_id c)

/-- The constant diagram at an object is a category object. -/
theorem diagramVertex_const_mem_catObjects [Quasicategory C] {W : C _⦋0⦌ → Prop} (hc : W c) :
    diagramVertex (SSet.const c) ∈ (catObjects C W).obj (op ⦋0⦌) :=
  mem_catObjects_iff.2 ⟨isSegalSquare_const c, (obj_const c 0).symm ▸ hc⟩

end Constant

/-! ### Diagrams of discrete spaces -/

section Discrete

/-- In a simplicial set with the strict Segal condition, the simplices are pairs of a simplex of one
dimension less and an edge that begins at its last vertex. -/
theorem isPullback_of_isStrictSegal (X : SSet.{u}) [X.IsStrictSegal] (n : ℕ) :
    IsPullback (X.map (SimplexCategory.δ (Fin.last (n + 2))).op)
      (X.map (SimplexCategory.mkOfSucc (Fin.last (n + 1))).op)
      (X.map (⦋0⦌.const ⦋n + 1⦌ (Fin.last (n + 1))).op)
      (X.map (SimplexCategory.δ (1 : Fin 2)).op) := by
  let sx := StrictSegal.ofIsStrictSegal X
  have harrow (x : X _⦋n + 2⦌) (i : Fin (n + 1)) : (X.spine (n + 2) x).arrow i.castSucc =
      (X.spine (n + 1) (X.map (SimplexCategory.δ (Fin.last (n + 2))).op x)).arrow i := by
    rw [spine_arrow, spine_arrow, ← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.mkOfSucc_δ_lt (show i.1 + 1 < n + 2 by omega)]
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, fun x z h => ?_⟩
  · rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp]
    congr 2
    ext i
    fin_cases i
    simp [SimplexCategory.δ]
  · rintro x y ⟨h₁, h₂⟩
    refine sx.spineInjective (Path.ext' fun i => ?_)
    induction i using Fin.lastCases with
    | last => exact h₂
    | cast i => exact (harrow x i).trans ((congrArg (fun t => (X.spine (n + 1) t).arrow i) h₁).trans
        (harrow y i).symm)
  · let v : Fin (n + 3) → X _⦋0⦌ :=
      Fin.snoc (α := fun _ => X _⦋0⦌) (fun i => (X.spine (n + 1) x).vertex i) (X.δ 0 z)
    let a : Fin (n + 2) → X _⦋1⦌ :=
      Fin.snoc (α := fun _ => X _⦋1⦌) (fun i => (X.spine (n + 1) x).arrow i) z
    have hv (i : Fin (n + 2)) : v i.castSucc = (X.spine (n + 1) x).vertex i :=
      Fin.snoc_castSucc (α := fun _ => X _⦋0⦌) _ _ _
    have ha (i : Fin (n + 1)) : a i.castSucc = (X.spine (n + 1) x).arrow i :=
      Fin.snoc_castSucc (α := fun _ => X _⦋1⦌) _ _ _
    have hv' : v (Fin.last (n + 2)) = X.δ 0 z := Fin.snoc_last (α := fun _ => X _⦋0⦌) _ _
    have ha' : a (Fin.last (n + 1)) = z := Fin.snoc_last (α := fun _ => X _⦋1⦌) _ _
    let p : Path X (n + 2) :=
      { vertex := v
        arrow := a
        arrow_src := Fin.lastCases ((congrArg (X.δ 1) ha').trans (h.symm.trans (hv _).symm))
          fun i => (congrArg (X.δ 1) (ha i)).trans
            (((X.spine (n + 1) x).arrow_src i).trans (hv _).symm)
        arrow_tgt := Fin.lastCases ((congrArg (X.δ 0) ha').trans hv'.symm)
          fun i => (congrArg (X.δ 0) (ha i)).trans
            (((X.spine (n + 1) x).arrow_tgt i).trans (hv _).symm) }
    refine ⟨sx.spineToSimplex p, ?_, (sx.spineToSimplex_arrow _ p).trans ha'⟩
    refine sx.spineInjective (Path.ext' fun i => ?_)
    exact (harrow _ i).symm.trans ((sx.spineToSimplex_arrow _ p).trans (ha i))

variable (X : SSet.{u})

/-- A simplicial set, read as a simplicial object of the ∞-category of spaces: its values are the
discrete spaces on the sets of simplices. -/
def ofDiscrete : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶ infinityCategoryOfSpaces.{u} :=
  ofStrict (X ⋙ DerivedGeometry.discreteKanComplex)

/-- The strict Segal condition for a simplicial set gives the Segal condition for spaces. -/
theorem isSegalSquare_ofDiscrete [X.IsStrictSegal] (n : ℕ) : IsSegalSquare (ofDiscrete X) n :=
  isSegalSquare_ofStrict n ((isPullback_of_isStrictSegal X n).map HigherCat.discrete)
    (fibration_discrete_map _) (fibration_discrete_map _)

/-- A structure map is an equivalence exactly when it is a bijection on simplices. -/
theorem isInvertibleEdge_ofDiscrete_iff {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    InfinityCat.IsInvertibleEdge (edge (ofDiscrete X) f) ↔ Function.Bijective (X.map f.op) := by
  let g : (DerivedGeometry.discreteKanComplex.obj (X _⦋n⦌)).obj ⟶ _ :=
    (DerivedGeometry.discreteKanComplex.map (X.map f.op)).hom
  have h : InfinityCat.IsInvertibleEdge (edge (ofDiscrete X) f) ↔
      InfinityCat.IsHomotopyEquivalence g := by
    have : Quasicategory infinityCategoryOfSpaces.{u} := quasicategory_infinityCategoryOfSpaces
    rw [InfinityCat.isInvertibleEdge_iff_edge, ofDiscrete, edge_ofStrict]
    exact FoundationalLemmas.SigmaInfinity.isInvertibleEdge_edgeOfHom_iff _
  rw [h]
  have hg (x : X _⦋n⦌) : X.map f.op x = π₀DiscreteEquiv _ (mapπ₀ g ((π₀DiscreteEquiv _).symm x)) :=
    rfl
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · exact (funext hg : ⇑(X.map f.op) = _) ▸ (π₀DiscreteEquiv _).bijective.comp
      (hf.bijective_mapπ₀.comp (π₀DiscreteEquiv _).symm.bijective)
  · have : IsIso (X.map f.op) := (isIso_iff_bijective _).2 hf
    have : IsIso g := inferInstanceAs (IsIso (HigherCat.discrete.map (X.map f.op)))
    exact ⟨inv g, ⟨.ofEq (congrArg _ (IsIso.hom_inv_id g))⟩,
      ⟨.ofEq (congrArg _ (IsIso.inv_hom_id g))⟩⟩

/-- The degeneracy `X_0 ⟶ X_1` of a category with a morphism between two different objects is not an
equivalence. -/
theorem not_isInvertibleEdge_ofDiscrete_nerve {D : Type u} [SmallCategory D] {x y : D} (f : x ⟶ y)
    (h : x ≠ y) : ¬ InfinityCat.IsInvertibleEdge
      (edge (ofDiscrete (nerve D)) (SimplexCategory.σ (0 : Fin 1))) := fun H => by
  obtain ⟨z, hz⟩ := ((isInvertibleEdge_ofDiscrete_iff _ _).1 H).2 (ComposableArrows.mk₁ f)
  exact h ((Functor.congr_obj hz.symm 0).trans (Functor.congr_obj hz 1))

end Discrete

end ComplementaryLemmas.CategoryObject
