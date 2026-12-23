import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct.OperadOfOperads.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct.OperadOfOperads.ToCategories
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.InertFunctor

/-!
# Tests for the map from ∞-operads to ∞-categories

* The map lies over pointed finite sets and is a map of ∞-operads.
* Values: an ∞-operad goes to its underlying ∞-category, and a multilinear map to the functor that
  agrees with it on the underlying ∞-categories.
* Examples: the commutative ∞-operad goes to a point, the ∞-operad without colours to the empty
  ∞-category.
-/

noncomputable section

namespace TensorProductSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open InfinityCat (NFin FinPtd CatFamily CatInftyTimes piSSetLift piSSetProj)
open FurtherNotions.SimplicialOperad SSet.InfinityOperad ComplementaryLemmas

attribute [local instance 2000] Classical.decEq

/-- The functor on operators keeps the maps of pointed finite sets. -/
theorem indexFunctor_map_underlying {A B : Operators simplicialColoredOperad.{u}} (f : A ⟶ B) :
    CatFamily.indexFunctor.map ((CoherentNerve.underlying UnderlyingCategory.functor.{u}).map f) =
      (indexFunctor simplicialColoredOperad.{u}).map f := by
  rw [CoherentNerve.underlying_map, homEquiv'_eq]
  rfl

/-- The map lies over pointed finite sets. -/
theorem toCategories_comp_proj :
    OperadOfOperads.ToCategories.{u} ≫ CatInftyTimes.proj = OperadOfOperads.proj := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  exact (congrArg CatFamily.indexFunctor.map (CoherentNerve.underlying_comp_map S
    UnderlyingCategory.functor.{u} _)).trans (indexFunctor_map_underlying _)

/-- The map is a map of ∞-operads: it sends inert morphisms to inert morphisms. -/
theorem isOperadMap_toCategories : InfinityCat.IsOperadMap OperadOfOperads.proj CatInftyTimes.proj
    OperadOfOperads.ToCategories.{u} := by
  refine ⟨toCategories_comp_proj, fun e he =>
    ⟨?_, InertFunctor.isCoCartesianEdge_functor he.2 he.1⟩⟩
  rw [← NatTrans.comp_app_apply, toCategories_comp_proj]
  exact he.1

variable {n : ℕ} (X : Fin n → InfinityOperad.{u}) (Z : InfinityOperad.{u})

/-- The underlying ∞-categories of a finite sequence of ∞-operads. -/
def underlyingFamily : CatFamily.{u} :=
  ⟨n, fun i => UnderlyingCategory.category (X i)⟩

/-- A finite sequence of ∞-operads goes to the sequence of their underlying ∞-categories. -/
theorem toCategories_app_sequence : OperadOfOperads.ToCategories.app _ (sequence X) =
    (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋0⦌) (nerveEquiv.symm (underlyingFamily X)) :=
  CoherentNerve.eq_ofNerve_zero (OperadOfOperads.ToCategories.app _ (sequence X))

variable {X Z}

/-- The functor that a multilinear map gives on the underlying ∞-categories. -/
def restricted (s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌) :
    UnderlyingCategory.categories X ⟶ (UnderlyingCategory.category Z).carrier :=
  lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    UnderlyingCategory.functorsOf (Aux.MulSimplex.ofSimplex s)

/-- The functor that a multilinear map gives agrees with it. -/
theorem restricted_comp (s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌) :
    restricted s ≫ underlyingι Z.proj =
      UnderlyingCategory.inclusion X ≫ lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
        (Aux.MulSimplex.ofSimplex s).hom := by
  ext ⟨⟨k⟩⟩ x
  refine (UnderlyingCategory.underlyingι_app_functorsOf (Aux.MulSimplex.ofSimplex s) x _).trans ?_
  exact congrArg (fun α => (Aux.MulSimplex.ofSimplex s).hom.app _
    ((UnderlyingCategory.inclusion X).app _ x, α)) (SSet.stdSimplex.ext _ _ fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)

variable (X) in
/-- The inputs of an operation to which all members contribute. -/
def allInputs (j : Fin 1) : (underlyingFamily X).inputs (fun _ => some (0 : Fin 1)) j ⟶
    UnderlyingCategory.categories X where
  app _ := ↾fun x i => x ⟨i, congrArg some (Subsingleton.elim (0 : Fin 1) j)⟩

/-- The functor that a multilinear map gives, as a morphism of families. -/
def restrictedMap (s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌) :
    underlyingFamily X ⟶ underlyingFamily fun _ : Fin 1 => Z :=
  CatFamily.homMk _ _ (fun _ => some (0 : Fin 1)) fun j => allInputs X j ≫ restricted s

/-- The functor on operators takes a multilinear map to the functor that it gives. -/
theorem underlying_map_operator (s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌) :
    (CoherentNerve.underlying UnderlyingCategory.functor.{u}).map
      (OperationEdge.operator (O := simplicialColoredOperad.{u}) (X := X) s) = restrictedMap s := by
  have h (σ : (sHom (underlyingFamily X) (underlyingFamily fun _ : Fin 1 => Z)) _⦋0⦌) :
      (homEquiv' _ _).symm σ = σ :=
    (Equiv.symm_apply_eq _).2 ((SSet.unitHomEquiv _).apply_symm_apply σ).symm
  rw [CoherentNerve.underlying_map, homEquiv'_eq]
  refine (h _).trans (CatFamily.mapObj_ext rfl fun j c f x => ?_)
  obtain ⟨⟨k⟩⟩ := c
  let e := OperationEdge.fibreCollapse n j
  refine FoundationalLemmas.underlyingι_app_injective (p := Z.proj)
    ((UnderlyingCategory.underlyingι_app_evalSimplex (X := X ∘ e) (Y := Z)
      ((simplicialColoredOperad.{u}.level (op ⦋0⦌)).relabel (X := X) e s) f fun q => x q).trans ?_)
  refine Eq.trans ?_ (congrArg (fun φ : UnderlyingCategory.categories X ⟶ Z.toSSet =>
    φ.app (op ⦋k⦌) ((allInputs X j).app _ x)) (restricted_comp s)).symm
  refine (congrArg (fun D : Aux.MulSimplex (X ∘ e) Z ⦋0⦌ => D.hom.app (op ⦋k⦌)
    ((UnderlyingCategory.inclusion (X ∘ e)).app _ (fun q => x q),
      SSet.stdSimplex.objEquiv.symm f.unop)) (Aux.MulSimplex.ofSimplex_toSimplex
        (Aux.MulSimplex.relabel e (Aux.MulSimplex.ofSimplex s)))).trans ?_
  refine congrArg (fun y => (Aux.MulSimplex.ofSimplex s).hom.app (op ⦋k⦌) y) (Prod.ext
    (UnderlyingCategory.pi_ext fun i => ?_) ?_)
  · refine (eq_of_heq (UnderlyingCategory.π_reindex_heq e (fun i => (X i).toSSet) i _)).trans ?_
    exact (UnderlyingCategory.π_app_inclusion (X ∘ e) (e.symm i) (fun q => x q)).trans
      (UnderlyingCategory.π_app_inclusion X i ((allInputs X j).app _ x)).symm
  · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- A multilinear map goes to the functor that it gives on the underlying ∞-categories. -/
theorem toCategories_app_operationEdge (s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌) :
    OperadOfOperads.ToCategories.app _ (operationEdge s) =
      (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (restrictedMap s)) := by
  refine (InertFunctor.mapOfEnriched_app_mk₁ UnderlyingCategory.functor.{u}
    (OperationEdge.operator (O := simplicialColoredOperad.{u}) (X := X) s)).trans ?_
  rw [underlying_map_operator]
  rfl

/-! ### Examples -/

/-- The underlying ∞-category of the commutative ∞-operad is a point. -/
theorem nonempty_category_commOperad_iso :
    Nonempty ((UnderlyingCategory.category commOperad.{u}).carrier ≅ Δ[0]) := by
  have := pullback_snd_iso_of_left_iso (𝟙 finPointedNerve.{u})
    (SSet.const (X := Δ[0]) (finStarVertex 1))
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- Not every ∞-operad goes to the same ∞-category: the commutative ∞-operad goes to a point, the
∞-operad without colours to the empty ∞-category. -/
theorem exists_toCategories_app_ne : ∃ x y : OperadOfOperads.{u} _⦋0⦌,
    OperadOfOperads.proj.app _ x = NFin.pt 1 ∧ OperadOfOperads.proj.app _ y = NFin.pt 1 ∧
      OperadOfOperads.ToCategories.app _ x ≠ OperadOfOperads.ToCategories.app _ y := by
  refine ⟨sequence fun _ : Fin 1 => commOperad.{u}, sequence fun _ : Fin 1 => colourlessOperad.{u},
    proj_sequence _, proj_sequence _, fun h => ?_⟩
  rw [toCategories_app_sequence, toCategories_app_sequence] at h
  have h₁ := nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _ h)
  have h₂ : UnderlyingCategory.category commOperad.{u} =
      UnderlyingCategory.category colourlessOperad.{u} :=
    congrFun (eq_of_heq (Sigma.mk.inj h₁).2) (0 : Fin 1)
  obtain ⟨v, -⟩ := FoundationalLemmas.LocalizationFibre.exists_underlyingι_app_eq
    (p := commOperad.{u}.proj) (finStarVertex.{u} 1) rfl
  have h₃ := isEmpty_category_colourlessOperad.{u}
  rw [← h₂] at h₃
  exact h₃.false v

end TensorProductSanity

end
