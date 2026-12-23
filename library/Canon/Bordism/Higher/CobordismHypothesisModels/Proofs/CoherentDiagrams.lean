import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentLimits.CoherentLimitInitial
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Elements

/-!
# The simplicial set of coherent diagrams and its strictification

The coherent functors on `J × [m]` are the simplices of the simplicial set of coherent
`J`-diagrams.  For such a simplex the limits over the objects under each object of `J` form a
strict `J`-diagram, contravariant in the simplex.  It is weakly equivalent to the value at the
first vertex, so along operators that keep the first vertex it changes by weak equivalences.

## Main definitions

* `CobordismGeneral.Models.coherentDiagrams J I`: the simplicial set of coherent diagrams.
* `CobordismGeneral.Models.rigidify`: the strict diagram of a simplex, a functor on simplices.

## Main results

* `CobordismGeneral.Models.isWeakEquivalence_rigidifyEval`.
* `CobordismGeneral.Models.isWeakEquivalence_rigidify_map`.
-/

open CategoryTheory Opposite Simplicial Limits HigherCat

universe u

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

/-- The functor of finite linear orders of a simplicial operator, on products with `J`. -/
def prodOp (J : Type) [Category.{0} J] {Δ Δ' : SimplexCategory} (θ : Δ' ⟶ Δ) :
    J × Fin (Δ'.len + 1) ⥤ J × Fin (Δ.len + 1) :=
  (𝟭 J).prod θ.toOrderHom.monotone.functor

variable (J : Type) [Category.{0} J] (I : Type) [Category.{0} I]

/-- The simplicial set of coherent `J`-diagrams: its simplices of dimension `m` are the coherent
functors on `J × [m]`. -/
def coherentDiagrams : SSet.{u + 1} where
  obj Δ := CoherentFunctor (J × Fin (Δ.unop.len + 1)) I
  map f := ↾fun σ => σ.restrict (prodOp J f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The objects under `j` with a vertex, over `J × [m]`. -/
def underProj (j : J) (m : ℕ) : Under j × Fin (m + 1) ⥤ J × Fin (m + 1) :=
  (Under.forget j).prod (𝟭 _)

/-- The identity of `j` with the first vertex is initial among the objects under `j` with a
vertex. -/
def underInitial (j : J) (m : ℕ) :
    IsInitial ((Under.mk (𝟙 j), 0) : Under j × Fin (m + 1)) :=
  IsInitial.ofUniqueHom
    (fun x => (Under.homMk x.1.hom (by simp), homOfLE (Fin.zero_le x.2)))
    fun x f => by
      refine Prod.ext (Under.UnderMorphism.ext ?_) (Subsingleton.elim _ _)
      simpa using (Under.w f.1)

variable {J I}

/-- The strict diagram of a coherent diagram: at `j` the limit over the objects under `j`. -/
def rigidifyObj {m : ℕ} (σ : CoherentFunctor (J × Fin (m + 1)) I) : J ⥤ I ⥤ SSet.{u} where
  obj j := (σ.restrict (underProj J j m)).lim
  map {j j'} f := (σ.restrict (underProj J j m)).limRestrict ((Under.map f).prod (𝟭 _))
  map_id j := by
    have h : (Under.map (𝟙 j)).prod (𝟭 (Fin (m + 1))) = 𝟭 _ := by
      rw [Under.mapId_eq]
      rfl
    exact eq_of_heq (congr_arg_heq (σ.restrict (underProj J j m)).limRestrict h)
  map_comp {j j' j''} f g := by
    have h : (Under.map (f ≫ g)).prod (𝟭 (Fin (m + 1))) =
        (Under.map g).prod (𝟭 _) ⋙ (Under.map f).prod (𝟭 _) := by
      rw [Under.mapComp_eq]
      rfl
    exact eq_of_heq (congr_arg_heq (σ.restrict (underProj J j m)).limRestrict h)

/-- The change of the strict diagram along a simplicial operator. -/
def rigidifyOp {Δ Δ' : SimplexCategory} (θ : Δ' ⟶ Δ)
    (σ : CoherentFunctor (J × Fin (Δ.len + 1)) I) :
    rigidifyObj σ ⟶ rigidifyObj (σ.restrict (prodOp J θ)) where
  app j := (σ.restrict (underProj J j Δ.len)).limRestrict (prodOp (Under j) θ)
  naturality _ _ _ := rfl

variable (J I)

/-- The strict diagram of the simplices of coherent diagrams, as a functor on the category of
simplices. -/
def rigidify : (coherentDiagrams J I).Elements ⥤ J ⥤ I ⥤ SSet.{u} where
  obj x := rigidifyObj x.2
  map {x y} f := rigidifyOp f.1.unop x.2 ≫
    eqToHom (congrArg rigidifyObj f.2)
  map_id x := by
    simp only [CategoryOfElements.id_val]
    rfl
  map_comp := by
    rintro ⟨Δ, σ⟩ ⟨Δ', τ⟩ ⟨Δ'', ρ⟩ ⟨(θ : Δ ⟶ Δ'), h⟩ ⟨(η : Δ' ⟶ Δ''), h'⟩
    change (coherentDiagrams J I).map θ σ = τ at h
    change (coherentDiagrams J I).map η τ = ρ at h'
    subst h h'
    rfl

variable {J I}

/-- The value of the strict diagram at the first vertex of a coherent diagram. -/
def rigidifyEval {m : ℕ} (σ : CoherentFunctor (J × Fin (m + 1)) I) (j : J) :
    (rigidifyObj σ).obj j ⟶ σ.obj (j, 0) :=
  (σ.restrict (underProj J j m)).evalInitial (o := (Under.mk (𝟙 j), 0))

/-- The value at the first vertex is a weak homotopy equivalence at every index. -/
theorem isWeakEquivalence_rigidifyEval {m : ℕ} (σ : CoherentFunctor (J × Fin (m + 1)) I) (j : J)
    (d : I) : IsWeakEquivalence ((rigidifyEval σ j).app d) :=
  CoherentFunctor.isWeakEquivalence_evalInitial _ (underInitial J j m) d

/-- Restricting a family and taking its value at a vertex is the value at the image of the
vertex. -/
theorem limRestrict_evalInitial {P Q : Type} [Category.{0} P] [Category.{0} Q]
    (D : CoherentFunctor P I) (g : Q ⥤ P) (o : Q) :
    D.limRestrict g ≫ (D.restrict g).evalInitial (o := o) = D.evalInitial (o := g.obj o) := by
  ext d Δ φ
  exact eq_of_heq (D.family_congr φ.1
    (ComposableArrows.ext₀ rfl :
      ComposableArrows.mk₀ o ⋙ g = ComposableArrows.mk₀ (g.obj o)) Δ _ _)

/-- Along an operator that keeps the first vertex the strict diagram changes by levelwise weak
homotopy equivalences. -/
theorem isWeakEquivalence_rigidifyOp {Δ Δ' : SimplexCategory} (θ : Δ' ⟶ Δ)
    (hθ : θ.toOrderHom 0 = 0) (σ : CoherentFunctor (J × Fin (Δ.len + 1)) I) (j : J) (d : I) :
    IsWeakEquivalence (((rigidifyOp θ σ).app j).app d) := by
  refine (isWeakEquivalence_rigidifyEval (σ.restrict (prodOp J θ)) j d).of_comp_right ?_
  have e : (rigidifyOp θ σ).app j ≫ rigidifyEval (σ.restrict (prodOp J θ)) j = _ :=
    limRestrict_evalInitial (σ.restrict (underProj J j Δ.len)) (prodOp (Under j) θ)
      (Under.mk (𝟙 j), 0)
  rw [← NatTrans.comp_app, e]
  have ho : IsInitial ((prodOp (Under j) θ).obj (Under.mk (𝟙 j), 0)) :=
    (underInitial J j Δ.len).ofIso (eqToIso (Prod.ext rfl hθ.symm))
  exact CoherentFunctor.isWeakEquivalence_evalInitial _ ho d

/-- Along a morphism of simplices that keeps the first vertex the strict diagram changes by
levelwise weak homotopy equivalences. -/
theorem isWeakEquivalence_rigidify_map {x y : (coherentDiagrams J I).Elements} (f : x ⟶ y)
    (hf : f.1.unop.toOrderHom 0 = 0) (j : J) (d : I) :
    IsWeakEquivalence ((((rigidify J I).map f).app j).app d) := by
  obtain ⟨Δ, σ⟩ := x
  obtain ⟨Δ', τ⟩ := y
  obtain ⟨(θ : Δ ⟶ Δ'), h⟩ := f
  change (coherentDiagrams J I).map θ σ = τ at h
  subst h
  exact isWeakEquivalence_rigidifyOp θ.unop hf σ j d

end CobordismGeneral.Models
