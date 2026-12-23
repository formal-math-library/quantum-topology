/-
Simplices of a coherent nerve with constant values.
-/
import Canon.Lemmas.InfinityCat.CoherentDiscrete
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Simplices of a coherent nerve with constant values

A simplex of the coherent nerve of a simplicial category comes from a chain of composable maps
exactly when all its values are constant simplices, whatever other simplices the mapping objects
have.  Its conjugates by retractions then have constant values too, and conversely if the
retractions detect simplices.

## Main results

* `Checks.ConstantValues.exists_ofNerve_app_eq_iff`
* `Checks.ConstantValues.functor_map_app_eq_constSimplex`,
  `Checks.ConstantValues.exists_map_app_eq_constSimplex`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace Checks.ConstantValues

open CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A constant simplex determines its map. -/
theorem eq_of_constSimplex_eq {P Q : C} {f g : P ⟶ Q} {d : SimplexCategoryᵒᵖ}
    (h : constSimplex f d = constSimplex g d) : f = g := by
  have h' := congrArg ((sHom P Q).map (SimplexCategory.const ⦋0⦌ d.unop 0).op) h
  rw [map_constSimplex, map_constSimplex, constSimplex_zero, constSimplex_zero] at h'
  exact (homEquiv' P Q).injective h'

variable {J : Type v} [LinearOrder J] {S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}

/-! ### Simplicial functors with constant values -/

section Constant

variable (hS : ∀ (i j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ) (s : (sHom i j).obj d),
  ∃ f : S.obj i ⟶ S.obj j, (S.map i j).app d s = constSimplex f d)

include hS in
/-- A constant value is constant at the value of each path. -/
theorem map_app_eq_constSimplex_obj {i j : SimplicialThickening J} {d : SimplexCategoryᵒᵖ}
    (s : (sHom i j).obj d) (k : Fin (d.unop.len + 1)) :
    (S.map i j).app d s =
      constSimplex ((underlying S).map ((s : ComposableArrows _ _).obj k)) d := by
  obtain ⟨f, hf⟩ := hS i j d s
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop k).op
  refine hf.trans (congrArg (fun g => constSimplex g d) ((homEquiv' _ _).injective ?_))
  rw [underlying_map, Equiv.apply_symm_apply, ← constSimplex_zero, ← map_constSimplex f θ, ← hf]
  exact (NatTrans.naturality_apply (S.map i j) θ s).symm.trans
    (congrArg _ (ComposableArrows.ext₀ rfl))

include hS in
/-- A simplicial functor with constant values is that of a chain of maps. -/
theorem exists_eq_ofOrderFunctor : ∃ F : J ⥤ C, S = ofOrderFunctor F := by
  have key : ∀ {i j : SimplicialThickening J} (p : i ⟶ j), (underlying S).map p =
      (underlying S).map (edgePath i.as j.as (SimplicialThickening.Path.le p)) := fun p => by
    have h := map_app_eq_constSimplex_obj hS (d := op ⦋1⦌) (ComposableArrows.mk₁ (edgePathHom p))
    exact eq_of_constSimplex_eq ((h 1).symm.trans (h 0))
  let F : J ⥤ C :=
    { obj := fun i => S.obj ⟨i⟩
      map := fun {i j} f => (underlying S).map (edgePath i j (leOfHom f))
      map_id := fun i => by
        rw [edgePath_self]
        exact (underlying S).map_id _
      map_comp := fun {i j k} f g =>
        (key (edgePath i j (leOfHom f) ≫ edgePath j k (leOfHom g))).symm.trans
          ((underlying S).map_comp _ _) }
  refine ⟨F, EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_⟩
  ext d s
  have hle := SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0)
  exact (map_app_eq_constSimplex_obj hS s 0).trans
    ((congrArg (fun g => constSimplex g d) (key _)).trans (constMap_app F i j hle d s).symm)

end Constant

/-- A simplex of the coherent nerve comes from the nerve exactly when its values are constant. -/
theorem exists_ofNerve_app_eq_iff {d : SimplexCategoryᵒᵖ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C) :
    (∃ x : (nerve C).obj d, (ofNerve C).app d x = S) ↔
      ∀ (i j : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) (d' : SimplexCategoryᵒᵖ)
        (s : (sHom i j).obj d'),
        ∃ f : S.obj i ⟶ S.obj j, (S.map i j).app d' s = constSimplex f d' := by
  constructor
  · rintro ⟨x, rfl⟩ i j d' s
    exact ⟨_, constMap_app (down.{v} d.unop.len ⋙ x) i j
      (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0)) d' s⟩
  · intro hS
    obtain ⟨F, rfl⟩ := exists_eq_ofOrderFunctor hS
    refine ⟨up.{v} d.unop.len ⋙ F, congrArg ofOrderFunctor ?_⟩
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f =>
      heq_of_eq (congrArg F.map (Subsingleton.elim _ _))

/-! ### Conjugates by retractions -/

/-- The conjugate of a constant value is constant. -/
theorem functor_map_app_eq_constSimplex (R : RetractData S)
    {i j : SimplicialThickening J} {d : SimplexCategoryᵒᵖ} {s : (sHom i j).obj d}
    {f : S.obj i ⟶ S.obj j} (h : (S.map i j).app d s = constSimplex f d) :
    (R.functor.map i j).app d s = constSimplex (R.incl i.as ≫ f ≫ R.proj j.as) d := by
  change sComp (constSimplex (R.incl i.as) d)
    (sComp ((S.map i j).app d s) (constSimplex (R.proj j.as) d)) = _
  rw [h, sComp_constSimplex, sComp_constSimplex]

/-- If retractions that detect simplices have constant conjugates of a value, it is constant. -/
theorem exists_map_app_eq_constSimplex {ι : Type*} (R : ι → RetractData S)
    {i j : SimplicialThickening J} {d : SimplexCategoryᵒᵖ} (s : (sHom i j).obj d)
    (hR : ∀ k, ∃ g : (R k).obj i.as ⟶ (R k).obj j.as,
      ((R k).functor.map i j).app d s = constSimplex g d)
    (hext : ∀ w w' : (sHom (S.obj i) (S.obj j)).obj d,
      (∀ k, sComp w (constSimplex ((R k).proj j.as) d) =
        sComp w' (constSimplex ((R k).proj j.as) d)) → w = w') :
    ∃ f : S.obj i ⟶ S.obj j, (S.map i j).app d s = constSimplex f d := by
  let w := (S.map i j).app d s
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  let f := (homEquiv' (S.obj i) (S.obj j)).symm ((sHom _ _).map θ w)
  refine ⟨f, hext _ _ fun k => ?_⟩
  obtain ⟨g, hg⟩ := hR k
  have h₁ : sComp w (constSimplex ((R k).proj j.as) d) = constSimplex ((R k).proj i.as ≫ g) d := by
    rw [← sComp_constSimplex, ← hg]
    refine ((R k).absorb i.as j.as d s).symm.trans ?_
    rw [← sComp_constSimplex, sComp_assoc]
    rfl
  have h₂ : f ≫ (R k).proj j.as = (R k).proj i.as ≫ g := by
    refine eq_of_constSimplex_eq (d := op ⦋0⦌) ?_
    have h := congrArg ((sHom _ _).map θ) h₁
    rw [sComp_map, map_constSimplex] at h
    refine Eq.trans ?_ (h.trans (map_constSimplex _ θ))
    rw [← sComp_constSimplex, constSimplex_zero f]
    exact congrArg (fun u => sComp u _) ((homEquiv' _ _).apply_symm_apply _)
  rw [sComp_constSimplex, h₂]
  exact h₁

end Checks.ConstantValues
