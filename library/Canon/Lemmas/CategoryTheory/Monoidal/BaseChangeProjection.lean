import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormulaTransfer

/-!
# Base change followed by the projection formula

Let `g ⊣ g'` and `p ⊣ p'` be adjunctions, `p` strong monoidal, in a square `e : f p ⟶ g q` whose
exchange map `f (g' w) ⟶ p' (q w)` is invertible.  If in addition the projection maps of `p` are
invertible, so is the map `x ⊗ f (g' w) ⟶ p' (p x ⊗ q w)` adjunct to the counit of `g`, and the
same with the factors exchanged.  For pullbacks and pushforwards this computes a pushforward of
an exterior product (Ben-Zvi–Francis–Nadler, Theorem 4.7).

## Main results

* `CategoryTheory.Adjunction.isIso_tensor_baseChange`,
  `CategoryTheory.Adjunction.isIso_baseChange_tensor`: the two maps are invertible.
* `CategoryTheory.Adjunction.isIso_of_universal_counit_baseChange`,
  `CategoryTheory.Adjunction.isIso_of_universal_counit_baseChange_right`: the same, the values
  of the right adjoints being given by universal maps.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {C : Type u₃} [Category.{v₃} C] {T : Type u₄} [Category.{v₄} T] [MonoidalCategory T]
  {g : A ⥤ C} {g' : C ⥤ A} (adjg : g ⊣ g') {f : A ⥤ B}
  {p : B ⥤ T} [p.Monoidal] {p' : T ⥤ B} (adjp : p ⊣ p') {q : C ⥤ T}
  (e : f ⋙ p ⟶ g ⋙ q)

/-- **Base change, then the projection formula.**  The map `x ⊗ f (g' w) ⟶ p' (p x ⊗ q w)`
adjunct to the counit is invertible when the exchange map and the projection map are. -/
theorem isIso_tensor_baseChange (x : B) (w : C)
    [IsIso (exchangeMap adjg adjp e w)]
    [IsIso (adjp.projectionMap x (q.obj w))] :
    IsIso (adjp.homEquiv (x ⊗ f.obj (g'.obj w)) (p.obj x ⊗ q.obj w)
      (δ p x (f.obj (g'.obj w)) ≫
        p.obj x ◁ (e.app (g'.obj w) ≫ q.map (adjg.counit.app w)))) := by
  let m := exchangeMap adjg adjp e w
  have key : adjp.homEquiv (x ⊗ f.obj (g'.obj w)) (p.obj x ⊗ q.obj w)
      (δ p x (f.obj (g'.obj w)) ≫ p.obj x ◁ (e.app (g'.obj w) ≫ q.map (adjg.counit.app w))) =
      x ◁ m ≫ adjp.projectionMap x (q.obj w) := by
    apply (adjp.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, adjp.homEquiv_naturality_left_symm, projectionMap,
      Equiv.symm_apply_apply, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    exact ((adjp.homEquiv _ _).symm_apply_apply _).symm.trans (adjp.homEquiv_counit _ _ m)
  rw [key]
  infer_instance

/-- Base change, then the projection formula, with the factors exchanged. -/
theorem isIso_baseChange_tensor (x : B) (w : C)
    [IsIso (exchangeMap adjg adjp e w)]
    [IsIso (adjp.projectionMapRight (q.obj w) x)] :
    IsIso (adjp.homEquiv (f.obj (g'.obj w) ⊗ x) (q.obj w ⊗ p.obj x)
      (δ p (f.obj (g'.obj w)) x ≫
        (e.app (g'.obj w) ≫ q.map (adjg.counit.app w)) ▷ p.obj x)) := by
  let m := exchangeMap adjg adjp e w
  have key : adjp.homEquiv (f.obj (g'.obj w) ⊗ x) (q.obj w ⊗ p.obj x)
      (δ p (f.obj (g'.obj w)) x ≫ (e.app (g'.obj w) ≫ q.map (adjg.counit.app w)) ▷ p.obj x) =
      m ▷ x ≫ adjp.projectionMapRight (q.obj w) x := by
    apply (adjp.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, adjp.homEquiv_naturality_left_symm, projectionMapRight,
      Equiv.symm_apply_apply, ← δ_natural_left_assoc, ← MonoidalCategory.comp_whiskerRight]
    congr 2
    exact ((adjp.homEquiv _ _).symm_apply_apply _).symm.trans (adjp.homEquiv_counit _ _ m)
  rw [key]
  infer_instance

/-- **Base change, then the projection formula, from universal counits.**  If universal maps stand
for the values of the two right adjoints, the map adjunct to the first along the square, tensored
with `x`, is invertible. -/
theorem isIso_of_universal_counit_baseChange {x : B} {w : C} {r : A} {r' : B}
    (c : g.obj r ⟶ w) (c' : p.obj r' ⟶ p.obj x ⊗ q.obj w)
    (hc : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ≫ c)
    (hc' : ∀ V, Function.Bijective fun z : V ⟶ r' => p.map z ≫ c')
    (d : x ⊗ f.obj r ⟶ r')
    (hd : p.map d ≫ c' = δ p x (f.obj r) ≫ p.obj x ◁ (e.app r ≫ q.map c))
    [IsIso (exchangeMap adjg adjp e w)]
    [IsIso (adjp.projectionMap x (q.obj w))] : IsIso d := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adjg c hc
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_counit adjp c' hc'
  have := adjg.isIso_tensor_baseChange adjp e x w
  have he := e.naturality φ.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at he
  have key : x ◁ f.map φ.hom ≫ adjp.homEquiv _ (p.obj x ⊗ q.obj w)
      (δ p x (f.obj (g'.obj w)) ≫ p.obj x ◁ (e.app (g'.obj w) ≫ q.map (adjg.counit.app w))) =
        d ≫ φ'.hom := by
    apply (adjp.homEquiv _ _).symm.injective
    rw [← adjp.homEquiv_naturality_left, Equiv.symm_apply_apply, adjp.homEquiv_counit, p.map_comp,
      Category.assoc, hφ', hd, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      reassoc_of% he, ← Functor.map_comp q, hφ]
  have : IsIso (d ≫ φ'.hom) := key ▸ inferInstance
  exact IsIso.of_isIso_comp_right d φ'.hom

/-- Base change, then the projection formula, from universal counits, with the factors
exchanged. -/
theorem isIso_of_universal_counit_baseChange_right {x : B} {w : C} {r : A} {r' : B}
    (c : g.obj r ⟶ w) (c' : p.obj r' ⟶ q.obj w ⊗ p.obj x)
    (hc : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ≫ c)
    (hc' : ∀ V, Function.Bijective fun z : V ⟶ r' => p.map z ≫ c')
    (d : f.obj r ⊗ x ⟶ r')
    (hd : p.map d ≫ c' = δ p (f.obj r) x ≫ (e.app r ≫ q.map c) ▷ p.obj x)
    [IsIso (exchangeMap adjg adjp e w)]
    [IsIso (adjp.projectionMapRight (q.obj w) x)] : IsIso d := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adjg c hc
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_counit adjp c' hc'
  have := adjg.isIso_baseChange_tensor adjp e x w
  have he := e.naturality φ.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at he
  have key : f.map φ.hom ▷ x ≫ adjp.homEquiv _ (q.obj w ⊗ p.obj x)
      (δ p (f.obj (g'.obj w)) x ≫ (e.app (g'.obj w) ≫ q.map (adjg.counit.app w)) ▷ p.obj x) =
        d ≫ φ'.hom := by
    apply (adjp.homEquiv _ _).symm.injective
    rw [← adjp.homEquiv_naturality_left, Equiv.symm_apply_apply, adjp.homEquiv_counit, p.map_comp,
      Category.assoc, hφ', hd, ← δ_natural_left_assoc, ← MonoidalCategory.comp_whiskerRight,
      reassoc_of% he, ← Functor.map_comp q, hφ]
  have : IsIso (d ≫ φ'.hom) := key ▸ inferInstance
  exact IsIso.of_isIso_comp_right d φ'.hom

end CategoryTheory.Adjunction
