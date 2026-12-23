import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainCurry
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations

/-!
# Diagrams of values on a product with a simplex

A diagram of chains of 2-cells in a bicategory `B` and a simplicial set with a map to the nerve of a
category give a diagram of values on the product of the two shapes.  At a vertex it is the diagram
of the values of the object of `B`.  For a chain of 2-cells between two 1-cells it is the chain of
the modifications of the 2-cells.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.valuesOver`: the diagram on the product.
* `ComparisonTheorems.TCPresentation.curry_obj_valuesOver`: its restriction to a vertex.
* `ComparisonTheorems.TCPresentation.valuesOver_eq_const`: the case of a point.
* `ComparisonTheorems.TCPresentation.curry_valuesOver`: the case of a chain of 2-cells.
-/

universe u w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve
open CartesianMonoidalCategory (fst snd lift)
open MonoidalCategoryStruct (tensorHom tensorObj)
open SSet.stdSimplex (obj₀Equiv)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {l : SimplexCategory}

section

variable (X : Diagram L (Chains B l)) {v w : L _⦋0⦌}

/-- The 1-cells of a diagram of chains at a degenerate edge. -/
theorem map_id_obj (i : Fin (l.len + 1)) : Functor.obj (X.map (.id v)) i = 𝟙 (X.obj v).as :=
  congrArg (fun F => Functor.obj F i) (X.map_id v)

/-- The 2-cells of a diagram of chains at a triangle with a degenerate first edge. -/
theorem comp_idComp_app (a : Edge v w) (i : Fin (l.len + 1)) :
    (X.comp (.idComp a)).app i ≍ λ_ (Functor.obj (X.map a) i) := by
  have key {x y : Chains B l} {j : x ⟶ x} (hj : j = 𝟙 x) {f : x ⟶ y} {θ : j ≫ f ≅ f}
      (h : j ≫ f = 𝟙 x ≫ f) (hθ : θ.hom = eqToHom h ≫ (λ_ f).hom) :
      θ.app i ≍ λ_ (Functor.obj f i) := by
    subst hj
    refine heq_of_eq (Iso.ext ?_)
    exact congrArg (fun t => NatTrans.app t i) (hθ.trans (Category.id_comp _))
  exact key (X.map_id v) _ (X.comp_idComp a)

/-- The 2-cells of a diagram of chains at a triangle with a degenerate second edge. -/
theorem comp_compId_app (a : Edge v w) (i : Fin (l.len + 1)) :
    (X.comp (.compId a)).app i ≍ ρ_ (Functor.obj (X.map a) i) := by
  have key {x y : Chains B l} {j : y ⟶ y} (hj : j = 𝟙 y) {f : x ⟶ y} {θ : f ≫ j ≅ f}
      (h : f ≫ j = f ≫ 𝟙 y) (hθ : θ.hom = eqToHom h ≫ (ρ_ f).hom) :
      θ.app i ≍ ρ_ (Functor.obj f i) := by
    subst hj
    refine heq_of_eq (Iso.ext ?_)
    exact congrArg (fun t => NatTrans.app t i) (hθ.trans (Category.id_comp _))
  exact key (X.map_id w) _ (X.comp_compId a)

end

/-- The 2-cells of values of equal composites are equal. -/
theorem valueComp_heq {x y z : B} {p q r : C} {f f' : x ⟶ y} (hf : f = f') {g g' : y ⟶ z}
    (hg : g = g') {h h' : x ⟶ z} (hh : h = h') {c : f ≫ g ≅ h} {c' : f' ≫ g' ≅ h'} (hc : c ≍ c')
    {u u' : p ⟶ q} (hu : u = u') {v v' : q ⟶ r} (hv : v = v') {w w' : p ⟶ r} (e : u ≫ v = w)
    (e' : u' ≫ v' = w') : valueComp Φ c e ≍ valueComp Φ c' e' := by
  subst hf hg hh hc hu hv e e'
  rfl

variable (X : Diagram L (Chains B l)) (P : K ⟶ nerve C)

/-- The diagram of values on a product. -/
abbrev valuesOver : Diagram (tensorObj K L) (Chains D l) :=
  valueDiagram Φ (X.comap (snd K L)) (fst K L ≫ P)

/-- The restriction of a diagram of values in the second variable. -/
theorem comap_valuesOver {K' : SSet.{u}} (f : K' ⟶ K) :
    (valuesOver Φ X P).comap (tensorHom f (𝟙 L)) = valuesOver Φ X (f ≫ P) := by
  have h₁ : tensorHom f (𝟙 L) ≫ snd K L = snd K' L := by simp
  have h₂ : tensorHom f (𝟙 L) ≫ fst K L ≫ P = fst K' L ≫ f ≫ P := by simp
  exact congrArg₂ (fun a b => valueDiagram Φ (X.comap a) b) h₁ h₂

/-- The diagram of values at a vertex. -/
theorem curry_obj_valuesOver (v : L _⦋0⦌) :
    Curry.obj (valuesOver Φ X P) v = Chains.constObj l (valuesAt Φ P (X.obj v)) := by
  have hmap {s t : K _⦋0⦌} (e : Edge s t) : (valuesOver Φ X P).map (prodEdge e (.id v)) =
      (Functor.const _).obj ((valueMap Φ (X.obj v).as _ (nerve.homEquiv (e.map P))).obj (𝟙 _)) :=
    (congrArg (· ⋙ valueMap Φ _ _ (nerve.homEquiv (e.map P))) (X.map_id v)).trans
      (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
        heq_of_eq ((valueMap Φ _ _ _).map_id _))
  refine congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl) (fun e => heq_of_eq (hmap e))
    fun {s t r e f g} T => ?_)
  refine Chains.comp_heq_of_app rfl rfl rfl (heq_of_eq (hmap e)) (heq_of_eq (hmap f))
    (heq_of_eq (hmap g)) fun i => ?_
  have h := map_id_obj X (v := v) i
  refine valueComp_heq Φ h h h ((comp_idComp_app X (.id v) i).trans ?_) rfl rfl
    (nerve.homEquiv_comp (T.map P)) (nerve.homEquiv_comp (T.map P))
  rw [h]
  exact HEq.rfl

/-- The diagram of values on a product with a point is constant. -/
theorem valuesOver_eq_const (X : Diagram (Δ[0] : SSet.{u}) (Chains B l)) : valuesOver Φ X P =
    Chains.constDiagram l
      ((valuesAt Φ P (X.obj (obj₀Equiv.symm 0)).as).as.comap (fst K Δ[0])) := by
  have h : fst K Δ[0] ≫ lift (𝟙 K) (SSet.const (obj₀Equiv.symm 0)) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (congrArg (valuesOver Φ X P).comap h).symm.trans
    (congrArg (fun Y => Y.as.comap (fst K Δ[0])) (curry_obj_valuesOver Φ X P _))

section Chain

variable (X : Diagram (Δ[1] : SSet.{u}) (Chains B l))

/-- The diagram of values on a product with `Δ[1]` is the chain of the modifications of the
2-cells. -/
theorem curry_valuesOver : curry (valuesOver Φ X P) = arrowDiagram (Chains.ofChain
    (X.map edge₁ ⋙ valueTrans Φ P (X.obj (obj₀Equiv.symm 0)).as (X.obj (obj₀Equiv.symm 1)).as)) :=
  have hid (x : K _⦋0⦌) : nerve.homEquiv ((Edge.id x).map P) = 𝟙 (nerveEquiv (P.app _ x)) :=
    (congrArg nerve.homEquiv (Edge.map_id x P)).trans (nerve.homEquiv_id _)
  Chains.curry_eq_ofChain _
    (A := fun e i => valueComp Φ (λ_ (Functor.obj (X.map edge₁) i))
      (Category.comp_id (nerve.homEquiv (e.map P))))
    (C := fun e i => valueComp Φ (ρ_ (Functor.obj (X.map edge₁) i))
      (Category.id_comp (nerve.homEquiv (e.map P))))
    (fun _ _ => rfl) (curry_obj_valuesOver Φ X P _) (curry_obj_valuesOver Φ X P _)
    (fun x => heq_of_eq (congrArg (fun u => X.map edge₁ ⋙ valueMap Φ _ _ u) (hid x)))
    (fun _ _ => HEq.rfl)
    (fun {_ y} e i => by
      exact valueComp_heq Φ (map_id_obj X i) rfl rfl (comp_idComp_app X edge₁ i) rfl (hid y)
        (nerve.homEquiv_comp ((Edge.CompStruct.compId e).map P)) _)
    fun {x _} e i => by
      exact valueComp_heq Φ rfl (map_id_obj X i) rfl (comp_compId_app X edge₁ i) (hid x) rfl
        (nerve.homEquiv_comp ((Edge.CompStruct.idComp e).map P)) _

end Chain

end ComparisonTheorems.TCPresentation
