/-
Equivalent families of finitely cocomplete linear categories and equivalent algebras of 1-cells.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Equivalence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.TensorAlgebra.Values

/-!
# Equivalent families of linear categories

Two finitely cocomplete linear categories that are equivalent as families with one member are
equivalent.  If the algebras of 1-cells from an object to itself are equivalent diagrams for two
objects, then there is an equivalence of the linear categories of such 1-cells that preserves the
identity.

* `ComparisonTheorems.TCPresentation.RexOp.exists_isEquivalence`: families with one member.
* `ComparisonTheorems.TCPresentation.HasRightExactComposition.exists_isEquivalence_unit`: algebras.
-/

universe w u u'

open CategoryTheory Simplicial SSet TensorCat InfinityCat

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k]

/-- Equivalent families with one member are equivalent linear categories. -/
theorem RexOp.exists_isEquivalence {C D : Fin 1 → RexCat.{w, w, w + 1} k}
    (E : Bicategory.Equivalence (B := RexOp.{w} k) ⟨1, C⟩ ⟨1, D⟩) :
    ∃ F : C 0 ⥤ D 0, F.IsEquivalence ∧ rexFunctors k (C 0) (D 0) F ∧
      ∀ c : ∀ i, C i, E.hom.functor.obj c (0 : Fin 1) = F.obj (c 0) := by
  obtain ⟨C, rfl⟩ : ∃ C₀, C = fun _ => C₀ :=
    ⟨C 0, funext fun t => congrArg C (Subsingleton.elim t 0)⟩
  obtain ⟨D, rfl⟩ : ∃ D₀, D = fun _ => D₀ :=
    ⟨D 0, funext fun t => congrArg D (Subsingleton.elim t 0)⟩
  change Bicategory.Equivalence (RexOp.one C) (RexOp.one D) at E
  obtain ⟨f, g, e, e', -⟩ := E
  have hf : f.index (0 : Fin 1) = some 0 := by
    have h : (f.index (0 : Fin 1)).bind g.index = some 0 := congrFun e.inv.2 (0 : Fin 1)
    obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 h
    rwa [Subsingleton.elim j (0 : Fin 1)] at hj
  have key {C D : RexCat.{w, w, w + 1} k} {f : RexOp.one C ⟶ RexOp.one D}
      {g : RexOp.one D ⟶ RexOp.one C} (e : f ≫ g ≅ 𝟙 _) :
      Nonempty (RexOp.Hom.toFunctor f ⋙ RexOp.Hom.toFunctor g ≅ 𝟭 C) := by
    let P (C : RexCat.{w, w, w + 1} k) : C ⥤ (RexOp.one C).total :=
      Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1))
    let E (C : RexCat.{w, w, w + 1} k) : (RexOp.one C).total ⥤ C :=
      Pi.eval (fun _ : Fin 1 => (C : Type (w + 1))) 0
    have h : E D ⋙ P D = 𝟭 (RexOp.one D).total := Functor.pi_ext _ _ fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    let e₀ : f.functor ⋙ g.functor ≅ 𝟭 _ :=
      ⟨e.hom.natTrans, e.inv.natTrans, congrArg Hom₂.natTrans e.hom_inv_id,
        congrArg Hom₂.natTrans e.inv_hom_id⟩
    exact ⟨Functor.isoWhiskerLeft (P C) (Functor.isoWhiskerLeft f.functor
      (Functor.isoWhiskerRight (eqToIso h) (g.functor ⋙ E C)) ≪≫
        Functor.isoWhiskerRight e₀ (E C))⟩
  obtain ⟨η⟩ := key e.symm
  obtain ⟨ε⟩ := key e'
  refine ⟨_, (CategoryTheory.Equivalence.mk _ _ η.symm ε).isEquivalence_functor,
    RexOp.Hom.rexFunctors_toFunctor f hf, fun c => ?_⟩
  exact congrArg (fun c => f.functor.obj c (0 : Fin 1))
    (funext fun t => congrArg c (Subsingleton.elim t 0))

namespace HasRightExactComposition

variable {E : Type u} [Bicategory.{w, w + 1} E] [∀ x y : E, Preadditive (x ⟶ y)]
  [∀ x y : E, Linear k (x ⟶ y)] {E' : Type u'} [Bicategory.{w, w + 1} E']
  [∀ x y : E', Preadditive (x ⟶ y)] [∀ x y : E', Linear k (x ⟶ y)] {x : E} {y : E'}
  (hx : HasRightExactComposition k fun _ : Fin 1 => x)
  (hy : HasRightExactComposition k fun _ : Fin 1 => y)

/-- The algebra of 1-cells from an object to itself has the identity at the map from `[1]` to `[0]`.
-/
theorem cells_map_unit (c : Str ((fun _ : Fin 1 => x) ∘ (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom)) :
    (hx.cells.map (ordinalEdge (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).functor.obj c
      (0 : Fin 1) = 𝟙 x :=
  (congrArg (fun F : Str _ ⥤ Str _ => F.obj c (0 : Fin 1))
    (cells_map_functor hx (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).trans
      (congrArg (fun v => (Str.compose _ v).obj c) (Chain.word_self (n := 0) (i := 0) le_rfl))

/-- Objects whose algebras of 1-cells to themselves are equivalent have equivalent linear categories
of such 1-cells, and the equivalence preserves the identity. -/
theorem exists_isEquivalence_unit (e : Bicategory.Equivalence
    (B := Diagrams (NDelta.over.{w + 2} fun _ => ⦋0⦌) (RexOp.{w} k)) ⟨hx.cells⟩ ⟨hy.cells⟩) :
    ∃ F : (x ⟶ x) ⥤ (y ⟶ y), F.IsEquivalence ∧ rexFunctors k (x ⟶ x) (y ⟶ y) F ∧
      Nonempty (F.obj (𝟙 x) ≅ 𝟙 y) := by
  let γ : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  obtain ⟨F, hF, hF', h⟩ :=
    RexOp.exists_isEquivalence (Diagrams.valueEquivalence e (ordinalVertex (γ ≫ 𝟙 _)))
  let c : ∀ i : Fin 0, (hx.cells.obj (ordinalVertex (𝟙 ⦋0⦌))).cat i := fun i => i.elim0
  let η := e.hom.naturality (ordinalEdge (𝟙 ⦋0⦌) γ)
  let η₀ : RexOp.Hom.functor _ ≅ RexOp.Hom.functor _ :=
    ⟨η.hom.natTrans, η.inv.natTrans, congrArg RexOp.Hom₂.natTrans η.hom_inv_id,
      congrArg RexOp.Hom₂.natTrans η.inv_hom_id⟩
  refine ⟨F, hF, hF', ⟨eqToIso ?_ ≪≫ Pi.isoApp (η₀.app c) (0 : Fin 1) ≪≫ eqToIso ?_⟩⟩
  · exact (congrArg F.obj (cells_map_unit hx c).symm).trans (h _).symm
  · exact cells_map_unit hy _

end HasRightExactComposition

end ComparisonTheorems.TCPresentation
