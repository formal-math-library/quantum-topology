import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.InfinityTests.FiniteCoproducts
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Checks of the models of an algebraic theory

A simplex of the functor category lies in the models exactly when its vertices do.  For categories,
the models are the functors that preserve finite products in the usual sense.  So the models of a
Lawvere theory in sets are the usual ones: a representable functor is a model, and a constant
functor is a model only if its value has one element.
-/

namespace SSet.ModelsSanity

open CategoryTheory Limits Simplicial Opposite MonoidalCategory MonoidalClosed

universe v u

section Functors

variable {X Y Z : SSet.{u}}

/-- A functor is a model exactly when it preserves finite products. -/
theorem diagramVertex_mem_iff (F : X ⟶ Y) :
    diagramVertex F ∈ (models X Y).obj (op ⦋0⦌) ↔ SSet.PreservesFiniteProducts F := by
  rw [models, vertex_mem_fullSubcomplex_iff_pred, homOfVertex_diagramVertex_eq]

/-- A transformation, or a chain of them, lies in the models exactly when the functors that it
connects do. -/
theorem mem_iff_forall_vertex {n : ℕ} (σ : ((ihom X).obj Y) _⦋n⦌) :
    σ ∈ (models X Y).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), ((ihom X).obj Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈
        (models X Y).obj (op ⦋0⦌) := by
  simp only [models, vertex_mem_fullSubcomplex_iff_pred]
  rw [mem_fullSubcomplex_iff_vertices]
  refine ⟨fun h i => h _, fun h f => ?_⟩
  rw [SimplexCategory.eq_const_of_zero f]
  exact h _

/-- The models in an infinity-category form an infinity-category. -/
theorem quasicategory_models [Y.Quasicategory] : (models X Y : SSet.{u}).Quasicategory :=
  InfinityCat.quasicategory_fullSubcomplex
    (P := {F | SSet.PreservesFiniteProducts (homOfVertex F)})

/-- Composites of functors that preserve finite coproducts preserve them. -/
theorem preservesFiniteCoproducts_comp {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : InfinityCat.PreservesFiniteCoproducts F) (hG : InfinityCat.PreservesFiniteCoproducts G) :
    InfinityCat.PreservesFiniteCoproducts (F ≫ G) := by
  intro K _ _ p c hc
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K p c hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K _ c₁ h₁
  rw [MapsToColimit, ← Category.assoc]
  exact ⟨c₂, by rw [a₂, a₁]; rfl, by
    rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- Isomorphisms preserve finite coproducts. -/
theorem preservesFiniteCoproducts_of_isIso [X.Quasicategory] (F : X ⟶ Y) [IsIso F] :
    InfinityCat.PreservesFiniteCoproducts F := fun _ _ _ _ c hc =>
  ((InfinityCat.isEquivalence_of_isIso F).mapsToColimit_iff c).2 hc

end Functors

section Nerve

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']

/-- The nerve of a functor preserves finite products exactly when the functor does. -/
theorem preservesFiniteProducts_nerveMap_iff (G : D ⥤ D') :
    SSet.PreservesFiniteProducts (nerveMap G) ↔ Limits.PreservesFiniteProducts G := by
  have e : nerveMap G.op ≫ (nerveOppositeIso D').hom =
    (nerveOppositeIso D).hom ≫ opFunctor.map (nerveMap G) := rfl
  have := JoyalHorn.quasicategory_op (S := nerve D)
  have := JoyalHorn.quasicategory_op (S := nerve D')
  constructor
  · intro h
    have h' : InfinityCat.PreservesFiniteCoproducts (nerveMap G.op) := by
      rw [(Iso.eq_comp_inv _).2 e]
      exact preservesFiniteCoproducts_comp (preservesFiniteCoproducts_comp
        (preservesFiniteCoproducts_of_isIso _) h) (preservesFiniteCoproducts_of_isIso _)
    have := (InfinityCat.preservesFiniteCoproducts_nerveMap_iff_limits G.op).1 h'
    exact preservesFiniteProducts_unop G.op
  · intro h
    have h' := (InfinityCat.preservesFiniteCoproducts_nerveMap_iff_limits G.op).2
      (preservesFiniteCoproducts_op G)
    change InfinityCat.PreservesFiniteCoproducts (opFunctor.map (nerveMap G))
    rw [← (Iso.inv_comp_eq _).2 e]
    exact preservesFiniteCoproducts_comp (preservesFiniteCoproducts_of_isIso _)
      (preservesFiniteCoproducts_comp h' (preservesFiniteCoproducts_of_isIso _))

/-- The models of a category in a category are the functors that preserve finite products. -/
theorem mem_models_nerve_iff (F : ((ihom (nerve D)).obj (nerve D')) _⦋0⦌) :
    F ∈ (models (nerve D) (nerve D')).obj (op ⦋0⦌) ↔
      ∃ G : D ⥤ D', Limits.PreservesFiniteProducts G ∧ F = diagramVertex (nerveMap G) := by
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ : ∃ φ, F = diagramVertex φ := ⟨_, (diagramVertex_homOfVertex_eq F).symm⟩
    refine ⟨InfinityCat.functorOfNerveMap φ, ?_, ?_⟩
    · rw [← preservesFiniteProducts_nerveMap_iff, InfinityCat.nerveMap_functorOfNerveMap]
      exact (diagramVertex_mem_iff φ).1 h
    · rw [InfinityCat.nerveMap_functorOfNerveMap]
  · rintro ⟨G, hG, rfl⟩
    exact (diagramVertex_mem_iff _).2 ((preservesFiniteProducts_nerveMap_iff G).2 hG)

end Nerve

section Sets

variable {T : Type (v + 1)} [Category.{v} T]

/-- A representable functor is a model of a theory in sets. -/
theorem coyoneda_mem_models (t : T) :
    diagramVertex (nerveMap (coyoneda.obj (op t))) ∈
      (models (nerve T) (nerve (Type v))).obj (op ⦋0⦌) :=
  (mem_models_nerve_iff.{v, v + 1} _).2 ⟨_, inferInstance, rfl⟩

/-- A constant functor on a theory is a model in sets exactly when its value has one element. -/
theorem const_mem_models_iff [Limits.HasFiniteProducts T] (A : Type v) :
    diagramVertex (nerveMap ((Functor.const T).obj A)) ∈
      (models (nerve T) (nerve (Type v))).obj (op ⦋0⦌) ↔ Nonempty (Unique A) := by
  rw [diagramVertex_mem_iff, preservesFiniteProducts_nerveMap_iff.{v, v + 1}]
  constructor
  · intro h
    exact ⟨Types.isTerminalEquivUnique A (terminalIsTerminal.isTerminalObj
      ((Functor.const T).obj A))⟩
  · rintro ⟨h⟩
    exact ⟨fun n => ⟨fun {K} => ⟨fun {c} _ => ⟨{
      lift _ := ↾fun _ => h.default
      fac _ _ := by ext; exact Subsingleton.elim (α := A) _ _
      uniq _ _ _ := by ext; exact Subsingleton.elim (α := A) _ _ }⟩⟩⟩⟩

end Sets

end SSet.ModelsSanity
