/-
Functors between module categories with a comparison of the actions, on nerves.
-/
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.ActionLaws
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Linear functors on nerves

An oplax linear functor `F` between categories on which a monoidal category acts has maps
`F (c · m) ⟶ c · F m`.  They give a homotopy between the two maps of nerves.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.nerveComparison`: the homotopy.
* `ComplementaryLemmas.NerveMonoidal.nerveComparison_component`: its components are the given maps.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  MonoidalLeftAction

namespace ComplementaryLemmas.NerveMonoidal

variable (C : Type u) {M M' : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
  [MonoidalLeftAction C M] [Category.{v} M'] [MonoidalLeftAction C M'] (F : M ⥤ M')

/-- The functor `(c, m) ↦ c · F m`. -/
@[simps]
def actionAfter : C × M ⥤ M' where
  obj p := p.1 ⊙ₗ F.obj p.2
  map f := f.1 ⊙ₗₘ F.map f.2

variable [F.OplaxLeftLinear C]

/-- The maps `F (c · m) ⟶ c · F m` of an oplax linear functor, as a natural transformation of
functors of the pair. -/
@[simps]
def comparisonTrans : actionFunctor C M ⋙ F ⟶ actionAfter C F where
  app p := Functor.OplaxLeftLinear.δₗ F p.1 p.2
  naturality p q f := by
    change F.map (f.1 ⊙ₗₘ f.2) ≫ Functor.OplaxLeftLinear.δₗ F q.1 q.2 =
      Functor.OplaxLeftLinear.δₗ F p.1 p.2 ≫ (f.1 ⊙ₗₘ F.map f.2)
    rw [actionHom_def, F.map_comp, Category.assoc, Functor.OplaxLeftLinear.δₗ_naturality_right,
      Functor.OplaxLeftLinear.δₗ_naturality_left_assoc, actionHom_def]

/-- The comparison of the actions along a functor, as a homotopy of maps of nerves. -/
noncomputable def nerveComparison :
    Homotopy (nerveAct C M ≫ nerveMap F) ((nerve C ◁ nerveMap F) ≫ nerveAct C M') :=
  natHomotopy (pairMap C M) (comparisonTrans C F) rfl rfl

variable {C}

/-- The components of the homotopy are the maps `F (c · m) ⟶ c · F m`. -/
theorem nerveComparison_component (c : C) (m : M) :
    ((nerveComparison C F).component
      ((ComposableArrows.mk₀ c, ComposableArrows.mk₀ m) : (nerve C ⊗ nerve M) _⦋0⦌)).edge =
      ComposableArrows.mk₁ (Functor.OplaxLeftLinear.δₗ F c m) :=
  natHomotopy_component ..

section Components

variable {K : SSet.{max u v}} {m : K ⟶ nerve M} {k : K _⦋0⦌} {z z' : M}

theorem map_app_zero (hm : m.app _ k = ComposableArrows.mk₀ z) :
    (m ≫ nerveMap F).app _ k = ComposableArrows.mk₀ (F.obj z) :=
  (congrArg ((nerveMap F).app _) hm).trans (ComposableArrows.ext₀ rfl)

theorem componentAt_map {t : K ⊗ Δ[1] ⟶ nerve M} {f : z ⟶ z'}
    (ht : componentAt t k = ComposableArrows.mk₁ f) :
    componentAt (t ≫ nerveMap F) k = ComposableArrows.mk₁ (F.map f) :=
  (congrArg ((nerveMap F).app _) ht).trans (nerveMap_app_mk₁ F f)

end Components

end ComplementaryLemmas.NerveMonoidal
