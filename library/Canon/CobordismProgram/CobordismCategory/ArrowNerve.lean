import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The nerve and the classifying space of a topological category

In a topological category the objects and the morphisms form spaces. The strings of composable
morphisms then form a simplicial space, the nerve of the category, and the geometric realisation
of the nerve is the classifying space.

It is enough to know the topology `t` on the morphisms: an object has the topology of its identity.

## Main definitions

* `ComparisonTheorems.TopologicalCategory.nerve t`: the nerve.
* `ComparisonTheorems.TopologicalCategory.classifyingSpace t`: the classifying space `BC`.
-/

universe v u

open CategoryTheory

namespace ComparisonTheorems.TopologicalCategory

variable {C : Type u} [Category.{v} C] (t : TopologicalSpace (Arrow C))

/-- The strings `x₀ ⟶ x₁ ⟶ ⋯ ⟶ x_k` of `k` composable morphisms of a category whose morphisms have
the topology `t`. -/
def Strings (_ : TopologicalSpace (Arrow C)) (k : ℕ) : Type (max u v) := ComposableArrows C k

variable {t} in
/-- The composite `x_i ⟶ x_j` of a string for `i ≤ j`; for `i = j` it is the identity of `x_i`. -/
def Strings.composite {k : ℕ} (x : Strings t k) {i j : Fin (k + 1)} (h : i ≤ j) : Arrow C :=
  Arrow.mk ((show ComposableArrows C k from x).map (homOfLE h))

/-- The coarsest topology for which every composite `x_i ⟶ x_j` of a string depends continuously on
the string, its objects, morphisms and longer composites. -/
instance (k : ℕ) : TopologicalSpace (Strings t k) :=
  ⨅ (i : Fin (k + 1)) (j : Fin (k + 1)) (h : i ≤ j), t.induced fun x => x.composite h

/-- The **nerve of a topological category** `C`, with the topology `t` on its morphisms: the
simplicial space whose `k`-simplices are the strings `x₀ ⟶ x₁ ⟶ ⋯ ⟶ x_k` of `k` composable
morphisms. Its faces compose two neighbours or leave out an end, and its degeneracies insert
identities. So the `0`-simplices are the objects and the `1`-simplices the morphisms.

See more: Segal, Classifying spaces and spectral sequences, §2
See more: gmtw-homotopy-type-cobordism p.3
Convention: an object has the topology of its identity, and a string that of all its objects, morphisms and composites; if source, target, identities and composition are continuous, this is the topology of the fibre product of copies of the space of morphisms over the space of objects. -/
def nerve : SimplicialObject TopCat.{max u v} where
  obj n := TopCat.of (Strings t n.unop.len)
  map f := TopCat.ofHom ⟨(CategoryTheory.nerve C).map f,
    continuous_iInf_rng.2 fun i => continuous_iInf_rng.2 fun j => continuous_iInf_rng.2 fun h =>
      continuous_induced_rng.2 (continuous_iInf_dom (i := f.unop.toOrderHom i)
        (continuous_iInf_dom (i := f.unop.toOrderHom j) (continuous_iInf_dom
          (i := f.unop.toOrderHom.monotone h) continuous_induced_dom)))⟩

/-- The **classifying space** `BC` of a topological category `C`, with the topology `t` on its
morphisms: the geometric realisation of its nerve.

See more: Segal, Classifying spaces and spectral sequences, §2
See more: gmtw-homotopy-type-cobordism p.4 -/
noncomputable def classifyingSpace : TopCat.{max u v} :=
  SimplicialObject.geometricRealization.obj (nerve t)

end ComparisonTheorems.TopologicalCategory
