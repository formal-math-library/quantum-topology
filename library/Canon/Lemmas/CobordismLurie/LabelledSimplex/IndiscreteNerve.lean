import Canon.CobordismLurie.LabelledSimplex.Category
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Elements

/-!
# Labelled simplices as the simplices of an indiscrete nerve

The category of simplices with vertices labelled in `O` is equivalent to the category of simplices
of the nerve of the indiscrete category on `O`, that is to the opposite of Mathlib's category of
elements of that nerve. The equivalence keeps the dimension of a simplex and the label of each of
its vertices.

## Main results

* `CobordismLurie.LabelledSimplex.exists_equivalence_elements_nerve`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CobordismLurie.LabelledSimplex

/-- **Labelled simplices are the simplices of the nerve of the indiscrete category on the labels.**
There is an equivalence with the opposite of the category of elements of that nerve which keeps
the dimension and the labels of the vertices and acts on a map as its map of simplices. -/
theorem exists_equivalence_elements_nerve (O : Type u) :
    ∃ (e : LabelledSimplex O ≌ (nerve (Codiscrete O)).Elementsᵒᵖ)
      (h : ∀ s, (e.functor.obj s).unop.1.unop.len = s.len),
      (∀ s i, ((e.functor.obj s).unop.2.obj i).as =
        s.vert (Fin.cast (congrArg (· + 1) (h s)) i)) ∧
      ∀ {s t : LabelledSimplex O} (f : s ⟶ t) i,
        ((e.functor.map f).unop.val.unop.toOrderHom i : ℕ) =
          (pos f (Fin.cast (congrArg (· + 1) (h s)) i) : ℕ) := by
  let F : LabelledSimplex O ⥤ (nerve (Codiscrete O)).Elementsᵒᵖ :=
    { obj s := op ⟨op ⦋s.len⦌, Codiscrete.functor s.vert⟩
      map {s t} f := (CategoryOfElements.homMk
        (⟨op ⦋t.len⦌, Codiscrete.functor t.vert⟩ : (nerve (Codiscrete O)).Elements)
        ⟨op ⦋s.len⦌, Codiscrete.functor s.vert⟩ f.1.op
        (CategoryTheory.Functor.ext (fun i => Codiscrete.ext (f.2 i))
          fun _ _ _ => Subsingleton.elim _ _)).op }
  have : F.Faithful := ⟨fun {s t} f g h => Subtype.ext
    (Quiver.Hom.op_inj (congrArg (fun k => k.unop.val) h))⟩
  have : F.Full := ⟨fun {s t} k => ⟨⟨k.unop.val.unop, fun i =>
    congrArg (fun X => (X.obj i).as) k.unop.property⟩, rfl⟩⟩
  have : F.EssSurj := ⟨fun x => by
    obtain ⟨⟨⟨N⟩⟩, v⟩ := x
    refine ⟨⟨N, fun i => (v.obj i).as⟩, ⟨eqToIso ?_⟩⟩
    refine congrArg (fun w => op (⟨op ⦋N⦌, w⟩ : (nerve (Codiscrete O)).Elements)) ?_
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end CobordismLurie.LabelledSimplex
