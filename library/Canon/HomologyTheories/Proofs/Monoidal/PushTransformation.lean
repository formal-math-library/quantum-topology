/-
Pushes of diagrams of families by disjoint unions.
-/
import Canon.Bridge.Proofs.InfinityCat.FamilyFunctor
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Pushes of diagrams of families as natural transformations

Let `Ψ i` be diagrams in a topological category with injective maps, `α` a map of pointed finite
sets on their indices and, for every target index `j`, let `Φ j` be a diagram which at every
stage is a disjoint union of the `Ψ i` with `α i = j`, naturally. The pushes at the stages are a
natural transformation of the diagrams of families.

## Main results

* `HomologyTheories.exists_pushTransformation`
-/

universe u

open CategoryTheory Simplicial InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace HomologyTheories

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  {J : Type (u + 1)} [Preorder J] {n l : ℕ} (Ψ : Fin n → J ⥤ C)
  (α : Fin n → Option (Fin l)) (Φ : Fin l → J ⥤ C)
  (κ : ∀ (j : Fin l) (i : {i : Fin n // α i = some j}), Ψ i.1 ⟶ Φ j)
  (hd : ∀ (a : J) (j : Fin l), IsDisjointUnion U
    (fun i : {i : Fin n // α i = some j} => (Ψ i.1).obj a) ((Φ j).obj a) fun i => (κ j i).app a)

include hinj hd in
/-- Natural exhibitions of target diagrams as disjoint unions of source diagrams give a natural
transformation of diagrams of families by coCartesian pushes. -/
theorem exists_pushTransformation :
    ∃ η : memberwiseFunctor (hC := hC) hinj Ψ ⟶ memberwiseFunctor hinj Φ,
      (∀ a, η.app a = Fam.pushHom ((memberwiseFunctor hinj Ψ).obj a) α (fun j => (Φ j).obj a)
        (fun j i => (κ j i).app a) (hd a)) ∧
      ∀ a, IsCoCartesianEdge (proj U hC) (edge (η.app a)) := by
  let S := (memberwiseFunctor (hC := hC) hinj Ψ).obj
  let p := fun a => Fam.pushHom (S a) α (fun j => (Φ j).obj a) (fun j i => (κ j i).app a) (hd a)
  refine ⟨{ app := p, naturality := fun a b f => Subtype.ext (funext fun (i : Fin n) => ?_) },
    fun a => rfl, fun a => isCoCartesianEdge_edge_pushHom (S a) α _ _ (hd a)⟩
  show Fam.compComponent (((memberwiseFunctor (hC := hC) hinj Ψ).map f).1 i) (p b).1 =
    Fam.compComponent ((p a).1 i) ((memberwiseFunctor (hC := hC) hinj Φ).map f).1
  rcases h : α i with _ | j
  · refine (Fam.compComponent_inr_of_eq_inl _
      (Fam.pushHom_apply_of_eq_none (S b) α _ _ (hd b) h)).trans (Eq.symm ?_)
    exact (congrArg (fun z => Fam.compComponent z _)
      (Fam.pushHom_apply_of_eq_none (S a) α _ _ (hd a) h)).trans rfl
  · refine (Fam.compComponent_inr_of_eq_inr _
      (Fam.pushHom_apply_of_eq_some (S b) α _ _ (hd b) h)).trans (Eq.symm ?_)
    refine (congrArg (fun z => Fam.compComponent z _)
      (Fam.pushHom_apply_of_eq_some (S a) α _ _ (hd a) h)).trans ?_
    refine (Fam.compComponent_inr_of_eq_inr _ rfl).trans ?_
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ((κ j ⟨i, h⟩).naturality f).symm))

end HomologyTheories
