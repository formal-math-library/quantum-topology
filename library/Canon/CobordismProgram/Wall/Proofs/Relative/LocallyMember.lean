import Canon.CobordismLow.Structured.Proofs.Opens.LocallySmall

/-!
# Subdiagrams with the same members near each parameter

Let a subdiagram lie in another one, both closed under pullbacks of parameters, and let every
simplex of the larger be in the smaller near each parameter.  By the theorem of small simplices
the inclusion is a weak equivalence at each index.

## Main results

* `CobordismProgram.Relative.isWeakEquivalence_of_locally_mem`, `isLocal_of_locally_mem`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat
open CobordismLow

noncomputable section

namespace CobordismProgram.Relative

variable {N : ℕ} {X : Local.Diagram N} (pl : Local.Pullbacks X) {Y Z : Local.Sub X} (hYZ : Y ≤ Z)
  (hY : ∀ {d : Local.Index N} {m n : ℕ}
    (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n))
    {σ : (X.obj d) _⦋n⦌}, Y.Mem σ → Y.Mem (pl.pull u σ))
  (hZ : ∀ {d : Local.Index N} {m n : ℕ}
    (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n))
    {σ : (X.obj d) _⦋n⦌}, Z.Mem σ → Z.Mem (pl.pull u σ))
  (hmem : ∀ {d : Local.Index N} {n : ℕ} (σ : (X.obj d) _⦋n⦌), Z.Mem σ →
    ∀ x : Canon.TopologicalSimplex n, ∃ O : Set (Canon.TopologicalSimplex n),
      IsOpen O ∧ x ∈ O ∧ ∀ {m : ℕ}
        (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n)),
          range u ⊆ O → Y.Mem (pl.pull u σ))

include hY hZ hmem in
/-- **Subdiagrams with the same members near each parameter** include by weak equivalences at
each index. -/
theorem isWeakEquivalence_of_locally_mem (d : Local.Index N) :
    Canon.IsWeakEquivalence ((Local.Sub.homOfLE hYZ).app d) := by
  let M := (Z.set d : SSet.{0})
  let A : SSet.Subcomplex M := (Y.set d).preimage (Z.set d).ι
  let g : Y.toDiagram.obj d ⟶ (A : SSet.{0}) :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨z.1, hYZ z.1 z.2⟩, z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso g := ⟨⟨
    { app := fun _ ↦ ↾fun z ↦ ⟨z.1.1, z.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have hA : Canon.IsWeakEquivalence A.ι := by
    refine Canon.AffinePullback.isWeakEquivalence_of_openCover (Z := M)
      (fun u σ ↦ ⟨pl.pull u σ.1, hZ u σ.2⟩) (fun α σ ↦ Subtype.ext (pl.pull_map α σ.1))
      (fun v u σ ↦ Subtype.ext (pl.pull_pull v u σ.1)) (fun u σ hσ ↦ hY u hσ) fun l σ ↦ ?_
    choose O hO hx hu using hmem σ.1 σ.2
    exact ⟨Canon.TopologicalSimplex l, O, hO, fun x ↦ ⟨x, hx x⟩, fun _ u x h ↦ hu x u h⟩
  have e : (Local.Sub.homOfLE hYZ).app d = g ≫ A.ι :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso g).comp hA

include hY hZ hmem in
/-- **Subdiagrams with the same members near each parameter** include locally in one another. -/
theorem isLocal_of_locally_mem : Local.IsLocal (Local.Sub.homOfLE hYZ) :=
  Local.isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_of_locally_mem pl hYZ hY hZ hmem d)

end CobordismProgram.Relative
