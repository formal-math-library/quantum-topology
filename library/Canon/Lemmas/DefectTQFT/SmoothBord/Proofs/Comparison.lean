/-
Bordisms of decorated complexes and of decorated manifolds form equivalent categories.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.Comparison
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TriangulationsMatch

/-!
# Bordisms of decorated complexes and of decorated manifolds

Defect data triangulate exactly one system of adjacency maps for decorated manifolds with smooth
strata.  In dimensions up to three, the bordisms of decorated complexes over the data form a
symmetric monoidal category equivalent to that of the bordisms of decorated manifolds for this
system.

## Main result

* `DefectTQFT.DefectObj.exists_equivalence`
-/

open CategoryTheory

universe u

namespace DefectTQFT

/-- **Bordisms of decorated complexes are those of decorated manifolds with smooth strata**, in
dimensions up to three: the defect data triangulate exactly one system of adjacency maps, and a
symmetric monoidal equivalence takes each complex and each bordism over the data to one for this
system that it triangulates. -/
theorem DefectObj.exists_equivalence {n : ℕ} (hn : n + 1 ≤ 3) (D : DefectData.{u} (n + 1)) :
    ∃ F, (∀ F', D.IsTriangulationOf F' ↔ F' = F) ∧
      ∃ (G : DefectObj D ⥤ DecoratedClosed F) (_ : G.Braided) (a : ∀ M, Triangulation M (G.obj M)),
        G.IsEquivalence ∧
          ∀ {M N : DefectObj D} (f : M ⟶ N), Triangulates (a M) (a N) f (G.map f) :=
  have H := spheresAgreeBelow (by omega)
  have ⟨F, hF⟩ := D.exists_isTriangulationOf H
  ⟨F, fun _ => ⟨fun h => h.unique H hF, fun h => h ▸ hF⟩,
    (triangulationsMatch hF hn).exists_equivalence⟩

end DefectTQFT
