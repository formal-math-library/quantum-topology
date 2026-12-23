/-
The surgery map from Jacobi diagrams to a class of Lagrangian cobordisms, after Cheptea–Habiro–
Massuyeau, A functorial LMO invariant for Lagrangian cobordisms, §7.3.
-/
import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.FiniteTypeFoundations.JacobiCategory.Strutless
import Canon.FurtherTheorems.LMOFunctor.ClasperBracket

/-!
# The surgery map

A Jacobi diagram without struts is realised in a Lagrangian cobordism by a graph clasper. The class
of the surgery bracket of this clasper in the graded space of the Y-filtration depends on the
diagram alone, and this is the surgery map of Garoufalidis.

## Main definitions

* `FurtherTheorems.LMOFunctor.IsSurgeryMap M₀ S`: the graded linear map `S` is the surgery map of the
  Y-equivalence class of `M₀`.
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations

variable {g f : ℕ}

/-- `q` is the class of the surgery bracket `[M, C]` for every topological realisation `C` of the
diagram `D` in a member `M` of the Y-equivalence class of `M₀`.  This class lies in the degree `i`
of the graded space, where `i` is the number of trivalent vertices of `D`. -/
def IsBracketClass (M₀ : LagrangianClass g f) {i l : ℕ} (D : Jacobi.Diagram (Fin i) (Fin l))
    (col : Fin l → Fin g ⊕ Fin f) (q : YGraded M₀ i) : Prop :=
  ∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
    ∀ (P : Cobordism.InteriorPiece M)
      (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsTopologicalRealisation D col P C →
        ∃ x : yFiltration M₀ i, IsClasperBracket M₀ P C x.1 ∧ q = Submodule.Quotient.mk x

/-- The graded linear map `S` from the space of Jacobi diagrams without struts to the graded space
of the Y-filtration is the **surgery map** `𝔖` of the Y-equivalence class of `M₀`: it sends every
diagram to the class of the surgery bracket of its topological realisations. As in the source, one
member of the class and one realisation of every diagram determine it
(`FurtherTheorems.LMOFunctor.isSurgeryMap_iff_exists_realisation`), and there is exactly one such map
(`FurtherTheorems.LMOFunctor.existsUnique_isSurgeryMap`).

See more: chm-functorial-lmo-invariant p.41
Convention: a graded map is given by its parts `S i`; every member and every realisation is admitted, where the source chooses them and shows that the class does not depend on the choice. -/
def IsSurgeryMap (M₀ : LagrangianClass g f)
    (S : ∀ i : ℕ, JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i) : Prop :=
  ∀ (i l : ℕ) (D : Jacobi.Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f)
    (a : JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i),
    a.1 = JacobiSeries.ofDiagram ℚ D col → IsBracketClass M₀ D col (S i a)

end FurtherTheorems.LMOFunctor

end
