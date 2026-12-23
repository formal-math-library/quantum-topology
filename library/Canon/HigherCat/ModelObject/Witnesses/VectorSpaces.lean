import Canon.HigherCat.ModelObject.Sanity
import Canon.Lemmas.HigherCat.KanEdge
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# All vector spaces as a symmetric monoidal object

With levels in the next universe the models of (∞,n)-categories hold the isomorphism classes of all
rational vector spaces, which are too many for the lowest one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat.ModelObjectSanity

open InftyNCat SymmMonoidalObject StrictModel

/-- **All rational vector spaces, with direct sums,** are a symmetric monoidal object of every model
of (∞,n)-categories whose levels lie in the next universe: each vector space `V` has an object, and
two of these objects lie in one component exactly when the vector spaces are isomorphic. -/
theorem exists_symmMonoidalObject_vectorSpaces {n : ℕ} {C : SSet.{2}}
    {L : nerve (InftyNCat.{1} n) ⟶ C} (hLm : IsModel L) :
    ∃ (D : SymmMonoidalObject C) (x : ModuleCat.{0} ℚ → (Δ[0] ⟶ objectSpace L D)),
      D.diagram = imageDiagram L (monoidObject n Cardinal.{0}) ∧
        ∀ V W : ModuleCat.{0} ℚ,
          (∃ h : (Δ[0] : SSet.{2}) ⊗ Δ[1] ⟶ objectSpace L D,
            SSet.ι₀ ≫ h = x V ∧ SSet.ι₁ ≫ h = x W) ↔ Nonempty (V ≅ W) := by
  obtain ⟨hC, hL⟩ := isModel_iff.1 hLm
  obtain ⟨D, hD⟩ := exists_symmMonoidalObject hLm (monoidObject n Cardinal.{0})
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n Cardinal.{0})
  have hU := underlying_eq_of_diagram_eq hD
  choose x hx using fun V : ModuleCat.{0} ℚ =>
    exists_vertex_pick (A := (monoidObject n Cardinal.{0}).obj (1 : ℕ)) hU
      (fun _ : Fin 1 => Module.rank ℚ V)
  refine ⟨D, x, hD, fun V W => (exists_homotopy_iff_π₀_eq hL hU (hx V) (hx W)).trans
    ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩⟩
  · have hK : SSet.KanComplex (((monoidObject n Cardinal.{0}).obj (1 : ℕ)).obj.obj
        (op (zeroIndex n))) := ((monoidObject n Cardinal.{0}).obj (1 : ℕ)).property.2.1 _
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
    have hr := congrFun (e.src_eq.symm.trans e.tgt_eq) 0
    exact (nonempty_linearEquiv_of_rank_eq hr).map LinearEquiv.toModuleIso
  · exact congrArg _ (funext fun _ => e.toLinearEquiv.rank_eq)

end HigherCat.ModelObjectSanity
