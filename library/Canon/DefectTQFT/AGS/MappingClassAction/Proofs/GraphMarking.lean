import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ClosedModel
import Canon.Lemmas.DefectTQFT.AGS.LiftMul
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism

/-!
# The marking of a closed surface by a fat graph

A fat graph on a closed surface sends a word in its loops to the class of the reversed loop in
the fundamental group at the vertex.  This is a homomorphism to the group whose product composes
as functions do, and an automorphism lifts a homeomorphism exactly if it fixes the word around
the cilium and the homeomorphism induces it in this marking.

## Main definitions

* `DefectTQFT.AGS.graphMarking e`: the homomorphism.

## Main results

* `DefectTQFT.AGS.isLift_iff_induces`
* `DefectTQFT.AGS.surjective_graphMarking`, `DefectTQFT.AGS.ker_graphMarking`
-/

open Function FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type*} [TopologicalSpace S] {g : ℕ}
  (e : C(GluingPattern.Carrier.{0} (standardPattern g), S))

/-- The class of the reversed loop of a word. -/
def graphMarking :
    FreeGroup (Fin (2 * g)) →* FundamentalGroup S (e (basePoint (standardPattern g))) :=
  MonoidHom.mk' (fun a => ((FundamentalGroup.Concat.map e rfl)
    (graphClassHom (standardPattern g) a)).unop⁻¹) fun a b => by
    rw [map_mul, map_mul, MulOpposite.unop_mul, mul_inv_rev]

theorem graphMarking_apply (a : FreeGroup (Fin (2 * g))) :
    graphMarking e a =
      (FundamentalGroup.Concat.map e rfl (graphClassHom (standardPattern g) a)).unop⁻¹ :=
  rfl

/-- A lift is an automorphism fixing the word around the cilium that is induced in the
marking. -/
theorem isLift_iff_induces {f : S ≃ₜ S} {ρ : MulAut (FreeGroup (Fin (2 * g)))} :
    IsLiftAlong g e f ρ ↔ ρ (boundaryWord g) = boundaryWord g ∧ f.Induces (graphMarking e) ρ := by
  refine and_congr_right fun _ => exists_congr fun γ => forall_congr' fun a => ?_
  rw [graphMarking_apply, graphMarking_apply, map_inv, map_inv, inv_inj,
    ← MulOpposite.unop_inj]
  generalize FundamentalGroup.Concat.map e rfl (graphClassHom (standardPattern g) a) = y
  induction y using MulOpposite.rec' with | _ y =>
  exact Iff.of_eq (congrArg _ (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)
    (FundamentalGroup.mapOfEq_rfl_apply _ y)))

end DefectTQFT.AGS

namespace DefectTQFT.AGS

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- The marking of a closed surface by a fat graph is onto. -/
theorem surjective_graphMarking (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) : Surjective (graphMarking e.toMap) := fun z => by
  obtain ⟨a, ha⟩ := surjective_map_graphClassHom hg hS e (MulOpposite.op z⁻¹)
  exact ⟨a, by rw [graphMarking_apply, ← MonoidHom.comp_apply, ha, MulOpposite.unop_op, inv_inv]⟩

/-- The word around the cilium gives all relations in the marking. -/
theorem ker_graphMarking (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) :
    (graphMarking e.toMap).ker = Subgroup.normalClosure {boundaryWord g} := by
  rw [← ker_map_graphClassHom hg hS e]
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, graphMarking_apply, inv_eq_one,
    MulOpposite.unop_eq_one_iff]

end DefectTQFT.AGS
