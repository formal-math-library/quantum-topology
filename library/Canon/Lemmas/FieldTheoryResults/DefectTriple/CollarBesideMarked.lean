/-
Self-embeddings of a marked cube form a contractible space.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CollarSqueeze
import Mathlib.Analysis.Convex.Contractible

/-!
# Self-embeddings of a marked cube

## Main results

* `FieldTheoryResults.DefectTriple.contractibleSpace_markedOne`: they form a contractible space.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization InfinityCat
open ChainFactorization.SliceExtension FactorizationHomology.CubeDeformation
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

variable (d n) in
/-- The self-embeddings of one marked cube form a contractible space. -/
theorem contractibleSpace_markedOne :
    ContractibleSpace (markedOne d n ⟶ markedOne d n) := by
  have : ContractibleSpace ↥(Cube n ∩ axis d n) :=
    ((convex_cube n).inter (show Convex ℝ (axis d n) from fun x hx y hy a b _ _ _ i hi => by
      simp [hx i hi, hy i hi])).contractibleSpace ⟨0, origin.2, origin_mem_axis⟩
  let e : configs (markedOne d n) (markedOne d n) ≃ₜ ↥(Cube n ∩ axis d n) :=
    { toFun := fun x => ⟨(x.1 0).2.1, (x.1 0).2.2, ((x.2.2 0).2 rfl).2⟩
      invFun := fun y => ⟨fun _ => (0, ⟨y.1, y.2.1⟩),
        fun c c' _ => Subsingleton.elim (α := Fin 1) c c',
        fun _ => iff_of_true ⟨rfl, y.2.2⟩ rfl⟩
      left_inv := fun x => Subtype.ext (funext fun c => by
        rw [Subsingleton.elim (α := Fin 1) c 0]
        exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_snd_configs 0)).subtype_mk _
      continuous_invFun := continuous_induced_rng.2 (continuous_pi fun _ =>
        continuous_const.prodMk (continuous_subtype_val.subtype_mk _)) }
  have : ContractibleSpace (configs (markedOne d n) (markedOne d n)) := e.contractibleSpace
  obtain ⟨E, -⟩ := exists_homotopyEquiv_configs (markedOne d n) (markedOne d n)
  exact E.contractibleSpace

end FieldTheoryResults.DefectTriple

end
