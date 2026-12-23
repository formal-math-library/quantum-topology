import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.Lemmas.Cluster.FiniteType.ReachAcyclic

/-!
# The form of a dominant part

For a skew-symmetrizable matrix, a part whose Cartan counterpart sends some positive vector to a
positive one gives a positive symmetrizable Cartan matrix.
-/

namespace Cluster.FiniteType

open Matrix

variable {ι : Type*} [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

omit [DecidableEq ι] in
/-- A symmetrizer of signs restricts to every part. -/
theorem Symmetrizes.submatrix (hB : Symmetrizes d B) (S : Finset ι) :
    Symmetrizes (fun i : S => d i) (B.submatrix (fun i : S => (i : ι)) fun i : S => (i : ι)) :=
  ⟨fun i => hB.1 i, fun i j => hB.2 i j⟩

/-- The Cartan counterpart of a dominant part, with the symmetrizer of the matrix, is a positive
symmetrizable Cartan matrix. -/
noncomputable def posCartanOfDominant (hB : Symmetrizes d B) {S : Finset ι}
    (hS : DominantOn B S) : PosCartan S :=
  (hB.submatrix S).posCartan ((hB.submatrix S).isFiniteTypeCartan_of_dominant <| by
    obtain ⟨z, hz, hlt⟩ := hS
    refine ⟨fun i => z i, fun i => hz i, fun i _ => ?_⟩
    simp only [Matrix.submatrix_apply]
    exact lt_of_eq_of_lt (Finset.sum_coe_sort S fun j => |(B i j : ℝ)| * z j) (hlt i i.2))

end Cluster.FiniteType
