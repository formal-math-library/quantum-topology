import Canon.AlgebraicTopology.SimplicialCategory.Rigidification
import Canon.AlgebraicTopology.SimplicialCategory.Rigidification.Sanity


open CategoryTheory Simplicial Opposite

namespace HT.Witnesses.AlgebraicTopology.SimplicialCategory.Rigidification

noncomputable def rigidificationDeltaTwo : SSet.Rigidification (Δ[2] : SSet.{0}) :=
  SSet.stdSimplexRigidification 2

theorem rigidificationDeltaTwo_obj_bijective : Function.Bijective rigidificationDeltaTwo.obj :=
  SSet.Rigidification.obj_bijective_stdSimplex 2 _

def wedgeTwoOne : SSet.Necklace where
  N := 3
  joins := {0, 2, 3}
  zero_mem := by decide
  last_mem := by decide

theorem beadSimplex_mem_nonDegenerate (T : SSet.Necklace) (a b : Fin (T.N + 1)) (hab : a ≤ b) :
    T.beadSimplex.{0} a b ∈ (Δ[T.N] : SSet.{0}).nonDegenerate ((b : ℕ) - a) := by
  rw [SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  intro k l hkl
  have hk := k.isLt
  have hl := l.isLt
  have hb := b.isLt
  have hab' : (a : ℕ) ≤ b := hab
  have hkl' : (k : ℕ) < l := hkl
  change min (a + (k : ℕ)) T.N < min (a + (l : ℕ)) T.N
  omega

def wedgeNecklaceIn : SSet.NecklaceIn (Δ[3] : SSet.{0})
    (wedgeTwoOne.toSubcomplex.ι.app _ (wedgeTwoOne.vertex 0))
    (wedgeTwoOne.toSubcomplex.ι.app _ (wedgeTwoOne.vertex (Fin.last _))) where
  toNecklace := wedgeTwoOne
  map := wedgeTwoOne.toSubcomplex.ι
  map_first := rfl
  map_last := rfl

theorem wedgeNecklaceIn_isTotallyNonDegenerate : wedgeNecklaceIn.IsTotallyNonDegenerate :=
  fun a _ b _ hab _ _ ↦ beadSimplex_mem_nonDegenerate wedgeTwoOne a b hab.le

def cubeFlag : SSet.FlaggedNecklace (Δ[3] : SSet.{0})
    ((SSet.Necklace.simplex 3).toSubcomplex.ι.app _ ((SSet.Necklace.simplex 3).vertex 0))
    ((SSet.Necklace.simplex 3).toSubcomplex.ι.app _
      ((SSet.Necklace.simplex 3).vertex (Fin.last _))) 2 where
  toNecklace := SSet.Necklace.simplex 3
  map := SSet.Subcomplex.ι _
  map_first := rfl
  map_last := rfl
  flag := ![{0, 3}, {0, 1, 3}, Finset.univ]
  flag_mono i j hij := by
    fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
  joins_eq := rfl
  flag_last := rfl

theorem cubeFlag_flag_injective : Function.Injective cubeFlag.flag := by
  decide

end HT.Witnesses.AlgebraicTopology.SimplicialCategory.Rigidification
