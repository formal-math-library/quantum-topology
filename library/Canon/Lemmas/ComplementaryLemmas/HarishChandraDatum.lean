import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Finite
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Subgroup
import Canon.RepresentationTheory.HarishChandraModule.Profinite

/-!
# Profinite Harish-Chandra data from pairs and from Lie algebras

A Harish-Chandra pair `(h, K)` with `h` finite-dimensional is a profinite Harish-Chandra datum with
the single stage `h_i = 0`, `K_i = 1`. A profinite-dimensional Lie algebra gives a datum with
`K = 1`.

## Main definitions

* `ComplementaryLemmas.HarishChandraPair.finiteDatum`: the datum of a finite-dimensional pair.
* `ComplementaryLemmas.HarishChandraPair.trivialDatum`: the datum with `K = 1`.
-/

noncomputable section

open LieAlgebra HopfAlgebra

namespace ComplementaryLemmas.HarishChandraPair

variable {k h K : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group K]
  (P : LieAlgebra.HarishChandraPair k h K)

/-- A finite-dimensional Lie algebra with the single stage `h_i = 0`. -/
def finiteStructure (k h : Type*) [Field k] [LieRing h] [LieAlgebra k h] [FiniteDimensional k h] :
    ProfiniteStructure k h Unit where
  ideal _ := ⊥
  antitone _ _ _ := le_rfl
  finiteCodim _ := inferInstance
  iInf_eq_bot := iInf_const
  complete f _ := ⟨f (), fun i ↦ by cases i; simp⟩

/-- A finite-dimensional Harish-Chandra pair as a profinite datum with the single stage `h_i = 0`,
`K_i = 1`. -/
def finiteDatum [FiniteDimensional k h] : ProfiniteHarishChandraDatum k h K Unit where
  pair := P
  profinite := finiteStructure k h
  subgroup _ := ⊥
  normal _ := Subgroup.normal_bot
  antitone _ _ _ := le_rfl
  exists_forall_mul_eq _ _ := ⟨(), fun κ hκ x ↦ by rw [Subgroup.mem_bot.1 hκ, mul_one]⟩
  Ad_mem_ideal _ _ x hx := by
    rw [(LieSubmodule.mem_bot x).1 hx, map_zero]
    exact zero_mem _
  Ad_sub_mem _ κ hκ x := by
    rw [Subgroup.mem_bot.1 hκ, map_one, Units.val_one, Module.End.one_apply, sub_self]
    exact zero_mem _
  lieAlgebra_subgroup _ := by
    rw [lieAlgebra_ofSubgroup_bot]
    refine LieSubalgebra.ext _ _ fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [(LieSubalgebra.mem_bot x).1 hx]
      exact zero_mem _
    · have hx' : x ∈ (⊥ : LieIdeal k h) := hx.2
      exact (LieSubalgebra.mem_bot x).2 ((LieSubmodule.mem_bot x).1 hx')

/-- A profinite-dimensional Lie algebra with the trivial group `K = 1`. -/
def trivialDatum {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (S : ProfiniteStructure k h ι) : ProfiniteHarishChandraDatum k h Unit ι where
  pair := trivial k h
  profinite := S
  subgroup _ := ⊥
  normal _ := Subgroup.normal_bot
  antitone _ _ _ := le_rfl
  exists_forall_mul_eq _ _ := ⟨Classical.arbitrary ι, fun _ _ _ ↦ rfl⟩
  Ad_mem_ideal _ _ _ hx := hx
  Ad_sub_mem i _ _ x := by
    change x - x ∈ S.ideal i
    rw [sub_self]
    exact zero_mem _
  lieAlgebra_subgroup _ := by
    rw [lieAlgebra_ofSubgroup_bot]
    exact bot_inf_eq _ |>.symm

end ComplementaryLemmas.HarishChandraPair
