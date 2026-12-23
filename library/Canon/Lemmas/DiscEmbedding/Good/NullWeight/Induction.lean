/-
The circles of the root copies of children have weight above every polynomial in the depth.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Sheets
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.StageRims
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Tori

/-!
# Weights by induction on the depth

In the union of the copies of depth `k` the circle of a copy of a cap of depth `k` has weight one
in the circles round the small punctures, and each move doubles the weight: the circle of a copy
of depth `k - n` has weight `2 ^ n`, so the circles of the root copies of children have weight
`2 ^ k`, in the circles round small punctures.

## Main results

* `DiscEmbedding.CopyRoutes.loopWeight_capRim`, `loopWeight_rootRim`.
-/

open Set Complex

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]
  [T2Space E] [ContinuousConstSMul G E]

/-- **The circle of a copy of depth `k - n` has weight `2 ^ n`** in the circles round the small
punctures. -/
theorem loopWeight_capRim (hA : A.RimInLines) : ∀ (n : ℕ) (i : (R.layout k).CapCopy),
    i.1.depth + n = k → ∀ γ, R.IsCapRim k i γ →
      LoopWeight (⋃ g, R.smallLoops k g) (2 ^ n) γ
  | 0, i, hi, γ, hγ => R.loopWeight_capRim_of_eq k (by simpa using hi) hγ
  | n + 1, i, hi, γ, hγ => by
    refine R.loopWeight_capRim_of_lt k (show i.1.depth < k by omega) hγ fun m hm γ₀ hγ₀ => ?_
    subst hm
    have hdepth : m.1.1.depth + 1 + n = k := by
      change m.1.1.depth + (n + 1) = k at hi
      omega
    rw [pow_succ, mul_two]
    refine R.loopWeight_holeLoop k m (fun γ₁ hγ₁ => ?_) (fun i' hi' γ₁ hγ₁ => ?_) hγ₀
    · exact R.loopWeight_stageRim k hA (.inr m) hγ₁ fun j i' hi' γ₂ hγ₂ =>
        loopWeight_capRim hA n i' (by rw [hi']; exact hdepth) γ₂ hγ₂
    · exact loopWeight_capRim hA n i' (by rw [hi']; exact hdepth) γ₁ hγ₁

/-- **The circle of a root copy of a child has weight `2 ^ k`.** -/
theorem loopWeight_rootRim (hA : A.RimInLines) (c : A.ι × Bool)
    {γ : C(Circle, (R.layout k).support)} (hγ : R.IsStageRim k (.inl c) γ) :
    LoopWeight (⋃ g, R.smallLoops k g) (2 ^ k) γ :=
  R.loopWeight_stageRim k hA (.inl c) hγ fun j i hi γ' hγ' =>
    R.loopWeight_capRim k hA k i (by rw [hi]; exact Nat.zero_add k) γ' hγ'

end CopyRoutes

end DiscEmbedding
