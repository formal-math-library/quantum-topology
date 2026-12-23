/-
Finitely many commutations within colours kill the curves of the copy of the root surface.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyColours
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Induction
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.RootLines

/-!
# Finitely many commutations kill the roots

For large depth there are fewer colours of small punctures than the weight `2 ^ k` of the circles
of the root copies of children, so finitely many commutators of two circles round small punctures
of one colour, once killed by a map, kill all these circles, and with them the curves of the copy of the root surface.

## Main results

* `DiscEmbedding.CopyRoutes.exists_finite_kill_rootLines`.
-/

open Set Complex
open FundamentalGroup (circleClass fundamentalGroupMulEquivOfPath)
open scoped commutatorElement Pointwise

universe v

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [DecidableEq G] [TopologicalSpace E] [MulAction G E]
  {A : CopyInput G E} {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The circles round small punctures have one of the colours of depth `k`. -/
theorem smallLoops_subset (g : G) (h : (R.smallLoops k g).Nonempty) :
    g ∈ P.colours ^ (2 * k + 1) ∧ g ≠ 1 := by
  obtain ⟨γ, i, s, j, hs, rfl, -⟩ := h
  exact ⟨R.small_colour_mem k hs, R.small_colour_ne_one k hs⟩

variable [T2Space E] [ContinuousConstSMul G E]

/-- **Finitely many commutations within colours kill the roots**: if there are fewer colours than
`2 ^ k`, there are finitely many pairs of circles round small punctures of one colour, joined by
paths, such that a map which kills their commutators kills every curve of the copy of the
root surface. -/
theorem exists_finite_kill_rootLines (hA : A.RimInLines)
    (hk : (P.colours ^ (2 * k + 1)).card < 2 ^ k) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → G) (s s' : ι → C(Circle, (R.layout k).support))
      (w : ∀ i, Path (s i 1) (s' i 1)),
      (∀ i, g i ∈ P.colours ^ (2 * k + 1) ∧ g i ≠ 1 ∧ s i ∈ R.smallLoops k (g i) ∧
        s' i ∈ R.smallLoops k (g i)) ∧
      ∀ {Z : Type v} [TopologicalSpace Z] (f : C((R.layout k).support, Z)),
        (∀ i, FundamentalGroup.map f (s i 1)
          ⁅circleClass (s i), fundamentalGroupMulEquivOfPath (w i).symm (circleClass (s' i))⁆ = 1) →
        ∀ c γ, R.IsRootLine k c γ → (f.comp γ).Nullhomotopic := by
  let M : (P.colours ^ (2 * k + 1) : Finset G) → Set C(Circle, (R.layout k).support) :=
    fun a => R.smallLoops k a
  have hsub : (⋃ g, R.smallLoops k g) ⊆ ⋃ a, M a := iUnion_subset fun g γ hγ =>
    mem_iUnion.2 ⟨⟨g, (R.smallLoops_subset k g ⟨γ, hγ⟩).1⟩, hγ⟩
  have key : ∀ c, ∃ γ₀, R.IsRootLine k c γ₀ ∧ ∀ γ, R.IsRootLine k c γ → γ = γ₀ := fun c => by
    obtain ⟨γ₀, h₀⟩ := R.exists_isRootLine k c
    exact ⟨γ₀, h₀, fun γ hγ => circleMap_ext fun y hy => Subtype.ext ((hγ y hy).trans (h₀ y hy).symm)⟩
  choose γ₀ hγ₀ huniq using key
  choose n col s s' w hM hkill using fun c =>
    LoopWeight.exists_finite_kill.{v} M
      ((R.loopWeight_rootLine k (hγ₀ c) fun _ h => R.loopWeight_rootRim k hA c h).mono hsub) (by rwa [Fintype.card_coe])
  refine ⟨Σ c, Fin (n c), inferInstance, fun i => col i.1 i.2, fun i => s i.1 i.2,
    fun i => s' i.1 i.2, fun i => w i.1 i.2, fun i => ⟨(col i.1 i.2).2, ?_, hM i.1 i.2⟩,
    fun {Z} _ f hf c γ hγ => ?_⟩
  · exact (R.smallLoops_subset k _ ⟨_, (hM i.1 i.2).1⟩).2
  · rw [huniq c γ hγ]
    exact hkill c f fun j => hf ⟨c, j⟩

end CopyRoutes

end DiscEmbedding
