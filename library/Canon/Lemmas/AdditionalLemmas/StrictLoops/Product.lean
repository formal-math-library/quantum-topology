import Canon.Lemmas.AdditionalLemmas.StrictLoops.EilenbergMacLane

/-!
# Products of infinite loop sequences

## Main definitions

* `AdditionalLemmas.StrictLoops.prodSequence Y Z`, `AdditionalLemmas.StrictLoops.shiftSequence Y`: the
  product of two infinite loop sequences, and the sequence without its first space.
* `AdditionalLemmas.StrictLoops.twoStageSequence A`: an infinite loop sequence whose `n`-th space has the
  homotopy group `A` in degrees `n` and `n + 1`.

## Main results

* `AdditionalLemmas.StrictLoops.subsingleton_pi_twoStageSequence`,
  `AdditionalLemmas.StrictLoops.nonempty_pi_twoStageSequence`,
  `AdditionalLemmas.StrictLoops.nonempty_pi_twoStageSequence_succ`: its homotopy groups.
-/

noncomputable section

universe u

open scoped unitInterval Topology Topology.Homotopy
open DeltaGeneratedQuillen

namespace AdditionalLemmas.StrictLoops

section Pair

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {a : A} {b : B}

/-- Loops in a product are pairs of loops. -/
def pairPaths : Path a a × Path b b ≃ₜ Path (a, b) (a, b) where
  toFun p := p.1.prod p.2
  invFun γ := (γ.map continuous_fst, γ.map continuous_snd)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Path.continuous_uncurry_iff.1
    ((Path.continuous_uncurry_iff.2 continuous_fst).prodMk
      (Path.continuous_uncurry_iff.2 continuous_snd))
  continuous_invFun :=
    have h : Continuous fun q : Path (a, b) (a, b) × I => q.1 q.2 := continuous_eval
    (Path.continuous_uncurry_iff.1 (continuous_fst.comp h)).prodMk
      (Path.continuous_uncurry_iff.1 (continuous_snd.comp h))

/-- A factor with a trivial homotopy group can be left out. -/
theorem bijective_piMap_fst {k : ℕ} (h : Subsingleton (π_ k B b)) :
    Function.Bijective (piMap (ContinuousMap.fst : C(A × B, A)) (x := (a, b)) rfl k) := by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | _ p
    induction y using Quotient.inductionOn with | _ q
    obtain ⟨H⟩ := Quotient.exact hxy
    obtain ⟨K⟩ := Quotient.exact (h.elim
      (piMap (ContinuousMap.snd : C(A × B, B)) (x := (a, b)) rfl k ⟦p⟧)
      (piMap (ContinuousMap.snd : C(A × B, B)) (x := (a, b)) rfl k ⟦q⟧))
    exact Quotient.sound ⟨(H.prod K).cast (by ext t <;> rfl) (by ext t <;> rfl)⟩
  · intro y
    induction y using Quotient.inductionOn with | _ q
    exact ⟨⟦⟨q.1.prodMk (.const _ b), fun t ht => Prod.ext (q.2 t ht) rfl⟩⟧, rfl⟩

/-- A factor with a trivial homotopy group can be left out. -/
theorem bijective_piMap_snd {k : ℕ} (h : Subsingleton (π_ k A a)) :
    Function.Bijective (piMap (ContinuousMap.snd : C(A × B, B)) (x := (a, b)) rfl k) := by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | _ p
    induction y using Quotient.inductionOn with | _ q
    obtain ⟨H⟩ := Quotient.exact hxy
    obtain ⟨K⟩ := Quotient.exact (h.elim
      (piMap (ContinuousMap.fst : C(A × B, A)) (x := (a, b)) rfl k ⟦p⟧)
      (piMap (ContinuousMap.fst : C(A × B, A)) (x := (a, b)) rfl k ⟦q⟧))
    exact Quotient.sound ⟨(K.prod H).cast (by ext t <;> rfl) (by ext t <;> rfl)⟩
  · intro y
    induction y using Quotient.inductionOn with | _ q
    exact ⟨⟦⟨(ContinuousMap.const _ a).prodMk q.1, fun t ht => Prod.ext rfl (q.2 t ht)⟩⟧, rfl⟩

/-- The isomorphism of homotopy groups of a based map that is bijective on them. -/
def piMulEquiv {f : C(A, B)} {h : f a = b} {k : ℕ} (hf : Function.Bijective (piMap f h (k + 1))) :
    π_ (k + 1) A a ≃* π_ (k + 1) B b :=
  MulEquiv.ofBijective (MonoidHom.mk' (piMap f h (k + 1)) (piMap_mul f h k)) hf

end Pair

/-- The product of two infinite loop sequences. -/
def prodSequence (Y Z : InfiniteLoopSequence.{u}) : InfiniteLoopSequence.{u} where
  space i := Y.space i × Z.space i
  base i := (Y.base i, Z.base i)
  toLoop i := ((Y.toLoop i).prodCongr (Z.toLoop i)).trans pairPaths
  toLoop_base i := congrArg₂ (fun (γ : Path (Y.base (i + 1)) (Y.base (i + 1)))
    (δ : Path (Z.base (i + 1)) (Z.base (i + 1))) => γ.prod δ) (Y.toLoop_base i) (Z.toLoop_base i)

/-- An infinite loop sequence without its first space. -/
def shiftSequence (Y : InfiniteLoopSequence.{u}) : InfiniteLoopSequence.{u} where
  space i := Y.space (i + 1)
  base i := Y.base (i + 1)
  toLoop i := Y.toLoop (i + 1)
  toLoop_base i := Y.toLoop_base (i + 1)

variable (A : Type) [AddCommGroup A]

/-- An infinite loop sequence with two homotopy groups. -/
def twoStageSequence : InfiniteLoopSequence.{0} :=
  prodSequence (eilenbergSequence A) (shiftSequence (eilenbergSequence A))

theorem subsingleton_pi_twoStageSequence {n k : ℕ} (h : k + 1 ≠ n) (h' : k ≠ n) :
    Subsingleton (π_ (k + 1) ((twoStageSequence A).space n) ((twoStageSequence A).base n)) :=
  HomotopyGroup.subsingleton_prod (subsingleton_pi_eilenbergSequence A h)
    (subsingleton_pi_eilenbergSequence A (n := n + 1) (by omega))

theorem nonempty_pi_twoStageSequence (n : ℕ) :
    Nonempty (π_ (n + 1 + 1) ((twoStageSequence A).space (n + 1 + 1))
      ((twoStageSequence A).base (n + 1 + 1)) ≃* Multiplicative A) := by
  obtain ⟨e⟩ := nonempty_pi_eilenbergSequence A n
  exact ⟨(piMulEquiv (bijective_piMap_fst
    (subsingleton_pi_eilenbergSequence A (n := n + 1 + 1 + 1) (k := n + 1) (by omega)))).trans e⟩

theorem nonempty_pi_twoStageSequence_succ (n : ℕ) :
    Nonempty (π_ (n + 1 + 1) ((twoStageSequence A).space (n + 1))
      ((twoStageSequence A).base (n + 1)) ≃* Multiplicative A) := by
  obtain ⟨e⟩ := nonempty_pi_eilenbergSequence A n
  exact ⟨(piMulEquiv (bijective_piMap_snd
    (subsingleton_pi_eilenbergSequence A (n := n + 1) (k := n + 1) (by omega)))).trans e⟩

end AdditionalLemmas.StrictLoops
