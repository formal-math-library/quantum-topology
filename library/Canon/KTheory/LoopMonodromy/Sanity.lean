/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.CircleConjugationFamily
import Canon.Lemmas.KTheory.CircleMonodromy
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for `LoopSplitting` and `HasLoopMonodromy`

The monodromy along a loop is unique, and only loops have one.  For the trivial twisting every
torus that fixes a loop splits along it, every splitting is by scalars that do not move along the
loop, and the monodromy is zero and nothing else.  A torus that moves the points of a loop has
neither splittings nor a monodromy along it.  On a circle that the circle group fixes, the twisting
whose representations are moved by the shift of `ℓ²(ℤ)` in going round once has monodromy minus
one and not one: this fixes the sign and the scale.
-/

noncomputable section

section Tests

open Set Topology
open scoped Real

namespace KTheory.LoopMonodromySanity

open CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [Fintype ι]
  (τ : CompactOperatorBundle G X H P) {a : (ι → ℝ) → G} {γ : ℝ → X}

omit [Fintype ι] in
/-- The frames of a splitting at the two ends lie over one point and differ by a unitary
operator. -/
theorem exists_frame_change (hγ : γ 1 = γ 0) (S : LoopSplitting τ a γ) :
    ∃ w, S.frame 1 = τ.act (S.frame 0) w := by
  obtain ⟨u, hu⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1) (by
    rw [S.proj_frame 0 ⟨le_rfl, zero_le_one⟩, S.proj_frame 1 ⟨zero_le_one, le_rfl⟩, hγ])
  exact ⟨u, hu.symm⟩

/-- The monodromy is unique. -/
theorem monodromy_unique {ℓ ℓ' : ι → ℝ} (h : τ.HasLoopMonodromy a γ ℓ)
    (h' : τ.HasLoopMonodromy a γ ℓ') : ℓ = ℓ' :=
  h.unique h'

/-- An open path has no monodromy, also where it splits. -/
theorem not_monodromy_open_path :
    ¬ (trivialTwisting ℝˣ ℝ ℂ).HasLoopMonodromy (ι := Fin 0) (fun _ => 1) id 0 :=
  fun h => one_ne_zero h.1

/-- The frames at the ends of a splitting along a constant loop lie over the same point. -/
theorem frame_ends_proj : ∀ S : LoopSplitting (trivialTwisting ℝˣ ℝ ℂ)
    (fun _ : Fin 1 → ℝ => (1 : ℝˣ)) (fun _ => (0 : ℝ)), (S.frame 1).1 = (S.frame 0).1 := fun S =>
  (S.proj_frame 1 ⟨zero_le_one, le_rfl⟩).trans (S.proj_frame 0 ⟨le_rfl, zero_le_one⟩).symm

/-- The splittings of the trivial twisting along a loop that the torus fixes: constant frames and
trivial representations. -/
def trivialSplitting (hγc : ContinuousOn γ (Icc 0 1))
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, a y • γ s = γ s) :
    LoopSplitting (trivialTwisting G X H) a γ where
  frame s := (γ s, Frame.one)
  continuous_frame := hγc.prodMk continuousOn_const
  proj_frame _ _ := rfl
  rep _ _ := 1
  continuous_rep _ := continuousOn_const
  rep_add _ _ _ _ := (mul_one _).symm
  rep_int _ _ _ := rfl
  smul_frame s hs y := by
    refine Prod.ext (hfix s hs y) ?_
    refine Subtype.ext (funext fun T => ?_)
    show (Frame.one : Frame H).1 (star ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
      ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) = star ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
        (Frame.one : Frame H).1 T * ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
    simp [Frame.one]

variable (S : LoopSplitting (trivialTwisting G X H) a γ)

omit [Fintype ι] in
/-- A splitting of the trivial twisting is by scalars. -/
theorem rep_eq_smul_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ι → ℝ) :
    ∃ z : ℂ, (S.rep s y : H →L[ℂ] H) = z • 1 := by
  have h : (a y • S.frame s).2 = (S.frame s).2.act (S.rep s y) :=
    congrArg Prod.snd (S.smul_frame s hs y)
  refine ((S.frame s).2.act_eq_self_iff _).1 (h.symm.trans ?_)
  refine Subtype.ext (funext fun T => ?_)
  show (S.frame s).2.1 (star ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
    ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) = (S.frame s).2.1 T
  simp

/-- A splitting of the trivial twisting does not move along the loop. -/
theorem rep_one_eq_rep_zero (y : ι → ℝ) : S.rep 1 y = S.rep 0 y := by
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  let c : ℝ → (ι → ℝ) → ℂ := fun s y => inner ℂ v ((S.rep s y : H →L[ℂ] H) v)
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (S.rep s y : H →L[ℂ] H) = c s y • 1 := fun s hs y => by
    obtain ⟨z, hz⟩ := rep_eq_smul_one S hs y
    rw [show c s y = z by simp [c, hz, inner_smul_right, hv], hz]
  have h := eq_of_continuous_characters c ?_ ?_
    (continuousOn_const.inner (S.continuous_rep v))
  · exact Subtype.ext (by rw [hc 1 ⟨zero_le_one, le_rfl⟩, hc 0 ⟨le_rfl, zero_le_one⟩, h])
  · intro s hs y y'
    conv_lhs => simp only [c, S.rep_add s hs, Submonoid.coe_mul, mul_apply_eq_comp]
    rw [hc s hs y, hc s hs y']
    simp [inner_smul_right, hv]; ring
  · intro s hs m
    simp [c, S.rep_int s hs m, hv]

/-- Along a loop fixed by the torus the trivial twisting has monodromy zero. -/
theorem monodromy_trivial (hγc : Continuous γ) (hγ : γ 1 = γ 0) (hfix : ∀ y s, a y • γ s = γ s) :
    (trivialTwisting G X H).HasLoopMonodromy a γ 0 :=
  hasLoopMonodromy_trivialTwisting a γ hγc hγ hfix

/-- Over a point the trivial twisting has monodromy zero. -/
theorem monodromy_trivial_point : (trivialTwisting ℤˣ Unit ℂ).HasLoopMonodromy
    (fun _ : Fin 1 → ℝ => 1) (fun _ => ()) 0 :=
  monodromy_trivial continuous_const rfl fun _ _ => rfl

/-- The monodromy of the trivial twisting is never one. -/
theorem monodromy_trivial_ne_one (hγc : Continuous γ) (hγ : γ 1 = γ 0)
    (hfix : ∀ y s, a y • γ s = γ s) [Nonempty ι] :
    ¬ (trivialTwisting G X H).HasLoopMonodromy a γ 1 := fun h =>
  one_ne_zero (congrFun (monodromy_unique _ h (monodromy_trivial hγc hγ hfix))
    (Classical.arbitrary ι))

/-- Half a turn moves the points of the circle. -/
theorem exp_half_turn : Circle.exp (2 * π * (1 / 2)) * 1 ≠ (1 : Circle) := fun h => by
  have h' := congrArg Subtype.val h
  rw [mul_one, Circle.coe_exp, show (2 * π * (1 / 2) : ℝ) = π by ring,
    Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- Where the torus moves the points of the loop there is no monodromy. -/
theorem not_monodromy_moved : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (P : Type) [TopologicalSpace P] [MulAction Circle P]
    (τ : CompactOperatorBundle Circle Circle H P) (ℓ : Fin 1 → ℝ),
    ¬ τ.HasLoopMonodromy (fun y : Fin 1 → ℝ => Circle.exp (2 * π * y 0)) (fun _ => 1) ℓ := by
  intro H _ _ _ _ P _ _ τ ℓ h
  obtain ⟨-, ⟨S⟩, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 := congrArg τ.proj (S.smul_frame 0 h0 fun _ => 1 / 2)
  rw [τ.proj_smul, τ.proj_act, S.proj_frame 0 h0] at h1
  exact exp_half_turn h1

/-- On the circle the representations moved by the shift give the monodromy minus one. -/
theorem monodromy_circle : Winding.circleRep.twisting.HasLoopMonodromy
    (fun y : Fin 1 → ℝ => Circle.exp (2 * π * y 0))
    (fun t => Conjugation.mk (Circle.exp (2 * π * t))) (fun _ => -1) := by
  have h := Winding.hasLoopMonodromy (G := Circle) (X := Conjugation Circle) 1 (MonoidHom.id Circle) continuous_id Conjugation.out
    continuous_id Winding.smul_conjugation_circle (ι := Fin 1)
    (fun y : Fin 1 → ℝ => Circle.exp (2 * π * y 0)) (fun _ => 1) (fun y => by simp)
    (fun t => Conjugation.mk (Circle.exp (2 * π * t)))
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)) (by simp) fun _ => rfl
  simp only [Int.cast_one, mul_one] at h
  exact h

/-- It is not one. -/
theorem not_monodromy_circle_one : ¬ Winding.circleRep.twisting.HasLoopMonodromy
    (fun y : Fin 1 → ℝ => Circle.exp (2 * π * y 0))
    (fun t => Conjugation.mk (Circle.exp (2 * π * t))) (fun _ => 1) := fun h => by
  have e := congrFun (monodromy_unique _ h monodromy_circle) 0
  norm_num at e

end KTheory.LoopMonodromySanity

end Tests

end
