/-
The words of reparametrised loops and paths.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# Words of reparametrised loops and paths

A reparametrised loop goes once round in one of the two directions, so up to homotopy it is the
loop or its reverse, and the words of the two have one length.  So it is for paths.

## Main results

* `SkeinStructure.Guts.DiscSystem.length_word_loop`,
  `SkeinStructure.Guts.DiscSystem.length_word_path`.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Paths read along a line from real paths with the same ends have one word. -/
private theorem word_eq_of_line (g : C(ℝ, X)) {x y : X} {δ δ' : Path x y} {p p' : I → ℝ}
    (hp : Continuous p) (hp' : Continuous p') (h0 : p 0 = p' 0) (h1 : p 1 = p' 1)
    (hδ : ∀ t, δ t = g (p t)) (hδ' : ∀ t, δ' t = g (p' t)) : D.word δ = D.word δ' := by
  refine D.word_eq_of_homotopic ⟨{
    toFun := fun st => g ((1 - (st.1 : ℝ)) * p st.2 + st.1 * p' st.2)
    continuous_toFun := g.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hp.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (hp'.comp continuous_snd)))
    map_zero_left := fun t => by simp [hδ t]
    map_one_left := fun t => by simp [hδ' t]
    prop' := ?_ }⟩
  rintro s t (rfl | rfl)
  · show g _ = δ 0
    rw [hδ, ← h0]
    ring_nf
  · show g _ = δ 1
    rw [hδ, ← h1]
    ring_nf

/-- A reversed word is as long. -/
theorem length_word_symm {x y : X} (δ : Path x y) :
    (D.word δ.symm).toWord.length = (D.word δ).toWord.length := by
  rw [word_symm, FreeGroup.toWord_inv, FreeGroup.invRev_length]

/-- The lift of a reparametrised turn ends one turn away. -/
private theorem exists_lift_turn (φ : Circle ≃ₜ Circle) (z : Circle) :
    ∃ (F : C(ℝ, ℝ)) (s : ℤ), (s = 1 ∨ s = -1) ∧ F 1 = F 0 + s * (2 * π) ∧
      ∀ t, Circle.exp (F t) = φ (z * Circle.exp (2 * π * t)) := by
  let g : C(ℝ, Circle) := ⟨fun t => φ (z * Circle.exp (2 * π * t)), by fun_prop⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g 0)
  obtain ⟨F, ⟨-, hF'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 θ hθ
  have hF : ∀ t, Circle.exp (F t) = g t := congrFun hF'
  have heq : ∀ t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → t < t' →
      Circle.exp (F t) = Circle.exp (F t') → t = 0 ∧ t' = 1 := by
    intro t t' ht ht' hlt h
    rw [hF, hF] at h
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (φ.injective h))
    have e : t = t' + j := by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linear_combination hj
    have a : (-2 : ℝ) < j := by linarith [ht.1, ht'.2]
    have b : (j : ℝ) < 0 := by linarith
    norm_cast at a b
    obtain rfl : j = -1 := by omega
    push_cast at e
    constructor <;> linarith [ht.1, ht'.2]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, F 1 = F 0 + k * (2 * π) :=
    Circle.exp_eq_exp.1 (by rw [hF, hF]; simp [g])
  refine ⟨F, k, ?_, hk, hF⟩
  have hm : F (1 / 2) ≠ F 0 := fun h => by
    have := (heq 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by rw [h])).2
    norm_num at this
  have hk0 : k ≠ 0 := fun h => by
    subst h
    set v := (F 0 + F (1 / 2)) / 2 with hv
    have hv1 : v ∈ uIcc (F 0) (F (1 / 2)) := by
      rcases le_total (F 0) (F (1 / 2)) with hle | hle
      · rw [uIcc_of_le hle]; constructor <;> linarith
      · rw [uIcc_of_ge hle]; constructor <;> linarith
    have hv2 : v ∈ uIcc (F (1 / 2)) (F 1) := by
      rw [show F 1 = F 0 by simpa using hk, uIcc_comm]
      exact hv1
    obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc F.continuous.continuousOn hv1
    obtain ⟨s', hs', hsv'⟩ := intermediate_value_uIcc F.continuous.continuousOn hv2
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs'
    have hlt : s < s' := by
      rcases (hs.2.trans hs'.1).eq_or_lt with e | e
      · refine absurd ?_ hm
        have : s = 1 / 2 := le_antisymm hs.2 (e ▸ hs'.1)
        rw [this] at hsv
        linarith
      · exact e
    obtain ⟨rfl, -⟩ := heq s s' ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [hs'.1], hs'.2⟩ hlt
      (by rw [hsv, hsv'])
    exact hm (by linarith)
  have hπ := Real.two_pi_pos
  by_contra hcon
  push Not at hcon
  -- a lift of two turns passes the end of one
  obtain ⟨r, hr, hv⟩ : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ F 0 + r * (2 * π) ∈ uIcc (F 0) (F 1) := by
    rcases hk0.lt_or_gt with h | h
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [uIcc_of_ge (by rw [hk]; nlinarith)]
      push_cast
      constructor <;> rw [hk] at * <;> nlinarith
    · refine ⟨1, Or.inl rfl, ?_⟩
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [uIcc_of_le (by rw [hk]; nlinarith)]
      push_cast
      constructor <;> rw [hk] at * <;> nlinarith
  obtain ⟨t, ht, htv⟩ := intermediate_value_uIcc F.continuous.continuousOn hv
  rw [uIcc_of_le zero_le_one] at ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rcases hr with rfl | rfl <;> push_cast at htv <;> linarith
  obtain ⟨-, rfl⟩ := heq 0 t ⟨le_rfl, zero_le_one⟩ ht ht0
    (Circle.exp_eq_exp.2 ⟨-r, by rw [htv]; push_cast; ring⟩)
  rw [hk] at htv
  have hkr : (k : ℝ) = r := mul_right_cancel₀ hπ.ne' (by linarith)
  norm_cast at hkr
  subst hkr
  exact hr.elim hcon.1 hcon.2

/-- **A reparametrised loop has a word as long.** -/
theorem length_word_loop (f : C(Circle, X)) (φ : Circle ≃ₜ Circle) (z : Circle) {n : ℕ}
    (h : ∀ (x : X) (δ : Path x x),
      (∀ t : I, δ t = f (φ z * Circle.exp (2 * π * (t : ℝ)))) → (D.word δ).toWord.length = n)
    {x : X} (δ : Path x x) (hδ : ∀ t : I, δ t = f (φ (z * Circle.exp (2 * π * (t : ℝ))))) :
    (D.word δ).toWord.length = n := by
  obtain ⟨F, s, hs, hF1, hF⟩ := exists_lift_turn φ z
  let g : C(ℝ, X) := f.comp ⟨Circle.exp, Circle.exp.continuous⟩
  have hF0 : Circle.exp (F 0) = φ z := by simpa using hF 0
  have hx : x = f (φ z) := by
    rw [← δ.source, hδ]
    simp
  let δ₀ : Path x x :=
    { toFun := fun t => f (φ z * Circle.exp (2 * π * (t : ℝ)))
      continuous_toFun := f.continuous.comp (continuous_const.mul
        (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))
      source' := by simp [hx]
      target' := by simp [hx] }
  rw [← h x δ₀ fun t => rfl]
  rcases hs with rfl | rfl
  · refine congrArg (fun w => (FreeGroup.toWord w).length) (word_eq_of_line g
      (p := fun t : I => F t) (p' := fun t : I => F 0 + 2 * π * t)
      (F.continuous.comp continuous_subtype_val) (by fun_prop) (by simp) (by simp [hF1])
      (fun t => (hδ t).trans (congrArg f (hF t).symm)) fun t => ?_)
    show f _ = f (Circle.exp _)
    rw [Circle.exp_add, hF0]
  · rw [← length_word_symm δ₀]
    refine congrArg (fun w => (FreeGroup.toWord w).length) (word_eq_of_line g
      (p := fun t : I => F t) (p' := fun t : I => F 0 - 2 * π * t)
      (F.continuous.comp continuous_subtype_val) (by fun_prop) (by simp) (by simp [hF1]; ring)
      (fun t => (hδ t).trans (congrArg f (hF t).symm)) fun t => ?_)
    show f (φ z * Circle.exp (2 * π * (σ t : ℝ))) = f (Circle.exp _)
    rw [← hF0, ← Circle.exp_add, unitInterval.coe_symm_eq]
    exact congrArg f (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)

/-- **A reparametrised path has a word as long.** -/
theorem length_word_path (f : C(I, X)) (e : C(I, I))
    (he : (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0)) {n : ℕ}
    (h : ∀ (x y : X) (δ : Path x y), (∀ t, δ t = f t) → (D.word δ).toWord.length = n)
    {x y : X} (δ : Path x y) (hδ : ∀ t, δ t = f (e t)) : (D.word δ).toWord.length = n := by
  let g : C(ℝ, X) := f.comp
    ⟨projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
  have hg : ∀ t : I, g t = f t := fun t => congrArg f (projIcc_val zero_le_one t)
  have hx : f (e 0) = x := (hδ 0).symm.trans δ.source
  have hy : f (e 1) = y := (hδ 1).symm.trans δ.target
  rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0] at hx <;> rw [h1] at hy
  · let δ₀ : Path x y := ⟨f, hx, hy⟩
    rw [← h x y δ₀ fun t => rfl]
    exact congrArg (fun w => (FreeGroup.toWord w).length) (word_eq_of_line g
      (p := fun t : I => (e t : ℝ)) (p' := fun t : I => (t : ℝ)) (by fun_prop) (by fun_prop)
      (by simp [h0]) (by simp [h1]) (fun t => (hδ t).trans (hg _).symm) fun t => (hg t).symm)
  · let δ₀ : Path y x := ⟨f, hy, hx⟩
    rw [← h y x δ₀ fun t => rfl, ← length_word_symm δ₀]
    exact congrArg (fun w => (FreeGroup.toWord w).length) (word_eq_of_line g
      (p := fun t : I => (e t : ℝ)) (p' := fun t : I => (σ t : ℝ)) (by fun_prop) (by fun_prop)
      (by simp [h0]) (by simp [h1]) (fun t => (hδ t).trans (hg _).symm) fun t => (hg (σ t)).symm)

end SkeinStructure.Guts.DiscSystem

end
