/-
Self-crossing changes of links.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.Crossing
import Canon.Lemmas.LinkHomotopy.Decide.Relation

/-!
# Self-crossing changes

In suitable coordinates a link meets a cube in two arcs of one component, one passing over the
other.  A self-crossing change makes it pass under.  It is a link homotopy.  The two resolutions
of a double point of a component differ by such a change.

## Main definitions and results

* `Checks.LinkHomotopyMoves.IsSelfCrossingChange`
* `Checks.LinkHomotopyMoves.IsSelfCrossingChange.linkHomotopic`
* `Checks.LinkHomotopyMoves.HasCrossing.eventually_isSelfCrossingChange`
-/

open Set Filter Real
open scoped Topology

namespace Checks.LinkHomotopyMoves

/-- The link `γ'` arises from the link `γ` by a *self-crossing change*: there are coordinates `h` of
the space in which the cube `[-1, 1]³` meets `γ` exactly in two arcs of one component `i`.  The
second arc is a segment of the second axis, the first one passes over it along the first axis.  In
`γ'` this first arc passes under the second one instead, and nothing else is changed. -/
def IsSelfCrossingChange {ι M : Type*} [TopologicalSpace M] (γ γ' : ι → ℝ → M) : Prop :=
  ∃ (h : M ≃ₜ (Fin 3 → ℝ)) (i : ι) (s t δ : ℝ), 0 < δ ∧
    (∀ r ∈ Icc (-1 : ℝ) 1, h (γ i (s + r * δ)) = ![r, 0, (1 - |r|) / 2] ∧
      h (γ' i (s + r * δ)) = ![r, 0, -((1 - |r|) / 2)] ∧ h (γ i (t + r * δ)) = ![0, r, 0]) ∧
    (∀ j θ, ‖h (γ j θ)‖ ≤ 1 → j = i ∧
      ∃ k : ℤ, |θ - s - k * (2 * π)| ≤ δ ∨ |θ - t - k * (2 * π)| ≤ δ) ∧
    ∀ j θ, γ' j θ ≠ γ j θ → j = i ∧ ∃ k : ℤ, |θ - s - k * (2 * π)| ≤ δ

/-- **Self-crossing changes are link homotopies.**  The first arc is moved straight through the
second one. -/
theorem IsSelfCrossingChange.linkHomotopic {M : Type*} [TopologicalSpace M] {m : ℕ}
    {γ γ' : Fin m → ℝ → M} (hγ : IsSelfCrossingChange γ γ') (hc : ∀ i, Continuous (γ i))
    (hc' : ∀ i, Continuous (γ' i)) (hp : ∀ i, Function.Periodic (γ i) (2 * π))
    (hp' : ∀ i, Function.Periodic (γ' i) (2 * π))
    (hd : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t) : Knot.LinkHomotopic γ γ' := by
  obtain ⟨h, i, s, t, δ, hδ, hr, hbox, hoff⟩ := hγ
  have key : ∀ j θ, ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • h (γ j θ) + u • h (γ' j θ) = h (γ j θ) ∨
        j = i ∧ ‖(1 - u) • h (γ j θ) + u • h (γ' j θ)‖ ≤ 1 := fun j θ u hu => by
    by_cases e : γ' j θ = γ j θ
    · left
      rw [e]
      module
    · obtain ⟨rfl, k, hk⟩ := hoff j θ e
      refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨r, hr1, hθ⟩ : ∃ r ∈ Icc (-1 : ℝ) 1, θ = s + r * δ + k * (2 * π) := by
        refine ⟨(θ - s - k * (2 * π)) / δ, ?_, by field_simp; ring⟩
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hδ]
        exact (div_le_one hδ).2 hk
      rw [hθ, (hp j).int_mul, (hp' j).int_mul, (hr r hr1).1, (hr r hr1).2.1]
      have habs : |r| ≤ 1 := abs_le.2 hr1
      have h0 := abs_nonneg r
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
      fin_cases l
      · have e : (1 - u) * r + u * r = r := by ring
        simpa [e] using habs
      · simp
      · have e : (1 - u) * ((1 - |r|) / 2) + u * -((1 - |r|) / 2) =
            (1 - 2 * u) * ((1 - |r|) / 2) := by ring
        have hu2 : |1 - 2 * u| ≤ 1 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have h1 : |(1 - |r|) / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        show ‖(1 - u) * ((1 - |r|) / 2) + u * -((1 - |r|) / 2)‖ ≤ 1
        rw [e, Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ hu2 (abs_nonneg _) h1
  refine ⟨fun j p => h.symm ((1 - p.1) • h (γ j p.2) + p.1 • h (γ' j p.2)), fun j => ?_,
    fun j u θ => ?_, fun j θ => ?_, fun j θ => ?_, fun u hu j j' hj x y e => ?_⟩
  · have := hc j
    have := hc' j
    fun_prop
  · simp only [hp j θ, hp' j θ]
  · simp
  · simp
  · have e := h.symm.injective e
    dsimp only at e
    rcases key j x u hu with h1 | ⟨h1, h1'⟩ <;> rcases key j' y u hu with h2 | ⟨h2, h2'⟩
    · rw [h1, h2] at e
      exact hd j j' hj x y (h.injective e)
    · rw [← e, h1] at h2'
      exact hj ((hbox j x h2').1.trans h2.symm)
    · rw [e, h2] at h1'
      exact hj (h1.trans (hbox j' y h1').1.symm)
    · exact hj (h1.trans h2.symm)

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three independent vectors of a space of dimension three are the axes of coordinates with any
given origin. -/
theorem exists_coordinates (hE : Module.finrank ℝ E = 3) {a b c : E}
    (h : LinearIndependent ℝ ![a, b, c]) (P : E) :
    ∃ h : E ≃ₜ (Fin 3 → ℝ), ∀ x y z : ℝ, h (P + (x • a + y • b + z • c)) = ![x, y, z] := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let B := basisOfLinearIndependentOfCardEqFinrank h (by simp [hE])
  refine ⟨(Homeomorph.addLeft (-P)).trans B.equivFunL.toHomeomorph, fun x y z => ?_⟩
  show B.equivFunL (-P + (P + (x • a + y • b + z • c))) = ![x, y, z]
  rw [neg_add_cancel_left]
  have : x • a + y • b + z • c = B.equivFunL.symm ![x, y, z] := by
    show _ = B.equivFun.symm ![x, y, z]
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
    simp [B]
  rw [this, ContinuousLinearEquiv.apply_symm_apply]

namespace HasCrossing

variable {γ G : ι → ℝ → E} {i : ι} {s t : ℝ} {a b : E}

/-- Only the two strands of the crossing come near to the double point. -/
theorem exists_near [Finite ι] (h : HasCrossing γ i s t a b) (hγ : ArePolygons γ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ d > 0, ∀ j θ, ‖γ j θ - γ i s‖ < d →
      j = i ∧ ∃ k : ℤ, |θ - s - k * (2 * π)| < ρ ∨ |θ - t - k * (2 * π)| < ρ := by
  have hone : ∀ j, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖γ j θ - γ i s‖ < d →
      j = i ∧ ∃ k : ℤ, |θ - s - k * (2 * π)| < ρ ∨ |θ - t - k * (2 * π)| < ρ := fun j => by
    refine isCompact_Icc.induction_on
      (p := fun S => ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ θ ∈ S, ‖γ j θ - γ i s‖ < d →
        j = i ∧ ∃ k : ℤ, |θ - s - k * (2 * π)| < ρ ∨ |θ - t - k * (2 * π)| < ρ)
      (Eventually.of_forall fun d θ hθ => hθ.elim)
      (fun S T hST hT => hT.mono fun d hd θ hθ => hd θ (hST hθ))
      (fun S T hS hT => ?_) (fun x hx => ?_)
    · filter_upwards [hS, hT] with d h1 h2 θ hθ
      exact hθ.elim (h1 θ) (h2 θ)
    · by_cases e : γ j x = γ i s
      · obtain ⟨hj, k, hk⟩ :
            j = i ∧ ∃ k : ℤ, x - s - k * (2 * π) = 0 ∨ x - t - k * (2 * π) = 0 := by
          rcases h.only j i x s e with ⟨hj, k, hk⟩ | ⟨hj, -, k, l, ⟨hk, -⟩ | ⟨hk, -⟩⟩
          · exact ⟨hj, k, Or.inl (by linarith)⟩
          · exact ⟨hj, k, Or.inl (by linarith)⟩
          · exact ⟨hj, k, Or.inr (by linarith)⟩
        have o1 : IsOpen {θ : ℝ | |θ - s - k * (2 * π)| < ρ} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        have o2 : IsOpen {θ : ℝ | |θ - t - k * (2 * π)| < ρ} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds ((o1.union o2).mem_nhds ?_),
          Eventually.of_forall fun d θ hθ _ => ⟨hj, k, hθ⟩⟩
        rcases hk with hk | hk
        · exact Or.inl (by simpa [hk] using hρ)
        · exact Or.inr (by simpa [hk] using hρ)
      · have hd : 0 < ‖γ j x - γ i s‖ := norm_pos_iff.2 (sub_ne_zero.2 e)
        have := hγ.continuous j
        have o1 : IsOpen {θ : ℝ | ‖γ j x - γ i s‖ / 2 < ‖γ j θ - γ i s‖} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (o1.mem_nhds (half_lt_self hd)), ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hd))] with d hd' θ hθ hθ'
        exact absurd (hθ'.trans hd') (not_lt.2 (le_of_lt hθ))
  obtain ⟨d, hd, hd0⟩ := ((eventually_all.2 hone).and self_mem_nhdsWithin).exists
  refine ⟨d, hd0, fun j θ hθ => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := exists_mem_period θ
  rw [(hγ.periodic j).int_mul] at hθ
  obtain ⟨hj, k, hk⟩ := hd j x hx hθ
  refine ⟨hj, k + l, ?_⟩
  push_cast
  rwa [show x + l * (2 * π) - s - (k + l) * (2 * π) = x - s - k * (2 * π) by ring,
    show x + l * (2 * π) - t - (k + l) * (2 * π) = x - t - k * (2 * π) by ring]

/-- Near the double point the first strand is lifted over the second one in a peak.  The lifted and
the lowered curves differ by a self-crossing change. -/
theorem exists_displacement [Finite ι] (hE : Module.finrank ℝ E = 3)
    (h : HasCrossing γ i s t a b) (hγ : ArePolygons γ) {u : E}
    (hli : LinearIndependent ℝ ![a, b, u]) :
    ∃ T : ι → ℝ → E, ArePolygons T ∧ T i s = u ∧ T i t = 0 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      IsSelfCrossingChange (fun j θ => γ j θ + τ • T j θ) fun j θ => γ j θ + (-τ) • T j θ := by
  classical
  obtain ⟨ρ, hρ, hlin⟩ := Metric.eventually_nhds_iff.1 (h.left.and h.right)
  obtain ⟨d₀, hd₀, hst⟩ := exists_pos_le_abs_sub h.ne
  obtain ⟨d, hd, hnear⟩ := h.exists_near hγ hρ
  have hna := norm_nonneg a
  have hnb := norm_nonneg b
  obtain ⟨N, hN, hN2⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).eventually
    (Iio_mem_nhds (show 0 < min ρ (min (d₀ / 2) (d / (2 * (‖a‖ + ‖b‖ + 1)))) by positivity))).and
      (eventually_ge_atTop 2)).exists
  have : NeZero N := ⟨by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  set δ := 2 * π / N with hδ
  have hδ0 : 0 < δ := by positivity
  have hδρ : δ < ρ := hN.trans_le (min_le_left _ _)
  have hδd₀ : δ < d₀ / 2 := hN.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ * (‖a‖ + ‖b‖) < d / 2 := by
    have := (lt_div_iff₀ (by positivity)).1
      (hN.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  obtain ⟨φ, hφ, hpeak, hφ1, hoff⟩ := exists_peak (N := N) hN2 i s
  -- the second strand is not displaced
  have ht0 : ∀ r ∈ Icc (-1 : ℝ) 1, φ i (t + r * δ) = 0 := fun r hr => by
    by_contra hne
    obtain ⟨-, k, hk⟩ := hoff i _ hne
    have h1 := hst (-k)
    have h2 : |r * δ| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_left hδ0.le (abs_le.2 hr)
    rw [← hδ] at hk
    rw [abs_le] at hk h2
    push_cast at h1
    rcases le_abs.1 h1 with h1 | h1 <;> linarith [hk.1, hk.2, h2.1, h2.2]
  refine ⟨fun j θ => φ j θ • u, hφ.map (LinearMap.toSpanSingleton ℝ E u), ?_, ?_, ?_⟩
  · have := hpeak 0 (by norm_num)
    rw [zero_mul, add_zero, abs_zero, sub_zero] at this
    show φ i s • u = u
    rw [this, one_smul]
  · have := ht0 0 (by norm_num)
    rw [zero_mul, add_zero] at this
    show φ i t • u = 0
    rw [this, zero_smul]
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), 3 * (|τ| * ‖u‖) < d / 2 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using hd)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hsmall, self_mem_nhdsWithin] with τ hτ hτ0
  have hτ0 : 0 < τ := hτ0
  rw [abs_of_pos hτ0] at hτ
  have hli' : LinearIndependent ℝ ![δ • a, δ • b, (2 * τ) • u] := by
    have := hli.units_smul
      ![Units.mk0 δ hδ0.ne', Units.mk0 δ hδ0.ne', Units.mk0 (2 * τ) (by positivity)]
    convert this using 1
    funext l
    fin_cases l <;> rfl
  obtain ⟨c, hc⟩ := exists_coordinates hE hli' (γ i s)
  -- the strands in these coordinates
  have hrδ : ∀ r ∈ Icc (-1 : ℝ) 1, dist (r * δ) 0 < ρ := fun r hr => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ0]
    exact (mul_le_of_le_one_left hδ0.le (abs_le.2 hr)).trans_lt hδρ
  refine ⟨c, i, s, t, δ, hδ0, fun r hr => ⟨?_, ?_, ?_⟩, fun j θ hj => ?_, fun j θ hj => ?_⟩
  · dsimp only
    rw [(hlin (hrδ r hr)).1, hpeak r hr, ← hc]
    congr 1
    module
  · dsimp only
    rw [(hlin (hrδ r hr)).1, hpeak r hr, ← hc]
    congr 1
    module
  · dsimp only
    rw [(hlin (hrδ r hr)).2, ht0 r hr, ← hc, h.eq]
    congr 1
    module
  · -- only the two arcs lie in the cube
    obtain ⟨f, hf⟩ : ∃ f, c (γ j θ + τ • φ j θ • u) = f := ⟨_, rfl⟩
    rw [hf] at hj
    have hf' : γ j θ + τ • φ j θ • u =
        γ i s + (f 0 • δ • a + f 1 • δ • b + f 2 • (2 * τ) • u) := by
      apply c.injective
      rw [hf, hc]
      funext l
      fin_cases l <;> rfl
    have hfl : ∀ l, |f l| ≤ 1 := fun l => (norm_le_pi_norm f l).trans hj
    have hclose : ‖γ j θ - γ i s‖ < d := by
      have e : γ j θ - γ i s =
          (f 0 * δ) • a + (f 1 * δ) • b + (f 2 * (2 * τ) - τ * φ j θ) • u := by
        rw [eq_sub_of_add_eq hf']
        module
      have n0 : |f 0 * δ| ≤ δ := by
        rw [abs_mul, abs_of_pos hδ0]
        exact mul_le_of_le_one_left hδ0.le (hfl 0)
      have n1 : |f 1 * δ| ≤ δ := by
        rw [abs_mul, abs_of_pos hδ0]
        exact mul_le_of_le_one_left hδ0.le (hfl 1)
      have n2 : |f 2 * (2 * τ) - τ * φ j θ| ≤ 3 * τ := by
        have g1 := abs_le.1 (hfl 2)
        have g2 := abs_le.1 (hφ1 j θ)
        rw [abs_le]
        constructor <;> nlinarith
      rw [e]
      have n3 : ‖(f 0 * δ) • a + (f 1 * δ) • b + (f 2 * (2 * τ) - τ * φ j θ) • u‖ ≤
          δ * ‖a‖ + δ * ‖b‖ + 3 * τ * ‖u‖ := by
        refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_) <;>
          rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul_of_nonneg_right n0 hna
        · exact mul_le_mul_of_nonneg_right n1 hnb
        · exact mul_le_mul_of_nonneg_right n2 (norm_nonneg u)
      linarith
    obtain ⟨rfl, k, hk⟩ := hnear j θ hclose
    have hzero := Fintype.linearIndependent_iff.1 hli
    refine ⟨rfl, k, hk.imp (fun hk => ?_) fun hk => ?_⟩
    · have e : θ = s + (θ - s - k * (2 * π)) + k * (2 * π) := by ring
      have e1 : γ j θ = γ j s + (θ - s - k * (2 * π)) • a := by
        conv_lhs => rw [e, (hγ.periodic j).int_mul]
        exact (hlin (by rwa [Real.dist_eq, sub_zero])).1
      have := hzero ![θ - s - k * (2 * π) - f 0 * δ, -(f 1 * δ), τ * φ j θ - f 2 * (2 * τ)] (by
        rw [Fin.sum_univ_three]
        rw [e1, ← sub_eq_zero] at hf'
        rw [← hf']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        module) 0
      rw [sub_eq_zero.1 this, abs_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_left hδ0.le (hfl 0)
    · have e : θ = t + (θ - t - k * (2 * π)) + k * (2 * π) := by ring
      have e1 : γ j θ = γ j s + (θ - t - k * (2 * π)) • b := by
        conv_lhs => rw [e, (hγ.periodic j).int_mul]
        rw [h.eq]
        exact (hlin (by rwa [Real.dist_eq, sub_zero])).2
      have := hzero ![-(f 0 * δ), θ - t - k * (2 * π) - f 1 * δ, τ * φ j θ - f 2 * (2 * τ)] (by
        rw [Fin.sum_univ_three]
        rw [e1, ← sub_eq_zero] at hf'
        rw [← hf']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        module) 1
      rw [sub_eq_zero.1 this, abs_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_left hδ0.le (hfl 1)
  · have : φ j θ ≠ 0 := fun h0 => hj (by simp [h0])
    exact hoff j θ this

/-- **The two resolutions of a double point.**  Small displacements out of the plane of the
crossing, in one direction and in the opposite one, give links that differ by ambient isotopies and
one self-crossing change. -/
theorem eventually_isSelfCrossingChange [Finite ι] (hE : Module.finrank ℝ E = 3)
    (h : HasCrossing γ i s t a b) (hγ : ArePolygons γ) (hG : ArePolygons G)
    (hli : LinearIndependent ℝ ![a, b, G i s - G i t]) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ δ δ' : ι → ℝ → E, IsCarried (fun j θ => γ j θ + τ • G j θ) δ ∧
      IsSelfCrossingChange δ δ' ∧ IsCarried (fun j θ => γ j θ + (-τ) • G j θ) δ' := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨T, hT, hTs, hTt, hchange⟩ := h.exists_displacement hE hγ hli
  have hW := hT.sub hG
  have hdis := h.eventually_areDisjointCircles hγ hG hW (by simp [hTs, hTt]) hli
  have hcarry : ∀ τ : ℝ, (∀ σ ∈ Icc (0 : ℝ) 1, AreDisjointCircles fun j θ =>
      γ j θ + τ • (G j θ + σ • (T j θ - G j θ))) →
      IsCarried (fun j θ => γ j θ + τ • G j θ) fun j θ => γ j θ + τ • T j θ := fun τ hτ => by
    have := isCarried_add (hγ.add (hG.smul τ)) (hW.smul τ) fun σ hσ => by
      convert hτ σ hσ using 3
      module
    convert this using 3
    module
  have h1 := hdis.filter_mono (nhdsWithin_mono 0 fun τ (hτ : τ ∈ Ioi (0 : ℝ)) => ne_of_gt hτ)
  have hneg : Tendsto (fun τ : ℝ => -τ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact neg_ne_zero.2 (ne_of_gt hτ)
  have h2 := hneg.eventually hdis
  filter_upwards [h1, h2, hchange] with τ h1 h2 h3
  exact ⟨_, _, hcarry τ h1, h3, hcarry (-τ) h2⟩

end HasCrossing

end Checks.LinkHomotopyMoves
