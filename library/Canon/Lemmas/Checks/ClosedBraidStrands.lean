/-
The closed braid diagrams are the braid diagrams with their ends closed up.
-/
import Canon.Lemmas.Diagram.ClosedBraid.Angle
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Closed braid diagrams as closures

A braid diagram on `n` strands, drawn around a point `O`, has its ends on one ray from `O`.  Each
strand turns once around `O`, and closing up the ends gives a closed braid diagram.  Every closed
`n`-braid diagram arises in this way: cut it along a ray that avoids the crossings.

## Main definitions

* `Checks.BraidClosure.IsClosure`: a plane diagram is a braid diagram with its ends closed up.

## Main results

* `Checks.BraidClosure.isClosedBraidDiagram_iff`: the closed `n`-braid diagrams are the closures of
  the braid diagrams on `n` strands.
-/

open Set Diagram Function

namespace Checks.BraidClosure

variable {k : ℕ} {O : EuclideanSpace ℝ (Fin 2)} {J : Type*}

/-- The plane diagram `D` is a braid diagram with its ends closed up around the point `O`.  The
strand `j` is drawn over the angles from `α` to `α + 2π`, at the distance `r j a` from `O` at the
angle `a`; the strands begin at different points, and the strand `j` ends where `σ j` begins.  Up
to an increasing change `τ i` of its parameter, the component `D i` runs in one period once through
the strands of a cycle of `σ`, from the strand `s i` on, and each strand lies on one component. -/
structure IsClosure (D : PlaneDiagram k) (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) (r : J → ℝ → ℝ)
    (σ : Equiv.Perm J) : Prop where
  /-- The strands are continuous. -/
  continuousOn : ∀ j, ContinuousOn (r j) (Icc α (α + 2 * Real.pi))
  /-- The strands avoid the point `O`. -/
  pos : ∀ j, ∀ a ∈ Icc α (α + 2 * Real.pi), 0 < r j a
  /-- The strands begin at different points of the ray at the angle `α`. -/
  injective : Injective fun j => r j α
  /-- The end of a strand is closed up with the beginning of the next. -/
  closes : ∀ j, r j (α + 2 * Real.pi) = r (σ j) α
  /-- The components of the diagram run through the strands. -/
  exists_components : ∃ (s : Fin k → J) (τ : Fin k → ℝ ≃o ℝ),
    (∀ j, ∃! i, σ.SameCycle (s i) j) ∧ ∀ i,
      (∀ a, τ i (a + minimalPeriod σ (s i) * (2 * Real.pi)) = τ i a + 2 * Real.pi) ∧
      ∀ m : ℤ, ∀ a ∈ Icc α (α + 2 * Real.pi),
        D i (τ i (a + m * (2 * Real.pi))) = polarPoint O (r ((σ ^ m) (s i)) a) a

/-- Every angle lies in the range of the strands after some whole turns. -/
theorem exists_eq_add_turns (α b : ℝ) :
    ∃ (m : ℤ), ∃ a ∈ Ico α (α + 2 * Real.pi), b = a + m * (2 * Real.pi) := by
  obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos b α
  exact ⟨m, _, hm, by rw [zsmul_eq_mul, sub_add_cancel]⟩

/-- Two angles of the range of the strands that differ by whole turns are equal. -/
theorem eq_of_eq_add_turns {α a b : ℝ} (ha : a ∈ Ico α (α + 2 * Real.pi))
    (hb : b ∈ Ico α (α + 2 * Real.pi)) {m : ℤ} (h : a = b + m * (2 * Real.pi)) : a = b := by
  have h1 : (m : ℝ) < 1 := by
    by_contra hc
    nlinarith [ha.2, hb.1, Real.pi_pos, not_lt.1 hc]
  have h2 : (-1 : ℝ) < m := by
    by_contra hc
    nlinarith [ha.1, hb.2, Real.pi_pos, not_lt.1 hc]
  obtain rfl : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  simpa using h

/-- A change of parameter that adds a period for `p` turns adds `z` periods for `z * p` turns. -/
theorem apply_add_turns {τ : ℝ → ℝ} {p : ℕ}
    (h : ∀ a, τ (a + p * (2 * Real.pi)) = τ a + 2 * Real.pi) (z : ℤ) (a : ℝ) :
    τ (a + z * (p * (2 * Real.pi))) = τ a + z * (2 * Real.pi) := by
  induction z using Int.induction_on generalizing a with
  | zero => simp
  | succ z ih =>
    have h1 := ih (a + p * (2 * Real.pi))
    rw [h] at h1
    push_cast at h1 ⊢
    rw [show a + ((z : ℝ) + 1) * (p * (2 * Real.pi)) =
      a + p * (2 * Real.pi) + z * (p * (2 * Real.pi)) by ring, h1]
    ring
  | pred z ih =>
    have h1 := ih (a - p * (2 * Real.pi))
    have h2 := h (a - p * (2 * Real.pi))
    rw [sub_add_cancel] at h2
    push_cast at h1 ⊢
    rw [show a + (-(z : ℝ) - 1) * (p * (2 * Real.pi)) =
      a - p * (2 * Real.pi) + -z * (p * (2 * Real.pi)) by ring, h1, h2]
    ring

variable {D : PlaneDiagram k} {α : ℝ} {r : J → ℝ → ℝ} {σ : Equiv.Perm J}

/-- **The closure of a braid diagram is a closed braid diagram** with as many strands. -/
theorem IsClosure.isClosedBraidDiagram (h : IsClosure D O α r σ) {n : ℕ} (e : J ≃ Fin n) :
    D.IsClosedBraidDiagram O n := by
  obtain ⟨s, τ, hs, hτ⟩ := h.exists_components
  have hpolar : ∀ i b, ∃ ρ, 0 < ρ ∧ D i (τ i b) = polarPoint O ρ b := fun i b => by
    obtain ⟨m, a, ha, rfl⟩ := exists_eq_add_turns α b
    exact ⟨_, h.pos _ a (Ico_subset_Icc_self ha),
      ((hτ i).2 m a (Ico_subset_Icc_self ha)).trans (polarPoint_add_int_mul_two_pi ..).symm⟩
  refine ⟨fun i => ?_, fun φ hφ => ?_⟩
  · refine ⟨fun t => ‖D i t - O‖, (τ i).symm, (τ i).symm.continuous, (τ i).symm.strictMono,
      fun t => ?_⟩
    obtain ⟨ρ, hρ, hD⟩ := hpolar i ((τ i).symm t)
    rw [OrderIso.apply_symm_apply] at hD
    dsimp only
    rw [hD, norm_polarPoint_sub O hρ.le]
    exact ⟨hρ, rfl⟩
  · obtain ⟨z, a, ha, rfl⟩ := exists_eq_add_turns α φ
    have haI := Ico_subset_Icc_self ha
    simp only [polarPoint_add_int_mul_two_pi] at hφ ⊢
    have hset : {q | (∃ ρ, 0 < ρ ∧ q = polarPoint O ρ a) ∧ ∃ i t, D i t = q} =
        range fun j => polarPoint O (r j a) a := by
      ext q
      constructor
      · rintro ⟨⟨ρ, hρ, rfl⟩, i, t, ht⟩
        obtain ⟨b, rfl⟩ := (τ i).surjective t
        obtain ⟨m, a', ha', rfl⟩ := exists_eq_add_turns α b
        have ha'I := Ico_subset_Icc_self ha'
        rw [(hτ i).2 m a' ha'I] at ht
        obtain ⟨rfl, l, hl⟩ := (polarPoint_eq_iff (h.pos _ a' ha'I) hρ).1 ht
        obtain rfl := eq_of_eq_add_turns ha' ha hl
        exact ⟨_, rfl⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨i, ⟨m, hm⟩, -⟩ := hs j
        exact ⟨⟨_, h.pos j a haI, rfl⟩, i, τ i (a + m * (2 * Real.pi)), by
          rw [(hτ i).2 m a haI, hm]⟩
    have hinj : Injective fun j => polarPoint O (r j a) a := by
      intro j j' hj
      obtain ⟨i, ⟨m, rfl⟩, -⟩ := hs j
      obtain ⟨i', ⟨m', rfl⟩, -⟩ := hs j'
      have hD : D i (τ i (a + m * (2 * Real.pi))) = D i' (τ i' (a + m' * (2 * Real.pi))) := by
        rw [(hτ i).2 m a haI, (hτ i').2 m' a haI]
        exact hj
      obtain ⟨rfl, z, hz⟩ : SameParam i i' (τ i (a + m * (2 * Real.pi)))
          (τ i' (a + m' * (2 * Real.pi))) := by
        by_contra hne
        refine hφ _ (h.pos ((σ ^ m) (s i)) a haI) ?_
        rw [← (hτ i).2 m a haI]
        exact D.mem_crossings hD hne
      have hm := (τ i).injective ((sub_eq_iff_eq_add'.1 hz).trans
        (apply_add_turns (hτ i).1 z _).symm)
      have hm' : m = m' + minimalPeriod σ (s i) * z := by
        have : (m : ℝ) * (2 * Real.pi) = (m' + minimalPeriod σ (s i) * z) * (2 * Real.pi) := by
          linarith
        exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
      have hfix : (σ ^ minimalPeriod σ (s i)) (s i) = s i := by
        rw [Equiv.Perm.coe_pow]
        exact iterate_minimalPeriod
      rw [hm', zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast,
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix]
    rw [hset, ← image_univ, hinj.encard_image, encard_univ, ENat.card_congr e]
    simp

/-- The strands may be numbered in another way. -/
theorem IsClosure.congr {J' : Type*} (h : IsClosure D O α r σ) (e : J ≃ J') :
    IsClosure D O α (fun j => r (e.symm j)) (e.permCongr σ) := by
  obtain ⟨s, τ, hs, hτ⟩ := h.exists_components
  have hpow : ∀ (m : ℤ) (j : J), (e.permCongr σ ^ m) (e j) = e ((σ ^ m) j) := fun m j => by
    have := congrArg (fun f => f (e j)) (map_zpow e.permCongrHom σ m)
    simpa using this.symm
  have hper : ∀ j, minimalPeriod (e.permCongr σ) (e j) = minimalPeriod σ j := fun j => by
    refine Nat.dvd_right_iff_eq.1 fun n => ?_
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt,
      IsPeriodicPt, IsFixedPt, IsFixedPt, ← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
    have := hpow n j
    rw [zpow_natCast, zpow_natCast] at this
    rw [this, e.apply_eq_iff_eq]
  refine ⟨fun j => h.continuousOn _, fun j => h.pos _, h.injective.comp e.symm.injective,
    fun j => ?_, fun i => e (s i), τ, fun j => ?_, fun i => ⟨?_, fun m a ha => ?_⟩⟩
  · simpa using h.closes (e.symm j)
  · obtain ⟨i, ⟨m, hm⟩, hi⟩ := hs (e.symm j)
    refine ⟨i, ⟨m, by rw [hpow, hm, e.apply_symm_apply]⟩, ?_⟩
    rintro i' ⟨m', hm'⟩
    exact hi i' ⟨m', by rw [← hm', hpow, e.symm_apply_apply]⟩
  · rw [hper]
    exact (hτ i).1
  · rw [hpow, e.symm_apply_apply]
    exact (hτ i).2 m a ha

/-- A radius that returns after `w` turns, at an angle that is given by its class modulo `w`. -/
theorem radius_val {ψ : ℝ → ℝ} {w : ℕ} [NeZero w]
    (hψ : ∀ a, ψ (a + w * (2 * Real.pi)) = ψ a) (m : ℤ) (a : ℝ) :
    ψ (a + (m : ZMod w).val * (2 * Real.pi)) = ψ (a + m * (2 * Real.pi)) := by
  have h1 : (((m : ZMod w).val : ℤ) : ℝ) = m - w * (m / w : ℤ) := by
    rw [ZMod.val_intCast, Int.emod_def]
    push_cast
    ring
  have h2 := (show Function.Periodic ψ (w * (2 * Real.pi)) from hψ).sub_int_mul_eq (m / w)
    (x := a + m * (2 * Real.pi))
  rw [← h2, ← Int.cast_natCast, h1]
  ring_nf

/-- **A closed braid diagram is the closure of a braid diagram**, with as many strands. -/
theorem exists_isClosure {n : ℕ} (h : D.IsClosedBraidDiagram O n) :
    ∃ (α : ℝ) (r : Fin n → ℝ → ℝ) (σ : Equiv.Perm (Fin n)), IsClosure D O α r σ := by
  choose θ ψ w hw hθ hstep hψc hψ hD using fun i =>
    (h.1 i).exists_radius (D.contDiff i).continuous (D.periodic i)
  have hne : ∀ i, NeZero (w i) := fun i => ⟨(hw i).ne'⟩
  obtain ⟨α, hα⟩ := D.exists_forall_polarPoint_notMem_crossings O
  let τ : Fin k → ℝ ≃o ℝ := fun i =>
    ((hθ i).orderIsoOfSurjective (θ i) (θ i).surjective).symm
  have hθτ : ∀ i a, θ i (τ i a) = a := fun i a =>
    ((hθ i).orderIsoOfSurjective (θ i) (θ i).surjective).apply_symm_apply a
  have hDτ : ∀ i a, D i (τ i a) = polarPoint O (ψ i a) a := fun i a => by rw [hD, hθτ]
  have hτstep : ∀ i a, τ i (a + w i * (2 * Real.pi)) = τ i a + 2 * Real.pi := fun i a =>
    (hθ i).injective (by rw [hθτ, hstep, hθτ])
  have hψp : ∀ i a, ψ i (a + w i * (2 * Real.pi)) = ψ i a := fun i a => by
    have h1 := hDτ i (a + w i * (2 * Real.pi))
    rw [hτstep, D.periodic i, hDτ] at h1
    exact ((polarPoint_eq_iff (hψ i _) (hψ i _)).1 h1).1.symm
  let J : Type := Σ i, ZMod (w i)
  let r : J → ℝ → ℝ := fun j a => ψ j.1 (a + j.2.val * (2 * Real.pi))
  let σ : Equiv.Perm J := Equiv.Perm.sigmaCongrRightHom _ fun i => Equiv.addRight (1 : ZMod (w i))
  have hσ : ∀ (m : ℤ) (i : Fin k) (x : ZMod (w i)), (σ ^ m) ⟨i, x⟩ = ⟨i, x + m⟩ := by
    intro m i x
    rw [← map_zpow]
    change (⟨i, ((fun i => Equiv.addRight (1 : ZMod (w i))) ^ m) i x⟩ : J) = _
    rw [Pi.pow_apply, Equiv.zsmul_addRight, Equiv.coe_addRight, zsmul_one]
  have hr : ∀ (m : ℤ) (j : J) (a : ℝ), r ((σ ^ m) j) a = r j (a + m * (2 * Real.pi)) := by
    rintro m ⟨i, x⟩ a
    have h1 := radius_val (hψp i) (x.val + m) a
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h1
    rw [hσ]
    refine h1.trans (congrArg (ψ i) ?_)
    push_cast
    ring
  have hpt : ∀ j : J, D j.1 (τ j.1 (α + j.2.val * (2 * Real.pi))) = polarPoint O (r j α) α :=
    fun j => by
    rw [hDτ, ← Int.cast_natCast, polarPoint_add_int_mul_two_pi]
    rfl
  have hJ : IsClosure D O α r σ := by
    refine ⟨fun j => ?_, fun j a _ => hψ _ _, fun j j' hj => ?_, fun j => ?_, fun i => ⟨i, 0⟩, τ,
      fun j => ⟨j.1, ⟨j.2.val, ?_⟩, ?_⟩, fun i => ⟨?_, fun m a _ => ?_⟩⟩
    · exact ((hψc _).comp (continuous_id.add continuous_const)).continuousOn
    · have hp := (hpt j).trans ((congrArg (polarPoint O · α) hj).trans (hpt j').symm)
      obtain ⟨i, x⟩ := j
      obtain ⟨i', x'⟩ := j'
      obtain ⟨rfl, z, hz⟩ : SameParam i i' (τ i (α + x.val * (2 * Real.pi)))
          (τ i' (α + x'.val * (2 * Real.pi))) := by
        by_contra hne
        exact hα _ (hψ _ _) (hpt ⟨i, x⟩ ▸ D.mem_crossings hp hne)
      have h1 := (τ i).injective ((sub_eq_iff_eq_add'.1 hz).trans
        (apply_add_turns (hτstep i) z _).symm)
      have h2 : (x.val : ℤ) = x'.val + z * w i := by
        have : (x.val : ℝ) * (2 * Real.pi) = (x'.val + z * w i) * (2 * Real.pi) := by linarith
        exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
      have h3 : x = x' := by simpa using congrArg (Int.cast : ℤ → ZMod (w i)) h2
      rw [h3]
    · rw [← zpow_one σ, hr]
      simp
    · rw [hσ, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    · rintro i ⟨m, hm⟩
      rw [hσ] at hm
      exact congrArg Sigma.fst hm
    · have : minimalPeriod σ (⟨i, 0⟩ : J) = w i := by
        refine Nat.dvd_right_iff_eq.1 fun m => ?_
        rw [← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow,
          ← zpow_natCast, hσ, zero_add, Int.cast_natCast, ← ZMod.natCast_eq_zero_iff]
        exact ⟨fun hm => eq_of_heq (Sigma.mk.inj_iff.1 hm).2, fun hm => by rw [hm]⟩
      rw [this]
      exact hτstep i
    · rw [hDτ, hr, polarPoint_add_int_mul_two_pi]
      simp [r]
  have hn := (h.2 α hα).symm.trans ((hJ.isClosedBraidDiagram (Fintype.equivFin J)).2 α hα)
  exact ⟨α, _, _, hJ.congr (Fintype.equivFinOfCardEq (by exact_mod_cast hn.symm))⟩

/-- **The closed `n`-braid diagrams about `O` are the braid diagrams on `n` strands around `O` with
their ends closed up.** -/
theorem isClosedBraidDiagram_iff (D : PlaneDiagram k) (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    D.IsClosedBraidDiagram O n ↔
      ∃ (α : ℝ) (r : Fin n → ℝ → ℝ) (σ : Equiv.Perm (Fin n)), IsClosure D O α r σ :=
  ⟨exists_isClosure, fun ⟨_, _, _, h⟩ => h.isClosedBraidDiagram (Equiv.refl _)⟩

end Checks.BraidClosure
