import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Split
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Compose
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableInputs

/-!
# Stable charts from decompositions into points with one leg

Let coordinates without negative corners have, up to a positive multiple, the shear of a sum of
compatible points, each with one leg in a chart reached inside the edges where the coordinates
are not zero. Then stable charts exist: the edges where the shear of a member is not zero are
edges where the coordinates are not zero, as the members have no opposite signs.

## Main statements

* `hasStableCharts_of_forall_decomposition`.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph AtomicX

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E}

omit [DecidableEq E] [Fintype E] in
/-- Where coordinates without negative corners vanish their shear vanishes. -/
theorem shear_eq_zero_of_apply_eq_zero {a : E → ℤ} (ha : HasNonnegCorners Γ a) {k : E}
    (hk : a k = 0) : shear Γ a k = 0 := by
  have key : ∀ b : Bool, a (Γ.rot (k, b)).1 = a (Γ.rot (Γ.rot (k, b))).1 := fun b => by
    have h1 := ha (Γ.rot (k, b))
    have h2 := ha (Γ.rot (Γ.rot (k, b)))
    simp only [Γ.rot_rot_rot, hk] at h1 h2
    omega
  simp only [shear, key false, key true, sub_self]

omit [Fintype E] in
/-- A word keeps the coordinates at the edges outside it. -/
theorem tropAChart_apply_of_notMem (a : E → ℤ) {e : E} (w : List E) (he : e ∉ w) :
    tropAChart Γ a w e = a e := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons k w ih =>
    rw [List.mem_cons, not_or] at he
    exact (ih (Γ := Γ.flip k) (tropAFlip Γ k a) he.2).trans (tropAFlip_of_ne Γ k a e he.1)

omit [Fintype E] in
/-- Coordinates without negative corners have none in every chart. -/
theorem hasNonnegCorners_tropAChart (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {a : E → ℤ},
    HasNonnegCorners Γ a → HasNonnegCorners (flips Γ w) (tropAChart Γ a w) := by
  induction w with
  | nil => exact fun h => h
  | cons k w ih =>
    intro Γ a h
    refine ih (Γ := Γ.flip k) ?_
    by_cases hk : Γ.IsLoop k
    · rwa [flip_of_isLoop Γ k hk, tropAFlip_of_isLoop Γ k hk]
    · exact h.flip hk

/-- A point is compatible with itself. -/
theorem compatible_self (Γ : TrivalentRibbonGraph E) (a : E → ℤ) : Compatible Γ a a :=
  ⟨fun _ hs _ hn => (segmentSum_self_pos Γ hs hn).le,
    fun _ hs _ hn => (segmentSum_self_pos Γ hs hn).le, pairing_shear_self Γ a⟩

/-- **Stable charts from decompositions into points with one leg.** -/
theorem hasStableCharts_of_forall_decomposition
    (h : ∀ a : E → ℤ, HasNonnegCorners Γ a → ∃ (N n : ℕ) (g : Fin n → E → ℤ), 0 < N ∧
      (N : ℤ) • shear Γ a = ∑ i, shear Γ (g i) ∧ (∀ i j, Compatible Γ (g i) (g j)) ∧
      ∀ i, ∃ (W : List E) (u : E × Bool) (M : ℤ), (∀ e ∈ W, a e ≠ 0) ∧
        OneLeg (flips Γ W) (tropAChart Γ (g i) W) u M) :
    HasStableCharts Γ := by
  intro a hcorn V
  obtain ⟨N, n, g, hN, ha, hg, hleg⟩ := h a hcorn
  have hU : ∀ i, ∀ w : List E, (∀ e ∈ w, a e ≠ 0) → ∀ e,
      shear (flips Γ w) (tropAChart Γ (g i) w) e ≠ 0 → a e ≠ 0 := fun i w hw e hne he => by
    apply hne
    have hzero : shear (flips Γ w) (tropAChart Γ a w) e = 0 := by
      refine shear_eq_zero_of_apply_eq_zero (hasNonnegCorners_tropAChart w hcorn) ?_
      rw [tropAChart_apply_of_notMem a w fun hew => hw e hew he, he]
    have h1 : tropXChart Γ ((N : ℤ) • shear Γ a) w =
        (N : ℤ) • shear (flips Γ w) (tropAChart Γ a w) := by
      simpa using tropXChart_sum (c := fun _ : Unit => (N : ℤ)) (fun _ => Int.natCast_nonneg N) w
        (g := fun _ => a) fun _ _ => compatible_self Γ a
    rw [ha, show ∑ j, shear Γ (g j) = ∑ j, (1 : ℤ) • shear Γ (g j) from by simp,
      tropXChart_sum (fun _ => zero_le_one) w hg] at h1
    have h2 := congrFun h1 e
    simp only [one_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzero, mul_zero] at h2
    by_contra hi
    have hpos : 0 < shear (flips Γ w) (tropAChart Γ (g i) w) e *
        ∑ j, shear (flips Γ w) (tropAChart Γ (g j) w) e := by
      rw [Finset.mul_sum]
      refine Finset.sum_pos' (fun j _ => ((hg i j).chart w).mul_nonneg e)
        ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
    rw [h2, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨w, hw, hgr, hwa, hv⟩ :=
    exists_stable_of_decomposition Γ a g hN ha hg {e | a e ≠ 0} hleg hU V
  refine ⟨w, hw, fun v hvV => ?_⟩
  rw [hgr, hwa]
  exact hv v hvV

end ConjectureProofs.FGDuality.StableChart
