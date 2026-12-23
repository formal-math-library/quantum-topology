/-
Full turns in small collars of the holes, and permutations of the holes, as elementary words.
-/
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Translating

/-!
# Elementary words

Full turns in small collars of the hole centres are isotopic, translating smaller discs, to powers
of the twists of the holes, and every permutation of the holes is that of a word in the half
twists of neighbours.

## Main results

* `BordismPresentation.GenusZero.exists_mem_closure_of_turns`: full turns are hole twists.
* `BordismPresentation.GenusZero.exists_mem_closure_perm`: every permutation occurs.
-/

open Set Metric Function unitInterval Homeomorph Surface

noncomputable section

namespace BordismPresentation.GenusZero

/-- Turns about one point with the same radii add their angles. -/
theorem turnHomeo_mul (a : ℂ) (θ φ r s : ℝ) :
    Planar.turnHomeo a θ r s * Planar.turnHomeo a φ r s = Planar.turnHomeo a (θ + φ) r s := by
  ext z
  show Planar.turn a θ r s (Planar.turn a φ r s z) = Planar.turn a (θ + φ) r s z
  have h := Planar.norm_turn_sub a φ r s z
  simp only [Planar.turn] at h ⊢
  rw [h, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The powers of the twist of a hole. -/
theorem holeTwist_zpow (k j : ℕ) (m : ℤ) :
    holeTwist k j ^ m = Planar.turnHomeo (holeCentre k j) (2 * Real.pi * m) (1 / 2) (3 / 5) := by
  induction m using Int.induction_on with
  | zero =>
    ext z
    simp [Planar.turnHomeo, Planar.turn]
  | succ m ih =>
    rw [zpow_add_one, ih, holeTwist, turnHomeo_mul]
    push_cast
    ring_nf
  | pred m ih =>
    rw [zpow_sub_one, ih, mul_inv_eq_iff_eq_mul, holeTwist, turnHomeo_mul]
    push_cast
    ring_nf

variable {k : ℕ} {δ : ℝ}

/-- A full turn in a small collar of a hole centre is a power of the twist of the hole. -/
theorem smallIsotopic_turn (hk : 2 ≤ k) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (j : Fin k) (m : ℤ) :
    SmallIsotopic (holePoint k) (nodeRadius k)
      (Planar.turnHomeo (holePoint k j) (2 * Real.pi * m) δ (2 * δ)) (holeTwist k j ^ m) := by
  refine ⟨δ, hδ, ?_⟩
  rw [holeTwist_zpow]
  let a : I → ℝ := fun u => (1 - (u : ℝ)) * δ + u * (1 / 2)
  let b : I → ℝ := fun u => (1 - (u : ℝ)) * (2 * δ) + u * (3 / 5)
  have hab : ∀ u, a u < b u ∧ δ ≤ a u ∧ b u ≤ 3 / 5 := fun u => by
    obtain ⟨h0, h1⟩ := u.2
    refine ⟨?_, ?_, ?_⟩ <;> simp only [a, b] <;> nlinarith
  have hcont : Continuous fun q : I × ℂ =>
      Planar.turn (holePoint k j) (2 * Real.pi * m) (a q.1) (b q.1) q.2 := by
    have hp : Continuous fun q : I × ℂ =>
        Planar.profile (a q.1) (b q.1) ‖q.2 - holePoint k j‖ := by
      unfold Planar.profile
      refine continuous_const.max (continuous_const.min (Continuous.div ?_ ?_ fun q =>
        (sub_pos.2 (hab q.1).1).ne')) <;> simp only [a, b] <;> fun_prop
    unfold Planar.turn
    fun_prop
  refine isotopicThrough_iff.2 ⟨⟨_, hcont⟩, fun z => ?_, fun z => ?_,
    fun u => ⟨Planar.turnHomeo (holePoint k j) (2 * Real.pi * m) (a u) (b u),
      ⟨fun z hz => ?_, 1, fun i w hw => ?_⟩, fun z => rfl⟩⟩
  · show Planar.turn _ _ (a 0) (b 0) z = Planar.turn _ _ δ (2 * δ) z
    simp [a, b]
  · show Planar.turn _ _ (a 1) (b 1) z = Planar.turn _ _ (1 / 2) (3 / 5) z
    simp [a, b, holePoint]
  · refine Planar.turn_of_ge (hab u).1 ?_
    have h1 := norm_holeCentre_le (k := k) j.2
    have h2 := norm_sub_norm_le z (holePoint k j)
    have h3 : ‖holePoint k j‖ = ‖holeCentre k j‖ := rfl
    linarith [(hab u).2.2, sub_le_nodeRadius hk]
  · rw [Equiv.Perm.one_apply]
    show Planar.turn _ _ _ _ _ = _
    rcases eq_or_ne i j with rfl | hij
    · rw [Planar.turn_of_le (hab u).1 (by rw [add_sub_cancel_left]; linarith [(hab u).2.1]),
        add_sub_cancel_left,
        show ((2 * Real.pi * m : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · refine Planar.turn_of_ge (hab u).1 ?_
      have h1 : 2 ≤ ‖holePoint k i - holePoint k j‖ :=
        two_le_norm_holeCentre_sub (Fin.val_ne_of_ne hij)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (holePoint k i) (holePoint k i + w)
        (holePoint k j)
      rw [sub_add_cancel_left, norm_neg] at h2
      linarith [(hab u).2.2]

/-- **Full turns are hole twists.**  A map which is a full turn, repeated any number of times, in
a small collar of each hole centre and the identity elsewhere is isotopic, translating small
discs, to a word in the twists of the holes. -/
theorem exists_mem_closure_of_turns (hk : 2 ≤ k) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (m : Fin k → ℤ)
    {T : ℂ ≃ₜ ℂ}
    (hT : ∀ i, ∀ z ∈ closedBall (holePoint k i) (1 / 4),
      T z = Planar.turn (holePoint k i) (2 * Real.pi * m i) δ (2 * δ) z)
    (hTo : ∀ z, (∀ i, z ∉ closedBall (holePoint k i) (1 / 4)) → T z = z) :
    ∃ w ∈ Subgroup.closure (elementaryHomeos k),
      SmallIsotopic (holePoint k) (nodeRadius k) T w := by
  classical
  suffices h : ∀ s : Finset (Fin k), ∃ w ∈ Subgroup.closure (elementaryHomeos k), ∃ f : ℂ ≃ₜ ℂ,
      (∀ i ∈ s, ∀ z ∈ closedBall (holePoint k i) (1 / 4), f z = T z) ∧
      (∀ z, (∀ i ∈ s, z ∉ closedBall (holePoint k i) (1 / 4)) → f z = z) ∧
      SmallIsotopic (holePoint k) (nodeRadius k) f w by
    obtain ⟨w, hw, f, hf, hfo, hi⟩ := h Finset.univ
    refine ⟨w, hw, ?_⟩
    rwa [show T = f from Homeomorph.ext fun z => ?_]
    by_cases hz : ∀ i, z ∉ closedBall (holePoint k i) (1 / 4)
    · rw [hfo z fun i _ => hz i, hTo z hz]
    · obtain ⟨i, hi⟩ := not_forall.1 hz
      exact (hf i (Finset.mem_univ i) z (not_not.1 hi)).symm
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem _, 1, by simp, fun _ _ => rfl, SmallIsotopic.refl one_pos (one_mem _)⟩
  | @insert j s hj ih =>
    obtain ⟨w, hw, f, hf, hfo, hi⟩ := ih
    have hdisj : ∀ {i l : Fin k}, i ≠ l → ∀ z ∈ closedBall (holePoint k i) (1 / 4),
        z ∉ closedBall (holePoint k l) (1 / 4) := fun {i l} hil z hz hz' => by
      rw [mem_closedBall_iff_norm] at hz hz'
      have h1 : 2 ≤ ‖holePoint k i - holePoint k l‖ :=
        two_le_norm_holeCentre_sub (Fin.val_ne_of_ne hil)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (holePoint k i) z (holePoint k l)
      rw [norm_sub_rev (holePoint k i) z] at h2
      linarith
    set t := Planar.turnHomeo (holePoint k j) (2 * Real.pi * m j) δ (2 * δ)
    have hto : ∀ z, z ∉ closedBall (holePoint k j) (1 / 4) → t z = z := fun z hz => by
      rw [mem_closedBall_iff_norm, not_le] at hz
      exact Planar.turn_of_ge (by linarith) (by linarith)
    have hel : holeTwist k j ∈ Subgroup.closure (elementaryHomeos k) :=
      Subgroup.subset_closure (Or.inr ⟨j, j.2, rfl⟩)
    refine ⟨holeTwist k j ^ m j * w, mul_mem (Subgroup.zpow_mem _ hel (m j)) hw, t * f,
      fun i his z hz => ?_, fun z hz => ?_, (smallIsotopic_turn hk hδ hδ8 j (m j)).mul hi⟩
    · rw [Homeomorph.mul_apply]
      rcases Finset.mem_insert.1 his with rfl | his
      · rw [hfo z fun l hl => hdisj (i := i) (l := l) (fun e => hj (e ▸ hl)) z hz]
        exact (hT i z hz).symm
      · rw [hf i his z hz, hT i z hz]
        refine hto _ (hdisj (i := i) (l := j) (fun e => hj (e ▸ his)) _ ?_)
        rw [mem_closedBall_iff_norm, Planar.norm_turn_sub]
        exact mem_closedBall_iff_norm.1 hz
    · rw [Homeomorph.mul_apply, hfo z fun i hi => hz i (Finset.mem_insert_of_mem hi),
        hto z (hz j (Finset.mem_insert_self j s))]

/-- Every permutation of the holes is that of a word in the half twists of neighbours. -/
theorem exists_mem_closure_perm (π : Equiv.Perm (Fin k)) :
    ∃ w ∈ Subgroup.closure (elementaryHomeos k), ∀ i, w (holePoint k i) = holePoint k (π i) := by
  have hπ : π ∈ Submonoid.closure (Set.range (Braid.BraidGroup.adjSwap k)) := by
    rw [Braid.BraidGroup.mclosure_range_adjSwap]
    trivial
  induction hπ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hi : (i : ℕ) + 1 < k := by omega
    refine ⟨adjacentTwist k i, Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩), fun j => ?_⟩
    rw [holePoint, adjacentTwist_apply_of_mem_hole (j := (j : ℕ)) (by simp),
      Braid.BraidGroup.adjSwap, Equiv.swap_apply_def]
    simp only [holePoint, Fin.ext_iff, apply_ite Fin.val, apply_ite (holeCentre k),
      holeCentre_succ]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2, holeCentre_succ]; ring
    · rfl
  | one => exact ⟨1, one_mem _, fun i => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv, hv'⟩ := hx
    obtain ⟨w, hw, hw'⟩ := hy
    exact ⟨v * w, mul_mem hv hw, fun i => by
      rw [Homeomorph.mul_apply, hw', hv', Equiv.Perm.mul_apply]⟩

end BordismPresentation.GenusZero
