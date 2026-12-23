/-
Moving the parallel subdiscs of the model onto given discs of the unit disc.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.PointMoves
import Canon.Lemmas.DiscEmbedding.HandleModel.RamifiedHandle
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Planar moves of parallel subdiscs

Finitely many disjoint round discs inside the unit disc are carried onto any others by a
homeomorphism of the plane which fixes the outside of the unit disc and is affine on each: shrink
each radially, move the centres by translations, expand radially.

## Main results

* `DiscEmbedding.eventually_exists_radialExpansion`: thin discs expand to given ones.
* `DiscEmbedding.exists_homeomorph_parallelDisc`: the parallel subdiscs go onto given discs.
-/

open Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace DiscEmbedding

/-- A round disc expands radially inside a concentric one, the outside staying fixed. -/
theorem exists_radialExpansion_single (p : ℂ) {s a R : ℝ} (hs : 0 < s) (hsR : s < R) (ha : 0 < a)
    (haR : a < R) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ x, R ≤ ‖x - p‖ → e x = x) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → e (p + s • w) = p + a • w := by
  have h0 : ∀ {ρ r : ℝ}, 0 < ρ → Jordan.radialProfile ρ r R 0 = 0 := fun hρ => by
    rw [Jordan.radialProfile_of_le hρ.le, mul_zero]
  refine ⟨Schoenflies.radialHomeo p (Jordan.radialProfile s a R) (Jordan.radialProfile a s R)
    (Jordan.continuous_radialProfile hs hsR) (Jordan.continuous_radialProfile ha haR) (h0 hs)
    (h0 ha) (fun _ => Jordan.radialProfile_nonneg hs hsR ha haR)
    (fun _ => Jordan.radialProfile_nonneg ha haR hs hsR)
    (fun t _ => Jordan.radialProfile_radialProfile hs hsR ha haR t)
    (fun t _ => Jordan.radialProfile_radialProfile ha haR hs hsR t),
    fun x hx => Schoenflies.radialFun_eq_self (Jordan.radialProfile_of_ge hsR hx), fun w hw => ?_⟩
  show Schoenflies.radialFun p (Jordan.radialProfile s a R) (p + s • w) = _
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [Schoenflies.radialFun]
  have hn : ‖p + s • w - p‖ = s * ‖w‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
  rw [Schoenflies.radialFun, hn,
    Jordan.radialProfile_of_le (mul_le_of_le_one_right hs.le hw), add_sub_cancel_left, smul_smul,
    mul_div_assoc, div_self (mul_ne_zero hs.ne' (norm_ne_zero_iff.2 hw0)), mul_one,
    div_mul_cancel₀ _ hs.ne']

/-- Closed discs inside the open unit disc leave room. -/
theorem norm_add_lt_one_of_closedBall_subset {p : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : closedBall p a ⊆ ball 0 1) : ‖p‖ + a < 1 := by
  obtain ⟨u, hu, hpu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ p = (‖p‖ : ℂ) * u := by
    rcases eq_or_ne p 0 with rfl | hp
    · exact ⟨1, norm_one, by simp⟩
    · refine ⟨p / ‖p‖, by simp [hp], ?_⟩
      rw [mul_div_cancel₀ _ (by simpa using hp)]
  have hm := mem_ball_zero_iff.1 (h (show p + (a : ℂ) * u ∈ closedBall p a by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ha]))
  rwa [hpu, ← add_mul, norm_mul, hu, mul_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) ha)] at hm

variable {κ : Type*} [Finite κ] {p : κ → ℂ} {a : κ → ℝ}

/-- Thin discs about given centres expand onto given disjoint discs inside the unit disc. -/
theorem eventually_exists_radialExpansion (ha : ∀ j, 0 < a j)
    (hsep : Pairwise fun i j => Disjoint (closedBall (p i) (a i)) (closedBall (p j) (a j)))
    (hin : ∀ j, closedBall (p j) (a j) ⊆ ball 0 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ e : ℂ ≃ₜ ℂ, (∀ x, 1 ≤ ‖x‖ → e x = x) ∧
      ∀ j, ∀ w : ℂ, ‖w‖ ≤ 1 → e (p j + s • w) = p j + a j • w := by
  classical
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ (∀ j, ‖p j‖ + (a j + η) < 1) ∧
      ∀ i j, i ≠ j → a i + η + (a j + η) < ‖p i - p j‖ := by
    refine eventually_mem_nhdsWithin.and (Eventually.and (eventually_all.2 fun j => ?_)
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    · exact ((continuous_const.add (continuous_const.add continuous_id)).tendsto' (0 : ℝ) _
        (by simp)).eventually_lt_const
          (norm_add_lt_one_of_closedBall_subset (ha j).le (hin j)) |>.filter_mono
            nhdsWithin_le_nhds
    · by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · have h := (disjoint_closedBall_closedBall_iff (ha i).le (ha j).le).1 (hsep hij)
        rw [dist_eq_norm] at h
        exact (((continuous_const.add continuous_id).add (continuous_const.add continuous_id)).tendsto'
          (0 : ℝ) _ (by simp)).eventually_lt_const h |>.filter_mono nhdsWithin_le_nhds
            |>.mono fun _ h' _ => h'
  obtain ⟨η, hη, hηin, hηsep⟩ := h1.exists
  have hfar : ∀ i j, i ≠ j → ∀ x, ‖x - p i‖ < a i + η → a j + η ≤ ‖x - p j‖ := fun i j hij x hx => by
    linarith [hηsep i j hij, norm_sub_le_norm_sub_add_norm_sub (p i) x (p j),
      norm_sub_rev (p i) x]
  have hs' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, s < a j :=
    eventually_all.2 fun j => (eventually_lt_nhds (ha j)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs', self_mem_nhdsWithin] with s hsa (hs : 0 < s)
  have key : ∀ T : Finset κ, ∃ e : ℂ ≃ₜ ℂ, (∀ x, (∀ j ∈ T, a j + η ≤ ‖x - p j‖) → e x = x) ∧
      ∀ j ∈ T, ∀ w : ℂ, ‖w‖ ≤ 1 → e (p j + s • w) = p j + a j • w := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl ℂ, fun x _ => rfl, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨e, he, he'⟩ := ih
      obtain ⟨S, hS, hS'⟩ := exists_radialExpansion_single (p i) hs
        (show s < a i + η by linarith [hsa i]) (ha i) (lt_add_of_pos_right _ hη)
      refine ⟨e.trans S, fun x hx => ?_, fun j hj w hw => ?_⟩
      · show S (e x) = x
        rw [he x fun j hj => hx j (Finset.mem_insert_of_mem hj),
          hS x (hx i (Finset.mem_insert_self i T))]
      · show S (e (p j + s • w)) = _
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [he _ fun k hk => hfar j k (fun h => hi (h ▸ hk)) _ ?_, hS' w hw]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
          nlinarith [norm_nonneg w, hsa j]
        · rw [he' j hj w hw, hS _ (hfar j i (fun h => hi (h ▸ hj)) _ ?_)]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ha j).le]
          nlinarith [norm_nonneg w, ha j]
  have := Fintype.ofFinite κ
  obtain ⟨e, he, he'⟩ := key Finset.univ
  refine ⟨e, fun x hx => he x fun j _ => ?_, fun j => he' j (Finset.mem_univ j)⟩
  linarith [hηin j, norm_le_norm_add_norm_sub' x (p j)]

/-- **The parallel subdiscs go onto given discs.** -/
theorem exists_homeomorph_parallelDisc {n : ℕ} {p : Fin n → ℂ} {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j)
    (hsep : Pairwise fun i j => Disjoint (closedBall (p i) (a i)) (closedBall (p j) (a j)))
    (hin : ∀ j, closedBall (p j) (a j) ⊆ ball 0 1) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ x, 1 ≤ ‖x‖ → h x = x) ∧
      ∀ j, ∀ w : ℂ, ‖w‖ ≤ 1 → h (StageHandle.parallelDisc n j ((3 / 2 : ℝ) • w)) = p j + a j • w := by
  set c : Fin n → ℂ := fun j => (((2 * (j : ℝ) + 1) / n - 1 : ℝ) : ℂ)
  have hpar : ∀ j (w : ℂ), StageHandle.parallelDisc n j ((3 / 2 : ℝ) • w) =
      c j + ((3 / (4 * n) : ℝ)) • w := fun j w => by
    simp only [StageHandle.parallelDisc, c, Complex.real_smul]
    push_cast
    ring
  -- the closed parallel discs are disjoint and inside
  have hrad : ∀ j : Fin n, (0 : ℝ) < 3 / (4 * n) := fun j => by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j)
    positivity
  have hdist : ∀ i j : Fin n, i ≠ j → (2 : ℝ) / n ≤ ‖c i - c j‖ := fun i j hij => by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show (i : ℕ) + 1 ≤ j from h)
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
        rw [abs_of_pos (by linarith)]; linarith
    rw [show c i - c j = (((2 / n) * ((i : ℝ) - j) : ℝ) : ℂ) by simp only [c]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos two_pos hn)]
    exact le_mul_of_one_le_right (by positivity) h1
  have hcin : ∀ j : Fin n, ‖c j‖ + 3 / (4 * n) < 1 := fun j => by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j)
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have h34 : (3 : ℝ) / (4 * n) < 1 / n := by
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith
    have habs : |(2 * (j : ℝ) + 1) / n - 1| ≤ 1 - 1 / n := by
      rw [abs_le]
      constructor
      · have : 0 ≤ 2 * (j : ℝ) / n := by positivity
        rw [add_div]
        linarith
      · have : (2 * (j : ℝ) + 2) / n ≤ 2 := by rw [div_le_iff₀ hn]; linarith
        rw [add_div] at this ⊢
        linarith [show (2 : ℝ) / n = 1 / n + 1 / n by ring]
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hcsep : Pairwise fun i j =>
      Disjoint (closedBall (c i) (3 / (4 * n) : ℝ)) (closedBall (c j) (3 / (4 * n) : ℝ)) := by
    intro i j hij
    refine (disjoint_closedBall_closedBall_iff (hrad i).le (hrad j).le).2 ?_
    rw [dist_eq_norm]
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
    refine lt_of_lt_of_le ?_ (hdist i j hij)
    rw [← add_div, div_lt_div_iff₀ (by positivity) hn]
    linarith
  have hcball : ∀ j : Fin n, closedBall (c j) (3 / (4 * n) : ℝ) ⊆ ball 0 1 := fun j x hx => by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith [norm_le_norm_add_norm_sub' x (c j), hcin j]
  -- the centres move by translations
  have hinj : ∀ {q : Fin n → ℂ} {r : Fin n → ℝ}, (∀ j, 0 < r j) →
      (Pairwise fun i j => Disjoint (closedBall (q i) (r i)) (closedBall (q j) (r j))) →
        Function.Injective q := fun {q r} hr hd i j he => by
    by_contra hne
    exact disjoint_left.1 (hd hne) (mem_closedBall_self (hr i).le)
      (he ▸ mem_closedBall_self (hr j).le)
  obtain ⟨φ, ψ, hφ, hψ, hψφ, hφψ, hfix, htr⟩ := exists_translating_moves (hinj hrad hcsep)
    (hinj ha hsep) one_pos (fun j => by linarith [hcin j, hrad j])
    (fun j => by linarith [norm_add_lt_one_of_closedBall_subset (ha j).le (hin j), ha j])
  let Φ : ℂ ≃ₜ ℂ :=
    { toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ
      continuous_toFun := hφ.continuous, continuous_invFun := hψ.continuous }
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, ∀ w : ℂ, ‖w‖ ≤ 1 → φ (c j + s • w) = p j + s • w := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (htr j)
    filter_upwards [(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hsε (hs : 0 < s) w hw
    refine hball ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_right hs.le hw).trans_lt hsε
  obtain ⟨s, ⟨⟨E₁, hE₁, hE₁'⟩, ⟨E₂, hE₂, hE₂'⟩⟩, hs⟩ :=
    (((eventually_exists_radialExpansion hrad hcsep hcball).and
      (eventually_exists_radialExpansion ha hsep hin)).and hsmall).exists
  refine ⟨(E₁.symm.trans Φ).trans E₂, fun x hx => ?_, fun j w hw => ?_⟩
  · show E₂ (φ (E₁.symm x)) = x
    rw [show E₁.symm x = x by rw [Homeomorph.symm_apply_eq]; exact (hE₁ x hx).symm, hfix x hx,
      hE₂ x hx]
  · show E₂ (φ (E₁.symm _)) = _
    rw [hpar, ← hE₁' j w hw, Homeomorph.symm_apply_apply, hs j w hw, hE₂' j w hw]

end DiscEmbedding
