/-
Shells of cubes.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CubeMoves

/-!
# The shell between two cubes

The shell between the cube of radius `ε` and the unit cube is a product of the cube sphere with an
interval, by a piecewise-affine map.  So it can be turned inside out, and with a cell over the
outer sphere it is a cell with the inner sphere as boundary.

## Main results

* `Canon.Ends.exists_shell_chart`: the product structure.
* `Canon.Ends.exists_cell_cap_shell`: a cell over the outer sphere with the shell.
-/

noncomputable section

open Set Metric

namespace Canon.Ends

variable {m : ℕ} {ε : ℝ}

/-- The points of the cube outside the open cube of radius `ε`. -/
def cubeShell (m : ℕ) (ε : ℝ) : Set (Fin (m + 1) → ℝ) :=
  {x | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- The shell lies in the cube. -/
theorem cubeShell_subset : cubeShell m ε ⊆ plBall (m + 1) := fun x hx ↦ by
  rw [plBall_eq_closedBall, mem_closedBall_zero_iff]
  exact hx.2

/-- The shell is compact. -/
theorem isCompact_cubeShell : IsCompact (cubeShell m ε) :=
  (isCompact_closedBall (0 : Fin (m + 1) → ℝ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun _ hx ↦ mem_closedBall_zero_iff.2 hx.2

/-- The shell is the product of the sphere with an interval, the inner sphere at height zero. -/
theorem exists_shell_chart (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (σ : (Fin (m + 1) → ℝ) × ℝ → Fin (m + 1) → ℝ)
      (τ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) × ℝ),
      IsPiecewiseAffineBijOn σ (plSphere m ×ˢ Icc 0 (1 - ε)) (cubeShell m ε) ∧
      IsPiecewiseAffineBijOn τ (cubeShell m ε) (plSphere m ×ˢ Icc 0 (1 - ε)) ∧
      InvOn τ σ (plSphere m ×ˢ Icc 0 (1 - ε)) (cubeShell m ε) ∧
      (∀ y ∈ plSphere m, σ (y, 0) = ε • y) ∧
      ∀ p ∈ plSphere m ×ˢ Icc 0 (1 - ε), ‖σ p‖ = ε + p.2 := by
  let cl : ℝ → ℝ → ℝ := fun u a ↦ max (-u) (min u a)
  let σ : (Fin (m + 1) → ℝ) × ℝ → Fin (m + 1) → ℝ := fun p i ↦ ε * p.1 i + cl p.2 (p.1 i)
  let τ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) × ℝ := fun x ↦
    (fun i ↦ (x i - cl (‖x‖ - ε) (x i / (1 + ε))) / ε, ‖x‖ - ε)
  have hε' : 0 < 1 + ε := by linarith
  -- one coordinate
  have hfwd : ∀ a u : ℝ, 0 ≤ u → |a| ≤ 1 → |ε * a + cl u a| ≤ ε + u ∧
      cl u ((ε * a + cl u a) / (1 + ε)) = cl u a ∧
      (|a| = 1 → u ≤ 1 → |ε * a + cl u a| = ε + u) := fun a u hu ha ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 ha
    rcases le_total a (-u) with h | h <;> [skip; rcases le_total u a with h' | h']
    · have hcl : cl u a = -u := by simp only [cl]; rw [min_eq_right (by linarith), max_eq_left h]
      have he : 0 ≤ -(ε * a) := by nlinarith
      rw [hcl]
      refine ⟨abs_le.2 ⟨by nlinarith, by linarith⟩, ?_, fun h1' _ ↦ ?_⟩
      · have : (ε * a + -u) / (1 + ε) ≤ -u := by rw [div_le_iff₀ hε']; nlinarith
        simp only [cl]; rw [min_eq_right (by linarith), max_eq_left this]
      · rw [abs_of_nonpos (show a ≤ 0 by linarith)] at h1'
        rw [abs_of_nonpos (show ε * a + -u ≤ 0 by linarith)]
        nlinarith
    · have hcl : cl u a = u := by simp only [cl]; rw [min_eq_left h', max_eq_right (by linarith)]
      have he : 0 ≤ ε * a := by nlinarith
      rw [hcl]
      refine ⟨abs_le.2 ⟨by linarith, by nlinarith⟩, ?_, fun h1' _ ↦ ?_⟩
      · have : u ≤ (ε * a + u) / (1 + ε) := by rw [le_div_iff₀ hε']; nlinarith
        simp only [cl]; rw [min_eq_left this, max_eq_right (by linarith)]
      · rw [abs_of_nonneg (show 0 ≤ a by linarith)] at h1'
        rw [abs_of_nonneg (show 0 ≤ ε * a + u by linarith)]
        nlinarith
    · have hcl : cl u a = a := by simp only [cl]; rw [min_eq_right h', max_eq_right h]
      rw [hcl]
      refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_, fun h1' hu1 ↦ ?_⟩
      · rw [show (ε * a + a) / (1 + ε) = a by field_simp; ring]
        exact hcl
      · have hu' : u = 1 := le_antisymm hu1 (h1' ▸ abs_le.2 ⟨h, h'⟩)
        rw [show ε * a + a = (ε + 1) * a by ring, abs_mul, h1', hu', mul_one,
          abs_of_pos (by linarith)]
  have hbwd : ∀ x u : ℝ, 0 ≤ u → u < 1 → |x| ≤ ε + u →
      |(x - cl u (x / (1 + ε))) / ε| ≤ 1 ∧
      cl u ((x - cl u (x / (1 + ε))) / ε) = cl u (x / (1 + ε)) ∧
      (|x| = ε + u → |(x - cl u (x / (1 + ε))) / ε| = 1) := fun x u hu hu1 hx ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rcases le_total (x / (1 + ε)) (-u) with h | h <;>
      [skip; rcases le_total u (x / (1 + ε)) with h' | h']
    · rw [show cl u (x / (1 + ε)) = -u by simp only [cl]; rw [min_eq_right (by linarith),
        max_eq_left h]]
      rw [div_le_iff₀ hε'] at h
      have h3 : (x - -u) / ε ≤ -u := by rw [div_le_iff₀ hε]; nlinarith
      refine ⟨abs_le.2 ⟨by rw [le_div_iff₀ hε]; linarith, by linarith⟩, ?_, fun he ↦ ?_⟩
      · simp only [cl]; rw [min_eq_right (by linarith), max_eq_left h3]
      · rw [abs_of_nonpos (by nlinarith)] at he
        rw [abs_of_nonpos (by linarith), neg_eq_iff_eq_neg, div_eq_iff hε.ne']
        linarith
    · rw [show cl u (x / (1 + ε)) = u by simp only [cl]; rw [min_eq_left h',
        max_eq_right (by linarith)]]
      rw [le_div_iff₀ hε'] at h'
      have h3 : u ≤ (x - u) / ε := by rw [le_div_iff₀ hε]; nlinarith
      refine ⟨abs_le.2 ⟨by linarith, by rw [div_le_iff₀ hε]; linarith⟩, ?_, fun he ↦ ?_⟩
      · simp only [cl]; rw [min_eq_left h3, max_eq_right (by linarith)]
      · rw [abs_of_nonneg (by nlinarith)] at he
        rw [abs_of_nonneg (by linarith), div_eq_iff hε.ne']
        linarith
    · rw [show cl u (x / (1 + ε)) = x / (1 + ε) by simp only [cl]; rw [min_eq_right h',
        max_eq_right h]]
      rw [show (x - x / (1 + ε)) / ε = x / (1 + ε) by field_simp; ring]
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, fun he ↦ ?_⟩
      · simp only [cl]; rw [min_eq_right h', max_eq_right h]
      · have hle : |x / (1 + ε)| ≤ u := abs_le.2 ⟨h, h'⟩
        rw [abs_div, abs_of_pos hε', he, div_le_iff₀ hε'] at hle
        nlinarith
  have hy1 : ∀ {y : Fin (m + 1) → ℝ}, y ∈ plSphere m → ∀ i, |y i| ≤ 1 := fun hy ↦ hy.1
  have hnorm : ∀ p ∈ plSphere m ×ˢ Icc 0 (1 - ε), ‖σ p‖ = ε + p.2 := by
    rintro ⟨y, u⟩ ⟨hy, hu0, hu1⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦
      (hfwd _ _ hu0 (hy1 hy i)).1) ?_
    obtain ⟨i, hi⟩ := hy.2
    rw [← (hfwd _ _ hu0 (hy1 hy i)).2.2 hi (by linarith)]
    exact norm_le_pi_norm (σ (y, u)) i
  have hσm : MapsTo σ (plSphere m ×ˢ Icc 0 (1 - ε)) (cubeShell m ε) := fun p hp ↦ by
    rw [cubeShell, mem_ofPred_eq, hnorm p hp]
    constructor <;> linarith [hp.2.1, hp.2.2]
  have hτm : MapsTo τ (cubeShell m ε) (plSphere m ×ˢ Icc 0 (1 - ε)) := fun x hx ↦ by
    have hx' : ∀ i, |x i| ≤ ε + (‖x‖ - ε) := fun i ↦ by
      rw [add_sub_cancel, ← Real.norm_eq_abs]; exact norm_le_pi_norm x i
    refine ⟨⟨fun i ↦ (hbwd _ _ (by linarith [hx.1]) (by linarith [hx.2]) (hx' i)).1, ?_⟩,
      by show 0 ≤ ‖x‖ - ε; linarith [hx.1], by show ‖x‖ - ε ≤ 1 - ε; linarith [hx.2]⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |x i|) Finset.univ_nonempty
    refine ⟨i, (hbwd _ _ (by linarith [hx.1]) (by linarith [hx.2]) (hx' i)).2.2 ?_⟩
    refine le_antisymm (hx' i) ?_
    rw [add_sub_cancel]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j ↦ hi j (Finset.mem_univ j)
  have hleft : LeftInvOn τ σ (plSphere m ×ˢ Icc 0 (1 - ε)) := fun p hp ↦ by
    have hn := hnorm p hp
    refine Prod.ext (funext fun i ↦ ?_) (by show ‖σ p‖ - ε = p.2; rw [hn]; ring)
    show (σ p i - cl (‖σ p‖ - ε) (σ p i / (1 + ε))) / ε = p.1 i
    rw [hn, add_sub_cancel_left]
    simp only [σ]
    rw [(hfwd _ _ hp.2.1 (hy1 hp.1 i)).2.1]
    field_simp
    ring
  have hright : LeftInvOn σ τ (cubeShell m ε) := fun x hx ↦ funext fun i ↦ by
    show ε * ((x i - cl (‖x‖ - ε) (x i / (1 + ε))) / ε) +
      cl (‖x‖ - ε) ((x i - cl (‖x‖ - ε) (x i / (1 + ε))) / ε) = x i
    rw [(hbwd _ _ (by linarith [hx.1]) (by linarith [hx.2])
      (by rw [add_sub_cancel, ← Real.norm_eq_abs]; exact norm_le_pi_norm x i)).2.1]
    field_simp
    ring
  have hclamp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V} {f g : V → ℝ},
      IsPiecewiseAffineOn f s → IsPiecewiseAffineOn g s →
      IsPiecewiseAffineOn (fun x ↦ cl (f x) (g x)) s := fun {V} _ _ {s f g} hf hg ↦
    ((isPiecewiseAffineOn_affine_comp (-ContinuousAffineMap.id ℝ ℝ) hf).congr
      fun x _ ↦ by simp).max (hf.min hg)
  let pr : Fin (m + 1) → (Fin (m + 1) → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) i
  have hσp : IsPiecewiseAffineOn σ (plSphere m ×ˢ Icc 0 (1 - ε)) :=
    isPiecewiseAffineOn_pi fun i ↦ by
      have ha := isPiecewiseAffineOn_continuousAffineMap
        ((pr i).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ)).toContinuousAffineMap
        (plSphere m ×ˢ Icc 0 (1 - ε))
      have hu := isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap
        (plSphere m ×ˢ Icc 0 (1 - ε))
      exact (isPiecewiseAffineOn_affine_comp (ε • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap (ha.prodMk (hclamp hu ha))).congr
          fun p _ ↦ by simp [σ, pr]
  have hn : IsPiecewiseAffineOn (fun x : Fin (m + 1) → ℝ ↦ ‖x‖ - ε) (cubeShell m ε) :=
    (isPiecewiseAffineOn_affine_comp (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ ε)
      (isPiecewiseAffineOn_norm _)).congr fun x _ ↦ by simp
  have hτp : IsPiecewiseAffineOn τ (cubeShell m ε) :=
    (isPiecewiseAffineOn_pi fun i ↦ by
      have ha := isPiecewiseAffineOn_continuousAffineMap (pr i).toContinuousAffineMap
        (cubeShell m ε)
      have hb := isPiecewiseAffineOn_continuousAffineMap
        ((1 + ε)⁻¹ • pr i).toContinuousAffineMap (cubeShell m ε)
      exact (isPiecewiseAffineOn_affine_comp (ε⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ -
        ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap
          (ha.prodMk (hclamp hn hb))).congr fun x _ ↦ by
            simp [pr, div_eq_inv_mul]).prodMk hn
  refine ⟨σ, τ, ⟨hσp, hσm, hleft.injOn, fun x hx ↦ ⟨τ x, hτm hx, hright hx⟩⟩,
    ⟨hτp, hτm, hright.injOn, fun p hp ↦ ⟨σ p, hσm hp, hleft hp⟩⟩, ⟨hleft, hright⟩,
    fun y hy ↦ funext fun i ↦ ?_, hnorm⟩
  simp [σ, cl]

/-- A cell over the outer sphere of a shell makes with it a cell with the inner sphere as
boundary. -/
theorem exists_cell_cap_shell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {W : Set F} {i : (Fin (m + 1) → ℝ) →ᴬ[ℝ] F}
    (hW : IsPLCell m W (i '' plSphere m)) (hi : InjOn i (plBall (m + 1)))
    (hmeet : W ∩ i '' plBall (m + 1) ⊆ i '' plSphere m) (hε : 0 < ε) (hε1 : ε < 1) :
    IsPLCell m (W ∪ i '' cubeShell m ε) (i '' sphere 0 ε) := by
  obtain ⟨σ, τ, hσ, hτ, hinv, hσ0, hnorm⟩ := exists_shell_chart (m := m) hε hε1
  have hb : (0 : ℝ) ≤ 1 - ε := by linarith
  have hsh : ∀ y ∈ plSphere m, y ∈ cubeShell m ε := fun y hy ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hy
    rw [cubeShell, mem_ofPred_eq, hy]
    exact ⟨hε1.le, le_rfl⟩
  have hlift : IsPiecewiseAffineBijOn (fun y : Fin (m + 1) → ℝ ↦ (y, 1 - ε)) (plSphere m)
      (plSphere m ×ˢ {1 - ε}) := by
    refine ⟨(isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousAffineMap.id ℝ (Fin (m + 1) → ℝ)).prod
        (ContinuousAffineMap.const ℝ (Fin (m + 1) → ℝ) (1 - ε))) _).congr fun y _ ↦ rfl,
      fun y hy ↦ ⟨hy, rfl⟩, fun y _ z _ h ↦ congrArg Prod.fst h, ?_⟩
    rintro ⟨y, u⟩ ⟨hy, hu : u = 1 - ε⟩
    exact ⟨y, hy, by rw [hu]⟩
  have hout : IsPiecewiseAffineBijOn σ (plSphere m ×ˢ {1 - ε}) (plSphere m) := by
    have hsub : plSphere m ×ˢ {1 - ε} ⊆ plSphere m ×ˢ Icc 0 (1 - ε) :=
      prod_mono subset_rfl (singleton_subset_iff.2 ⟨hb, le_rfl⟩)
    refine ⟨hσ.isPiecewiseAffineOn.mono hsub, fun p hp ↦ ?_, hσ.bijOn.injOn.mono hsub,
      fun y hy ↦ ⟨τ y, ⟨(hτ.bijOn.mapsTo (hsh y hy)).1, ?_⟩, hinv.2 (hsh y hy)⟩⟩
    · rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, hnorm p (hsub hp), hp.2]
      ring
    · have := hnorm _ (hτ.bijOn.mapsTo (hsh y hy))
      rw [hinv.2 (hsh y hy)] at this
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hy
      show (τ y).2 = 1 - ε
      linarith
  have hφ : IsPiecewiseAffineBijOn (i ∘ σ ∘ fun y ↦ (y, 1 - ε)) (plSphere m) (i '' plSphere m) :=
    (IsPiecewiseAffineBijOn.of_affine i ((hi.mono (plSphere_subset_plBall m)).bijOn_image)).comp
      (hout.comp hlift)
  have hcube : IsPLCell m (plBall (m + 1)) (plSphere m) :=
    ⟨ContinuousAffineMap.id ℝ _, .of_affine _ (bijOn_id _), image_id _⟩
  obtain ⟨j, hj, hjR⟩ := hW
  obtain ⟨h0, h0'⟩ := zero_mem_plBall_sdiff m
  have hj0 : j 0 ∉ i '' plSphere m := fun h ↦ by
    obtain ⟨z, hz, he⟩ := hjR.ge h
    exact h0' (hj.bijOn.injOn (plSphere_subset_plBall m hz) h0 he ▸ hz)
  obtain ⟨g, hg, hgφ, -⟩ :=
    hcube.exists_extend ⟨j, hj, hjR⟩ hφ h0 h0' (hj.bijOn.mapsTo h0) hj0
  have hscale : IsPiecewiseAffineBijOn (fun x : Fin (m + 1) → ℝ ↦ ε⁻¹ • x) (closedBall 0 ε)
      (plBall (m + 1)) := by
    refine .of_affine (ε⁻¹ • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)).toContinuousAffineMap
      ⟨fun x hx ↦ ?_, fun x _ y _ h ↦ smul_right_injective _ (inv_ne_zero hε.ne') h,
        fun y hy ↦ ⟨ε • y, ?_, inv_smul_smul₀ hε.ne' y⟩⟩
    all_goals simp only [plBall_eq_closedBall, mem_closedBall_zero_iff] at *
    · show ‖ε⁻¹ • x‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_one₀ hε]
      exact hx
    · rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le hy
  have hrev : IsPiecewiseAffineBijOn
      (fun p : (Fin (m + 1) → ℝ) × ℝ ↦ (p.1, 1 - ε - p.2))
      (plSphere m ×ˢ Icc 0 (1 - ε)) (plSphere m ×ˢ Icc 0 (1 - ε)) := by
    refine ⟨(isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap.prod
        (ContinuousAffineMap.const ℝ _ (1 - ε) -
          (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap)) _).congr
      fun p _ ↦ by simp,
      fun p hp ↦ ⟨hp.1, by show 0 ≤ 1 - ε - p.2; linarith [hp.2.2],
        by show 1 - ε - p.2 ≤ 1 - ε; linarith [hp.2.1]⟩,
      fun p _ q _ h ↦ Prod.ext (congrArg Prod.fst h :) (sub_right_injective (congrArg Prod.snd h :)),
      fun p hp ↦ ⟨(p.1, 1 - ε - p.2), ⟨hp.1, by show 0 ≤ 1 - ε - p.2; linarith [hp.2.2],
        by show 1 - ε - p.2 ≤ 1 - ε; linarith [hp.2.1]⟩, ?_⟩⟩
    exact Prod.ext rfl (show 1 - ε - (1 - ε - p.2) = p.2 by ring)
  have hρ : IsPiecewiseAffineBijOn (i ∘ σ ∘ (fun p ↦ (p.1, 1 - ε - p.2)) ∘ τ) (cubeShell m ε)
      (i '' cubeShell m ε) :=
    (IsPiecewiseAffineBijOn.of_affine i ((hi.mono cubeShell_subset).bijOn_image)).comp
      (hσ.comp (hrev.comp hτ))
  have hsmall : ∀ {y : Fin (m + 1) → ℝ}, y ∈ plSphere m → ‖ε • y‖ = ε := fun {y} hy ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hy
    rw [norm_smul, hy, Real.norm_of_nonneg hε.le, mul_one]
  have hboth : closedBall (0 : Fin (m + 1) → ℝ) ε ∪ cubeShell m ε = plBall (m + 1) := by
    ext x
    simp only [mem_union, mem_closedBall_zero_iff, cubeShell, mem_ofPred_eq, plBall_eq_closedBall]
    constructor
    · rintro (h | h) <;> linarith [h]
    · exact fun h ↦ (le_total ‖x‖ ε).imp id fun h' ↦ ⟨h', h⟩
  obtain ⟨k, hk, -, hkρ⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_closedBall
    isCompact_cubeShell.isClosed (hg.comp hscale) hρ
    (by
      rintro x ⟨hx, hx', -⟩
      rw [mem_closedBall_zero_iff] at hx
      have hnx : ‖x‖ = ε := le_antisymm hx hx'
      have hy : ε⁻¹ • x ∈ plSphere m := by
        rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg hε.le, hnx, inv_mul_cancel₀ hε.ne']
      have hτx : τ x = (ε⁻¹ • x, 0) := by
        rw [← hinv.1 (show (ε⁻¹ • x, (0 : ℝ)) ∈ plSphere m ×ˢ Icc 0 (1 - ε) from
          ⟨hy, le_rfl, hb⟩), hσ0 _ hy, smul_inv_smul₀ hε.ne']
      simp only [Function.comp_apply, hgφ hy, hτx, sub_zero])
    (by
      rintro z ⟨hzW, hz⟩
      obtain ⟨y, hy, rfl⟩ := hmeet ⟨hzW, image_mono cubeShell_subset hz⟩
      obtain ⟨w, hw, hwy⟩ := hφ.bijOn.surjOn (mem_image_of_mem i hy)
      refine ⟨ε • w, ⟨mem_closedBall_zero_iff.2 (hsmall hw).le, (hsmall hw).ge,
        (hsmall hw).le.trans hε1.le⟩, ?_⟩
      rw [Function.comp_apply, inv_smul_smul₀ hε.ne', hgφ hw, hwy])
  rw [hboth] at hk
  refine ⟨k, hk, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hkρ (hsh y hy)]
    have hτy := hτ.bijOn.mapsTo (hsh y hy)
    have h2 : (τ y).2 = 1 - ε := by
      have := hnorm _ hτy
      rw [hinv.2 (hsh y hy)] at this
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hy
      linarith
    refine mem_image_of_mem i ?_
    show σ ((τ y).1, 1 - ε - (τ y).2) ∈ sphere 0 ε
    rw [h2, sub_self, hσ0 _ hτy.1, mem_sphere_zero_iff_norm]
    exact hsmall hτy.1
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    have hy : ε⁻¹ • x ∈ plSphere m := by
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, norm_smul, norm_inv,
        Real.norm_of_nonneg hε.le, hx, inv_mul_cancel₀ hε.ne']
    have hp : (ε⁻¹ • x, 1 - ε) ∈ plSphere m ×ˢ ({1 - ε} : Set ℝ) := ⟨hy, rfl⟩
    have hp' : (ε⁻¹ • x, 1 - ε) ∈ plSphere m ×ˢ Icc 0 (1 - ε) := ⟨hy, hb, le_rfl⟩
    have hs := hout.bijOn.mapsTo hp
    refine ⟨_, hs, ?_⟩
    rw [hkρ (hsh _ hs)]
    simp only [Function.comp_apply, hinv.1 hp', sub_self, hσ0 _ hy, smul_inv_smul₀ hε.ne']

end Canon.Ends
