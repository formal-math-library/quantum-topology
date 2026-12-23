/-
Nested circles of a punctured plane model as a chain of handleslides.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants

/-!
# Nested circles give handleslides

In a plane model of a surface cut along disjoint circles let the circle `γ j` be at the puncture
`0` and let other circles be at the punctures `12, 12 ^ 2, …, 12 ^ m`.  The image of the round
circle of radius `3 · 12 ^ m`, in place of `γ j`, is reached from the family by `m` smooth
handleslides, each over the circle at the next puncture, through the images of the circles in
between.  All of them avoid every set which misses the circles and the image of the disc of that
radius.

## Main results

* `FloerAnalysis.IsSmoothEnd.scale`: an end in scaled coordinates.
* `FloerAnalysis.isSmoothHandleslide_nestedFamily`: each step is a handleslide.
-/

open Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The images of a round circle, as a parametrised curve and as a set. -/
theorem range_comp_mul_circle {X : Type*} (f : ℂ → X) {r : ℝ} (hr : 0 < r) :
    range (fun u : Circle => f ((r : ℂ) * u)) = f '' sphere 0 r := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, by rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one], rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨Circle.exp (Complex.arg z), congrArg f ?_⟩
    rw [Circle.coe_exp, ← hz]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- The position of the `k`th puncture on the axis. -/
def axisPoint (k : ℕ) : ℂ :=
  if k = 0 then 0 else (12 : ℂ) ^ k

/-- The radius of the `k`th nested circle. -/
def nestedRadius (k : ℕ) : ℝ :=
  3 * 12 ^ k

theorem nestedRadius_pos (k : ℕ) : 0 < nestedRadius k := by
  unfold nestedRadius; positivity

theorem nestedRadius_mono : Monotone nestedRadius := fun k l h => by
  unfold nestedRadius
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) h
  linarith

theorem norm_axisPoint_succ (k : ℕ) : ‖axisPoint (k + 1)‖ = (12 : ℝ) ^ (k + 1) := by
  rw [axisPoint, if_neg k.succ_ne_zero, norm_pow, Complex.norm_ofNat]

/-- The punctures up to the `k`th lie deep inside the `k`th circle, the others far outside. -/
theorem norm_axisPoint_cases (l k : ℕ) :
    ‖axisPoint l‖ ≤ nestedRadius k / 3 ∨ 4 * nestedRadius k ≤ ‖axisPoint l‖ := by
  rcases l with _ | l
  · left
    rw [axisPoint, if_pos rfl, norm_zero]
    linarith [nestedRadius_pos k]
  rw [norm_axisPoint_succ]
  rcases le_or_gt (l + 1) k with h | h
  · left
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) h
    unfold nestedRadius; linarith
  · right
    have : (12 : ℝ) ^ (k + 1) ≤ 12 ^ (l + 1) := pow_le_pow_right₀ (by norm_num) h
    unfold nestedRadius; rw [pow_succ] at this; linarith

variable {X : Type*} [TopologicalSpace X]

/-- The family `γ` after `k` slides: the circle `γ j` is replaced by the image of the `k`th nested
circle. -/
def nestedFamily {n : ℕ} (f : ℂ → X) (γ : Fin n → Circle → X) (j : Fin n) (k : ℕ) :
    Fin n → Circle → X :=
  if k = 0 then γ else Function.update γ j fun u : Circle => f ((nestedRadius k : ℂ) * u)

omit [TopologicalSpace X] in
theorem nestedFamily_zero {n : ℕ} (f : ℂ → X) (γ : Fin n → Circle → X) (j : Fin n) :
    nestedFamily f γ j 0 = γ :=
  if_pos rfl

omit [TopologicalSpace X] in
theorem nestedFamily_of_ne {n : ℕ} (f : ℂ → X) (γ : Fin n → Circle → X) {j l : Fin n} (k : ℕ)
    (h : l ≠ j) : nestedFamily f γ j k l = γ l := by
  unfold nestedFamily
  split_ifs
  · rfl
  · exact Function.update_of_ne h _ _

omit [TopologicalSpace X] in
theorem range_nestedFamily_self {n : ℕ} (f : ℂ → X) (γ : Fin n → Circle → X) (j : Fin n) (k : ℕ) :
    range (nestedFamily f γ j (k + 1) j) = f '' sphere 0 (nestedRadius (k + 1)) := by
  rw [nestedFamily, if_neg k.succ_ne_zero, Function.update_self,
    range_comp_mul_circle f (nestedRadius_pos _)]

variable [ChartedSpace ℂ X]

/-- An end of a plane model is an end of the model in coordinates scaled by a factor at least one,
with the same circle. -/
theorem IsSmoothEnd.scale {f : ℂ → X} {w : ℂ} {s : ℝ} {A : ℂ → X} {ε : ℝ} (hs : 1 ≤ s)
    (h : IsSmoothEnd 𝓘(ℝ, ℂ) f ((s : ℂ) * w) 0 A ε) :
    ∃ B : ℂ → X, IsSmoothEnd 𝓘(ℝ, ℂ) (fun z => f ((s : ℂ) * z)) w 0 B (ε / s) ∧
      B '' sphere 0 1 = A '' sphere 0 1 := by
  set ρ : ℂ → ℂ := radialMap fun r => (1 + s * (r - 1)) / r with hρ
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hε : ε / s ≤ 1 := (div_le_one hs0).2 (h.le_one.trans hs)
  have hfix : ∀ ζ ∈ sphere (0 : ℂ) 1, ρ ζ = ζ := fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ
    simp [hρ, radialMap, hζ]
  have hmem : ∀ ζ ∈ unitAnnulus (ε / s), ζ ≠ 0 ∧ 0 < 1 + s * (‖ζ‖ - 1) ∧
      ρ ζ ∈ unitAnnulus ε ∧ ‖ρ ζ‖ = 1 + s * (‖ζ‖ - 1) := by
    intro ζ (hζ : |‖ζ‖ - 1| < ε / s)
    obtain ⟨h1, h2⟩ := abs_lt.1 hζ
    have hn0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have h3 := (lt_div_iff₀ hs0).1 h2
    have h4 : -ε < s * (‖ζ‖ - 1) := by
      have := mul_lt_mul_of_pos_left h1 hs0
      rwa [mul_neg, mul_div_cancel₀ _ hs0.ne'] at this
    have hp : 0 < 1 + s * (‖ζ‖ - 1) := by linarith [h.le_one]
    have hn : ‖ρ ζ‖ = 1 + s * (‖ζ‖ - 1) :=
      norm_radialMap_div (h := fun r => 1 + s * (r - 1)) hn0 hp.le
    refine ⟨hn0, hp, ?_, hn⟩
    change |‖ρ ζ‖ - 1| < ε
    rw [hn, add_sub_cancel_left, abs_lt]
    exact ⟨h4, by linarith⟩
  have hρd : ∀ ζ ∈ unitAnnulus (ε / s), ContDiffAt ℝ ∞ ρ ζ ∧
      Function.Injective (fderiv ℝ ρ ζ) := fun ζ hζ => by
    obtain ⟨h0, hp, -, -⟩ := hmem ζ hζ
    refine ⟨contDiffAt_radialMap h0 ((contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_id.sub contDiffAt_const))).div contDiffAt_id (norm_ne_zero_iff.2 h0)), ?_⟩
    exact injective_fderiv_radialMap_div h0
      ((((hasDerivAt_id _).sub_const 1).const_mul s).const_add 1) hp.ne'
      (by simpa using hs0.ne')
  refine ⟨A ∘ ρ, ⟨div_pos h.pos hs0, hε, fun ζ hζ => ?_, fun ζ hζ => ?_, ?_, fun ζ hζ h1 => ?_⟩,
    ?_⟩
  · exact ((h.contMDiffOn.contMDiffAt ((isOpen_unitAnnulus ε).mem_nhds (hmem ζ hζ).2.2.1)).comp ζ
      (hρd ζ hζ).1.contMDiffAt).contMDiffWithinAt
  · exact injective_mfderiv_comp_plane (hρd ζ hζ).1 (hρd ζ hζ).2
      (h.contMDiffOn.contMDiffAt ((isOpen_unitAnnulus ε).mem_nhds (hmem ζ hζ).2.2.1))
      (h.injective_mfderiv _ (hmem ζ hζ).2.2.1)
  · intro ζ hζ ζ' hζ' e
    simp only [Function.comp_apply, hfix ζ hζ, hfix ζ' hζ'] at e
    exact h.injOn hζ hζ' e
  · obtain ⟨h0, hp, hm, hn⟩ := hmem ζ hζ
    rw [Function.comp_apply, h.eq _ hm (by rw [hn]; nlinarith)]
    congr 1
    rw [radialMap, hn, radialMap, hρ, radialMap, smul_smul, Complex.real_smul, Complex.real_smul,
      mul_add, ← mul_assoc, ← Complex.ofReal_mul]
    congr 3
    field_simp [norm_ne_zero_iff.2 h0, hp.ne']
    ring
  · rw [image_comp, image_congr hfix, image_id']

/-- In a plane model in which `γ j` is at the puncture `0` and other circles are at the punctures
`12, …, 12 ^ m`, the only punctures of the disc of radius `3 · 12 ^ m`, each nested circle is
carried to the next one by a smooth handleslide off every set that misses the circles and that
disc. -/
theorem isSmoothHandleslide_nestedFamily [T2Space X] {n : ℕ} {γ : Fin n → Circle → X}
    {j : Fin n} {f : ℂ → X} {P : Set ℂ} (hP : IsClosed P)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ)
    (hf' : ∀ z ∈ Pᶜ, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) (hfi : InjOn f Pᶜ)
    {m : ℕ} {idx : ℕ → Fin n} {A : ℕ → ℂ → X} {ε : ℕ → ℝ}
    (hend : ∀ k ≤ m, IsSmoothEnd 𝓘(ℝ, ℂ) f (axisPoint k) 0 (A k) (ε k))
    (hA₀ : A 0 '' sphere 0 1 = range (γ j))
    (hA : ∀ k, 1 ≤ k → k ≤ m → idx k ≠ j ∧ A k '' sphere 0 1 = range (γ (idx k)))
    (hγd : Pairwise fun i l => Disjoint (range (γ i)) (range (γ l)))
    (hγf : ∀ l, Disjoint (range (γ l)) (f '' Pᶜ))
    (hin : ∀ z ∈ P, ‖z‖ ≤ nestedRadius m → ∃ k ≤ m, z = axisPoint k)
    {b : Set X} (hbγ : ∀ l, Disjoint b (range (γ l)))
    (hbf : ∀ z ∉ P, ‖z‖ ≤ nestedRadius m → f z ∉ b) {k : ℕ} (hk : k < m) :
    IsSmoothHandleslide b (nestedFamily f γ j k) (nestedFamily f γ j (k + 1)) := by
  obtain ⟨hij, hri⟩ := hA (k + 1) k.succ_pos hk
  set s : ℝ := 12 ^ (k + 1) with hs_def
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hax : (s : ℂ) * 1 = axisPoint (k + 1) := by
    simp [axisPoint, hs_def]
  have hrad : nestedRadius k = s / 4 := by
    simp only [nestedRadius, hs_def, pow_succ]; ring
  have hrad' : nestedRadius (k + 1) = 3 * s := rfl
  have hnorm : ∀ z : ℂ, ‖(s : ℂ) * z‖ = s * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hin3 : ∀ z : ℂ, ‖z‖ ≤ 3 → ‖(s : ℂ) * z‖ ≤ nestedRadius m := fun z hz => by
    have := nestedRadius_mono (Nat.succ_le_of_lt hk)
    rw [hrad'] at this
    rw [hnorm]
    nlinarith
  -- where the scaled punctures of the disc are
  have hpunct : ∀ z : ℂ, ‖z‖ ≤ 3 → (s : ℂ) * z ∈ P →
      z = 1 ∨ z = 0 ∨ (k ≠ 0 ∧ ‖z‖ ≤ 1 / 12) := by
    intro z hz hzP
    obtain ⟨l, -, hl⟩ := hin _ hzP (hin3 z hz)
    have hn := (hnorm z).symm.trans (congrArg norm hl)
    rcases lt_trichotomy l (k + 1) with h | h | h
    · rcases eq_or_ne k 0 with rfl | hk0
      · obtain rfl : l = 0 := by omega
        rw [axisPoint, if_pos rfl] at hl
        exact Or.inr (Or.inl ((mul_eq_zero.1 hl).resolve_left hsC))
      · refine Or.inr (Or.inr ⟨hk0, ?_⟩)
        rcases norm_axisPoint_cases l k with h' | h'
        · rw [hrad, ← hn] at h'; nlinarith
        · exfalso
          rw [hrad] at h'
          rcases l with _ | l
          · simp [axisPoint] at h'; linarith
          · rw [norm_axisPoint_succ] at h'
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) (Nat.lt_succ_iff.1 h)
            simp only [hs_def, pow_succ] at h' this
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 12) k]
    · rw [h, ← hax] at hl
      exact Or.inl (mul_left_cancel₀ hsC hl)
    · obtain ⟨l, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by omega⟩
      rw [norm_axisPoint_succ] at hn
      have : (12 : ℝ) ^ (k + 2) ≤ 12 ^ (l + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h12 : (12 : ℝ) ^ (k + 2) = 12 * s := by rw [hs_def]; ring
      nlinarith
  set c₀ : ℝ := if k = 0 then 0 else 1 / 4 with hc₀def
  have hc₀ : 0 ≤ c₀ := by rw [hc₀def]; split_ifs <;> norm_num
  have hc₀' : c₀ ≤ 1 / 4 := by rw [hc₀def]; split_ifs <;> norm_num
  set g : ℂ → X := fun z => f ((s : ℂ) * z) with hg
  set V : Set ℂ := (fun z => (s : ℂ) * z) ⁻¹' Pᶜ
  have hV : IsOpen V := hP.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have hpV : roundPants c₀ 0 ⊆ V := by
    rintro z ⟨h3, h0, h1⟩ hz
    rcases hpunct z h3 hz with rfl | rfl | ⟨hk0, h⟩
    · simp at h1
    · rw [norm_zero] at h0; linarith
    · rw [hc₀def, if_neg hk0] at h0; linarith
  have hmulc : ContDiff ℝ ∞ fun z : ℂ => (s : ℂ) * z := contDiff_const.mul contDiff_id
  have hmul' : ∀ z : ℂ, Function.Injective (fderiv ℝ (fun z : ℂ => (s : ℂ) * z) z) := fun z => by
    have hd : HasFDerivAt (fun z : ℂ => (s : ℂ) * z)
        ((s : ℂ) • ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).const_mul (s : ℂ)
    rw [hd.fderiv]
    intro u v huv
    exact mul_left_cancel₀ hsC (by simpa using huv)
  have hgd : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) := fun z hz =>
    have hat := hf.contMDiffAt (hP.isOpen_compl.mem_nhds hz)
    ⟨hat.comp (f := fun z : ℂ => (s : ℂ) * z) z hmulc.contDiffAt.contMDiffAt,
      injective_mfderiv_comp_plane (ψ := fun z : ℂ => (s : ℂ) * z) hmulc.contDiffAt (hmul' z) hat
        (hf' _ hz)⟩
  have hgi : InjOn g V := fun z hz z' hz' e => mul_left_cancel₀ hsC (hfi hz hz' e)
  have hgP : g '' V ⊆ f '' Pᶜ := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hz, rfl⟩
  have hend' : IsSmoothEnd 𝓘(ℝ, ℂ) f ((s : ℂ) * 1) 0 (A (k + 1)) (ε (k + 1)) :=
    hax.symm ▸ hend (k + 1) hk
  obtain ⟨B₁, hB₁, hB₁r⟩ := hend'.scale hs1
  rw [hri] at hB₁r
  -- the old circle as the inner hole
  obtain ⟨B₀, ε₀, hB₀, hB₀r, hd₀, hd₀₁⟩ : ∃ (B₀ : ℂ → X) (ε₀ : ℝ),
      IsSmoothEnd 𝓘(ℝ, ℂ) g 0 c₀ B₀ ε₀ ∧
      B₀ '' sphere 0 1 = range (nestedFamily f γ j k j) ∧
      Disjoint (B₀ '' sphere 0 1) (g '' roundPants c₀ 0) ∧
      Disjoint (B₀ '' sphere 0 1) (B₁ '' sphere 0 1) := by
    rcases k with _ | k
    · have he : IsSmoothEnd 𝓘(ℝ, ℂ) f ((s : ℂ) * 0) 0 (A 0) (ε 0) := by
        simpa [axisPoint] using hend 0 (Nat.zero_le _)
      obtain ⟨B, hB, hBr⟩ := he.scale hs1
      rw [hA₀] at hBr
      refine ⟨B, _, by rw [hc₀def, if_pos rfl]; exact hB, by rw [nestedFamily_zero, hBr], ?_,
        by rw [hBr, hB₁r]; exact hγd hij.symm⟩
      rw [hBr]
      exact (hγf j).mono_right ((image_mono hpV).trans hgP)
    · have hc : c₀ = 1 / 4 := by rw [hc₀def, if_neg k.succ_ne_zero]
      have hV0 : ∀ z : ℂ, 3 / 16 < ‖z‖ → ‖z‖ < 5 / 16 → z ∈ V := by
        intro z h h' hz
        rcases hpunct z (by linarith) hz with rfl | rfl | ⟨-, h''⟩
        · norm_num at h'
        · rw [norm_zero] at h; linarith
        · linarith
      set ρ : ℂ → ℂ := radialMap fun r => (r - 1 + 1 / 4) / r with hρ
      have hann : ∀ ζ ∈ unitAnnulus (1 / 16), ζ ≠ 0 ∧ 0 < ‖ζ‖ - 1 + 1 / 4 ∧ ρ ζ ∈ V ∧
          ‖ρ ζ‖ = ‖ζ‖ - 1 + 1 / 4 := by
        intro ζ (hζ : |‖ζ‖ - 1| < 1 / 16)
        obtain ⟨h1, h2⟩ := abs_lt.1 hζ
        have h0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
        have hp : 0 < ‖ζ‖ - 1 + 1 / 4 := by linarith
        have hn : ‖ρ ζ‖ = ‖ζ‖ - 1 + 1 / 4 :=
          norm_radialMap_div (h := fun r => r - 1 + 1 / 4) h0 hp.le
        exact ⟨h0, hp, hV0 _ (by rw [hn]; linarith) (by rw [hn]; linarith), hn⟩
      have hρd : ∀ ζ ∈ unitAnnulus (1 / 16), ContDiffAt ℝ ∞ ρ ζ ∧
          Function.Injective (fderiv ℝ ρ ζ) := fun ζ hζ => by
        obtain ⟨h0, hp, -, -⟩ := hann ζ hζ
        exact ⟨contDiffAt_radialMap h0 (((contDiffAt_id.sub contDiffAt_const).add
          contDiffAt_const).div contDiffAt_id (norm_ne_zero_iff.2 h0)),
          injective_fderiv_radialMap_div h0 (((hasDerivAt_id _).sub_const 1).add_const _) hp.ne'
            one_ne_zero⟩
      have hsph : ∀ ζ ∈ sphere (0 : ℂ) 1, ρ ζ = (1 / 4 : ℝ) • ζ := fun ζ hζ => by
        rw [mem_sphere_zero_iff_norm] at hζ
        rw [hρ, radialMap, hζ]
        norm_num
      have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (1 / 4 : ℝ) • ζ ∈ V := fun ζ hζ => by
        rw [mem_sphere_zero_iff_norm] at hζ
        refine hV0 _ ?_ ?_ <;> rw [norm_smul, hζ] <;> norm_num
      have himg : (g ∘ ρ) '' sphere 0 1 = f '' sphere 0 (nestedRadius (k + 1)) := by
        rw [hrad]
        apply Subset.antisymm
        · rintro _ ⟨ζ, hζ, rfl⟩
          rw [Function.comp_apply, hsph ζ hζ, hg]
          rw [mem_sphere_zero_iff_norm] at hζ
          refine ⟨_, ?_, rfl⟩
          rw [mem_sphere_zero_iff_norm, hnorm, norm_smul, hζ]
          norm_num; ring
        · rintro _ ⟨z, hz, rfl⟩
          rw [mem_sphere_zero_iff_norm] at hz
          have hζ : (4 / s : ℝ) • z ∈ sphere (0 : ℂ) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, hz, Real.norm_of_nonneg (by positivity)]
            field_simp
          refine ⟨_, hζ, ?_⟩
          rw [Function.comp_apply, hsph _ hζ, hg]
          refine congrArg f ?_
          rw [Complex.real_smul, Complex.real_smul]
          push_cast
          field_simp
      refine ⟨g ∘ ρ, 1 / 16, ⟨by norm_num, by norm_num, fun ζ hζ => ?_, fun ζ hζ => ?_, ?_,
        fun ζ _ _ => by rw [hc, Function.comp_apply, zero_add]⟩, ?_, ?_, ?_⟩
      · exact ((hgd _ (hann ζ hζ).2.2.1).1.comp ζ (hρd ζ hζ).1.contMDiffAt).contMDiffWithinAt
      · exact injective_mfderiv_comp_plane (hρd ζ hζ).1 (hρd ζ hζ).2 (hgd _ (hann ζ hζ).2.2.1).1
          (hgd _ (hann ζ hζ).2.2.1).2
      · intro ζ hζ ζ' hζ' e
        simp only [Function.comp_apply, hsph ζ hζ, hsph ζ' hζ'] at e
        exact smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0)
          (hgi (hmem ζ hζ) (hmem ζ' hζ') e)
      · rw [himg, range_nestedFamily_self]
      · rw [Set.disjoint_left]
        rintro _ ⟨ζ, hζ, rfl⟩ ⟨z, hz, e⟩
        rw [Function.comp_apply, hsph ζ hζ] at e
        have := hgi (hpV hz) (hmem ζ hζ) e
        have hn := hz.2.1
        rw [mem_sphere_zero_iff_norm] at hζ
        rw [this, hc, norm_smul, hζ] at hn
        norm_num at hn
      · rw [hB₁r]
        refine ((hγf (idx (k + 1 + 1))).mono_right ?_).symm
        rintro _ ⟨ζ, hζ, rfl⟩
        rw [Function.comp_apply, hsph ζ hζ]
        exact hgP ⟨_, hmem ζ hζ, rfl⟩
  obtain ⟨U, Q, hU, hKU, hQi, hQc, hQ', h3, h0, h1, hQr⟩ := exists_planePants hV hc₀ hc₀' le_rfl
    (by norm_num) hpV (fun z hz => (hgd z hz).1.contMDiffWithinAt) (fun z hz => (hgd z hz).2)
    (hgi.mono hpV) hB₀ hB₁ hd₀
    (by rw [hB₁r]; exact (hγf _).mono_right ((image_mono hpV).trans hgP)) hd₀₁
  -- the old circle avoids the set and the other circles
  have hold : ∀ l, l ≠ j → Disjoint (range (nestedFamily f γ j k j)) (range (γ l)) ∧
      Disjoint (range (nestedFamily f γ j k j)) b := by
    intro l hl
    rcases k with _ | k
    · rw [nestedFamily_zero]
      exact ⟨hγd hl.symm, (hbγ j).symm⟩
    · have hout : ∀ z ∈ sphere (0 : ℂ) (nestedRadius (k + 1)), z ∉ P := by
        intro z hz hzP
        rw [mem_sphere_zero_iff_norm] at hz
        obtain ⟨i, -, hi⟩ := hin z hzP (hz.trans_le (nestedRadius_mono hk.le))
        rw [hi] at hz
        rcases norm_axisPoint_cases i (k + 1) with h | h <;>
          linarith [nestedRadius_pos (k + 1)]
      rw [range_nestedFamily_self]
      refine ⟨((hγf l).mono_right (image_mono fun z hz => hout z hz)).symm, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact hbf z (hout z hz)
        ((mem_sphere_zero_iff_norm.1 hz).trans_le (nestedRadius_mono hk.le))
  refine ⟨Equiv.refl _, idx (k + 1), j, hij, fun l hl => ?_, U, Q, hU, hKU, hQi, hQc, hQ',
    ?_, ?_, ?_⟩
  · rw [Equiv.refl_apply, nestedFamily_of_ne _ _ _ hl, nestedFamily_of_ne _ _ _ hl]
  · rw [Set.disjoint_left]
    intro x hx hxb
    rcases hQr hx with (⟨z, hz, rfl⟩ | hx) | hx
    · exact hbf _ (hpV hz) (hin3 z hz.1) hxb
    · rw [hB₀r] at hx
      exact Set.disjoint_left.1 (hold _ hij).2 hx hxb
    · rw [hB₁r] at hx
      exact Set.disjoint_left.1 (hbγ _) hxb hx
  · intro l hl hlj
    rw [nestedFamily_of_ne _ _ _ hlj, Set.disjoint_left]
    intro x hx hxl
    rcases hQr hx with (hx | hx) | hx
    · exact Set.disjoint_left.1 (hγf l) hxl (hgP (image_mono hpV hx))
    · rw [hB₀r] at hx
      exact Set.disjoint_left.1 (hold l hlj).1 hx hxl
    · rw [hB₁r] at hx
      exact Set.disjoint_left.1 (hγd hl) hxl hx
  · have hnew : g '' sphere 0 3 = range (nestedFamily f γ j (k + 1) j) := by
      rw [range_nestedFamily_self, hrad', hg, ← image_image f (fun z => (s : ℂ) * z)]
      congr 1
      rw [show (fun z : ℂ => (s : ℂ) * z) = fun z : ℂ => s • z from
        funext fun z => (Complex.real_smul).symm, image_smul, smul_sphere' hs.ne',
        smul_zero, Real.norm_of_nonneg hs.le, mul_comm]
    rw [h3, h0, h1, hnew, hB₀r, hB₁r, Equiv.refl_apply, nestedFamily_of_ne _ _ _ hij]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

end FloerAnalysis

end
