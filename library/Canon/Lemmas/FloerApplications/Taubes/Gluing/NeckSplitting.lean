/-
Operators on a punctured surface that are cut at the necks.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.Exhausting
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NeckCuts

/-!
# Operators on surfaces with necks

If the potentials on a punctured surface are close to one potential below the middle of the necks
and to moved potentials on the cylinders above it, the operators split.

## Main results

* `FarFloer.Taubes.AreNecks.exists_isBoundedBy`: the size of the maps that cut and glue.
* `FarFloer.Taubes.AreNecks.isSplitting`: the operators split.
-/

universe u

open Complex EmbeddedContact Filter Set
open FurtherProofs.InstantonKnot (IsExhausting IsSplitting)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {κ : Type*} {e : κ → v.Domain} {K : κ → Set v.Domain}
  {H : κ → v.Domain → ℝ} {R t : ℝ} {τ : κ → ℝ} {k : κ} {z : v.Domain} {q : ℝ × ℝ}
  [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

namespace AreNecks

variable (hX : IsSurfaceField v σ l X) (hN : AreNecks σ l X e K H R)

omit [CompactSpace v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
include hN in
/-- The cut-off at a neck is locally constant at the height `R`. -/
private theorem neckSin_eq (ht : 3 * R < t) (hz : z ∈ v.interior) (h : H k z ≤ R) :
    neckSin v e H k t z = 0 ∧ surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z = 0 := by
  have h1 : ∀ᶠ y in 𝓝 z, neckSin v e H k t y = 0 := by
    filter_upwards [((hN.contMDiffOn k).continuousOn.continuousAt
      (isOpen_punctured.mem_nhds hz)).eventually_lt_const (h.trans_lt (by linarith : R < t / 3)),
      isOpen_punctured.mem_nhds hz] with y hy hi
    rw [neckSin_of_mem_interior hi, slowSin_of_le (by linarith [hN.pos]) (by linarith)]
  exact ⟨h1.self_of_nhds, surfaceOperator_eq_zero fun _ => h1.mono fun y hy => congrArg ofReal hy⟩

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
include hN in
theorem norm_tubeFactor (hz : z ∈ v.interior) (h : R < H k z) :
    ‖tubeFactor X (e k) (chartAt ℂ (e k) (e k)) z‖ = 1 := by
  rw [(hN.far k hz h).2.2.1, norm_mul, norm_endTurn, mul_one]
  rcases Int.units_eq_one_or (σ (e k)) with h | h <;> simp [h]

/-- The factors of gluing vanish off the neck. -/
theorem glue_eq_zero_or (ht : 3 * R < t) (k : κ) (z : v.Domain) :
    (∀ c, (hN.glue hX ht k).m z c = 0 ∧ (hN.glue hX ht k).n z c = 0 ∧
      (hN.glue hX ht k).q z c = 0) ∨ z ∈ v.interior ∧ R < H k z := by
  by_cases hz : z ∈ v.punctures
  · refine .inl fun c => ?_
    change v.interior.indicator (fun z => (neckSin v e H k t z : ℂ)) z * c = 0 ∧
      (tubeFactor X (e k) (chartAt ℂ (e k) (e k)) z)⁻¹ * neckSin v e H k t z * c = 0 ∧
        surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z * c = 0
    rw [indicator_of_notMem (not_not.2 hz : z ∉ v.interior), surfaceOperator_of_mem_punctures hz,
      neckSin, if_pos hz]
    refine ⟨zero_mul c, ?_, zero_mul c⟩
    split_ifs with h
    · rw [tubeFactor_eq_zero (by rw [h]), inv_zero, zero_mul, zero_mul]
    · rw [ofReal_zero, mul_zero, zero_mul]
  · by_cases h : R < H k z
    · exact .inr ⟨hz, h⟩
    · refine .inl fun c => ?_
      obtain ⟨h1, h2⟩ := hN.neckSin_eq (X := X) ht hz (not_lt.1 h)
      change v.interior.indicator (fun z => (neckSin v e H k t z : ℂ)) z * c = 0 ∧
        (tubeFactor X (e k) (chartAt ℂ (e k) (e k)) z)⁻¹ * neckSin v e H k t z * c = 0 ∧
          surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z * c = 0
      rw [h1, h2, indicator_of_mem (s := v.interior) hz, h1]
      simp

/-- The factors of cutting vanish off the neck. -/
theorem cut_eq_zero_or (ht : 3 * R < t) (k : κ) (q : ℝ × ℝ) :
    (∀ c, (hN.cut hX ht k).m q c = 0 ∧ (hN.cut hX ht k).n q c = 0 ∧
      (hN.cut hX ht k).q q c = 0) ∨
        annulus (chartAt ℂ (e k) (e k)) (q.1 + q.2 * I) ∈ (chartAt ℂ (e k)).target ∧
          (hN.cut hX ht k).map q ∈ v.interior ∧ R < H k ((hN.cut hX ht k).map q) := by
  by_cases h : annulus (chartAt ℂ (e k) (e k)) (q.1 + q.2 * I) ∈ (chartAt ℂ (e k)).target
  · set z := tubePoint (e k) (chartAt ℂ (e k) (e k)) q with hzq
    have h0 (h1 : neckSin v e H k t z = 0)
        (h2 : surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z = 0) (c : ℂ) :
        (hN.cut hX ht k).m q c = 0 ∧ (hN.cut hX ht k).n q c = 0 ∧ (hN.cut hX ht k).q q c = 0 := by
      change tubeLift _ _ (fun z => (neckSin v e H k t z : ℂ)) q * c = 0 ∧
        tubeLift _ _ (fun z => tubeFactor X _ _ z * neckSin v e H k t z) q * c = 0 ∧
          tubeLift _ _ (fun z => tubeFactor X _ _ z *
            surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z) q * c = 0
      rw [tubeLift_of_mem h, tubeLift_of_mem h, tubeLift_of_mem h, ← hzq, h1, h2]
      simp
    by_cases hz : z ∈ v.punctures
    · refine .inl (h0 (hN.neckSin_eq_zero ht fun hK => ?_) (surfaceOperator_of_mem_punctures hz))
      have h1 := ((hN.isTube k).eq_iff hK).2 hz
      rw [hzq, tubePoint, (chartAt ℂ (e k)).right_inv h] at h1
      exact annulus_ne _ _ h1
    · by_cases hR : R < H k z
      · exact .inr ⟨h, hz, hR⟩
      · obtain ⟨h1, h2⟩ := hN.neckSin_eq (X := X) ht hz (not_lt.1 hR)
        exact .inl (h0 h1 h2)
  · refine .inl fun c => ?_
    change tubeLift _ _ (fun z => (neckSin v e H k t z : ℂ)) q * c = 0 ∧
      tubeLift _ _ (fun z => tubeFactor X _ _ z * neckSin v e H k t z) q * c = 0 ∧
        tubeLift _ _ (fun z => tubeFactor X _ _ z *
          surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z) q * c = 0
    rw [tubeLift_of_notMem h, tubeLift_of_notMem h, tubeLift_of_notMem h]
    simp

private theorem norm_mul_le_of_le {a c : ℂ} {C : ℝ} (h : ‖a‖ ≤ C) : ‖a * c‖ ≤ C * ‖c‖ :=
  (norm_mul a c).trans_le (mul_le_mul_of_nonneg_right h (norm_nonneg c))

/-- The size of cutting. -/
theorem norm_cut_le (ht : 3 * R < t) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z, ‖surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z‖ ≤ ε) (q : ℝ × ℝ)
    (c : ℂ) : ‖(hN.cut hX ht k).m q c‖ ≤ 1 * ‖c‖ ∧ ‖(hN.cut hX ht k).n q c‖ ≤ 1 * ‖c‖ ∧
      ‖(hN.cut hX ht k).q q c‖ ≤ ε * ‖c‖ := by
  rcases hN.cut_eq_zero_or hX ht k q with h1 | ⟨h1, h2, h3⟩
  · rw [(h1 c).1, (h1 c).2.1, (h1 c).2.2, norm_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  · have h4 := hN.norm_tubeFactor (X := X) h2 h3
    have h5 : ‖((neckSin v e H k t ((hN.cut hX ht k).map q) : ℝ) : ℂ)‖ ≤ 1 :=
      (norm_real _).trans_le (abs_neckSin_le k t _)
    refine ⟨norm_mul_le_of_le ?_, norm_mul_le_of_le ?_, norm_mul_le_of_le ?_⟩
    · exact (tubeLift_of_mem h1).symm ▸ h5
    · refine (congrArg norm (tubeLift_of_mem h1)).trans_le ((norm_mul _ _).trans_le ?_)
      exact (mul_le_mul_of_nonneg_right h4.le (norm_nonneg _)).trans ((one_mul _).trans_le h5)
    · refine (congrArg norm (tubeLift_of_mem h1)).trans_le ((norm_mul _ _).trans_le ?_)
      exact (mul_le_mul_of_nonneg_right h4.le (norm_nonneg _)).trans ((one_mul _).trans_le (h _))

/-- The size of gluing. -/
theorem norm_glue_le (ht : 3 * R < t) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z, ‖surfaceOperator v X 0 (fun z => (neckSin v e H k t z : ℂ)) z‖ ≤ ε) (z : v.Domain)
    (c : ℂ) : ‖(hN.glue hX ht k).m z c‖ ≤ 1 * ‖c‖ ∧ ‖(hN.glue hX ht k).n z c‖ ≤ 1 * ‖c‖ ∧
      ‖(hN.glue hX ht k).q z c‖ ≤ ε * ‖c‖ := by
  rcases hN.glue_eq_zero_or hX ht k z with h1 | ⟨h2, h3⟩
  · rw [(h1 c).1, (h1 c).2.1, (h1 c).2.2, norm_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  · have h4 := hN.norm_tubeFactor (X := X) h2 h3
    have h5 : ‖((neckSin v e H k t z : ℝ) : ℂ)‖ ≤ 1 := (norm_real _).trans_le (abs_neckSin_le k t _)
    refine ⟨norm_mul_le_of_le ((norm_indicator_le_norm_self _ _).trans h5), norm_mul_le_of_le ?_,
      norm_mul_le_of_le (h z)⟩
    rw [norm_mul, norm_inv, h4, inv_one, one_mul]
    exact h5

private theorem norm_units_mul (s : ℤˣ) (c : ℂ) : ‖((s : ℤ) : ℂ) * c‖ = ‖c‖ := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- **The maps that cut and glue are bounded**, the same for all necks. -/
theorem exists_isBoundedBy [Fintype κ] : ∃ C, ∀ {τ : κ → ℝ} (hτ : ∀ k, 3 * R < τ k),
    (hN.cuts hX hτ).pieces.IsBoundedBy C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_deriv_slow_le
  have hR := hN.pos
  set ε := C / (3 * R)
  have hε : 0 ≤ ε := by positivity
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  set D := 1 + 2 * Fintype.card κ + ε
  have h1 : 1 ≤ D := by linarith
  have h2 : ε ≤ D := by linarith
  have h3 : 1 + 2 * Fintype.card κ ≤ D := by linarith
  refine ⟨_, fun {τ} hτ => TestSpace.Cuts.isBoundedBy (c := D) (by positivity) ?_ (fun k => ?_)
    fun k => ?_⟩
  all_goals
    have h (z : v.Domain) := hN.norm_surfaceOperator_neck_le hC hτ hε
      (fun k => div_le_div_of_nonneg_left hC0 (by positivity) (hτ k).le) z
  · refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩ <;>
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => norm_mul_le_of_le ?_
    · exact (norm_real _).trans_le ((abs_neckCos_le τ z).trans h3)
    · exact (norm_real _).trans_le ((abs_neckCos_le τ z).trans h3)
    · exact (h z).1.trans h2
  · have h4 (q : ℝ × ℝ) (c : ℂ) := hN.norm_cut_le hX (hτ k) hε (fun z => (h z).2 k) q c
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩ <;>
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => ?_
    · exact (congrArg norm (motionTransfer_comp_apply _ _ _ q c).1).trans_le
        ((h4 _ c).1.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg c)))
    · exact (congrArg norm (motionTransfer_comp_apply _ _ _ q c).2.1).trans_le
        ((norm_units_mul _ _).trans_le ((h4 _ c).2.1.trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg c))))
    · exact (congrArg norm (motionTransfer_comp_apply _ _ _ q c).2.2).trans_le
        ((norm_units_mul _ _).trans_le ((h4 _ c).2.2.trans
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg c))))
  · have h4 (z : v.Domain) (c : ℂ) := hN.norm_glue_le hX (hτ k) hε (fun z => (h z).2 k) z c
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩ <;>
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => ?_
    · exact (congrArg norm (comp_motionTransfer_apply _ _ _ z c).1).trans_le
        ((h4 z c).1.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg c)))
    · refine (congrArg norm (comp_motionTransfer_apply _ _ _ z c).2.1).trans_le
        ((h4 z _).2.1.trans ?_)
      rw [norm_units_mul]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg c)
    · exact (congrArg norm (comp_motionTransfer_apply _ _ _ z c).2.2).trans_le
        ((h4 z c).2.2.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg c)))

end AreNecks

section Defects

variable {Y : Type*} {𝒳 : TestSpace Y} (s : ℤˣ) (c : ℝ) (A : 𝒳.potentials)
  (B : cylinderSpace.potentials)

/-- The defect of a transfer to the cylinder, followed by a motion. -/
private theorem norm_defect_motion_comp (f : TestSpace.Transfer 𝒳 cylinderSpace) (q : ℝ × ℝ) :
    ‖((motionTransfer s c).comp f).defect A B q‖ = ‖(((s : ℤ) : ℝ) • B.1 q).comp
      (f.m (endMotion s c q)) + f.q (endMotion s c q) -
        (f.n (endMotion s c q)).comp (A.1 (f.map (endMotion s c q)))‖ := by
  have h : ((motionTransfer s c).comp f).defect A B q = ((s : ℤ) : ℝ) •
      ((((s : ℤ) : ℝ) • B.1 q).comp (f.m (endMotion s c q)) + f.q (endMotion s c q) -
        (f.n (endMotion s c q)).comp (A.1 (f.map (endMotion s c q)))) := by
    refine ContinuousLinearMap.ext fun z => ?_
    have h1 := motionTransfer_comp_apply s c f q z
    have h2 := motionTransfer_comp_apply s c f q (A.1 (f.map (endMotion s c q)) z)
    refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (B.1 q) h1.1) h1.2.2) h2.2.1).trans ?_
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, real_smul,
      ofReal_intCast]
    linear_combination -units_mul_units_mul s (B.1 q (f.m (endMotion s c q) z))
  rw [h, norm_smul]
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- The defect of a transfer from the cylinder, after a motion. -/
private theorem defect_comp_motion (f : TestSpace.Transfer cylinderSpace 𝒳) (x : Y) :
    (f.comp (motionTransfer s c)).defect B A x = (A.1 x).comp (f.m x) + f.q x -
      (f.n x).comp (((s : ℤ) : ℝ) • B.1 (endMotion s c (f.map x))) := by
  refine ContinuousLinearMap.ext fun z => ?_
  have h1 := comp_motionTransfer_apply s c f x z
  have h2 := comp_motionTransfer_apply s c f x (B.1 (endMotion s c (f.map x)) z)
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (A.1 x) h1.1) h1.2.2) h2.2.1).trans ?_
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, real_smul,
    ofReal_intCast]

private theorem norm_le_of_eq_zero {L : ℂ →L[ℝ] ℂ} (h : ∀ c, L c = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖L‖ ≤ δ := by
  rwa [ContinuousLinearMap.ext (f := L) (g := 0) h, norm_zero]

end Defects

namespace AreNecks

variable (hX : IsSurfaceField v σ l X) (hN : AreNecks σ l X e K H R) [Fintype κ] {ι : Type*}
  {l' : Filter ι} {τ : ι → κ → ℝ} (hτ : ∀ i k, 3 * R < τ i k)
  (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop)

include hl in
/-- **Operators split** at long necks if the potentials are close to `A₀` below the necks and to `B`
above them, in the coordinates of the ends. -/
theorem isSplitting {A : ι → (testSpace hX).potentials} {A₀ : (testSpace hX).potentials}
    {B : κ → cylinderSpace.potentials} (hB : ∀ k s t (n : ℤ), (B k).1 (s, t + n) = (B k).1 (s, t))
    (h₀ : ∀ ε > 0, ∀ᶠ i in l', ∀ z ∈ v.interior, (∀ k, 3 * H k z ≤ 2 * τ i k) →
      ‖(A i).1 z - A₀.1 z‖ ≤ ε)
    (h₁ : ∀ k, ∀ ε > 0, ∀ᶠ i in l', ∀ z ∈ v.interior, τ i k ≤ 3 * H k z →
      ‖endTurn v (e k) (σ (e k)) (l (e k)) z • (A i).1 z - (B k).1 (endMotion (σ (e k))
        (-((σ (e k) : ℤ) * τ i k)) (tubeCoordinate (e k) (chartAt ℂ (e k) (e k)) z))‖ ≤ ε) :
    IsSplitting l' (fun i => (hN.cuts hX (hτ i)).pieces) (fun i => (testSpace hX).operator (A i))
      (((testSpace hX).operator A₀).prodMap (.piMap fun k => cylinderSpace.operator (B k))) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := exists_abs_deriv_slow_le
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  set δ := ε / (2 * (1 + Fintype.card κ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have h2 : ∀ᶠ i in l', ∀ k, C / τ i k ≤ δ := eventually_all.2 fun k =>
    ((hl k).const_div_atTop C).eventually_le_const hδ0
  filter_upwards [h2, h₀ δ hδ0, eventually_all.2 fun k => h₁ k δ hδ0] with i h2 h3 h4
  have h5 := hN.norm_surfaceOperator_neck_le hC (hτ i) hδ0.le h2
  have h0 (i : ι) (k : κ) : 0 < τ i k := by linarith [hτ i k, hN.pos]
  have h6 : 2 * δ * (1 + Fintype.card κ) = ε := by
    rw [hδ]
    field_simp
  have h8 (k : κ) {z : v.Domain} (hi : z ∈ v.interior) (hR : R < H k z) :
      |neckSin v e H k (τ i k) z| * ‖tubeFactor X (e k) (chartAt ℂ (e k) (e k)) z • (A i).1 z -
        ((σ (e k) : ℤ) : ℝ) • (B k).1 (endMotion (σ (e k)) (-((σ (e k) : ℤ) * τ i k))
          (tubeCoordinate (e k) (chartAt ℂ (e k) (e k)) z))‖ ≤ δ := by
    rw [(hN.far k hi hR).2.2.1, norm_units_smul_sub]
    by_cases h : τ i k ≤ 3 * H k z
    · exact (mul_le_of_le_one_left (norm_nonneg _) (abs_neckSin_le _ _ _)).trans (h4 k z hi h)
    · rw [neckSin_of_mem_interior hi, slowSin_of_le (h0 i k) (not_le.1 h).le, abs_zero, zero_mul]
      exact hδ0.le
  refine h6 ▸ TestSpace.Cuts.isSplit (by positivity) (fun z hz => ?_) (fun k q => ?_) fun k z => ?_
  · have hi : z ∈ v.interior := fun hp => by
      obtain ⟨f, hf, h⟩ := hz
      exact h (hf.2 z hp).self_of_nhds
    have h7 (A B : (testSpace hX).potentials) : ‖(hN.cuts hX (hτ i)).keep.defect A B z‖ ≤
        |neckCos v H (τ i) z| * ‖A.1 z - B.1 z‖ + δ := by
      have h8 : (hN.cuts hX (hτ i)).keep.defect A B z = -(neckCos v H (τ i) z • (A.1 z - B.1 z)) +
          surfaceOperator v X 0 (fun z => (neckCos v H (τ i) z : ℂ)) z • .id ℝ ℂ := by
        refine ContinuousLinearMap.ext fun c => ?_
        change B.1 z (neckCos v H (τ i) z * c) +
          surfaceOperator v X 0 (fun z => (neckCos v H (τ i) z : ℂ)) z * c -
            neckCos v H (τ i) z * A.1 z c = _
        rw [← real_smul, map_smul]
        simp only [add_apply, neg_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
          real_smul, smul_eq_mul]
        ring
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      exact add_le_add le_rfl (h5 z).1
    have h8 : |neckCos v H (τ i) z| * ‖(A i).1 z - A₀.1 z‖ ≤ δ := by
      have h9 (j : κ) (hj : neckSin v e H j (τ i j) z = 0) : 3 * H j z ≤ 2 * τ i j := by
        by_contra h9
        rw [neckSin_of_mem_interior hi, slowSin_of_ge (h0 i j) (not_le.1 h9).le] at hj
        exact one_ne_zero hj
      rcases hN.eventually_neckCos (hτ i) hi with h | ⟨k, -, h⟩
      · obtain ⟨h10, h11⟩ := h.self_of_nhds
        rw [h10, abs_one, one_mul]
        exact h3 z hi fun j => h9 j (h11 j)
      · obtain ⟨h10, -, h11⟩ := h.self_of_nhds
        rw [h10]
        by_cases hk : 3 * H k z ≤ 2 * τ i k
        · refine (mul_le_of_le_one_left (norm_nonneg _) (abs_slowCos_le _ _)).trans
            (h3 z hi fun j => ?_)
          by_cases hj : j = k
          · exact hj ▸ hk
          · exact h9 j (h11 j hj)
        · rw [slowCos_of_ge (h0 i k) (not_le.1 hk).le, abs_zero, zero_mul]
          exact hδ0.le
    refine ⟨(h7 _ _).trans (by linarith), (h7 _ _).trans ?_⟩
    rw [norm_sub_rev]
    linarith
  · refine (norm_defect_motion_comp _ _ _ _ _ q).trans_le ?_
    set q' := endMotion (σ (e k)) (τ i k) q with hq
    rcases hN.cut_eq_zero_or hX (hτ i k) k q' with h | ⟨h, hi, hR⟩
    · refine (norm_le_of_eq_zero (fun c => ?_) (by positivity))
      simp [(h c).1, (h c).2.2, (h _).2.1]
    · refine ((hN.isTube k).norm_defect_cut_le hX _ _ (A i) h _).trans ?_
      obtain ⟨n, hn⟩ := exists_tubeCoordinate_tubePoint h
      have h7 := h8 k (z := tubePoint (e k) (chartAt ℂ (e k) (e k)) q') hi hR
      rw [hn, hq, endMotion_neg_add, hB] at h7
      refine (add_le_add h7 ((norm_mul _ _).trans_le ?_)).trans_eq (two_mul δ).symm
      exact (congrArg₂ (· * ·) (hN.norm_tubeFactor hi hR) rfl).trans_le
        ((one_mul _).trans_le ((h5 _).2 k))
  · refine (congrArg norm (defect_comp_motion _ _ _ _ _ z)).trans_le ?_
    rcases hN.glue_eq_zero_or hX (hτ i k) k z with h | ⟨hi, hR⟩
    · refine (norm_le_of_eq_zero (fun c => ?_) (by positivity))
      simp [(h c).1, (h c).2.2, (h _).2.1]
    · refine ((hN.isTube k).norm_defect_glue_le hX _ _ (A i) (hN.far k hi hR).1 hi _).trans ?_
      rw [norm_mul, norm_inv, hN.norm_tubeFactor hi hR, inv_one, one_mul, norm_real,
        Real.norm_eq_abs, two_mul]
      exact add_le_add (h8 k hi hR) ((h5 _).2 k)

end AreNecks

end FarFloer.Taubes
