import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.MapTurns
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedTwist

/-!
# Maps into the circle with given turns in a handle system

The turns of a map into the circle along the loops and paths of a handle system are added to the
parameters of a coframing when the coframing is multiplied by the map, and every tuple of turns
occurs: steps across the bands give the turns along the loops, steps round the ends those along
the paths. So every tuple of parameters is that of a reframing.

## Main definitions

* `CobordismLow.HandleSystem.HasTurns`

## Main results

* `CobordismLow.HandleSystem.params_mul`
* `CobordismLow.HandleSystem.exists_params_eq`, `CobordismLow.HandleSystem.exists_params_equiv`
-/

noncomputable section

open Set Function Filter Topology Bundle Canon Canon.AxisPunctures
open scoped Manifold ContDiff Real

namespace CobordismLow

/-- A map of manifolds defined through a local diffeomorphism and constant outside a part with
closed image is smooth. -/
theorem contMDiff_extend_const {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → M'}
    (he : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e) {g : M → V}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ g) (hfac : g.FactorsThrough e) {S : Set M}
    (hS : IsClosed (e '' S)) {c : V} (hc : ∀ x ∉ S, g x = c) :
    ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, V) ∞ (extend e g fun _ ↦ c) := fun y ↦ by
  by_cases hy : y ∈ e '' S
  · obtain ⟨x, -, rfl⟩ := hy
    have hL := (he x).localInverse_contMDiffAt
    refine ((hg.contMDiffAt).comp (e x) hL).congr_of_eventuallyEq ?_
    filter_upwards [(he x).localInverse_eventuallyEq_right] with z hz
    simp only [comp_apply, id] at hz
    conv_lhs => rw [← hz]
    exact hfac.extend_apply _ _
  · refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [hS.isOpen_compl.mem_nhds hy] with z hz
    by_cases hr : ∃ x, e x = z
    · obtain ⟨x, rfl⟩ := hr
      rw [hfac.extend_apply]
      exact hc x fun h ↦ hz ⟨x, h, rfl⟩
    · exact extend_apply' _ _ _ hr

/-- The point of the circle depends smoothly on the number of turns. -/
theorem contDiff_turnExp : ContDiff ℝ ∞ FourPuncturedSphere.circlePoint :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

/-- Whole numbers of turns give one. -/
theorem turnExp_intCast (m : ℤ) : FourPuncturedSphere.circlePoint m = 1 := by
  rw [FourPuncturedSphere.circlePoint, show (((2 * π * (m : ℝ) : ℝ) : ℂ)) * Complex.I =
    (m : ℂ) * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Points of the circle have norm one. -/
theorem norm_turnExp (s : ℝ) : ‖FourPuncturedSphere.circlePoint s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Points of the circle do not vanish. -/
theorem turnExp_ne_zero (s : ℝ) : FourPuncturedSphere.circlePoint s ≠ 0 := Complex.exp_ne_zero _

/-- A curve on the circle turns by the change of a continuous number of turns. -/
theorem winding_turnExp {θ : ℝ → ℝ} (hθ : Continuous θ) (a b : ℝ) :
    winding (fun t ↦ FourPuncturedSphere.circlePoint (θ t)) a b = θ b - θ a := by
  rw [winding_polar (r := fun _ ↦ 1) (θ := fun t ↦ 2 * π * θ t) continuous_const
    (fun _ ↦ one_pos) (by fun_prop) fun t ↦ by simp [FourPuncturedSphere.circlePoint]]
  field_simp

/-- A curve of period one turns as much over each period. -/
theorem winding_half_period {γ : ℝ → ℂ} (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0)
    (hp : ∀ t, γ (t + 1) = γ t) : winding γ 0 1 = winding γ (-(1 / 2)) (1 / 2) := by
  have h := winding_comp (a := -(1 / 2)) (b := 0) hγ hγ0 (φ := fun t : ℝ ↦ t + 1) (by fun_prop)
  simp only [hp] at h
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num] at h
  have h1 := winding_add (γ := γ) (a := 0) (b := 1 / 2) (c := 1)
  have h2 := winding_add (γ := γ) (a := -(1 / 2)) (b := 0) (c := 1 / 2)
  linarith

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- One turn across a band: the step of the height, and one outside the band. -/
def bandTurn (e : ℝ × ℝ → F) : F → ℂ :=
  extend e (fun q ↦ FourPuncturedSphere.circlePoint (Band.step q.2)) fun _ ↦ 1

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The turn across a band read in the band. -/
theorem bandTurn_apply {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (q : ℝ × ℝ) :
    bandTurn e (e q) = FourPuncturedSphere.circlePoint (Band.step q.2) :=
  FactorsThrough.extend_apply (fun a b h ↦ by rw [(he.injective_mod a b h).1]) _ q

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The turn across a band is one off the middle strip. -/
theorem bandTurn_of_notMem {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {p : F}
    (hp : p ∉ bandStrip e) : bandTurn e p = 1 := by
  by_cases h : ∃ q, e q = p
  · obtain ⟨q, rfl⟩ := h
    obtain ⟨m, hm⟩ := Band.exists_step_eq (s := q.2) fun hq ↦
      hp ⟨q, ⟨mem_univ _, by constructor <;> linarith [hq.1, hq.2]⟩, rfl⟩
    rw [bandTurn_apply he, hm, turnExp_intCast]
  · exact extend_apply' _ _ _ h

omit [IsManifold (𝓡 2) ∞ F] in
/-- The turn across a band is a map into the circle with compact support. -/
theorem isCircleMap_bandTurn {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) :
    IsCircleMap (bandTurn e) := by
  have hK : IsCompact (e '' (univ ×ˢ Icc (-1 : ℝ) 1)) := he.isCompact_image _ _
  refine ⟨?_, fun p ↦ ?_, _, hK, fun p hp ↦ bandTurn_of_notMem he hp⟩
  · refine contMDiff_extend_const (S := univ ×ˢ Icc (-1 : ℝ) 1) he.isLocalDiffeomorph
      (contDiff_turnExp.comp (Band.contDiff_step.comp contDiff_snd)).contMDiff
      (fun a b h ↦ by simp only [comp_apply]; rw [(he.injective_mod a b h).1]) hK.isClosed
      fun q hq ↦ ?_
    obtain ⟨m, hm⟩ := Band.exists_step_eq (s := q.2) fun h ↦
      hq ⟨mem_univ _, by constructor <;> linarith [h.1, h.2]⟩
    simp only [comp_apply, hm, turnExp_intCast]
  · by_cases h : ∃ q, e q = p
    · obtain ⟨q, rfl⟩ := h
      rw [bandTurn_apply he, norm_turnExp]
    · rw [bandTurn, extend_apply' _ _ _ h, norm_one]

variable {ι : Type} {g n : ℕ} {C : EndCapping F ι} {Θ₀ Θ : TangentBundle (𝓡 2) F → ℂ}

namespace HandleSystem

variable (H : HandleSystem C g n Θ₀)

/-- The turns of a map into the circle along the loops and paths of a handle system. -/
structure HasTurns (h : F → ℂ) (v : Fin g → ℤ × ℤ) (t : ι → ℤ) : Prop where
  isCircleMap : IsCircleMap h
  winding_core : ∀ i, winding (fun x ↦ h (H.core i (x, 0))) 0 1 = (v i).1
  winding_dual : ∀ i, winding (fun x ↦ h (H.dual i (x, 0))) 0 1 = (v i).2
  winding_arc : ∀ l, H.chart.endEquiv (.inr l) ≠ none →
    ∃ R : ℝ, ∀ a b, a < -R → R < b → winding (fun s ↦ h (H.arc l s).proj) a b = t l

variable {H}

omit [T2Space F] in
/-- The loops and paths on which turns are taken are continuous. -/
theorem continuous_axes (H : HandleSystem C g n Θ₀) :
    (∀ i, Continuous fun x : ℝ ↦ H.core i (x, 0)) ∧ (∀ i, Continuous fun x : ℝ ↦ H.dual i (x, 0)) ∧
      ∀ l, Continuous fun s ↦ (H.arc l s).proj :=
  ⟨fun i ↦ (H.isAnnularBand_core i).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const),
    fun i ↦ (H.isAnnularBand_dual i).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const),
    fun l ↦ (FiberBundle.continuous_proj _ _).comp (H.continuous_arc l)⟩

omit [T2Space F] in
/-- Turns add under products. -/
theorem HasTurns.mul {h h' : F → ℂ} {v v' : Fin g → ℤ × ℤ} {t t' : ι → ℤ}
    (hh : H.HasTurns h v t) (hh' : H.HasTurns h' v' t') :
    H.HasTurns (h * h') (v + v') (t + t') := by
  obtain ⟨hc, hd, ha⟩ := H.continuous_axes
  have hm : ∀ {γ : ℝ → F}, Continuous γ → ∀ a b, winding (fun s ↦ (h * h') (γ s)) a b =
      winding (fun s ↦ h (γ s)) a b + winding (fun s ↦ h' (γ s)) a b := fun hγ a b ↦
    winding_mul (hh.isCircleMap.contMDiff.continuous.comp hγ)
      (fun _ ↦ hh.isCircleMap.ne_zero _) (hh'.isCircleMap.contMDiff.continuous.comp hγ)
      fun _ ↦ hh'.isCircleMap.ne_zero _
  refine ⟨hh.isCircleMap.mul hh'.isCircleMap, fun i ↦ ?_, fun i ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hm (hc i), hh.winding_core, hh'.winding_core]; simp
  · rw [hm (hd i), hh.winding_dual, hh'.winding_dual]; simp
  · obtain ⟨R, hR⟩ := hh.winding_arc l hl
    obtain ⟨R', hR'⟩ := hh'.winding_arc l hl
    refine ⟨max R R', fun a b h₁ h₂ ↦ ?_⟩
    rw [hm (ha l), hR a b (by linarith [le_max_left R R']) (by linarith [le_max_left R R']),
      hR' a b (by linarith [le_max_right R R']) (by linarith [le_max_right R R'])]
    simp

omit [T2Space F] in
/-- The constant map one has no turns. -/
theorem hasTurns_one : H.HasTurns 1 0 0 :=
  ⟨.one, fun i ↦ by simp [winding_const], fun i ↦ by simp [winding_const],
    fun l _ ↦ ⟨0, fun a b _ _ ↦ by simp [winding_const]⟩⟩

omit [T2Space F] in
/-- The inverse map has the opposite turns. -/
theorem HasTurns.inv {h : F → ℂ} {v : Fin g → ℤ × ℤ} {t : ι → ℤ} (hh : H.HasTurns h v t) :
    H.HasTurns h⁻¹ (-v) (-t) := by
  obtain ⟨hc, hd, ha⟩ := H.continuous_axes
  have hi : ∀ {γ : ℝ → F}, Continuous γ → ∀ a b,
      winding (fun s ↦ h⁻¹ (γ s)) a b = -winding (fun s ↦ h (γ s)) a b := fun {γ} hγ a b ↦ by
    have h1 := winding_mul (a := a) (b := b) (hh.isCircleMap.contMDiff.continuous.comp hγ)
      (fun _ ↦ hh.isCircleMap.ne_zero _) (hh.isCircleMap.inv.contMDiff.continuous.comp hγ)
      fun _ ↦ hh.isCircleMap.inv.ne_zero _
    change winding (fun s ↦ h (γ s) * (h (γ s))⁻¹) a b = _ at h1
    simp only [mul_inv_cancel₀ (hh.isCircleMap.ne_zero _), winding_const one_ne_zero] at h1
    change winding (fun s ↦ (h (γ s))⁻¹) a b = _
    change (0 : ℝ) = winding (fun s ↦ h (γ s)) a b + winding (fun s ↦ (h (γ s))⁻¹) a b at h1
    linarith
  refine ⟨hh.isCircleMap.inv, fun i ↦ ?_, fun i ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hi (hc i), hh.winding_core]; simp
  · rw [hi (hd i), hh.winding_dual]; simp
  · obtain ⟨R, hR⟩ := hh.winding_arc l hl
    exact ⟨R, fun a b h₁ h₂ ↦ by rw [hi (ha l), hR a b h₁ h₂]; simp⟩

omit [T2Space F] in
/-- Turns are multiplied by the exponent under integral powers. -/
theorem HasTurns.zpow {h : F → ℂ} {v : Fin g → ℤ × ℤ} {t : ι → ℤ} (hh : H.HasTurns h v t)
    (m : ℤ) : H.HasTurns (h ^ m) (m • v) (m • t) := by
  have key : ∀ k : ℕ, H.HasTurns (h ^ k) (k • v) (k • t) := fun k ↦ by
    induction k with
    | zero => simpa using hasTurns_one
    | succ k ih => rw [pow_succ, succ_nsmul, succ_nsmul]; exact ih.mul hh
  cases m with
  | ofNat k => simpa using key k
  | negSucc k =>
    rw [zpow_negSucc, negSucc_zsmul, negSucc_zsmul]
    exact (key (k + 1)).inv

omit [T2Space F] in
/-- The parameters of the coframing of reference after multiplying by a map into the circle. -/
theorem params_mul {h : F → ℂ} {v : Fin g → ℤ × ℤ} {t : ι → ℤ} (hh : H.HasTurns h v t)
    (hΘ : IsCoframing Θ₀) :
    H.handleTurns (fun w ↦ h w.proj * Θ₀ w) = H.handleTurns Θ₀ + v ∧
      ∀ l, H.chart.endEquiv (.inr l) ≠ none →
        H.legTurns (fun w ↦ h w.proj * Θ₀ w) l = t l := by
  have hloop : ∀ (e : ℝ × ℝ → F) (x : ℤ), IsAnnularBand (𝓡 2) e →
      winding (fun s ↦ h (e (s, 0))) 0 1 = x →
      round (turning (fun w ↦ h w.proj * Θ₀ w) (coreLoop e) 0 1) =
        round (turning Θ₀ (coreLoop e) 0 1) + x := fun e x he hx ↦ by
    rw [hh.isCircleMap.turning_mul hΘ (continuous_coreLoop he) (coreLoop_ne_zero he),
      show winding (fun s ↦ h (coreLoop e s).proj) 0 1 = x from hx, round_intCast_add, add_comm]
  refine ⟨funext fun i ↦ Prod.ext (hloop _ _ (H.isAnnularBand_core i) (hh.winding_core i))
    (hloop _ _ (H.isAnnularBand_dual i) (hh.winding_dual i)), fun l hl ↦ ?_⟩
  obtain ⟨R, hR⟩ := hh.winding_arc l hl
  simp only [legTurns, hl, if_false]
  rw [relTurning_eq (x := (t l : ℝ)) (R := R) fun a b h₁ h₂ ↦ by
    rw [hh.isCircleMap.turning_mul hΘ (H.continuous_arc l) (H.arc_ne_zero l), hR a b h₁ h₂,
      add_sub_cancel_right], round_intCast]

variable (H)

/-- The turns across the band dual to a handle. -/
theorem hasTurns_bandTurn_dual (i : Fin g) :
    H.HasTurns (bandTurn (H.dual i)) (Pi.single i (-1, 0)) 0 := by
  classical
  have he := H.isAnnularBand_dual i
  have hh := isCircleMap_bandTurn he
  obtain ⟨hc, hd, ha⟩ := H.continuous_axes
  refine ⟨hh, fun j ↦ ?_, fun j ↦ ?_, fun l _ ↦ ⟨0, fun a b _ _ ↦ ?_⟩⟩
  · rcases eq_or_ne j i with rfl | hji
    · rw [Pi.single_eq_same, winding_half_period
        (γ := fun x ↦ bandTurn (H.dual j) (H.core j (x, 0)))
        (hh.contMDiff.continuous.comp (hc j)) (fun _ ↦ hh.ne_zero _)
        fun s ↦ congrArg _ ((H.isAnnularBand_core j).periodic s 0)]
      have hθ : Continuous fun x : ℝ ↦ Band.step (-4 * x) :=
        Band.contDiff_step.continuous.comp (by fun_prop)
      rw [winding_congr (γ := fun x ↦ bandTurn (H.dual j) (H.core j (x, 0)))
        (δ := fun x ↦ FourPuncturedSphere.circlePoint (Band.step (-4 * x)))
        (hh.contMDiff.continuous.comp (hc j)) (fun _ ↦ hh.ne_zero _)
        (contDiff_turnExp.continuous.comp hθ) (fun _ ↦ turnExp_ne_zero _),
        winding_turnExp hθ]
      · norm_num [Band.step, Real.smoothTransition.one_of_one_le,
          Real.smoothTransition.zero_of_nonpos]
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      rcases le_or_gt |x| (1 / 4) with hx' | hx'
      · have h := H.dual_eq_core j 0 (-4 * x) (by norm_num)
          (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
        rw [show -(-4 * x) / 4 = x by ring, mul_zero] at h
        change bandTurn (H.dual j) (H.core j (x, 0)) = _
        rw [← h, bandTurn_apply he]
      · have hval : FourPuncturedSphere.circlePoint (Band.step (-4 * x)) = 1 := by
          obtain ⟨m, hm⟩ := Band.exists_step_eq (s := -4 * x) fun hm ↦ by
            rcases lt_abs.1 hx' with h | h <;> linarith [hm.1, hm.2]
          rw [hm, turnExp_intCast]
        change bandTurn (H.dual j) (H.core j (x, 0)) =
          FourPuncturedSphere.circlePoint (Band.step (-4 * x))
        rw [hval, bandTurn_of_notMem he fun hm ↦ ?_]
        obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hq⟩ := (H.strip_inter_strip j).subset
          ⟨⟨(x, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩, hm⟩
        rw [H.dual_eq_core j u t (abs_le.2 hu) (abs_le.2 ht)] at hq
        obtain ⟨-, k, hk⟩ := (H.isAnnularBand_core j).injective_mod _ _ hq.symm
        simp only at hk
        have hk1 : |(k : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
        rw [int_eq_zero_of_abs_lt hk1, Int.cast_zero, add_zero] at hk
        rcases lt_abs.1 hx' with h | h <;> linarith [ht.1, ht.2]
    · rw [Pi.single_eq_of_ne hji]
      simp only [Prod.fst_zero, Int.cast_zero]
      have h1 : (fun x ↦ bandTurn (H.dual i) (H.core j (x, 0))) = fun _ ↦ (1 : ℂ) := funext fun x ↦
        bandTurn_of_notMem he fun hm ↦ disjoint_left.1 (H.disjoint_core_dual j i hji)
          ⟨_, rfl⟩ (image_subset_range _ _ hm)
      rw [h1, winding_const one_ne_zero]
  · rcases eq_or_ne j i with rfl | hji
    · rw [Pi.single_eq_same]
      simp only [bandTurn_apply he, Int.cast_zero]
      exact winding_const (turnExp_ne_zero _)
    · rw [Pi.single_eq_of_ne hji]
      simp only [Prod.snd_zero, Int.cast_zero]
      have h1 : (fun x ↦ bandTurn (H.dual i) (H.dual j (x, 0))) = fun _ ↦ (1 : ℂ) := funext fun x ↦
        bandTurn_of_notMem he fun hm ↦ disjoint_left.1 (H.disjoint_dual hji)
          ⟨_, rfl⟩ (image_subset_range _ _ hm)
      rw [h1, winding_const one_ne_zero]
  · have h1 : (fun s ↦ bandTurn (H.dual i) (H.arc l s).proj) = fun _ ↦ (1 : ℂ) := funext fun s ↦
      bandTurn_of_notMem he fun hm ↦ H.arc_notMem l s i (.inr hm)
    simp [h1, winding_const]

/-- The turns across the band of a handle. -/
theorem hasTurns_bandTurn_core (i : Fin g) :
    H.HasTurns (bandTurn (H.core i)) (Pi.single i (0, 1)) 0 := by
  classical
  have he := H.isAnnularBand_core i
  have hh := isCircleMap_bandTurn he
  obtain ⟨hc, hd, ha⟩ := H.continuous_axes
  refine ⟨hh, fun j ↦ ?_, fun j ↦ ?_, fun l _ ↦ ⟨0, fun a b _ _ ↦ ?_⟩⟩
  · rcases eq_or_ne j i with rfl | hji
    · rw [Pi.single_eq_same]
      simp only [bandTurn_apply he, Int.cast_zero]
      exact winding_const (turnExp_ne_zero _)
    · rw [Pi.single_eq_of_ne hji]
      simp only [Prod.fst_zero, Int.cast_zero]
      have h1 : (fun x ↦ bandTurn (H.core i) (H.core j (x, 0))) = fun _ ↦ (1 : ℂ) := funext fun x ↦
        bandTurn_of_notMem he fun hm ↦ disjoint_left.1 (H.disjoint_core hji)
          ⟨_, rfl⟩ (image_subset_range _ _ hm)
      rw [h1, winding_const one_ne_zero]
  · rcases eq_or_ne j i with rfl | hji
    · rw [Pi.single_eq_same, winding_half_period
        (γ := fun u ↦ bandTurn (H.core j) (H.dual j (u, 0)))
        (hh.contMDiff.continuous.comp (hd j)) (fun _ ↦ hh.ne_zero _)
        fun s ↦ congrArg _ ((H.isAnnularBand_dual j).periodic s 0)]
      have hθ : Continuous fun u : ℝ ↦ Band.step (4 * u) :=
        Band.contDiff_step.continuous.comp (by fun_prop)
      rw [winding_congr (γ := fun u ↦ bandTurn (H.core j) (H.dual j (u, 0)))
        (δ := fun u ↦ FourPuncturedSphere.circlePoint (Band.step (4 * u)))
        (hh.contMDiff.continuous.comp (hd j)) (fun _ ↦ hh.ne_zero _)
        (contDiff_turnExp.continuous.comp hθ) (fun _ ↦ turnExp_ne_zero _),
        winding_turnExp hθ]
      · norm_num [Band.step, Real.smoothTransition.one_of_one_le,
          Real.smoothTransition.zero_of_nonpos]
      intro u hu
      rw [uIcc_of_le (by norm_num)] at hu
      rcases le_or_gt |u| (1 / 4) with hu' | hu'
      · change bandTurn (H.core j) (H.dual j (u, 0)) = _
        rw [H.dual_eq_core j u 0 hu' (by norm_num), bandTurn_apply he]
      · have hval : FourPuncturedSphere.circlePoint (Band.step (4 * u)) = 1 := by
          obtain ⟨m, hm⟩ := Band.exists_step_eq (s := 4 * u) fun hm ↦ by
            rcases lt_abs.1 hu' with h | h <;> linarith [hm.1, hm.2]
          rw [hm, turnExp_intCast]
        change bandTurn (H.core j) (H.dual j (u, 0)) =
          FourPuncturedSphere.circlePoint (Band.step (4 * u))
        rw [hval, bandTurn_of_notMem he fun hm ↦ ?_]
        obtain ⟨⟨u', t⟩, ⟨hu₁, -⟩, hq⟩ := (H.strip_inter_strip j).subset
          ⟨hm, (u, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
        obtain ⟨-, k, hk⟩ := (H.isAnnularBand_dual j).injective_mod _ _ hq.symm
        simp only at hk
        have hk1 : |(k : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hu.1, hu.2, hu₁.1, hu₁.2]
        rw [int_eq_zero_of_abs_lt hk1, Int.cast_zero, add_zero] at hk
        rcases lt_abs.1 hu' with h | h <;> linarith [hu₁.1, hu₁.2]
    · rw [Pi.single_eq_of_ne hji]
      simp only [Prod.snd_zero, Int.cast_zero]
      have h1 : (fun x ↦ bandTurn (H.core i) (H.dual j (x, 0))) = fun _ ↦ (1 : ℂ) := funext fun x ↦
        bandTurn_of_notMem he fun hm ↦ disjoint_left.1 (H.disjoint_core_dual i j hji.symm)
          (image_subset_range _ _ hm) ⟨_, rfl⟩
      rw [h1, winding_const one_ne_zero]
  · have h1 : (fun s ↦ bandTurn (H.core i) (H.arc l s).proj) = fun _ ↦ (1 : ℂ) := funext fun s ↦
      bandTurn_of_notMem he fun hm ↦ H.arc_notMem l s i (.inl hm)
    simp [h1, winding_const]

omit [T2Space F] in
/-- A map into the circle that turns once, against the path, on the path from one end alone. -/
theorem exists_hasTurns_end [DecidableEq ι] (l : ι) (hl : H.chart.endEquiv (.inr l) ≠ none) :
    ∃ h, H.HasTurns h 0 (Pi.single l (-1)) := by
  obtain ⟨hc, hd, ha⟩ := H.continuous_axes
  have hincl := C.isLocalDiffeomorph_incl.contMDiff
  -- a disc about the centre missing the loops
  set X : Set F := ⋃ i, range (fun x : ℝ ↦ H.core i (x, 0)) ∪ range fun x : ℝ ↦ H.dual i (x, 0)
  have hX : IsCompact X := isCompact_iUnion fun i ↦
    (((H.isAnnularBand_core i).parallel 0).isCompact_range).union
      ((H.isAnnularBand_dual i).parallel 0).isCompact_range
  obtain ⟨ρ, hρ, hρX⟩ : ∃ ρ > 0, ∀ v, ‖v‖ ≤ ρ → C.disc l v ∉ C.incl '' X := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      ((C.isLocalDiffeomorph_disc l).contMDiff.continuous.continuousAt.eventually
        ((hX.image hincl.continuous).isClosed.isOpen_compl.mem_nhds
          (show C.disc l 0 ∈ (C.incl '' X)ᶜ from fun ⟨x, _, hx⟩ ↦ C.incl_ne_disc_zero x l hx)))
    exact ⟨δ / 2, half_pos hδ, fun v hv ↦ h (by rw [dist_zero_right]; linarith)⟩
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set Φ : C.surface.carrier → ℝ := extend (C.disc l) φ fun _ ↦ 0
  have hΦd : ∀ v, Φ (C.disc l v) = φ v := fun v ↦ (C.injective_disc l).extend_apply _ _ v
  have hcball : IsCompact (C.disc l '' Metric.closedBall 0 ρ) :=
    (isCompact_closedBall _ _).image (C.isLocalDiffeomorph_disc l).contMDiff.continuous
  have hzero : ∀ y ∉ C.disc l '' Metric.closedBall 0 ρ, Φ y = 0 := fun y hy ↦ by
    by_cases h : ∃ v, C.disc l v = y
    · obtain ⟨v, rfl⟩ := h
      rw [hΦd]
      refine φ.zero_of_le_dist ?_
      rw [dist_zero_right]
      exact le_of_not_ge fun hv ↦ hy ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
    · exact extend_apply' _ _ _ h
  have hΦ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Φ :=
    contMDiff_extend_const (S := Metric.closedBall 0 ρ) (C.isLocalDiffeomorph_disc l)
      φ.contDiff.contMDiff ((C.injective_disc l).factorsThrough _) hcball.isClosed fun v hv ↦
        φ.zero_of_le_dist (le_of_not_ge fun h ↦ hv (Metric.mem_closedBall.2 h))
  set θ : F → ℝ := fun p ↦ Φ (C.incl p)
  have hθ : Continuous θ := hΦ.continuous.comp hincl.continuous
  have hh : IsCircleMap fun p ↦ FourPuncturedSphere.circlePoint (θ p) := by
    refine ⟨contDiff_turnExp.contMDiff.comp (hΦ.comp hincl), fun p ↦ norm_turnExp _,
      C.incl ⁻¹' (C.disc l '' (Metric.closedBall 0 ρ \ Metric.ball 0 (ρ / 2))), ?_, fun p hp ↦ ?_⟩
    · refine ((C.isLocalDiffeomorph_incl.isLocalHomeomorph.isOpenEmbedding_of_injective
        C.injective_incl).isEmbedding.isInducing.isCompact_preimage'
          (((isCompact_closedBall _ _).diff Metric.isOpen_ball).image
            (C.isLocalDiffeomorph_disc l).contMDiff.continuous) ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact C.disc_mem_range l fun h0 ↦ hv.2 (h0 ▸ Metric.mem_ball_self (half_pos hρ))
    · by_cases h : C.incl p ∈ C.disc l '' Metric.closedBall 0 ρ
      · obtain ⟨v, hv, he⟩ := h
        have hin : v ∈ Metric.ball 0 (ρ / 2) := by_contra fun hb ↦ hp ⟨v, ⟨hv, hb⟩, he⟩
        have : θ p = 1 := by
          change Φ (C.incl p) = 1
          rw [← he, hΦd]
          exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hin)
        rw [this]
        exact_mod_cast turnExp_intCast 1
      · have : θ p = 0 := hzero _ h
        rw [this]
        exact_mod_cast turnExp_intCast 0
  have hloop : ∀ γ : ℝ → F, (∀ x, γ x ∈ X) →
      winding (fun x ↦ FourPuncturedSphere.circlePoint (θ (γ x))) 0 1 = 0 :=
    fun γ hγ ↦ by
      have : ∀ x, θ (γ x) = 0 := fun x ↦ hzero _ fun ⟨v, hv, he⟩ ↦
        hρX v (mem_closedBall_zero_iff.1 hv) ⟨_, hγ x, he.symm⟩
      simp only [this]
      exact winding_const (turnExp_ne_zero _)
  refine ⟨_, hh, fun i ↦ ?_, fun i ↦ ?_, fun l₁ hl₁ ↦ ?_⟩
  · simpa using hloop _ fun x ↦ mem_iUnion.2 ⟨i, .inl ⟨x, rfl⟩⟩
  · simpa using hloop _ fun x ↦ mem_iUnion.2 ⟨i, .inr ⟨x, rfl⟩⟩
  -- near the centre of each end the number of turns is constant
  have hlim : ∀ (m : ι) (f : Filter ℝ),
      Tendsto (fun s ↦ C.incl (H.arc l₁ s).proj) f (𝓝 (C.disc m 0)) →
      ∀ᶠ s in f, θ (H.arc l₁ s).proj = (Pi.single l 1 : ι → ℝ) m := fun m f hf ↦ by
    have hopen : IsOpen (C.disc m '' Metric.ball 0 (ρ / 2)) :=
      (C.isLocalDiffeomorph_disc m).isOpenMap _ Metric.isOpen_ball
    filter_upwards [hf.eventually_mem (hopen.mem_nhds ⟨0, Metric.mem_ball_self (half_pos hρ), rfl⟩)]
      with s ⟨v, hv, he⟩
    change Φ (C.incl _) = _
    rw [← he]
    rcases eq_or_ne m l with rfl | hml
    · rw [hΦd, Pi.single_eq_same]
      exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)
    · rw [Pi.single_eq_of_ne hml]
      exact extend_apply' _ _ _ fun ⟨w, hw⟩ ↦
        disjoint_left.1 (C.disjoint_disc hml) ⟨v, rfl⟩ ⟨w, hw⟩
  obtain ⟨l', hl'⟩ := H.endEquiv_none.resolve_left fun h ↦ h.false l
  obtain ⟨A, hA⟩ := eventually_atBot.1 (hlim l₁ _ (H.tendsto_arc_atBot l₁ hl₁))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim l' _ (H.tendsto_arc_atTop l₁ l' hl₁ hl'))
  refine ⟨max (-A) B, fun a b h₁ h₂ ↦ ?_⟩
  rw [winding_turnExp (θ := fun s ↦ θ (H.arc l₁ s).proj) (hθ.comp (ha l₁)),
      hA a (by linarith [le_max_left (-A) B]),
    hB b (by linarith [le_max_right (-A) B]), Pi.single_eq_of_ne
        (show l' ≠ l from fun h ↦ hl (h ▸ hl'))]
  rcases eq_or_ne l₁ l with rfl | hne
  · simp
  · simp [Pi.single_eq_of_ne hne]

/-- Every tuple of turns is that of a map into the circle. -/
theorem exists_circleMap [Finite ι] (v : Fin g → ℤ × ℤ) (t : ι → ℤ) :
    ∃ h, H.HasTurns h v t := by
  classical
  have := Fintype.ofFinite ι
  have hmul : ∀ {v v' : Fin g → ℤ × ℤ} {t t' : ι → ℤ}, (∃ h, H.HasTurns h v t) →
      (∃ h, H.HasTurns h v' t') → ∃ h, H.HasTurns h (v + v') (t + t') :=
    fun ⟨h, hh⟩ ⟨h', hh'⟩ ↦ ⟨h * h', hh.mul hh'⟩
  have hv : ∀ i, ∃ h, H.HasTurns h (Pi.single i (v i)) 0 := fun i ↦ by
    have e : Pi.single i (v i) =
        (-(v i).1) • (Pi.single i (-1, 0) : Fin g → ℤ × ℤ) + (v i).2 • Pi.single i (0, 1) := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
      simp
    obtain ⟨h, hh⟩ := hmul ⟨_, (H.hasTurns_bandTurn_dual i).zpow (-(v i).1)⟩
      ⟨_, (H.hasTurns_bandTurn_core i).zpow (v i).2⟩
    exact ⟨h, by simpa [e] using hh⟩
  have ht : ∀ l, ∃ h, H.HasTurns h 0 (Pi.single l (t l)) := fun l ↦ by
    by_cases hl : H.chart.endEquiv (.inr l) = none
    · have h1 : H.HasTurns 1 0 0 := hasTurns_one
      refine ⟨1, h1.isCircleMap, h1.winding_core, h1.winding_dual, fun m hm ↦ ?_⟩
      rw [Pi.single_eq_of_ne (fun h : m = l ↦ hm (h ▸ hl))]
      exact h1.winding_arc m hm
    · obtain ⟨h, hh⟩ := H.exists_hasTurns_end l hl
      refine ⟨h ^ (-t l), ?_⟩
      have e : (-t l) • (Pi.single l (-1) : ι → ℤ) = Pi.single l (t l) := by
        rw [← Pi.single_smul]; simp
      simpa only [smul_zero, e] using hh.zpow (-t l)
  obtain ⟨h, hh⟩ : ∃ h, H.HasTurns h (∑ i, Pi.single i (v i)) 0 :=
    Finset.sum_induction _ (fun w ↦ ∃ h, H.HasTurns h w 0)
      (fun a b ha hb ↦ by simpa using hmul ha hb) ⟨1, hasTurns_one⟩ fun i _ ↦ hv i
  obtain ⟨h', hh'⟩ : ∃ h, H.HasTurns h 0 (∑ l, Pi.single l (t l)) :=
    Finset.sum_induction _ (fun w ↦ ∃ h, H.HasTurns h 0 w)
      (fun a b ha hb ↦ by simpa using hmul ha hb) ⟨1, hasTurns_one⟩ fun l _ ↦ ht l
  refine ⟨h * h', ?_⟩
  simpa [Finset.univ_sum_single] using hh.mul hh'

/-- Every tuple of parameters with zero at infinity is that of a reframing. -/
theorem exists_params_eq [Finite ι] (hΘ₀ : IsCoframing Θ₀) (v : Fin g → ℤ × ℤ) (t : ι → ℤ)
    (ht : ∀ l, H.chart.endEquiv (.inr l) = none → t l = 0) :
    ∃ h, IsCircleMap h ∧ H.params (fun w ↦ h w.proj * Θ₀ w) = ⟨List.ofFn v, t⟩ := by
  obtain ⟨h, hh⟩ := H.exists_circleMap (v - H.handleTurns Θ₀) t
  obtain ⟨h1, h2⟩ := params_mul hh hΘ₀
  refine ⟨h, hh.isCircleMap, ?_⟩
  have e1 : H.handleTurns (fun w ↦ h w.proj * Θ₀ w) = v := h1.trans (add_sub_cancel _ _)
  have e2 : H.legTurns (fun w ↦ h w.proj * Θ₀ w) = t := funext fun l ↦ by
    by_cases hl : H.chart.endEquiv (.inr l) = none
    · simp [legTurns, hl, ht l hl]
    · exact h2 l hl
  simp only [params, e1, e2]

/-- Every class of parameters of the genus of the system is that of a reframing. -/
theorem exists_params_equiv [Finite ι] [DecidableEq ι] (hΘ₀ : IsCoframing Θ₀) (q : ι → ℤ)
    (x : HandleMoves.Params ι) (hx : x.handles.length = g) :
    ∃ h, IsCircleMap h ∧ HandleMoves.Equiv q (H.params fun w ↦ h w.proj * Θ₀ w) x := by
  obtain ⟨l, t⟩ := x
  subst hx
  -- rotate all legs until the one at infinity is zero
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ i, H.chart.endEquiv (.inr i) = none → t i = c := by
    rcases H.endEquiv_none with h | ⟨i, hi⟩
    · exact ⟨0, fun i ↦ h.elim i⟩
    · exact ⟨t i, fun j hj ↦ congrArg t (Sum.inr_injective (H.chart.endEquiv.injective
        (hj.trans hi.symm)))⟩
  obtain ⟨h, hh, he⟩ := H.exists_params_eq hΘ₀ l.get (t - c • 1) fun i hi ↦ by simp [hc i hi]
  refine ⟨h, hh, ?_⟩
  rw [he, List.ofFn_get]
  have key : ∀ k : ℤ, HandleMoves.Equiv q ⟨l, t + k • 1⟩ ⟨l, t⟩ := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rw [zero_smul, add_zero]; exact .refl _
    | succ k ih =>
      refine (Relation.EqvGen.symm _ _ (.rel _ _ ?_)).trans _ _ _ ih
      rw [add_smul, one_smul, ← add_assoc]
      exact .diag _ _
    | pred k ih =>
      refine (Relation.EqvGen.rel _ _ ?_).trans _ _ _ ih
      rw [show t + -(k : ℤ) • 1 = t + (-(k : ℤ) - 1) • 1 + 1 by
        rw [sub_smul, one_smul, add_assoc, sub_add_cancel]]
      exact .diag _ _
  simpa [sub_eq_add_neg] using key (-c)

end HandleSystem

end CobordismLow
