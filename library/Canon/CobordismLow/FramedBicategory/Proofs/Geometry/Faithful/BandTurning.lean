import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Coframe
import Canon.Lemmas.CobordismLow.Turning
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band

/-!
# The effect of a twist on turnings

A twist by `n` turns along a band changes the turns of a coframing along a path that crosses the
band once by `n` times the turns along the core, and keeps those along the circles of the band and
along paths away from it.

## Main results

* `CobordismLow.turning_twist_crossing`
* `CobordismLow.turning_twist_circle`
* `CobordismLow.tangentMap_twist_of_notMem`
* `CobordismLow.turning_twist_of_crossing`: a longer path that crosses the band once.
-/

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace CobordismLow

/-- For a family of vectors on a strip that has period one, with a continuous logarithm, the turns
along a circle of the strip do not depend on the circle or on the direction, and a sheared crossing
turns by that many times the shear more than a straight one. -/
theorem winding_shear {G : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} (hG : Continuous G)
    (hne : ∀ x, x.2 ≠ 0 → G x ≠ 0) (hper : ∀ u v w, G ((u + 1, v), w) = G ((u, v), w))
    {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) {u₀ a b : ℝ} {n : ℤ}
    (hφa : φ a = 0) (hφb : φ b = n) (hψa : ψ a = 0) (hψb : ψ b = 0) :
    winding (fun t ↦ G ((u₀ + φ t, t), (ψ t, 1))) a b =
      winding (fun t ↦ G ((u₀, t), (0, 1))) a b +
        n * winding (fun t ↦ G ((t, 0), (1, 0))) 0 1 := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift (A := ℝ × ℝ × ℝ)
    (γ := fun x ↦ G ((x.1, x.2.1), (x.2.2, 1))) (by fun_prop)
    (fun x ↦ hne _ fun h ↦ one_ne_zero (congrArg Prod.snd h))
  have hL1 : Continuous fun x : ℝ × ℝ × ℝ ↦ L (x.1 + 1, x.2) := by fun_prop
  have hstep : ∀ x : ℝ × ℝ × ℝ, L (x.1 + 1, x.2) - L x = L (1, 0, 0) - L (0, 0, 0) := fun x ↦ by
    simpa using lift_sub_eq_of_eqOn isPreconnected_univ hL1.continuousOn hL.continuousOn
      (fun y _ ↦ by simp only [hLe, hper]) (mem_univ x) (mem_univ (0, 0, 0))
  have hint : ∀ m : ℤ, L (u₀ + m, b, 0) - L (u₀, b, 0) = m * (L (1, 0, 0) - L (0, 0, 0)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have := hstep (u₀ + k, b, 0)
      push_cast at ih ⊢
      rw [← add_assoc]
      linear_combination this + ih
    | pred k ih =>
      have := hstep (u₀ + (-(k : ℝ) - 1), b, 0)
      push_cast at ih ⊢
      rw [show u₀ + (-(k : ℝ) - 1) + 1 = u₀ + -(k : ℝ) by ring] at this
      linear_combination ih - this
  rw [winding_eq_of_lift (L := fun t ↦ L (u₀ + φ t, t, ψ t)) (by fun_prop) fun t ↦ hLe _,
    winding_eq_of_lift (L := fun t ↦ L (u₀, t, 0)) (by fun_prop) fun t ↦ hLe _]
  -- the core with the vector `(1, 0)` turns as with the vector `(0, 1)`
  have hcore : winding (fun t ↦ G ((t, 0), (1, 0))) 0 1 =
      (L (1, 0, 0) - L (0, 0, 0)).im / (2 * π) := by
    have h := winding_eq_of_homotopy_loop (a := 0) (b := 1)
      (H := fun τ t ↦ G ((t, 0), (τ, 1 - τ)))
      (by fun_prop) (fun τ t ↦ hne _ fun h ↦ by
        have := congrArg Prod.fst h
        have := congrArg Prod.snd h
        simp_all)
      (fun τ ↦ by simpa using (hper 0 0 (τ, 1 - τ)).symm) 1
    simp only [sub_self, sub_zero] at h
    rw [h]
    exact winding_eq_of_lift (L := fun t ↦ L (t, 0, 0)) (by fun_prop) fun t ↦ hLe _
  have hn := congrArg Complex.im (hint n)
  simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero] at hn
  rw [hcore, hφa, hφb, hψa, hψb]
  simp only [Complex.sub_im, add_zero]
  linear_combination hn / (2 * π)

/-- Along the circles of a strip, a family of vectors of period one turns by one number. -/
theorem winding_circle {G : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} (hG : Continuous G)
    (hne : ∀ x, x.2 ≠ 0 → G x ≠ 0) (hper : ∀ u v w, G ((u + 1, v), w) = G ((u, v), w))
    (c v₀ : ℝ) :
    winding (fun t ↦ G ((t + c, v₀), (1, 0))) 0 1 =
      winding (fun t ↦ G ((t, 0), (1, 0))) 0 1 := by
  have h := winding_eq_of_homotopy_loop (a := 0) (b := 1)
    (H := fun τ t ↦ G ((t + τ * c, τ * v₀), (1, 0))) (by fun_prop)
    (fun τ t ↦ hne _ fun h ↦ one_ne_zero (congrArg Prod.fst h))
    (fun τ ↦ by rw [zero_add, add_comm 1 (τ * c)]; exact (hper _ _ _).symm) 1
  simpa using h

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F} {Θ : TangentBundle (𝓡 2) F → ℂ}

/-- The tangent vector of the surface given by a vector of the strip of a band. -/
def bandVector (e : ℝ × ℝ → F) (x : (ℝ × ℝ) × (ℝ × ℝ)) : TangentBundle (𝓡 2) F :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e ⟨x.1, x.2⟩

/-- The tangent vectors of a band vary continuously. -/
theorem continuous_bandVector (he : Canon.IsAnnularBand (𝓡 2) e) : Continuous (bandVector e) :=
  (he.contMDiff.continuous_tangentMap (by simp)).comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous

omit [IsManifold (𝓡 2) ∞ F] in
/-- The tangent vectors of a band have period one. -/
theorem bandVector_add_one (he : Canon.IsAnnularBand (𝓡 2) e) (u v : ℝ) (w : ℝ × ℝ) :
    bandVector e ((u + 1, v), w) = bandVector e ((u, v), w) := by
  have hshift : e = e ∘ fun q : ℝ × ℝ ↦ q + (1, 0) := funext fun q ↦ by
    simp only [comp_apply]
    rw [show q + (1, 0) = (q.1 + 1, q.2) by ext <;> simp, he.periodic]
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q + (1, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (u, v) := (hasFDerivAt_id _).add_const _
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2)
    (f := fun q : ℝ × ℝ ↦ q + (1, 0)) (g := e) ⟨(u, v), w⟩
    ((he.contMDiff _).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  rw [← hshift] at h
  refine Eq.trans ?_ h.symm
  simp only [bandVector, tangentMap, mfderiv_eq_fderiv, hd.fderiv]
  rw [show ((u, v) : ℝ × ℝ) + (1, 0) = (u + 1, v) by simp]
  rfl

/-- A coframing on the vectors of a band: continuous, nonzero on nonzero vectors and of period
one. -/
theorem IsCoframing.bandVector_props (hΘ : IsCoframing Θ) (he : Canon.IsAnnularBand (𝓡 2) e) :
    Continuous (Θ ∘ bandVector e) ∧ (∀ x, x.2 ≠ 0 → Θ (bandVector e x) ≠ 0) ∧
      ∀ u v w, Θ (bandVector e ((u + 1, v), w)) = Θ (bandVector e ((u, v), w)) := by
  refine ⟨hΘ.continuous.comp (continuous_bandVector he), fun x hx h ↦ hx ?_, fun u v w ↦ ?_⟩
  · exact (he.bijective_mfderiv x.1).1 ((hΘ.eq_zero _ _ h).trans (map_zero _).symm)
  · rw [bandVector_add_one he]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The image of a band vector under a twist along the band. -/
theorem tangentMap_twist_bandVector [T2Space F] (he : Canon.IsAnnularBand (𝓡 2) e) (n : ℤ)
    (q w : ℝ × ℝ) : tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n) (bandVector e (q, w)) =
      bandVector e (Canon.Band.shear n q, fderiv ℝ (Canon.Band.shear n) q w) := by
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2) (I'' := 𝓡 2) (f := e)
    (g := Canon.Band.twist e n) ⟨q, w⟩
    ((Canon.Band.contMDiff_twist he n _).mdifferentiableAt (by simp))
    ((he.contMDiff _).mdifferentiableAt (by simp))
  have h' := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2)
    (f := Canon.Band.shear n) (g := e) ⟨q, w⟩ ((he.contMDiff _).mdifferentiableAt (by simp))
    ((Canon.Band.contDiff_shear n).differentiable (by simp) q).mdifferentiableAt
  rw [show Canon.Band.twist e n ∘ e = e ∘ Canon.Band.shear n from
    funext (Canon.Band.twist_apply he n)] at h
  refine h.symm.trans (h'.trans ?_)
  simp only [bandVector, tangentMap, mfderiv_eq_fderiv]
  rfl

/-- The differential of the model twist. -/
theorem fderiv_shear_apply (n : ℤ) (q w : ℝ × ℝ) :
    fderiv ℝ (Canon.Band.shear n) q w = (w.1 + n * deriv Canon.Band.step q.2 * w.2, w.2) := by
  have hs : HasFDerivAt (fun p : ℝ × ℝ ↦ (n : ℝ) * Canon.Band.step p.2)
      ((n : ℝ) • (deriv Canon.Band.step q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (((Canon.Band.contDiff_step.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      hasFDerivAt_snd).const_mul (n : ℝ))
  have h : HasFDerivAt (Canon.Band.shear n) _ q := (hasFDerivAt_fst.add hs).prodMk hasFDerivAt_snd
  simp [h.fderiv, mul_assoc]

/-- The derivative of the step vanishes outside `(-1/2, 1/2)`. -/
theorem deriv_step_eq_zero {s : ℝ} (h : s < -(1 / 2) ∨ 1 / 2 < s) :
    deriv Canon.Band.step s = 0 := by
  rcases h with h | h
  · have : Canon.Band.step =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := eventually_of_mem (Iio_mem_nhds h)
      fun x hx ↦ Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hx])
    rw [this.deriv_eq, deriv_const]
  · have : Canon.Band.step =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := eventually_of_mem (Ioi_mem_nhds h)
      fun x hx ↦ Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hx])
    rw [this.deriv_eq, deriv_const]

/-- A twist by `n` turns changes the turns along a path that crosses the band once, straight and
from the side `-1` to the side `1`, by `n` times the turns along the core. -/
theorem turning_twist_crossing [T2Space F] (hΘ : IsCoframing Θ)
    (he : Canon.IsAnnularBand (𝓡 2) e) (n : ℤ) (u₀ : ℝ) :
    turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n))
        (fun t ↦ bandVector e ((u₀, t), (0, 1))) (-1) 1 =
      turning Θ (fun t ↦ bandVector e ((u₀, t), (0, 1))) (-1) 1 +
        n * turning Θ (fun t ↦ bandVector e ((t, 0), (1, 0))) 0 1 := by
  obtain ⟨hG, hne, hper⟩ := hΘ.bandVector_props he
  have hfun : (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n)) ∘
      (fun t ↦ bandVector e ((u₀, t), (0, 1))) =
      fun t ↦ (Θ ∘ bandVector e) ((u₀ + n * Canon.Band.step t, t),
        (n * deriv Canon.Band.step t, 1)) := funext fun t ↦ by
    simp [comp_apply, tangentMap_twist_bandVector he, fderiv_shear_apply, Canon.Band.shear]
  rw [turning, hfun]
  refine winding_shear hG hne hper (by
      have := Canon.Band.contDiff_step.continuous; fun_prop)
    (continuous_const.mul (Canon.Band.contDiff_step.continuous_deriv (by simp))) ?_ ?_ ?_ ?_
  · rw [Canon.Band.step, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  · rw [Canon.Band.step, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  all_goals simp [deriv_step_eq_zero (show (-1 : ℝ) < -(1 / 2) ∨ 1 / 2 < (-1 : ℝ) by norm_num),
    deriv_step_eq_zero (show (1 : ℝ) < -(1 / 2) ∨ 1 / 2 < (1 : ℝ) by norm_num)]

/-- A twist does not change the turns along a circle of its band. -/
theorem turning_twist_circle [T2Space F] (hΘ : IsCoframing Θ)
    (he : Canon.IsAnnularBand (𝓡 2) e) (n : ℤ) (c v₀ : ℝ) :
    turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n))
        (fun t ↦ bandVector e ((t + c, v₀), (1, 0))) 0 1 =
      turning Θ (fun t ↦ bandVector e ((t + c, v₀), (1, 0))) 0 1 := by
  obtain ⟨hG, hne, hper⟩ := hΘ.bandVector_props he
  have hfun : (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n)) ∘
      (fun t ↦ bandVector e ((t + c, v₀), (1, 0))) =
      fun t ↦ (Θ ∘ bandVector e) ((t + (c + n * Canon.Band.step v₀), v₀), (1, 0)) :=
    funext fun t ↦ by
      simp [comp_apply, tangentMap_twist_bandVector he, fderiv_shear_apply, Canon.Band.shear,
        add_assoc]
  rw [turning, hfun, winding_circle hG hne hper]
  exact (winding_circle hG hne hper c v₀).symm

omit [IsManifold (𝓡 2) ∞ F] in
/-- A twist is the identity on tangent vectors outside the closed middle of its band. -/
theorem tangentMap_twist_of_notMem [T2Space F] (he : Canon.IsAnnularBand (𝓡 2) e) (n : ℤ)
    {w : TangentBundle (𝓡 2) F} (hw : w.proj ∉ e '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))) :
    tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n) w = w := by
  have hclosed := ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
    (s := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))
  refine tangentMap_eq_self (eventually_of_mem (hclosed.isOpen_compl.mem_nhds hw) fun x hx ↦ ?_)
  by_cases hr : x ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    refine Canon.Band.twist_apply_of_notMem_Icc he n fun hq ↦ hx ?_
    refine ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hq⟩, ?_⟩
    have h := he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋
    rw [Int.fract_add_floor] at h
    exact h.symm
  · exact Canon.Band.twist_of_notMem hr n

/-- A twist is the identity on the turns of a path that stays off the middle of its band. -/
theorem turning_twist_of_notMem [T2Space F] (hΘ : IsCoframing Θ)
    (he : Canon.IsAnnularBand (𝓡 2) e) (n : ℤ) {σ : ℝ → TangentBundle (𝓡 2) F} {a b : ℝ}
    (hσ : Continuous σ) (hσ0 : ∀ t, (σ t).2 ≠ 0)
    (hout : ∀ t ∈ uIcc a b, (σ t).proj ∉ e '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))) :
    turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n)) σ a b = turning Θ σ a b := by
  have hinj := injective_mfderiv_of_leftInverse (Canon.Band.contMDiff_twist he n)
    (Canon.Band.contMDiff_twist he (-n)) fun x ↦ by
      rw [← Canon.Band.twist_add he, neg_add_cancel, Canon.Band.twist_zero he]
  have hΘ' := hΘ.comp_tangentMap (Canon.Band.contMDiff_twist he n) hinj
  exact winding_congr (hΘ'.continuous.comp hσ) (fun t ↦ hΘ'.ne_zero (hσ0 t))
    (hΘ.continuous.comp hσ) (fun t ↦ hΘ.ne_zero (hσ0 t))
    fun t ht ↦ congrArg Θ (tangentMap_twist_of_notMem he n (hout t ht))

/-- A path of vectors crosses the band once when run from `a` to `b`: from `p` to `q` it goes up a
fibre of the band from the height `-1` to the height `1` with vectors along the fibre, and before
and after that it stays off the middle of the band. No order of the parameters is assumed. -/
def CrossesOnce (e : ℝ × ℝ → F) (σ : ℝ → TangentBundle (𝓡 2) F) (a b : ℝ) : Prop :=
  ∃ (u₀ p q : ℝ) (v ν : ℝ → ℝ), Continuous v ∧ v p = -1 ∧ v q = 1 ∧ Continuous ν ∧
    (∀ t, ν t ≠ 0) ∧ (∀ t ∈ uIcc p q, σ t = bandVector e ((u₀, v t), (0, ν t))) ∧
    (∀ t ∈ uIcc a p, (σ t).proj ∉ e '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))) ∧
    ∀ t ∈ uIcc q b, (σ t).proj ∉ e '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))

/-- A nonvanishing real curve does not turn. -/
theorem winding_ofReal {ν : ℝ → ℝ} (hν : Continuous ν) (hν0 : ∀ t, ν t ≠ 0) (a b : ℝ) :
    winding (fun t ↦ (ν t : ℂ)) a b = 0 := by
  have hc : Continuous fun t ↦ (ν t : ℂ) := Complex.continuous_ofReal.comp hν
  have hne : ∀ t, (ν t : ℂ) ≠ 0 := fun t ↦ Complex.ofReal_ne_zero.2 (hν0 t)
  have h := winding_mul (a := a) (b := b) hc hne hc hne
  rw [winding_polar (r := fun t ↦ ν t * ν t) (θ := fun _ ↦ 0) (hν.mul hν)
    (fun t ↦ mul_self_pos.2 (hν0 t)) continuous_const fun t ↦ by simp] at h
  simp at h
  linarith

/-- A twist by `n` turns changes the turns along a path that crosses the band once, from the side
`-1` to the side `1`, by `n` times the turns along the core. -/
theorem turning_twist_of_crossing [T2Space F] (hΘ : IsCoframing Θ)
    (he : Canon.IsAnnularBand (𝓡 2) e) (n : ℤ) {σ : ℝ → TangentBundle (𝓡 2) F}
    (hσ : Continuous σ) (hσ0 : ∀ t, (σ t).2 ≠ 0) {a b : ℝ} (hcr : CrossesOnce e σ a b) :
    turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n)) σ a b =
      turning Θ σ a b + n * turning Θ (fun t ↦ bandVector e ((t, 0), (1, 0))) 0 1 := by
  obtain ⟨u₀, p, q, v, ν, hv, hvp, hvq, hν, hν0, hcross, ha, hb⟩ := hcr
  have hinj := injective_mfderiv_of_leftInverse (Canon.Band.contMDiff_twist he n)
    (Canon.Band.contMDiff_twist he (-n)) fun x ↦ by
      rw [← Canon.Band.twist_add he, neg_add_cancel, Canon.Band.twist_zero he]
  have hΘ' := hΘ.comp_tangentMap (Canon.Band.contMDiff_twist he n) hinj
  -- on the crossing the path is a multiple of the straight crossing
  have hmid : ∀ {Ψ : TangentBundle (𝓡 2) F → ℂ}, IsCoframing Ψ →
      turning Ψ σ p q = turning Ψ (fun t ↦ bandVector e ((u₀, t), (0, 1))) (-1) 1 := by
    intro Ψ hΨ
    obtain ⟨hG, hne, -⟩ := hΨ.bandVector_props he
    have hsmul : ∀ (x : ℝ × ℝ) (c : ℝ), Ψ (bandVector e (x, (0, c))) =
        (c : ℂ) * Ψ (bandVector e (x, (0, 1))) := fun x c ↦ by
      rw [← Complex.real_smul, show ((0, c) : ℝ × ℝ) = c • (0, 1) by simp]
      exact (congrArg (fun u ↦ Ψ ⟨e x, u⟩) ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x).map_smul _ _)).trans
        (hΨ.map_smul _ _ _)
    have hc : Continuous fun t ↦ Ψ (bandVector e ((u₀, t), (0, 1))) :=
      hG.comp (f := fun t : ℝ ↦ ((u₀, t), ((0 : ℝ), (1 : ℝ)))) (by fun_prop)
    have hc0 : ∀ t, Ψ (bandVector e ((u₀, t), (0, 1))) ≠ 0 := fun t ↦
      hne _ fun h ↦ one_ne_zero (congrArg Prod.snd h)
    have hνc : Continuous fun t ↦ (ν t : ℂ) := Complex.continuous_ofReal.comp hν
    have hν0' : ∀ t, (ν t : ℂ) ≠ 0 := fun t ↦ Complex.ofReal_ne_zero.2 (hν0 t)
    have h := winding_congr (a := p) (b := q) (hΨ.continuous.comp hσ)
      (fun t ↦ hΨ.ne_zero (hσ0 t))
      (δ := fun t ↦ (ν t : ℂ) * Ψ (bandVector e ((u₀, v t), (0, 1))))
      (hνc.mul (hc.comp hv)) (fun t ↦ mul_ne_zero (hν0' t) (hc0 _))
      fun t ht ↦ by rw [comp_apply, hcross t ht, hsmul]
    rw [turning, h, winding_mul (δ := fun t ↦ Ψ (bandVector e ((u₀, v t), (0, 1)))) hνc hν0'
      (hc.comp hv) (fun t ↦ hc0 _), winding_ofReal hν hν0, zero_add,
      winding_comp (γ := fun t ↦ Ψ (bandVector e ((u₀, t), (0, 1)))) hc hc0 hv, hvp, hvq]
    rfl
  have h1 := turning_twist_of_notMem hΘ he n hσ hσ0 ha
  have h2 := turning_twist_of_notMem hΘ he n hσ hσ0 hb
  have h3 := (hmid hΘ').trans ((turning_twist_crossing hΘ he n u₀).trans
    (congrArg (· + _) (hmid hΘ).symm))
  simp only [turning] at h1 h2 h3 ⊢
  linarith [winding_add (γ := (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n)) ∘ σ) (a := a)
      (b := p) (c := b),
    winding_add (γ := (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Canon.Band.twist e n)) ∘ σ) (a := p)
      (b := q) (c := b),
    winding_add (γ := Θ ∘ σ) (a := a) (b := p) (c := b),
    winding_add (γ := Θ ∘ σ) (a := p) (b := q) (c := b)]

end CobordismLow
