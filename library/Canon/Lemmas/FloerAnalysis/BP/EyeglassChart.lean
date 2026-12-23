/-
A chart of a surface about two circles joined by an arc, crossing curves running along radii.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.Manifold.ImmersionInjOn

/-!
# Charts about two circles joined by an arc

Two disjoint circles of a compact Riemann surface and an arc between them have a neighbourhood
which is the smooth image of a neighbourhood of two round circles of radius `1 / 4` about `0` and
`1` and of the segment between them.  The arc is the segment, and a closed set which meets the
circles in finitely many crossing curves and misses the arc is met along short radii only.

## Main definitions

* `FloerAnalysis.BP.rayPoint`: the points of the radii.

## Main results

* `FloerAnalysis.BP.exists_eyeglassChart`: the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Bundle Complex

noncomputable section

namespace FloerAnalysis.BP

/-- The point at distance `1 / 4 + t` from `w` in the direction of angle `r`. -/
def rayPoint (w : ℂ) (r t : ℝ) : ℂ :=
  w + ((1 / 4 + t : ℝ) : ℂ) * exp (r * I)

theorem continuous_rayPoint (w : ℂ) (r : ℝ) : Continuous (rayPoint w r) :=
  continuous_const.add ((continuous_ofReal.comp (continuous_const.add continuous_id)).mul
    continuous_const)

theorem norm_rayPoint_sub (w : ℂ) (r : ℝ) {t : ℝ} (ht : -(1 / 4) ≤ t) :
    ‖rayPoint w r t - w‖ = 1 / 4 + t := by
  rw [rayPoint, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- The two circles and the segment between them. -/
def eyeglass : Set ℂ :=
  Metric.sphere 0 (1 / 4) ∪ Metric.sphere 1 (1 / 4) ∪ Complex.ofReal '' Icc (1 / 4) (3 / 4)

theorem isCompact_eyeglass : IsCompact eyeglass :=
  ((isCompact_sphere _ _).union (isCompact_sphere _ _)).union
    (isCompact_Icc.image continuous_ofReal)

theorem rayPoint_zero_mem (w : ℂ) (r : ℝ) (hw : w = 0 ∨ w = 1) : rayPoint w r 0 ∈ eyeglass := by
  have h : ‖rayPoint w r 0 - w‖ = 1 / 4 := by
    rw [norm_rayPoint_sub w r (by norm_num)]; norm_num
  rcases hw with rfl | rfl
  · exact Or.inl (Or.inl (by simpa [mem_sphere_iff_norm] using h))
  · exact Or.inl (Or.inr (by simpa [mem_sphere_iff_norm] using h))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

omit [RiemannSurface S] [CompactSpace S] in
/-- An injective differential of a map from the plane to a surface is bijective. -/
theorem bijective_mfderiv_of_injective {Φ : ℂ → S} {z : ℂ}
    (h : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z)) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z) := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z := ⟨_, rfl⟩
  have hs : Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (by rw [hL]; exact h)
  exact ⟨h, by rw [hL] at hs; exact hs⟩

omit [CompactSpace S] in
/-- The differential along the imaginary direction of a map which is a collar near the real
point `x₀` gives the field by which the strip continues the map. -/
theorem exists_stripPiece {Φ : ℂ → S} {x₀ : ℝ} (hΦ : ∀ᶠ z in 𝓝 (x₀ : ℂ),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ z)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (x₀ : ℂ))) {σ : ℝ → S}
    (hσ : ∀ᶠ t : ℝ in 𝓝 x₀, Φ (t : ℂ) = σ t) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S ∞, (x₀ : ℂ) ∈ e.source ∧
      EqOn Φ e e.source ∧ σ x₀ ∈ e.target ∧
      curveVelocity σ x₀ = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (x₀ : ℂ) : ℂ →L[ℝ] ℂ) (1 : ℂ) ∧
      (pushField e I (σ x₀) : ℂ) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (x₀ : ℂ) : ℂ →L[ℝ] ℂ) I := by
  obtain ⟨e, he0, he⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ (x₀ : ℂ) :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      hΦ (bijective_mfderiv_of_injective hinj)
  have h0 : Φ (x₀ : ℂ) = σ x₀ := hσ.self_of_nhds
  have he' : e (x₀ : ℂ) = σ x₀ := (he he0).symm.trans h0
  refine ⟨e, he0, he, he' ▸ e.map_source he0, ?_, ?_⟩
  · refine (curveVelocity_congr hσ).symm.trans (curveVelocity_comp (g := fun t : ℝ => (t : ℂ))
      (hΦ.self_of_nhds.mdifferentiableAt (by simp)) ?_)
    exact ofRealCLM.hasDerivAt
  · show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm (σ x₀)) : ℂ →L[ℝ] ℂ) I = _
    refine (congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w : ℂ →L[ℝ] ℂ) I)
      (show e.symm (σ x₀) = (x₀ : ℂ) from he' ▸ e.left_inv he0)).trans ?_
    exact DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq
      (f := Φ) (f₁ := e) (eventuallyEq_of_mem (e.open_source.mem_nhds he0)
        fun z hz => (he hz).symm)) I

/-- **The chart.**  Let `γ₀`, `γ₁` be disjoint closed curves, `σ` an arc on `[1/4, 3/4]` from
`γ₀ 0` to `γ₁ π`, leaving the first to the left and reaching the second from the left, and `B` a
closed set off the arc which meets the two circles only along the curves `b₀ i`, `b₁ i`, which
leave them to the left.  Then an open neighbourhood `W` of the eyeglass maps smoothly, injectively
and with injective differential into a given neighbourhood `O` of the circles and the arc, the
round circles going to the curves, the segment to the arc, and `W` meets the preimage of `B` only
along the radii of the crossings, on which the map is the crossing curve. -/
theorem exists_eyeglassChart {γ₀ γ₁ σ : ℝ → S}
    (h₀ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ₀) (hper₀ : Periodic γ₀ (2 * Real.pi))
    (hne₀ : ∀ s, curveVelocity γ₀ s ≠ 0)
    (hinj₀ : ∀ s t, γ₀ s = γ₀ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ₁) (hper₁ : Periodic γ₁ (2 * Real.pi))
    (hne₁ : ∀ s, curveVelocity γ₁ s ≠ 0)
    (hinj₁ : ∀ s t, γ₁ s = γ₁ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hd : Disjoint (range γ₀) (range γ₁))
    (hσ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ σ) (hσinj : InjOn σ (Icc (1 / 4) (3 / 4)))
    (hσne : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), curveVelocity σ x ≠ 0)
    (hσ₀ : σ (1 / 4) = γ₀ 0) (hσ₁ : σ (3 / 4) = γ₁ Real.pi)
    (hσint : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4), σ x ∉ range γ₀ ∪ range γ₁)
    (hs₀ : 0 < signedArea (curveVelocity γ₀ 0) (curveVelocity σ (1 / 4)))
    (hs₁ : signedArea (curveVelocity γ₁ Real.pi) (curveVelocity σ (3 / 4)) < 0)
    {O : Set S} (hO : IsOpen O) (hO₀ : range γ₀ ⊆ O) (hO₁ : range γ₁ ⊆ O)
    (hOσ : σ '' Icc (1 / 4) (3 / 4) ⊆ O)
    {B : Set S} (hB : IsClosed B) (hBσ : Disjoint B (σ '' Icc (1 / 4) (3 / 4)))
    {ι₀ ι₁ : Type} [Finite ι₀] [Finite ι₁] {b₀ : ι₀ → ℝ → S} {b₁ : ι₁ → ℝ → S}
    {r₀ : ι₀ → ℝ} {r₁ : ι₁ → ℝ}
    (hb₀ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (b₀ i)) (hb₀0 : ∀ i, b₀ i 0 = γ₀ (r₀ i))
    (hc₀ : ∀ i, 0 < signedArea (curveVelocity γ₀ (r₀ i)) (curveVelocity (b₀ i) 0))
    (hdis₀ : Pairwise fun i j => b₀ i 0 ≠ b₀ j 0) (hbB₀ : ∀ i, ∀ᶠ t in 𝓝 0, b₀ i t ∈ B)
    (hcov₀ : ∀ p ∈ B ∩ range γ₀, ∃ i, b₀ i 0 = p ∧
      ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ B → x ∈ b₀ i '' Ioo (-δ) δ)
    (hb₁ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (b₁ i)) (hb₁0 : ∀ i, b₁ i 0 = γ₁ (r₁ i))
    (hc₁ : ∀ i, 0 < signedArea (curveVelocity γ₁ (r₁ i)) (curveVelocity (b₁ i) 0))
    (hdis₁ : Pairwise fun i j => b₁ i 0 ≠ b₁ j 0) (hbB₁ : ∀ i, ∀ᶠ t in 𝓝 0, b₁ i t ∈ B)
    (hcov₁ : ∀ p ∈ B ∩ range γ₁, ∃ i, b₁ i 0 = p ∧
      ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ B → x ∈ b₁ i '' Ioo (-δ) δ) :
    ∃ (W : Set ℂ) (Φ : ℂ → S), IsOpen W ∧ eyeglass ⊆ W ∧ InjOn Φ W ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ W ∧
      (∀ z ∈ W, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z)) ∧ Φ '' W ⊆ O ∧
      (∀ s, Φ (rayPoint 0 s 0) = γ₀ s) ∧ (∀ s, Φ (rayPoint 1 s 0) = γ₁ s) ∧
      (∀ᶠ x : ℝ in 𝓝ˢ (Icc (1 / 4) (3 / 4)), (x : ℂ) ∈ W ∧ Φ x = σ x) ∧
      (∀ i, rayPoint 0 (r₀ i) (1 / 20) ∉ W) ∧ (∀ i, rayPoint 1 (r₁ i) (1 / 20) ∉ W) ∧
      (∀ i, ∀ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), rayPoint 0 (r₀ i) t ∈ W →
        Φ (rayPoint 0 (r₀ i) t) = b₀ i t ∧ b₀ i t ∈ B) ∧
      (∀ i, ∀ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), rayPoint 1 (r₁ i) t ∈ W →
        Φ (rayPoint 1 (r₁ i) t) = b₁ i t ∧ b₁ i t ∈ B) ∧
      ∀ z ∈ W, Φ z ∈ B → (∃ i, ∃ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), z = rayPoint 0 (r₀ i) t) ∨
        ∃ i, ∃ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), z = rayPoint 1 (r₁ i) t := by
  -- the two collars, with the arc as one more crossing curve
  have hvelσ : ∀ (a c : ℝ) (t : ℝ), HasDerivAt (fun t : ℝ => a + c * t) c t := fun a c t => by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  have hvsmul : ∀ (a c : ℝ),
      curveVelocity (fun t => σ (a + c * t)) 0 = c • curveVelocity σ a := fun a c => by
    have hd' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (σ ∘ fun t : ℝ => a + c * t) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ (a + c * 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a + c * t) 0 (1 : ℝ)) :=
      mfderiv_comp_apply 0 (hσ.mdifferentiableAt (by simp))
        (hvelσ a c 0).differentiableAt.mdifferentiableAt _
    rw [mfderiv_eq_fderiv, (hvelσ a c 0).hasFDerivAt.fderiv] at hd'
    refine hd'.trans ?_
    rw [show a + c * 0 = a by ring]
    show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ a : ℝ →L[ℝ] ℂ) ((1 : ℝ) • c) = c • _
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ a := ⟨_, rfl⟩
    rw [← hL, one_smul, show curveVelocity σ a = L 1 by rw [hL]; rfl]
    exact (congrArg L (mul_one c).symm).trans (L.map_smul c 1)
  have harea : ∀ (u v : ℂ) (c : ℝ), signedArea u (c • v) = c * signedArea u v := fun u v c => by
    simp [signedArea]; ring
  have hareaL : ∀ (u v : ℂ) (c : ℝ), signedArea (c • u) v = c * signedArea u v := fun u v c => by
    simp [signedArea]; ring
  have hswap : ∀ u v : ℂ, signedArea u v = -signedArea v u := fun u v => by
    simp [signedArea]; ring
  have hσB : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), σ x ∉ B := fun x hx h =>
    disjoint_left.1 hBσ h ⟨x, hx, rfl⟩
  obtain ⟨C₀, hC₀, hC₀c, hC₀inj, hC₀d, hC₀b⟩ := exists_collar h₀ hper₀ hne₀ hinj₀
    (b := fun o : Option ι₀ => o.elim (fun t => σ (1 / 4 + 1 * t)) b₀)
    (r := fun o => o.elim 0 r₀)
    (fun o => o.casesOn (hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)
      hb₀)
    (fun o => o.casesOn (by simpa using hσ₀) hb₀0)
    (fun o => o.casesOn (by
      show 0 < signedArea _ (curveVelocity (fun t => σ (1 / 4 + 1 * t)) 0)
      rw [hvsmul, harea, one_mul]
      exact hs₀) hc₀)
    (fun o o' h => by
      rcases o with _ | i <;> rcases o' with _ | j
      · exact absurd rfl h
      · intro e
        exact hσB (1 / 4) (left_mem_Icc.2 (by norm_num))
          (by have h' := (hbB₀ j).self_of_nhds
              rw [show b₀ j 0 = σ (1 / 4) by simpa using e.symm] at h'
              exact h')
      · intro e
        exact hσB (1 / 4) (left_mem_Icc.2 (by norm_num))
          (by have h' := (hbB₀ i).self_of_nhds
              rw [show b₀ i 0 = σ (1 / 4) by simpa using e] at h'
              exact h')
      · exact hdis₀ fun e => h (congrArg some e))
  obtain ⟨C₁, hC₁, hC₁c, hC₁inj, hC₁d, hC₁b⟩ := exists_collar h₁ hper₁ hne₁ hinj₁
    (b := fun o : Option ι₁ => o.elim (fun t => σ (3 / 4 + (-1) * t)) b₁)
    (r := fun o => o.elim Real.pi r₁)
    (fun o => o.casesOn (hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)
      hb₁)
    (fun o => o.casesOn (by simpa using hσ₁) hb₁0)
    (fun o => o.casesOn (by
      show 0 < signedArea _ (curveVelocity (fun t => σ (3 / 4 + (-1) * t)) 0)
      rw [hvsmul, harea]
      show 0 < -1 * signedArea (curveVelocity γ₁ Real.pi) _
      linarith) hc₁)
    (fun o o' h => by
      rcases o with _ | i <;> rcases o' with _ | j
      · exact absurd rfl h
      · intro e
        exact hσB (3 / 4) (right_mem_Icc.2 (by norm_num))
          (by have h' := (hbB₁ j).self_of_nhds
              rw [show b₁ j 0 = σ (3 / 4) by simpa using e.symm] at h'
              exact h')
      · intro e
        exact hσB (3 / 4) (right_mem_Icc.2 (by norm_num))
          (by have h' := (hbB₁ i).self_of_nhds
              rw [show b₁ i 0 = σ (3 / 4) by simpa using e] at h'
              exact h')
      · exact hdis₁ fun e => h (congrArg some e))
  set Φ₁ : ℂ → S := fun z => C₁ (z - 1)
  have hΦ₁at : ∀ z : ℂ, z ≠ 1 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ₁ z := fun z hz =>
    (hC₁.contMDiffAt (isOpen_compl_singleton.mem_nhds (sub_ne_zero.2 hz))).comp z
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  have hΦ₁d : ∀ z ∈ Metric.sphere (1 : ℂ) (1 / 4),
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₁ z) := fun z hz => by
    have hz' : z - 1 ∈ Metric.sphere (0 : ℂ) (1 / 4) := by
      simpa [mem_sphere_iff_norm] using hz
    have hz1 : z - 1 ≠ 0 := fun h => by simp [h] at hz'
    have hsub : HasFDerivAt (fun z : ℂ => z - 1) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const 1
    have hc := mfderiv_comp z
      ((hC₁.contMDiffAt (isOpen_compl_singleton.mem_nhds hz1)).mdifferentiableAt (by simp))
      hsub.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv (f := fun z : ℂ => z - 1), hsub.fderiv] at hc
    intro x y hxy
    refine hC₁d _ hz' ?_
    have e := DFunLike.congr_fun hc x
    have e' := DFunLike.congr_fun hc y
    exact e.symm.trans (hxy.trans e')
  -- the arc near its two ends
  have hev₀ : ∀ᶠ x : ℝ in 𝓝 (1 / 4 : ℝ), C₀ (x : ℂ) = σ x := by
    have h : Tendsto (fun x : ℝ => x - 1 / 4) (𝓝 (1 / 4)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
    filter_upwards [h.eventually (hC₀b none)] with x hx
    simpa using hx
  have hev₁ : ∀ᶠ x : ℝ in 𝓝 (3 / 4 : ℝ), Φ₁ (x : ℂ) = σ x := by
    have h : Tendsto (fun x : ℝ => 3 / 4 - x) (𝓝 (3 / 4)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
    filter_upwards [h.eventually (hC₁b none)] with x hx
    simp only [Option.elim_none, exp_pi_mul_I] at hx
    refine Eq.trans ?_ (hx.trans (congrArg σ (by ring)))
    show C₁ _ = C₁ _
    congr 1
    push_cast
    ring
  have hq₀ : ((1 / 4 : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 4) := by
    rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg (by norm_num)]
  have hq₁ : ((3 / 4 : ℝ) : ℂ) ∈ Metric.sphere (1 : ℂ) (1 / 4) := by
    rw [mem_sphere_iff_norm, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, ← ofReal_sub, norm_real]
    norm_num
  have hC₀at : ∀ z : ℂ, z ≠ 0 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C₀ z := fun z hz =>
    hC₀.contMDiffAt (isOpen_compl_singleton.mem_nhds hz)
  obtain ⟨e₀, he₀0, he₀, he₀t, hv₀, hY₀⟩ := exists_stripPiece
    (eventually_of_mem (isOpen_compl_singleton.mem_nhds (by norm_num)) hC₀at) (hC₀d _ hq₀) hev₀
  obtain ⟨e₁, he₁0, he₁, he₁t, hv₁, hY₁⟩ := exists_stripPiece
    (eventually_of_mem (isOpen_compl_singleton.mem_nhds (by norm_num [ofReal_ofNat])) hΦ₁at)
    (hΦ₁d _ hq₁) hev₁
  -- the field across the arc, which runs backwards along the curve `τ`
  set τ : ℝ → S := fun u => σ (1 + (-1) * u) with hτdef
  have hτ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ τ :=
    hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hτv : ∀ u, curveVelocity τ u = -curveVelocity σ (1 + (-1) * u) := fun u => by
    have hd' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (σ ∘ fun t : ℝ => 1 + (-1) * t) u (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ (1 + (-1) * u)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 1 + (-1) * t) u (1 : ℝ)) :=
      mfderiv_comp_apply u (hσ.mdifferentiableAt (by simp))
        (hvelσ 1 (-1) u).differentiableAt.mdifferentiableAt _
    rw [mfderiv_eq_fderiv, (hvelσ 1 (-1) u).hasFDerivAt.fderiv] at hd'
    refine hd'.trans ?_
    show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ (1 + (-1) * u) : ℝ →L[ℝ] ℂ) ((1 : ℝ) • (-1 : ℝ)) = _
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ (1 + (-1) * u) := ⟨_, rfl⟩
    rw [← hL, one_smul, show curveVelocity σ (1 + (-1) * u) = L 1 by rw [hL]; rfl]
    exact L.map_neg 1
  have hP : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), 1 + (-1) * u ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  set Y : Bool → (p : S) → TangentSpace 𝓘(ℝ, ℂ) p := fun j =>
    pushField (bif j then e₁ else e₀) I with hYdef
  set T : Bool → Set S := fun j => (bif j then e₁ else e₀).target with hTdef
  set q : Bool → ℝ := fun j => bif j then 3 / 4 else 1 / 4 with hqdef
  have hqI : ∀ j, q j ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun j => by cases j <;> norm_num [hqdef]
  have hqT : ∀ j, σ (q j) ∈ T j := fun j => by cases j <;> assumption
  have hsign : ∀ j, 0 < signedArea (-curveVelocity σ (q j)) (Y j (σ (q j)) : ℂ) := fun j => by
    have hdv : ∀ (L : ℂ →L[ℝ] ℂ) (γ' : ℂ) (k : ℝ), γ' = L (k • I) →
        signedArea (-L 1) (L I) * k = signedArea γ' (L 1) := fun L γ' k h => by
      rw [h, map_smul, hareaL, show -L 1 = (-1 : ℝ) • L 1 by simp, hareaL, hswap (L I) (L 1)]
      ring
    cases j
    · have hg : HasDerivAt (fun s : ℝ => ((1 / 4 : ℝ) : ℂ) * exp (s * I))
          (((1 / 4 : ℝ)) • I) 0 := by
        refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I).cexp.const_mul _).congr_deriv ?_
        simp [real_smul]
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C₀
          ((fun s : ℝ => ((1 / 4 : ℝ) : ℂ) * exp (s * I)) 0) :=
        (hC₀at _ (mul_ne_zero (by norm_num) (exp_ne_zero _))).mdifferentiableAt (by simp)
      have h := curveVelocity_comp (g := fun s : ℝ => ((1 / 4 : ℝ) : ℂ) * exp (s * I)) hmd hg
      have hpt : ((1 / 4 : ℝ) : ℂ) * exp (((0 : ℝ) : ℂ) * I) = ((1 / 4 : ℝ) : ℂ) := by simp
      have h' := ((curveVelocity_congr (Eventually.of_forall hC₀c)).symm.trans h).trans
        (congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C₀ w : ℂ →L[ℝ] ℂ) ((1 / 4 : ℝ) • I)) hpt)
      show 0 < signedArea (-curveVelocity σ (1 / 4)) (pushField e₀ I (σ (1 / 4)) : ℂ)
      obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ,
          L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C₀ ((1 / 4 : ℝ) : ℂ) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = pushField e₀ I (σ (1 / 4)) := ⟨_, rfl⟩
      have h1 : curveVelocity σ (1 / 4) = L 1 := by rw [hL]; exact hv₀
      have h2 : y = L I := by rw [hy, hL]; exact hY₀
      have h3 := hdv L (curveVelocity γ₀ 0) (1 / 4) (by rw [hL]; exact h')
      rw [← hy, h1, h2]
      rw [h1] at hs₀
      linarith
    · have hg : HasDerivAt (fun s : ℝ => 1 + ((1 / 4 : ℝ) : ℂ) * exp (s * I))
          ((-(1 / 4) : ℝ) • I) Real.pi := by
        refine (((((hasDerivAt_id Real.pi).ofReal_comp).mul_const I).cexp.const_mul
          ((1 / 4 : ℝ) : ℂ)).const_add 1).congr_deriv ?_
        simp [real_smul, exp_pi_mul_I]
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₁
          ((fun s : ℝ => 1 + ((1 / 4 : ℝ) : ℂ) * exp (s * I)) Real.pi) :=
        (hΦ₁at _ fun e => (mul_ne_zero (by norm_num) (exp_ne_zero _))
          (add_left_cancel (e.trans (add_zero 1).symm))).mdifferentiableAt (by simp)
      have h := curveVelocity_comp
        (g := fun s : ℝ => 1 + ((1 / 4 : ℝ) : ℂ) * exp (s * I)) hmd hg
      have hpt : (1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * exp ((Real.pi : ℂ) * I) = ((3 / 4 : ℝ) : ℂ) := by
        rw [exp_pi_mul_I]; push_cast; ring
      have h' := ((curveVelocity_congr (f := Φ₁ ∘ fun s : ℝ => 1 + ((1 / 4 : ℝ) : ℂ) * exp (s * I))
        (Eventually.of_forall fun s => by
          show C₁ _ = γ₁ s
          rw [add_sub_cancel_left]; exact hC₁c s)).symm.trans h).trans
        (congrArg (fun w =>
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₁ w : ℂ →L[ℝ] ℂ) ((-(1 / 4) : ℝ) • I)) hpt)
      show 0 < signedArea (-curveVelocity σ (3 / 4)) (pushField e₁ I (σ (3 / 4)) : ℂ)
      obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ,
          L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₁ ((3 / 4 : ℝ) : ℂ) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = pushField e₁ I (σ (3 / 4)) := ⟨_, rfl⟩
      have h1 : curveVelocity σ (3 / 4) = L 1 := by rw [hL]; exact hv₁
      have h2 : y = L I := by rw [hy, hL]; exact hY₁
      have h3 := hdv L (curveVelocity γ₁ Real.pi) (-(1 / 4)) (by rw [hL]; exact h')
      rw [← hy, h1, h2]
      rw [h1] at hs₁
      linarith
  have hY : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun p => (⟨p, Y j p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) (T j) := fun j =>
    contMDiffOn_pushField _ _
  have hTo : ∀ j, IsOpen (T j) := fun j => (bif j then e₁ else e₀).open_target
  have hgoodY : ∀ j, ∀ᶠ p in 𝓝 (σ (q j)), ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), τ u = p →
      0 < signedArea (curveVelocity τ u) (Y j p) := fun j => by
    set Bad : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4) \
      interior {u | 0 < signedArea (curveVelocity τ u) (Y j (τ u))}
    have hBad : σ (q j) ∉ τ '' Bad := by
      rintro ⟨u, ⟨hu, hu'⟩, e⟩
      refine hu' (mem_interior_iff_mem_nhds.2 ?_)
      have he := hσinj (hP u hu) (hqI j) e
      refine eventually_signedArea_pos hτ (hTo j) (hY j) (e ▸ hqT j) ?_
      rw [hτv, he]
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = Y j (τ u) := ⟨_, rfl⟩
      rw [← hy, show y = (Y j (σ (q j)) : ℂ) by rw [hy, e]]
      exact hsign j
    filter_upwards [((isCompact_Icc.diff isOpen_interior).image
      hτ.continuous).isClosed.isOpen_compl.mem_nhds hBad] with p hp u hu hup
    subst hup
    by_contra h
    exact hp ⟨u, ⟨hu, fun h' => h (interior_subset h' : _)⟩, rfl⟩
  have hne01 : σ (q false) ≠ σ (q true) := fun e => by
    have := hσinj (hqI false) (hqI true) e
    norm_num [hqdef] at this
  obtain ⟨V₀, V₁, hV₀o, hV₁o, hV₀, hV₁, hV⟩ := t2_separation hne01
  choose K hKn hKc hKs using fun j => exists_mem_nhds_isClosed_subset
    (inter_mem (inter_mem
      ((show IsOpen (bif j then V₁ else V₀) by cases j <;> assumption).mem_nhds
        (show σ (q j) ∈ (bif j then V₁ else V₀) by cases j <;> assumption))
      ((hTo j).mem_nhds (hqT j))) (hgoodY j))
  obtain ⟨X, hX, hXpos, hXK⟩ := exists_curveField hτ isCompact_Icc
    (fun u hu => by rw [hτv, neg_ne_zero]; exact hσne _ (hP u hu))
    (fun u hu v hv e => by rw [hτv, hτv, hσinj (hP u hu) (hP v hv) e]) hKc
    (fun i j hij => by
      cases i <;> cases j
      · exact absurd rfl hij
      · exact hV.mono (fun p hp => (hKs false hp).1.1) fun p hp => (hKs true hp).1.1
      · exact hV.symm.mono (fun p hp => (hKs true hp).1.1) fun p hp => (hKs false hp).1.1
      · exact absurd rfl hij)
    hTo (fun j p hp => (hKs j hp).1.2) hY fun j u hu huK => (hKs j huK).2 u hu rfl
  obtain ⟨Θ, hΘ, hΘ0, hΘint, -, -, -, huniq⟩ := exists_contMDiff_flow hX isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ)))
    (fun p hp => absurd (mem_univ p) hp)
  set Φm : ℂ → S := fun z => Θ z.im (σ z.re)
  have hΦm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φm :=
    hΘ.comp (imCLM.contDiff.contMDiff.prodMk (hσ.comp reCLM.contDiff.contMDiff))
  -- the strip continues the collars
  have hagree : ∀ (e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S ∞) (G : ℂ → S) (j : Bool),
      Y j = pushField e I → ((q j : ℝ) : ℂ) ∈ e.source → EqOn G e e.source →
      (∀ᶠ x : ℝ in 𝓝 (q j), G (x : ℂ) = σ x) → ∀ᶠ z in 𝓝 ((q j : ℝ) : ℂ), G z = Φm z := by
    intro e G j hYj he0 he hev
    have heq : e ((q j : ℝ) : ℂ) = σ (q j) := (he he0).symm.trans hev.self_of_nhds
    have hflow := eventually_flow_eq_pushField huniq e (v := I)
      (inter_mem (e.open_source.mem_nhds he0)
        ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds he0)).continuousAt
          |>.preimage_mem_nhds (show K j ∈ 𝓝 (e ((q j : ℝ) : ℂ)) by rw [heq]; exact hKn j)))
      inter_subset_left fun z hz => (hXK j _ hz.2).trans (congrFun hYj _)
    have hre : Tendsto (fun z : ℂ => z.re) (𝓝 ((q j : ℝ) : ℂ)) (𝓝 (q j)) := by
      simpa using continuous_re.tendsto ((q j : ℝ) : ℂ)
    have hpair : Tendsto (fun z : ℂ => ((z.re : ℂ), z.im)) (𝓝 ((q j : ℝ) : ℂ))
        (𝓝 (((q j : ℝ) : ℂ), 0)) := by
      simpa using ((continuous_ofReal.comp continuous_re).prodMk continuous_im).tendsto
        ((q j : ℝ) : ℂ)
    filter_upwards [hre.eventually hev, hpair.eventually hflow,
      (hre.eventually (continuous_ofReal.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds he0))), e.open_source.mem_nhds he0] with z h1 h2 h3 h4
    show G z = Θ z.im (σ z.re)
    rw [← h1, he h3, h2, he h4]
    simp [real_smul, re_add_im]
  obtain ⟨ρ, hρ, hρ₀⟩ := Metric.eventually_nhds_iff.1 (hagree e₀ C₀ false rfl he₀0 he₀ hev₀)
  obtain ⟨ρ', hρ', hρ₁⟩ := Metric.eventually_nhds_iff.1 (hagree e₁ Φ₁ true rfl he₁0 he₁ hev₁)
  obtain ⟨ε, hε, hε8, hερ, hερ'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ε ≤ ρ / 4 ∧ ε ≤ ρ' / 4 :=
    ⟨min (1 / 8) (min (ρ / 4) (ρ' / 4)), lt_min (by norm_num) (lt_min (by linarith) (by linarith)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  classical
  set Φ : ℂ → S := fun z =>
    if ‖z‖ < 1 / 4 + ε then C₀ z else if ‖z - 1‖ < 1 / 4 + ε then Φ₁ z else Φm z with hΦdef
  set A₀ : Set ℂ := {z | ‖z‖ < 1 / 4 + ε} \ {0}
  set A₁ : Set ℂ := {z | ‖z - 1‖ < 1 / 4 + ε} \ {1}
  set M : Set ℂ := {z | 1 / 4 - ε < z.re ∧ z.re < 3 / 4 + ε ∧ |z.im| < ε}
  have hA₀o : IsOpen A₀ := (isOpen_lt continuous_norm continuous_const).sdiff isClosed_singleton
  have hA₁o : IsOpen A₁ :=
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).sdiff
      isClosed_singleton
  have hMo : IsOpen M := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const))
  have hΦA₀ : ∀ z ∈ A₀, Φ z = C₀ z := fun z hz => if_pos hz.1
  have hfar : ∀ z : ℂ, ‖z - 1‖ < 1 / 4 + ε → ¬ ‖z‖ < 1 / 4 + ε := fun z h h' => by
    have h1 := norm_sub_le z (z - 1)
    rw [sub_sub_cancel, norm_one] at h1
    linarith
  have hΦA₁ : ∀ z ∈ A₁, Φ z = Φ₁ z := fun z hz => (if_neg (hfar z hz.1)).trans (if_pos hz.1)
  have hΦM : ∀ z ∈ M, Φ z = Φm z := fun z ⟨hz1, hz2, hz3⟩ => by
    have hdist : ∀ c : ℝ, |z.re - c| < ε → dist z (c : ℂ) < 4 * ε := fun c hc => by
      rw [dist_eq_norm]
      have := norm_le_abs_re_add_abs_im (z - c)
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at this
      linarith
    simp only [hΦdef]
    split_ifs with h h'
    · refine hρ₀ (lt_of_lt_of_le (hdist _ (abs_lt.2 ⟨?_, ?_⟩)) (by linarith))
      · norm_num [hqdef]; linarith
      · norm_num [hqdef]; linarith [re_le_norm z]
    · refine hρ₁ (lt_of_lt_of_le (hdist _ (abs_lt.2 ⟨?_, ?_⟩)) (by linarith))
      · have h2 := re_le_norm (1 - z)
        rw [norm_sub_rev] at h2
        simp only [sub_re, one_re] at h2
        norm_num [hqdef]; linarith
      · norm_num [hqdef]; linarith
    · rfl
  have hX₀ : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 4), z ∈ A₀ := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨show ‖z‖ < _ by linarith, fun h => by simp [show z = 0 from h] at hz⟩
  have hX₁ : ∀ z ∈ Metric.sphere (1 : ℂ) (1 / 4), z ∈ A₁ := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    exact ⟨show ‖z - 1‖ < _ by linarith, fun h => by simp [show z = 1 from h] at hz⟩
  have hXm : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), (x : ℂ) ∈ M := fun x hx =>
    ⟨by simp; linarith [hx.1], by simp; linarith [hx.2], by simpa using hε⟩
  have hW1 : ∀ z ∈ A₀ ∪ A₁ ∪ M, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ z := by
    rintro z ((hz | hz) | hz)
    · exact (hC₀at z hz.2).congr_of_eventuallyEq (eventuallyEq_of_mem (hA₀o.mem_nhds hz) hΦA₀)
    · exact (hΦ₁at z hz.2).congr_of_eventuallyEq (eventuallyEq_of_mem (hA₁o.mem_nhds hz) hΦA₁)
    · exact (hΦm z).congr_of_eventuallyEq (eventuallyEq_of_mem (hMo.mem_nhds hz) hΦM)
  have hsub : eyeglass ⊆ A₀ ∪ A₁ ∪ M := by
    rintro z ((hz | hz) | ⟨x, hx, rfl⟩)
    · exact Or.inl (Or.inl (hX₀ z hz))
    · exact Or.inl (Or.inr (hX₁ z hz))
    · exact Or.inr (hXm x hx)
  have hderiv : ∀ z ∈ eyeglass, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z) := by
    have key : ∀ {G : ℂ → S} {A : Set ℂ} {z : ℂ}, IsOpen A → z ∈ A → EqOn Φ G A →
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z) →
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z) := fun {G A z} hA hz he hi => by
      rw [(eventuallyEq_of_mem (hA.mem_nhds hz) he).mfderiv_eq]; exact hi
    rintro z ((hz | hz) | ⟨x, hx, rfl⟩)
    · exact key hA₀o (hX₀ z hz) hΦA₀ (hC₀d z hz)
    · exact key hA₁o (hX₁ z hz) hΦA₁ (hΦ₁d z hz)
    refine key hMo (hXm x hx) hΦM ?_
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φm (x : ℂ) := hΦm.mdifferentiableAt (by simp)
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φm (x : ℂ) with hL
    have h1 : L 1 = curveVelocity σ x := by
      refine (curveVelocity_comp (g := fun t : ℝ => (t : ℂ)) hd ofRealCLM.hasDerivAt).symm.trans ?_
      exact curveVelocity_congr (Eventually.of_forall fun t => by simp [Φm, hΘ0])
    obtain ⟨y, hy⟩ : ∃ y : ℂ, y = X (σ x) := ⟨_, rfl⟩
    have h2 : L I = y := by
      have hg : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I 0 :=
        (((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add (x : ℂ)).congr_deriv
          (by simp)
      have hg0 : (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) 0 = (x : ℂ) := by simp
      have h := curveVelocity_comp (g := fun t : ℝ => (x : ℂ) + (t : ℂ) * I) (hg0.symm ▸ hd) hg
      have h' := h.trans (congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φm w : ℂ →L[ℝ] ℂ) I) hg0)
      refine h'.symm.trans ((curveVelocity_congr (g := fun t => Θ t (σ x))
        (Eventually.of_forall fun t => by simp [Φm])).trans ?_)
      have hm := (hΘint (σ x) 0).mfderiv
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => Θ t (σ x)) 0 (1 : ℝ) = _
      rw [hm]
      refine (one_smul ℝ _).trans ?_
      show X (Θ 0 (σ x)) = _
      rw [hΘ0, hy]
    have hneg : 0 < signedArea (-curveVelocity σ x) y := by
      have hu : 1 - x ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hz := hXpos _ hu
      obtain ⟨y', hy'⟩ : ∃ y' : ℂ, y' = X (τ (1 - x)) := ⟨_, rfl⟩
      rw [← hy'] at hz
      rw [hτv, show 1 + (-1) * (1 - x) = x by ring] at hz
      rwa [show y = y' from hy.trans ((congrArg (fun p => (X p : ℂ))
        (show σ x = τ (1 - x) by simp [hτdef])).trans hy'.symm)]
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have hv' : v = v.re • (1 : ℂ) + v.im • I := by simp [real_smul, re_add_im]
    rw [hv', map_add, map_smul, map_smul, h1, h2] at hv
    have him : v.im = 0 := by
      have h := congrArg (signedArea (curveVelocity σ x)) hv
      rw [signedArea_add_smul, signedArea_self] at h
      have h' : v.im * signedArea (curveVelocity σ x) y = 0 := by simpa [signedArea] using h
      refine (mul_eq_zero.1 h').resolve_right fun h0 => hneg.ne' ?_
      simp [signedArea] at h0 ⊢
      linarith
    rw [him, zero_smul, add_zero, smul_eq_zero] at hv
    rw [hv', him, hv.resolve_right (hσne x hx), zero_smul, zero_smul, add_zero]
  have hval₀ : ∀ s, Φ (rayPoint 0 s 0) = γ₀ s := fun s => by
    have hm : rayPoint 0 s 0 ∈ Metric.sphere (0 : ℂ) (1 / 4) := by
      rw [mem_sphere_iff_norm, norm_rayPoint_sub 0 s (by norm_num), add_zero]
    rw [hΦA₀ _ (hX₀ _ hm)]
    simpa [rayPoint] using hC₀c s
  have hval₁ : ∀ s, Φ (rayPoint 1 s 0) = γ₁ s := fun s => by
    have hm : rayPoint 1 s 0 ∈ Metric.sphere (1 : ℂ) (1 / 4) := by
      rw [mem_sphere_iff_norm, norm_rayPoint_sub 1 s (by norm_num), add_zero]
    rw [hΦA₁ _ (hX₁ _ hm)]
    show C₁ _ = _
    simpa [rayPoint] using hC₁c s
  have hvalm : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), Φ (x : ℂ) = σ x := fun x hx => by
    rw [hΦM _ (hXm x hx)]; simp [Φm, hΘ0]
  have hsph : ∀ (w z : ℂ), z ∈ Metric.sphere w (1 / 4) → ∃ s, z = rayPoint w s 0 := fun w z hz => by
    refine ⟨(z - w).arg, ?_⟩
    rw [mem_sphere_iff_norm] at hz
    rw [rayPoint, add_zero, ← hz, norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hinj : InjOn Φ eyeglass := by
    have himg : ∀ z ∈ eyeglass, (z ∈ Metric.sphere (0 : ℂ) (1 / 4) ∧ Φ z ∈ range γ₀) ∨
        (z ∈ Metric.sphere (1 : ℂ) (1 / 4) ∧ Φ z ∈ range γ₁) ∨
        ∃ x ∈ Ioo (1 / 4 : ℝ) (3 / 4), z = x ∧ Φ z = σ x := by
      rintro z ((hz | hz) | ⟨x, hx, rfl⟩)
      · obtain ⟨s, rfl⟩ := hsph _ _ hz
        exact Or.inl ⟨hz, s, (hval₀ s).symm⟩
      · obtain ⟨s, rfl⟩ := hsph _ _ hz
        exact Or.inr (Or.inl ⟨hz, s, (hval₁ s).symm⟩)
      · rcases hx.1.eq_or_lt with h | h
        · subst h; exact Or.inl ⟨hq₀, 0, by rw [hvalm _ hx, hσ₀]⟩
        rcases hx.2.eq_or_lt with h' | h'
        · subst h'; exact Or.inr (Or.inl ⟨hq₁, Real.pi, by rw [hvalm _ hx, hσ₁]⟩)
        · exact Or.inr (Or.inr ⟨x, ⟨h, h'⟩, rfl, hvalm x hx⟩)
    intro z hz z' hz' e
    rcases himg z hz with ⟨a, p⟩ | ⟨a, p⟩ | ⟨x, hx, rfl, p⟩ <;>
      rcases himg z' hz' with ⟨a', p'⟩ | ⟨a', p'⟩ | ⟨x', hx', rfl, p'⟩
    · exact hC₀inj a a' (by rw [← hΦA₀ _ (hX₀ _ a), ← hΦA₀ _ (hX₀ _ a'), e])
    · exact absurd (e ▸ p) (disjoint_right.1 hd p')
    · exact absurd (Or.inl (p' ▸ e ▸ p)) (hσint x' hx')
    · exact absurd (e ▸ p) (disjoint_left.1 hd p')
    · have h := hC₁inj (x₁ := z - 1) (x₂ := z' - 1) (by simpa [mem_sphere_iff_norm] using a)
        (by simpa [mem_sphere_iff_norm] using a')
        (show Φ₁ z = Φ₁ z' by rw [← hΦA₁ _ (hX₁ _ a), ← hΦA₁ _ (hX₁ _ a'), e])
      exact sub_left_injective h
    · exact absurd (Or.inr (p' ▸ e ▸ p)) (hσint x' hx')
    · exact absurd (Or.inl (p ▸ e.symm ▸ p')) (hσint x hx)
    · exact absurd (Or.inr (p ▸ e.symm ▸ p')) (hσint x hx)
    · rw [hσinj (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hx')
        (p.symm.trans (e.trans p'))]
  obtain ⟨U, hUo, hXU, hUi⟩ := hinj.exists_isOpen_superset isCompact_eyeglass
    (fun z hz => (hW1 z (hsub hz)).continuousAt)
    (fun z hz => exists_mem_nhds_injOn_of_injective_mfderiv
      ((hW1 z (hsub hz)).of_le (by simp)) (hderiv z hz))
  -- the radii of the crossings
  have hray₀ : ∀ i, ∃ δ > 0, δ ≤ 1 / 20 ∧ ∀ t, |t| < δ →
      Φ (rayPoint 0 (r₀ i) t) = b₀ i t ∧ b₀ i t ∈ B := fun i => by
    have hT : Tendsto (rayPoint 0 (r₀ i)) (𝓝 0) (𝓝 (rayPoint 0 (r₀ i) 0)) :=
      (continuous_rayPoint _ _).tendsto 0
    have hm : rayPoint 0 (r₀ i) 0 ∈ Metric.sphere (0 : ℂ) (1 / 4) := by
      rw [mem_sphere_iff_norm, norm_rayPoint_sub 0 (r₀ i) (by norm_num), add_zero]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (((hC₀b (some i)).and (hbB₀ i)).and
      (hT.eventually (hA₀o.mem_nhds (hX₀ _ hm))))
    refine ⟨min δ (1 / 20), lt_min hδ (by norm_num), min_le_right _ _, fun t ht => ?_⟩
    obtain ⟨⟨a, b⟩, c⟩ := h (show dist t 0 < δ by simpa using ht.trans_le (min_le_left _ _))
    exact ⟨(hΦA₀ _ c).trans (by simpa [rayPoint] using a), b⟩
  have hray₁ : ∀ i, ∃ δ > 0, δ ≤ 1 / 20 ∧ ∀ t, |t| < δ →
      Φ (rayPoint 1 (r₁ i) t) = b₁ i t ∧ b₁ i t ∈ B := fun i => by
    have hT : Tendsto (rayPoint 1 (r₁ i)) (𝓝 0) (𝓝 (rayPoint 1 (r₁ i) 0)) :=
      (continuous_rayPoint _ _).tendsto 0
    have hm : rayPoint 1 (r₁ i) 0 ∈ Metric.sphere (1 : ℂ) (1 / 4) := by
      rw [mem_sphere_iff_norm, norm_rayPoint_sub 1 (r₁ i) (by norm_num), add_zero]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (((hC₁b (some i)).and (hbB₁ i)).and
      (hT.eventually (hA₁o.mem_nhds (hX₁ _ hm))))
    refine ⟨min δ (1 / 20), lt_min hδ (by norm_num), min_le_right _ _, fun t ht => ?_⟩
    obtain ⟨⟨a, b⟩, c⟩ := h (show dist t 0 < δ by simpa using ht.trans_le (min_le_left _ _))
    exact ⟨(hΦA₁ _ c).trans (show C₁ _ = _ by simpa [rayPoint] using a), b⟩
  choose δ₀ hδ₀ hδ₀20 hδ₀r using hray₀
  choose δ₁ hδ₁ hδ₁20 hδ₁r using hray₁
  have hoff : ∀ (w : ℂ) (r : ℝ), (w = 0 ∨ w = 1) → ∀ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20),
      rayPoint w r t ∈ eyeglass → (∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), rayPoint w r 0 ≠ x) → t = 0 := by
    intro w r hw t ht hmem hne
    have hn := norm_rayPoint_sub w r (t := t) (by linarith [ht.1])
    rcases hmem with (h | h) | ⟨x, hx, hxe⟩
    · rw [mem_sphere_zero_iff_norm] at h
      rcases hw with rfl | rfl
      · rw [sub_zero] at hn; linarith
      · have h1 := norm_sub_le (rayPoint 1 r t) (rayPoint 1 r t - 1)
        rw [sub_sub_cancel, norm_one] at h1
        linarith [ht.2]
    · rw [mem_sphere_iff_norm] at h
      rcases hw with rfl | rfl
      · rw [sub_zero] at hn
        have h1 := norm_sub_le (rayPoint 0 r t) (rayPoint 0 r t - 1)
        rw [sub_sub_cancel, norm_one] at h1
        linarith [ht.2]
      · linarith
    · have hpos : (0 : ℝ) < 1 / 4 + t := by linarith [ht.1]
      set v : ℂ := exp (r * I) with hv
      have hv1 : v.re * v.re + v.im * v.im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hv, norm_exp_ofReal_mul_I, one_pow]
      have hre := congrArg re hxe
      have him := congrArg im hxe
      simp only [rayPoint, ← hv, ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, zero_mul,
        sub_zero, add_zero] at hre him
      have hwim : w.im = 0 := by rcases hw with rfl | rfl <;> simp
      have hvim : v.im = 0 := by
        rw [hwim, zero_add] at him
        exact (mul_eq_zero.1 him.symm).resolve_left hpos.ne'
      have hsq : v.re = 1 ∨ v.re = -1 := by
        refine mul_self_eq_mul_self_iff.1 ?_
        rw [one_mul]
        simpa [hvim] using hv1
      rcases hw with rfl | rfl <;> simp only [zero_re, one_re, zero_add] at hre <;>
        rcases hsq with h | h <;> rw [h] at hre
      · refine absurd (Complex.ext ?_ ?_) (hne (1 / 4) (left_mem_Icc.2 (by norm_num)))
        · simp [rayPoint, ← hv, h, hvim]
        · simp [rayPoint, ← hv, hvim]
      · linarith [hx.1]
      · linarith [hx.2]
      · refine absurd (Complex.ext ?_ ?_) (hne (3 / 4) (right_mem_Icc.2 (by norm_num)))
        · simp [rayPoint, ← hv, h, hvim]; norm_num
        · simp [rayPoint, ← hv, hvim]
  have hne₀' : ∀ i, ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), rayPoint 0 (r₀ i) 0 ≠ x := fun i x hx e => by
    have := congrArg Φ e
    rw [hval₀, hvalm x hx, ← hb₀0] at this
    exact hσB x hx (this ▸ (hbB₀ i).self_of_nhds)
  have hne₁' : ∀ i, ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), rayPoint 1 (r₁ i) 0 ≠ x := fun i x hx e => by
    have := congrArg Φ e
    rw [hval₁, hvalm x hx, ← hb₁0] at this
    exact hσB x hx (this ▸ (hbB₁ i).self_of_nhds)
  -- the far parts of the radii and the stray preimages of the set are left out
  set Far₀ : ι₀ → Set ℂ := fun i =>
    rayPoint 0 (r₀ i) '' (Icc (-(1 / 20)) (1 / 20) ∩ {t | δ₀ i ≤ |t|})
  set Far₁ : ι₁ → Set ℂ := fun i =>
    rayPoint 1 (r₁ i) '' (Icc (-(1 / 20)) (1 / 20) ∩ {t | δ₁ i ≤ |t|})
  set G : Set ℂ := {z | z ∈ U ∧ z ∈ A₀ ∪ A₁ ∪ M ∧ Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z) ∧
    Φ z ∈ O ∧ (∀ i, z ∉ Far₀ i) ∧ (∀ i, z ∉ Far₁ i) ∧
    (Φ z ∈ B → (∃ i, ∃ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), z = rayPoint 0 (r₀ i) t) ∨
      ∃ i, ∃ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), z = rayPoint 1 (r₁ i) t)}
  have hG : ∀ z ∈ eyeglass, G ∈ 𝓝 z := by
    intro z hz
    have hfar : ∀ {ι : Type _} [Finite ι] {w : ℂ} {r δ : ι → ℝ}, (w = 0 ∨ w = 1) →
        (∀ i, 0 < δ i) → (∀ i, ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), rayPoint w (r i) 0 ≠ x) →
        ∀ᶠ y in 𝓝 z, ∀ i, y ∉ rayPoint w (r i) '' (Icc (-(1 / 20)) (1 / 20) ∩
          {t | δ i ≤ |t|}) := fun {ι} _ {w r δ} hw hδ hne => by
      refine eventually_all.2 fun i => ?_
      refine ((isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)).image
        (continuous_rayPoint _ _)).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨t, ⟨ht, htd⟩, rfl⟩
      rw [hoff w (r i) hw t ht hz (hne i), mem_ofPred_eq, abs_zero] at htd
      linarith [hδ i]
    have hB' : ∀ᶠ y in 𝓝 z, y ∈ U → Φ y ∈ B →
        (∃ i, ∃ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), y = rayPoint 0 (r₀ i) t) ∨
          ∃ i, ∃ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), y = rayPoint 1 (r₁ i) t := by
      have hside : ∀ {ι : Type _} (w : ℂ) (γ : ℝ → S) (r : ι → ℝ) (b : ι → ℝ → S) (δ : ι → ℝ),
          (w = 0 ∨ w = 1) → (∀ i, b i 0 = γ (r i)) → (∀ s, Φ (rayPoint w s 0) = γ s) →
          (∀ i, 0 < δ i) → (∀ i, δ i ≤ 1 / 20) →
          (∀ i t, |t| < δ i → Φ (rayPoint w (r i) t) = b i t ∧ b i t ∈ B) →
          (∀ p ∈ B ∩ range γ, ∃ i, b i 0 = p ∧
            ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ B → x ∈ b i '' Ioo (-δ) δ) →
          Φ z ∈ B ∩ range γ → ∀ᶠ y in 𝓝 z, y ∈ U → Φ y ∈ B →
            ∃ i, ∃ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), y = rayPoint w (r i) t := by
        intro ι w γ r b δ hw hb0 hval hδ hδ20 hr hcov hzB
        obtain ⟨i, hi, hev⟩ := hcov _ hzB
        have hzi : z = rayPoint w (r i) 0 :=
          hinj hz (rayPoint_zero_mem w _ hw) (by rw [hval, ← hb0, hi])
        obtain ⟨ν, hν, hνU⟩ := Metric.eventually_nhds_iff.1
          (((continuous_rayPoint w (r i)).tendsto 0).eventually
            (hUo.mem_nhds (hXU (rayPoint_zero_mem w (r i) hw))))
        filter_upwards [(hW1 z (hsub hz)).continuousAt.eventually
          (hev (min ν (δ i)) (lt_min hν (hδ i)))] with y hy hyU hyB
        obtain ⟨t, ht, hty⟩ := hy hyB
        have htν : |t| < ν := (abs_lt.2 ht).trans_le (min_le_left _ _)
        have htd : |t| < δ i := (abs_lt.2 ht).trans_le (min_le_right _ _)
        refine ⟨i, t, ?_, hUi hyU (hνU (by simpa using htν)) ?_⟩
        · exact abs_le.1 (htd.le.trans (hδ20 i))
        · rw [(hr i t htd).1, hty]
      by_cases hzB : Φ z ∈ B
      · rcases hz with (hz' | hz') | ⟨x, hx, rfl⟩
        · obtain ⟨s, rfl⟩ := hsph _ _ hz'
          exact (hside 0 γ₀ r₀ b₀ δ₀ (.inl rfl) hb₀0 hval₀ hδ₀ hδ₀20 hδ₀r hcov₀
            ⟨hzB, s, (hval₀ s).symm⟩).mono fun y hy a b => Or.inl (hy a b)
        · obtain ⟨s, rfl⟩ := hsph _ _ hz'
          exact (hside 1 γ₁ r₁ b₁ δ₁ (.inr rfl) hb₁0 hval₁ hδ₁ hδ₁20 hδ₁r hcov₁
            ⟨hzB, s, (hval₁ s).symm⟩).mono fun y hy a b => Or.inr (hy a b)
        · exact absurd (hvalm x hx ▸ hzB) (hσB x hx)
      · filter_upwards [(hW1 z (hsub hz)).continuousAt.eventually
          (hB.isOpen_compl.mem_nhds hzB)] with y hy _ hyB using absurd hyB hy
    have hO' : Φ z ∈ O := by
      rcases hz with (hz' | hz') | ⟨x, hx, rfl⟩
      · obtain ⟨s, rfl⟩ := hsph _ _ hz'; exact hO₀ ⟨s, (hval₀ s).symm⟩
      · obtain ⟨s, rfl⟩ := hsph _ _ hz'; exact hO₁ ⟨s, (hval₁ s).symm⟩
      · exact hOσ ⟨x, hx, (hvalm x hx).symm⟩
    filter_upwards [hUo.mem_nhds (hXU hz),
      ((hA₀o.union hA₁o).union hMo).mem_nhds (hsub hz),
      eventually_bijective_mfderiv ((hW1 z (hsub hz)).of_le (by simp))
        (bijective_mfderiv_of_injective (hderiv z hz)),
      (hW1 z (hsub hz)).continuousAt.preimage_mem_nhds (hO.mem_nhds hO'),
      hfar (.inl rfl) hδ₀ hne₀', hfar (.inr rfl) hδ₁ hne₁', hB'] with y a b c d e f g
    exact ⟨a, b, c.1, d, e, f, g a⟩
  have hlast : (1 / 20 : ℝ) ∈ Icc (-(1 / 20) : ℝ) (1 / 20) := ⟨by norm_num, le_rfl⟩
  refine ⟨interior G, Φ, isOpen_interior, fun z hz => mem_interior_iff_mem_nhds.2 (hG z hz),
    hUi.mono fun z hz => (interior_subset hz).1,
    fun z hz => (hW1 z (interior_subset hz).2.1).contMDiffWithinAt,
    fun z hz => (interior_subset hz).2.2.1, ?_, hval₀, hval₁, ?_,
    fun i h => (interior_subset h).2.2.2.2.1 i
      ⟨1 / 20, ⟨hlast, show δ₀ i ≤ |(1 / 20 : ℝ)| from (hδ₀20 i).trans (le_abs_self _)⟩, rfl⟩,
    fun i h => (interior_subset h).2.2.2.2.2.1 i
      ⟨1 / 20, ⟨hlast, show δ₁ i ≤ |(1 / 20 : ℝ)| from (hδ₁20 i).trans (le_abs_self _)⟩, rfl⟩,
    fun i t ht h => hδ₀r i t (lt_of_not_ge fun hge =>
      (interior_subset h).2.2.2.2.1 i ⟨t, ⟨ht, hge⟩, rfl⟩),
    fun i t ht h => hδ₁r i t (lt_of_not_ge fun hge =>
      (interior_subset h).2.2.2.2.2.1 i ⟨t, ⟨ht, hge⟩, rfl⟩),
    fun z hz => (interior_subset hz).2.2.2.2.2.2⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset hz).2.2.2.1
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have hlim : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 x) (𝓝 (x : ℂ)) := continuous_ofReal.tendsto x
    filter_upwards [hlim.eventually (isOpen_interior.mem_nhds
        (mem_interior_iff_mem_nhds.2 (hG _ (Or.inr ⟨x, hx, rfl⟩)))),
      hlim.eventually (hMo.mem_nhds (hXm x hx))] with y hy hyM
    exact ⟨hy, (hΦM _ hyM).trans (by simp [Φm, hΘ0])⟩

end FloerAnalysis.BP

end
