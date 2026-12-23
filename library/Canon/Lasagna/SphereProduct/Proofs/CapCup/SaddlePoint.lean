/-
The saddles of the surfaces that join and that separate two parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.CriticalPoints
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# Saddles of double covers and of ribbons

In coordinates `(θ, z)` of a piece of space a cobordism may consist of the points with
`(z - c) ^ 2 = G (t, θ)`, a branched double cover, or of those with `z = c + y` for a real number
`y` with `y ^ 2 = r ^ 2 (1 - (1 - τ t) ψ θ)`, the edges of a ribbon.  A regular zero of `G` is a
saddle, and so is a point of the ribbon with `y = 0` over a maximum of `ψ`.

## Main results

* `StatementNotions.isSaddle_of_cover`: the saddle of a double cover;
* `StatementNotions.isSaddle_of_ribbon`: the saddle of a ribbon;
* `StatementNotions.not_isCriticalPoint_of_lines`: points that are regular at one time.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace StatementNotions

open Canon Canon.LinkCobordism

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}

/-- Where a cobordism stands still there is no critical point. -/
theorem not_isCriticalPoint_of_still {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : ∀ᶠ u in 𝓝 t, ((x, u) : SpaceTime) ∈ T.carrier) : ¬ T.IsCriticalPoint (x, t) := fun hc => by
  have h1 : HasDerivAt (fun u : ℝ => ((x, t + u) : SpaceTime)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)
  have h2 : Tendsto (fun u : ℝ => t + u) (𝓝 0) (𝓝 t) :=
    Continuous.tendsto' (by fun_prop) 0 t (add_zero t)
  have h3 := mem_tangentSpan_of_eventually h1 (h2.eventually h)
  rw [add_zero] at h3
  exact one_ne_zero (hc.2 _ h3)

/-- Where a cobordism contains the zeros of a function that has every derivative along some line at
one time, it has no critical point. -/
theorem not_isCriticalPoint_of_lines {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [CompleteSpace Q] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {F : ℝ × Q → G} {Φ : Q → EuclideanSpace ℝ (Fin 3)} {t : ℝ} {q : Q}
    (hF : ContDiffAt ℝ 1 F (t, q))
    (hs : ∀ y, ∃ w, HasDerivAt (fun s : ℝ => F (t, q + s • w)) y 0)
    (hΦ : DifferentiableAt ℝ Φ q) (h0 : F (t, q) = 0)
    (hmem : ∀ᶠ p in 𝓝 (t, q), F p = 0 → ((Φ p.2, p.1) : SpaceTime) ∈ T.carrier) :
    ¬ T.IsCriticalPoint (Φ q, t) := by
  have hs' : ∀ y, ∃ w, fderiv ℝ F (t, q) (0, w) = y := fun y => (hs y).imp fun w hw => by
    have h1 : HasDerivAt (fun s : ℝ => (t, q + s • w)) (0, w) 0 := by
      have h := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w).const_add q
      rw [one_smul] at h
      exact (hasDerivAt_const (0 : ℝ) t).prodMk h
    exact ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by simp)).unique hw
  obtain ⟨w, hw⟩ := hs' (-fderiv ℝ F (t, q) (1, 0))
  refine not_isCriticalPoint_of_zeros (hF.hasStrictFDerivAt one_ne_zero) ?_ hΦ h0 hmem
    (v := (1, w)) ?_ one_ne_zero
  · exact LinearMap.range_eq_top.2 fun y => (hs' y).imp' (fun w => (0, w)) fun _ h => h
  · rw [← Prod.fst_add_snd (1, w), map_add, hw, add_neg_cancel]

/-- The second derivative of a function of a map at a critical point of the map. -/
theorem hasFDerivAt_fderiv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : E → F} {h : F → ℝ} {M : E →L[ℝ] E →L[ℝ] F} {x : E}
    (hm : ContDiffAt ℝ 1 m x) (hm0 : fderiv ℝ m x = 0) (hM : HasFDerivAt (fderiv ℝ m) M x)
    (hh : ContDiffAt ℝ 2 h (m x)) : fderiv ℝ (fun y => h (m y)) x = 0 ∧
      HasFDerivAt (fderiv ℝ fun y => h (m y))
        ((ContinuousLinearMap.compL ℝ E F ℝ (fderiv ℝ h (m x))).comp M) x := by
  have he : (fderiv ℝ fun y => h (m y)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ h (m y)).comp (fderiv ℝ m y) := by
    filter_upwards [hm.eventually (by simp),
      hm.continuousAt.eventually ((hh.of_le one_le_two).eventually (by simp))] with y hy hhy
    exact fderiv_comp y (hhy.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  refine ⟨he.self_of_nhds.trans (by simp [hm0]), ?_⟩
  refine HasFDerivAt.congr_of_eventuallyEq ?_ he
  have hd := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hd.comp x (hm.differentiableAt (by simp)).hasFDerivAt).clm_comp hM
  refine h1.congr_fderiv ?_
  rw [hm0]
  ext u v
  simp

/-- **The saddle of a branched double cover.**  Where a cobordism contains the points with
`(z - c) ^ 2 = G (t, θ)` in coordinates of a piece of space, a regular zero of `G` is a saddle. -/
theorem isSaddle_of_cover {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {G : ℝ × ℝ → ℂ} {t θ : ℝ} {c : ℂ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hΦ : ContDiffAt ℝ ∞ Φ (θ, c)) (hb : Injective (fderiv ℝ Φ (θ, c)))
    (hG : ContDiffAt ℝ ∞ G (t, θ)) (h0 : G (t, θ) = 0) (hd : Bijective (fderiv ℝ G (t, θ)))
    (hT : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (t, θ, c), (q.2.2 - c) ^ 2 = G (q.1, q.2.1) →
      ((Φ q.2, q.1) : SpaceTime) ∈ T.carrier) : T.IsNondegenerateCriticalPoint (Φ (θ, c), t) ∧
      ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier (Φ (θ, c), t) ∧
      ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier (Φ (θ, c), t) := by
  obtain ⟨g, hg0, hg, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    (contMDiffAt_iff_contDiffAt.2 hG) (by rwa [mfderiv_eq_fderiv])
  rw [h0] at hg0 hg hgr
  replace hg := contMDiffAt_iff_contDiffAt.1 hg
  have hg1 : ∃ x, (fderiv ℝ g 0 x).1 = 1 := by
    refine ⟨fderiv ℝ G (t, θ) (1, 0), congrArg Prod.fst (a₂ := ((1, 0) : ℝ × ℝ)) (hd.1 ?_)⟩
    have hGd : HasFDerivAt G (fderiv ℝ G (t, θ)) (g 0) :=
      hg0 ▸ (hG.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (((hGd.comp (0 : ℂ)
      (hg.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq (f₁ := id)
        (hgr.mono fun y hy => hy.symm)).unique (hasFDerivAt_id _)) _
  obtain ⟨x₀, hx₀⟩ := hg1
  -- the plane and its square
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  set m : ℝ × ℝ → ℂ := fun y => e y ^ 2
  set M : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ :=
    (2 : ℝ) • (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (e : ℝ × ℝ →L[ℝ] ℂ) (e : ℝ × ℝ →L[ℝ] ℂ)
  have hM : ∀ u v, M u v = 2 * (e u * e v) := fun u v => by simp [M]
  have hmd : ∀ y, HasFDerivAt m (M y) y := fun y =>
    ((e.hasFDerivAt (x := y)).pow 2).congr_fderiv (ContinuousLinearMap.ext fun v => by
      simp [hM]
      ring)
  have hm0 : m 0 = 0 := by simp [m]
  have hms : ContDiff ℝ ∞ m := e.contDiff.pow 2
  set f : ℝ × ℝ → SpaceTime := fun y => (Φ ((g (m y)).2, c + e y), (g (m y)).1)
  have hgm : ContDiffAt ℝ ∞ (fun y => g (m y)) 0 := by
    refine ContDiffAt.comp (0 : ℝ × ℝ) (g := g) ?_ hms.contDiffAt
    rwa [hm0]
  have hf0 : f 0 = (Φ (θ, c), t) := by simp [f, hm0, hg0]
  have hk : ContDiffAt ℝ ∞ (fun y => ((g (m y)).2, c + e y)) 0 :=
    hgm.snd.prodMk (contDiffAt_const.add e.contDiff.contDiffAt)
  have hk0 : ((g (m 0)).2, c + e 0) = (θ, c) := by simp [hm0, hg0]
  have hfs : ContDiffAt ℝ ∞ f 0 := by
    refine ContDiffAt.prodMk (ContDiffAt.comp (0 : ℝ × ℝ) (g := Φ) ?_ hk) hgm.fst
    rwa [hk0]
  have hinj : Injective (fderiv ℝ f 0) := by
    have hgd : HasFDerivAt (fun y => g (m y)) (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 := by
      have h : HasFDerivAt g (fderiv ℝ g 0) (m 0) := by
        rw [hm0]
        exact (hg.differentiableAt (by simp)).hasFDerivAt
      exact (h.comp (0 : ℝ × ℝ) (hmd 0)).congr_fderiv
        (by rw [map_zero, ContinuousLinearMap.comp_zero])
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (θ, c)) ((g (m 0)).2, c + e 0) := by
      rw [hk0]
      exact (hΦ.differentiableAt (by simp)).hasFDerivAt
    have hfd := ((hΦd.comp (0 : ℝ × ℝ)
      (hgd.snd.prodMk (e.hasFDerivAt.const_add c))).prodMk hgd.fst).fderiv
    intro a b hab
    have h := congrArg Prod.fst ((DFunLike.congr_fun hfd a).symm.trans
      (hab.trans (DFunLike.congr_fun hfd b)))
    exact e.injective (congrArg Prod.snd (hb h))
  have hmem : ∀ᶠ y in 𝓝 0, f y ∈ T.carrier := by
    have hlim : Tendsto (fun y => ((g (m y)).1, (g (m y)).2, c + e y)) (𝓝 0) (𝓝 (t, θ, c)) := by
      have h := (hgm.continuousAt.fst.prodMk hk.continuousAt).tendsto
      rwa [hk0, hm0, hg0] at h
    have hm' : Tendsto m (𝓝 0) (𝓝 0) := hms.continuous.tendsto' 0 0 hm0
    filter_upwards [hlim.eventually hT, hm'.eventually hgr] with y hy hgy
    exact hy (by simpa [m] using hgy.symm)
  have hfd : fderiv ℝ m = M := funext fun y => (hmd y).fderiv
  have hfst : ContDiffAt ℝ 2 (fun x => (g x).1) (m 0) := by
    rw [hm0]
    exact hg.fst.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨h1, h2⟩ := hasFDerivAt_fderiv_comp (hms.contDiffAt.of_le (by simp))
    (by rw [hfd, map_zero]) (hfd ▸ M.hasFDerivAt) hfst
  have hB : ∀ u v, (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ ℝ
      (fderiv ℝ (fun x => (g x).1) (m 0))).comp M u v = (fderiv ℝ g 0 (2 * (e u * e v))).1 :=
    fun u v => by
      rw [← hM, hm0, ((hg.differentiableAt (by simp)).hasFDerivAt.fst).fderiv]
      rfl
  have hsq : ∀ x : ℂ, ∃ u, 2 * (e u * e u) = x := fun x => by
    refine ⟨e.symm ((x / 2) ^ ((2 : ℕ) : ℂ)⁻¹), ?_⟩
    rw [e.apply_symm_apply, ← sq, Complex.cpow_nat_inv_pow _ two_ne_zero]
    ring
  obtain ⟨u, hu⟩ := hsq x₀
  obtain ⟨v, hv⟩ := hsq (-x₀)
  rw [← hf0]
  refine isSaddle_of_param hfs hinj hmem (by rwa [hf0]) h1 h2 (fun a b hab => ?_) ⟨u, ?_⟩ ⟨v, ?_⟩
  · by_contra hne
    have hne' : e a - e b ≠ 0 := sub_ne_zero.2 fun h => hne (e.injective h)
    have h := DFunLike.congr_fun hab (e.symm (x₀ / (2 * (e a - e b))))
    rw [hB, hB, e.apply_symm_apply, ← sub_eq_zero, ← Prod.fst_sub, ← map_sub] at h
    rw [show 2 * (e a * (x₀ / (2 * (e a - e b)))) - 2 * (e b * (x₀ / (2 * (e a - e b)))) = x₀ by
      field_simp, hx₀] at h
    exact one_ne_zero h
  · rw [hB, hu, hx₀]
    exact one_pos
  · rw [hB, hv, map_neg, Prod.fst_neg, hx₀]
    norm_num

/-- The second derivative of `1 - (1 - (y / r) ^ 2) χ x` where the derivative of `χ` is zero. -/
theorem hasFDerivAt_ribbonTime {χ : ℝ → ℝ} {r κ : ℝ} (hχ : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ χ x)
    (h1 : deriv χ 0 = 0) (h2 : HasDerivAt (deriv χ) κ 0) :
    fderiv ℝ (fun y : ℝ × ℝ => 1 - (1 - (y.1 / r) ^ 2) * χ y.2) 0 = 0 ∧
    ∃ M : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt
      (fderiv ℝ fun y : ℝ × ℝ => 1 - (1 - (y.1 / r) ^ 2) * χ y.2) M 0 ∧
        ∀ u v, M u v = 2 / r ^ 2 * χ 0 * (u.1 * v.1) - κ * (u.2 * v.2) := by
  set F := ContinuousLinearMap.fst ℝ ℝ ℝ
  set S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF : ∀ y : ℝ × ℝ, HasFDerivAt (fun y : ℝ × ℝ => y.1 / r) (r⁻¹ • F) y := fun y => by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).mul_const r⁻¹
    simpa only [div_eq_mul_inv] using h
  have he : (fderiv ℝ fun y : ℝ × ℝ => 1 - (1 - (y.1 / r) ^ 2) * χ y.2) =ᶠ[𝓝 0] fun y =>
      (2 * (y.1 / r) * r⁻¹ * χ y.2) • F - ((1 - (y.1 / r) ^ 2) * deriv χ y.2) • S := by
    filter_upwards [continuous_snd.tendsto' (0 : ℝ × ℝ) 0 rfl |>.eventually hχ] with y hy
    have h := (((hF y).pow 2).const_sub 1).mul (hy.hasDerivAt.comp_hasFDerivAt y hasFDerivAt_snd)
    refine (h.const_sub 1).fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp [F, S]
    ring
  have h := (((((hF 0).const_mul 2).mul_const r⁻¹).mul
    (hχ.self_of_nhds.hasDerivAt.comp_hasFDerivAt (0 : ℝ × ℝ) hasFDerivAt_snd)).smul_const F).sub
      (((((hF 0).pow 2).const_sub 1).mul
        (h2.comp_hasFDerivAt (0 : ℝ × ℝ) hasFDerivAt_snd)).smul_const S)
  refine ⟨he.self_of_nhds.trans (by simp [h1]), _,
    h.congr_of_eventuallyEq (he.trans (.of_forall fun y => rfl)), fun u v => ?_⟩
  simp [F, S, h1]
  ring

/-- **The saddle of a ribbon.**  Where a cobordism contains the points with `z = c + y`, `y` real
and `y ^ 2 = r ^ 2 (1 - (1 - τ t) ψ θ)`, in coordinates of a piece of space, there is a saddle at
`y = 0` over a maximum of `ψ`. -/
theorem isSaddle_of_ribbon {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {τ ψ : ℝ → ℝ} {r t θ : ℝ} {c : ℂ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hΦ : ContDiffAt ℝ ∞ Φ (θ, c)) (hb : Injective (fderiv ℝ Φ (θ, c)))
    (hr : r ≠ 0) (hτ : ContDiff ℝ ∞ τ) (hτ' : 0 < deriv τ t) (hψ : ContDiff ℝ ∞ ψ)
    (hpos : 0 < ψ θ) (h0 : (1 - τ t) * ψ θ = 1) (h1 : deriv ψ θ = 0) (h2 : deriv (deriv ψ) θ < 0)
    (hT : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (t, θ, 0), q.2.2 ^ 2 = r ^ 2 * (1 - (1 - τ q.1) * ψ q.2.1) →
      ((Φ (q.2.1, c + (q.2.2 : ℝ)), q.1) : SpaceTime) ∈ T.carrier) :
    T.IsNondegenerateCriticalPoint (Φ (θ, c), t) ∧
      ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier (Φ (θ, c), t) ∧
      ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier (Φ (θ, c), t) := by
  -- the time as a function of the level
  have hτd := (hτ.differentiable (by simp) t).hasDerivAt
  have hbij : Bijective (fderiv ℝ τ t) := by
    rw [show ⇑(fderiv ℝ τ t) = (· * deriv τ t) from funext fun a => fderiv_eq_smul_deriv a]
    exact mulRight_bijective₀ _ hτ'.ne'
  obtain ⟨σ, hσt, hσ, hστ⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    (contMDiffAt_iff_contDiffAt.2 hτ.contDiffAt) (by rwa [mfderiv_eq_fderiv])
  replace hσ := contMDiffAt_iff_contDiffAt.1 hσ
  have hσ' : 0 < deriv σ (τ t) := by
    rw [← hσt] at hτd
    have h := ((hτd.comp (τ t) (hσ.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq
      (f₁ := id) (hστ.mono fun y hy => hy.symm)).unique (hasDerivAt_id _)
    rw [hσt] at h
    exact pos_of_mul_pos_right (h ▸ one_pos) hτ'.le
  -- the level on the ribbon
  set χ : ℝ → ℝ := fun x => (ψ (θ + x))⁻¹
  have hψ0 : ψ (θ + 0) ≠ 0 := by rw [add_zero]; exact hpos.ne'
  have hχs : ContDiffAt ℝ ∞ χ 0 := (hψ.comp (contDiff_const.add contDiff_id)).contDiffAt.inv hψ0
  have hadd : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ x, HasDerivAt (fun x => g (θ + x))
      (deriv g (θ + x)) x := fun hg x =>
    HasDerivAt.comp_const_add θ x (hg.differentiable (by simp) _).hasDerivAt
  have hχ : ∀ᶠ x in 𝓝 0, HasDerivAt χ (-deriv ψ (θ + x) / ψ (θ + x) ^ 2) x :=
    ((hadd hψ 0).continuousAt.eventually_ne hψ0).mono fun x hx => (hadd hψ x).inv hx
  have hχ1 : deriv χ =ᶠ[𝓝 0] fun x => -deriv ψ (θ + x) / ψ (θ + x) ^ 2 :=
    hχ.mono fun x hx => hx.deriv
  have hχ2 : HasDerivAt (deriv χ) (-deriv (deriv ψ) θ / ψ θ ^ 2) 0 := by
    have h := ((hadd (contDiff_infty_iff_deriv.1 hψ).2 0).neg.div ((hadd hψ 0).pow 2)
      (pow_ne_zero 2 hψ0)).congr_of_eventuallyEq hχ1
    refine h.congr_deriv ?_
    have := hpos.ne'
    simp [h1]
    field_simp
  obtain ⟨hm1, M, hM, hMa⟩ := hasFDerivAt_ribbonTime (r := r)
    (hχ.mono fun x hx => hx.differentiableAt) (by rw [hχ1.self_of_nhds]; simp [h1]) hχ2
  set m : ℝ × ℝ → ℝ := fun y => 1 - (1 - (y.1 / r) ^ 2) * χ y.2
  have hm0 : m 0 = τ t := by
    simp only [m, χ, Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [← eq_inv_of_mul_eq_one_left h0]
    ring
  have hms : ContDiffAt ℝ ∞ m 0 :=
    contDiffAt_const.sub ((contDiffAt_const.sub ((contDiffAt_fst.div_const r).pow 2)).mul
      (ContDiffAt.comp (0 : ℝ × ℝ) (g := χ) hχs contDiffAt_snd))
  have hσ0 : ContDiffAt ℝ ∞ σ (m 0) := by rwa [hm0]
  -- the ribbon
  set k : ℝ × ℝ → ℝ × ℂ := fun y => (θ + y.2, c + (y.1 : ℝ))
  have hk : HasFDerivAt k ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) 0 :=
    (hasFDerivAt_snd.const_add θ).prodMk
      ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ × ℝ) hasFDerivAt_fst).const_add c)
  have hk0 : k 0 = (θ, c) := by simp [k]
  have hΦ0 : ContDiffAt ℝ ∞ Φ (k 0) := by rwa [hk0]
  set f : ℝ × ℝ → SpaceTime := fun y => (Φ (k y), σ (m y))
  have hf0 : f 0 = (Φ (θ, c), t) := by simp only [f, hk0, hm0, hσt]
  obtain ⟨h3, h4⟩ := hasFDerivAt_fderiv_comp (hms.of_le (by simp)) hm1 hM
    (hσ0.of_le (WithTop.coe_le_coe.2 le_top))
  have hB : ∀ u v, (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ (fderiv ℝ σ (m 0))).comp M u v =
      M u v * deriv σ (τ t) := fun u v => by
    rw [← hm0]
    exact fderiv_eq_smul_deriv _
  have hχ0 : 0 < 2 / r ^ 2 * χ 0 := by
    have : 0 < χ 0 := inv_pos.2 (by rwa [add_zero])
    positivity
  have hκ : 0 < -deriv (deriv ψ) θ / ψ θ ^ 2 := div_pos (neg_pos.2 h2) (by positivity)
  rw [← hf0]
  refine isSaddle_of_param (f := f) ?_ ?_ ?_ (by rwa [hf0]) h3 h4 ?_ ⟨(1, 0), ?_⟩ ⟨(0, 1), ?_⟩
  · exact (hΦ0.comp (0 : ℝ × ℝ) ((contDiff_const.add contDiff_snd).prodMk (contDiff_const.add
      (Complex.ofRealCLM.contDiff.comp contDiff_fst))).contDiffAt).prodMk (hσ0.comp (0 : ℝ × ℝ) hms)
  · have hf := ((hΦ0.differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ × ℝ) hk).prodMk
      ((hσ0.comp (0 : ℝ × ℝ) hms).differentiableAt (by simp)).hasFDerivAt
    intro u v huv
    have h := congrArg Prod.fst ((DFunLike.congr_fun hf.fderiv u).symm.trans
      (huv.trans (DFunLike.congr_fun hf.fderiv v)))
    have h' := Prod.mk.inj (hb (hk0 ▸ h))
    exact Prod.ext (Complex.ofReal_injective h'.2) h'.1
  · have hlim : Tendsto (fun y : ℝ × ℝ => (σ (m y), θ + y.2, y.1)) (𝓝 0) (𝓝 (t, θ, 0)) := by
      have h := ((hσ0.comp (0 : ℝ × ℝ) hms).continuousAt.prodMk
        (by fun_prop : ContinuousAt (fun y : ℝ × ℝ => (θ + y.2, y.1)) 0)).tendsto
      simpa only [comp_apply, hm0, hσt, Prod.fst_zero, Prod.snd_zero, add_zero] using h
    have hm' : Tendsto m (𝓝 0) (𝓝 (τ t)) := hm0 ▸ hms.continuousAt.tendsto
    filter_upwards [hlim.eventually hT, hm'.eventually hστ,
      (continuous_snd.tendsto' (0 : ℝ × ℝ) 0 rfl).eventually
        ((hadd hψ 0).continuousAt.eventually_ne hψ0)] with y hy hmy hψy
    refine hy ?_
    rw [hmy]
    simp only [m, χ]
    field_simp
    ring
  · intro u v huv
    have h := fun w => DFunLike.congr_fun huv w
    simp only [hB, hMa] at h
    have h5 := h (1, 0)
    have h6 := h (0, 1)
    simp only [mul_one, mul_zero, sub_zero, zero_sub] at h5 h6
    exact Prod.ext (mul_left_cancel₀ hχ0.ne' (mul_right_cancel₀ hσ'.ne' h5))
      (mul_left_cancel₀ hκ.ne' (neg_injective (mul_right_cancel₀ hσ'.ne' h6)))
  · rw [hB, hMa]
    simpa using mul_pos hχ0 hσ'
  · rw [hB, hMa]
    simpa using mul_pos hκ hσ'

end StatementNotions
