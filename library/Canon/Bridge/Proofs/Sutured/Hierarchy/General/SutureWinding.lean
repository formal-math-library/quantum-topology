/-
Maps that wind a given number of times along one suture.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.OneWay
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Winding

/-!
# Maps winding along a suture

About a point of a suture a third coordinate completes the height and the suture function.  A map
that climbs by full turns over a short interval of that coordinate and is minus one elsewhere near
the sutures winds any given number of times along the suture, with monotone angle, and crosses it
transversally at each value one.

## Main results

* `Canon.Sutured.Piece.exists_winding_near_sutures`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

omit [SigmaCompactSpace N] in
/-- A smooth function that near a point of a suture is the third coordinate beside the height and
the suture function, with the arc of the suture on which it runs over an interval. -/
private theorem exists_suture_coordinate {x : N} (hx : x ∈ P.sutures) :
    ∃ (u : N → ℝ) (O : Set N) (γ : ℝ → N) (r : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ IsOpen O ∧
      0 < r ∧
      (∀ y ∈ O, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
        (fun z => ((P.height z, P.sign z), u z)) y)) ∧
      InjOn u (P.sutures ∩ O) ∧ ContinuousOn γ (Icc (u x - 2 * r) (u x + 2 * r)) ∧
      γ (u x) = x ∧
      ∀ s ∈ Icc (u x - 2 * r) (u x + 2 * r), γ s ∈ P.sutures ∩ O ∧ u (γ s) = s := by
  set F : N → ℝ × ℝ := fun y => (P.height y, P.sign y)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ F :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x
  have hD : Surjective D :=
    P.transverse x hx.1 (by rw [hx.2, abs_zero]; exact zero_le_one)
  obtain ⟨k, hk, hk0⟩ : ∃ k, D k = 0 ∧ k ≠ 0 := by
    by_contra! h
    have := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
      ((injective_iff_map_eq_zero _).2 h)
    simp at this
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, k l ≠ 0 := by
    by_contra! h
    exact hk0 (PiLp.ext h)
  let pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj l
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  let χ : SmoothBumpFunction (𝓡 3) x := Classical.arbitrary _
  set u : N → ℝ := fun y => χ y • pr (c y)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    χ.contMDiff_smul (pr.contMDiff.comp_contMDiffOn contMDiffOn_chart)
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) c x (ContinuousLinearMap.id ℝ _) := by
    have h := (mdifferentiableAt_extChartAt (I := 𝓡 3)
      (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    simpa [c] using h
  have hud : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) u x pr := by
    refine ((pr.comp_id : pr.comp (ContinuousLinearMap.id ℝ _) = pr) ▸
      (pr.hasFDerivAt (x := c x)).hasMFDerivAt.comp x hc).congr_of_eventuallyEq ?_
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp only [u, comp_apply, hy, Pi.one_apply, one_smul]
  set G : N → (ℝ × ℝ) × ℝ := fun y => (F y, u y)
  have hFd := ((hF x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
  have hGd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) G x (D.prod pr) :=
    ⟨hFd.1.prodMk hud.1, hFd.2.prodMk hud.2⟩
  have hsurj : Surjective (D.prod pr) := by
    rintro ⟨a, t⟩
    obtain ⟨v, hv⟩ := hD a
    refine ⟨v + ((t - pr v) / pr k) • k, ?_⟩
    have hl' : pr k ≠ 0 := hl
    simp [hv, hk, div_mul_cancel₀ _ hl']
  have hbij : Bijective (D.prod pr) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D.prod pr).toLinearMap) (by simp)).2 hsurj, hsurj⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (hF.prodMk_space hu).contMDiffOn (mem_univ x) (by rw [hGd.mfderiv]; exact hbij)
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsur : ∀ y ∈ Φ.source, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) G y) := fun y hy => by
    have hev : G =ᶠ[𝓝 y] Φ := eventually_of_mem (Φ.open_source.mem_nhds hy) fun z hz => hΦ hz
    rw [hev.mfderiv_eq]
    exact OpenPartialHomeomorph.MDifferentiable.mfderiv_surjective
      (e := Φ.toOpenPartialHomeomorph)
      ⟨Φ.mdifferentiableOn hne, Φ.symm.mdifferentiableOn hne⟩ hy
  have hGx : Φ x = ((0 : ℝ × ℝ), u x) := (hΦ hxΦ).symm.trans (Prod.ext (Prod.ext hx.1 hx.2) rfl)
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 ((Φ.open_target.preimage
    (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => ((0 : ℝ × ℝ), t))).mem_nhds
      (show ((0 : ℝ × ℝ), u x) ∈ Φ.target from hGx ▸ Φ.toPartialEquiv.map_source hxΦ))
  have hmem : ∀ s ∈ Icc (u x - 2 * (ε / 4)) (u x + 2 * (ε / 4)),
      ((0 : ℝ × ℝ), s) ∈ Φ.target := fun s hs =>
    hεT (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  refine ⟨u, Φ.source, fun s => Φ.symm ((0 : ℝ × ℝ), s), ε / 4, hu, Φ.open_source,
    by linarith, hsur, fun y hy z hz hyz => ?_, ?_, ?_, fun s hs => ?_⟩
  · refine Φ.toPartialEquiv.injOn hy.2 hz.2 ?_
    show Φ y = Φ z
    rw [← hΦ hy.2, ← hΦ hz.2]
    exact Prod.ext (Prod.ext (hy.1.1.trans hz.1.1.symm) (hy.1.2.trans hz.1.2.symm)) hyz
  · exact Φ.symm.contMDiffOn.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hmem
  · show Φ.symm ((0 : ℝ × ℝ), u x) = x
    rw [← hGx]
    exact Φ.toPartialEquiv.left_inv hxΦ
  · set y := Φ.symm ((0 : ℝ × ℝ), s)
    have hy : y ∈ Φ.source := Φ.toPartialEquiv.map_target (hmem s hs)
    have hGy : G y = ((0 : ℝ × ℝ), s) :=
      (hΦ hy).trans (Φ.toPartialEquiv.right_inv (hmem s hs))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hGy
    exact ⟨⟨⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩, hy⟩, h2⟩

/-- A parameter of each suture along which, for every whole number, some map winds that often with
monotone angle and crosses transversally. -/
theorem exists_winding_near_sutures {x : N} (hx : x ∈ P.sutures) :
    ∃ c : connectedComponentIn P.sutures x ≃ₜ Circle, ∀ d : ℤ,
      ∃ (f : N → ℂ) (θ : ℝ → ℝ) (O : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧ IsOpen O ∧
        P.sutures ⊆ O ∧ (∀ y ∈ O, ‖f y‖ = 1) ∧ Continuous θ ∧
        (∀ t, (Circle.exp (θ t) : ℂ) = f (c.symm (Circle.exp t))) ∧
        (∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) ∧ (0 ≤ d → Monotone θ) ∧ (d ≤ 0 → Antitone θ) ∧
        (d = 0 → ∀ y, f y = -1) ∧
        ∀ y ∈ P.sutures, f y = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun z => (P.height z, P.sign z, (f z).im)) y) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨u, O, γ, r, hu, hO, hr, hsur, hinj, hγ, hγx, hγO⟩ := exists_suture_coordinate hx
  set lo := u x - 2 * r
  set hi := u x + 2 * r
  have hlh : lo ≤ hi := by simp only [lo, hi]; linarith
  set A := γ '' Icc lo hi
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn hγ
  have hAO : A ⊆ P.sutures ∩ O := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hγO s hs).1
  have hAC : A ⊆ connectedComponentIn P.sutures x :=
    (isPreconnected_Icc.image γ hγ).subset_connectedComponentIn
      ⟨u x, ⟨by simp only [lo]; linarith, by simp only [hi]; linarith⟩, hγx⟩
      fun y hy => (hAO hy).1
  -- a climb by one turn
  set T : ℝ → ℝ := fun s => Real.smoothTransition ((s - (u x - r)) / (2 * r))
  have hTc : ContDiff ℝ ∞ T :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hT0 : ∀ s ≤ u x - r, T s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hT1 : ∀ s, u x + r ≤ s → T s = 1 := fun s hs => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hTm : Monotone T := fun a b hab =>
    Real.smoothTransition.monotone (by gcongr)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hO.isClosed_compl hA.isClosed (Set.disjoint_left.2 fun y hy hy' => hy (hAO hy').2)
  set E : ℝ → ℂ := fun s => (Circle.exp (2 * π * T s) : ℂ)
  have hE : ContDiff ℝ ∞ E := by
    simp only [E, Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hTc)).mul contDiff_const).cexp
  have hE0 : ∀ s, s ≤ u x - r ∨ u x + r ≤ s → E s = 1 := fun s hs => by
    rcases hs with hs | hs
    · simp [E, hT0 s hs]
    · simp [E, hT1 s hs]
  set β : N → ℂ := fun y => 1 + ((χ y : ℝ) : ℂ) * (E (u y) - 1)
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ β :=
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 + ((q.1 : ℝ) : ℂ) * (E q.2 - 1) from
      contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        ((hE.comp contDiff_snd).sub contDiff_const))).contMDiff.comp
      (χ.contMDiff.prodMk_space hu)
  have hloc : ∀ y ∈ P.sutures,
      (y ∈ A ∧ ∀ᶠ z in 𝓝 y, β z = E (u z)) ∨ (y ∉ A ∧ ∀ᶠ z in 𝓝 y, β z = 1) := by
    intro y hy
    by_cases hyA : y ∈ A
    · refine Or.inl ⟨hyA, ?_⟩
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hyA)] with z hz
      simp [β, hz]
    refine Or.inr ⟨hyA, ?_⟩
    by_cases hyO : y ∈ O
    swap
    · filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet (show y ∈ Oᶜ from hyO))] with z hz
      simp [β, hz]
    have hout : u y ∉ Icc lo hi := fun h =>
      hyA ⟨u y, h, hinj (hγO _ h).1 ⟨hy, hyO⟩ (hγO _ h).2⟩
    have hev : ∀ᶠ z in 𝓝 y, u z ≤ u x - r ∨ u x + r ≤ u z := by
      rcases not_and_or.1 hout with h | h
      · filter_upwards [hu.continuous.continuousAt.eventually (gt_mem_nhds (not_le.1 h))] with z hz
        exact Or.inl (le_of_lt (by simp only [lo] at hz; linarith))
      · filter_upwards [hu.continuous.continuousAt.eventually (lt_mem_nhds (not_le.1 h))] with z hz
        exact Or.inr (le_of_lt (by simp only [hi] at hz; linarith))
    filter_upwards [hev] with z hz
    simp [β, hE0 _ hz]
  have hnorm : ∀ y ∈ P.sutures, ∀ᶠ z in 𝓝 y, ‖β z‖ = 1 := fun y hy => by
    rcases hloc y hy with ⟨-, h⟩ | ⟨-, h⟩ <;> filter_upwards [h] with z hz
    · rw [hz]; exact Circle.norm_coe _
    · rw [hz, norm_one]
  -- a parameter along which the arc runs upwards
  obtain ⟨c₀⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
  obtain ⟨c, Λ, hΛ, hΛmono, hcΛ⟩ : ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (Λ : ℝ → ℝ),
      ContinuousOn Λ (Icc lo hi) ∧ StrictMonoOn Λ (Icc lo hi) ∧
      ∀ s ∈ Icc lo hi, (c.symm (Circle.exp (Λ s)) : N) = γ s := by
    set w : ℝ → Circle := fun s => c₀ ⟨γ (projIcc lo hi hlh s),
      hAC (mem_image_of_mem γ (projIcc lo hi hlh s).2)⟩
    have hw : Continuous w := c₀.continuous.comp ((hγ.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s => Subtype.coe_prop _).subtype_mk _)
    obtain ⟨L, hL, hLw⟩ := exists_circleExp_lift hw 0
    have hLs : ∀ s ∈ Icc lo hi, (c₀.symm (Circle.exp (2 * π * L s)) : N) = γ s := fun s hs => by
      rw [hLw s, c₀.symm_apply_apply]
      simp [projIcc_of_mem hlh hs]
    have hLi : InjOn (fun s => 2 * π * L s) (Icc lo hi) := fun a ha b hb hab => by
      rw [← (hγO a ha).2, ← (hγO b hb).2, ← hLs a ha, ← hLs b hb,
        show 2 * π * L a = 2 * π * L b from hab]
    rcases (continuous_const.mul hL).continuousOn.strictMonoOn_of_injOn_Icc' hlh hLi with h | h
    · exact ⟨c₀, _, (continuous_const.mul hL).continuousOn, h, hLs⟩
    · refine ⟨c₀.trans (Homeomorph.inv Circle), fun s => -(2 * π * L s),
        (continuous_const.mul hL).neg.continuousOn, fun a ha b hb hab => neg_lt_neg (h ha hb hab),
        fun s hs => ?_⟩
      simpa [Circle.exp_neg] using hLs s hs
  set p : ℝ → N := fun t => (c.symm (Circle.exp t) : N)
  have hpc : Continuous p :=
    continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
  have hps : ∀ t, p t ∈ P.sutures := fun t =>
    connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2
  have hpeq : ∀ {a b : ℝ}, p a = p b → ∃ m : ℤ, a = b + m * (2 * π) := fun h =>
    Circle.exp_eq_exp.1 (c.symm.injective (Subtype.ext h))
  set a := Λ lo
  set b := Λ hi
  have hloI : lo ∈ Icc lo hi := left_mem_Icc.2 hlh
  have hhiI : hi ∈ Icc lo hi := right_mem_Icc.2 hlh
  have hab : a < b := hΛmono hloI hhiI (by simp only [lo, hi]; linarith)
  have hba : b < a + 2 * π := by
    by_contra! h
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc hlh hΛ
      (show a + 2 * π ∈ Icc (Λ lo) (Λ hi) from ⟨by linarith [Real.two_pi_pos], h⟩)
    have : γ s = γ lo := by
      rw [← hcΛ s hs, ← hcΛ lo hloI, hsv,
        Circle.exp_eq_exp.2 ⟨1, by rw [Int.cast_one, one_mul]⟩]
    have := congrArg u this
    rw [(hγO s hs).2, (hγO lo hloI).2] at this
    subst this
    linarith [Real.two_pi_pos]
  have himg : ∀ t ∈ Icc a b, ∃ s ∈ Icc lo hi, Λ s = t ∧ p t = γ s := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hlh hΛ ht
    exact ⟨s, hs, rfl, hcΛ s hs⟩
  obtain ⟨θ, hθ, hθe⟩ : ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, (Circle.exp (θ t) : ℂ) = β (p t) := by
    have hcont : Continuous fun t : ℝ => (⟨β (p t), mem_sphere_zero_iff_norm.2
        (hnorm _ (hps t)).self_of_nhds⟩ : Circle) := (hβ.continuous.comp hpc).subtype_mk _
    obtain ⟨L, hL, hLe⟩ := exists_circleExp_lift hcont 0
    exact ⟨fun t => 2 * π * L t, continuous_const.mul hL, fun t => congrArg Subtype.val (hLe t)⟩
  set gβ : ℝ → Circle := fun t => Circle.exp (θ t)
  -- along the arc the angle is that of the climb, off it it stays
  have hW : Continuous fun t => 2 * π * T (u (p t)) :=
    continuous_const.mul (hTc.continuous.comp (hu.continuous.comp hpc))
  obtain ⟨k₁, hk₁⟩ := exists_sub_eq_const_of_circleLift (g := gβ) isPreconnected_Icc
    hθ.continuousOn hW.continuousOn (fun t _ => rfl)
    fun t (ht : t ∈ Icc a b) => by
      obtain ⟨s, hs, -, hpt⟩ := himg t ht
      refine Circle.ext ?_
      rw [hθe]
      rcases hloc _ (hps t) with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h.self_of_nhds]
      · exact absurd ⟨s, hs, hpt.symm⟩ h
  have hone : ∀ t ∈ Icc b (a + 2 * π), β (p t) = 1 := fun t ht => by
    have hend : ∀ s ∈ Icc lo hi, (s ≤ u x - r ∨ u x + r ≤ s) → p t = γ s → β (p t) = 1 :=
      fun s hs hs' hpt => by
        rcases hloc _ (hps t) with ⟨-, h⟩ | ⟨h, -⟩
        · rw [h.self_of_nhds, hpt, (hγO s hs).2, hE0 s hs']
        · exact absurd ⟨s, hs, hpt.symm⟩ h
    rcases ht.1.eq_or_lt with rfl | h1
    · exact hend hi hhiI (Or.inr (by simp only [hi]; linarith)) (hcΛ hi hhiI)
    rcases ht.2.eq_or_lt with rfl | h2
    · refine hend lo hloI (Or.inl (by simp only [lo]; linarith)) ?_
      rw [← hcΛ lo hloI]
      simp only [p, Circle.exp_eq_exp.2 (⟨1, by rw [Int.cast_one, one_mul]⟩ :
        ∃ m : ℤ, a + 2 * π = Λ lo + m * (2 * π))]
    rcases hloc _ (hps t) with ⟨⟨s, hs, hpt⟩, -⟩ | ⟨-, h⟩
    · obtain ⟨m, hm⟩ := hpeq (show p t = p (Λ s) by rw [← hpt]; exact (hcΛ s hs).symm)
      have ha' : a ≤ Λ s := hΛmono.monotoneOn hloI hs hs.1
      have hb' : Λ s ≤ b := hΛmono.monotoneOn hs hhiI hs.2
      have hm0 : (0 : ℝ) < m := by nlinarith [Real.two_pi_pos]
      have hm1 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
      have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast hm0, by exact_mod_cast hm1⟩
      omega
    · exact h.self_of_nhds
  obtain ⟨k₂, hk₂⟩ := exists_sub_eq_const_of_circleLift (g := gβ) isPreconnected_Icc
    hθ.continuousOn (continuous_const (y := (0 : ℝ))).continuousOn (fun t _ => rfl)
    fun t (ht : t ∈ Icc b (a + 2 * π)) => Circle.ext (by
      rw [Circle.exp_zero, Circle.coe_one, hθe, hone t ht])
  have hua : u (p a) = lo := by
    rw [show p a = γ lo from hcΛ lo hloI]; exact (hγO lo hloI).2
  have hub : u (p b) = hi := by
    rw [show p b = γ hi from hcΛ hi hhiI]; exact (hγO hi hhiI).2
  have hjump : θ (a + 2 * π) = θ a + 2 * π := by
    have h1 := hk₁ a (left_mem_Icc.2 hab.le)
    have h2 := hk₁ b (right_mem_Icc.2 hab.le)
    have h3 := hk₂ b (left_mem_Icc.2 hba.le)
    have h4 := hk₂ (a + 2 * π) (right_mem_Icc.2 hba.le)
    rw [hua, hT0 lo (by simp only [lo]; linarith)] at h1
    rw [hub, hT1 hi (by simp only [hi]; linarith)] at h2
    linarith
  have hshift : Periodic (fun t => θ t - t) (2 * π) := by
    obtain ⟨s, hs⟩ := exists_angle_shift (φ := β) hθ hθe 1
    simp only [Int.cast_one, one_mul] at hs
    intro t
    simp only [hs t]
    linarith [hs a]
  have hmono : Monotone θ := by
    have hI : MonotoneOn θ (Icc a (a + 2 * π)) := by
      rw [← Icc_union_Icc_eq_Icc hab.le hba.le]
      refine MonotoneOn.union_right (fun t ht t' ht' hle => ?_) (fun t ht t' ht' _ => ?_)
        (isGreatest_Icc hab.le) (isLeast_Icc hba.le)
      · obtain ⟨s, hs, hst, hpt⟩ := himg t ht
        obtain ⟨s', hs', hst', hpt'⟩ := himg t' ht'
        have h1 := hk₁ t ht
        have h2 := hk₁ t' ht'
        rw [hpt, (hγO s hs).2] at h1
        rw [hpt', (hγO s' hs').2] at h2
        have : T s ≤ T s' := hTm (by
          by_contra! hlt
          linarith [hΛmono hs' hs hlt])
        nlinarith [Real.two_pi_pos]
      · linarith [hk₂ t ht, hk₂ t' ht']
    intro t t' hle
    have hπ := Real.two_pi_pos
    set n := ⌊(t - a) / (2 * π)⌋
    set n' := ⌊(t' - a) / (2 * π)⌋
    have hred : ∀ q, q - ⌊(q - a) / (2 * π)⌋ * (2 * π) ∈ Icc a (a + 2 * π) ∧
        θ q = θ (q - ⌊(q - a) / (2 * π)⌋ * (2 * π)) + ⌊(q - a) / (2 * π)⌋ * (2 * π) := fun q => by
      have h1 := (le_div_iff₀ hπ).1 (Int.floor_le ((q - a) / (2 * π)))
      have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((q - a) / (2 * π)))
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have := hshift.int_mul ⌊(q - a) / (2 * π)⌋ (q - ⌊(q - a) / (2 * π)⌋ * (2 * π))
      simp only [sub_add_cancel] at this
      linarith
    obtain ⟨ht, hθt⟩ := hred t
    obtain ⟨ht', hθt'⟩ := hred t'
    rw [show ⌊(t - a) / (2 * π)⌋ = n from rfl] at ht hθt
    rw [show ⌊(t' - a) / (2 * π)⌋ = n' from rfl] at ht' hθt'
    have hn : n ≤ n' := Int.floor_le_floor (by gcongr)
    rcases hn.eq_or_lt with he | hlt
    · have hc : ((n : ℤ) : ℝ) = n' := congrArg Int.cast he
      have := hI ht ht' (by rw [hc]; linarith)
      rw [hθt, hθt']
      rw [hc] at this ⊢
      linarith
    · have hn1 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
      have h1 := hI ht (right_mem_Icc.2 (by linarith)) ht.2
      have h2 := hI (left_mem_Icc.2 (by linarith)) ht' ht'.1
      rw [hθt, hθt']
      nlinarith
  -- its powers
  refine ⟨c, fun d => ?_⟩
  set m : ℂ → ℂ := fun z => -((if 0 ≤ d then z else conj z) ^ d.natAbs)
  have hm : ContDiff ℝ ∞ m := by
    by_cases hd : 0 ≤ d
    · simp only [m, if_pos hd]; exact (contDiff_id.pow _).neg
    · simp only [m, if_neg hd]; exact (Complex.conjCLE.contDiff.pow _).neg
  have hme : ∀ s : ℝ, m (Circle.exp s) = (Circle.exp (π + d * s) : ℂ) := fun s => by
    have hneg : (Circle.exp (π + d * s) : ℂ) = -(Circle.exp (d * s) : ℂ) := by
      rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I, neg_one_mul]
    rw [hneg]
    simp only [m, neg_inj]
    rcases le_or_gt 0 d with hd | hd
    · rw [if_pos hd]
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      simp only [Int.natAbs_natCast, Int.cast_natCast, Circle.coe_exp, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    · rw [if_neg hd.not_ge, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
      obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hd
      simp only [Int.natAbs_negSucc, Circle.coe_exp, ← Complex.exp_nat_mul, Int.cast_negSucc]
      push_cast
      ring_nf
  have hm1 : m 1 = -1 := by simp [m]
  refine ⟨fun y => m (β y), fun t => π + d * θ t, interior {y | ‖β y‖ = 1},
    hm.contMDiff.comp hβ, isOpen_interior,
    fun y hy => mem_interior_iff_mem_nhds.2 (hnorm y hy), fun y hy => ?_, ?_, fun t => ?_,
    fun t => ?_, fun hd => ?_, fun hd => ?_, fun hd y => ?_, fun y hy h1 => ?_⟩
  · have h1 : ‖β y‖ = 1 := interior_subset (s := {y | ‖β y‖ = 1}) hy
    simp only [m, norm_neg, norm_pow]
    split_ifs <;> simp [h1]
  · exact continuous_const.add (continuous_const.mul hθ)
  · rw [← hme, hθe]
  · have := hshift t
    simp only at this
    linear_combination (d : ℝ) * this
  · exact fun t t' h => by
      have := mul_le_mul_of_nonneg_left (hmono h) (show (0 : ℝ) ≤ d by exact_mod_cast hd)
      show π + d * θ t ≤ π + d * θ t'
      linarith
  · exact fun t t' h => by
      have := mul_le_mul_of_nonpos_left (hmono h) (show (d : ℝ) ≤ 0 by exact_mod_cast hd)
      show π + d * θ t' ≤ π + d * θ t
      linarith
  · simp [m, hd]
  · change m (β y) = 1 at h1
    have hd : (d : ℝ) ≠ 0 := fun h0 => by
      simp [m, Int.cast_eq_zero.1 h0] at h1
      norm_num at h1
    rcases hloc y hy with ⟨hyA, hev⟩ | ⟨-, hev⟩
    swap
    · rw [hev.self_of_nhds, hm1] at h1
      norm_num at h1
    have hin : 0 < (u y - (u x - r)) / (2 * r) ∧ (u y - (u x - r)) / (2 * r) < 1 := by
      have hne : ¬ (u y ≤ u x - r ∨ u x + r ≤ u y) := fun h => by
        rw [hev.self_of_nhds, hE0 _ h, hm1] at h1
        norm_num at h1
      push Not at hne
      exact ⟨div_pos (by linarith [hne.1]) (by linarith), (div_lt_one (by linarith)).2
        (by linarith [hne.2])⟩
    set v : ℝ → ℝ := fun s => Real.sin (π + d * (2 * π * T s))
    have heq : (fun z => (P.height z, P.sign z, (m (β z)).im)) =ᶠ[𝓝 y]
        fun z => (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, v q.2))
          ((P.height z, P.sign z), u z) := by
      filter_upwards [hev] with z hz
      simp only [hz, E, hme]
      simp only [v, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [heq.mfderiv_eq]
    set D : ℝ := deriv Real.smoothTransition ((u y - (u x - r)) / (2 * r)) * (1 / (2 * r))
    have hTd : HasDerivAt T D (u y) := by
      have := (hasDerivAt_smoothTransition ((u y - (u x - r)) / (2 * r))).comp (u y)
        (((hasDerivAt_id' (u y)).sub_const (u x - r)).div_const (2 * r))
      simpa [T, D, Function.comp_def] using this
    set w : ℝ := Real.cos (π + d * (2 * π * T (u y))) * (d * (2 * π * D))
    have hv : HasDerivAt v w (u y) :=
      (((hTd.const_mul (2 * π)).const_mul (d : ℝ)).const_add π).sin
    have hcos : Real.cos (π + d * (2 * π * T (u y))) = 1 := by
      have := congrArg Complex.re h1
      rwa [hev.self_of_nhds, hme, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.one_re]
        at this
    have hw : w ≠ 0 := by
      simp only [w, hcos, one_mul, D]
      exact mul_ne_zero hd (mul_ne_zero (by positivity)
        (mul_ne_zero (deriv_smoothTransition_pos hin.1 hin.2).ne' (by positivity)))
    set q₀ : (ℝ × ℝ) × ℝ := ((P.height y, P.sign y), u y)
    let L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (w • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))
    have hq : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, v q.2)) L q₀ :=
      (hasFDerivAt_fst.comp q₀ hasFDerivAt_fst).prodMk
        ((hasFDerivAt_snd.comp q₀ hasFDerivAt_fst).prodMk
          (hv.comp_hasFDerivAt (f := fun q : (ℝ × ℝ) × ℝ => q.2) q₀ hasFDerivAt_snd))
    refine surjective_mfderiv_comp (F := fun z => ((P.height z, P.sign z), u z)) hq.differentiableAt
      (((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign).prodMk_space hu) y
        |>.mdifferentiableAt (by simp)) ?_ (hsur y (hAO hyA).2)
    rw [hq.fderiv]
    rintro ⟨e₁, e₂, e₃⟩
    exact ⟨((e₁, e₂), e₃ / w), by
      simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hw]⟩

end Canon.Sutured.Piece

end
