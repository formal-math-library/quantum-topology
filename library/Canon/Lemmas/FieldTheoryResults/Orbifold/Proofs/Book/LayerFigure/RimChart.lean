/-
The chart of the surface of the rounded handlebody at a rim.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Port.Topology.Plane.Smoothing.RegularPoint
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SheetGerm

/-!
# The chart at a rim

Coordinates `(b, s)` of the plane with the boundary of the disc with holes at `b = 0` give a
smooth chart `(t, s)` of the surface there, with `b = t ^ 2` and the upper sheet at `0 ≤ t`: the
signed coordinate of a triangle and its mirror image is `t * |t|`.

## Main results

* `FieldTheoryResults.Orbifold.isLocalDiffeomorphAt_rimChart`: the chart.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.HandlebodyProfile (profile rounded Surface)
open Canon.StandardSurface (lift sign)
open Canon.RegularFunction (incl)
open Port (IsRegularAt)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {Δ : ℝ × ℝ → ℝ × ℝ}

/-- The profile over the plane is smooth. -/
theorem contDiff_planeProfile (g : ℕ) : ContDiff ℝ ∞ (planeProfile g) :=
  (Canon.HandlebodyProfile.contDiff_profile g).comp (Skein.ofCoords3.contDiff.comp (by fun_prop))

/-- Where it vanishes the profile over the plane has no critical point. -/
theorem fderiv_planeProfile_ne_zero {u : ℝ × ℝ} (hu : planeProfile g u = 0) :
    fderiv ℝ (planeProfile g) u ≠ 0 := by
  intro h0
  set q : EuclideanSpace ℝ (Fin 3) := !₂[u.1, u.2, 0]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have e : rounded g = fun p => planeProfile g (L p) - p 2 ^ 2 := funext fun p => by
    rw [rounded, planeProfile_eq, Canon.HandlebodyProfile.profile_congr
      (q' := !₂[(L p).1, (L p).2, 0]) (by simp [L]) (by simp [L])]
  have hq : rounded g q = 0 := by simp [e, L, q, hu]
  refine Canon.HandlebodyProfile.fderiv_rounded_ne_zero hq ?_
  have h1 : HasFDerivAt (fun p => planeProfile g (L p)) ((fderiv ℝ (planeProfile g) u).comp L) q :=
    HasFDerivAt.comp q (g := planeProfile g) (by
      rw [show L q = u by simp [L, q]]
      exact ((contDiff_planeProfile g).differentiable (by simp) u).hasFDerivAt) L.hasFDerivAt
  have h2 := h1.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.pow 2 (x := q))
  rw [e]
  refine (h2.congr_fderiv ?_).fderiv
  ext v
  simp [h0, q]

/-- The slope along the first coordinate. -/
def firstSlope (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, fderiv ℝ f (v * z.1, z.2) (1, 0)

/-- The slope is smooth and gives the increment along the first coordinate. -/
theorem firstSlope_spec {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (firstSlope f) ∧ (∀ z, f z = f (0, z.2) + z.1 * firstSlope f z) ∧
      ∀ s, firstSlope f (0, s) = fderiv ℝ f (0, s) (1, 0) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine ⟨contDiff_intervalIntegral_of_contDiff
    ((h1.comp (by fun_prop : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.2 * p.1.1, p.1.2))).clm_apply
      contDiff_const), fun z => ?_, fun s => by simp [firstSlope]⟩
  have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => f (v * z.1, z.2))
      (z.1 * fderiv ℝ f (v * z.1, z.2) (1, 0)) v := fun v => by
    have hline : HasDerivAt (fun v : ℝ => ((v * z.1, z.2) : ℝ × ℝ)) (z.1 • (1, 0)) v := by
      simpa using ((hasDerivAt_id v).mul_const z.1).prodMk (hasDerivAt_const v z.2)
    have := (hf.differentiable (by simp) (v * z.1, z.2)).hasFDerivAt.comp_hasDerivAt v hline
    rw [map_smul, smul_eq_mul] at this
    exact this
  have hc : Continuous fun v : ℝ => fderiv ℝ f (v * z.1, z.2) (1, 0) :=
    (h1.continuous.comp (by fun_prop : Continuous fun v : ℝ => ((v * z.1, z.2) : ℝ × ℝ))).clm_apply
      continuous_const
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    ((continuous_const.mul hc).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at key
  rw [firstSlope, key]
  simp

/-- **The chart at a rim.**  If smooth coordinates of the plane have the boundary at `b = 0` and
the inside at `0 < b`, then `(t, s)` with `b = t ^ 2`, read above for `0 ≤ t` and below otherwise,
is a chart of the surface, in which, near the origin, a curve increases the height over the plane
when its first coordinate increases and its second changes at most `C` times as fast. -/
theorem isLocalDiffeomorphAt_rimChart (hΔ : ContDiff ℝ ∞ Δ) (hreg : IsRegularAt Δ 0)
    (hzero : ∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0)
    (hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < planeProfile g (Δ (b, 0))) :
    (∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 ≤ planeProfile g (Δ (z.1 ^ 2, z.2))) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
        (fun z : ℝ × ℝ => lift g (decide (0 ≤ z.1)) (Δ (z.1 ^ 2, z.2))) 0 ∧
      ∀ C : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = z → 0 < d →
        |v| ≤ C * d → HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (fun s =>
          incl (lift g (decide (0 ≤ (γ s).1)) (Δ ((γ s).1 ^ 2, (γ s).2))) 2) h s := by
  set G : ℝ × ℝ → ℝ := fun z => planeProfile g (Δ z) with hGdef
  have hG : ContDiff ℝ ∞ G := (contDiff_planeProfile g).comp hΔ
  obtain ⟨hK, hGK, hK0⟩ := firstSlope_spec hG
  set K := firstSlope G
  have hG0 : G 0 = 0 := hzero.self_of_nhds
  -- the slope at the point is positive
  have hKpos : 0 < K 0 := by
    have hnn : 0 ≤ K 0 := by
      have hlim : Tendsto (fun b : ℝ => K (b, 0)) (𝓝[>] 0) (𝓝 (K 0)) :=
        ((hK.continuous.comp (by fun_prop : Continuous fun b : ℝ => ((b, 0) : ℝ × ℝ))).tendsto'
          0 _ rfl).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [hpos, self_mem_nhdsWithin] with b hb hb0
      have := hGK (b, 0)
      rw [show G (0, (b, (0 : ℝ)).2) = 0 from hG0, zero_add] at this
      exact (pos_of_mul_pos_right (this ▸ hb) (mem_Ioi.1 hb0).le).le
    refine hnn.lt_of_ne fun hne => ?_
    have hs : fderiv ℝ G 0 (0, 1) = 0 := by
      have hl : HasDerivAt (fun s : ℝ => G (0, s)) (fderiv ℝ G 0 (0, 1)) 0 :=
        (hG.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)) rfl
      exact hl.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq hzero)
    have hb : fderiv ℝ G 0 (1, 0) = 0 := (hK0 0).symm.trans hne.symm
    refine fderiv_planeProfile_ne_zero (show planeProfile g (Δ 0) = 0 from hG0)
      (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := hreg.bijective.2 v
    have hcomp : fderiv ℝ G 0 = (fderiv ℝ (planeProfile g) (Δ 0)).comp (fderiv ℝ Δ 0) :=
      fderiv_comp 0 ((contDiff_planeProfile g).differentiable (by simp) _) hreg.differentiableAt
    rw [zero_apply, ← ContinuousLinearMap.comp_apply, ← hcomp,
      show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, hb, hs, smul_zero, smul_zero, add_zero]
  set u : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 ^ 2, z.2) with hu
  have hu0 : u 0 = 0 := by simp [hu]
  have huC : ContDiff ℝ ∞ u := by simp only [hu]; fun_prop
  have hut : Tendsto u (𝓝 0) (𝓝 0) := huC.continuous.tendsto' _ _ hu0
  have hzero' : ∀ᶠ z : ℝ × ℝ in 𝓝 0, G (0, z.2) = 0 :=
    (continuous_snd.tendsto' (0 : ℝ × ℝ) 0 rfl).eventually hzero
  have hKev : ∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 < K (u z) :=
    hut.eventually (hK.continuous.continuousAt.eventually (eventually_gt_nhds hKpos))
  have hprof : ∀ᶠ z : ℝ × ℝ in 𝓝 0, G (u z) = z.1 ^ 2 * K (u z) := by
    filter_upwards [hzero'] with z hz
    rw [hGK (u z), show G (0, (u z).2) = 0 from hz, zero_add]
  have hnn : ∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 ≤ planeProfile g (Δ (u z)) := by
    filter_upwards [hprof, hKev] with z hz hk
    rw [show planeProfile g (Δ (u z)) = z.1 ^ 2 * K (u z) from hz]
    exact mul_nonneg (sq_nonneg _) hk.le
  set χ : ℝ × ℝ → Surface g := fun z => lift g (decide (0 ≤ z.1)) (Δ (u z))
  let S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z =>
    !₂[(Δ (u z)).1, (Δ (u z)).2, z.1 * √(K (u z))]
  have hS : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ S z := by
    filter_upwards [hKev] with z hk
    refine contDiffAt_piLp _ |>.2 fun i => ?_
    fin_cases i
    · simpa [S] using ((hΔ.comp huC).fst).contDiffAt
    · simpa [S] using ((hΔ.comp huC).snd).contDiffAt
    · simpa [S] using contDiffAt_fst.mul ((hK.comp huC).contDiffAt.sqrt hk.ne')
  have hev : incl ∘ χ =ᶠ[𝓝 0] S := by
    filter_upwards [hnn, hprof, hKev] with z hz hp hk
    rw [comp_apply, incl_sheet hz, show planeProfile g (Δ (u z)) = z.1 ^ 2 * K (u z) from hp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 z.1 with h | h
    · simp [S, sign, h, abs_of_nonneg h]
    · simp [S, sign, not_le.2 h, abs_of_neg h]
  refine ⟨hnn, ?_, fun C => ?_⟩
  swap
  · -- the height over the plane increases
    set f : ℝ × ℝ → ℝ := fun z => z.1 * √(K (u z))
    have hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z := by
      filter_upwards [hKev] with z hk
      exact contDiffAt_fst.mul ((hK.comp huC).contDiffAt.sqrt hk.ne')
    have hf0 : HasFDerivAt f (√(K 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
      have hk := (((hK.comp huC).contDiffAt (x := 0)).sqrt
        (by simpa [hu0] using hKpos.ne')).differentiableAt (by simp) |>.hasFDerivAt
      refine ((hasFDerivAt_fst (p := (0 : ℝ × ℝ))).mul hk).congr_fderiv ?_
      simp [hu0]
    have hc : ContinuousAt (fderiv ℝ f) 0 :=
      (hf.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    have hlim : ContinuousAt
        (fun z => fderiv ℝ f z (1, 0) - |C| * |fderiv ℝ f z (0, 1)|) 0 := by fun_prop
    have hpos0 : 0 < fderiv ℝ f 0 (1, 0) - |C| * |fderiv ℝ f 0 (0, 1)| := by
      simpa [hf0.fderiv] using Real.sqrt_pos.2 hKpos
    filter_upwards [hf, hlim.eventually (eventually_gt_nhds hpos0), hev.eventuallyEq_nhds]
      with z hz hlt he γ s d v hγ hd hv hder
    refine ⟨fderiv ℝ f z (d, v), ?_, ?_⟩
    · rw [show ((d, v) : ℝ × ℝ) = d • (1, 0) + v • (0, 1) by ext <;> simp, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : |v * fderiv ℝ f z (0, 1)| ≤ d * (|C| * |fderiv ℝ f z (0, 1)|) := by
        rw [abs_mul, ← mul_assoc, mul_comm d]
        gcongr
        exact hv.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hd.le)
      nlinarith [neg_abs_le (v * fderiv ℝ f z (0, 1)), mul_pos hd hlt]
    · subst hγ
      refine (((hz.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s hder
        ).congr_of_eventuallyEq ?_
      filter_upwards [hder.continuousAt.eventually he] with r hr
      exact (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hr).trans (by simp [f, S])
  have hsm : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ χ z := by
    filter_upwards [hS, hev.eventuallyEq_nhds] with z hz he
    rw [contMDiffAt_iff_target]
    refine ⟨Canon.RegularFunction.isEmbedding_incl.isInducing.continuousAt_iff.2
      (hz.continuousAt.congr he.symm), ?_⟩
    refine (((Canon.RegularFunction.proj (χ z)).contDiff.contDiffAt.comp z
      hz).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    exact congrArg (Canon.RegularFunction.proj (χ z)) hy
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hsm ?_
  have hinj : Injective (fderiv ℝ S 0) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd := (hS.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hc : ∀ i, HasFDerivAt (fun z => S z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ S 0)) 0 :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 hd
    have hz : HasFDerivAt (fun z : ℝ × ℝ => z.1 * √(K (u z)))
        (√(K 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
      have hk := (((hK.comp huC).contDiffAt (x := 0)).sqrt
        (by simpa [hu0] using hKpos.ne')).differentiableAt (by simp) |>.hasFDerivAt
      refine ((hasFDerivAt_fst (p := (0 : ℝ × ℝ))).mul hk).congr_fderiv ?_
      simp [hu0]
    have hv1 : v.1 = 0 := by
      have h2 : HasFDerivAt (fun z => S z 2) (√(K 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
        hz.congr_of_eventuallyEq (.of_forall fun z => by simp [S])
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) ((hc 2).unique h2)
      simpa [hv, (Real.sqrt_pos.2 hKpos).ne'] using this.symm
    have hU : HasFDerivAt u ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 := by
      refine (((hasFDerivAt_fst (p := (0 : ℝ × ℝ))).pow 2).prodMk hasFDerivAt_snd).congr_fderiv ?_
      ext <;> simp
    have hΔu := HasFDerivAt.comp (0 : ℝ × ℝ) (g := Δ) (f := u)
      (g' := fderiv ℝ Δ 0) (by rw [hu0]; exact hreg.differentiableAt.hasFDerivAt) hU
    have e0 : (fderiv ℝ Δ 0 (0, v.2)).1 = 0 := by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v)
        ((hc 0).unique ((hasFDerivAt_fst.comp 0 hΔu).congr_of_eventuallyEq
          (.of_forall fun z => by simp [S, comp_apply])))
      simpa [hv] using this.symm
    have e1 : (fderiv ℝ Δ 0 (0, v.2)).2 = 0 := by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v)
        ((hc 1).unique ((hasFDerivAt_snd.comp 0 hΔu).congr_of_eventuallyEq
          (.of_forall fun z => by simp [S, comp_apply])))
      simpa [hv] using this.symm
    have := hreg.bijective.1 ((Prod.ext e0 e1).trans (map_zero (fderiv ℝ Δ 0)).symm)
    exact Prod.ext hv1 (congrArg Prod.snd this :)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) χ 0 :=
    hsm.self_of_nhds.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : ℝ × ℝ)
    (Canon.RegularFunction.contMDiff_incl.mdifferentiableAt (by simp)) hd
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
  have hχ : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) χ 0) := by
    intro v w h
    refine hinj ?_
    rw [hcomp]
    exact congrArg (mfderiv (𝓡 2) (𝓡 3) incl (χ 0)) h
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) χ 0
  exact ⟨hχ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp) (f := D.toLinearMap)).1 hχ⟩

end FieldTheoryResults.Orbifold
