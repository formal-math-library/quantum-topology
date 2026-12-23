/-
A diffeomorphism that swings the axis of a coordinate cube onto the straight strand of the box.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Chart
import Canon.Bridge.Proofs.CGP.State.ValueModification.Swing
import Canon.Lemmas.Manifold.ImplantIsotopy

/-!
# From the axis of the cube to the straight strand of the box

An orientation preserving diffeomorphism of the manifold, the identity off the coordinate cube,
carries the axis of the cube onto the straight strand `x = 1`, `y = 0` of the box of a
modification, its velocity to the velocity, and a negative vector along the second coordinate to
the band vector of that strand.

## Main results

* `CGP.ModelBox.exists_straightening`
-/

open Set Filter Canon
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge (SpaceChart)

noncomputable section

namespace CGP.ModelBox

/-- The space of the box. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ε : ℝ}

/-- The straight strand lies over the swung axis. -/
theorem map_straight (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    map ε !₂[1, 0, 2 * t] = (1 / 2, 1 / 2 + swing t, t) := by
  have hy : horizontal 1 (2 * t) ∈ Icc (0 : ℝ) 1 := by
    have h0 := strictMono_horizontal (2 * t) (zero_lt_one' ℝ)
    have h1 := strictMono_horizontal (2 * t) (show (1 : ℝ) < 3 by norm_num)
    simp only [horizontal_zero, horizontal_three] at h0 h1
    exact ⟨h0.le, h1.le⟩
  simp only [map, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [zero_div, sub_zero, show 2 * t / 2 = t by ring,
    squash_of_mem hε (u := 1 / 2) ⟨by norm_num, by norm_num⟩, squash_of_mem hε hy,
    squash_of_mem hε ht, swing]
  ring_nf

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} (ψ : SpaceChart o) (hε : 0 < ε)
  (hmem : ∀ p, map ε p ∈ ψ.nhd)

omit [T2Space M] in
/-- The differential of the map of the box. -/
theorem mfderiv_spaceMap_boxChart (x v : E3) :
    (mfderiv (𝓡 3) (𝓡 3) (spaceMap (boxChart ψ hε hmem)) x v : E3) =
      ψ.push (map ε x) (fderiv ℝ (map ε) x v) := by
  have hc : mfderiv (𝓡 3) (𝓡 3) (ψ.chart ∘ map ε) x =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ.chart (map ε x)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (map ε) x) :=
    mfderiv_comp x (ψ.mdifferentiableAt_chart (hmem x))
      (mdifferentiableAt_iff_differentiableAt.2 ((contDiff_map ε).differentiable (by simp) x))
  rw [show spaceMap (boxChart ψ hε hmem) = ψ.chart ∘ map ε from
    funext (spaceMap_boxChart ψ hε hmem), hc, mfderiv_eq_fderiv]
  rfl

/-- **The axis of the cube goes onto the straight strand.** -/
theorem exists_straightening :
    ∃ H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o H ∧ (∀ x, x ∉ ψ.chart '' cube → H x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        H (ψ.chart (1 / 2, 1 / 2, t)) = spaceMap (boxChart ψ hε hmem) !₂[1, 0, 2 * t] ∧
        (mfderiv (𝓡 3) (𝓡 3) H (ψ.chart (1 / 2, 1 / 2, t))
            (ψ.push (1 / 2, 1 / 2, t) (0, 0, 1)) : E3) =
          (2 : ℝ) • mfderiv (𝓡 3) (𝓡 3) (spaceMap (boxChart ψ hε hmem)) !₂[1, 0, 2 * t]
            (!₂[0, 0, 1] : E3) ∧
        ∃ B > (0 : ℝ), (mfderiv (𝓡 3) (𝓡 3) H (ψ.chart (1 / 2, 1 / 2, t))
            (ψ.push (1 / 2, 1 / 2, t) (0, -B, 0)) : E3) =
          mfderiv (𝓡 3) (𝓡 3) (spaceMap (boxChart ψ hε hmem)) !₂[1, 0, 2 * t]
            (planeFraming !₂[0, 0, 1]) := by
  obtain ⟨θ, hθ, η, hη, hθ1⟩ := exists_swingIsotopy
  have hcube : cube ⊆ ψ.nhd := fun q hq => by
    rw [cube_eq, ← image_modificationBox hε] at hq
    obtain ⟨x, -, rfl⟩ := hq
    exact hmem x
  obtain ⟨H, hHo, hHid, hHq⟩ := Manifold.exists_diffeomorph_implantOn o ψ.isOpen_nhd
    (fun p hp => ψ.isLocalDiffeomorphAt hp) ψ.injOn hθ (cube_eq ▸ hcube)
  refine ⟨H, hHo, fun x hx => hHid x (by rwa [cube_eq] at hx), fun t ht => ?_⟩
  set q : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, t) with hq
  set x₀ : E3 := !₂[1, 0, 2 * t] with hx₀
  have hqN : q ∈ ψ.nhd :=
    hcube (cube_eq ▸ ⟨⟨by norm_num [q], by norm_num [q]⟩, ⟨by norm_num [q], by norm_num [q]⟩, ht⟩)
  have hK : θ 1 q = map ε x₀ := by
    have h := hθ1 t 0 (by rw [abs_zero]; exact hη.le)
    simp only [add_zero] at h
    rw [hq, h, map_straight hε ht]
  have hKd : DifferentiableAt ℝ (θ 1) q := (hθ.contDiff_apply 1).differentiable (by simp) q
  have hpush : ∀ v, (mfderiv (𝓡 3) (𝓡 3) H (ψ.chart q) (ψ.push q v) : E3) =
      ψ.push (θ 1 q) (fderiv ℝ (θ 1) q v) := fun v => by
    have heq : H ∘ ψ.chart =ᶠ[𝓝 q] ψ.chart ∘ θ 1 := by
      filter_upwards [ψ.isOpen_nhd.mem_nhds hqN] with p hp using hHq p hp
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (H ∘ ψ.chart) q =
        (mfderiv (𝓡 3) (𝓡 3) H (ψ.chart q)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ.chart q) :=
      mfderiv_comp q (H.contMDiff.mdifferentiableAt (by simp)) (ψ.mdifferentiableAt_chart hqN)
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (ψ.chart ∘ θ 1) q =
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ.chart (θ 1 q)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (θ 1) q) :=
      mfderiv_comp q (ψ.mdifferentiableAt_chart (hK ▸ hmem x₀))
        (mdifferentiableAt_iff_differentiableAt.2 hKd)
    rw [heq.mfderiv_eq, h2] at h1
    refine (DFunLike.congr_fun h1 v).symm.trans ?_
    show ψ.push (θ 1 q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (θ 1) q v) = _
    rw [mfderiv_eq_fderiv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hHq q hqN, spaceMap_boxChart, hK]
  · rw [hpush, mfderiv_spaceMap_boxChart, hK]
    refine Eq.trans (congrArg (ψ.push (map ε x₀)) ?_) (map_smul _ _ _)
    have hγ : HasDerivAt (fun u => (!₂[1, 0, 2 * u] : E3)) ((2 : ℝ) • !₂[0, 0, 1]) t := by
      have h : HasDerivAt (fun u => ![(1 : ℝ), 0, 2 * u]) ((2 : ℝ) • ![0, 0, 1]) t :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i
          · simpa using hasDerivAt_const t (1 : ℝ)
          · simpa using hasDerivAt_const t (0 : ℝ)
          · simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t h
    have hδ : HasDerivAt (fun u : ℝ => ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))
    have h1 : HasDerivWithinAt (θ 1 ∘ fun u : ℝ => ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ))
        (fderiv ℝ (θ 1) q (0, 0, 1)) (Icc 0 1) t :=
      (hKd.hasFDerivAt.comp_hasDerivAt t hδ).hasDerivWithinAt
    have h2 : HasDerivWithinAt (θ 1 ∘ fun u : ℝ => ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ))
        (fderiv ℝ (map ε) x₀ ((2 : ℝ) • !₂[0, 0, 1])) (Icc 0 1) t := by
      refine (((contDiff_map ε).differentiable (by simp) x₀).hasFDerivAt.comp_hasDerivAt t
        hγ).hasDerivWithinAt.congr (fun u hu => ?_) ?_
      · have h := hθ1 u 0 (by rw [abs_zero]; exact hη.le)
        simp only [add_zero] at h
        show θ 1 (1 / 2, 1 / 2, u) = map ε _
        rw [h, map_straight hε hu]
      · exact hK
    exact (((uniqueDiffOn_Icc (zero_lt_one' ℝ)) t ht).eq_deriv _ h1 h2).trans (map_smul _ _ _)
  · obtain ⟨A, B, D, S, -, hB, -, hmap⟩ := exists_fderiv_map hε x₀
    refine ⟨B, hB, ?_⟩
    rw [hpush, mfderiv_spaceMap_boxChart, hK]
    congr 1
    have hY : fderiv ℝ (θ 1) q (0, 1, 0) = (0, 1, 0) := by
      have hl : HasDerivAt (fun u : ℝ => ((1 / 2, 1 / 2 + u, t) : ℝ × ℝ × ℝ)) (0, 1, 0) 0 :=
        (hasDerivAt_const 0 _).prodMk
          (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).prodMk (hasDerivAt_const 0 t))
      have hr : HasDerivAt (fun u : ℝ => ((1 / 2, 1 / 2 + swing t + u, t) : ℝ × ℝ × ℝ))
          (0, 1, 0) 0 :=
        (hasDerivAt_const 0 _).prodMk
          (((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const 0 t))
      have hr' : HasDerivAt (θ 1 ∘ fun u : ℝ => ((1 / 2, 1 / 2 + u, t) : ℝ × ℝ × ℝ))
          (0, 1, 0) 0 := by
        refine hr.congr_of_eventuallyEq ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hη] with u hu
        exact hθ1 t u (by simpa [Metric.mem_closedBall, Real.dist_eq] using hu)
      exact (HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((1 / 2, 1 / 2 + u, t) : ℝ × ℝ × ℝ))
        0 (by rw [add_zero]; exact hKd.hasFDerivAt) hl).unique hr'
    rw [show ((0 : ℝ), -B, (0 : ℝ)) = (-B) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp, map_smul, hY,
      hmap]
    simp [planeFraming]

end CGP.ModelBox

end
