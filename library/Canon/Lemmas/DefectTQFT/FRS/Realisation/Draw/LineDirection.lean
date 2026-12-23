/-
The direction of a curve along a level line of a function on an oriented surface.
-/
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Directions along level lines

On an oriented surface a regular curve along a regular level line of a function is positive
everywhere or negative everywhere: either every descending vector followed by its velocity is a
positive pair, or every descending vector followed by the opposite velocity is one.

## Main results

* `DefectTQFT.FRS.forall_isPositivePair_or_neg`: the dichotomy along a curve.
-/

open Set Filter Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {p : X}

omit [IsManifold (𝓡∂ 2) 1 X] in
/-- Cramer's rule in the plane. -/
theorem area_smul_eq (n w e : EuclideanSpace ℝ (Fin 2)) :
    area n w • e = area e w • n + area n e • w := by
  ext i
  fin_cases i <;> simp [area] <;> ring

/-- For a non-zero vector `w` in the kernel of a covector, all vectors on which the covector is
negative followed by `w` are positive pairs, or all followed by `-w`. -/
theorem isPositivePair_kernel {ℓ : TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ}
    {w n n' : TangentSpace (𝓡∂ 2) p} (hw : ℓ w = 0) (hw0 : w ≠ 0) (hn : ℓ n < 0) :
    (IsPositivePair o p n w ∨ IsPositivePair o p n (-w)) ∧
      (ℓ n' < 0 → IsPositivePair o p n w → IsPositivePair o p n' w) := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair o p
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := ℓ
  have hkey : ∀ e, area (tangentCoord n) (tangentCoord w) * L e =
      area e (tangentCoord w) * ℓ n := fun e => by
    have h := congrArg L (area_smul_eq (tangentCoord n) (tangentCoord w) e)
    simp only [map_add, map_smul, smul_eq_mul] at h
    rw [show L (tangentCoord w) = 0 from hw, mul_zero, add_zero] at h
    exact h
  have hne : area (tangentCoord n) (tangentCoord w) ≠ 0 := fun h0 => hw0 <| by
    have he : ∀ e, area e (tangentCoord w) = 0 := fun e => by
      have := hkey e
      rw [h0, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hn.ne
    refine (show tangentCoord w = 0 from PiLp.ext fun i => ?_)
    fin_cases i
    · simpa [area] using he (EuclideanSpace.single 1 1)
    · simpa [area] using he (EuclideanSpace.single 0 1)
  refine ⟨?_, fun hn' h => ?_⟩
  · rw [hσ, hσ, tangentCoord_neg]
    rcases lt_or_gt_of_ne (mul_ne_zero hσ0 hne) with h | h
    · refine Or.inr ?_
      have : area (tangentCoord n) (-tangentCoord w) =
          -area (tangentCoord n) (tangentCoord w) := by
        simp only [area, PiLp.neg_apply]
        ring
      rw [this]
      linarith
    · exact Or.inl h
  · rw [hσ] at h ⊢
    have h' := hkey (tangentCoord n')
    have hL : L (tangentCoord n') = ℓ n' := rfl
    rw [hL] at h'
    have he : σ * area (tangentCoord n') (tangentCoord w) * ℓ n =
        σ * area (tangentCoord n) (tangentCoord w) * ℓ n' := by linear_combination (-σ) * h'
    by_contra hle
    nlinarith [mul_neg_of_pos_of_neg h hn',
      mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) hn.le]

/-- **Along a regular level line a curve is positive everywhere or negative everywhere.** -/
theorem forall_isPositivePair_or_neg {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {h : X → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h)
    {f : ℝ → X} (hf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s (1 : ℝ) ≠ 0)
    (hdesc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : TangentSpace (𝓡∂ 2) (f s),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h (f s) n) < 0)
    {c : ℝ} (hc : ∀ s ∈ Icc (0 : ℝ) 1, h (f s) = c) :
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ n : TangentSpace (𝓡∂ 2) (f s),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h (f s) n) < 0 →
        IsPositivePair o (f s) n (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s (1 : ℝ))) ∨
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ n : TangentSpace (𝓡∂ 2) (f s),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h (f s) n) < 0 →
        IsPositivePair o (f s) n (-mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s (1 : ℝ)) := by
  set vel : ∀ s, TangentSpace (𝓡∂ 2) (f s) := fun s =>
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s (1 : ℝ) with hvel
  set ℓ : ∀ x, TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := fun x => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x with hℓ
  have hker : ∀ s ∈ Icc (0 : ℝ) 1, ℓ (f s) (vel s) = 0 := fun s hs => by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
    have h1 := ((hh.mdifferentiable (by simp)) (f s)).hasMFDerivAt.comp_hasMFDerivWithinAt s
      (((hf s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (h ∘ f) (Icc (0 : ℝ) 1) s 0 :=
      (hasMFDerivWithinAt_const c _ s).congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun u hu => hc u hu) (hc s hs)
    exact DFunLike.congr_fun ((h1.mfderivWithin hu).symm.trans (h2.mfderivWithin hu)) (1 : ℝ)
  set pos : ℝ → Prop := fun s => ∀ n, ℓ (f s) n < 0 → IsPositivePair o (f s) n (vel s) with hpos
  have hiff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ n, ℓ (f s) n < 0 →
      (IsPositivePair o (f s) n (vel s) ↔ pos s) := fun s hs n hn =>
    ⟨fun h n' hn' => (isPositivePair_kernel (hker s hs) (hreg s hs) hn).2 hn' h, fun h => h n hn⟩
  have hdich : ∀ s ∈ Icc (0 : ℝ) 1, ¬ pos s → ∀ n, ℓ (f s) n < 0 →
      IsPositivePair o (f s) n (-vel s) := fun s hs hn n hn' =>
    ((isPositivePair_kernel (o := o) (n' := n) (hker s hs) (hreg s hs) hn').1).resolve_left
      fun h => hn ((hiff s hs n hn').1 h)
  -- locally constant
  have hloc : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] s₀, pos s ↔ pos s₀ := fun s₀ hs₀ => by
    set x₀ := f s₀ with hx₀
    obtain ⟨n₀, hn₀⟩ := hdesc s₀ hs₀
    set N : EuclideanSpace ℝ (Fin 2) := n₀ with hN
    have hsrc : ∀ᶠ s in 𝓝[Icc 0 1] s₀, f s ∈ (chartAt (EuclideanHalfSpace 2) x₀).source :=
      (hf.continuousOn s₀ hs₀).preimage_mem_nhdsWithin
        ((chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds (mem_chart_source _ x₀))
    obtain ⟨S, hSo, hs₀S, hS⟩ := mem_nhdsWithin.1 hsrc
    have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ∩ S) := (uniqueDiffOn_Icc zero_lt_one).inter hSo
    set F : ℝ → EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) x₀ ∘ f with hF
    have hFs : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ∩ S) := by
      refine contMDiffOn_iff_contDiffOn.1 ?_
      exact (contMDiffOn_extChartAt (I := 𝓡∂ 2) (n := ∞) (x := x₀)).comp
        (hf.mono inter_subset_left) fun s hs => hS ⟨hs.2, hs.1⟩
    set W : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s => fderivWithin ℝ F (Icc (0 : ℝ) 1 ∩ S) s 1 with hW
    have hWc : ContinuousOn W (Icc (0 : ℝ) 1 ∩ S) :=
      (hFs.continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const
    have hWv : ∀ s ∈ Icc (0 : ℝ) 1 ∩ S,
        W s = tangentCoordChange (𝓡∂ 2) (f s) x₀ (f s) (vel s) := fun s hs => by
      have hsrc' : f s ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := hS ⟨hs.2, hs.1⟩
      have h1 := (hasMFDerivAt_extChartAt (I := 𝓡∂ 2) hsrc').comp_hasMFDerivWithinAt s
        ((((hf s hs.1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mono
          (inter_subset_left : Icc (0 : ℝ) 1 ∩ S ⊆ Icc 0 1))
      rw [mfderiv_chartAt_eq_tangentCoordChange hsrc'] at h1
      have h2 : HasFDerivWithinAt F ((tangentCoordChange (𝓡∂ 2) (f s) x₀ (f s) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s)) (Icc (0 : ℝ) 1 ∩ S) s :=
        h1.hasFDerivWithinAt
      show fderivWithin ℝ F _ s (1 : ℝ) = _
      exact DFunLike.congr_fun (h2.fderivWithin (hu s hs)) (1 : ℝ)
    -- the covector in the chart
    have hLc : ContinuousAt (fun x => ℓ x (tangentCoordChange (𝓡∂ 2) x₀ x x N)) x₀ := by
      have h0 := ((hh x₀).mfderiv_const (m := 0) (n := ∞) (by simp)).continuousAt
      refine (h0.clm_apply continuousAt_const (g := fun _ => N)).congr ?_
      filter_upwards [(chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds
        (mem_chart_source _ x₀)] with x hx
      refine (congrArg (fun L => L N) (inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
        id h (fun y => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h y) (x₀ := x₀) (x := x) hx
        (by rw [chartAt_self_eq]; trivial))).trans ?_
      simp [hℓ, tangentCoordChange]
      rfl
    have hL0 : ℓ x₀ (tangentCoordChange (𝓡∂ 2) x₀ x₀ x₀ N) < 0 := by
      rw [tangentCoordChange_self (mem_extChartAt_source x₀)]
      exact hn₀
    obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair o x₀
    have hev : ∀ᶠ s in 𝓝[Icc 0 1] s₀, s ∈ Icc (0 : ℝ) 1 ∩ S ∧
        (pos s ↔ 0 < σ * area N (W s)) ∧ σ * area N (W s) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hSo.mem_nhds hs₀S),
        (hf.continuousOn s₀ hs₀).eventually (o.locally_const x₀),
        (hf.continuousOn s₀ hs₀).eventually (hLc.eventually_lt continuousAt_const hL0)]
        with s hsI hsS hA hLs
      obtain ⟨A, hA, ho⟩ := hA
      have hsrc' : f s ∈ (extChartAt (𝓡∂ 2) x₀).source := by
        rw [extChartAt_source]
        exact hS ⟨hsS, hsI⟩
      have hself := mem_extChartAt_source (I := 𝓡∂ 2) (f s)
      set m : TangentSpace (𝓡∂ 2) (f s) := tangentCoordChange (𝓡∂ 2) x₀ (f s) (f s) N with hm
      have hAm : tangentCoord (A m) = N := by
        show A m = (show TangentSpace (𝓡∂ 2) x₀ from N)
        rw [hA, hm]
        exact (tangentCoordChange_comp ⟨⟨hsrc', hself⟩, hsrc'⟩).trans
          (tangentCoordChange_self hsrc')
      have hAv : tangentCoord (A (vel s)) = W s :=
        (hA _).trans (hWv s ⟨hsI, hsS⟩).symm
      have htrans : ∀ v, IsPositivePair o (f s) m v ↔
          0 < σ * area (tangentCoord (A m)) (tangentCoord (A v)) := fun v => by
        rw [← hσ]
        constructor
        · rintro ⟨b, hb, hbo⟩
          refine ⟨b.map A, fun i => ?_, ?_⟩
          · rw [Module.Basis.map_apply, hb]
            generalize Fin.cast finrank_euclideanSpace_fin i = j
            fin_cases j <;> rfl
          · rw [Module.Basis.orientation_map, hbo, ho]
        · rintro ⟨b, hb, hbo⟩
          refine ⟨b.map A.symm, fun i => ?_, ?_⟩
          · rw [Module.Basis.map_apply, hb]
            generalize Fin.cast finrank_euclideanSpace_fin i = j
            fin_cases j <;> exact A.symm_apply_apply _
          · rw [Module.Basis.orientation_map, hbo, ← ho, ← Orientation.map_symm]
            exact Equiv.symm_apply_apply _ _
      refine ⟨⟨hsI, hsS⟩, ?_, fun h0 => ?_⟩
      · rw [← hiff s hsI m hLs, htrans, hAm, hAv]
      · rcases (isPositivePair_kernel (o := o) (n' := m) (hker s hsI) (hreg s hsI) hLs).1 with
          hp | hp
        · rw [htrans, hAm, hAv, h0] at hp
          exact lt_irrefl _ hp
        · rw [htrans, hAm, map_neg, tangentCoord_neg, hAv] at hp
          have : area N (-W s) = -area N (W s) := by
            simp only [area, PiLp.neg_apply]
            ring
          rw [this, mul_neg, h0, neg_zero] at hp
          exact lt_irrefl _ hp
    obtain ⟨hmem, h0, hne⟩ := hev.self_of_nhdsWithin hs₀
    have ht : ContinuousWithinAt (fun s => σ * area N (W s)) (Icc (0 : ℝ) 1) s₀ := by
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Icc (0 : ℝ) 1 ∩ S) ?_
        (inter_mem_nhdsWithin _ (hSo.mem_nhds hs₀S))
      have hw := hWc s₀ hmem
      have hi : ∀ i : Fin 2, ContinuousWithinAt (fun s => W s i) (Icc (0 : ℝ) 1 ∩ S) s₀ :=
        fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt
          |>.comp_continuousWithinAt hw
      exact continuousWithinAt_const.mul
        ((continuousWithinAt_const.mul (hi 1)).sub (continuousWithinAt_const.mul (hi 0)))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hev, ht.eventually_lt_const hlt] with s hs hs'
      rw [hs.2.1, h0]
      exact iff_of_false hs'.not_gt hlt.not_gt
    · filter_upwards [hev, ht.eventually_const_lt hgt] with s hs hs'
      rw [hs.2.1, h0]
      exact iff_of_true hs' hgt
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, pos s ↔ pos 0 := fun s hs =>
    isPreconnected_Icc.induction₂' (fun a b => pos a ↔ pos b)
      (fun x hx => (hloc x hx).mono fun y hy => ⟨hy.symm, hy⟩)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) hs h01
  by_cases h0 : pos 0
  · exact Or.inl fun s hs => (hall s hs).2 h0
  · exact Or.inr fun s hs n hn => hdich s hs (fun hp => h0 ((hall s hs).1 hp)) n hn

end DefectTQFT.FRS

end
