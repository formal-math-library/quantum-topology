/-
The value at the end of a parallel transport is unique where the connection form is continuous
along the curve, and a curve with a corner along which there is no parallel transport.
-/
import Canon.Lemmas.InstantonFloer.ClosedConnection
import Canon.Lemmas.InstantonFloer.ClosedModels

/-!
# Where the holonomy takes its default value

* `Checks.HolonomyDefault.existsUnique_holonomy_of_continuousOn`: where `A (c')` is continuous on
  `[0, 2π]`, the parallel transports of `A` along `c` exist and have one value at `2π`.
* `Checks.HolonomyDefault.not_isTransport_of_jump`: where `A (c')` jumps from zero to another value
  there is no parallel transport.
* `Checks.HolonomyDefault.holonomy_restingLoop`: a loop of the flat torus that rests before it runs
  round has no parallel transport for a constant connection, so its holonomy is the default.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace Checks.HolonomyDefault

open InstantonFloer InstantonFloer.Closed

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- If the value of the connection form `A` on the velocity of the curve `c` is continuous on
`[0, 2π]`, then parallel transports exist and all have the same value at the time `2π`. -/
theorem existsUnique_holonomy_of_continuousOn {A : Form M} {c : ℝ → M}
    (hα : ContinuousOn (alongCurve e A c) (Icc 0 (2 * Real.pi))) :
    ∃! w, ∃ u, IsTransport e A c u ∧ u (2 * Real.pi) = w := by
  have h0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let β : ℝ → ℍ[ℝ] := IccExtend h0 ((Icc (0 : ℝ) (2 * Real.pi)).domRestrict (alongCurve e A c))
  have hβ : Continuous β := (continuousOn_iff_continuous_domRestrict.1 hα).Icc_extend'
  have hαβ : ∀ τ ∈ Icc 0 (2 * Real.pi), β τ = alongCurve e A c τ := fun τ hτ =>
    IccExtend_of_mem h0 _ hτ
  obtain ⟨G, hG0, hG⟩ := @LinearEquationLine.exists_solution ℍ[ℝ] _ _ _ (fun τ => -β τ) hβ.neg
  have hG' : IsTransport e A c G := ⟨hG0, fun τ hτ => by
    rw [← hαβ τ hτ]
    exact (hG τ).hasDerivWithinAt⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  refine ⟨G (2 * Real.pi), ⟨G, hG', rfl⟩, ?_⟩
  rintro w ⟨u, hu, rfl⟩
  exact SingularInstanton.eqOn_of_hasDerivWithinAt_neg_mul
    (fun τ hτ => hK τ (Ico_subset_Icc_self hτ)) hu.2 hG'.2 (hu.1.trans hG0.symm) ⟨h0, le_rfl⟩

/-- If the value of the connection form on the velocity is zero before the time `s` and a constant
other than zero after it, there is no parallel transport. -/
theorem not_isTransport_of_jump {A : Form M} {c : ℝ → M} {s : ℝ} (hs : s ∈ Ioo 0 (2 * Real.pi))
    {q : ℍ[ℝ]} (hq : q ≠ 0) (h0 : ∀ τ ∈ Ico 0 s, alongCurve e A c τ = 0)
    (h1 : ∀ τ ∈ Ioc s (2 * Real.pi), alongCurve e A c τ = q) (u : ℝ → ℍ[ℝ]) :
    ¬ IsTransport e A c u := fun hu => by
  have hat : ∀ τ ∈ Ioo 0 (2 * Real.pi), HasDerivAt u (-(alongCurve e A c τ) * u τ) τ :=
    fun τ hτ => (hu.2 τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hleft : HasDerivWithinAt u 0 (Iic s) s := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 s)
      (fun τ hτ => (hat τ ⟨hτ.1, hτ.2.trans hs.2⟩).differentiableAt.differentiableWithinAt)
      (hat s hs).continuousAt.continuousWithinAt (Ioo_mem_nhdsLT hs.1) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs.1] with τ hτ
    rw [(hat τ ⟨hτ.1, hτ.2.trans hs.2⟩).deriv, h0 τ (Ioo_subset_Ico_self hτ)]
    simp
  have hright : HasDerivWithinAt u (-q * u s) (Ici s) s := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo s (2 * Real.pi))
      (fun τ hτ => (hat τ ⟨hs.1.trans hτ.1, hτ.2⟩).differentiableAt.differentiableWithinAt)
      (hat s hs).continuousAt.continuousWithinAt (Ioo_mem_nhdsGT hs.2) ?_
    refine Tendsto.congr' ?_
      ((hat s hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.const_mul (-q))
    filter_upwards [Ioo_mem_nhdsGT hs.2] with τ hτ
    rw [(hat τ ⟨hs.1.trans hτ.1, hτ.2⟩).deriv, h1 τ (Ioo_subset_Ioc_self hτ)]
  have hd0 : -(alongCurve e A c s) * u s = 0 :=
    (uniqueDiffWithinAt_Iic s).eq_deriv _ (hat s hs).hasDerivWithinAt hleft
  have hd1 : -(alongCurve e A c s) * u s = -q * u s :=
    (uniqueDiffWithinAt_Ici s).eq_deriv _ (hat s hs).hasDerivWithinAt hright
  have hus : u s = 0 := by
    have h := hd1.symm.trans hd0
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hq)
  have hconst : u s = u 0 := by
    refine constant_of_has_deriv_right_zero (f := u) (a := 0) (b := s)
      (fun τ hτ => ((hu.2 τ ⟨hτ.1, hτ.2.trans hs.2.le⟩).continuousWithinAt).mono
        (Icc_subset_Icc_right hs.2.le)) (fun τ hτ => ?_) s ⟨hs.1.le, le_rfl⟩
    have h := hu.2 τ ⟨hτ.1, (hτ.2.trans hs.2).le⟩
    rw [h0 τ hτ, neg_zero, zero_mul] at h
    exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hτ.1, hτ.2.trans hs.2⟩)
  rw [hus, hu.1] at hconst
  exact zero_ne_one hconst

end General

/-- The loop round the first circle of the torus that rests until the time `π` and then runs round
once. -/
def restingLoop (τ : ℝ) : Manifold.FlatTorus 3 :=
  Manifold.FlatTorus.proj ((max 0 (τ / Real.pi - 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- The resting loop is a closed curve. -/
theorem restingLoop_closed : restingLoop (2 * Real.pi) = restingLoop 0 := by
  have h1 : max 0 (2 * Real.pi / Real.pi - 1) = 1 := by
    rw [mul_div_assoc, div_self Real.pi_ne_zero]
    norm_num
  have h2 := Manifold.FlatTorus.proj_add_single_one (0 : EuclideanSpace ℝ (Fin 3)) 0
  rw [restingLoop, restingLoop, h1]
  simpa using h2

/-- The value of a constant connection form on the velocity of a curve on the first circle. -/
theorem alongCurve_firstCircle (v : Fin 3 → ℍ[ℝ]) {f : ℝ → ℝ} {f' τ : ℝ} (hf : HasDerivAt f f' τ) :
    alongCurve torusModel (fun a _ => v a)
      (fun t => Manifold.FlatTorus.proj (f t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) τ =
      f' • v 0 := by
  have hp : MDifferentiableAt (𝓡 3) (𝓡 3) Manifold.FlatTorus.proj
      (f τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    ((Manifold.FlatTorus.contMDiff_proj 1) _).mdifferentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ => f t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (f' • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) τ := hf.smul_const _
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t => Manifold.FlatTorus.proj (f t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) τ
        (1 : ℝ) = (f' • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    have h1 := mfderiv_comp τ hp hline.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
    refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
    change fderiv ℝ _ τ (1 : ℝ) = _
    exact (congrFun (congrArg DFunLike.coe hline.hasFDerivAt.fderiv) (1 : ℝ)).trans
      (one_smul ℝ _)
  have hc : ∀ a, torusModel.isFrame.coeff a
      (Manifold.FlatTorus.proj (f τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun t => Manifold.FlatTorus.proj (f t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) τ
          (1 : ℝ)) = f' * if a = 0 then 1 else 0 := fun a => by
    rw [hm]
    change torusModel.isFrame.coeff a _ (f' • torusModel.toFun 0
      (Manifold.FlatTorus.proj (f τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) = _
    rw [map_smul, smul_eq_mul, IsLocalFrameOn.coeff, dif_pos (mem_univ _),
      ← IsLocalFrameOn.toBasisAt_coe torusModel.isFrame (mem_univ _) 0,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    congr 1
    simp [eq_comm]
  simp [alongCurve, hc]

/-- For a constant connection form that does not vanish on the first field there is no parallel
transport along the resting loop, whose velocity jumps, and the holonomy is the default `1`. -/
theorem holonomy_restingLoop {v : Fin 3 → ℍ[ℝ]} (hv : v 0 ≠ 0) :
    (∀ u, ¬ IsTransport torusModel (fun a _ => v a) restingLoop u) ∧
      holonomy torusModel (fun a _ => v a) restingLoop = 1 := by
  have hpi := Real.pi_pos
  have hno : ∀ u, ¬ IsTransport torusModel (fun a _ => v a) restingLoop u := by
    refine not_isTransport_of_jump torusModel (s := Real.pi) ⟨hpi, by linarith⟩
      (q := (1 / Real.pi) • v 0) (smul_ne_zero (by positivity) hv) (fun τ hτ => ?_) fun τ hτ => ?_
    · have h : HasDerivAt (fun t => max 0 (t / Real.pi - 1)) 0 τ := by
        refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hτ.2] with t ht
        exact max_eq_left (sub_nonpos.2 ((div_le_one hpi).2 (le_of_lt ht)))
      exact (alongCurve_firstCircle v h).trans (zero_smul ℝ _)
    · have h : HasDerivAt (fun t => max 0 (t / Real.pi - 1)) (1 / Real.pi) τ := by
        refine (((hasDerivAt_id τ).div_const Real.pi).sub_const 1).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hτ.1] with t ht
        exact max_eq_right (sub_nonneg.2 ((one_le_div hpi).2 (le_of_lt ht)))
      exact alongCurve_firstCircle v h
  refine ⟨hno, dif_neg ?_⟩
  rintro ⟨w, ⟨u, hu, -⟩, -⟩
  exact hno u hu

end Checks.HolonomyDefault
