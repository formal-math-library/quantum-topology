/-
The holomorphic curves near the shifted conormal of a knot, at the end of the path.
-/
import Canon.Lemmas.BareCurves.Brane.TubeMap

/-!
# The curves at the end of the path

The holomorphic curves between the zero section and the shifted conormal of a knot that lie where
the structure is that of a tube are covers of the annulus.

## Main result

* `BareCurves.exists_tubeMap_eq`: the curves lie in the annulus.
-/

open KnotContact Manifold Set SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ}

/-- At the end of the path all holomorphic curves are covers of the annulus. -/
theorem exists_tubeMap_eq (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hs : 0 < s) (hδ : IsTubeRadius K₁ (N ∘ φ) (N' ∘ φ) δ) (δ' : ℝ)
    {J : EndoField Phase Phase} {V : Set Phase} (hJ : IsTubeStructure K₁ (N ∘ φ) (N' ∘ φ) s δ J V)
    {u : BareMap (range (phaseBrane K b g N N'))} (hu : u.IsHolomorphic fun _ => J)
    (huV : ∀ p, u.toFun p ∈ V) (p : u.carrier) :
    ∃ z : tube, z.1 1 = 0 ∧ z.1 2 = 0 ∧ ‖z.1 0‖ ∈ Icc 1 2 ∧
      tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' z = u.toFun p := by
  obtain ⟨e, he, he', heT, -, he''⟩ := hδ.exists_chart hs
  unfold IsTubeStructure at hJ
  rw [← heT] at hJ he'
  have hz (q : u.carrier) : e.symm (u.toFun q) ∈ tubeDomain δ ∧ e (e.symm (u.toFun q)) = u.toFun q ∧
      ∀ v, (show Phase from J (u.toFun q) (fderiv ℝ e (e.symm (u.toFun q)) v)) =
        fderiv ℝ e (e.symm (u.toFun q)) (Complex.I • v) := by
    obtain ⟨z, hz, h1, h2⟩ := hJ _ (huV q)
    have h3 : e.symm (u.toFun q) = z := h1 ▸ e.left_inv (he ▸ hz)
    exact h3 ▸ ⟨hz, h1, h2⟩
  let f (k : Fin 3) (q : u.carrier) : ℂ := e.symm (u.toFun q) k
  have hf (k : Fin 3) : IsHolomorphicFunction (f k) := by
    have ht (q : u.carrier) : u.toFun q ∈ e.target := he' ▸ ⟨_, (hz q).1, (hz q).2.1⟩
    have hs (q : u.carrier) : ContDiffAt ℝ ∞ e.symm (u.toFun q) :=
      he''.contDiffAt (e.open_target.mem_nhds (ht q))
    have hk (q : u.carrier) := (contDiff_apply ℝ ℂ k).contDiffAt.comp _ (hs q)
    refine ⟨fun q => ContMDiffAt.comp (g := fun x => e.symm x k) q (hk q).contMDiffAt (hu.1 q),
      fun q => ?_⟩
    have hA := ((hs q).differentiableAt (by simp)).hasFDerivAt
    have hD := ((hδ.hasFDerivAt_scaledTube s (hz q).1).1.differentiableAt (by simp)).hasFDerivAt
    rw [← heT] at hD
    have h1 := ((hasFDerivAt_id _).congr_of_eventuallyEq (e.eventually_left_inverse' (ht q))).unique
      (HasFDerivAt.comp (g := e.symm) (f := e) _ (by rwa [e.right_inv (ht q)]) hD)
    have h2 := ((hasFDerivAt_id _).congr_of_eventuallyEq (e.eventually_right_inverse (ht q))).unique
      (HasFDerivAt.comp (g := e) (f := e.symm) _ hD hA)
    have h3 (j : Fin 2) : partialDeriv (f k) j q = fderiv ℝ e.symm (u.toFun q) (show Phase from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun q (EuclideanSpace.single j (1 : ℝ))) k :=
      (partialDeriv_comp_fderiv (A := fun x => e.symm x k) ((hk q).differentiableAt (by simp))
        ((hu.1 q).mdifferentiableAt (by simp)) j).trans
          (DFunLike.congr_fun (hasFDerivAt_pi'.1 hA k).fderiv _)
    rw [h3, h3, hu.2 q]
    set v : Phase := mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))
    exact congrFun ((congrArg (fun v : Phase => fderiv ℝ e.symm (u.toFun q)
      (show Phase from J (u.toFun q) v)) (DFunLike.congr_fun h2 v)).trans
        ((congrArg _ ((hz q).2.2 _)).trans (DFunLike.congr_fun h1 _).symm)) k
  have hb (q) (hq : q ∈ (𝓡∂ 2).boundary u.carrier) : (‖f 0 q‖ = 1 ∧ ∀ k ≠ 0, (f k q).im = 0) ∨
      (‖f 0 q‖ = Real.exp (s * β) ∧ ∀ k ≠ 0, (f k q).re = 0) := by
    have h1 : scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (e.symm (u.toFun q)) ∈
        range (phaseBrane K b g N N') := by
      rw [← heT, (hz q).2.1]
      exact u.mapsTo_boundary hq
    refine ((scaledTube_mem_range_iff h hφ hs.ne' hδ (hz q).1).1 h1).imp (fun h2 => ?_) fun h2 => ?_
    · simpa [Fin.forall_fin_succ, f] using h2
    · rw [← h2.1, Real.exp_log (norm_pos_iff.2 (hz q).1.1)]
      simpa [Fin.forall_fin_succ, f] using h2.2
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_isHolomorphicFunction hf (fun q => (hz q).1.1)
    (Real.one_le_exp (mul_pos hs hφ.pos).le) hb (fun q => by
      obtain ⟨q', hq, h⟩ := u.isBare q
      refine ⟨q', hq, by_contra fun h1 => h ?_⟩
      push Not at h1
      exact (hz q').2.1.symm.trans ((congrArg e (funext h1)).trans (hz q).2.1)) p
  have hc : 0 < s * β / Real.log 2 := div_pos (mul_pos hs hφ.pos) (Real.log_pos one_lt_two)
  obtain ⟨c, hc'⟩ : ∃ c, c = s * β / Real.log 2 := ⟨_, rfl⟩
  rw [← hc'] at hc
  have h4 : ‖radialPower c⁻¹ (f 0 p)‖ ∈ Icc 1 2 := by
    rw [norm_radialPower _ (hz p).1.1]
    refine ⟨Real.one_le_rpow h3.1 (inv_nonneg.2 hc.le),
      (Real.rpow_le_rpow (norm_nonneg _) h3.2 (inv_nonneg.2 hc.le)).trans_eq ?_⟩
    rw [hc', ← Real.exp_mul, inv_div, mul_div_cancel₀ _ (mul_pos hs hφ.pos).ne',
      Real.exp_log two_pos]
  refine ⟨⟨![radialPower c⁻¹ (f 0 p), 0, 0], Icc_subset_Ioo (by norm_num) (by norm_num) h4,
    by simp, by simp⟩, rfl, rfl, h4, Eq.trans ?_ (hz p).2.1⟩
  rw [tubeMap_eq, heT, ← hc']
  refine congrArg _ (funext (Fin.forall_fin_succ.2
    ⟨radialPower_radialPower_inv hc.ne' (hz p).1.1, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩))
  · change _ = f 1 p
    simp [tubeScale, h1]
  · change _ = f 2 p
    simp [tubeScale, h2]

end BareCurves
