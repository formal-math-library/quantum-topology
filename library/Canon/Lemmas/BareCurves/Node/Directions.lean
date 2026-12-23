/-
Lemmas only: the directions at the node of a moving curve.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Node.FlatChart

/-!
# The directions at a node

At a hyperbolic node the two directions of the boundary and the difference of the velocities are
independent real vectors in flat coordinates.  At an elliptic node these are the two parts of a
tangent vector of the curve and the imaginary part of the velocity.

## Main results

* `BareCurves.IsFlatChart.exists_hyperbolic`: the vectors at a hyperbolic node.
* `BareCurves.IsFlatChart.exists_elliptic`: the vectors at an elliptic node.
-/

open Filter Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Boundary

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- A function that is real on the boundary has a real derivative along it. -/
theorem im_partialDeriv_one_eq_zero {g : S → ℂ} {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g p)
    (h : ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (g q).im = 0) : (partialDeriv g 1 p).im = 0 := by
  have h1 := Complex.imCLM.hasMFDerivAt.comp p hg.hasMFDerivAt
  have h2 := partialDeriv_one_eq_zero hp h1.mdifferentiableAt (by
    filter_upwards [h] with q hq
    exact hq.trans (h.self_of_nhdsWithin hp).symm)
  rw [partialDeriv, h1.mfderiv] at h2
  exact h2

end Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {u : BareMap (range i)} {w : ℝ → u.carrier → X}
  {D : E →L[ℝ] Fin 3 → ℂ}

/-- The boundary of a moving curve stays on the threefold. -/
theorem IsMotion.eventually_mem_range (hw : IsMotion J' t₀ u w) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : ∀ᶠ t in 𝓝 t₀, w t p ∈ range i := by
  filter_upwards [hw.2.2] with t ⟨v, _, e, he⟩
  rw [← he]
  exact v.mapsTo_boundary
    ((Set.ext_iff.1 (e.isLocalDiffeomorph.preimage_boundary (by simp)) p).2 hp)

/-- **The vectors at a hyperbolic node** are real and independent in flat coordinates. -/
theorem IsFlatChart.exists_hyperbolic (h : IsFlatChart J' i φ U)
    (hu : u.IsHolomorphic (fun _ => J' t₀)) (hw : IsMotion J' t₀ u w) {p q : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (hq : q ∈ (𝓡∂ 2).boundary u.carrier)
    (hpq : u.toFun p = u.toFun q) (hli : LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))),
      velocity E (fun t => w t p) t₀ - velocity E (fun t => w t q) t₀])
    (hU : (t₀, u.toFun p) ∈ U) (hD : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u.toFun p) D) :
    Function.Surjective D ∧ ∃ b : Fin 3 → Fin 3 → ℂ, (∀ k j, (b k j).im = 0) ∧
      LinearIndependent ℝ b ∧
      D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) = b 0 ∧
      D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))) = b 1 ∧
      D (velocity E (fun t => w t p) t₀ - velocity E (fun t => w t q) t₀) = b 2 := by
  have hD' {x : u.carrier} (hx : u.toFun x = u.toFun p) :
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u.toFun x) D := by rwa [hx]
  have hU' {x : u.carrier} (hx : u.toFun x = u.toFun p) : ∀ᶠ y in 𝓝 x, (t₀, u.toFun y) ∈ U :=
    (continuous_const.prodMk u.continuous_toFun).continuousAt.eventually
      (h.isOpen.mem_nhds (by simpa only [hx] using hU))
  have h1 {x : u.carrier} (hx : x ∈ (𝓡∂ 2).boundary u.carrier) (hxp : u.toFun x = u.toFun p)
      (j : Fin 3) : (D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun x (EuclideanSpace.single 1 (1 : ℝ))) j).im =
        0 := by
    refine (congrArg Complex.im (partialDeriv_apply hu.1 (hD' hxp) j 1)).symm.trans
      (im_partialDeriv_one_eq_zero hx (((h.isHolomorphicFunctionOn hu.1 hu.2 j).1.contMDiffAt
        (hU' hxp)).mdifferentiableAt (by simp)) ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU' hxp), self_mem_nhdsWithin] with y hy hy'
    exact (h.mem_range_iff _ hy).1 (u.mapsTo_boundary hy') j
  obtain ⟨a, ha⟩ := h.exists_hasDerivAt hU hD
  have h2 {x : u.carrier} (hx : x ∈ (𝓡∂ 2).boundary u.carrier) (hxp : u.toFun x = u.toFun p)
      (j : Fin 3) : ((a + D (velocity E (fun t => w t x) t₀)) j).im = 0 := by
    have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t => w t x :=
      hw.1.comp (contMDiff_id.prodMk contMDiff_const)
    have h4 : w t₀ x = u.toFun p := by rw [hw.2.1, hxp]
    have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_pi.1
      (ha (fun t => w t x) h4 (h3.mdifferentiable (by simp) t₀)) j)
    refine h5.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq ?_)
    have h6 : ∀ᶠ t in 𝓝 t₀, (t, w t x) ∈ U :=
      (continuous_id.prodMk h3.continuous).continuousAt.eventually
        (h.isOpen.mem_nhds (by simpa only [id, h4] using hU))
    filter_upwards [h6, hw.eventually_mem_range hx] with t ht ht'
    exact (h.mem_range_iff _ ht).1 ht' j
  have hli' := hli.map' D.toLinearMap (LinearMap.ker_eq_bot.2
    (hD.mfderiv ▸ h.injective_mfderiv _ hU))
  have hb : ∀ k j, (D (![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
      (EuclideanSpace.single 1 (1 : ℝ))), (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q
        (EuclideanSpace.single 1 (1 : ℝ))), velocity E (fun t => w t p) t₀ -
          velocity E (fun t => w t q) t₀] k) j).im = 0 := fun k j => by
    fin_cases k
    · exact h1 hp rfl j
    · exact h1 hq hpq.symm j
    · have h3 := congrArg₂ (· - ·) (h2 hp rfl j) (h2 hq hpq.symm j)
      change (D (_ - _) j).im = 0
      rw [map_sub, Pi.sub_apply, Complex.sub_im]
      simpa using h3
  exact ⟨surjective_of_linearIndependent (fun v => hD.mfderiv ▸ h.mfderiv_structure _ hU v)
    (linearIndependent_complex hb hli'), _, hb, hli', rfl, rfl, rfl⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The vectors at an elliptic node** have independent real and imaginary parts in flat
coordinates. -/
theorem IsFlatChart.exists_elliptic (h : IsFlatChart J' i φ U)
    (hu : u.IsHolomorphic (fun _ => J' t₀)) {p : u.carrier} {m : M} (hm : i m = u.toFun p)
    (hli : LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 0 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single 2 (1 : ℝ))),
      velocity E (fun t => w t p) t₀])
    (hU : (t₀, u.toFun p) ∈ U) (hD : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u.toFun p) D) :
    Function.Surjective D ∧ ∃ b : Fin 3 → Fin 3 → ℂ, (∀ k j, (b k j).im = 0) ∧
      LinearIndependent ℝ b ∧ D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
        (EuclideanSpace.single 1 (1 : ℝ))) = b 0 + Complex.I • b 1 ∧
      ∀ j, (D (velocity E (fun t => w t p) t₀) j).im = b 2 j := by
  have hDi : Function.Injective D := hD.mfderiv ▸ h.injective_mfderiv _ hU
  have hDJ (v : E) : D (J' t₀ (u.toFun p) v) = Complex.I • D v :=
    hD.mfderiv ▸ h.mfderiv_structure _ hU v
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m := by
    by_contra h0
    exact hli.ne_zero 2 (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E =>
      L (EuclideanSpace.single 0 1)) (mfderiv_zero_of_not_mdifferentiableAt h0))
  let r (k : Fin 3) : Fin 3 → ℂ := D (mfderiv (𝓡 3) 𝓘(ℝ, E) i m (EuclideanSpace.single k (1 : ℝ)))
  let V : Fin 3 → ℂ :=
    D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))
  have hr (k j) : (r k j).im = 0 := h.im_apply_mfderiv (hm ▸ hU) (hm ▸ hD) hi _ j
  have hli' : LinearIndependent ℝ
      ![Complex.I • V, V, r 0, r 1, r 2, D (velocity E (fun t => w t p) t₀)] := by
    have h1 := hli.map' D.toLinearMap (LinearMap.ker_eq_bot.2 hDi)
    convert h1 using 1
    ext k : 1
    fin_cases k
    · exact (hDJ _).symm.trans (congrArg D (hu.2 p).symm)
    all_goals rfl
  have hr' : LinearIndependent ℝ r := by
    have h1 := hli'.comp ![2, 3, 4] (by decide)
    convert h1 using 1
    ext k : 1
    fin_cases k <;> rfl
  refine ⟨surjective_of_linearIndependent hDJ (linearIndependent_complex hr hr'), _, fun k j => ?_,
    linearIndependent_im hr hr' hli', ?_, fun j => rfl⟩
  · fin_cases k <;> simp
  · ext j
    exact (Complex.re_add_im (V j)).symm.trans (congrArg _ (mul_comm _ _))

end BareCurves
