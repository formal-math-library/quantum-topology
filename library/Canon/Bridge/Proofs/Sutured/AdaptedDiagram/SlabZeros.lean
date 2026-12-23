/-
The zeros, invariant sets and traces of a slab about a decomposing surface.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.BoundarySlices
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.Slab
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Zeros, invariant sets and traces of a slab

A field that agrees with the field of a slab on it has fibre speed zero on the two sides, so at
most a multiple of the distance to them: the slab, its sides and its inside are invariant.  Over
the chart of a saddle the quotient of the two distances grows at rate one, so the field is linear
there and an orbit that stays near a zero forwards, or backwards, is in a side.  An orbit from a
lower zero can only leave the box of the saddle high above the slab, so inside the slab it stays
over the unstable axis, and one that also runs into an upper zero is straight along a fibre;
there the traces are transverse.

## Main results

* `Sutured.DecomposingSurface.IsSlab.standardZero`: the zeros and their heights.
* `Sutured.DecomposingSurface.IsSlab.invariant`: slab, sides and inside are invariant.
* `Sutured.DecomposingSurface.IsSlab.exists_forward_trap`,
  `Sutured.DecomposingSurface.IsSlab.exists_backward_trap`: the half orbits near a zero.
* `Sutured.DecomposingSurface.IsSlab.transverse_traces`: transversality in the slab.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

namespace Slab

/-- On an interval a function whose derivative is bounded by a multiple of itself vanishes if it
has a zero. -/
theorem eq_zero_of_abs_deriv_le {u u' : ℝ → ℝ} {K : ℝ} {A : Set ℝ} (hA : Convex ℝ A)
    (hu : ∀ r ∈ A, HasDerivWithinAt u (u' r) A r) (hK : ∀ r ∈ A, |u' r| ≤ K * |u r|) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) (h0 : u x = 0) : u y = 0 := by
  have hd : ∀ σ : ℝ, ∀ r ∈ A, HasDerivWithinAt (fun r => u r * u r * Real.exp (σ * r))
      ((2 * (u r * u' r) + σ * (u r * u r)) * Real.exp (σ * r)) A r := fun σ r hr =>
    (((hu r hr).mul (hu r hr)).mul ((hasDerivAt_id r).const_mul σ).exp.hasDerivWithinAt
      ).congr_deriv (by simp only [id, Pi.mul_apply]; ring)
  have hb : ∀ r ∈ A, |u r * u' r| ≤ K * (u r * u r) := fun r hr => by
    rw [abs_mul, ← abs_mul_abs_self (u r), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK r hr) (abs_nonneg _)
  have hle : u y * u y * Real.exp ((if x ≤ y then -(2 * K) else 2 * K) * y) ≤ 0 := by
    split_ifs with hxy
    · have h1 := antitoneOn_of_hasDerivWithinAt_nonpos hA
        (fun r hr => (hd (-(2 * K)) r hr).continuousWithinAt)
        (fun r hr => (hd _ r (interior_subset hr)).mono interior_subset)
        (fun r hr => mul_nonpos_of_nonpos_of_nonneg
          (by linarith [(abs_le.1 (hb r (interior_subset hr))).2]) (Real.exp_nonneg _)) hx hy hxy
      simpa [h0] using h1
    · have h1 := monotoneOn_of_hasDerivWithinAt_nonneg hA
        (fun r hr => (hd (2 * K) r hr).continuousWithinAt)
        (fun r hr => (hd _ r (interior_subset hr)).mono interior_subset)
        (fun r hr => mul_nonneg (by linarith [(abs_le.1 (hb r (interior_subset hr))).1])
          (Real.exp_nonneg _)) hy hx (le_of_not_ge hxy)
      simpa [h0] using h1
  exact mul_self_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_left hle (Real.exp_pos _))
    (mul_self_nonneg _))

/-- On a convex set a solution of `u' = σ u` is an exponential. -/
theorem eq_mul_exp {u : ℝ → ℝ} {σ : ℝ} {A : Set ℝ} (hA : Convex ℝ A)
    (hu : ∀ r ∈ A, HasDerivWithinAt u (σ * u r) A r) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    u y = u x * Real.exp (σ * (y - x)) := by
  have hg : ∀ r ∈ A, HasDerivWithinAt (fun r => u r * Real.exp (-(σ * r))) 0 A r := fun r hr =>
    ((hu r hr).mul (((hasDerivAt_id r).const_mul σ).neg.exp.hasDerivWithinAt)).congr_deriv (by
      simp only [id, Pi.neg_apply]
      ring)
  have h := hA.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg (fun r _ => by simp) hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  calc u y = u y * Real.exp (-(σ * y)) * Real.exp (σ * y) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ = u x * Real.exp (σ * (y - x)) := by
        rw [h, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A solution of `u' = u` that is bounded for positive times vanishes. -/
theorem eq_zero_of_bounded_forward {u : ℝ → ℝ} {B : ℝ}
    (hu : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt u (u r) (Ici 0) r)
    (hB : ∀ r, 0 ≤ r → |u r| ≤ B) : u 0 = 0 := by
  by_contra h
  have hlim : Tendsto (fun r => |u 0| * Real.exp r) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (abs_pos.2 h)
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually_gt_atTop B).and (eventually_ge_atTop 0)).exists
  have he := eq_mul_exp (σ := 1) (convex_Ici 0) (fun r hr => by simpa using hu r hr)
    self_mem_Ici hr0
  have := hB r hr0
  rw [he, abs_mul, Real.abs_exp, one_mul, sub_zero] at this
  linarith

/-- A solution of `u' = -u` that is bounded before some time vanishes at that time. -/
theorem eq_zero_of_bounded_backward {u : ℝ → ℝ} {B T : ℝ}
    (hu : ∀ r ∈ Iic T, HasDerivWithinAt u (-u r) (Iic T) r) (hB : ∀ r ≤ T, |u r| ≤ B) :
    u T = 0 := by
  by_contra h
  have hlim : Tendsto (fun r => |u T| * Real.exp (T - r)) atBot atTop :=
    (Real.tendsto_exp_atTop.const_mul_atTop (abs_pos.2 h)).comp
      (tendsto_atTop_add_const_left _ T tendsto_neg_atBot_atTop)
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually_gt_atTop B).and (eventually_le_atBot T)).exists
  have he := eq_mul_exp (σ := -1) (convex_Iic T) (fun r hr => by simpa using hu r hr)
    self_mem_Iic hr0
  have := hB r hr0
  rw [he, abs_mul, Real.abs_exp, show -1 * (r - T) = T - r by ring] at this
  linarith

/-- Within the slab the change of height along a fibre is at most `2 c / 3`. -/
theorem abs_profile_le {c s : ℝ} (hc : 0 < c) (hs : |s| ≤ c) : |profile c s| ≤ 2 * c / 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have e1 : 2 * c / 3 - profile c s = (c - s) ^ 2 * (s + 2 * c) / (3 * c ^ 2) := by
    unfold profile; field_simp; ring
  have e2 : profile c s + 2 * c / 3 = (c + s) ^ 2 * (2 * c - s) / (3 * c ^ 2) := by
    unfold profile; field_simp; ring
  have i1 : 0 ≤ (c - s) ^ 2 * (s + 2 * c) / (3 * c ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  have i2 : 0 ≤ (c + s) ^ 2 * (2 * c - s) / (3 * c ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Slab

namespace DecomposingSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}
  {z : S.Surface} {e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)} {r : ℝ}

variable (S) in
/-- The inverse of the product neighbourhood on its image. -/
theorem exists_leftInverse_tube [Nonempty S.Surface] :
    ∃ L : M → S.Surface × ℝ, ∀ p : S.Surface × ℝ, L (S.tube p) = p ∧
      ContMDiffAt (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L (S.tube p) ∧
      ∀ b, mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (S.tube p)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p b) = b := by
  have he := S.isDecomposingTube.2.1
  refine ⟨(he.toOpenPartialHomeomorph S.tube).symm, fun p => ?_⟩
  have hl := he.toOpenPartialHomeomorph_left_inv S.tube (x := p)
  have hloc := S.isLocalDiffeomorph_tube p
  have hs : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (he.toOpenPartialHomeomorph S.tube).symm (S.tube p) := by
    refine hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with q hq
    conv_lhs => rw [← hloc.localInverse_right_inv hq]
    exact he.toOpenPartialHomeomorph_left_inv S.tube
  refine ⟨hl, hs, fun b => ?_⟩
  rw [← mfderiv_comp_apply p (hs.mdifferentiableAt (by simp))
    (hloc.contMDiffAt.mdifferentiableAt (by simp)),
    Filter.EventuallyEq.mfderiv_eq
      (show (he.toOpenPartialHomeomorph S.tube).symm ∘ S.tube =ᶠ[𝓝 p] id from
        Eventually.of_forall fun q => he.toOpenPartialHomeomorph_left_inv S.tube), mfderiv_id]
  rfl

/-- The part of the product neighbourhood with bounded second coordinate in a closed set is
closed. -/
theorem isClosed_tube_image {P : Set ℝ} (hP : IsClosed P) (hPc : P ⊆ Icc (-c) c) :
    IsClosed (S.tube '' {p | p.2 ∈ P}) :=
  (((isCompact_univ.prod isCompact_Icc).of_isClosed_subset (hP.preimage continuous_snd)
    fun _ hp => ⟨mem_univ _, hPc hp⟩).image S.isDecomposingTube.1.continuous).isClosed

/-- A point of the product neighbourhood over the interior of the surface is in the interior. -/
theorem tube_mem_interior {x : S.Surface} (hx : x ∈ (𝓡∂ 2).interior S.Surface) (s : ℝ) :
    S.tube (x, s) ∈ (𝓡∂ 3).interior M := by
  rw [← ModelWithCorners.compl_boundary] at hx ⊢
  exact fun hb => hx ((S.isDecomposingTube.2.2.2.1 (x, s)).1 hb)

/-- The coordinate along the fibres changes at the speed of the slab. -/
theorem IsSlab.mfderiv_snd_leftInverse (hs : S.IsSlab c g w V a h X U Z) {L : M → S.Surface × ℝ}
    (hL : ∀ p, L (S.tube p) = p ∧ ContMDiffAt (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L (S.tube p) ∧
      ∀ b, mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (S.tube p)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p b) = b)
    {p : S.Surface × ℝ} (hp : |p.2| ≤ 2 * c) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (L q).2) (S.tube p) (w (S.tube p))) =
      a p.1 * Slab.speed c p.2 := by
  rw [← hs.field_eq p hp, ← hs.field_snd p hp]
  refine (mfderiv_comp_apply (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (g := Prod.snd) (S.tube p)
    mdifferentiableAt_snd ((hL p).2.1.mdifferentiableAt (by simp)) _).trans ?_
  rw [mfderiv_snd, (hL p).2.2]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The derivative of a function along a curve with velocity `ρ • w`. -/
theorem hasDerivWithinAt_of_velocity {F : M → ℝ} {k : ℝ → M} {A : Set ℝ} {t ρ : ℝ}
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t))
    (hk : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) k A t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ • w (k t)))) :
    HasDerivWithinAt (fun s => F (k s))
      (ρ * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t) (w (k t)))) A t := by
  have h1 := hF.hasMFDerivAt.comp_hasMFDerivWithinAt t hk
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h1
  have h2 : HasFDerivWithinAt (fun s => F (k s))
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ • (show EuclideanSpace ℝ (Fin 3) from w (k t))))) A t := h1
  refine h2.hasDerivWithinAt.congr_deriv ?_
  show (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t))
    ((1 : ℝ) • ρ • (show EuclideanSpace ℝ (Fin 3) from w (k t))) = _
  rw [one_smul, map_smul]
  rfl

/-- A smooth function on the product that vanishes on a slice is bounded near the slice by a
multiple of the distance to it. -/
theorem exists_slice_bound {F : S.Surface × ℝ → ℝ} {d : ℝ} {p₀ : S.Surface × ℝ} (hd : p₀.2 = d)
    (hF : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F p₀) (h0 : ∀ x, F (x, d) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 p₀, |F p| ≤ K * |p.2 - d| := by
  set φ := extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p₀
  have h1 := (contMDiffAt_iff.1 hF).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp] at h1
  obtain ⟨K, t, ht, hL⟩ := (h1.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).convex_range
  rw [← map_extChartAt_nhds p₀] at ht
  have hcd : Tendsto (fun p : S.Surface × ℝ => (p.1, d)) (𝓝 p₀) (𝓝 p₀) := by
    have h : Continuous fun p : S.Surface × ℝ => (p.1, d) := by fun_prop
    simpa [← hd] using h.tendsto p₀
  refine ⟨K, K.coe_nonneg, ?_⟩
  filter_upwards [ht, hcd.eventually ht, extChartAt_source_mem_nhds (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p₀,
    hcd.eventually (extChartAt_source_mem_nhds (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p₀)]
    with p hp hp' hps hps'
  have h2 := hL.dist_le_mul _ hp _ hp'
  simp only [comp_apply] at h2
  rw [φ.left_inv hps, φ.left_inv hps', Real.dist_eq, h0, sub_zero, extChartAt_prod p₀] at h2
  simpa [Prod.dist_eq, Real.dist_eq, extChartAt_model_space_eq_id, chartAt_self_eq] using h2

/-- A field that agrees with the field of the slab on the slab keeps it, its sides and its
inside, also after multiplication with a function. -/
theorem IsSlab.invariant (hs : S.IsSlab c g w V a h X U Z) {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M))
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, v q = w q) (ρ : M → ℝ)
    (hρ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ) (cu : ℝ → M) (J : Set ℝ) (hJc : IsPreconnected J)
    (hcu : IsMIntegralCurveOn cu (fun q => ρ q • v q) J) (t : ℝ) (ht : t ∈ J)
    (P : Set ℝ) (hP : P = Icc (-c) c ∨ P = {c} ∨ P = {-c} ∨ P = Ioo (-c) c)
    (htP : cu t ∈ S.tube '' {p | p.2 ∈ P}) :
    ∀ s ∈ J, cu s ∈ S.tube '' {p | p.2 ∈ P} := by
  have hc := hs.pos
  have hPI : P ⊆ Icc (-c) c := by
    rcases hP with rfl | rfl | rfl | rfl <;> intro x hx
    · exact hx
    · rw [mem_singleton_iff.1 hx]
      exact ⟨by linarith, le_rfl⟩
    · rw [mem_singleton_iff.1 hx]
      exact ⟨le_rfl, by linarith⟩
    · exact Ioo_subset_Icc_self hx
  obtain ⟨p₀, -, -⟩ := id htP
  have : Nonempty S.Surface := ⟨p₀.1⟩
  obtain ⟨L, hL⟩ := S.exists_leftInverse_tube
  -- the speed of `v` along the fibres
  set G : M → ℝ := fun q =>
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => (L r).2) q (v q))
  have hG : ∀ p, ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p => G (S.tube p)) p :=
    fun p => (Manifold.contMDiffAt_mfderiv_apply (contMDiffAt_snd.comp _ (hL p).2.1)
      (hv (S.tube p))).comp p (S.isLocalDiffeomorph_tube p).contMDiffAt
  have hG0 : ∀ d, d = c ∨ d = -c → ∀ x, G (S.tube (x, d)) = 0 := fun d hd x => by
    have hdc : |d| = c := (abs_eq hc.le).2 hd
    simp only [G, heq _ ⟨(x, d), abs_le.1 hdc.le, rfl⟩]
    refine (hs.mfderiv_snd_leftInverse hL (p := (x, d)) (by simp only [hdc]; linarith)).trans ?_
    simp only [Slab.speed]
    rcases hd with rfl | rfl <;> ring
  have hopen : IsOpen (S.tube '' {p | |p.2| < 2 * c}) :=
    S.isDecomposingTube.2.1.isOpenMap _ (isOpen_lt (continuous_abs.comp continuous_snd)
      continuous_const)
  have key : ∀ r ∈ J, cu r ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} → ∀ᶠ r' in 𝓝[J] r,
      ∀ Q : Set ℝ, (Q = Icc (-c) c ∨ Q = P) →
        (cu r' ∈ S.tube '' {p | p.2 ∈ Q} ↔ cu r ∈ S.tube '' {p | p.2 ∈ Q}) := by
    intro r hr hrI
    obtain ⟨p, hp, hpe⟩ := hrI
    have hcr : ContinuousWithinAt cu J r := hcu.continuousOn r hr
    have hLr : ContinuousWithinAt (fun r' => L (cu r')) J r :=
      ContinuousAt.comp_continuousWithinAt (g := L) (by rw [← hpe]; exact (hL p).2.1.continuousAt)
        hcr
    have hσc : ContinuousWithinAt (fun r' => (L (cu r')).2) J r :=
      continuousAt_snd.comp_continuousWithinAt hLr
    have hin : ∀ᶠ r' in 𝓝[J] r, S.tube (L (cu r')) = cu r' := by
      filter_upwards [hcr.preimage_mem_nhdsWithin (hopen.mem_nhds
        ⟨p, (abs_le.2 hp).trans_lt (by linarith), hpe⟩)] with r' ⟨p', _, hpe'⟩
      rw [← hpe', (hL p').1]
    have hside : ∀ d, d = c ∨ d = -c → ∀ᶠ r' in 𝓝[J] r,
        ((L (cu r')).2 < d ↔ (L (cu r)).2 < d) ∧ (d < (L (cu r')).2 ↔ d < (L (cu r)).2) := by
      intro d hd
      rcases lt_trichotomy (L (cu r)).2 d with hlt | he | hgt
      · filter_upwards [hσc.eventually_lt_const hlt] with r' h'
        exact ⟨iff_of_true h' hlt, iff_of_false h'.le.not_gt hlt.le.not_gt⟩
      · have he' : p.2 = d := by rwa [← hpe, (hL p).1] at he
        obtain ⟨K, hK, hev⟩ := exists_slice_bound he' (hG p) (hG0 d hd)
        have hev' : ∀ᶠ r' in 𝓝[J] r, |ρ (cu r')| < |ρ (cu r)| + 1 ∧
            |G (S.tube (L (cu r')))| ≤ K * |(L (cu r')).2 - d| := by
          refine ((((continuous_abs.comp hρ.continuous).continuousAt).comp_continuousWithinAt
            hcr).eventually_lt_const (lt_add_one _)).and
              ((show Tendsto (fun r' => L (cu r')) (𝓝[J] r) (𝓝 p) from ?_).eventually hev)
          have hp2 : L (cu r) = p := by rw [← hpe, (hL p).1]
          exact hp2 ▸ hLr
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hin.and hev')
        have hconv : Convex ℝ (Metric.ball r ε ∩ J) :=
          (convex_ball r ε).inter hJc.ordConnected.convex
        filter_upwards [inter_mem_nhdsWithin J (Metric.ball_mem_nhds r hε)] with r' hr'
        have hz := Slab.eq_zero_of_abs_deriv_le hconv (u := fun x => (L (cu x)).2 - d)
          (u' := fun x => ρ (cu x) * G (cu x)) (K := (|ρ (cu r)| + 1) * K) (fun x hx => by
            refine (hasDerivWithinAt_of_velocity (w := v) (ρ := ρ (cu x))
              (F := fun q => (L q).2) ?_ ((hcu x hx.2).mono inter_subset_right)).sub_const d
            rw [← (hball hx).1]
            exact mdifferentiableAt_snd.comp _ ((hL _).2.1.mdifferentiableAt (by simp)))
          (fun x hx => by
            obtain ⟨h1, h2, h3⟩ := hball hx
            rw [h1] at h3
            rw [abs_mul, mul_assoc]
            exact mul_le_mul h2.le h3 (abs_nonneg _) (by positivity))
          (x := r) ⟨Metric.mem_ball_self hε, hr⟩ (y := r') ⟨hr'.2, hr'.1⟩ (by simp [he])
        rw [sub_eq_zero.1 hz, he]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · filter_upwards [hσc.eventually_const_lt hgt] with r' h'
        exact ⟨iff_of_false h'.le.not_gt hgt.le.not_gt, iff_of_true h' hgt⟩
    filter_upwards [hin, hside c (Or.inl rfl), hside (-c) (Or.inr rfl)] with r' h' hu hl
    have hmemiff : ∀ x, S.tube (L (cu x)) = cu x → ∀ Q : Set ℝ,
        (cu x ∈ S.tube '' {p | p.2 ∈ Q} ↔ (L (cu x)).2 ∈ Q) := fun x hx Q =>
      ⟨fun ⟨p', hp', hpe'⟩ => by rwa [← hpe', (hL p').1], fun hx' => ⟨_, hx', hx⟩⟩
    intro Q hQ
    rw [hmemiff r' h', hmemiff r (by rw [← hpe, (hL p).1])]
    have hQ' : Q = Icc (-c) c ∨ Q = {c} ∨ Q = {-c} ∨ Q = Ioo (-c) c :=
      hQ.elim Or.inl fun e => e ▸ hP
    rcases hQ' with rfl | rfl | rfl | rfl
    · simp only [Set.mem_Icc, ← not_lt, hu.2, hl.1]
    · simp only [mem_singleton_iff, le_antisymm_iff, ← not_lt, hu.1, hu.2]
    · simp only [mem_singleton_iff, le_antisymm_iff, ← not_lt, hl.1, hl.2]
    · simp only [Set.mem_Ioo, hu.1, hl.2]
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 hJc
  have key' : ∀ x : J, cu x ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} → ∀ᶠ y : J in 𝓝 x,
      ∀ Q : Set ℝ, (Q = Icc (-c) c ∨ Q = P) →
        (cu y ∈ S.tube '' {p | p.2 ∈ Q} ↔ cu x ∈ S.tube '' {p | p.2 ∈ Q}) := fun x hx => by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually
      (eventually_nhdsWithin_iff.1 (key x x.2 hx))] with y hy
    exact hy y.2
  have hall : ∀ r : J, cu r ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} := fun r => by
    have hcl : IsClopen {r : J | cu r ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}} :=
      ⟨(isClosed_tube_image isClosed_Icc subset_rfl).preimage
        (continuousOn_iff_continuous_domRestrict.1 hcu.continuousOn),
        isOpen_iff_eventually.2 fun x hx => (key' x hx).mono fun y hy => (hy _ (Or.inl rfl)).2 hx⟩
    exact (hcl.eq_univ ⟨⟨t, ht⟩, image_mono (f := S.tube) (fun p hp => hPI hp :
      {p : S.Surface × ℝ | p.2 ∈ P} ⊆ {p | p.2 ∈ Icc (-c) c}) htP⟩).ge (mem_univ r)
  intro r hr
  have hcl : IsClopen {r : J | cu r ∈ S.tube '' {p | p.2 ∈ P}} :=
    ⟨⟨isOpen_iff_eventually.2 fun x hx => (key' x (hall x)).mono
      fun y hy h' => hx ((hy P (Or.inr rfl)).1 h')⟩,
      isOpen_iff_eventually.2 fun x hx => (key' x (hall x)).mono
        fun y hy => (hy P (Or.inr rfl)).2 hx⟩
  exact (hcl.eq_univ ⟨⟨t, ht⟩, htP⟩).ge (mem_univ (⟨r, hr⟩ : J))

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The derivative of a function along a trajectory of the field. -/
theorem hasDerivWithinAt_of_isMIntegralCurveOn {F : M → ℝ} {k : ℝ → M} {A : Set ℝ} {t : ℝ}
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t)) (hk : IsMIntegralCurveOn k w A)
    (ht : t ∈ A) :
    HasDerivWithinAt (fun s => F (k s))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t) (w (k t))) A t := by
  have h1 := hasDerivWithinAt_of_velocity (w := w) (ρ := 1) hF
    (by rw [one_smul]; exact hk t ht)
  rwa [one_mul] at h1

/-- The derivative of a coordinate of the chart of a saddle on the product neighbourhood. -/
theorem IsSaddleBox.hasCoordDeriv (hb : S.IsSaddleBox c g V a h X z e r) {L : M → S.Surface × ℝ}
    (hL : ∀ p, L (S.tube p) = p ∧ ContMDiffAt (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L (S.tube p) ∧
      ∀ b, mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (S.tube p)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p b) = b)
    {p : S.Surface × ℝ} (hp : p.1 ∈ e.source) (i : Fin 2) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun q => (e (L q).1).1 i - (e z).1 i) (S.tube p) ∧
      ∀ b : EuclideanSpace ℝ (Fin 2) × ℝ,
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (e (L q).1).1 i - (e z).1 i) (S.tube p)
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p b)) =
        (show EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) p.1 b.1) i := by
  set E₁ : S.Surface → EuclideanSpace ℝ (Fin 2) := fun y => (e y).1
  set G : S.Surface × ℝ → ℝ :=
    (fun y : EuclideanSpace ℝ (Fin 2) => y i - (e z).1 i) ∘ (E₁ ∘ Prod.fst)
  have hE₁ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ E₁ p.1 :=
    ((𝓡∂ 2).contMDiff (n := ∞)).contMDiffAt.comp p.1
      (contMDiffAt_of_mem_maximalAtlas hb.mem_atlas hp)
  have hpr : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)
      (fun y : EuclideanSpace ℝ (Fin 2) => y i - (e z).1 i) (E₁ p.1)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const _).hasMFDerivAt
  have hGd := HasMFDerivAt.comp p hpr ((hE₁.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) p))
  have hps : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i - (e z).1 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const
  have hGs : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G p :=
    hps.contMDiff.contMDiffAt.comp p (hE₁.comp p contMDiffAt_fst)
  rw [← (hL p).1] at hGs
  refine ⟨hGs.comp (S.tube p) (hL p).2.1, fun b => ?_⟩
  have h1 := mfderiv_comp_apply (g := G) (f := L) (S.tube p) (hGs.mdifferentiableAt (by simp))
    ((hL p).2.1.mdifferentiableAt (by simp))
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p b)
  refine h1.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) × ℝ =>
    (show EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ from
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) G (L (S.tube p))) v) ((hL p).2.2 b)).trans ?_)
  rw [(hL p).1, hGd.mfderiv]
  rfl

/-- The derivative of the chart of a saddle in the coordinates of the plane is injective. -/
theorem IsSaddleBox.injective_mfderiv (hb : S.IsSaddleBox c g V a h X z e r) {x : S.Surface}
    (hx : x ∈ e.source) :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) x) := by
  have hed : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e x :=
    (contMDiffAt_of_mem_maximalAtlas hb.mem_atlas hx).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) x =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) e x := by
    refine (((𝓡∂ 2).hasMFDerivAt (x := e x)).comp x hed.hasMFDerivAt).mfderiv.trans ?_
    exact ContinuousLinearMap.id_comp _
  rw [h1]
  exact (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
    ⟨(contMDiffOn_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp)⟩ hx).1

/-- Along the field the coordinates of the chart of a saddle change linearly. -/
theorem IsSlab.hasFieldDeriv (hs : S.IsSlab c g w V a h X U Z)
    (hb : S.IsSaddleBox c g V a h X z e r) {L : M → S.Surface × ℝ}
    (hL : ∀ p, L (S.tube p) = p ∧ ContMDiffAt (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L (S.tube p) ∧
      ∀ b, mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (S.tube p)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p b) = b)
    {p : S.Surface × ℝ} (hp : p.1 ∈ e.source) (hp2 : |p.2| ≤ 2 * c) (i : Fin 2) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (e (L q).1).1 i - (e z).1 i) (S.tube p)
      (w (S.tube p))) =
      (if (i : ℕ) < 1 then -1 else 1) * ((e p.1).1 i - (e z).1 i) := by
  have hV : (show EuclideanSpace ℝ (Fin 2) × ℝ from V p) = (X p.1, Slab.speed c p.2) :=
    hb.field_eq p.1 hp p.2 hp2
  rw [← hs.field_eq p hp2]
  refine ((hb.hasCoordDeriv hL hp i).2 _).trans ?_
  refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) (hb.linear p.1 hp))
  exact congrArg (fun b : EuclideanSpace ℝ (Fin 2) × ℝ => (show EuclideanSpace ℝ (Fin 2) from
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) p.1 b.1) i) hV

/-- A centred chart of the slab at a zero over a saddle, in which the field is linear: the
coordinates of the chart of the saddle and, in the place given by `π`, the quotient of the
distances to the two sides. -/
theorem IsSlab.exists_zeroChart (hs : S.IsSlab c g w V a h X U Z)
    (hb : S.IsSaddleBox c g V a h X z e r) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    (π : Equiv.Perm (Fin 3)) :
    ∃ e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ e' e'.source ∧ ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ e'.symm e'.target ∧
      S.tube (z, -(τ * c)) ∈ e'.source ∧ e' (S.tube (z, -(τ * c))) = 0 ∧
      e'.source ⊆ (𝓡∂ 3).interior M ∧
      (∀ q ∈ e'.source, e' q (π 2) = 0 → ∃ x, S.tube (x, -(τ * c)) = q) ∧
      ∀ q ∈ e'.source, ∀ k : Fin 3,
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => e' q k) q (w q)) =
          ![-1, 1, τ] (π.symm k) * e' q k := by
  classical
  have hc := hs.pos
  have : Nonempty S.Surface := ⟨z⟩
  obtain ⟨L, hL⟩ := S.exists_leftInverse_tube
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hτa : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hzi : ∀ x ∈ e.source, 0 < (e x).1 0 := fun x hx => by
    have h1 := (Brouwer.isInteriorPoint_iff_of_mem_source (𝓡∂ 2) e hx).1 (hb.source_subset hx)
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  set ez : Fin 2 → ℝ := fun i => (e z).1 i
  set comp : Fin 3 → M → ℝ := ![fun q => (e (L q).1).1 0 - ez 0, fun q => (e (L q).1).1 1 - ez 1,
    fun q => (c + τ * (L q).2) / (c - τ * (L q).2)]
  set F : M → EuclideanSpace ℝ (Fin 3) := fun q => WithLp.toLp 2 fun k => comp (π.symm k) q
  set A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun y =>
    WithLp.toLp 2 ![y (π 0) + ez 0, y (π 1) + ez 1]
  set s₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => τ * (c * (y (π 2) - 1) / (y (π 2) + 1))
  set G : EuclideanSpace ℝ (Fin 3) → M := fun y => S.tube (e.symm ((𝓡∂ 2).symm (A y)), s₀ y)
  set O : Set (S.Surface × ℝ) := {p | p.1 ∈ e.source ∧ τ * p.2 ∈ Ioo (-(3 / 2 * c)) 0}
  set T : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | (0 < A y 0 ∧ (𝓡∂ 2).symm (A y) ∈ e.target) ∧ y (π 2) ∈ Ioo (-(1 / 5) : ℝ) 1}
  have hOo : IsOpen O := (e.open_source.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_const.mul continuous_snd))
  have hAc : ContDiff ℝ ∞ A := contDiff_piLp' 2 fun i => by
    fin_cases i <;>
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) _).contDiff.add contDiff_const)
  have hTo : IsOpen T :=
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      hAc.continuous)).inter
        (e.open_target.preimage ((𝓡∂ 2).continuous_symm.comp hAc.continuous))).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) _).continuous)
  have hFp : ∀ p : S.Surface × ℝ, ∀ k, F (S.tube p) k = ![(e p.1).1 0 - ez 0, (e p.1).1 1 - ez 1,
      (c + τ * p.2) / (c - τ * p.2)] (π.symm k) := fun p k => by
    show comp (π.symm k) (S.tube p) = _
    generalize π.symm k = j
    fin_cases j <;> simp [comp, (hL p).1]
  have hFπ : ∀ p : S.Surface × ℝ, F (S.tube p) (π 0) = (e p.1).1 0 - ez 0 ∧
      F (S.tube p) (π 1) = (e p.1).1 1 - ez 1 ∧
      F (S.tube p) (π 2) = (c + τ * p.2) / (c - τ * p.2) := fun p =>
    ⟨by rw [hFp, Equiv.symm_apply_apply]; rfl, by rw [hFp, Equiv.symm_apply_apply]; rfl,
      by rw [hFp, Equiv.symm_apply_apply]; rfl⟩
  have hAF : ∀ p, A (F (S.tube p)) = (e p.1).1 := fun p => by
    obtain ⟨h0, h1, -⟩ := hFπ p
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [A, h0, h1]
  have hden : ∀ p ∈ O, 0 < c - τ * p.2 := fun p hp => by linarith [hp.2.2]
  have hsrc : ∀ p ∈ O, F (S.tube p) ∈ T := fun p hp => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hAF]
      exact hzi _ hp.1
    · rw [hAF]
      show (𝓡∂ 2).symm ((𝓡∂ 2) (e p.1)) ∈ e.target
      rw [ModelWithCorners.left_inv]
      exact e.map_source hp.1
    · obtain ⟨-, h1, h2⟩ := hp
      rw [(hFπ p).2.2, Set.mem_Ioo, lt_div_iff₀ (by linarith), div_lt_one (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hs₀ : ∀ p ∈ O, s₀ (F (S.tube p)) = p.2 := fun p hp => by
    have h2 := hden p hp
    have h3 : c * ((c + τ * p.2) / (c - τ * p.2) - 1) / ((c + τ * p.2) / (c - τ * p.2) + 1) =
        τ * p.2 := by
      rw [div_sub_one h2.ne', div_add_one h2.ne', mul_div_assoc',
        div_div_div_cancel_right₀ h2.ne',
        show c + τ * p.2 + (c - τ * p.2) = 2 * c by ring]
      field_simp
      ring
    simp only [s₀, (hFπ p).2.2, h3, ← mul_assoc, hτ2, one_mul]
  have htgt : ∀ y ∈ T, (e.symm ((𝓡∂ 2).symm (A y)), s₀ y) ∈ O := fun y hy => by
    refine ⟨e.map_target hy.1.2, ?_⟩
    obtain ⟨h1, h2⟩ := hy.2
    show τ * s₀ y ∈ _
    simp only [s₀, ← mul_assoc, hτ2, one_mul]
    rw [Set.mem_Ioo, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    exact ⟨by nlinarith, by nlinarith⟩
  have hright : ∀ y ∈ T, F (G y) = y := fun y hy => by
    have hA : (e (e.symm ((𝓡∂ 2).symm (A y)))).1 = A y := by
      rw [e.right_inv hy.1.2]
      exact (𝓡∂ 2).right_inv (by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact hy.1.1.le)
    refine PiLp.ext fun k => ?_
    rw [show F (G y) k = _ from hFp _ k]
    obtain ⟨j, rfl⟩ := π.surjective k
    rw [Equiv.symm_apply_apply]
    have h1 : 0 < y (π 2) + 1 := by linarith [hy.2.1]
    fin_cases j
    · show (e _).1 0 - ez 0 = _
      rw [hA]; simp [A]
    · show (e _).1 1 - ez 1 = _
      rw [hA]; simp [A]
    · show (c + τ * s₀ y) / (c - τ * s₀ y) = y (π 2)
      simp only [s₀, ← mul_assoc, hτ2, one_mul]
      rw [div_eq_iff]
      · field_simp; ring
      · intro h0
        field_simp at h0
        nlinarith
  let e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := F
      invFun := G
      source := S.tube '' O
      target := T
      map_source' := by rintro _ ⟨p, hp, rfl⟩; exact hsrc p hp
      map_target' := fun y hy => ⟨_, htgt y hy, rfl⟩
      left_inv' := by
        rintro _ ⟨p, hp, rfl⟩
        show S.tube _ = S.tube p
        rw [hAF, hs₀ p hp]
        show S.tube (e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e p.1))), p.2) = _
        rw [ModelWithCorners.left_inv, e.left_inv hp.1]
      right_inv' := hright
      open_source := S.isDecomposingTube.2.1.isOpenMap _ hOo
      open_target := hTo
      continuousOn_toFun := by
        rintro _ ⟨p, hp, rfl⟩
        refine ((PiLp.continuous_toLp 2 _).continuousAt.comp
          (continuousAt_pi.2 fun k => ?_)).continuousWithinAt
        generalize π.symm k = j
        fin_cases j
        · exact (hb.hasCoordDeriv hL hp.1 0).1.continuousAt
        · exact (hb.hasCoordDeriv hL hp.1 1).1.continuousAt
        · refine ((continuousAt_const.add (continuousAt_const.mul
            (hL p).2.1.continuousAt.snd)).div
            (continuousAt_const.sub (continuousAt_const.mul (hL p).2.1.continuousAt.snd)) ?_)
          simp only [(hL p).1]
          exact (hden p hp).ne'
      continuousOn_invFun := fun y hy => by
        refine (S.isDecomposingTube.1.continuous.continuousAt.comp
          ((ContinuousAt.comp (g := e.symm) (f := fun y => (𝓡∂ 2).symm (A y))
            (e.continuousAt_symm hy.1.2)
            ((𝓡∂ 2).continuous_symm.comp hAc.continuous).continuousAt).prodMk ?_)
          ).continuousWithinAt
        refine continuousAt_const.mul ((continuousAt_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (π 2)).continuous.continuousAt.sub continuousAt_const)).div
            ((EuclideanSpace.proj (𝕜 := ℝ) (π 2)).continuous.continuousAt.add continuousAt_const)
              ?_)
        show y (π 2) + 1 ≠ 0
        linarith [hy.2.1] }
  have hq : ∀ p ∈ O, ∀ j : Fin 3, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (comp j) (S.tube p) ∧
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (comp j) (S.tube p) (w (S.tube p))) =
        ![-1, 1, τ] j * comp j (S.tube p) := by
    intro p hp j
    have habs : |p.2| ≤ 2 * c := by
      obtain ⟨-, h1, h2⟩ := hp
      rw [← one_mul |p.2|, ← hτa, ← abs_mul, abs_le]
      constructor <;> linarith
    fin_cases j
    · refine ⟨(hb.hasCoordDeriv hL hp.1 0).1, ?_⟩
      refine (hs.hasFieldDeriv hb hL hp.1 habs 0).trans ?_
      simp [comp, ez, (hL p).1]
    · refine ⟨(hb.hasCoordDeriv hL hp.1 1).1, ?_⟩
      refine (hs.hasFieldDeriv hb hL hp.1 habs 1).trans ?_
      simp [comp, ez, (hL p).1]
    · have h2 := hden p hp
      have hd : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun q => (L q).2) (S.tube p) :=
        contMDiffAt_snd.comp _ (hL p).2.1
      set ζ : ℝ → ℝ := fun s => (c + τ * s) / (c - τ * s)
      have hζd : HasDerivAt ζ (2 * τ * c / (c - τ * p.2) ^ 2) p.2 :=
        ((((hasDerivAt_id p.2).const_mul τ).const_add c).div
          (((hasDerivAt_id p.2).const_mul τ).const_sub c) h2.ne').congr_deriv (by
            simp only [id]; ring)
      have hζs : ContDiffAt ℝ ∞ ζ ((L (S.tube p)).2) := by
        rw [(hL p).1]
        exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) h2.ne'
      refine ⟨hζs.contMDiffAt.comp (f := fun q => (L q).2) (S.tube p) hd, ?_⟩
      have hc' := mfderiv_comp_apply (g := ζ) (f := fun q => (L q).2) (S.tube p)
        (hζs.contMDiffAt.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
        (w (S.tube p))
      refine hc'.trans ?_
      show (show ℝ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ζ (L (S.tube p)).2)
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (L q).2) (S.tube p) (w (S.tube p))) = _
      rw [hs.mfderiv_snd_leftInverse hL habs, hb.speed_eq _ hp.1, one_mul, mfderiv_eq_fderiv,
        (hL p).1, hζd.hasFDerivAt.fderiv]
      show Slab.speed c p.2 * (2 * τ * c / (c - τ * p.2) ^ 2) =
        τ * ((c + τ * (L (S.tube p)).2) / (c - τ * (L (S.tube p)).2))
      rw [(hL p).1, Slab.speed,
        show c ^ 2 - p.2 ^ 2 = (c + τ * p.2) * (c - τ * p.2) by
          linear_combination (p.2 ^ 2) * hτ2]
      field_simp
  refine ⟨e', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    exact (PiLp.continuousLinearEquiv 2 ℝ
      fun _ : Fin 3 => ℝ).symm.contDiff.contMDiff.contMDiffAt.comp (S.tube p)
      (contMDiffAt_pi_space.2 fun k => (hq p hp _).1)
  · intro y hy
    have h1 : ContMDiffWithinAt (𝓡 3) (𝓡∂ 2) ∞ (fun y => e.symm ((𝓡∂ 2).symm (A y))) T y := by
      refine ((contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).comp
        (((𝓡∂ 2).contMDiffOn_symm).comp hAc.contMDiff.contMDiffOn fun y hy => ?_)
        fun y hy => hy.1.2) y hy
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hy.1.1.le
    have h2 : ContDiffAt ℝ ∞ s₀ y :=
      contDiffAt_const.mul ((contDiffAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (π 2)).contDiff.contDiffAt.sub contDiffAt_const)).div
          ((EuclideanSpace.proj (𝕜 := ℝ) (π 2)).contDiff.contDiffAt.add contDiffAt_const)
          (show y (π 2) + 1 ≠ 0 by linarith [hy.2.1]))
    exact S.isDecomposingTube.1.contMDiffAt.comp_contMDiffWithinAt y
      (h1.prodMk h2.contMDiffAt.contMDiffWithinAt)
  · refine ⟨(z, -(τ * c)), ⟨hb.mem_source, ?_⟩, rfl⟩
    simp only [mul_neg, ← mul_assoc, hτ2, one_mul]
    exact ⟨by linarith, by linarith⟩
  · refine PiLp.ext fun k => ?_
    rw [show e' (S.tube (z, -(τ * c))) k = _ from hFp _ k]
    generalize π.symm k = j
    fin_cases j <;> simp [ez, ← mul_assoc, hτ2]
  · rintro _ ⟨p, hp, rfl⟩
    exact tube_mem_interior (hb.source_subset hp.1) p.2
  · rintro _ ⟨p, hp, rfl⟩ h0
    rw [show e' (S.tube p) (π 2) = _ from (hFπ p).2.2] at h0
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · refine ⟨p.1, congrArg S.tube (Prod.ext rfl ?_)⟩
      show -(τ * c) = p.2
      linear_combination (-τ) * h1 + p.2 * hτ2
    · exact absurd h1 (hden p hp).ne'
  · rintro _ ⟨p, hp, rfl⟩ k
    exact (hq p hp (π.symm k)).2

/-- A zero of a slab over a saddle is a standard zero. -/
theorem IsSlab.hasStandardZero (hs : S.IsSlab c g w V a h X U Z)
    (hb : S.IsSaddleBox c g V a h X z e r) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    (π : Equiv.Perm (Fin 3)) {k : ℕ}
    (hk : ∀ i : Fin 3, ![-1, 1, τ] (π.symm i) = if (i : ℕ) < k then (-1 : ℝ) else 1) :
    HasStandardZero w (S.tube (z, -(τ * c))) k := by
  obtain ⟨e', he, he', hp, hp0, hint, -, hread⟩ := hs.exists_zeroChart hb τ hτ π
  obtain ⟨d, hd, b, hpd, hde, hdb⟩ := exists_halfSpaceChart he he' hp
  refine ⟨hint hp, d, hd, hpd, fun q hq => PiLp.ext fun i => ?_⟩
  have hdm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (d r).1) q :=
    (((𝓡∂ 3).contMDiff (n := ∞)).mdifferentiableAt (by simp)).comp q
      ((contMDiffAt_of_mem_maximalAtlas hd hq).mdifferentiableAt (by simp))
  have hc := mfderiv_comp_apply (g := fun y : EuclideanSpace ℝ (Fin 3) => y i) q
    (show MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
        (fun y : EuclideanSpace ℝ (Fin 3) => y i) (d q).1 from
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.mdifferentiableAt) hdm (w q)
  rw [mfderiv_eq_fderiv,
    show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y i) (d q).1 = EuclideanSpace.proj i from
      (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv] at hc
  refine Eq.trans hc.symm ?_
  have hev : ((fun y : EuclideanSpace ℝ (Fin 3) => y i) ∘ fun r => (d r).1) =ᶠ[𝓝 q]
      fun r => e' r i + b i := by
    filter_upwards [d.open_source.mem_nhds hq] with r hr
    simp [hdb r hr]
  have hei : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => e' r i) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.mdifferentiableAt).comp q
      (((he q (hde hq)).contMDiffAt (e'.open_source.mem_nhds (hde hq))).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq]
  refine (congrArg (fun D : TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ => D (w q))
    (hei.hasMFDerivAt.add (hasMFDerivAt_const (b i) q)).mfderiv).trans ?_
  show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => e' r i) q (w q)) + 0 = _
  rw [add_zero]
  refine (hread q (hde hq) i).trans ?_
  simp [hdb q hq, hdb _ hpd, hp0, hk]

/-- The zeros of a slab are saddles at two heights. -/
theorem IsSlab.standardZero (hs : S.IsSlab c g w V a h X U Z) {z : S.Surface} (hz : z ∈ Z) :
    HasStandardZero w (S.tube (z, -c)) 1 ∧ g (S.tube (z, -c)) = -(2 * c / 3) ∧
      HasStandardZero w (S.tube (z, c)) 2 ∧ g (S.tube (z, c)) = 2 * c / 3 := by
  obtain ⟨e, r, hb⟩ := hs.exists_box z hz
  have hc := hs.pos
  have h1 := hs.hasStandardZero hb 1 (Or.inl rfl) (Equiv.refl _) (k := 1)
    fun i => by fin_cases i <;> simp
  have h2 := hs.hasStandardZero hb (-1) (Or.inr rfl) (Equiv.swap 1 2) (k := 2)
    fun i => by fin_cases i <;> simp [Equiv.swap_apply_def]
  simp only [one_mul, neg_mul, neg_neg] at h1 h2
  refine ⟨h1, ?_, h2, ?_⟩ <;>
    rw [hb.height_add z hb.mem_source _ (by simp [abs_of_pos hc]; linarith), hb.height_eq,
      Slab.profile] <;> field_simp <;> ring

/-- An orbit that stays near a lower zero forwards lies in the slab. -/
theorem IsSlab.exists_forward_trap (hs : S.IsSlab c g w V a h X U Z) {z : S.Surface}
    (hz : z ∈ Z) :
    ∃ N ∈ 𝓝 (S.tube (z, -c)), ∀ cu : ℝ → M,
      IsMIntegralCurveOn cu w (Ici 0) → (∀ t, 0 ≤ t → cu t ∈ N) →
        cu 0 ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} := by
  obtain ⟨e, r, hb⟩ := hs.exists_box z hz
  have hc := hs.pos
  obtain ⟨e', he, -, hp, hp0, -, hside, hread⟩ :=
    hs.exists_zeroChart hb 1 (Or.inl rfl) (Equiv.refl _)
  rw [one_mul] at hp hp0
  refine ⟨e'.source ∩ {q | |e' q 2| < 1}, inter_mem (e'.open_source.mem_nhds hp) ?_,
    fun cu hcu hmem => ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs.continuousAt.comp
      (e'.continuousAt hp)).preimage_mem_nhds (Iio_mem_nhds (by simp [hp0]))
  have h0 : e' (cu 0) 2 = 0 := Slab.eq_zero_of_bounded_forward (fun t ht => by
      have hm := (hmem t ht).1
      have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => e' q 2) (cu t) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.mdifferentiableAt).comp (cu t)
          (((he _ hm).contMDiffAt (e'.open_source.mem_nhds hm)).mdifferentiableAt (by simp))
      refine (hasDerivWithinAt_of_isMIntegralCurveOn hd hcu ht).congr_deriv ?_
      refine (hread _ hm 2).trans ?_
      simp)
    fun t ht => (hmem t ht).2.le
  obtain ⟨x, hx⟩ := hside _ (hmem 0 le_rfl).1 h0
  exact ⟨(x, -(1 * c)), ⟨by simp, by linarith⟩, hx⟩

/-- An orbit that stays near an upper zero backwards lies in the slab. -/
theorem IsSlab.exists_backward_trap (hs : S.IsSlab c g w V a h X U Z) {z : S.Surface}
    (hz : z ∈ Z) :
    ∃ N ∈ 𝓝 (S.tube (z, c)), ∀ cu : ℝ → M,
      IsMIntegralCurveOn cu w (Iic 0) → (∀ t, t ≤ 0 → cu t ∈ N) →
        cu 0 ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} := by
  obtain ⟨e, r, hb⟩ := hs.exists_box z hz
  have hc := hs.pos
  obtain ⟨e', he, -, hp, hp0, -, hside, hread⟩ :=
    hs.exists_zeroChart hb (-1) (Or.inr rfl) (Equiv.refl _)
  simp only [neg_mul, one_mul, neg_neg] at hp hp0 hside
  refine ⟨e'.source ∩ {q | |e' q 2| < 1}, inter_mem (e'.open_source.mem_nhds hp) ?_,
    fun cu hcu hmem => ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs.continuousAt.comp
      (e'.continuousAt hp)).preimage_mem_nhds (Iio_mem_nhds (by simp [hp0]))
  have h0 : e' (cu 0) 2 = 0 := Slab.eq_zero_of_bounded_backward (fun t ht => by
      have hm := (hmem t ht).1
      have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => e' q 2) (cu t) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.mdifferentiableAt).comp (cu t)
          (((he _ hm).contMDiffAt (e'.open_source.mem_nhds hm)).mdifferentiableAt (by simp))
      refine (hasDerivWithinAt_of_isMIntegralCurveOn hd hcu ht).congr_deriv ?_
      refine (hread _ hm 2).trans ?_
      simp)
    fun t ht => (hmem t ht).2.le
  obtain ⟨x, hx⟩ := hside _ (hmem 0 le_rfl).1 h0
  exact ⟨(x, c), ⟨by linarith, le_rfl⟩, hx⟩

/-- The height of a slab does not fall along a trajectory in its interior. -/
theorem IsSlab.mfderiv_nonneg (hs : S.IsSlab c g w V a h X U Z) {q : M}
    (hq : q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}) (hqi : q ∈ (𝓡∂ 3).interior M) :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w q)) := by
  by_cases h0 : w q = 0
  · rw [h0]
    exact le_of_eq (map_zero (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q)).symm
  obtain ⟨p, hp, rfl⟩ := hq
  refine (hs.increases _
    (hs.slab_subset p ((abs_le.2 hp).trans_lt (by linarith [hs.pos]))) ?_ h0).le
  rw [← ModelWithCorners.compl_boundary] at hqi
  rintro ⟨i, x, he | he⟩ <;> exact hqi (he ▸ γ.collar_subset i (mem_range_self _))

/-- A half orbit in the slab that ends at a zero, and whose height is not beyond the ends of the
unstable axis of the saddle, lies over that axis. -/
theorem IsSlab.mem_axis (hs : S.IsSlab c g w V a h X U Z)
    (hb : S.IsSaddleBox c g V a h X z e r) {L : M → S.Surface × ℝ}
    (hL : ∀ p, L (S.tube p) = p ∧ ContMDiffAt (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L (S.tube p) ∧
      ∀ b, mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (S.tube p)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p b) = b)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {i j : Fin 2} (hij : ∀ l, l = i ∨ l = j)
    (hi : σ * (if (i : ℕ) < 1 then -1 else 1) = -1)
    (hend : ∀ x ∈ e.source, |(e x).1 j - (e z).1 j| = r → (e x).1 i = (e z).1 i → 4 * c < σ * h x)
    {k : ℝ → M} (hk : IsMIntegralCurveOn k (fun q => σ • w q) (Iic 0))
    (hkK : ∀ t ≤ 0, k t ∈ S.tube '' {p | p.2 ∈ Icc (-c) c})
    (hki : ∀ t ≤ 0, k t ∈ (𝓡∂ 3).interior M)
    (hlim : Tendsto k atBot (𝓝 (S.tube (z, -(σ * c))))) (hg : σ * g (k 0) < 3 * c) :
    (L (k 0)).1 ∈ e.source ∧ (e (L (k 0)).1).1 i = (e z).1 i ∧
      |(e (L (k 0)).1).1 j - (e z).1 j| ≤ r := by
  have hc := hs.pos
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set u : Fin 2 → ℝ → ℝ := fun l t => (e (L (k t)).1).1 l - (e z).1 l
  have hkL : ∀ t ≤ 0, S.tube (L (k t)) = k t ∧ |(L (k t)).2| ≤ c := fun t ht => by
    obtain ⟨p, hp, hpe⟩ := hkK t ht
    rw [← hpe, (hL p).1]
    exact ⟨rfl, abs_le.2 hp⟩
  have hud : ∀ {A : Set ℝ}, A ⊆ Iic 0 → ∀ t ∈ A, (L (k t)).1 ∈ e.source →
      HasDerivWithinAt (u i) (-u i t) A t := fun {A} hA t ht hx => by
    obtain ⟨hkt, hc2⟩ := hkL t (hA ht)
    obtain ⟨hds, -⟩ := hb.hasCoordDeriv hL (p := L (k t)) hx i
    rw [hkt] at hds
    refine (hasDerivWithinAt_of_velocity (hds.mdifferentiableAt (by simp))
      ((hk t (hA ht)).mono hA)).congr_deriv ?_
    have h2 := hs.hasFieldDeriv hb hL (p := L (k t)) hx (hc2.trans (by linarith)) i
    rw [hkt] at h2
    refine (congrArg (σ * ·) h2).trans ?_
    rw [← mul_assoc, hi, neg_one_mul]
  have hmono : MonotoneOn (fun t => σ * g (k t)) (Iic 0) := by
    have hd : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt (fun t => σ * g (k t))
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (k t) (w (k t))) (Iic 0) t := fun t ht =>
      ((hasDerivWithinAt_of_velocity ((hs.contMDiff_height (k t)).mdifferentiableAt (by simp))
        (hk t ht)).const_mul σ).congr_deriv (by rw [← mul_assoc, hσ2, one_mul])
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      fun t ht => hs.mfderiv_nonneg (hkK t (interior_subset (s := Iic (0 : ℝ)) ht))
        (hki t (interior_subset (s := Iic (0 : ℝ)) ht))
  set W : Set M := S.tube ''
    {p | p.1 ∈ e.source ∩ e ⁻¹' {v | ∀ l, |v.1 l - (e z).1 l| < r}}
  have hW : IsOpen W := S.isDecomposingTube.2.1.isOpenMap _
    ((e.isOpen_inter_preimage (by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun l => isOpen_lt
        (((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_subtype_val).sub
          continuous_const).abs continuous_const)).preimage continuous_fst)
  have hWmem : ∀ t, k t ∈ W → (L (k t)).1 ∈ e.source ∧ ∀ l, |u l t| < r := by
    rintro t ⟨p, hp, hpe⟩
    simp only [u, ← hpe, (hL p).1]
    exact ⟨hp.1, hp.2⟩
  set Ax : Set S.Surface := e.symm ''
    {v | v.1 i - (e z).1 i = 0 ∧ |v.1 j - (e z).1 j| ≤ r}
  have hAxt : ∀ v : EuclideanHalfSpace 2,
      v.1 i - (e z).1 i = 0 → |v.1 j - (e z).1 j| ≤ r → v ∈ e.target := fun v h1 h2 =>
    hb.box_subset v fun l => by
      rcases hij l with rfl | rfl
      · rw [h1, abs_zero]; exact hb.pos.le
      · exact h2
  have hAxc : IsCompact Ax := by
    refine IsCompact.image_of_continuousOn ?_ (e.continuousOn_symm.mono fun v hv =>
      hAxt v hv.1 hv.2)
    have hcl : Topology.IsClosedEmbedding
        (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) := by
      simpa using (𝓡∂ 2).isClosedEmbedding
    refine (hcl.isCompact_preimage (isCompact_closedBall (e z).1 (2 * r))).of_isClosed_subset
      ?_ fun v hv => ?_
    · exact (isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        continuous_subtype_val).sub continuous_const) continuous_const).inter
        (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          continuous_subtype_val).sub continuous_const).abs continuous_const)
    · show v.1 ∈ Metric.closedBall (e z).1 (2 * r)
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sqrt_le_left (by linarith [hb.pos]), Fin.sum_univ_two]
      have hb' : ∀ l, |v.1 l - (e z).1 l| ≤ r := fun l => by
        rcases hij l with rfl | rfl
        · rw [hv.1, abs_zero]; exact hb.pos.le
        · exact hv.2
      have hsq : ∀ l, ‖(v.1 - (e z).1) l‖ ^ 2 ≤ r ^ 2 := fun l => by
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb' l) 2
      nlinarith [hsq 0, hsq 1, hb.pos]
  set A : Set M := S.tube '' (Ax ×ˢ Icc (-c) c)
  have hA : IsClosed A :=
    ((hAxc.prod isCompact_Icc).image S.isDecomposingTube.1.continuous).isClosed
  have hAmem : ∀ t, k t ∈ A → (L (k t)).1 ∈ e.source ∧ u i t = 0 ∧ |u j t| ≤ r := by
    rintro t ⟨p, ⟨⟨v, hv, hve⟩, -⟩, hpe⟩
    simp only [u, ← hpe, (hL p).1, ← hve, e.right_inv (hAxt v hv.1 hv.2)]
    exact ⟨e.map_target (hAxt v hv.1 hv.2), hv.1, hv.2⟩
  have hmemA : ∀ t ≤ 0, (L (k t)).1 ∈ e.source → u i t = 0 → |u j t| ≤ r → k t ∈ A :=
    fun t ht h1 h2 h3 => ⟨L (k t), ⟨⟨e (L (k t)).1, ⟨h2, h3⟩, e.left_inv h1⟩,
      abs_le.1 (hkL t ht).2⟩, (hkL t ht).1⟩
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((hlim.eventually (hW.mem_nhds
    ⟨(z, -(σ * c)), ⟨hb.mem_source, fun l => by simpa using hb.pos⟩, rfl⟩)).and
      (eventually_le_atBot 0))
  have hT0 : T ≤ 0 := (hT T le_rfl).2
  have hTA : k T ∈ A := by
    obtain ⟨h1, h2⟩ := hWmem T (hT T le_rfl).1
    refine hmemA T hT0 h1 ?_ (h2 j).le
    exact Slab.eq_zero_of_bounded_backward
      (fun t ht => hud (Iic_subset_Iic.2 hT0) t ht (hWmem t (hT t ht).1).1)
      fun t ht => ((hWmem t (hT t ht).1).2 i).le
  have hcl : IsClosed ((k ⁻¹' A) ∩ Icc T 0) := by
    rw [inter_comm]
    exact (hk.continuousOn.mono Icc_subset_Iic_self).preimage_isClosed_of_isClosed isClosed_Icc hA
  have hsub := hcl.Icc_subset_of_forall_exists_gt hTA fun t ht y hy => by
    obtain ⟨htA, htI⟩ := ht
    obtain ⟨hx, hi0, hjr⟩ := hAmem t htA
    have hjlt : |u j t| < r := lt_of_le_of_ne hjr fun he => by
      have h1 := hend _ hx he (sub_eq_zero.1 hi0)
      have h2 := hmono (show t ≤ 0 from htI.2.le) self_mem_Iic htI.2.le
      obtain ⟨hkt, hc2⟩ := hkL t htI.2.le
      have h3 : g (k t) = h (L (k t)).1 + Slab.profile c (L (k t)).2 := by
        conv_lhs => rw [← hkt]
        exact hb.height_add _ hx _ (hc2.trans (by linarith))
      have h4 := abs_le.1 (Slab.abs_profile_le hc hc2)
      simp only [h3] at h2
      rcases hσ with rfl | rfl <;> linarith
    have htW : k t ∈ W := ⟨L (k t), ⟨hx, fun l => by
      rcases hij l with rfl | rfl
      · show |u l t| < r
        rw [hi0, abs_zero]; exact hb.pos
      · exact hjlt⟩, (hkL t htI.2.le).1⟩
    obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.1
      ((hk.continuousOn t htI.2.le).preimage_mem_nhdsWithin (hW.mem_nhds htW))
    set t' := min (min y 0) (t + δ / 2)
    have ht't : t < t' := lt_min (lt_min hy htI.2) (by linarith)
    have ht'0 : t' ≤ 0 := (min_le_left _ _).trans (min_le_right _ _)
    have hin : ∀ s ∈ Icc t t', k s ∈ W := fun s hs' => hδW ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs'.1, hs'.2, min_le_right (min y 0) (t + δ / 2)],
      hs'.2.trans ht'0⟩
    refine ⟨t', ?_, ht't, (min_le_left _ _).trans (min_le_left _ _)⟩
    obtain ⟨h1, h2⟩ := hWmem t' (hin t' ⟨ht't.le, le_rfl⟩)
    refine hmemA t' ht'0 h1 ?_ (h2 j).le
    rw [Slab.eq_mul_exp (u := u i) (σ := -1) (convex_Icc t t') (fun s hs' => by
      simpa using hud (fun x hx' => hx'.2.trans ht'0) s hs' (hWmem s (hin s hs')).1)
      (left_mem_Icc.2 ht't.le) (right_mem_Icc.2 ht't.le), hi0, zero_mul]
  obtain ⟨h1, h2, h3⟩ := hAmem 0 (hsub ⟨hT0, le_rfl⟩)
  exact ⟨h1, sub_eq_zero.1 h2, h3⟩

/-- In the slab the traces of a gradient-like field that agrees with it there are transverse. -/
theorem IsSlab.transverse_traces (hs : S.IsSlab c g w V a h X U Z) (hγ : γ.IsBalanced) {d : ℕ}
    {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {al bu : Fin d → M}
    (hgl : IsGradientLike γ w' f al bu)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, w' q = w q) (i j : Fin d) (c₁ c₂ : ℝ → M)
    (h₁ : range c₁ ⊆ ascendingTrace w' f (al i))
    (h₂ : range c₂ ⊆ ascendingTrace (fun q => -w' q) (fun q => -f q) (bu j))
    (hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0) (hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c₂ 0)
    (he : c₁ 0 = c₂ 0) (hK : c₁ 0 ∈ S.tube '' {p | p.2 ∈ Icc (-c) c})
    (hv : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)) =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₂ 0 (1 : ℝ))) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₂ 0 (1 : ℝ)) = 0 := by
  have hc := hs.pos
  set K : Set M := S.tube '' {p | p.2 ∈ Icc (-c) c}
  have hKc : IsClosed K := isClosed_tube_image isClosed_Icc subset_rfl
  obtain ⟨p₀, -, -⟩ := id hK
  have : Nonempty S.Surface := ⟨p₀.1⟩
  obtain ⟨L, hL⟩ := S.exists_leftInverse_tube
  have hwz : w' (al i) = 0 ∧ w' (bu j) = 0 :=
    ⟨(hgl.2.2.2.1 _).2 (Or.inl (mem_range_self i)), (hgl.2.2.2.1 _).2 (Or.inr (mem_range_self j))⟩
  set s₁ := (1 + max |f (al i)| |f (bu j)|) / 2
  have hm1 : max |f (al i)| |f (bu j)| < 1 :=
    max_lt (hgl.abs_lt_one_of_zero hwz.1) (hgl.abs_lt_one_of_zero hwz.2)
  have hm0 : 0 ≤ max |f (al i)| |f (bu j)| := (abs_nonneg _).trans (le_max_left _ _)
  have hs₁a : |f (al i)| < s₁ := by
    have := le_max_left |f (al i)| |f (bu j)|
    show _ < (1 + max |f (al i)| |f (bu j)|) / 2
    linarith
  have hs₁b : |f (bu j)| < s₁ := by
    have := le_max_right |f (al i)| |f (bu j)|
    show _ < (1 + max |f (al i)| |f (bu j)|) / 2
    linarith
  have hs₁0 : 0 < s₁ := (abs_nonneg _).trans_lt hs₁a
  obtain ⟨v, Θ, hF, hvw, -⟩ := hgl.exists_heightFlow hγ.tori_eq_empty hs₁0.le
    (show s₁ < 1 by show (1 + max |f (al i)| |f (bu j)|) / 2 < 1; linarith)
    (fun q hq => hgl.abs_lt_one_of_zero hq)
  have hmon := fun q => hF.monotone_height q
  -- the two half orbits of a point of a trace
  have hlow : ∀ q ∈ ascendingTrace w' f (al i),
      q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧ Tendsto (fun t => Θ t q) atBot (𝓝 (al i)) ∧
      ∀ t ≤ 0, |f (Θ t q)| < s₁ := fun q hq => by
    rw [hF.ascendingTrace_eq hs₁0.le hvw (fun c t hc => hgl.mfderiv_nonneg_of_curve hc) hs₁a.le]
      at hq
    refine ⟨hq.1, hq.2.1, hq.2.2, fun t ht => abs_lt.2 ⟨?_, ?_⟩⟩
    · linarith [(hmon q).le_of_tendsto ((hF.contMDiff_height.continuous.tendsto _).comp hq.2.2) t,
        neg_abs_le (f (al i))]
    · have := hmon q ht
      simp only [hF.map_zero, hq.2.1] at this
      linarith
  have hhigh : ∀ q ∈ ascendingTrace (fun q => -w' q) (fun q => -f q) (bu j),
      q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧ Tendsto (fun t => Θ (-t) q) atBot (𝓝 (bu j)) ∧
      ∀ t, 0 ≤ t → |f (Θ t q)| < s₁ := fun q hq => by
    rw [hF.neg.ascendingTrace_eq hs₁0.le
      (fun r hr => by simp [hvw r (by simpa using hr)])
      (fun c t hc => hgl.mfderiv_nonneg_of_curve_neg hc) (by simpa using hs₁b.le)] at hq
    obtain ⟨hqi, hq0, hql⟩ := hq
    rw [neg_eq_zero] at hq0
    refine ⟨hqi, hq0, hql, fun t ht => abs_lt.2 ⟨?_, ?_⟩⟩
    · have := hmon q ht
      simp only [hF.map_zero, hq0] at this
      linarith
    · have := (hmon q).ge_of_tendsto ((hF.contMDiff_height.continuous.tendsto _).comp
        ((hql.comp tendsto_neg_atTop_atBot).congr fun t => by simp [comp_apply])) t
      linarith [le_abs_self (f (bu j))]
  have hband : ∀ q ∈ K, q ∈ (𝓡∂ 3).interior M → f q = 0 →
      (∀ t, |f (Θ t q)| < s₁ → Θ t q ∈ K) ∧
        IsMIntegralCurveOn (fun t => Θ t q) w {t | |f (Θ t q)| < s₁} := fun q hqK hqi hq0 => by
    set J : Set ℝ := {t | |f (Θ t q)| < s₁}
    have hJ : J = (fun t => f (Θ t q)) ⁻¹' Ioo (-s₁) s₁ := by
      ext t
      show |f (Θ t q)| < s₁ ↔ -s₁ < f (Θ t q) ∧ f (Θ t q) < s₁
      exact _root_.abs_lt
    have hJc : IsPreconnected J := hJ ▸ (ordConnected_Ioo.preimage_mono (hmon q)).isPreconnected
    have hk : IsMIntegralCurveOn (fun t => Θ t q) w' J := fun t ht =>
      hvw _ (le_of_lt ht) ▸ (hF.isMIntegralCurve q t).hasMFDerivWithinAt
    have hin := hs.invariant hgl.1 heq (fun _ => (1 : ℝ)) contMDiff_const (fun t => Θ t q) J hJc
      (by simpa using hk) 0 (by simpa [J, hF.map_zero, hq0] using hs₁0) _ (Or.inl rfl)
      (by rwa [hF.map_zero])
    exact ⟨hin, fun t ht => heq _ (hin t ht) ▸ hk t ht⟩
  -- the crossing point
  set q := c₁ 0
  obtain ⟨hqi, hq0, hqa, hqb⟩ := hlow q (h₁ (mem_range_self 0))
  obtain ⟨-, -, hqu, hqt⟩ := hhigh q (he ▸ h₂ (mem_range_self 0))
  obtain ⟨hqK, hqw⟩ := hband q hK hqi hq0
  have hall : ∀ t, |f (Θ t q)| < s₁ := fun t => (le_total t 0).elim (hqb t) (hqt t)
  replace hqw : IsMIntegralCurveOn (fun t => Θ t q) w univ := hqw.mono fun t _ => hall t
  replace hqK : ∀ t, Θ t q ∈ K := fun t => hqK t (hall t)
  have hki : ∀ t, Θ t q ∈ (𝓡∂ 3).interior M := fun t => (hF.mem_interior_iff t q).2 hqi
  have hqu' : Tendsto (fun t => Θ t q) atTop (𝓝 (bu j)) :=
    (hqu.comp tendsto_neg_atTop_atBot).congr fun t => by simp [comp_apply]
  have haK : al i ∈ K := hKc.mem_of_tendsto hqa (Eventually.of_forall hqK)
  have hbK : bu j ∈ K := hKc.mem_of_tendsto hqu' (Eventually.of_forall hqK)
  have hgd : ∀ t, HasDerivAt (fun t => g (Θ t q))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (Θ t q) (w (Θ t q))) t := fun t =>
    hasDerivWithinAt_univ.1 (hasDerivWithinAt_of_isMIntegralCurveOn
      ((hs.contMDiff_height _).mdifferentiableAt (by simp)) hqw (mem_univ t))
  have hgm : Monotone fun t => g (Θ t q) :=
    monotone_of_hasDerivAt_nonneg hgd fun t => hs.mfderiv_nonneg (hqK t) (hki t)
  have hga : ∀ t, g (al i) ≤ g (Θ t q) :=
    hgm.le_of_tendsto ((hs.contMDiff_height.continuous.tendsto _).comp hqa)
  have hgb : ∀ t, g (Θ t q) ≤ g (bu j) :=
    hgm.ge_of_tendsto ((hs.contMDiff_height.continuous.tendsto _).comp hqu')
  have hwq : w' q ≠ 0 := fun h0 => by
    rcases (hgl.2.2.2.1 q).1 h0 with ⟨l, hl⟩ | ⟨l, hl⟩
    · linarith [(hgl.2.2.2.2.1 l).2, hl ▸ hq0]
    · linarith [(hgl.2.2.2.2.2.1 l).2, hl ▸ hq0]
  have hqU : ∀ p ∈ K, p ∈ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact hs.slab_subset p ((abs_le.2 hp).trans_lt (by linarith))
  have hlt : g (al i) < g (bu j) := lt_of_not_ge fun hle => by
    have hconst : (fun t => g (Θ t q)) = fun _ => g (al i) :=
      funext fun t => le_antisymm ((hgb t).trans hle) (hga t)
    have h0 := hgd 0
    rw [hconst, hF.map_zero] at h0
    have hedge : q ∉ γ.edges := by
      rintro ⟨l, x, hl | hl⟩ <;> rw [← ModelWithCorners.compl_boundary] at hqi <;>
        exact hqi (hl ▸ γ.collar_subset l (mem_range_self _))
    have h1 := hs.increases q (hqU q hK) hedge (heq q hK ▸ hwq)
    rw [(hasDerivAt_const (0 : ℝ) (g (al i))).unique h0] at h1
    exact lt_irrefl _ h1
  have hzero : ∀ p ∈ K, w' p = 0 → ∃ z ∈ Z, S.tube (z, -c) = p ∧ g p = -(2 * c / 3) ∨
      S.tube (z, c) = p ∧ g p = 2 * c / 3 := fun p hp h0 => by
    obtain ⟨z, hz, s, hsc, rfl⟩ := (hs.zero_iff p (hqU p hp)).1 (heq p hp ▸ h0)
    obtain ⟨-, hlo, -, hhi⟩ := hs.standardZero hz
    refine ⟨z, hz, ?_⟩
    rcases (abs_eq hc.le).1 hsc with rfl | rfl
    · exact Or.inr ⟨rfl, hhi⟩
    · exact Or.inl ⟨rfl, hlo⟩
  obtain ⟨za, hza, hA⟩ := hzero _ haK hwz.1
  obtain ⟨zb, hzb, hB⟩ := hzero _ hbK hwz.2
  obtain ⟨hza', hga'⟩ : S.tube (za, -c) = al i ∧ g (al i) = -(2 * c / 3) := by
    rcases hA with hA | hA
    · exact hA
    · rcases hB with hB | hB <;> linarith [hA.2, hB.2]
  obtain ⟨hzb', hgb'⟩ : S.tube (zb, c) = bu j ∧ g (bu j) = 2 * c / 3 := by
    rcases hB with hB | hB
    · linarith [hB.2]
    · exact hB
  obtain ⟨e, r, hb⟩ := hs.exists_box za hza
  -- the orbit of the crossing point is straight
  have hax : ∀ T, (L (Θ T q)).1 ∈ e.source ∧ (e (L (Θ T q)).1).1 0 = (e za).1 0 ∧
      |(e (L (Θ T q)).1).1 1 - (e za).1 1| ≤ r := fun T => by
    have hk : IsMIntegralCurveOn (fun t => Θ (t + T) q) (fun q => (1 : ℝ) • w q) (Iic 0) := by
      simpa [comp_def] using ((hqw.comp_add T).mono (fun t _ => mem_univ (t + T)) :
        IsMIntegralCurveOn ((fun t => Θ t q) ∘ fun t => t + T) w (Iic 0))
    simpa using hs.mem_axis hb hL (Or.inl rfl) (i := 0) (j := 1) (fun l => by omega) (by simp)
      (fun x hx h1 h2 => by simpa using hb.unstable_high x hx h1 h2) hk (fun t _ => hqK _)
      (fun t _ => hki _)
      (by simpa [hza', comp_def] using hqa.comp (tendsto_atBot_add_const_right _ T tendsto_id))
      (by simp only [zero_add, one_mul]; linarith [hgb T])
  have hkL : ∀ t, S.tube (L (Θ t q)) = Θ t q ∧ |(L (Θ t q)).2| ≤ c := fun t => by
    obtain ⟨p, hp, hpe⟩ := hqK t
    rw [← hpe, (hL p).1]
    exact ⟨rfl, abs_le.2 hp⟩
  have hu1 : ∀ T, (e (L (Θ T q)).1).1 1 = (e za).1 1 := fun T => by
    refine sub_eq_zero.1 ?_
    have h1 := Slab.eq_zero_of_bounded_forward
      (u := fun t => (e (L (Θ (t + T) q)).1).1 1 - (e za).1 1) (fun t ht => by
        obtain ⟨hkt, hc2⟩ := hkL (t + T)
        obtain ⟨hds, -⟩ := hb.hasCoordDeriv hL (p := L (Θ (t + T) q)) (hax _).1 1
        rw [hkt] at hds
        have h2 := hs.hasFieldDeriv hb hL (p := L (Θ (t + T) q)) (hax _).1
          (hc2.trans (by linarith)) 1
        rw [hkt] at h2
        refine ((hasDerivWithinAt_univ.1 (hasDerivWithinAt_of_isMIntegralCurveOn
          (hds.mdifferentiableAt (by simp)) hqw (mem_univ (t + T)))).comp_add_const t T
          ).hasDerivWithinAt.congr_deriv (h2.trans ?_)
        simp)
      fun t _ => (hax _).2.2
    simpa using h1
  have hz : ∀ t, (L (Θ t q)).1 = za := fun t =>
    e.injOn (hax t).1 hb.mem_source (Subtype.ext (PiLp.ext fun l => by
      fin_cases l
      · exact (hax t).2.1
      · exact hu1 t))
  obtain rfl : za = zb := by
    have : T2Space S.Surface :=
      (S.isDecomposingTube.2.1.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).t2Space
    have h1 : Tendsto (fun t => (L (Θ t q)).1) atTop (𝓝 zb) := by
      have h2 : ContinuousAt (fun p => (L p).1) (bu j) := hzb' ▸ (hL _).2.1.continuousAt.fst
      simpa [comp_def, ← hzb', (hL _).1] using h2.tendsto.comp hqu'
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hz t).symm) h1
  have hq0' : L q = (za, (L q).2) := Prod.ext (by simpa [hF.map_zero] using hz 0) rfl
  obtain ⟨hqL, hqc⟩ : S.tube (L q) = q ∧ |(L q).2| ≤ c := by simpa [hF.map_zero] using hkL 0
  have hqs : |(L q).2| < c := lt_of_le_of_ne hqc fun h0 => (heq q hK ▸ hwq)
    ((hs.zero_iff q (hqU q hK)).2 ⟨za, hza, _, h0, by rw [← hq0', hqL]⟩)
  -- near it the traces lie over the axes
  have hgq : |g q| < 3 * c := by
    have h1 := hga 0
    have h2 := hgb 0
    rw [hF.map_zero] at h1 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hN : S.tube '' {p | |p.2| < c} ∩ {p | |g p| < 3 * c} ∈ 𝓝 q :=
    inter_mem ((S.isDecomposingTube.2.1.isOpenMap _ (isOpen_lt (continuous_abs.comp continuous_snd)
      continuous_const)).mem_nhds ⟨L q, hqs, hqL⟩)
      ((isOpen_lt hs.contMDiff_height.continuous.abs continuous_const).mem_nhds hgq)
  have hzero₁ : ∀ᶠ τ in 𝓝 (0 : ℝ),
      (e (L (c₁ τ)).1).1 0 - (e za).1 0 = 0 := by
    filter_upwards [hd₁.continuousAt.preimage_mem_nhds hN] with τ ⟨⟨p, hp, hpe⟩, hg'⟩
    obtain ⟨hi, hf0, hlim, hb'⟩ := hlow _ (h₁ (mem_range_self τ))
    obtain ⟨h1, h2⟩ := hband _ ⟨p, abs_le.1 (le_of_lt hp), hpe⟩ hi hf0
    have hk : IsMIntegralCurveOn (fun t => Θ t (c₁ τ)) (fun q => (1 : ℝ) • w q) (Iic 0) := by
      simpa using (h2.mono fun t ht => hb' t ht :
        IsMIntegralCurveOn (fun t => Θ t (c₁ τ)) w (Iic 0))
    have h3 := hs.mem_axis hb hL (Or.inl rfl) (i := 0) (j := 1) (fun l => by omega) (by simp)
      (fun x hx h1 h2 => by simpa using hb.unstable_high x hx h1 h2) hk
      (fun t ht => h1 t (hb' t ht)) (fun t _ => (hF.mem_interior_iff t _).2 hi)
      (by simpa [hza'] using hlim)
      (by
        simp only [hF.map_zero, one_mul]
        exact (_root_.abs_lt.1 (show |g (c₁ τ)| < 3 * c from hg')).2)
    rw [hF.map_zero] at h3
    exact sub_eq_zero.2 h3.2.1
  have hzero₂ : ∀ᶠ τ in 𝓝 (0 : ℝ),
      (e (L (c₂ τ)).1).1 1 - (e za).1 1 = 0 := by
    filter_upwards [hd₂.continuousAt.preimage_mem_nhds (he ▸ hN)] with τ ⟨⟨p, hp, hpe⟩, hg'⟩
    obtain ⟨hi, hf0, hlim, hb'⟩ := hhigh _ (h₂ (mem_range_self τ))
    obtain ⟨h1, h2⟩ := hband _ ⟨p, abs_le.1 (le_of_lt hp), hpe⟩ hi hf0
    have hk : IsMIntegralCurveOn (fun t => Θ (-t) (c₂ τ)) (fun q => (-1 : ℝ) • w q) (Iic 0) := by
      have h4 := (h2.mono (fun t ht => hb' t ht) :
        IsMIntegralCurveOn (fun t => Θ t (c₂ τ)) w (Ici 0)).comp_mul (-1)
      simpa [comp_def, Pi.smul_def, Pi.neg_def, Set.Iic_def] using h4
    have h3 := hs.mem_axis hb hL (Or.inr rfl) (i := 1) (j := 0) (fun l => by omega) (by simp)
      (fun x hx h1 h2 => by have := hb.stable_low x hx h1 h2; linarith) hk
      (fun t ht => h1 _ (hb' _ (neg_nonneg.2 ht))) (fun t _ => (hF.mem_interior_iff _ _).2 hi)
      (by simpa [hzb'] using hlim)
      (by
        simp only [neg_zero, hF.map_zero]
        linarith [(_root_.abs_lt.1 (show |g (c₂ τ)| < 3 * c from hg')).1])
    rw [neg_zero, hF.map_zero] at h3
    exact sub_eq_zero.2 h3.2.1
  -- the common velocity
  set p := L q
  have hp1 : p.1 = za := congrArg Prod.fst hq0'
  have hpe : p.1 ∈ e.source := hp1 ▸ hb.mem_source
  set vel : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)
  obtain ⟨b, hbv⟩ := (S.isDecomposingTube.2.2.1 p).2
    (show TangentSpace (𝓡∂ 3) (S.tube p) from vel)
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) p.1
  have hcoord : ∀ (c : ℝ → M) (l : Fin 2), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 → c 0 = q →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) = vel →
      (∀ᶠ τ in 𝓝 (0 : ℝ), (e (L (c τ)).1).1 l - (e za).1 l = 0) →
      D (show EuclideanSpace ℝ (Fin 2) × ℝ from b).1 l = 0 := by
    intro c l hcd hc0 hcv hev
    obtain ⟨hds, hdb⟩ := hb.hasCoordDeriv hL hpe l
    have hcp : c 0 = S.tube p := hc0.trans hqL.symm
    rw [← hcp] at hds
    have hcomp := mfderiv_comp_apply (g := fun r => (e (L r).1).1 l - (e za).1 l) (0 : ℝ)
      (hds.mdifferentiableAt (by simp)) hcd (1 : ℝ)
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (fun r => (e (L r).1).1 l - (e za).1 l) ∘ c)
      (f := fun _ => (0 : ℝ)) hev, mfderiv_const] at hcomp
    refine (hdb b).symm.trans (Eq.trans ?_ hcomp.symm)
    rw [hcp]
    exact congrArg _ (hbv.trans hcv.symm)
  have hD0 : D (show EuclideanSpace ℝ (Fin 2) × ℝ from b).1 = 0 := PiLp.ext fun l => by
    fin_cases l
    · exact hcoord c₁ 0 hd₁ rfl rfl hzero₁
    · exact hcoord c₂ 1 hd₂ he.symm hv.symm hzero₂
  have hDinj : Injective D := hb.injective_mfderiv hpe
  have hb1 : (show EuclideanSpace ℝ (Fin 2) × ℝ from b).1 = 0 :=
    hDinj (hD0.trans (map_zero D).symm)
  have hX : (show EuclideanSpace ℝ (Fin 2) from X p.1) = 0 := by
    refine hDinj (Eq.trans ?_ (map_zero D).symm)
    refine (hb.linear p.1 hpe).trans (PiLp.ext fun l => ?_)
    simp [hp1]
  have hsp : Slab.speed c p.2 ≠ 0 := by
    refine div_ne_zero (ne_of_gt ?_) (by positivity)
    nlinarith [sq_abs p.2, abs_nonneg p.2, hqs]
  set σ := (show EuclideanSpace ℝ (Fin 2) × ℝ from b).2 / Slab.speed c p.2
  have hbV : (show EuclideanSpace ℝ (Fin 2) × ℝ from b) =
      σ • (show EuclideanSpace ℝ (Fin 2) × ℝ from V p) := by
    rw [show (show EuclideanSpace ℝ (Fin 2) × ℝ from V p) = (X p.1, Slab.speed c p.2) from
      hb.field_eq p.1 hpe p.2 (hqc.trans (by linarith))]
    refine Prod.ext ?_ ?_
    · rw [hb1]
      exact ((congrArg (σ • ·) hX).trans (smul_zero σ)).symm
    · exact (div_mul_cancel₀ _ hsp).symm
  have hvw' : vel = σ • (show EuclideanSpace ℝ (Fin 3) from w' q) := by
    rw [← hbv, heq q hK]
    refine (congrArg (fun x : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (show EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p) x) hbV).trans ?_
    rw [map_smul]
    refine congrArg (σ • ·) ((hs.field_eq p (hqc.trans (by linarith))).trans ?_)
    exact congrArg (fun q => (show EuclideanSpace ℝ (Fin 3) from w q)) hqL
  set F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q
  have hf0 : F vel = 0 := by
    have h1 := mfderiv_comp_apply (g := f) (0 : ℝ) (hgl.2.1.mdifferentiable (by simp) q) hd₁
      (1 : ℝ)
    rw [show f ∘ c₁ = fun _ => (0 : ℝ) from funext fun τ => (h₁ (mem_range_self τ)).2.1,
      mfderiv_const] at h1
    exact h1.symm
  have hpos : 0 < F (show EuclideanSpace ℝ (Fin 3) from w' q) :=
    hgl.mfderiv_pos hwq (by rw [hq0]; norm_num)
  rw [← hv]
  show vel = 0
  rw [hvw', map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hpos.ne'] at hf0
  rw [hvw', hf0, zero_smul]


end DecomposingSurface

end Sutured
