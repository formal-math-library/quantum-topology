/-
The corners of a function on the regions of the diagram, seen in the charts of the side flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Orbits
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SelfIndexing

/-!
# Corners of a completed side flow

In a chart of the side flow at a connecting orbit the orbits are vertical and the two discs are
the coordinate planes, so the point below is a function of the first two coordinates which carries
the planes to the two axes of a straightened crossing of the diagram.  Both are positive, so the
quarters keep or reverse both signs, and the corner of a function on the regions, read in the chart,
is its alternating sum at the crossing.

## Main results

* `Canon.Sutured.exists_signs_of_section`: the signs of the two coordinates.
* `Canon.Sutured.FilledFlow.Reading.exists_corner`: the corner at a connecting orbit.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Axes

variable {U : E3 → ℂ} {Φ : ℂ → E3} {C : ℂ →L[ℝ] E3} {δ : ℝ} {L : ℂ →L[ℝ] ℝ} {l : Fin 3}

/-- A curve that is carried into an axis runs in the plane over it. -/
theorem apply_eq_zero_of_axis (hδ : 0 < δ)
    (hzero : ∀ y ∈ ball (0 : E3) δ, L (U y) = 0 ↔ y l = 0) (hΦ0 : Φ 0 = 0)
    (hid : ∀ᶠ w in 𝓝 (0 : ℂ), U (Φ w) = w) (hC : HasFDerivAt Φ C 0) {u : ℂ} (hu : L u = 0) :
    C u l = 0 := by
  have hg : HasDerivAt (fun t : ℝ => Φ (t • u) l) (C u l) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt).comp_hasDerivAt 0
      (hC.comp_hasDerivAt_of_eq 0 h1 (by simp))
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (by simp)
  have hev : (fun t : ℝ => Φ (t • u) l) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually hid,
      ((hC.continuousAt.tendsto.comp ht).eventually
        (by rw [hΦ0]; exact isOpen_ball.mem_nhds (mem_ball_self hδ)))] with t h1 h2
    refine (hzero _ h2).1 ?_
    simp only [comp_apply]
    rw [h1, map_smul, hu, smul_zero]
  exact hg.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-- On either side of a plane that is carried to an axis the sign across the axis is that of the
coordinate times that of the derivative of a section. -/
theorem mul_pos_of_axis (hδ : 0 < δ) (hU : ContinuousOn U (ball 0 δ))
    (hzero : ∀ y ∈ ball (0 : E3) δ, L (U y) = 0 ↔ y l = 0) (hΦ0 : Φ 0 = 0)
    (hid : ∀ᶠ w in 𝓝 (0 : ℂ), U (Φ w) = w) (hC : HasFDerivAt Φ C 0) {v : ℂ} (hv : L v = 1)
    (ha : C v l ≠ 0) {y : E3} (hy : y ∈ ball (0 : E3) δ) (hyl : y l ≠ 0) :
    0 < C v l * y l * L (U y) := by
  set a := C v l
  have hg : HasDerivAt (fun t : ℝ => Φ (t • v) l) a 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt).comp_hasDerivAt 0
      (hC.comp_hasDerivAt_of_eq 0 h1 (by simp))
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (by simp)
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < a * (t⁻¹ * Φ (t • v) l) := by
    filter_upwards [((tendsto_const_nhds (x := a)).mul hg.tendsto_slope_zero).eventually
      (eventually_gt_nhds (mul_self_pos.2 ha))] with t h
    simpa [hΦ0] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (((eventually_nhdsWithin_iff.1 hslope).and (ht.eventually hid)).and
      ((hC.continuousAt.tendsto.comp ht).eventually
        (by rw [hΦ0]; exact isOpen_ball.mem_nhds (mem_ball_self hδ))))
  have hb : a * y l ≠ 0 := mul_ne_zero ha hyl
  obtain ⟨σ, hσ1, hσ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * (a * y l) := by
    rcases hb.lt_or_gt with hlt | hgt
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  set t : ℝ := σ * (ε / 2) with htdef
  have htε : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, htdef, abs_mul, hσ1, one_mul, abs_of_pos (half_pos hε)]
    linarith
  have hty : 0 < t * (a * y l) := by
    rw [htdef, mul_right_comm]
    exact mul_pos hσ (half_pos hε)
  have ht0 : t ≠ 0 := fun h => by simp [h] at hty
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball htε
  set w := Φ (t • v)
  have hsign : 0 < a * (t⁻¹ * w l) := h1 ht0
  have haw : 0 < t * (a * w l) := by
    have := mul_pos hsign (mul_self_pos.2 ht0)
    rwa [show a * (t⁻¹ * w l) * (t * t) = t * (a * w l) by field_simp] at this
  have hLw : L (U w) = t := by rw [h2, map_smul, hv, smul_eq_mul, mul_one]
  have hyw : 0 < y l * w l := by
    have := mul_pos hty haw
    rw [show t * (a * y l) * (t * (a * w l)) = (t * a) ^ 2 * (y l * w l) by ring] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  set H : Set E3 := ball 0 δ ∩ {x | 0 < y l * x l}
  have hH : IsPreconnected H := ((convex_ball (0 : E3) δ).inter (convex_halfSpace_gt
    ((y l • (EuclideanSpace.proj (𝕜 := ℝ) l : E3 →L[ℝ] ℝ)).toLinearMap.isLinear) 0)).isPreconnected
  have hyH : y ∈ H := ⟨hy, mul_self_pos.2 hyl⟩
  have hwH : w ∈ H := ⟨h3, hyw⟩
  have hne : ∀ x ∈ H, L (U x) ≠ 0 := fun x hx h0 => by
    have := hx.2
    simp [(hzero x hx.1).1 h0] at this
  have hsame : 0 < t * L (U y) := by
    by_contra hle
    have hLy := hne y hyH
    have hlt : t * L (U y) < 0 := lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero ht0 hLy)
    have hc := L.continuous.comp_continuousOn (hU.mono (inter_subset_left : H ⊆ _))
    rcases ht0.lt_or_gt with hn | hp
    · obtain ⟨x, hx, hx0⟩ := hH.intermediate_value hwH hyH hc
        (show (0 : ℝ) ∈ Icc (L (U w)) (L (U y)) from
          ⟨hLw.le.trans hn.le, by nlinarith⟩)
      exact hne x hx hx0
    · obtain ⟨x, hx, hx0⟩ := hH.intermediate_value hyH hwH hc
        (show (0 : ℝ) ∈ Icc (L (U y)) (L (U w)) from
          ⟨by nlinarith, hp.le.trans hLw.ge⟩)
      exact hne x hx hx0
  have := mul_pos hty hsame
  rw [show t * (a * y l) * (t * L (U y)) = t ^ 2 * (a * y l * L (U y)) by ring] at this
  exact pos_of_mul_pos_right this (sq_nonneg _)

/-- A map that carries the first two coordinate planes to the axes and has a section with a
positive Jacobian keeps or reverses both signs. -/
theorem exists_signs_of_section (hδ : 0 < δ) (hU : ContinuousOn U (ball 0 δ))
    (hre : ∀ y ∈ ball (0 : E3) δ, (U y).re = 0 ↔ y 0 = 0)
    (him : ∀ y ∈ ball (0 : E3) δ, (U y).im = 0 ↔ y 1 = 0) (hΦ0 : Φ 0 = 0)
    (hid : ∀ᶠ w in 𝓝 (0 : ℂ), U (Φ w) = w) (hC : HasFDerivAt Φ C 0)
    (hpos : 0 < C 1 0 * C Complex.I 1 - C 1 1 * C Complex.I 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y ∈ ball (0 : E3) δ, y 0 ≠ 0 → y 1 ≠ 0 →
      0 < σ * y 0 * (U y).re ∧ 0 < σ * y 1 * (U y).im := by
  rw [apply_eq_zero_of_axis (L := Complex.imCLM) hδ him hΦ0 hid hC (u := 1) (by simp),
    apply_eq_zero_of_axis (L := Complex.reCLM) hδ hre hΦ0 hid hC (u := Complex.I) (by simp),
    mul_zero, sub_zero] at hpos
  obtain ⟨σ, hσ, h0, h1⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * C 1 0 ∧ 0 < σ * C Complex.I 1 := by
    rcases mul_pos_iff.1 hpos with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨1, .inl rfl, by simpa using a, by simpa using b⟩
    · exact ⟨-1, .inr rfl, by simpa using a, by simpa using b⟩
  refine ⟨σ, hσ, fun y hy hy0 hy1 => ⟨?_, ?_⟩⟩
  · have h := mul_pos_of_axis (L := Complex.reCLM) hδ hU hre hΦ0 hid hC (v := 1) (by simp)
      (fun e => by simp [e] at h0) hy hy0
    rw [Complex.reCLM_apply] at h
    have := mul_pos h0 h
    rw [show σ * C 1 0 * (C 1 0 * y 0 * (U y).re) = C 1 0 ^ 2 * (σ * y 0 * (U y).re) by ring]
      at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  · have h := mul_pos_of_axis (L := Complex.imCLM) hδ hU him hΦ0 hid hC (v := Complex.I) (by simp)
      (fun e => by simp [e] at h1) hy hy1
    rw [Complex.imCLM_apply] at h
    have := mul_pos h1 h
    rw [show σ * C Complex.I 1 * (C Complex.I 1 * y 1 * (U y).im) =
      C Complex.I 1 ^ 2 * (σ * y 1 * (U y).im) by ring] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)

end Axes

namespace FilledFlow.Reading

open FloerAnalysis

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)

/-- The images of `1` and `I` on the surface, followed by the direction of the line. -/
def frameVectors (P : D.Surface) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![(differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot P (1 : ℂ), 0),
    (differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot P Complex.I, 0), (0, 1)] k

/-- The collar over the diagram at one time has the differential of the collar on the surface. -/
theorem hasMFDerivAt_collar_foot (P : D.Surface) (τ : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (R.foot q, τ)) P
      ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (R.foot P, τ)).comp
        ((differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot P).prod 0)) :=
  ((G.middle.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt).comp P
    (((R.foot.contMDiff.mdifferentiable (by simp)) P).hasMFDerivAt.prodMk
      (hasMFDerivAt_const τ P))

/-- At every time of the collar the frame of the diagram followed by the field is positive. -/
theorem isPositiveFrame_frameVectors (P : D.Surface) (τ : ℝ) :
    IsPositiveFrame (M.orientation.orient (G.middle.collar (R.foot P, τ)))
      fun i : Fin (finrank ℝ E3) => differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar
        (R.foot P, τ) (R.frameVectors P (Fin.cast finrank_euclideanSpace_fin i)) := by
  obtain ⟨h0, key0⟩ := G.middle.preservesOrientation (R.foot P, 0)
  obtain ⟨hτ, keyτ⟩ := G.middle.preservesOrientation (R.foot P, τ)
  set v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun i => R.frameVectors P (Fin.cast (h0.symm.trans finrank_euclideanSpace_fin) i)
  refine (keyτ v).1 ((key0 v).2 ?_)
  obtain ⟨b, hb, ho⟩ := R.frame P
  have hpos : IsPositiveFrame (M.orientation.orient (G.middle.collar (R.foot P, 0)))
      (b : Fin (finrank ℝ E3) → E3) :=
    (isPositiveFrame_basis_iff _ _).2 ho.symm
  refine (congrArg (IsPositiveFrame _) (funext fun i => ?_)).mpr hpos
  rw [hb i]
  change differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (R.foot P, 0)
      (R.frameVectors P (Fin.cast finrank_euclideanSpace_fin i)) = _
  have hd := (R.hasMFDerivAt_collar_foot P 0).mfderiv
  generalize Fin.cast finrank_euclideanSpace_fin i = k
  fin_cases k
  · exact (DFunLike.congr_fun hd (1 : ℂ)).symm
  · exact (DFunLike.congr_fun hd Complex.I).symm
  · exact G.middle.differential_collar_vertical (R.foot P, 0)

variable {p : M.carrier} {e : OpenPartialHomeomorph M.carrier E3} {Ψ : OpenPartialHomeomorph
  D.Surface ℂ}

/-- The collar over a straightening of the diagram, read in a chart, is differentiable. -/
theorem hasFDerivAt_section (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    (hpe : p ∈ e.source) (hp : p ∈ range G.middle.collar)
    (hΨ : IsStraightening 1 (R.back p) Ψ) :
    HasFDerivAt (fun w => e (G.middle.collar (R.foot (Ψ.symm w), (G.middle.coords p).2)))
      (((differential (𝓡 3) (𝓡 3) e p).comp
        ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar
          (R.foot (R.back p), (G.middle.coords p).2)).comp
        ((differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot (R.back p)).prod 0))).comp
          (fderiv ℝ (chartAt ℂ (R.back p) ∘ Ψ.symm) 0)) 0 := by
  have hs0 : Ψ.symm 0 = R.back p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have h0 : (0 : ℂ) ∈ Ψ.target := by rw [hΨ.target_eq]; exact mem_ball_self one_pos
  have hS : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm 0
      (fderiv ℝ (chartAt ℂ (R.back p) ∘ Ψ.symm) 0) := by
    refine ⟨Ψ.continuousAt_symm h0, ?_⟩
    have hd : HasFDerivAt (chartAt ℂ (R.back p) ∘ Ψ.symm)
        (fderiv ℝ (chartAt ℂ (R.back p) ∘ Ψ.symm) 0) 0 :=
      ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
    simp only [writtenInExtChartAt, hs0, mfld_simps]
    exact hd.hasFDerivWithinAt
  have hE : HasMFDerivAt (𝓡 3) (𝓡 3) e
      (G.middle.collar (R.foot (Ψ.symm 0), (G.middle.coords p).2))
      (differential (𝓡 3) (𝓡 3) e p) := by
    rw [hs0, R.collar_back hp]
    exact (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hpe)
      ).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3)
      (fun q => G.middle.collar (R.foot q, (G.middle.coords p).2)) (Ψ.symm 0)
      ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar
          (R.foot (R.back p), (G.middle.coords p).2)).comp
        ((differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot (R.back p)).prod 0)) := by
    rw [hs0]
    exact R.hasMFDerivAt_collar_foot _ _
  exact hasMFDerivAt_iff_hasFDerivAt.1 ((hE.comp (Ψ.symm 0) h1).comp (0 : ℂ) hS)

/-- In a positive chart in which the field is vertical the frame of the diagram has a positive
Jacobian in the first two coordinates. -/
theorem jacobian_frame_pos (hp : p ∈ range G.middle.collar)
    (hfield : mfderiv (𝓡 3) (𝓡 3) e p (G.flow.field p) = EuclideanSpace.single 2 (1 : ℝ))
    (hb : ∃ b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) p),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      b.orientation = M.orientation.orient p) :
    let W := fun v : ℂ => differential (𝓡 3) (𝓡 3) e p
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar
        (R.foot (R.back p), (G.middle.coords p).2)
        (differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot (R.back p) v, (0 : ℝ)))
    0 < W 1 0 * W Complex.I 1 - W 1 1 * W Complex.I 0 := by
  intro W
  have hcp := R.collar_back hp
  obtain ⟨b', hbe', hbo'⟩ := hb
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := b'
  have hbe : ∀ k, differential (𝓡 3) (𝓡 3) e p (b k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := hbe'
  have hbo : b.orientation = M.orientation.orient p := hbo'
  set b3 : Basis (Fin 3) ℝ E3 := b.reindex (finCongr finrank_euclideanSpace_fin)
  have hrepr : ∀ (x : E3) (l : Fin 3),
      b3.repr x l = differential (𝓡 3) (𝓡 3) e p x l := by
    intro x l
    have : b3.coord l = ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
        (differential (𝓡 3) (𝓡 3) e p)).toLinearMap := by
      refine b3.ext fun k => ?_
      have hk : differential (𝓡 3) (𝓡 3) e p (b3 k) = EuclideanSpace.single k (1 : ℝ) := by
        have := hbe ((finCongr finrank_euclideanSpace_fin).symm k)
        rw [Basis.reindex_apply]
        simpa using this
      simp [hk, Finsupp.single_apply, eq_comm]
    exact DFunLike.congr_fun this x
  have hpos := R.isPositiveFrame_frameVectors (R.back p) (G.middle.coords p).2
  rw [hcp, ← hbo] at hpos
  replace hpos := (Basis.isPositiveFrame_orientation b).1 hpos
  set V : Fin 3 → E3 := fun k => differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar
    (R.foot (R.back p), (G.middle.coords p).2) (R.frameVectors (R.back p) k)
  have hdet : 0 < b3.det V := by
    rw [Basis.det_reindex]
    exact hpos
  have h2 : differential (𝓡 3) (𝓡 3) e p (V 2) = EuclideanSpace.single 2 (1 : ℝ) := by
    have : V 2 = G.flow.field p :=
      (G.middle.differential_collar_vertical _).trans (congrArg G.flow.field hcp)
    rw [this]
    exact hfield
  have h01 : differential (𝓡 3) (𝓡 3) e p (V 0) = W 1 ∧
      differential (𝓡 3) (𝓡 3) e p (V 1) = W Complex.I := ⟨rfl, rfl⟩
  rw [Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Basis.toMatrix_apply, hrepr, h2, h01] at hdet
  simp at hdet ⊢
  linarith

/-- **The point below has a section with a positive Jacobian**, in a positive chart at a point off
both graphs in which the field is vertical, followed by a straightening at the point below. -/
theorem exists_jacobian (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) (hpe : p ∈ e.source)
    (hp : p ∈ range G.middle.collar)
    (hfield : mfderiv (𝓡 3) (𝓡 3) e p (G.flow.field p) = EuclideanSpace.single 2 (1 : ℝ))
    (hb : ∃ b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) p),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      b.orientation = M.orientation.orient p)
    (hΨ : IsStraightening 1 (R.back p) Ψ) :
    ∃ C : ℂ →L[ℝ] E3, HasFDerivAt
      (fun w => e (G.middle.collar (R.foot (Ψ.symm w), (G.middle.coords p).2))) C 0 ∧
      0 < C 1 0 * C Complex.I 1 - C 1 1 * C Complex.I 0 := by
  refine ⟨_, R.hasFDerivAt_section he hpe hp hΨ, ?_⟩
  set W : ℂ →L[ℝ] E3 := (differential (𝓡 3) (𝓡 3) e p).comp
    ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar
      (R.foot (R.back p), (G.middle.coords p).2)).comp
      ((differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot (R.back p)).prod 0)) with hW
  set S := fderiv ℝ (chartAt ℂ (R.back p) ∘ Ψ.symm) 0
  have hdet : 0 < W 1 0 * W Complex.I 1 - W 1 1 * W Complex.I 0 :=
    R.jacobian_frame_pos hp hfield hb
  have hCv : ∀ (v : ℂ) (l : Fin 3),
      (W.comp S) v l = (S v).re * W 1 l + (S v).im * W Complex.I l := by
    intro v l
    have : S v = (S v).re • (1 : ℂ) + (S v).im • Complex.I := by apply Complex.ext <;> simp
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]
    simp
  have hS0 : 0 < (S 1).re * (S Complex.I).im - (S 1).im * (S Complex.I).re := by
    have := hΨ.det_pos 0 (mem_ball_self one_pos)
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two] at this
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr] at this
    linarith
  rw [hCv, hCv, hCv, hCv]
  nlinarith [mul_pos hS0 hdet]

/-- The values in the four quarters by the signs of the two coordinates. -/
def quarterValue (f : D.Surface → ℤ) (Ψ : OpenPartialHomeomorph D.Surface ℂ) (a b : Bool) : ℤ :=
  f (quadrantPoint (CornerChart.onUniv Ψ) (if a then (if b then 0 else 3) else if b then 1 else 2))

/-- A value on a quarter is read off the signs. -/
theorem apply_eq_quarterValue {A B : Set D.Surface} {P y : D.Surface} {f : D.Surface → ℤ}
    (hf : ∀ x ∉ A ∪ B, ∀ x' ∈ connectedComponentIn (A ∪ B)ᶜ x, f x' = f x)
    (hΨ : IsStraightening 1 P Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0))
    (hy : y ∈ Ψ.source) (hre : (Ψ y).re ≠ 0) (him : (Ψ y).im ≠ 0) :
    f y = quarterValue f Ψ (decide (0 < (Ψ y).re)) (decide (0 < (Ψ y).im)) := by
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hn : ‖Ψ y‖ < 1 := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hy)
  have key : ∀ j, Ψ y ∈ HeegaardFloer.sector j → f y = f (quadrantPoint (CornerChart.onUniv Ψ) j) :=
    fun j hj => by
      rw [← CornerChart.apply_eq_quadrantPoint hf hc hj, CornerChart.onUniv_symm_apply,
        Ψ.left_inv hy]
  refine key _ ((Manifold3.mem_sector_iff _ _).2 ⟨hn, ?_⟩)
  rcases hre.lt_or_gt with a | a <;> rcases him.lt_or_gt with b | b <;>
    simp [a, b, a.not_gt, b.not_gt, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]

open Classical in
/-- **The corner at a connecting orbit**: in a chart of the side flow there, restricted, the values
below of a function on the regions are read off the signs of the first two coordinates and their
alternating sum is the difference of the numbers of the points of the two tuples below. -/
theorem exists_corner (hh : Continuous h) {f : D.Surface → ℤ}
    {x y : SymmetricProductSpace D.Surface D.d}
    (hf : ∀ P ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
      ∀ P' ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ P,
        f P' = f P)
    (hco : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) f x y)
    {i j : Fin F.size} {p : M.carrier} (hp : p ∈ F.connection i j) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier, p ∈ e.source ∧ e p = 0 ∧
      (∃ b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) p),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = (Manifold.Orientation.ofOther M.orientation).toFun p) ∧
      (∀ q ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e q (F.field q) = EuclideanSpace.single 2 (1 : ℝ) ∧
        (q ∈ unstableIn h F.field (F.low i) ↔ e q 1 = 0) ∧
        (q ∈ stableIn h F.field (F.high j) ↔ e q 0 = 0)) ∧
      ∃ v : Bool → Bool → ℤ,
        (∀ q ∈ e.source ∩ F.regular, e q 0 ≠ 0 → e q 1 ≠ 0 →
          f (R.back q) = v (decide (0 < e q 0)) (decide (0 < e q 1))) ∧
        v true true - v false true - v true false + v false false =
          ((SymmetricProductSpace.points x).count (R.back p) : ℤ) -
            (SymmetricProductSpace.points y).count (R.back p) := by
  have hpr := G.connection_subset_range hh i j hp
  obtain ⟨hbot, htop⟩ := (G.mem_connection_iff hh).1 hp
  have hPA : R.back p ∈ ⋃ k, range (D.lower k) := mem_iUnion.2 ⟨R.lowIndex.symm i,
    (R.back_mem_lower_iff hpr _).2 (by rwa [Equiv.apply_symm_apply])⟩
  have hPB : R.back p ∈ ⋃ k, range (D.upper k) := mem_iUnion.2 ⟨R.highIndex.symm j,
    (R.back_mem_upper_iff hpr _).2 (by rwa [Equiv.apply_symm_apply])⟩
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hco _ ⟨hPA, hPB⟩
  obtain ⟨e, he, hpe, he0, hb, hfield, hplanes⟩ := F.transverse i j p hp
  set O := e.source ∩ (range G.middle.collar ∩ R.back ⁻¹' Ψ.source)
  have hO : IsOpen O := e.open_source.inter
    ((show ContinuousOn R.back (range G.middle.collar) from fun q hq =>
      (R.continuousAt_back hq).continuousWithinAt).isOpen_inter_preimage
        G.middle.isLocalDiffeomorph.isOpen_range Ψ.open_source)
  have hOe : O ⊆ e.source := inter_subset_left
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_image_of_subset_source hO hOe) 0
    ⟨p, ⟨hpe, hpr, hΨ.mem_source⟩, he0⟩
  set W := e.source ∩ e ⁻¹' ball 0 δ
  have hW : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have hWO : W ⊆ O := by
    rintro q ⟨hq, hqb⟩
    obtain ⟨q', hq', e'⟩ := hball hqb
    rwa [← e.injOn (hOe hq') hq e']
  set U : E3 → ℂ := fun u => Ψ (R.back (e.symm u))
  have hsymm : ∀ u ∈ ball (0 : E3) δ, e.symm u ∈ O ∧ e (e.symm u) = u := fun u hu => by
    obtain ⟨q, hq, rfl⟩ := hball hu
    rw [e.left_inv (hOe hq)]
    exact ⟨hq, rfl⟩
  have hUc : ContinuousOn U (ball 0 δ) := fun u hu => by
    obtain ⟨⟨hq, hqr, hqΨ⟩, hue⟩ := hsymm u hu
    exact (((Ψ.continuousAt hqΨ).comp (R.continuousAt_back hqr)).comp
      (e.continuousAt_symm (hue ▸ e.map_source hq))).continuousWithinAt
  -- the planes go to the axes
  have haxes : ∀ q ∈ O, ((Ψ (R.back q)).re = 0 ↔ e q 0 = 0) ∧
      ((Ψ (R.back q)).im = 0 ↔ e q 1 = 0) := by
    rintro q ⟨hq, hqr, hqΨ⟩
    obtain ⟨hu, hs, hnu, hns⟩ := hplanes q hq
    have hq0 := (hfield q hq).1
    rw [← (hax _ hqΨ).1, ← (hax _ hqΨ).2, ← hu, ← hs, mem_iUnion, mem_iUnion]
    simp only [R.back_mem_lower_iff hqr, R.back_mem_upper_iff hqr]
    constructor
    · rw [G.mem_stableIn_iff hh (F.high_zero j).1, and_iff_right hq0]
      refine ⟨fun ⟨b, hb⟩ => ?_, fun hl => ⟨R.highIndex.symm j, by rwa [Equiv.apply_symm_apply]⟩⟩
      by_cases hk : R.highIndex b = j
      · rwa [← hk]
      · exact absurd ((G.mem_stableIn_iff hh (F.high_zero _).1).2 ⟨hq0, hb⟩) (hns _ hk)
    · rw [G.mem_unstableIn_iff hh (F.low_zero i).1, and_iff_right hq0]
      refine ⟨fun ⟨a, ha⟩ => ?_, fun hl => ⟨R.lowIndex.symm i, by rwa [Equiv.apply_symm_apply]⟩⟩
      by_cases hk : R.lowIndex a = i
      · rwa [← hk]
      · exact absurd ((G.mem_unstableIn_iff hh (F.low_zero _).1).2 ⟨hq0, ha⟩) (hnu _ hk)
  have hre : ∀ u ∈ ball (0 : E3) δ, (U u).re = 0 ↔ u 0 = 0 := fun u hu => by
    obtain ⟨h1, h2⟩ := hsymm u hu
    have := (haxes _ h1).1
    rwa [h2] at this
  have him : ∀ u ∈ ball (0 : E3) δ, (U u).im = 0 ↔ u 1 = 0 := fun u hu => by
    obtain ⟨h1, h2⟩ := hsymm u hu
    have := (haxes _ h1).2
    rwa [h2] at this
  -- the section through the orbit
  set Φ : ℂ → E3 := fun w => e (G.middle.collar (R.foot (Ψ.symm w), (G.middle.coords p).2))
  have hs0 : Ψ.symm 0 = R.back p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hcol0 : G.middle.collar (R.foot (Ψ.symm 0), (G.middle.coords p).2) = p := by
    rw [hs0]; exact R.collar_back hpr
  have hΦ0 : Φ 0 = 0 := (congrArg e hcol0).trans he0
  have h0t : (0 : ℂ) ∈ Ψ.target := by rw [hΨ.target_eq]; exact mem_ball_self one_pos
  have hcollar : ContinuousAt
      (fun w => G.middle.collar (R.foot (Ψ.symm w), (G.middle.coords p).2)) 0 :=
    G.middle.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
      ((R.foot.continuous.continuousAt.comp (Ψ.continuousAt_symm h0t)).prodMk continuousAt_const)
  have hid : ∀ᶠ w in 𝓝 (0 : ℂ), U (Φ w) = w := by
    filter_upwards [Ψ.open_target.mem_nhds h0t,
      hcollar.preimage_mem_nhds (e.open_source.mem_nhds (hcol0.symm ▸ hpe))] with w hw hwe
    simp only [U, Φ]
    rw [e.left_inv hwe, R.back_collar, Ψ.right_inv hw]
  have hfieldp : mfderiv (𝓡 3) (𝓡 3) e p (G.flow.field p) = EuclideanSpace.single 2 (1 : ℝ) := by
    rw [G.field_eq _ (hfield p hpe).1.le]
    exact (hfield p hpe).2
  obtain ⟨C, hC, hpos⟩ := R.exists_jacobian he hpe hpr hfieldp hb hΨ
  obtain ⟨σ, hσ, hsigns⟩ := exists_signs_of_section hδ hUc hre him hΦ0 hid hC hpos
  have hsrc : (e.restr W).source = W := by
    rw [e.restr_source' W hW, inter_eq_right]
    exact inter_subset_left
  refine ⟨e.restr W, restr_mem_maximalAtlas _ he hW, ?_, he0, hb, fun q hq => ?_, ?_⟩
  · rw [hsrc]
    exact ⟨hpe, show e p ∈ ball 0 δ by rw [he0]; exact mem_ball_self hδ⟩
  · rw [hsrc] at hq
    exact ⟨(hfield q hq.1).2, (hplanes q hq.1).1, (hplanes q hq.1).2.1⟩
  have hval : ∀ q ∈ W, e q 0 ≠ 0 → e q 1 ≠ 0 →
      f (R.back q) = quarterValue f Ψ (decide (0 < σ * e q 0)) (decide (0 < σ * e q 1)) ∧
        σ * e q 0 ≠ 0 ∧ σ * e q 1 ≠ 0 := fun q hq h0 h1 => by
    obtain ⟨hq', hqr, hqΨ⟩ := hWO hq
    have hs := hsigns (e q) hq.2 h0 h1
    have hU : U (e q) = Ψ (R.back q) := by simp only [U, e.left_inv hq.1]
    rw [hU] at hs
    have key : ∀ {a b : ℝ}, 0 < a * b → (0 < a ↔ 0 < b) := fun h =>
      ⟨fun ha => pos_of_mul_pos_right h ha.le, fun hb => pos_of_mul_pos_left h hb.le⟩
    rw [apply_eq_quarterValue hf hΨ hax hqΨ (fun e => by simp [e] at hs)
      (fun e => by simp [e] at hs), decide_eq_decide.2 (key hs.1), decide_eq_decide.2 (key hs.2)]
    exact ⟨rfl, left_ne_zero_of_mul hs.1.ne', left_ne_zero_of_mul hs.2.ne'⟩
  have hsum' : quarterValue f Ψ true true - quarterValue f Ψ false true -
      quarterValue f Ψ true false + quarterValue f Ψ false false =
        ((SymmetricProductSpace.points x).count (R.back p) : ℤ) -
          (SymmetricProductSpace.points y).count (R.back p) := by
    rw [← hsum]
    simp only [quarterValue, CornerChart.alternatingSum, Bool.false_eq_true, if_true, if_false]
    ring
  rcases hσ with rfl | rfl
  · refine ⟨quarterValue f Ψ, fun q hq h0 h1 => ?_, hsum'⟩
    simpa using (hval q (hsrc ▸ hq.1) h0 h1).1
  · refine ⟨fun a b => quarterValue f Ψ (!a) (!b), fun q hq h0 h1 => ?_, ?_⟩
    · have flip : ∀ t : ℝ, t ≠ 0 → decide (0 < (-1 : ℝ) * t) = !decide (0 < t) := fun t ht => by
        rcases ht.lt_or_gt with a | a <;> simp [a, a.not_gt]
      show f (R.back q) = quarterValue f Ψ (!decide (0 < e q 0)) (!decide (0 < e q 1))
      rw [(hval q (hsrc ▸ hq.1) h0 h1).1, flip (e q 0) h0, flip (e q 1) h1]
    · simp only [Bool.not_true, Bool.not_false]
      rw [← hsum']
      ring

end FilledFlow.Reading

end Canon.Sutured

end
