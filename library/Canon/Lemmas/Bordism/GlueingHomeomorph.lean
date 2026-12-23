/-
Two glueings of a marked surface are homeomorphic.
-/
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Two glueings of a marked surface are homeomorphic

Let `G₁` and `G₂` be glueing data which exhibit two marked surfaces as glueings of one marked
surface, at the same pair of points and by the same glueing map, and let `h` be a map of the
first glued surface to the second which matches the seams and the collapses.  Then `h` is
continuous: off the seam it is smooth, and at a point of the seam the polar coordinates of the
two glueings show that the images of nearby points can only accumulate at the point of the
second seam of the same ray.

## Main results

* `BordismB.MarkedSurface.tendsto_inv_smul_extChartAt_sub`: the difference quotients of a map
  of the plane along points with polar coordinates `(ρ, ϑ)`, `ρ → 0`, `ϑ → θ₀`, converge to the
  differential at the origin applied to the unit vector of direction `θ₀`.
* `BordismB.MarkedSurface.Glueing.continuous_of_collapse_eq`: a map between two glueings which
  matches the seams and the collapses is continuous.
-/

open AlgebraicTopology Filter
open scoped Manifold ContDiff Topology

namespace BordismB.MarkedSurface

section Polar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {α : Type*} {l : Filter α}

/-- The unit vector of direction `θ` depends continuously on `θ`. -/
theorem continuous_polar_one : Continuous fun θ : ℝ => polar 1 θ := by
  unfold polar
  fun_prop

/-- Points whose polar radius tends to `0` and whose direction converges tend to the origin. -/
theorem tendsto_polar_zero {ρ ϑ : α → ℝ} {θ₀ : ℝ} (hρ : Tendsto ρ l (𝓝 0))
    (hϑ : Tendsto ϑ l (𝓝 θ₀)) : Tendsto (fun a => polar (ρ a) (ϑ a)) l (𝓝 0) := by
  have h0 := hρ.smul ((continuous_polar_one.tendsto θ₀).comp hϑ)
  rw [zero_smul] at h0
  exact h0.congr fun a => (polar_eq_smul (ρ a) (ϑ a)).symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- A map which is, along a filter, a continuous map `P` of the plane at points whose polar
radius tends to `0` and whose direction converges, tends to the value of `P` at the origin. -/
theorem tendsto_of_eventually_eq_polar {P : EuclideanSpace ℝ (Fin 2) → M} (hP : Continuous P)
    {x : M} (hx : P 0 = x) {f : α → M} {ρ ϑ : α → ℝ} {θ₀ : ℝ} (hρ : Tendsto ρ l (𝓝[>] 0))
    (hϑ : Tendsto ϑ l (𝓝 θ₀)) (hf : ∀ᶠ a in l, f a = P (polar (ρ a) (ϑ a))) :
    Tendsto f l (𝓝 x) := by
  have h := (hP.tendsto 0).comp (tendsto_polar_zero (hρ.mono_right nhdsWithin_le_nhds) hϑ)
  rw [hx] at h
  exact h.congr' (hf.mono fun a ha => ha.symm)

/-- In the chart at its value at the origin, a map of the plane into a surface which is
differentiable at the origin has its differential there as derivative. -/
theorem exists_hasFDerivAt_extChartAt_comp {P : EuclideanSpace ℝ (Fin 2) → M}
    (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) P 0 v) ∧
        HasFDerivAt (fun v => extChartAt (𝓡 2) (P 0) (P v)) D 0 := by
  refine ⟨mfderiv (𝓡 2) (𝓡 2) P 0, fun v => rfl, ?_⟩
  have h := hP.hasMFDerivAt.2
  rw [writtenInExtChartAt] at h
  refine hasFDerivWithinAt_univ.1 ?_
  simp only [mfld_simps, chartAt_self_eq, Function.comp_id] at h ⊢
  exact h

/-- **Difference quotients along polar coordinates**: let `P` be a map of the plane into a
surface, differentiable at the origin with differential `A`, and let `f` be, along a filter,
the map `P` at points with polar coordinates `(ρ, ϑ)`, where `ρ > 0` tends to `0` and `ϑ`
converges to `θ₀`.  In the chart at `P 0`, the difference of `f` and `P 0` divided by `ρ`
converges to `A` applied to the unit vector of direction `θ₀`. -/
theorem tendsto_inv_smul_extChartAt_sub {P : EuclideanSpace ℝ (Fin 2) → M}
    (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) {x : M} (hx : P 0 = x)
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) {f : α → M} {ρ ϑ : α → ℝ} {θ₀ : ℝ}
    (hρ : Tendsto ρ l (𝓝[>] 0)) (hϑ : Tendsto ϑ l (𝓝 θ₀))
    (hf : ∀ᶠ a in l, f a = P (polar (ρ a) (ϑ a))) :
    Tendsto (fun a => (ρ a)⁻¹ • (extChartAt (𝓡 2) x (f a) - extChartAt (𝓡 2) x x)) l
      (𝓝 (A (polar 1 θ₀) : EuclideanSpace ℝ (Fin 2))) := by
  subst hx
  obtain ⟨D, hD, h⟩ := exists_hasFDerivAt_extChartAt_comp hP
  have hAD : (A (polar 1 θ₀) : EuclideanSpace ℝ (Fin 2)) = D (polar 1 θ₀) :=
    (hA _).trans (hD _).symm
  rw [hAD]
  have hlim := (h.hasFDerivWithinAt (s := Set.univ)).lim (c := fun a => (ρ a)⁻¹)
    (tendsto_polar_zero (hρ.mono_right nhdsWithin_le_nhds) hϑ)
    (Eventually.of_forall fun _ => Set.mem_univ _) (v := polar 1 θ₀)
    (((continuous_polar_one.tendsto θ₀).comp hϑ).congr' ?_)
  · refine hlim.congr' ?_
    filter_upwards [hf] with a ha
    rw [ha, zero_add]
  · filter_upwards [hρ.eventually self_mem_nhdsWithin] with a ha
    have ha' : ρ a ≠ 0 := ne_of_gt ha
    rw [Function.comp_apply, polar_eq_smul (ρ a), smul_smul, inv_mul_cancel₀ ha', one_smul]

/-- Limits of vectors on a common ray are on a common ray. -/
theorem sameRay_of_tendsto [l.NeBot] {f g : α → EuclideanSpace ℝ (Fin 2)}
    {a b : EuclideanSpace ℝ (Fin 2)} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ x in l, SameRay ℝ (f x) (g x)) : SameRay ℝ a b :=
  sameRay_iff_norm_smul_eq.2 (tendsto_nhds_unique_of_eventuallyEq (hf.norm.smul hg)
    (hg.norm.smul hf) (h.mono fun _ hx => sameRay_iff_norm_smul_eq.1 hx))

/-- Two linear isomorphisms send the rays of two directions to the same ray exactly when they
send the unit vectors of these directions to vectors on a common ray. -/
theorem rayMap_planeRay_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A₁ A₂ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] V) (θ₁ θ₂ : ℝ) :
    Module.Ray.map A₁ (planeRay θ₁) = Module.Ray.map A₂ (planeRay θ₂) ↔
      SameRay ℝ (A₁ (polar 1 θ₁)) (A₂ (polar 1 θ₂)) := by
  rw [planeRay, planeRay, Module.Ray.map_apply, Module.Ray.map_apply]
  exact ray_eq_iff _ _

end Polar

namespace Glueing

variable {S S' S₁ S₂ : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Points which tend to the image of `(0, θ₀)` under a local diffeomorphism `Ψ` of the
`(r, θ)`-plane are the images of points `(ρ, ϑ)` with `ρ → 0` and `ϑ → θ₀`. -/
theorem exists_tendsto_polar {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {Ψ : ℝ × ℝ → N} {θ₀ : ℝ}
    (hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ₀)) {α : Type*} {l : Filter α}
    {y : α → N} (hy : Tendsto y l (𝓝 (Ψ (0, θ₀)))) :
    ∃ ρ ϑ : α → ℝ, Tendsto ρ l (𝓝 0) ∧ Tendsto ϑ l (𝓝 θ₀) ∧ ∀ᶠ a in l, y a = Ψ (ρ a, ϑ a) := by
  have hκ : Tendsto (fun a => hΨ.localInverse (y a)) l (𝓝 (0, θ₀)) := by
    have h1 : ContinuousAt hΨ.localInverse (Ψ (0, θ₀)) :=
      hΨ.localInverse_contMDiffAt.continuousAt
    have h2 : hΨ.localInverse (Ψ (0, θ₀)) = (0, θ₀) :=
      hΨ.localInverse_left_inv hΨ.localInverse_mem_target
    have h3 := h1.tendsto.comp hy
    rwa [h2] at h3
  refine ⟨fun a => (hΨ.localInverse (y a)).1, fun a => (hΨ.localInverse (y a)).2,
    (continuous_fst.tendsto _).comp hκ, (continuous_snd.tendsto _).comp hκ, ?_⟩
  filter_upwards [hy.eventually hΨ.localInverse_eventuallyEq_right] with a ha
  exact ha.symm

/-- **Points near the seam, in polar coordinates**: along an ultrafilter, points of the glued
surface which tend to the point of the seam with polar coordinates `(0, θ₀)` are of one of three
kinds, with directions `ϑ → θ₀`: the collapse sends them to the points `P (ρ cos ϑ, ρ sin ϑ)`
with `ρ > 0` tending to `0`, or they are the points of the seam of directions `ϑ`, or the
collapse sends them to the points `Q (ρ cos ϑ, - ρ sin ϑ)` with `ρ > 0` tending to `0`. -/
theorem polar_cases (G : S.Glueing p q c S')
    {P Q : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier)}
    {Ψ : ℝ × ℝ → S'.surface.carrier} {ε : ℝ} (hε : 0 < ε)
    (hΨ : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ))
    (hΨ0 : ∀ θ, Ψ (0, θ) = G.seam (Module.Ray.map A (planeRay θ)))
    (hPlaw : ∀ r θ, 0 < r → r < ε → G.collapse (Ψ (r, θ)) = P (polar r θ))
    (hQlaw : ∀ r θ, -ε < r → r < 0 → G.collapse (Ψ (r, θ)) = Q (polar (-r) (-θ)))
    {α : Type*} (l : Ultrafilter α) {y : α → S'.surface.carrier} {θ₀ : ℝ}
    (hy : Tendsto y l (𝓝 (Ψ (0, θ₀)))) :
    ∃ ϑ : α → ℝ, Tendsto ϑ l (𝓝 θ₀) ∧
      ((∃ ρ : α → ℝ, Tendsto ρ l (𝓝[>] 0) ∧
          ∀ᶠ a in l, G.collapse (y a) = P (polar (ρ a) (ϑ a))) ∨
        (∀ᶠ a in l, y a = G.seam (Module.Ray.map A (planeRay (ϑ a)))) ∨
          ∃ ρ : α → ℝ, Tendsto ρ l (𝓝[>] 0) ∧
            ∀ᶠ a in l, G.collapse (y a) = Q (polar (ρ a) (-ϑ a))) := by
  obtain ⟨ρ, ϑ, hρ, hϑ, hyΨ⟩ := exists_tendsto_polar (hΨ θ₀) hy
  refine ⟨ϑ, hϑ, ?_⟩
  have htri : ∀ᶠ a in l, 0 < ρ a ∨ ρ a = 0 ∨ ρ a < 0 :=
    Eventually.of_forall fun a => (lt_trichotomy 0 (ρ a)).imp id (Or.imp Eq.symm id)
  rcases Ultrafilter.eventually_or.1 htri with hpos | h
  · refine Or.inl ⟨ρ, tendsto_nhdsWithin_iff.2 ⟨hρ, hpos⟩, ?_⟩
    filter_upwards [hpos, hρ.eventually (gt_mem_nhds hε), hyΨ] with a h1 h2 h3
    rw [h3, hPlaw _ _ h1 h2]
  rcases Ultrafilter.eventually_or.1 h with hzero | hneg
  · refine Or.inr (Or.inl ?_)
    filter_upwards [hzero, hyΨ] with a h1 h3
    rw [h3, h1, hΨ0]
  · refine Or.inr (Or.inr ⟨fun a => -ρ a, tendsto_nhdsWithin_iff.2
      ⟨by simpa using hρ.neg, hneg.mono fun a ha => neg_pos.2 ha⟩, ?_⟩)
    filter_upwards [hneg, hρ.eventually (lt_mem_nhds (neg_lt_zero.2 hε)), hyΨ] with a h1 h2 h3
    rw [h3, hQlaw _ _ h2 h1]

/-- The glueing map is injective. -/
theorem injective_glueingMap (G : S.Glueing p q c S') : Function.Injective c := by
  obtain ⟨-, Ac, hAc, -⟩ := G.isGlueingMap
  intro r r' hr
  rw [hAc, hAc] at hr
  exact (Module.Ray.map Ac).injective hr

/-- **Cluster points across the seam**: let `h` be a map between two glueings which matches
the seams and the collapses.  If, along an ultrafilter which converges to the point of the
first seam of the ray `u₀`, the images under `h` converge, then their limit is the point of the
second seam of the ray `u₀`. -/
theorem eq_seam_of_tendsto (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    {h : S₁.surface.carrier → S₂.surface.carrier} (hs : ∀ u, h (G₁.seam u) = G₂.seam u)
    (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y)
    (u₀ : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)))
    (l : Ultrafilter S₁.surface.carrier) (hl : ↑l ≤ 𝓝 (G₁.seam u₀)) {z : S₂.surface.carrier}
    (hz : Tendsto h l (𝓝 z)) : z = G₂.seam u₀ := by
  have hpq : (p : S.surface.carrier) ≠ q := fun h' => G₁.isGlueingMap.1 (Subtype.ext h')
  obtain ⟨P₁, Q₁, A₁, B₁, Ψ₁, ε₁, hε₁, hP₁, hP₁0, hA₁, hQ₁, hQ₁0, hB₁, hc₁, hΨ₁, hΨ₁0, hPlaw₁,
    hQlaw₁⟩ := G₁.exists_polar
  obtain ⟨P₂, Q₂, A₂, B₂, Ψ₂, ε₂, hε₂, hP₂, hP₂0, hA₂, hQ₂, hQ₂0, hB₂, hc₂, hΨ₂, hΨ₂0, hPlaw₂,
    hQlaw₂⟩ := G₂.exists_polar
  obtain ⟨θ₀, hθ₀⟩ := exists_planeRay_eq (Module.Ray.map A₁.symm u₀)
  have hu₀ : u₀ = Module.Ray.map A₁ (planeRay θ₀) := by
    rw [hθ₀]
    exact ((Module.Ray.map A₁).apply_symm_apply u₀).symm
  have hy₁ : Tendsto (fun y : S₁.surface.carrier => y) l (𝓝 (Ψ₁ (0, θ₀))) := by
    rw [hΨ₁0, ← hu₀]
    exact hl
  obtain ⟨ϑ₁, hϑ₁, hcase₁⟩ := G₁.polar_cases hε₁ hΨ₁ hΨ₁0 hPlaw₁ hQlaw₁ l hy₁
  -- the limits of the collapse along the ultrafilter, in the three cases
  have hconst : (∀ᶠ y in l, G₁.collapse y = p) →
      Tendsto G₁.collapse l (𝓝 (p : S.surface.carrier)) := fun he =>
    tendsto_const_nhds.congr' (he.mono fun y hy => hy.symm)
  have hseam₁ : (∀ᶠ y in l, y = G₁.seam (Module.Ray.map A₁ (planeRay (ϑ₁ y)))) →
      ∀ᶠ y in l, G₁.collapse y = p := fun he =>
    he.mono fun y hy => (G₁.mem_range_seam_iff y).1 ⟨_, hy.symm⟩
  have hne : Tendsto G₁.collapse l (𝓝 (p : S.surface.carrier)) →
      Tendsto G₁.collapse l (𝓝 (q : S.surface.carrier)) → False := fun h1 h2 =>
    hpq (tendsto_nhds_unique h1 h2)
  -- the limit is a point of the second seam
  have hzs : z ∈ Set.range G₂.seam := by
    by_contra hzn
    have hcont : Tendsto (fun y => G₂.collapse (h y)) l (𝓝 (G₂.collapse z)) :=
      (G₂.contMDiffAt_collapse hzn).continuousAt.tendsto.comp hz
    simp only [hc] at hcont
    rcases hcase₁ with ⟨ρ, hρ, he⟩ | he | ⟨ρ, hρ, he⟩
    · exact hzn ((G₂.mem_range_seam_iff z).2 (tendsto_nhds_unique hcont
        (tendsto_of_eventually_eq_polar hP₁.continuous hP₁0 hρ hϑ₁ he)))
    · exact hzn ((G₂.mem_range_seam_iff z).2 (tendsto_nhds_unique hcont
        (hconst (hseam₁ he))))
    · exact G₂.collapse_ne_right z (tendsto_nhds_unique hcont
        (tendsto_of_eventually_eq_polar hQ₁.continuous hQ₁0 hρ hϑ₁.neg he))
  obtain ⟨u', rfl⟩ := hzs
  obtain ⟨θ', hθ'⟩ := exists_planeRay_eq (Module.Ray.map A₂.symm u')
  have hu' : u' = Module.Ray.map A₂ (planeRay θ') := by
    rw [hθ']
    exact ((Module.Ray.map A₂).apply_symm_apply u').symm
  have hy₂ : Tendsto h l (𝓝 (Ψ₂ (0, θ'))) := by
    rw [hΨ₂0, ← hu']
    exact hz
  obtain ⟨ϑ₂, hϑ₂, hcase₂⟩ := G₂.polar_cases hε₂ hΨ₂ hΨ₂0 hPlaw₂ hQlaw₂ l hy₂
  simp only [hc] at hcase₂
  have hseam₂ : (∀ᶠ y in l, h y = G₂.seam (Module.Ray.map A₂ (planeRay (ϑ₂ y)))) →
      ∀ᶠ y in l, G₁.collapse y = p := fun he =>
    he.mono fun y hy => (hc y).symm.trans ((G₂.mem_range_seam_iff (h y)).1 ⟨_, hy.symm⟩)
  -- a difference quotient which converges to a non-zero vector is not eventually zero
  have hzero : ∀ {x : S.surface.carrier} {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x}
      {θ : ℝ} {ρ : S₁.surface.carrier → ℝ},
      Tendsto (fun y => (ρ y)⁻¹ • (extChartAt (𝓡 2) x (G₁.collapse y) - extChartAt (𝓡 2) x x)) l
        (𝓝 (A (polar 1 θ) : EuclideanSpace ℝ (Fin 2))) →
      (∀ᶠ y in l, G₁.collapse y = x) → False := by
    intro x A θ ρ hW he
    have h0 : Tendsto (fun y => (ρ y)⁻¹ • (extChartAt (𝓡 2) x (G₁.collapse y) -
        extChartAt (𝓡 2) x x)) l (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) :=
      tendsto_const_nhds.congr' (he.mono fun y hy => by simp only [hy, sub_self, smul_zero])
    have h1 : (A (polar 1 θ) : EuclideanSpace ℝ (Fin 2)) = 0 :=
      tendsto_nhds_unique (X := EuclideanSpace ℝ (Fin 2)) hW h0
    exact A.map_ne_zero_iff.2 (polar_one_ne_zero θ) h1
  -- two difference quotients of the same map along positive radii have limits on a common ray
  have hsame : ∀ {x : S.surface.carrier}
      {A A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x} {θ θ' : ℝ}
      {ρ ρ' : S₁.surface.carrier → ℝ}, Tendsto ρ l (𝓝[>] 0) → Tendsto ρ' l (𝓝[>] 0) →
      Tendsto (fun y => (ρ y)⁻¹ • (extChartAt (𝓡 2) x (G₁.collapse y) - extChartAt (𝓡 2) x x)) l
        (𝓝 (A (polar 1 θ) : EuclideanSpace ℝ (Fin 2))) →
      Tendsto (fun y => (ρ' y)⁻¹ • (extChartAt (𝓡 2) x (G₁.collapse y) - extChartAt (𝓡 2) x x)) l
        (𝓝 (A' (polar 1 θ') : EuclideanSpace ℝ (Fin 2))) →
      Module.Ray.map A (planeRay θ) = Module.Ray.map A' (planeRay θ') := by
    intro x A A' θ θ' ρ ρ' hρ hρ' hW hW'
    refine (rayMap_planeRay_eq_iff A A' θ θ').2 (sameRay_of_tendsto hW hW' ?_)
    filter_upwards [hρ.eventually self_mem_nhdsWithin, hρ'.eventually self_mem_nhdsWithin]
      with y h1 h2
    exact ((SameRay.refl _).pos_smul_left (inv_pos.2 h1)).pos_smul_right (inv_pos.2 h2)
  suffices hray : Module.Ray.map A₁ (planeRay θ₀) = Module.Ray.map A₂ (planeRay θ') by
    rw [hu', hu₀, hray]
  have hd : ∀ {P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier},
      ContMDiff (𝓡 2) (𝓡 2) ∞ P → MDifferentiableAt (𝓡 2) (𝓡 2) P 0 := fun hP =>
    hP.contMDiffAt.mdifferentiableAt (by simp)
  rcases hcase₁ with ⟨ρ₁, hρ₁, he₁⟩ | he₁ | ⟨ρ₁, hρ₁, he₁⟩ <;>
    rcases hcase₂ with ⟨ρ₂, hρ₂, he₂⟩ | he₂ | ⟨ρ₂, hρ₂, he₂⟩
  · exact hsame hρ₁ hρ₂ (tendsto_inv_smul_extChartAt_sub (hd hP₁) hP₁0 hA₁ hρ₁ hϑ₁ he₁)
      (tendsto_inv_smul_extChartAt_sub (hd hP₂) hP₂0 hA₂ hρ₂ hϑ₂ he₂)
  · exact (hzero (tendsto_inv_smul_extChartAt_sub (hd hP₁) hP₁0 hA₁ hρ₁ hϑ₁ he₁)
      (hseam₂ he₂)).elim
  · exact (hne (tendsto_of_eventually_eq_polar hP₁.continuous hP₁0 hρ₁ hϑ₁ he₁)
      (tendsto_of_eventually_eq_polar hQ₂.continuous hQ₂0 hρ₂ hϑ₂.neg he₂)).elim
  · exact (hzero (tendsto_inv_smul_extChartAt_sub (hd hP₂) hP₂0 hA₂ hρ₂ hϑ₂ he₂)
      (hseam₁ he₁)).elim
  · refine (rayMap_planeRay_eq_iff A₁ A₂ θ₀ θ').2 (sameRay_of_tendsto (l := (l : Filter _))
      (f := fun y => A₁ (polar 1 (ϑ₁ y))) (g := fun y => A₂ (polar 1 (ϑ₂ y))) ?_ ?_ ?_)
    · exact (A₁.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
        ((continuous_polar_one.tendsto θ₀).comp hϑ₁)
    · exact (A₂.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
        ((continuous_polar_one.tendsto θ').comp hϑ₂)
    · filter_upwards [he₁, he₂] with y h1 h2
      refine (rayMap_planeRay_eq_iff A₁ A₂ _ _).1 (G₂.injective_seam ?_)
      rw [← h2, ← hs, ← h1]
  · exact (hne (hconst (hseam₁ he₁))
      (tendsto_of_eventually_eq_polar hQ₂.continuous hQ₂0 hρ₂ hϑ₂.neg he₂)).elim
  · exact (hne (tendsto_of_eventually_eq_polar hP₂.continuous hP₂0 hρ₂ hϑ₂ he₂)
      (tendsto_of_eventually_eq_polar hQ₁.continuous hQ₁0 hρ₁ hϑ₁.neg he₁)).elim
  · exact (hne (hconst (hseam₂ he₂))
      (tendsto_of_eventually_eq_polar hQ₁.continuous hQ₁0 hρ₁ hϑ₁.neg he₁)).elim
  · refine G₁.injective_glueingMap ?_
    rw [hc₁ θ₀, hc₂ θ']
    exact hsame hρ₁ hρ₂ (tendsto_inv_smul_extChartAt_sub (hd hQ₁) hQ₁0 hB₁ hρ₁ hϑ₁.neg he₁)
      (tendsto_inv_smul_extChartAt_sub (hd hQ₂) hQ₂0 hB₂ hρ₂ hϑ₂.neg he₂)

/-- **A map between two glueings which matches the seams and the collapses is continuous.** -/
theorem continuous_of_collapse_eq (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    {h : S₁.surface.carrier → S₂.surface.carrier} (hs : ∀ u, h (G₁.seam u) = G₂.seam u)
    (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y) : Continuous h := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ Set.range G₁.seam
  · obtain ⟨u₀, rfl⟩ := hy
    refine tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_
    obtain ⟨l, hl, hlz⟩ := mapClusterPt_iff_ultrafilter.1 hz
    rw [hs]
    exact G₁.eq_seam_of_tendsto G₂ hs hc u₀ l hl hlz
  · exact (G₁.contMDiffAt_of_collapse_eq G₂ hc hy).continuousAt

end Glueing

end BordismB.MarkedSurface
