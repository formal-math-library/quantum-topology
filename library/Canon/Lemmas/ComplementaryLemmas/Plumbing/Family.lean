import Canon.Lemmas.ComplementaryLemmas.Plumbing.FourPoints

/-!
# The family of four points on the sphere

The points `0`, `x`, `1`, `∞` of the Riemann sphere, for `x` in the upper half plane, are a family
of pointed surfaces. For every φ³-diagram of type `(0, 4)` its surface at `x` is plumbed from the
diagram with the modulus `q` if and only if `x`, `1 - x` or `1 / x` is `y` or `y / (y - 1)` for
`y = q / 9` or `y = -q / 9`, where the choices depend on the diagram only.
-/

open CFT CFT.Phi3Diagram Set Filter OnePoint TopologicalSpace
open scoped Manifold Topology ContDiff
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.Plumbing

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The surface of the family is the Riemann sphere. -/
def fourPointsIso (b : fourPoints.base) : RiemannSurface.Biholomorph (OnePoint ℂ)
    (ConfigurationFamily.fibre fourPoints b).surface.carrier :=
  ConfigurationFamily.productIso _ upperHalf _ _ _ b

/-- The marked points of the surface. -/
theorem fourPointsIso_standard (b : fourPoints.base) (k : Fin 4) :
    (fourPointsIso b).toEquiv (standard (b.1 0) k) =
      (ConfigurationFamily.fibre fourPoints b).mark k :=
  rfl

/-- The sphere with four marked points. -/
def fourPointedSphere (m : Fin 4 ↪ OnePoint ℂ) : PointedRiemannSurface 0 4 where
  surface :=
    { carrier := OnePoint ℂ
      hasGenus := (StableMappingClass.Moduli.PolygonModel.hasGenus_iff_of_isOfType
        Surface.isOfType_onePoint_complex).2 rfl }
  mark := m

/-- On the diagram `Γ` with the propagator at `a` the cross ratio of the plumbed sphere is the
`k`-th coordinate of the `d`-turned ratio of its modulus. -/
def IsChannel (Γ : Phi3Diagram 0 4) (a : Fin Γ.vertices × Fin 3) (k : Fin 3) (d : Fin 2) : Prop :=
  IsPropagator Γ a ∧ ∀ x : ℂ, x ≠ 0 → x ≠ 1 →
    Congruent (fun j => standard x (place a (Γ.leg j).1)) (standard (channelCoord k (turned d x)))

/-- Every diagram belongs to one of the three coordinates. -/
theorem exists_isChannel (Γ : Phi3Diagram 0 4) : ∃ a k d, IsChannel Γ a k d := by
  obtain ⟨a, ha⟩ : ∃ a, IsPropagator Γ a := FourPointDiagram.exists_propagator Γ
  obtain ⟨k, d, h⟩ := exists_congruent_permuted
    (.ofBijective _ (Finite.injective_iff_bijective.1 ha.injective_place))
  exact ⟨a, k, d, ha, h⟩

variable {Γ : Phi3Diagram 0 4} {a : Fin Γ.vertices × Fin 3} {k : Fin 3} {d : Fin 2}

/-- The ratio of a modulus is neither `0` nor `1`. -/
theorem IsPropagator.plumbedRatio_ne (ha : IsPropagator Γ a) {q : Fin Γ.vertices × Fin 3 → ℂ}
    (hq : q ∈ Γ.PlumbingModulus) : plumbedRatio a q ≠ 0 ∧ plumbedRatio a q ≠ 1 := by
  obtain ⟨-, hq0, hq1⟩ := hq.1 a ha.pair_ne
  have h9 := norm_plumbedRatio (a := a) (q := q)
  refine ⟨norm_pos_iff.1 (h9 ▸ div_pos (norm_pos_iff.2 hq0) (by norm_num)), fun h => ?_⟩
  rw [h, norm_one] at h9
  linarith

/-- **The moduli of the plumbed surfaces of the family.** -/
theorem IsChannel.isPlumbed_iff (h : IsChannel Γ a k d) {q : Fin Γ.vertices × Fin 3 → ℂ}
    (hq : q ∈ Γ.PlumbingModulus) (b : fourPoints.base) :
    Γ.IsPlumbed q (ConfigurationFamily.fibre fourPoints b) ↔
      b.1 0 = channelCoord k (turned d (plumbedRatio a q)) := by
  obtain ⟨ha, hkd⟩ := h
  obtain ⟨h0, h1⟩ := ha.plumbedRatio_ne hq
  have hP := ha.isPlumbing_plumbMap hq
  constructor
  · intro hb
    obtain ⟨e, he⟩ := nonempty_iso_of_isPlumbed hq hb
      (T := fourPointedSphere ⟨fun j => standard (plumbedRatio a q) (place a (Γ.leg j).1),
        (injective_standard h0 h1).comp ha.injective_place⟩) ⟨_, hP⟩
    let e' : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ) :=
      { toEquiv := (fourPointsIso b).toEquiv.trans e.toEquiv
        mdifferentiable_toFun :=
          e.mdifferentiable_toFun.comp (fourPointsIso b).mdifferentiable_toFun
        mdifferentiable_invFun :=
          (fourPointsIso b).mdifferentiable_invFun.comp e.mdifferentiable_invFun }
    exact eq_of_congruent_standard (Congruent.trans ⟨e', he⟩ (hkd _ h0 h1))
  · intro hb
    obtain ⟨e, he⟩ := hkd _ h0 h1
    have h2 := (hP.comp e).comp (fourPointsIso b)
    have h3 : (fourPointsIso b).toEquiv ∘ e.toEquiv ∘
        (fun k => standard (plumbedRatio a q) (place a (Γ.leg k).1)) =
          (ConfigurationFamily.fibre fourPoints b).mark := funext fun k => by
      rw [← fourPointsIso_standard, hb]
      exact congrArg _ (he k)
    rw [h3] at h2
    exact ⟨_, h2⟩

end ComplementaryLemmas.Plumbing
