/-
One point of the tuples of a disc moves with bounded speed.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth

/-!
# One point moves with bounded speed

Where a disc of a symmetric product of a surface has one point in a coordinate disc, this point can
be moved. In the charts along the disc the speed is bounded by that of the point, also where the
point is near others.

## Main result

* `FloerAnalysis.GenericCurves.exists_norm_pointMotion_le`
-/

open Filter FloerAnalysis.TR HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- **One point moves with bounded speed** in the charts along a disc, also where it is near other
points of the tuple. -/
theorem exists_norm_pointMotion_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [Nonempty S] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    {φ₀ : OpenPartialHomeomorph S ℂ} (hφ₀ : φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c₀ : ℂ} {r₀ : ℝ}
    (hc₀ : closedBall c₀ r₀ ⊆ φ₀.target) :
    ∃ C : ℝ, ∀ q ∈ strip, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → stripForm u q ∈ onePoint φ c r d →
      let s : ℂ := c + coordinate φ c r (stripForm u q)
      φ.symm s ∈ φ₀.symm '' closedBall c₀ r₀ → ∀ b : ℂ,
        ‖pointMotion Ψ u φ c r q b‖ ≤ C * ‖deriv (φ₀ ∘ φ.symm) s * b‖ := by
  obtain _ | d := d
  · refine ⟨0, fun q _ φ _ c r _ hs => ?_⟩
    obtain ⟨s, t, hst, -⟩ := hs
    simpa [hst] using card_points (stripForm u q)
  have hsymm {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w : ℂ}
      (hw : w ∈ φ.target) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm w :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hw)
  have hm (n : SymmetricProductSpace S d × ℂ) (hn : n ∈ univ ×ˢ closedBall c₀ r₀) :
      ContMDiffAt ((𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
        (fun a : (SymmetricProductSpace S d × ℂ) × ℂ =>
          appendPoint (a.1.1, φ₀.symm (a.1.2 + a.2))) (n, 0) := by
    have h1 := hsymm hφ₀ (hc₀ hn.2)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ₀.symm (n.2 + 0) := by
      rw [add_zero]
      exact ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
    exact (contMDiffAt_appendPoint_real _).comp (n, (0 : ℂ)) ((contMDiffAt_fst.comp _
      contMDiffAt_fst).prodMk (ContMDiffAt.comp (g := φ₀.symm) (n, (0 : ℂ)) h2
        ((contMDiffAt_snd.comp _ contMDiffAt_fst).add contMDiffAt_snd)))
  have : CompactSpace (SymmetricProductSpace S d) := mk_surjective.compactSpace mk.continuous
  obtain ⟨C, hC⟩ := exists_bound_fderiv (J := 𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) h hξ
    (m := fun n z => appendPoint (n.1, φ₀.symm (n.2 + z)))
    (isCompact_univ.prod (isCompact_closedBall c₀ r₀)) hm
  refine ⟨C, fun q hq φ hφ c r hc hqs => ?_⟩
  obtain ⟨s, t, hst, hs, hsr, ht⟩ := id hqs
  have hs' : c + coordinate φ c r (stripForm u q) = φ s := by
    rw [coordinate_eq hst hs hsr ht, add_sub_cancel]
  simp only [hs', φ.left_inv hs]
  rintro ⟨w, hw, hws⟩ b
  obtain ⟨t, rfl⟩ : ∃ t' : SymmetricProductSpace S d, points t' = t := by
    obtain ⟨t', h⟩ := exists_points_eq_cons (p := s) (s := stripForm u q)
      (hst ▸ Multiset.mem_cons_self _ _)
    exact ⟨t', (Multiset.cons_inj_right s).1 (h.symm.trans hst)⟩
  have hwt := hc₀ hw
  have hs₀ : s ∈ φ₀.source := hws ▸ φ₀.map_target hwt
  -- the transition
  set k : ℂ → ℂ := fun z => (φ₀ ∘ φ.symm) (φ s + z) - w
  have hk0 : k 0 = 0 := by
    simp only [k, Function.comp_apply, add_zero, φ.left_inv hs]
    rw [← hws, φ₀.right_inv hwt, sub_self]
  have hk : HasDerivAt k (deriv (φ₀ ∘ φ.symm) (φ s)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (φ₀ ∘ φ.symm) (φ s) :=
      ContMDiffAt.comp_of_eq ((contMDiffOn_of_mem_maximalAtlas hφ₀).contMDiffAt
        (φ₀.open_source.mem_nhds hs₀)) (hsymm hφ (φ.map_source hs)) (φ.left_inv hs)
    have h2 := (h1.contDiffAt.differentiableAt (by simp)).hasDerivAt
    exact (HasDerivAt.comp_const_add (φ s) 0 (by rwa [add_zero])).sub_const w
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), moveIn φ c r z (stripForm u q) =
      appendPoint (t, φ₀.symm (w + k z)) := by
    have h1 : ContinuousAt (fun z => φ.symm (φ s + z)) 0 :=
      ContinuousAt.comp_of_eq (φ.continuousAt_symm (φ.map_source hs)) (by fun_prop) (add_zero _)
    filter_upwards [h1.eventually (φ₀.open_source.mem_nhds (by
      simpa only [add_zero, φ.left_inv hs] using hs₀))] with z hz
    refine SymmetricProductSpace.ext ?_
    rw [points_moveIn hst hs hsr ht, points_appendPoint]
    simp only [k, Function.comp_apply, add_sub_cancel, φ₀.left_inv hz]
  -- the chain rule
  have hn : ((t, w) : SymmetricProductSpace S d × ℂ) ∈ univ ×ˢ closedBall c₀ r₀ := ⟨mem_univ _, hw⟩
  have hx : appendPoint (t, φ₀.symm (w + 0)) = stripForm u q := by
    refine SymmetricProductSpace.ext ?_
    rw [points_appendPoint, add_zero, hws, hst]
  have hF : DifferentiableAt ℝ (fun z => Ψ (q, appendPoint (t, φ₀.symm (w + z)))) (k 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
        (fun z => appendPoint (t, φ₀.symm (w + z))) 0 :=
      ContMDiffAt.comp (f := fun z => ((t, w), z)) (0 : ℂ) (hm (t, w) hn)
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have h2 : (q, appendPoint (t, φ₀.symm (w + 0))) ∈ W := by
      rw [hx]
      exact (hξ.eq_inverse h hq).1
    rw [hk0]
    exact (ContMDiffAt.comp (g := Ψ) (0 : ℂ) (h.contMDiffOn_inverse.contMDiffAt
      (h.isOpen_target.mem_nhds h2)) (contMDiffAt_const.prodMk h1)).contDiffAt.differentiableAt
        (by simp)
  have hkd : HasFDerivAt k ((ContinuousLinearMap.toSpanSingleton ℂ
    (deriv (φ₀ ∘ φ.symm) (φ s))).restrictScalars ℝ) 0 := hk.hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (fun z => Ψ (q, moveIn φ c r z (stripForm u q))) _ 0 :=
    (hF.hasFDerivAt.comp (0 : ℂ) hkd).congr_of_eventuallyEq (hev.mono fun z hz => by
      simp only [hz, Function.comp_apply])
  rw [pointMotion, strandField, h1.fderiv, hk0]
  refine ((fderiv ℝ (fun z => Ψ (q, appendPoint (t, φ₀.symm (w + z)))) 0).le_of_opNorm_le
    (hC q hq (t, w) hn hx) _).trans_eq ?_
  simp [mul_comm]

end FloerAnalysis.GenericCurves
