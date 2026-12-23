/-
Every one-cycle is the class of a field without zeros.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Classification
import Canon.Lemmas.EulerStructure.DifferenceClass.SplittingExact
import Canon.Lemmas.EulerStructure.DifferenceClass.SurfaceClass
import Canon.Lemmas.Surface.ClosedHomology
import Mathlib.Topology.TietzeExtension
import Canon.Bridge.Proofs.Manifold.PoincareDualityClosed
import Canon.Lemmas.EulerStructure.DifferenceClass.NorthSpinor
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.SplittingTurns
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.Splitting
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.FirstHomology

/-!
# Every cycle is the class of a field

By Poincaré duality a one-cycle is the cap product of a two-cocycle with a fundamental cycle.
The cocycle has primitives on the two sides of a Heegaard splitting, and their difference on the
surface is the winding of a map to the circle.  The direction of the spinors `(1, 0)` on the first
side, and of an extension of that map on the second, has the class of the cocycle.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 1.1.

## Main results

* `SpinorCocycle.exists_capChain_sub_mem`: every cycle is the class of a field.
-/

open scoped Manifold ContDiff Topology Simplicial ComplexConjugate
open Set Bruschlinsky PoleDegree EulerVect Manifold AlgebraicTopology SingularSimplex
  FloerAnalysis.SpinClass SeibergWitten

noncomputable section

namespace SpinorCocycle

/-- A spinor on the positive pole keeps it. -/
theorem spinorRotation_north_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    spinorRotation (z, 0) (1, 0) = (1, 0) := by
  rw [spinorRotation_apply]
  simp [Complex.normSq_eq_norm_sq, hz]

/-- On a compact space split in two closed sets, a map of the common part to the circle is the
factor of lifts over the two sets of a map without zeros. -/
theorem exists_map_with_factor {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {H₁ H₂ : Set X} (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (hH : H₁ ∪ H₂ = univ) (c : C(↥(H₁ ∩ H₂), Circle)) :
    ∃ (G : C(X, ℝ × ℂ)) (s₁ s₂ : X → ℂ × ℂ), (∀ x, G x ≠ 0) ∧ IsLift G s₁ H₁ ∧
      IsLift G s₂ H₂ ∧ ∀ x : ↥(H₁ ∩ H₂), (c x : ℂ) = spinorFactor (s₁ x) (s₂ x) := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let cc : C(↥(H₁ ∩ H₂), ℂ) := ⟨fun x => (c x : ℂ), continuous_subtype_val.comp c.continuous⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (h₁.inter h₂) cc
  have hFc : ∀ x : ↥(H₁ ∩ H₂), F x = c x := fun x => DFunLike.congr_fun hF x
  by_cases hne : H₁.Nonempty
  swap
  · obtain rfl : H₁ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    refine ⟨ContinuousMap.const X (1, 0), fun _ => (1, 0), fun _ => (1, 0), fun _ => by simp,
      ⟨continuousOn_const, fun x hx => hx.elim⟩, ⟨continuousOn_const, fun x _ =>
        ⟨by simp, ?_, by simp⟩⟩, fun x => x.2.1.elim⟩
    have h := isSpinor_spinorRotation_north ((1 : ℂ), 0)
    rwa [spinorRotation_north_of_norm_one norm_one] at h
  let s₂ : X → ℂ × ℂ := fun x => (F x, (Metric.infDist x H₁ : ℂ))
  have hs₂ : Continuous s₂ :=
    F.continuous.prodMk (Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt H₁))
  have hon : ∀ x (hx : x ∈ H₁ ∩ H₂), s₂ x = ((c ⟨x, hx⟩ : ℂ), 0) := fun x hx => by
    simp [s₂, hFc ⟨x, hx⟩, Metric.infDist_zero_of_mem hx.1]
  have hs₂0 : ∀ x ∈ H₂, s₂ x ≠ 0 := fun x hx h => by
    have hd : Metric.infDist x H₁ = 0 := by simpa [s₂] using congrArg Prod.snd h
    have hx1 : x ∈ H₁ := (h₁.mem_iff_infDist_zero hne).2 hd
    rw [hon x ⟨hx1, hx⟩] at h
    exact Circle.coe_ne_zero (c ⟨x, hx1, hx⟩) (congrArg Prod.fst h)
  let g : X → ℝ × ℂ := fun x => if x ∈ H₂ then spinorRotation (s₂ x) (1, 0) else (1, 0)
  have hg₁ : ∀ x ∈ H₁, g x = (1, 0) := fun x hx => by
    simp only [g]
    split_ifs with h
    · rw [hon x ⟨hx, h⟩]
      exact spinorRotation_north_of_norm_one (Circle.norm_coe _)
    · rfl
  have hg₂ : ∀ x ∈ H₂, g x = spinorRotation (s₂ x) (1, 0) := fun x hx => if_pos hx
  have hgc : Continuous g := by
    rw [← continuousOn_univ, ← hH]
    refine ContinuousOn.union_of_isClosed (continuousOn_const.congr hg₁) ?_ h₁ h₂
    refine ContinuousOn.congr ?_ hg₂
    have hc : Continuous fun x => spinorRotation (s₂ x) (1, 0) := by
      simp only [spinorRotation_apply]
      fun_prop
    exact hc.continuousOn
  have hg0 : ∀ x, g x ≠ 0 := fun x => by
    by_cases h : x ∈ H₂
    · rw [hg₂ x h]
      exact spinorRotation_north_ne_zero (hs₂0 x h)
    · simp [g, h]
  refine ⟨⟨g, hgc⟩, fun _ => (1, 0), s₂, hg0,
    ⟨continuousOn_const, fun x hx => ⟨hg0 x, ?_, by simp⟩⟩,
    ⟨hs₂.continuousOn, fun x hx => ⟨hg0 x, ?_, hs₂0 x hx⟩⟩, fun x => ?_⟩
  · show IsSpinor (g x) (1, 0)
    rw [hg₁ x hx]
    have h := isSpinor_spinorRotation_north ((1 : ℂ), 0)
    rwa [spinorRotation_north_of_norm_one norm_one] at h
  · show IsSpinor (g x) (s₂ x)
    rw [hg₂ x hx]
    exact isSpinor_spinorRotation_north _
  · rw [hon x x.2]
    have h := spinorFactor_mul (s := ((1 : ℂ), (0 : ℂ))) (by simp) (c x : ℂ)
    simpa using h.symm

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **Every cycle is the class of a field without zeros.** -/
theorem exists_capChain_sub_mem {o : Manifold.Orientation (𝓡 3) N} {μ : singularChain N 3}
    (hμ : IsFundamentalCycle o μ) {z : singularChain N 1}
    (hz : singularChainBoundary N 1 z = 0) :
    ∃ (u : ∀ x : N, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      capChain 1 2 3 (cochain (fieldMap he u hu)) μ - z ∈
        LinearMap.range (singularChainBoundary N 2) := by
  obtain ⟨α, hα, a, ha⟩ := hμ.exists_capChain_sub_eq_boundary (p := 1) (q := 0) rfl hz
  have hα' : singularCoboundary ℤ N ℤ 2 α = 0 := mem_singularCocycles_iff.1 hα
  obtain ⟨H₁, H₂, ⟨g, hsp⟩, h₁, h₂, hH, -, -, -⟩ := exists_liftingSplitting o
  have hS := hsp.isOfType_inter
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(H₁ ∩ H₂))
  obtain ⟨f₁, -⟩ := hsp.exists_homeomorph_fst
  obtain ⟨f₂, -⟩ := hsp.exists_homeomorph_snd
  obtain ⟨η₁, hη₁⟩ := exists_primitive_on_handlebody f₁ hα'
  obtain ⟨η₂, hη₂⟩ := exists_primitive_on_handlebody f₂ hα'
  -- the windings of the difference on the surface
  set d := singularCochainMap ℤ ℤ 1 (inclMap (H₁ ∩ H₂)) (η₂ - η₁)
  have hd : singularCoboundary ℤ ↥(H₁ ∩ H₂) ℤ 1 d = 0 := by
    refine (singularCoboundary_singularCochainMap_of_eqOn (β := 0) fun ρ hρ => ?_).trans
      (map_zero _)
    rw [map_sub, Pi.sub_apply, hη₂ ρ fun t => (hρ t).2, hη₁ ρ fun t => (hρ t).1, sub_self]
    rfl
  let φ : SingularCochain.oneCocycles ↥(H₁ ∩ H₂) ℤ :=
    ⟨d, (singularCocycles_one_eq ℤ ↥(H₁ ∩ H₂) ℤ).le (mem_singularCocycles_iff.2 hd)⟩
  obtain ⟨E⟩ := hS.nonempty_addEquiv_abelianization_of_closed x₀
  obtain ⟨_, hr⟩ := hS.finite_and_finrank_H1_of_closed
  obtain ⟨b, hb⟩ := exists_loopPairing_eq_of_rank x₀ E hr.ge
    (MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight (SingularCochain.loopHom x₀ φ))))
  obtain ⟨c, rfl⟩ := cls_surjective b
  have hc : ∀ γ : Path x₀ x₀, loopPairing x₀ (cls c) (loopAb γ) =
      η₂ (ofPath (γ.map continuous_subtype_val)) - η₁ (ofPath (γ.map continuous_subtype_val)) :=
    fun γ => by
      rw [hb]
      refine Eq.trans (show _ = d (ofPath γ) from rfl) ?_
      show (η₂ - η₁) _ = _
      rw [← Pi.sub_apply]
      refine congrArg _ (SingularSimplex.ext_toMap fun t => ?_)
      show (toMap (ofPath γ) t : N) = toMap (ofPath (γ.map continuous_subtype_val)) t
      rw [toMap_ofPath, toMap_ofPath]
      rfl
  -- the map
  have : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace (𝓡 3) N
  obtain ⟨G, s₁, s₂, hG0, hs₁, hs₂, hfac⟩ := exists_map_with_factor h₁ h₂ hH c
  let u : ∀ x : N, TangentSpace (𝓡 3) x := fun x => frameVector e x (G x)
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u :=
    ⟨continuousOn_univ.1 (continuousOn_frameVector he continuousOn_id G.continuous.continuousOn),
      fun x => frameVector_ne_zero he (hG0 x), fun x hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact hx.elim⟩
  refine ⟨u, hu, ?_⟩
  rw [show fieldMap he u hu = G from
    ContinuousMap.ext fun x => frameCoord_frameVector he x (G x)]
  -- the cochain of the map has the class of the cocycle
  have hβ : cochain G - α ∈ singularCoboundariesB ℤ N ℤ 2 := by
    refine mem_singularCoboundaries_of_splitting hsp x₀ (η₁ := liftCochain G s₁ - η₁)
      (η₂ := liftCochain G s₂ - η₂) ?_ (fun ρ hρ => ?_) (fun ρ hρ => ?_) fun γ => ?_
    · rw [map_sub, singularCoboundary_cochain_eq_zero G hG0, hα', sub_self]
    · rw [map_sub, Pi.sub_apply, Pi.sub_apply, singularCoboundary_liftCochain hs₁ hρ, hη₁ ρ hρ]
    · rw [map_sub, Pi.sub_apply, Pi.sub_apply, singularCoboundary_liftCochain hs₂ hρ, hη₂ ρ hρ]
    · have h := liftCochain_sub_ofPath (hs₁.mono inter_subset_left)
        (hs₂.mono inter_subset_right) hfac γ
      rw [hc] at h
      simp only [Pi.sub_apply]
      linarith
  obtain ⟨a', ha'⟩ := exists_singularChainBoundary_eq_capChain_sub_left 1 2 3 rfl hβ μ
    (hμ.boundary_eq_zero_and_isAcyclicOn (m := 1)).1
  exact ⟨a' + a, by rw [map_add, ha', ha]; abel⟩

end SpinorCocycle
