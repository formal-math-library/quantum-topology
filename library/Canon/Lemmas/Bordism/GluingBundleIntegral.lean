/-
The integral over the flat bundles on a gluing of two bordisms is an iterated integral.
-/
import Canon.Lemmas.Bordism.GluingGauge
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FiniteGauge.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.GaugeStabilizerFinite
import Canon.Lemmas.GroupTheory.OrbitFubini
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Flat bundles on a gluing of bordisms: Fubini's theorem

Let `X` be a gluing of the bordisms `W₁` and `W₂` along `N`, and let `G` be a finite group.  A
flat `G`-bundle on `X` is a flat bundle on `W₂` together with a flat bundle on `W₁` with the same
restriction to `N`, and the automorphisms match: the integral over the flat bundles on `X`, each
with the mass `1 / #Aut`, of a function of the two restrictions is the iterated integral.  This
is the gluing law of the path integral of the gauge theory with finite gauge group.

## Main results

* `BordismB.finite_quotient_gaugeSetoid_outEnd`, `BordismB.finite_gauge_stabilizer`: a bordism
  has finitely many classes of flat bundles with a given restriction to the outgoing end, each
  with finitely many automorphisms.
* `BordismB.IsGluing.bundleIntegral_eq_bundleIntegral_bundleIntegral`: Fubini's theorem.
-/

open Set Function Manifold Topology MulAction FiniteGauge

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {G : Type*} [Group G]

/-- A bordism has finitely many classes of flat bundles with a given restriction to the outgoing
end, for a finite group. -/
theorem finite_quotient_gaugeSetoid_outEnd (W : BordismB M N) [Finite G]
    (τ : PathTransport N.carrier G) :
    Finite (Quotient (gaugeSetoid (Set.range W.outEnd)
      {ρ : PathTransport W.carrier G | ρ.comap W.outEnd = τ})) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) W.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) N.carrier
  exact finite_quotient_gaugeSetoid
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (m + 1)) W.carrier)
    W.outEnd τ _ fun _ hρ => hρ

/-- A flat bundle on a bordism has finitely many automorphisms, for a finite group. -/
theorem finite_gauge_stabilizer (W : BordismB M N) [Finite G] (B : Set W.carrier)
    (ρ : PathTransport W.carrier G) :
    Finite {k : W.carrier → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) W.carrier
  exact FiniteGauge.finite_gauge_stabilizer B ρ

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **Fubini's theorem for the flat bundles on a gluing.**  Let `X` be a gluing of the bordisms
`W₁` and `W₂` along `N`, let `G` be a finite group and `τ` a path transport on the outgoing end.
Let `F` be a function of a path transport on `W₁` and one on `W₂` which is invariant under the
pairs of gauge transformations which agree on `N` and are `1` on the outgoing end.  Then the
integral of `F`, of the two restrictions, over the flat bundles on `X` with restriction `τ` to
the outgoing end is the integral, over the flat bundles `ρ₂` on `W₂` with restriction `τ`, of
the integral of `F` over the flat bundles on `W₁` whose restriction to `N` is that of `ρ₂`. -/
theorem bundleIntegral_eq_bundleIntegral_bundleIntegral (h : IsGluing W₁ W₂ X j₁ j₂)
    [Finite G] (τ : PathTransport P.carrier G)
    (F : PathTransport W₁.carrier G → PathTransport W₂.carrier G → ℂ)
    (hF : ∀ (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
      (k₁ : W₁.carrier → G) (k₂ : W₂.carrier → G),
      ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd → ρ₂.comap W₂.outEnd = τ →
      (∀ y, k₁ (W₁.outEnd y) = k₂ (W₂.inEnd y)) → (∀ z, k₂ (W₂.outEnd z) = 1) →
      F (ρ₁.gauge k₁) (ρ₂.gauge k₂) = F ρ₁ ρ₂) :
    bundleIntegral (Set.range X.outEnd) {ρ | ρ.comap X.outEnd = τ}
        (fun ρ => F (ρ.comap h.left) (ρ.comap h.right)) =
      bundleIntegral (Set.range W₂.outEnd) {ρ₂ | ρ₂.comap W₂.outEnd = τ} fun ρ₂ =>
        bundleIntegral (Set.range W₁.outEnd) {ρ₁ | ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd}
          fun ρ₁ => F ρ₁ ρ₂ := by
  have hactX := coe_restriction_smul (G := G) X.outEnd τ
  have hact₂ := coe_restriction_smul (G := G) W₂.outEnd τ
  have hact₁ := fun b : {ρ₂ : PathTransport W₂.carrier G | ρ₂.comap W₂.outEnd = τ} =>
    coe_restriction_smul (G := G) W₁.outEnd (b.1.comap W₂.inEnd)
  rw [bundleIntegral_eq_finsum_orbit hactX, bundleIntegral_eq_finsum_orbit hact₂]
  have hin : ∀ b : {ρ₂ : PathTransport W₂.carrier G | ρ₂.comap W₂.outEnd = τ},
      bundleIntegral (Set.range W₁.outEnd) {ρ₁ | ρ₁.comap W₁.outEnd = b.1.comap W₂.inEnd}
        (fun ρ₁ => F ρ₁ b.1) = _ := fun b => bundleIntegral_eq_finsum_orbit (hact₁ b) _
  simp only [hin]
  have : Finite (orbitRel.Quotient (gaugeSubgroup G (Set.range X.outEnd))
      {ρ : PathTransport X.carrier G | ρ.comap X.outEnd = τ}) :=
    have := X.finite_quotient_gaugeSetoid_outEnd τ
    Finite.of_equiv _ (gaugeOrbitEquiv hactX)
  have hfub := finsum_orbit_fubini ℂ (h.gaugeExtend (G := G)) h.gaugeRestrict
    h.gaugeExtend_injective h.gaugeRestrict_surjective h.range_gaugeExtend (h.restrictRight τ)
    (fun _ _ => rfl) (h.glueEquiv τ)
    (fun b g₁ a₁ => Subtype.ext ?_)
    (fun a => have := X.finite_gauge_stabilizer (Set.range X.outEnd) a.1
      Finite.of_equiv _ (gaugeStabilizerEquiv hactX a).symm)
    (fun b => have := W₂.finite_gauge_stabilizer (Set.range W₂.outEnd) b.1
      Finite.of_equiv _ (gaugeStabilizerEquiv hact₂ b).symm)
    (fun ρ => F (ρ.1.comap h.left) (ρ.1.comap h.right)) ?_
    (gaugeOrbitRep hactX) (mk_gaugeOrbitRep hactX) (gaugeOrbitRep hact₂) (mk_gaugeOrbitRep hact₂)
    (fun b => gaugeOrbitRep (hact₁ b)) (fun b => mk_gaugeOrbitRep (hact₁ b))
  · rw [hfub]
    refine finsum_congr fun d => ?_
    congr 1
    refine finsum_congr fun e => ?_
    congr 2
    · exact h.glue_comap_left _ _ (gaugeOrbitRep (hact₁ (gaugeOrbitRep hact₂ d)) e).2
    · exact h.glue_comap_right _ _ (gaugeOrbitRep (hact₁ (gaugeOrbitRep hact₂ d)) e).2
  · -- the gluing bijection is equivariant
    change h.glue (a₁.1.gauge (g₁ : W₁.carrier → G)⁻¹) b.1 (g₁ • a₁).2 =
      (h.glue a₁.1 b.1 a₁.2).gauge (h.gaugeExtend g₁ : X.carrier → G)⁻¹
    refine (h.eq_glue ?_ ?_ (g₁ • a₁).2).symm
    · rw [PathTransport.comap_gauge, h.glue_comap_left]
      congr 1
      funext w
      change ((h.gaugeExtend g₁ : X.carrier → G) (j₁ w))⁻¹ = _
      rw [h.gaugeExtend_left]
      rfl
    · rw [PathTransport.comap_gauge, h.glue_comap_right]
      have e : (h.gaugeExtend g₁ : X.carrier → G)⁻¹ ∘ h.right = fun _ => 1 := by
        funext w
        change ((h.gaugeExtend g₁ : X.carrier → G) (j₂ w))⁻¹ = 1
        rw [h.gaugeExtend_right, inv_one]
      rw [e, PathTransport.gauge_one]
  · -- invariance of the integrand
    intro g a
    refine hF (a.1.comap h.left) (a.1.comap h.right) ((g : X.carrier → G)⁻¹ ∘ j₁)
      ((g : X.carrier → G)⁻¹ ∘ j₂) (h.comap_left_comap_outEnd a.1)
      ((h.comap_right_comap_outEnd a.1).trans a.2)
      (fun y => congrArg (g : X.carrier → G)⁻¹ (h.seam y)) fun z => ?_
    change (g : X.carrier → G)⁻¹ (j₂ (W₂.outCollar (halfLineMk 0, z))) = 1
    rw [h.outCollar_zero z]
    exact (g⁻¹).2 _ ⟨z, rfl⟩

end IsGluing

end BordismB
