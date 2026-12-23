/-
The Euler structures as a torsor on which the Chern class is twice the coordinate.
-/
import Canon.Bridge.Proofs.EulerStructure.CopyQuotient
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChargeParity
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChernClass.Main
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Torsor
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel

/-!
# The Chern class is twice a coordinate of the torsor

One surgery gluing in space is fixed.  The Chern class of a structure is read from the charge of
its field there, and the charges of two structures differ by twice the coefficients on the
meridians of their difference in first homology.

## Main results

* `ConjectureProofs.GPPV.chernClass_exists_equiv`
-/

open AlgebraicTopology FundamentalGroup Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The class of a closed curve is the Hurewicz class of its based loop. -/
theorem circleClass_eq_loopClass (γ : C(Circle, M)) :
    circleClass γ = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (γ 1)
      (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk (circleLoop γ)))) := by
  rw [circleClass, ← symm_loopChain,
    cycleClass_loopChain (representsLoop_fromPath (circleLoop γ) γ fun _ => rfl)]
  rfl

/-- **The Chern class from the charge on a fixed gluing.**  On a framed link of space with a
gluing onto `M`, with meridian classes `μ`, the class of the structure of a field with charge `k`
is `∑ (k i - 1) μ i`. -/
theorem chernClass_eq_sum_of_hasCharge [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {ch : Euler M → H1 M} (hch : ∀ σ h, HasChargeClass o σ h ↔ h = ch σ)
    {f : Canon.singularHomology 1 M →+ H1 M}
    (hf : ∀ γ : C(Circle, M), f (Canon.loopHomologyClass γ) = circleClass γ)
    {F : Canon.SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
    {s : Fin F.numComponents → ℝ × ℂ → M} (hF : F.toLink.HasTubeFramings τ F.framingNumber)
    {μ : Fin F.numComponents → H1 M}
    (hμ : ∀ i (γ : C(Circle, ↥F.toLink.imageᶜ)) (γ' : C(Circle, M)),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) F.toLink.image (F.curve i) univ γ →
      (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) → μ i = circleClass γ')
    {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) {k : Fin F.numComponents → ℤ}
    (hk : F.toLink.HasCharge o.toOther τ ψ s (fieldOf hu) k) :
    ch (SmoothEulerStructure.mk u hu) = ∑ i, (k i - 1) • μ i := by
  obtain ⟨m, L, T, φ, k₀, h, hh, hval⟩ := exists_isChargeChernClass_hasSumValue o hu hf
  rw [← (hch _ h).1 ⟨m, L, T, φ, k₀, hh⟩]
  refine eq_of_forall_character fun χ => ?_
  choose β hβ using fun i => QuotientAddGroup.mk_surjective (χ (μ i))
  have hlift : F.IsMeridianLift ψ ((double.comp χ).comp f) fun i => 2 * β i :=
    fun i γ γ' hγ hγ' => (double_apply_loop hf χ ((hβ i).trans (congrArg χ
      (hμ i γ γ' hγ hγ')))).symm
  rw [(hval χ).unique ⟨F, τ, ψ, s, k, _, hF, hk, hlift, rfl⟩, map_sum, chargeSum,
    QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ← hβ, ← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- **The structures are a torsor on which the Chern class is twice the coordinate.** -/
theorem chernClass_exists_equiv (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) {ch : Euler M → H1 M}
    (hch : ∀ σ h, HasChargeClass o σ h ↔ h = ch σ) :
    ∃ δ : Euler M ≃ H1 M, ∀ σ, ch σ = 2 • δ σ := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  have := pathConnectedSpace_of_connected (M := M)
  obtain ⟨f, hf⟩ := exists_otherHom (M := M)
  -- the torsor
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 3) (M := M)
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, hcan⟩ := SmoothEulerStructure.exists_isCanonical_vadd o hT
  -- a base structure and the gluing
  obtain ⟨S₁, -⟩ := δ.surjective 0
  obtain ⟨⟨u₁, hu₁⟩, rfl⟩ := Quotient.exists_rep S₁
  obtain ⟨F, τ, ψ, s, -, -, -, k₁, hF, hk₁, -, -⟩ := exists_chargeStructure_hasCharge o hu₁
  choose γ hγ using fun i => hk₁.1.tubes.exists_isMeridianLoop i
  let μ : Fin F.numComponents → H1 M := fun i =>
    circleClass ((Canon.SpatialFramedLink.exteriorInSpace hk₁.1).comp (γ i))
  have hμ : ∀ i (γ₁ : C(Circle, ↥F.toLink.imageᶜ)) (γ₁' : C(Circle, M)),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) F.toLink.image (F.curve i) univ γ₁ →
      (∀ z, γ₁' z = ψ (Canon.toSphereThree (γ₁ z))) → μ i = circleClass γ₁' := by
    intro i γ₁ γ₁' h₁ h₁'
    rw [show γ₁' = (Canon.SpatialFramedLink.exteriorInSpace hk₁.1).comp γ₁ from
        ContinuousMap.ext fun z => (h₁' z).trans rfl, ← hf]
    refine (hf _).symm.trans (congrArg f ?_)
    exact ((Canon.singularHomologyMap_loopHomologyClass _ _).symm.trans
      (congrArg _ (Export.loopHomologyClass_meridian_eq hk₁.1.tubes i (hγ i) h₁))).trans
        (Canon.singularHomologyMap_loopHomologyClass _ _)
  let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  -- differences
  have hdiff : ∀ S : Euler M, ∀ S' : Euler M, ∃ g : H1 M,
      ch S = ch S' + 2 • g ∧ δ S = g + δ S' := by
    intro S S'
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep S
    obtain ⟨⟨u', hu'⟩, rfl⟩ := Quotient.exists_rep S'
    obtain ⟨k, hk⟩ := hk₁.1.exists_hasCharge (fieldOf hu)
    obtain ⟨k', hk'⟩ := hk₁.1.exists_hasCharge (fieldOf hu')
    obtain ⟨m, hm, hv⟩ := (hcan (SmoothEulerStructure.mk u hu)).exists_vadd_eq_of_hasCharge
      (hcan (SmoothEulerStructure.mk u' hu')) X (Diffeomorph.refl (𝓡 3) M ∞) F τ ψ s hF
      u hu rfl u' hu' rfl hk hk' μ fun i γ₁ γ₁' h₁ h₁' => by
        refine (hμ i γ₁ γ₁' h₁ h₁').trans ?_
        exact circleClass_eq_loopClass _
    refine ⟨∑ j, m j • μ j, ?_, ?_⟩
    · show ch (SmoothEulerStructure.mk u hu) = ch (SmoothEulerStructure.mk u' hu') + _
      rw [chernClass_eq_sum_of_hasCharge hch hf hF hμ hu hk,
        chernClass_eq_sum_of_hasCharge hch hf hF hμ hu' hk', Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hm j, two_nsmul, show k' j + 2 * m j - 1 = (k' j - 1) + (m j + m j) by ring,
        add_zsmul, add_zsmul]
    · rw [vadd_vadd] at hv
      exact (Topology.CWComplex.EulerStructure.existsUnique_vadd_eq e₀ _).unique rfl hv.symm
  obtain ⟨g₁, hg₁⟩ := exists_two_smul_of_hasChargeClass hM o _ _
    ((hch (SmoothEulerStructure.mk u₁ hu₁) _).2 rfl)
  refine ⟨δ.trans (Equiv.addRight (g₁ - δ (SmoothEulerStructure.mk u₁ hu₁))), fun σ => ?_⟩
  obtain ⟨g, hg, hδ⟩ := hdiff σ (SmoothEulerStructure.mk u₁ hu₁)
  show ch σ = 2 • (δ σ + (g₁ - δ (SmoothEulerStructure.mk u₁ hu₁)))
  rw [hg, hg₁, hδ, ← smul_add]
  congr 1
  abel

end ConjectureProofs.GPPV
