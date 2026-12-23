/-
Surgery presentations that see given balls of a triple in given balls of the 3-sphere.
-/
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Bridge.Proofs.CGP.State.Value.Presentation
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.Bridge.Proofs.CGP.Torsion.ValueGluing
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ChartReading

/-!
# Surgery charts

A connected compatible triple whose class is not integral is surgery on a framed link of the
3-sphere that sees given disjoint balls about points of the graph in given disjoint balls, with
cores of non-integral class off the graph.

## Main results

* `Export.exists_surgery_of_ballCharts`
-/

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Export

open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB CGP

universe u

/-- Euclidean space of dimension three. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {T : InManifold (WeightModuleB r) o}

/-- A connected compatible triple with a class that is not integral is surgery on a framed link
which misses given disjoint balls of the sphere, carries them onto given balls about points of
the graph as their charts say, and has new cores off the graph on which the class is not
integral; the pole is off the link and goes off the graph unless it lies in one of the balls. -/
theorem exists_surgery_of_ballCharts
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r T w)
    (hw : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {l : ℕ} {φ : Fin l → E3 → M}
    (hφ : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ j) ∧ Injective (φ j) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (φ j))
    (h0 : ∀ j, φ j 0 ∈ T.support)
    (hstar : ∀ j, ∀ v ∈ closedBall (0 : E3) 4, φ j v ∈ T.support →
      ∀ s ∈ Icc (0 : ℝ) 1, φ j (s • v) ∈ T.support)
    (hφd : Pairwise (Disjoint on fun j => φ j '' closedBall 0 4))
    {k : Fin l → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hk : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (k j) ∧ Injective (k j) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) (k j))
    (hkd : Pairwise (Disjoint on fun j => k j '' closedBall 0 4)) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (c : Fin n → C(Circle, ↥(T.support)ᶜ)),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o g ∧
      (∀ i (a : ℝ) (z : Circle), Tendsto (fun ε : ℝ => g (Tb i (a, (ε : ℂ) * z)))
        (𝓝[>] 0) (𝓝 (c i z : M))) ∧
      (∀ i (m : ℤ), singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (c i)) w ≠ ((m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      (∀ j, ∀ v ∈ closedBall (0 : E3) 4, k j v ∈ L.complement ∧ g (k j v) = φ j v) ∧
      Knot.spherePole ∈ L.complement ∧
      ((∀ j, Knot.spherePole ∉ k j '' closedBall 0 4) → g Knot.spherePole ∉ T.support) := by
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  obtain ⟨X₀, e, he⟩ := exists_smallModel o
  have : ConnectedSpace X₀.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨R⟩ := P.diagram.exists_realisation
  obtain ⟨θ, hK, hθ, hY⟩ := exists_compatible_colouredTriple he P R
    (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  let G₀ := R.embedded (weightLabelling P.diagram.colouring) (P.isEmbeddingOn_comp e.symm)
    P.support_subset_nhd P.diagram.not_isFree_empty
  let Y : Canon.ColouredTriple r := ⟨X₀, G₀.1, G₀.2, θ⟩
  have hmem : ∀ y, y ∈ Y.graph.image ↔ e y ∈ P.graph.support := fun y => by
    rw [← hK, (EquivLike.injective e).mem_set_image]
  have hω : ∃ γ : C(Circle, ↥Y.graph.imageᶜ),
      ∀ m : ℤ, Y.omega (Canon.loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) := by
    obtain ⟨γ, hγ⟩ := hw
    refine ⟨⟨fun z => ⟨e.symm (γ z), fun h => (γ z).2 (hK.le ⟨_, h, e.apply_symm_apply _⟩)⟩,
      (e.symm.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩,
      fun m => ?_⟩
    rw [show Y.omega = θ from rfl, hθ _ γ fun z => (e.apply_symm_apply _).symm]
    exact hγ m
  -- the charts on the copy
  let φ₀ : Fin l → E3 → Y.manifold.carrier := fun j => e.symm ∘ φ j
  have hball : ∀ j, Y.IsBallChart (φ₀ j) := fun j =>
    { isLocalDiffeomorph := fun v =>
        ((hφ j).1 v).comp (hg := e.symm.isLocalDiffeomorph (φ j v))
      injective := (EquivLike.injective e.symm).comp (hφ j).2.1
      positive := fun v => by
        have h1 := (Manifold.Orientation.preserves_toOther_iff _ o _).2 (hφ j).2.2 v
        rw [Manifold.Orientation.toOther_euclidean] at h1
        exact Canon.PreservesOrientationAt.comp (he.symm_diffeomorph (φ j v)) h1
          (e.symm.mdifferentiable (by simp) _) (((hφ j).1 v).mdifferentiableAt (by simp))
      center_mem := (hmem _).2 (by simpa [φ₀] using h0 j)
      star := fun v hv hm s hs => (hmem _).2 (by
        simpa [φ₀] using hstar j v hv (by simpa [φ₀] using (hmem _).1 hm) s hs) }
  have hφd₀ : Pairwise (Disjoint on fun j => φ₀ j '' closedBall 0 4) := fun i j hij => by
    show Disjoint ((e.symm ∘ φ i) '' closedBall 0 4) ((e.symm ∘ φ j) '' closedBall 0 4)
    rw [image_comp, image_comp]
    exact Set.disjoint_image_of_injective (EquivLike.injective e.symm) (hφd hij)
  have hk' : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (k j) ∧ Injective (k j) ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3)
        (Canon.ManifoldOrientation.sphere 3) (k j) := fun j => by
    have h1 := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 (hk j).2.2
    rw [Manifold.Orientation.toOther_euclidean, Manifold.toOther_sphereOrientation] at h1
    exact ⟨(hk j).1, (hk j).2.1, h1⟩
  obtain ⟨F, τ, ψ, σ, hτ, hg, hoff, hcore, hballs, hpole⟩ :=
    Canon.ColouredTriple.exists_surgery_charts
      (fun X hc' _ => X.exists_surgery_isReadBy hc') Y inferInstance hY hω hball hφd₀ hk' hkd
  -- positive tubes
  choose ε hε using fun i => hg.tubes.exists_unit_eq_tubeSign i
  obtain ⟨τ', σ', -, hg', hpos, hσ'⟩ := hg.exists_positiveGluing hτ hε
  set o₀ := Manifold.Orientation.ofOther X₀.orientation
  have hg'' : F.toLink.IsSurgeryGluing o₀.toOther τ' ψ σ' := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have he' : o₀.Preserves o e := (Manifold.Orientation.preserves_toOther_iff o₀ o e).1
    (by rwa [Manifold.Orientation.toOther_ofOther])
  have hmap := (Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing hg'' hpos).comp_diffeomorph
    e he'
  have hσc : ∀ i, Continuous fun t => σ' i (t, 0) := fun i =>
    (continuous_iff_continuousAt.2 fun q =>
      (hg'.solid_localDiffeomorph i q).contMDiffAt.continuousAt).comp
      (continuous_id.prodMk continuous_const)
  choose γ hγ using fun i => Canon.exists_circleLoop (S := Y.graph.imageᶜ) (hσc i)
    (fun t => hg'.solid_periodic i t 0) fun t => by rw [hσ']; exact hoff i _
  let c : Fin F.numComponents → C(Circle, ↥(P.graph.support)ᶜ) := fun i =>
    ⟨fun z => ⟨e (γ i z), fun h => (γ i z).2 ((hmem _).2 h)⟩,
      (e.continuous.comp (continuous_subtype_val.comp (γ i).continuous)).subtype_mk _⟩
  refine ⟨F.numComponents, _, _, fun y => e (ψ y), c, hmap, fun i a z => ?_, fun i m => ?_,
    fun j v hv => ?_, ?_, fun h => ?_⟩
  · -- the core is the limit of the meridians
    obtain ⟨t, ht⟩ := Circle.exp_surjective z
    obtain ⟨s, rfl⟩ : ∃ s, t = 2 * π * s := ⟨t / (2 * π), by field_simp⟩
    have hz : (z : ℂ) = Canon.unitPoint s := by rw [← ht]; rfl
    have hlim : Tendsto (fun x : ℝ => e (σ' i (s, (x : ℂ) * Canon.unitPoint ((2 * π)⁻¹ * a))))
        (𝓝[>] 0) (𝓝 (c i z : M)) := by
      have hcz : (c i z : M) = e (σ' i (s, 0)) := by
        rw [← ht]
        exact congrArg e (hγ i s)
      rw [hcz]
      have hlin : Tendsto (fun x : ℝ => (s, (x : ℂ) * Canon.unitPoint ((2 * π)⁻¹ * a)))
          (𝓝[>] 0) (𝓝 (s, (0 : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (by simp))
        exact continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
      exact ((e.continuous.continuousAt.comp
        (hg'.solid_localDiffeomorph i (s, 0)).contMDiffAt.continuousAt).tendsto).comp hlin
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine congrArg e ((hg'.gluing i s ((2 * π)⁻¹ * a) x hx).trans (congrArg ψ ?_))
    rw [hz, Knot.toSphereThree_eq_stereoInv]
    rfl
  · -- its class is not integral
    rw [← hθ (γ i) (c i) fun _ => rfl]
    intro hm
    have hint : θ (Canon.loopHomologyClass (γ i)) ∈ Canon.integralDegrees :=
      Canon.mem_integralDegrees.2 ⟨m, hm⟩
    rcases Int.units_eq_one_or (ε i) with h | h
    · refine hcore i (γ i) (fun t => ?_) hint
      rw [hγ, hσ', h]
      simp
    · refine hcore i ((γ i).comp ⟨fun z => z⁻¹, continuous_inv⟩) (fun t => ?_) ?_
      · show (γ i (Circle.exp (2 * π * t))⁻¹ : Y.manifold.carrier) = _
        rw [← Circle.exp_neg, ← mul_neg, hγ, hσ', h]
        simp
      · rw [Canon.loopHomologyClass_inv, map_neg]
        exact neg_mem hint
  · obtain ⟨h1, h2⟩ := hballs j v hv
    refine ⟨?_, (congrArg e h2).trans (e.apply_symm_apply _)⟩
    show k j v ∈ (Knot.Link.carrier _)ᶜ
    rw [← Knot.sphereImage_eq_carrier_ofPeriodOne F.toLink (Equiv.refl _)]
    exact h1
  · show Knot.spherePole ∈ (Knot.Link.carrier _)ᶜ
    rw [← Knot.sphereImage_eq_carrier_ofPeriodOne F.toLink (Equiv.refl _),
      Knot.spherePole_eq_northPole]
    exact F.toLink.northPole_notMem_sphereImage
  · rw [← hmem, Knot.spherePole_eq_northPole]
    exact hpole fun j hj => h j (by rwa [Knot.spherePole_eq_northPole])

end Export

end
