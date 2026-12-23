/-
Proofs of the existence of complete hyperbolic 3-manifolds of finite volume.
-/
import Canon.Hyperbolic.CompleteManifold.Statements
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Hyperbolic.UpperHalfSpaceVolume

/-!
# Existence of complete hyperbolic 3-manifolds of finite volume: proofs

The example is the orbit space of the congruence subgroup of level `2 + i` of the Picard group.
It acts freely and properly discontinuously and a set of finite volume meets every orbit.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Hyperbolic

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group is a complete
hyperbolic 3-manifold of finite volume.

Route: the text cites no result and gives no proof; the example is the Picard congruence quotient,
complete by `ManifoldStructure.completeSpace_ofCovering` and of finite volume by
`ManifoldStructure.hasFiniteVolume_ofCovering` with `Picard.volume_coverSet_lt_top`. -/
theorem exists_complete_finiteVolume_proved :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsCompleteOfFiniteVolume := by
  obtain ⟨M, t, S, h1, h2, -⟩ := exists_isCompleteOfFiniteVolume
  exact ⟨M, t, S, h1, h2⟩

/-- The path distance of that manifold is a metric that induces its topology.

Route: the text cites no result and gives no proof; to the Picard congruence quotient,
`ManifoldStructure.exists_metricSpace` adds the metric, through
`ManifoldStructure.nhds_metrized_eq`. -/
theorem exists_complete_finiteVolume_metricSpace_proved :
    ∃ (M : Type) (t : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsCompleteOfFiniteVolume ∧
        ∃ m : MetricSpace M, (∀ x y : M, ENNReal.ofReal (m.dist x y) = S.pathEDist x y) ∧
          m.toUniformSpace.toTopologicalSpace = t :=
  exists_isCompleteOfFiniteVolume

/-- The projection onto that manifold is a local isometry whose fibres are the orbits of the
group, and the group has a fundamental domain of finite volume.

Route: the text cites no result and gives no proof; the projection of the Picard congruence
structure is `CompleteStructure.proj`, an isometric covering by
`CompleteStructure.isIsometricCovering_proj`, and `CompleteStructure.exists_fundamentalDomain`
gives the fundamental domain; `UpperHalfSpace.map_hyperbolicMeasure` carries both to the model of
the statement. -/
theorem exists_complete_quotient_finiteVolume_proved :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsComplete ∧
        ∃ (Γ : Subgroup (Equiv.Perm _root_.UpperHalfSpace)) (p : _root_.UpperHalfSpace → M)
          (F : Set _root_.UpperHalfSpace),
          Γ ≤ _root_.UpperHalfSpace.isometryGroup ∧
            Continuous p ∧ Function.Surjective p ∧ (∀ x y, p x = p y ↔ ∃ γ ∈ Γ, y = γ x) ∧
            S.IsLocalIsometry p ∧
            IsFundamentalDomain Γ F _root_.UpperHalfSpace.hyperbolicMeasure ∧
            _root_.UpperHalfSpace.hyperbolicMeasure F < ∞ := by
  obtain ⟨X, t, S, D, hD, hfin, hcov⟩ := exists_completeStructure_of_picard
  have := S.manifoldStructure.t2Space
  have := S.manifoldStructure.secondCountableTopology
  obtain ⟨F, hFm, hF1, -, hFv⟩ := S.exists_fundamentalDomain hD hcov
  -- the change of coordinates between the two models of hyperbolic 3-space
  let u : _root_.UpperHalfSpace ≃ UpperHalfSpace :=
    { toFun := fun b => upperHalfSpaceIsometryEquiv.symm ⟨b.coe, b.last_pos⟩
      invFun := fun q =>
        ⟨(upperHalfSpaceIsometryEquiv q).1, (upperHalfSpaceIsometryEquiv q).2⟩
      left_inv := fun b => by
        refine _root_.UpperHalfSpace.ext ?_
        exact congrArg Subtype.val (upperHalfSpaceIsometryEquiv.apply_symm_apply _)
      right_inv := fun q => upperHalfSpaceIsometryEquiv.symm_apply_apply q }
  have hdist : ∀ x y, dist (u x) (u y) = _root_.UpperHalfSpace.hyperbolicDist x y :=
    fun x y => upperHalfSpaceIsometryEquiv.symm.dist_eq _ _
  have hu : Continuous u := upperHalfSpaceIsometryEquiv.symm.continuous.comp
    (continuous_induced_dom.subtype_mk _)
  have hmeas : Measure.map u _root_.UpperHalfSpace.hyperbolicMeasure =
      UpperHalfSpace.hyperbolicVolume :=
    _root_.UpperHalfSpace.map_hyperbolicMeasure u (fun b => Complex.ext rfl rfl) fun b => rfl
  have hum : Measurable u := by
    have : BorelSpace _root_.UpperHalfSpace := ⟨by
      change MeasurableSpace.comap _root_.UpperHalfSpace.coe inferInstance =
        @borel _ (TopologicalSpace.induced _root_.UpperHalfSpace.coe inferInstance)
      rw [borel_comap, BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin 3))]⟩
    exact hu.measurable
  let j : (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* Equiv.Perm _root_.UpperHalfSpace :=
    { toFun := fun g => (u.trans g.toEquiv).trans u.symm
      map_one' := Equiv.ext fun b => u.symm_apply_apply b
      map_mul' := fun g h => Equiv.ext fun b =>
        congrArg (fun q => u.symm (g q)) (u.apply_symm_apply (h (u b))).symm }
  have hj : ∀ g b, u (j g b) = g (u b) := fun g b => u.apply_symm_apply _
  have horbit : ∀ b, ∃! γ : S.Γ.map j, γ • b ∈ u ⁻¹' F := fun b => by
    obtain ⟨g, hg, huniq⟩ := hF1 (u b)
    have hg' : u (j g b) ∈ F := (hj g b).symm ▸ hg
    refine ⟨⟨j g, Subgroup.mem_map_of_mem j g.2⟩, hg', ?_⟩
    rintro ⟨_, g', hg'Γ, rfl⟩ h
    have h' : g' (u b) ∈ F := hj g' b ▸ h
    exact Subtype.ext (congrArg j (congrArg Subtype.val (huniq ⟨g', hg'Γ⟩ h')))
  refine ⟨X, t, _, S.pathConnectedSpace_carrier,
    (S.isCompleteOfFiniteVolume_ofCovering hD hfin hcov).1, S.Γ.map j, fun b => S.proj (u b),
    u ⁻¹' F, ?_, S.proj_isQuotientCoveringMap.continuous.comp hu,
    S.proj_isQuotientCoveringMap.surjective.comp u.surjective, fun x y => ⟨fun h => ?_, ?_⟩,
    fun a => ?_, IsFundamentalDomain.mk' (hum hFm).nullMeasurableSet horbit, ?_⟩
  · rintro _ ⟨g, -, rfl⟩ x y
    rw [← hdist, ← hdist, hj, hj, g.dist_eq]
  · obtain ⟨g, hg⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h.symm
    exact ⟨j g, Subgroup.mem_map_of_mem j g.2, u.injective ((hj g x).trans hg).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    change S.proj (u x) = S.proj (u (j g x))
    rw [hj]
    exact (S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨⟨g, hg⟩, rfl⟩).symm
  · let a' : Space 3 := (⟨a.coe, a.last_pos⟩ : HalfSpaceModel 2)
    obtain ⟨φ, hφ, hs, hev⟩ := S.exists_chart_proj a'
    have hc : Continuous fun b : _root_.UpperHalfSpace =>
        ((⟨b.coe, b.last_pos⟩ : HalfSpaceModel 2) : Space 3) :=
      continuous_induced_dom.subtype_mk _
    refine ⟨φ, hφ, IsometryEquiv.refl _, ?_⟩
    filter_upwards [hc.continuousAt.eventually hev,
      (S.proj_isQuotientCoveringMap.continuous.comp hu).continuousAt.eventually
        (φ.open_source.mem_nhds hs)] with b h1 h2
    exact ⟨h2, h1⟩
  · rw [← Measure.map_apply hum hFm, hmeas]
    exact hFv.trans_lt hfin

end Hyperbolic
