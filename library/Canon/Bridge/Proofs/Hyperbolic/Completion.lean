import Canon.Bridge.Proofs.Hyperbolic.Developing
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Hyperbolic.Completion
import Canon.Lemmas.Hyperbolic.Detour
import Canon.Lemmas.Hyperbolic.DevelopedLength
import Canon.Lemmas.Topology.OrbitMetric

/-!
# Metric completions in the two models

A deformed structure is completed by a complete structure when its developed points are dense in
the orbit space and its path distance is the distance of the orbits. The completion in the sense
of `Hyperbolic.IsMetricCompletion` follows.

## Main results

* `Hyperbolic.CompleteStructure.exists_emetricSpace`: the distance of a complete structure is a
  complete metric for the topology of the space.
* `Hyperbolic.DevelopingPair.exists_isMetricCompletion_ofOther`: the metric completion of a
  developed structure.
-/

noncomputable section

open Set Topology
open scoped ENNReal unitInterval

namespace Hyperbolic

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

namespace CompleteStructure

/-- Two points lie over one point of the space exactly when they lie in one orbit. -/
theorem proj_eq_proj_iff_exists (S : CompleteStructure X) (p q : UpperHalfSpace) :
    S.proj p = S.proj q ↔ ∃ γ : S.Γ, γ • p = q := by
  change S.homeomorph.symm _ = S.homeomorph.symm _ ↔ _
  rw [S.homeomorph.symm.injective.eq_iff, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ⁻¹, inv_smul_smul γ q⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ⁻¹, inv_smul_smul γ p⟩

/-- The distance of a complete structure is the distance of orbits. -/
theorem hyperbolicEDist_proj_eq_iInf (S : CompleteStructure X) (p q : UpperHalfSpace) :
    S.developingPair.hyperbolicEDist (S.proj p) (S.proj q) = ⨅ γ : S.Γ, edist p (γ.1 q) := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.isometry⟩
  refine iInf_eVariationOn_lift_eq_iInf_edist_smul (Γ := S.Γ) (π := S.proj)
    S.proj_eq_proj_iff_exists (fun a b => ?_) p q
  obtain ⟨-, -, c, -, hc⟩ := exists_path_eVariationOn_le a b
  exact ⟨c, hc⟩

/-- The distance of a complete structure is a complete metric giving the topology. -/
theorem exists_emetricSpace (S : CompleteStructure X) :
    ∃ m : EMetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
      @CompleteSpace X m.toUniformSpace ∧
      ∀ x y, @edist X m.toEDist x y = S.developingPair.hyperbolicEDist x y := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.isometry⟩
  obtain ⟨m, ht, -, hc, hdist, -⟩ := OrbitMetric.exists_metricSpace_of_homeomorph
    (fun c r => ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩)
    (fun (g : S.Γ) p h => Subtype.ext (S.free g g.2 p h)) S.homeomorph
  refine ⟨m.toEMetricSpace, ht, hc, fun x y => ?_⟩
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨q, rfl⟩ := S.proj_surj y
  have : Nonempty S.Γ := ⟨1⟩
  rw [S.hyperbolicEDist_proj_eq_iInf, edist_dist,
    show @dist X m.toDist (S.proj p) (S.proj q) = ⨅ g : S.Γ, dist (g • p) q from hdist p q,
    ENNReal.ofReal_iInf, ← (Equiv.inv S.Γ).iInf_comp]
  refine iInf_congr fun g => ?_
  rw [← edist_dist]
  show edist (g⁻¹ • p) q = _
  rw [← edist_smul_left g, smul_inv_smul]
  rfl

end CompleteStructure

namespace DevelopingPair

/-- The distance of the changed pair is the path distance of the pair. -/
theorem hyperbolicEDist_ofOther (S : CompleteStructure X)
    (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) (p q : UpperHalfSpace) :
    (ofOther S D).hyperbolicEDist (S.proj p) (S.proj q) =
      D.pathEDist (UpperHalfSpace.toOther p) (UpperHalfSpace.toOther q) := by
  refine le_antisymm (le_iInf fun δ => le_iInf fun c => ?_)
    (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_)
  · obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    refine iInf_le_of_le ⟨fun t => UpperHalfSpace.toOther.symm (c t),
      UpperHalfSpace.toOther.symm.continuous.comp c.continuous⟩ (iInf_le_of_le ?_
      (iInf_le_of_le ?_ (le_of_eq ?_)))
    · show S.proj (UpperHalfSpace.toOther.symm (c 0)) = _
      rw [c.source, IsometryEquiv.symm_apply_apply]
    · show S.proj (UpperHalfSpace.toOther.symm (c 1)) = _
      rw [c.target, otherGroupEquiv_smul, IsometryEquiv.symm_apply_apply]
      exact ((S.proj_eq_proj_iff_exists q _).2 ⟨γ, rfl⟩).symm
    · show eVariationOn (fun t => UpperHalfSpace.toOther.symm
        (D.developingMap (UpperHalfSpace.toOther (UpperHalfSpace.toOther.symm (c t))))) univ = _
      simp only [IsometryEquiv.apply_symm_apply]
      exact eVariationOn.comp_isometry UpperHalfSpace.toOther.symm.isometry _ _
  · obtain ⟨γ₀, h0'⟩ := (S.proj_eq_proj_iff_exists (a 0) p).1 h0
    obtain ⟨γ₁, h1'⟩ := (S.proj_eq_proj_iff_exists q (a 1)).1 h1.symm
    let c : Path (UpperHalfSpace.toOther p)
        (otherGroupEquiv S.Γ (γ₀ * γ₁) • UpperHalfSpace.toOther q) :=
      { toFun := fun t => UpperHalfSpace.toOther (γ₀.1 (a t))
        continuous_toFun :=
          UpperHalfSpace.toOther.continuous.comp (γ₀.1.continuous.comp a.continuous)
        source' := congrArg UpperHalfSpace.toOther h0'
        target' := by
          rw [otherGroupEquiv_smul, ← h1']
          rfl }
    refine iInf_le_of_le (otherGroupEquiv S.Γ (γ₀ * γ₁)) (iInf_le_of_le c (le_of_eq ?_))
    show eVariationOn (fun t => D.developingMap (UpperHalfSpace.toOther (γ₀.1 (a t)))) univ = _
    simp only [← otherGroupEquiv_smul, D.map_smul]
    rw [eVariationOn.comp_isometry (D.holonomy (otherGroupEquiv S.Γ γ₀)).isometry]
    exact (eVariationOn.comp_isometry UpperHalfSpace.toOther.symm.isometry _ _).symm

/-- The metric completion of a developed structure: if its developed points are dense in the orbit
space of a complete structure and its path distance is the distance of the orbits, then the
developing map induces a dense distance-preserving map. -/
theorem exists_isMetricCompletion_ofOther (S : CompleteStructure X) (S' : CompleteStructure Z)
    (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ))
    (hdense : DenseRange fun p => Quotient.mk
      (MulAction.orbitRel (otherGroup S'.Γ) Canon.UpperHalfSpace3) (D.developingMap p))
    (hdist : ∀ p q, D.pathEDist p q =
      ⨅ γ : otherGroup S'.Γ, edist (D.developingMap p) (γ • D.developingMap q)) :
    ∃ f : X → Z,
      IsMetricCompletion (ofOther S D).hyperbolicEDist S'.developingPair.hyperbolicEDist f ∧
        ∀ p, f (S.proj p) = S'.proj ((ofOther S D).dev p) := by
  have key : ∀ p q, (ofOther S D).hyperbolicEDist (S.proj p) (S.proj q) =
      S'.developingPair.hyperbolicEDist (S'.proj ((ofOther S D).dev p))
        (S'.proj ((ofOther S D).dev q)) := fun p q => by
    rw [hyperbolicEDist_ofOther, hdist, S'.hyperbolicEDist_proj_eq_iInf,
      ← (otherGroupEquiv S'.Γ).toEquiv.iInf_comp]
    refine iInf_congr fun γ => ?_
    rw [← UpperHalfSpace.toOther.isometry.edist_eq, ← otherGroupEquiv_smul, ofOther_dev,
      ofOther_dev, IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply]
    rfl
  obtain ⟨m, htop, hc, hm⟩ := S'.exists_emetricSpace
  choose s hs using S.proj_surj
  let f : X → Z := fun x => S'.proj ((ofOther S D).dev (s x))
  have hf : ∀ p, f (S.proj p) = S'.proj ((ofOther S D).dev p) := fun p => by
    refine @edist_eq_zero.1 ?_
    rw [hm, ← key, hs]
    exact le_antisymm (((hyperbolicEDist_ofOther S D p p).trans_le
      (iInf_le_of_le 1 (iInf_le_of_le ((Path.refl (UpperHalfSpace.toOther p)).cast rfl
        (one_smul _ _)) (le_of_eq (eVariationOn.constant_on (by
          rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
          rfl))))))) bot_le
  refine ⟨f, ⟨m, hm, hc, ?_, fun x y => ?_⟩, hf⟩
  · rw [htop]
    refine ((S'.otherHomeomorph.symm.surjective.denseRange).comp hdense
      S'.otherHomeomorph.symm.continuous).mono ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨S.proj (UpperHalfSpace.toOther.symm p), ?_⟩
    rw [hf, Function.comp_apply, eq_comm, Homeomorph.symm_apply_eq,
      CompleteStructure.otherHomeomorph_proj, ofOther_dev, IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply]
  · exact (key (s x) (s y)).symm.trans (by rw [hs, hs])

end DevelopingPair

end Hyperbolic

end
