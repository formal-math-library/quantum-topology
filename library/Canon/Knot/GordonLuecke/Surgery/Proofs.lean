/-
The surgery theorem of Gordon and Luecke: proof.
-/
import Canon.Knot.GordonLuecke.Surgery.Statements
import Canon.Bridge.Proofs.Knot.HalvedTube
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Knot.GordonLuecke.Proofs

/-!
# Proof of the surgery theorem

The tube of the statement is only a topological embedding of the solid torus.  Halved in
thickness it extends to an open embedding of `S¹ × ℂ`, and the result of the surgery does not
change, so that the theorem for such tubes applies.
-/

open Set Metric Topology

namespace Knot

/-- If a space homeomorphic to a space `N` is the result of Dehn surgery along an embedded solid
torus with slope `p μ + q λ`, then `N` is, in the other part of the library, the result of surgery with the
same slope along the solid torus of half the thickness. -/
theorem isDehnSurgery_halved {X W N : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace W] [TopologicalSpace N]
    {ν : Circle × closedBall (0 : ℂ) 1 → X} {p q : ℤ}
    (hW : Manifold3.IsDehnSurgeryAlong ν p q W) (hpq : IsCoprime p q) (e : W ≃ₜ N) :
    Canon.IsDehnSurgery (ν ∘ Manifold3.solidTorusShrink) (Canon.Slope.ofCoprime p q hpq) N := by
  obtain ⟨hν, hopen, -, c, hc, hfill⟩ := hW
  obtain ⟨j, g₁, hg⟩ := hfill.exists_gluing
  obtain ⟨g, rfl⟩ : ∃ g, g₁ = fun _ => g :=
    ⟨g₁ 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  set τ := ν ∘ Manifold3.solidTorusShrink with hτdef
  have hτ : Canon.IsTube τ := isTubeBridge_comp_solidTorusShrink hν hopen
  have hA : Canon.knotExterior τ = (τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
    congrArg compl (iUnion_const _)
  let ε : Canon.knotExterior τ ≃ₜ ↥(τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := Homeomorph.setCongr hA
  let bt := hτ.isTubeFamily.boundaryTorus ()
  obtain ⟨j', hj⟩ := hg.exists_shrink hν hopen (fun u => Circle.norm_coe (u ^ p)) hc
    (c' := fun u => ε (bt (Canon.torusCurve p q u))) fun _ => rfl
  obtain ⟨hjc, hgc, -, hcov, hint, hbd, hmer⟩ := hj
  have hbt : IsEmbedding bt :=
    IsEmbedding.of_comp ((hτ.isEmbedding.continuous.comp
      Canon.SolidTorus.continuous_boundaryMap).subtype_mk _) continuous_subtype_val
      (hτ.isEmbedding.comp (Canon.SolidTorus.continuous_boundaryMap.isClosedEmbedding
        Canon.SolidTorus.boundaryMap_injective).isEmbedding)
  have hT : ε '' range bt = Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
    rw [← range_comp]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, Circle.norm_coe t.2, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, hy⟩
      exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), Subtype.ext hy⟩
  have hjT : (e ∘ j' ∘ ε) '' range bt = e '' (j' '' (Subtype.val ⁻¹'
      (τ '' {x | ‖(x.2 : ℂ)‖ = 1}))) := by
    rw [image_comp, image_comp, hT]
  have hr : range (e ∘ j' ∘ ε) = e '' range j' := by rw [range_comp e, ε.surjective.range_comp]
  have hr' := range_comp e (g ∘ Manifold3.solidTorusHalf)
  have hcov' : range j' ∪ range (g ∘ Manifold3.solidTorusHalf) = univ := by
    simpa only [iUnion_const] using hcov
  have hgl : Manifold3.IsDehnFillingGluing (e ∘ j' ∘ ε)
      (fun _ : Unit => e ∘ g ∘ Manifold3.solidTorusHalf) (fun _ => range bt)
      (fun _ u => bt (Canon.torusCurve p q u)) := by
    refine ⟨e.isClosedEmbedding.comp (hjc.comp ε.isClosedEmbedding),
      fun _ => e.isClosedEmbedding.comp (hgc 0),
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
      fun _ u => congrArg e (hmer 0 u)⟩
    · rw [iUnion_const, hr, hr', ← image_union, hcov', image_univ, e.surjective.range_eq]
    · rw [hr, hr', ← image_inter e.injective, hjT]
      exact congrArg _ (hint 0)
    · rw [image_comp e, hjT]
      exact congrArg _ (hbd 0)
  exact ⟨hτ.isTubeFamily, e ∘ j' ∘ ε, _, hgl.isDehnFillingBy (fun _ => hbt) (fun _ => rfl)
    (fun _ _ => rfl) fun _ => Canon.Slope.ofCoprime_isRepresentedBy hpq rfl⟩

section

-- the scalar instances on `ℂ` under which the statement is read
attribute [local instance 10000] NormedField.toNormedCommRing

/-- Surgery along a slope other than the meridian of a knot that gives back the 3-sphere is
possible on the unknot only.

Route: the tube is halved, which does not change the surgery, by
`Manifold3.IsDehnFillingGluing.exists_shrink` and `Knot.isDehnSurgery_halved`; the slope
`p μ + q λ` with `q ≠ 0` is not the meridian by `Canon.Slope.ofCoprime_eq_meridian_iff`; then the
theorem for tubes with an open collar is
`Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved`, whose route is that
of Gordon and Luecke.  Gabai's thin position is
`Canon.GordonLuecke.SurgeryPair.exists_isThin_moved`, his lemma on levels without trivial arcs is
`Canon.GordonLuecke.SurgeryPair.exists_goodLevels`, Parry's theorem on graphs with faces of all
types is
`Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_periodic_type_not_uniform_region`, the
combinatorial dichotomy is
`Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_scharlemannCycle`, and a Scharlemann
cycle gives torsion by `Canon.GordonLuecke.SurgeryPair.isEmpty_scharlemannCycle`.  Departures: the
cyclic surgery theorem is not used, since the slope `1 / n` may have any `n ≠ 0`; topological
tubes stand for smooth ones. -/
theorem coarseEquivalent_unknot_of_isDehnSurgeryAlong_homeomorph_sphere_proved
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (p q : ℤ) (hq : q ≠ 0) (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgeryAlong ν p q W)
    (hS : Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    CoarseEquivalent K sphereUnknot := by
  obtain ⟨e⟩ := hS
  have hpq : IsCoprime p q := hW.2.2.1
  exact Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved
    (isTubeBridge_comp_solidTorusShrink hW.1 hW.2.1) (tubeCore_comp_solidTorusShrink hν.2.1)
    (fun h => hq ((Canon.Slope.ofCoprime_eq_meridian_iff hpq).1 h))
    (isDehnSurgery_halved hW hpq e) (Homeomorph.refl _)

end

end Knot
