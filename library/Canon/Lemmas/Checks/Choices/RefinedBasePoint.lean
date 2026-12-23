/-
The refined invariants of a 3-manifold do not depend on the base point or the base frame.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.ReshetikhinTuraev.Refined.RootNormalisation

/-!
# Refined invariants, base points and base frames

A class in `H¹(M; G)` is given by a homomorphism from the fundamental group at a base point to the
abelian group `G`, and a generalised spin structure by a homomorphism from the fundamental group of
the frame bundle at a base frame.  A path to another base point, or to another base frame, carries
it to a homomorphism there.  Both have the same values on the meridians of a surgery, so they give
the same invariants.
-/

open CategoryTheory MonoidalCategory FundamentalGroup
open scoped Manifold ContDiff

namespace Checks

variable {G : Type*} [CommGroup G] {n : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The value of a class on a meridian stays when a path moves the base point. -/
theorem isMeridianClassValue_comp_mulEquivOfPath_iff {M : Type*} [TopologicalSpace M] {x₀ x₁ : M}
    (p : Path x₁ x₀) (h : FundamentalGroup M x₀ →* G)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : Knot.Tube L) (i : Fin n) (a : G) :
    Kirby.IsMeridianClassValue (h.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) g T i a ↔
      Kirby.IsMeridianClassValue h g T i a := by
  constructor
  · rintro ⟨γ, u, hγ, hu, ha⟩
    exact ⟨γ, _, hγ, (representsLoop_mulEquivOfPath_iff p).2 hu, ha⟩
  · rintro ⟨γ, u, hγ, hu, ha⟩
    refine ⟨γ, (fundamentalGroupMulEquivOfPath p).symm u, hγ,
      (representsLoop_mulEquivOfPath_iff p).1 ?_, ?_⟩
    · rwa [MulEquiv.apply_symm_apply]
    · exact (congrArg h (MulEquiv.apply_symm_apply _ u)).trans ha

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

/-- The value of a generalised spin structure on a meridian stays when a path moves the base
frame. -/
theorem isMeridianValue_iff_of_eq_comp_mulEquivOfPath [ConnectedSpace M]
    {p₀ p₁ : Manifold.OrientedFrameBundle o} (q : Path p₁ p₀) {c : G}
    {σ : Manifold.GeneralisedSpinStructure o p₀ c} {σ' : Manifold.GeneralisedSpinStructure o p₁ c}
    (hσ : σ'.1 = σ.1.comp (fundamentalGroupMulEquivOfPath q).toMonoidHom)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : Knot.Tube L) (i : Fin n) (a : G) :
    σ'.IsMeridianValue g T i a ↔ σ.IsMeridianValue g T i a := by
  have e (v : FundamentalGroup (Manifold.OrientedFrameBundle o) p₀) :
      σ'.1 ((fundamentalGroupMulEquivOfPath q).symm v) = σ.1 v := by
    rw [hσ]
    exact congrArg σ.1 (MulEquiv.apply_symm_apply _ v)
  have r {v : FundamentalGroup (Manifold.OrientedFrameBundle o) p₀}
      {γ : C(Circle, Manifold.OrientedFrameBundle o)} (hv : RepresentsLoop v γ) :
      RepresentsLoop ((fundamentalGroupMulEquivOfPath q).symm v) γ := by
    rwa [← representsLoop_mulEquivOfPath_iff q, MulEquiv.apply_symm_apply]
  constructor
  · rintro ⟨⟨q₀, σ₀, h₀, γ, γ', hγ, hγ', hu, u', hu'⟩, H⟩
    refine ⟨⟨q₀, σ₀, h₀, γ, γ', hγ, hγ', hu, _, (representsLoop_mulEquivOfPath_iff q).2 hu'⟩,
      fun q₀ σ₀ h₀ γ γ' hγ hγ' u u' hu hu' => ?_⟩
    rw [← e, H q₀ σ₀ h₀ γ γ' hγ hγ' u _ hu (r hu')]
  · rintro ⟨⟨q₀, σ₀, h₀, γ, γ', hγ, hγ', hu, u', hu'⟩, H⟩
    refine ⟨⟨q₀, σ₀, h₀, γ, γ', hγ, hγ', hu, _, r hu'⟩,
      fun q₀ σ₀ h₀ γ γ' hγ hγ' u u' hu hu' => ?_⟩
    rw [hσ]
    exact H q₀ σ₀ h₀ γ γ' hγ hγ' u _ hu ((representsLoop_mulEquivOfPath_iff q).2 hu')

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
  (deg : TensorCat.SimpleClass C → G) (D : k)

/-- The refined invariants of a 3-manifold with a class stay when a path moves the base point. -/
theorem isTuraevNormalisedCohomologyRefinement_comp_mulEquivOfPath_iff {x₀ x₁ : M} (p : Path x₁ x₀)
    (h : FundamentalGroup M x₀ →* G) (z : k) :
    FurtherTheory.IsTuraevNormalisedCohomologyRefinement k θ deg D o
        (h.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) z ↔
      FurtherTheory.IsTuraevNormalisedCohomologyRefinement k θ deg D o h z := by
  simp only [FurtherTheory.IsTuraevNormalisedCohomologyRefinement,
    isMeridianClassValue_comp_mulEquivOfPath_iff]

/-- The refined invariants of a 3-manifold with a generalised spin structure stay when a path moves
the base frame. -/
theorem isTuraevNormalisedSpinRefinement_iff_of_eq_comp_mulEquivOfPath [ConnectedSpace M]
    {p₀ p₁ : Manifold.OrientedFrameBundle o} (q : Path p₁ p₀) {c : G}
    {σ : Manifold.GeneralisedSpinStructure o p₀ c} {σ' : Manifold.GeneralisedSpinStructure o p₁ c}
    (hσ : σ'.1 = σ.1.comp (fundamentalGroupMulEquivOfPath q).toMonoidHom) (z : k) :
    FurtherTheory.IsTuraevNormalisedSpinRefinement k θ deg D σ' z ↔
      FurtherTheory.IsTuraevNormalisedSpinRefinement k θ deg D σ z := by
  simp only [FurtherTheory.IsTuraevNormalisedSpinRefinement,
    isMeridianValue_iff_of_eq_comp_mulEquivOfPath q hσ]

end Checks
