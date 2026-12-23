import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs

/-!
# The twist and the flip of the standard annulus

In the annulus every angle profile that rises by one full turn between the radii `1 / 4` and `1`
gives a map isotopic to the Dehn twist.  The flip exchanges the thin twists at the two circles,
both of which have such profiles; hence twist and flip commute in the mapping class group.
-/

noncomputable section
open Set ExtendedSurface ModularFunctor
open scoped Real

namespace StandardSurfaceConstruction

namespace Relations

/-- The closed ring of radii `1 / 4` and `1` is the plane model of the annulus. -/
theorem room_annulus : Room 2 0 (1 / 4) 1 := by
  refine ⟨by norm_num, by norm_num, by simp, fun z hz => ⟨?_, fun j hj => ?_⟩⟩
  · simpa [ctr] using hz.2
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp at hj
    · norm_num [ctr, modelCentre, modelRadius] at hz ⊢
      linarith [hz.1]

/-- A linear rise by one turn over an interval contained in `[a, b]` is a profile on `[a, b]`. -/
theorem isProfile_ramp {a b c d : ℝ} (hac : a ≤ c) (hd : 0 < d) (hcb : c + d ≤ b) :
    IsProfile a b 1 fun r => 2 * π * clamp ((r - c) / d) := by
  refine ⟨by unfold clamp; fun_prop, fun r hr => ?_, fun r hr => ?_⟩
  · have h : (r - c) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp [clamp, le_trans (min_le_right _ _) h]
  · have h : 1 ≤ (r - c) / d := by rw [le_div_iff₀ hd]; linarith
    simp [clamp, h]

/-- The full profile and both thin profiles of the annulus live on `[1 / 4, 1]`. -/
theorem isProfile_annulus :
    IsProfile (1 / 4) 1 1 (fullProfile 2 0) ∧ IsProfile (1 / 4) 1 1 (thinProfile 2 0) ∧
      IsProfile (1 / 4) 1 1 (thinProfile 2 1) := by
  have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
  refine ⟨?_, ?_, ?_⟩
  · exact isProfile_ramp (by norm_num [lo, hr]) (by norm_num [hr]) (by norm_num [lo, hr])
  · have h : thinProfile 2 0 = fun r => 2 * π * clamp ((r - (1 - dlt 2)) / dlt 2) :=
      funext fun r => if_pos rfl
    rw [h]
    exact isProfile_ramp (by norm_num [dlt, hr]) (by norm_num [dlt, hr]) (by norm_num)
  · have h : thinProfile 2 1 = fun r => 2 * π * clamp ((r - modelRadius 2) / dlt 2) :=
      funext fun r => if_neg (by decide)
    rw [h]
    exact isProfile_ramp (by norm_num [hr]) (by norm_num [dlt, hr]) (by norm_num [dlt, hr])

end Relations

/-- On a standard annulus with its seams there are a Dehn twist and a flip; the flip is an
involution, commutes with the twist and comes from a rotation of the triangulation. -/
theorem annRel2 : IsotopyLaws → ProfEx → ProfFacts → RotEx → RotTwist → AnnRel2 := by
  intro laws profEx profFacts rotEx rotTwist S Sm hSm
  obtain ⟨full, thin₀, thin₁⟩ := Relations.isProfile_annulus
  obtain ⟨ρ, hρ⟩ := rotEx 2 S two_pos
  obtain ⟨⟨t, ht, -⟩, huniq⟩ := profEx 2 S.Q 0 _ _ 1 _ Relations.room_annulus full
  obtain ⟨⟨u, hu, -⟩, -⟩ := profEx 2 S.Q 0 _ _ 1 _ Relations.room_annulus thin₀
  obtain ⟨⟨v, hv, -⟩, -⟩ := profEx 2 S.Q 0 _ _ 1 _ Relations.room_annulus thin₁
  have hv' : Conj S.Q v (rotAbout (ctr 2 (finRotate 2 0)) (thinProfile 2 (finRotate 2 0))) := by
    have hc : ctr 2 1 = ctr 2 0 := by simp [ctr, modelCentre]
    rwa [show finRotate 2 0 = 1 by decide, hc]
  have hswap := rotTwist 2 S ρ u v 0 hρ hu hv'
  have equiv := laws.1 S.Q.toExtendedSurface S.Q.toExtendedSurface
  refine ⟨⟨Quot.mk _ t, ⟨t, rfl, fun x => (ht x).trans ((profFacts 2 0).2.2.2.1 _)⟩, Quot.mk _ ρ,
    ⟨ρ, rfl, hρ.boundary, fun j => by simpa [hSm] using hρ.seam j⟩⟩, ?_, ?_, ρ, hρ, rfl⟩
  · exact (laws.2.2.2 _ _ _ ρ ρ).trans (Quot.sound (laws.2.1 _ _ _ _ hρ.iterate))
  refine (laws.2.2.2 _ _ _ ρ t).trans (Eq.trans ?_ (laws.2.2.2 _ _ _ t ρ).symm)
  refine Quot.sound (equiv.trans (laws.2.2.1 _ _ _ _ _ _ _ (equiv.refl ρ) (huniq _ t v thin₁ ht hv))
    (equiv.trans (laws.2.1 _ _ _ _ fun x => ?_)
      (laws.2.2.1 _ _ _ _ _ _ _ (equiv.symm (huniq _ t u thin₀ ht hu)) (equiv.refl ρ))))
  exact (hswap x).symm

end StandardSurfaceConstruction
