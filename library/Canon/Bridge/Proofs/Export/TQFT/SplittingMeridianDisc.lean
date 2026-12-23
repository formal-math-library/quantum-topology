/-
Meridian discs of the standard handlebody from proper discs of the first handlebody of a splitting.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.NearbyDisc
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SplittingPush
import Canon.Manifold3.EssentialDisc

/-!
# Meridian discs from proper discs of a splitting

A properly embedded disc of the closed first handlebody of a Heegaard splitting, bounded by a
curve of the surface, is pushed below a level of the collar of the standard handlebody, where it
is replaced by a meridian disc of that collar.

## Main results

* `Export.exists_isMeridianDisc_of_isProperDisc`
* `Export.bicollar_height_of_raise`: the heights of a collar of the standard handlebody that
  raises to the collar of the splitting.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Export

open Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : WRT.HeegaardSplitting oF g)

/-- A proper disc of the closed first handlebody bounded by a curve of the surface gives a
meridian disc of that curve in the standard handlebody. -/
theorem exists_isMeridianDisc_of_isProperDisc [T2Space F] [CompactSpace F]
    (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hec : ∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
      (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))))
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (γ : SimpleClosedCurve (𝓡 2) F) (D : Set SphereThree)
    (hD : Manifold3.IsProperDisc
      (X := ((s.upper : Set SphereThree)ᶜ : Set SphereThree)) (Subtype.val ⁻¹' D))
    (hDH : D ⊆ (s.upper : Set SphereThree)ᶜ)
    (hDγ : D ∩ ((s.lower : Set SphereThree) ∪ s.upper)ᶜ =
      (fun p => s.bicollar (p, 0)) '' γ.range) :
    ∃ d : openUnitDisc → standardHandlebodyUnion [g], IsMeridianDisc hc γ d := by
  classical
  let a : openUnitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  obtain ⟨j, hj, hjr, hjb⟩ := s.exists_push e hec a rfl
  obtain ⟨f, hf, hfr, hfb⟩ := hD
  let zero : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let D₀ : ℂ → standardHandlebodyUnion [g] := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then j (f ⟨z, hz⟩) else j (f zero)
  have hD₀ : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), D₀ z = j (f ⟨z, hz⟩) := fun z hz => dif_pos hz
  have hcont : ContinuousOn D₀ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (j.continuous.comp hf.continuous).congr fun z => (hD₀ z z.2).symm
  have hinj : InjOn D₀ (sphere 0 1) := fun z hz w hw h => by
    have h' := h
    rw [hD₀ z (sphere_subset_closedBall hz), hD₀ w (sphere_subset_closedBall hw)] at h'
    exact congrArg Subtype.val (hf.injective (hj h'))
  suffices hrim : c '' (γ.range ×ˢ {a}) ⊆ D₀ '' sphere 0 1 from
    (exists_meridianDisc_subset hc oF.toOther γ a isOpen_univ (fun _ _ _ _ => mem_univ _) hcont
      hinj (fun _ _ => mem_univ _) (fun z hz => hD₀ z hz ▸ hjr.subset (mem_range_self _))
      hrim).imp fun _ h => h.1
  rintro _ ⟨⟨p, t⟩, ⟨hp, rfl : t = a⟩, rfl⟩
  have hsurf : s.bicollar (p, 0) ∈ D ∩ ((s.lower : Set SphereThree) ∪ s.upper)ᶜ :=
    hDγ.ge ⟨p, hp, rfl⟩
  have hm : s.bicollar (p, 0) ∈ (s.upper : Set SphereThree)ᶜ := hDH hsurf.1
  have hbd : (⟨_, hm⟩ : ((s.upper : Set SphereThree)ᶜ : Set SphereThree)) ∈
      f '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [← hfb, image_preimage_eq_range_inter, hfr, s.boundary_closedLower, ← preimage_inter]
    exact hsurf
  obtain ⟨z, hz, hze⟩ := hbd
  refine ⟨z, mem_sphere_zero_iff_norm.2 hz, ?_⟩
  rw [hD₀ z z.2, Subtype.coe_eta, hze]
  exact hjb p 0 hm a (by norm_num) le_rfl (by norm_num [a])

/-- A collar of the standard handlebody that raises to the collar of the splitting reads the
upper half of the heights as the heights `-2 (1 - t)` of the two-sided collar. -/
theorem bicollar_height_of_raise (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hec : ∀ q, e (c (Canon.Skein.raise q)) = s.collar (Skein.OtherBridge.fromThickening q))
    (p : F) (t : openUnitInterval) (ht : 1 / 2 < (t : ℝ)) :
    (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))) := by
  let u : openUnitInterval := ⟨2 * (t : ℝ) - 1, by
    show (0 : ℝ) < _; linarith, by show _ < (1 : ℝ); linarith [t.2.2]⟩
  have hu : (u : ℝ) = 2 * t - 1 := rfl
  have hr : Canon.Skein.raise (p, u) = (p, t) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (1 + (u : ℝ)) / 2 = t
    rw [hu]; ring
  rw [← hr, hec]
  refine congrArg (fun z => s.bicollar (p, z)) ?_
  show -1 / (1 + Real.exp (Skein.OtherBridge.lineHeight u)) = -2 * (1 - (t : ℝ))
  have h1 : (0 : ℝ) < u := u.2.1
  have h2 : (u : ℝ) < 1 := u.2.2
  rw [Skein.OtherBridge.lineHeight, Real.exp_log (div_pos h1 (sub_pos.2 h2)), hu]
  field_simp [sub_ne_zero.2 (show (1 : ℝ) ≠ 2 * t - 1 by linarith)]
  ring

end Export
