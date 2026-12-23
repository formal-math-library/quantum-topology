/-
The standard four-holed sphere as a model of a four-holed piece.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceTransfer
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.LegoGraph.Witnesses.FourHoledSphere

/-!
# The standard four-holed sphere as a model

A disc with `k` separated holes has type `(0, k + 1, 0)`, so the standard four-holed sphere is
parametrised by the model disc with three holes.  A chart of a four-holed piece of a marking,
restricted to the standard four-holed sphere, is a model of the piece.

## Main results

* `BordismPresentation.Markings.isOfType_holedDisc`: the type of a disc with holes.
* `BordismPresentation.Markings.exists_isParam_fourHoled`: the parametrisation.
* `BordismPresentation.Markings.isInnerModel_of_pieceChart`: a chart is a model.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open Surface

noncomputable section

namespace BordismPresentation.Markings

/-- A disc of radius `R` without separated discs of radius `1 / 2` inside it has type
`(0, k + 1, 0)`, where `k` is their number. -/
theorem isOfType_holedDisc {R : ℝ} {a : Finset ℂ} (hR : 0 < R)
    (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : ∀ z ∈ a, ∀ w ∈ a, z ≠ w → 1 < ‖z - w‖) :
    IsOfType (Planar.holedDisc R a) 0 (a.card + 1) 0 := by
  set c : Fin a.card → ℂ := fun i => (a.equivFin.symm i : ℂ) / R with hc
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (R : ℂ) hR0 with he
  have hcfg : Skein.IsHoleConfiguration c fun _ => 1 / (2 * R) := by
    refine ⟨fun i => ⟨by positivity, closedBall_subset_ball' ?_⟩, fun i j hij => ?_⟩
    · have h := hin _ (a.equivFin.symm i).2
      rw [dist_eq_norm, sub_zero, hc, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      rw [div_add_div _ _ (by positivity) hR.ne', div_lt_one (by positivity)]
      nlinarith
    · refine closedBall_disjoint_closedBall ?_
      have h := hdisj _ (a.equivFin.symm i).2 _ (a.equivFin.symm j).2
        fun e => hij (a.equivFin.symm.injective (Subtype.ext e))
      rw [dist_eq_norm, hc, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
        div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) hR]
      nlinarith [mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 4 * R * R)]
  have himg : e '' Skein.discWithHoles c (fun _ => 1 / (2 * R)) = Planar.holedDisc R a := by
    have hball : ∀ (x : ℂ) (r : ℝ), e '' ball x r = ball (R * x) (R * r) ∧
        e '' closedBall x r = closedBall (R * x) (R * r) := fun x r => by
      constructor <;> ext z <;> obtain ⟨w, rfl⟩ := e.surjective z <;>
        rw [e.injective.mem_set_image] <;>
        simp [he, dist_eq_norm, ← mul_sub, abs_of_pos hR, mul_lt_mul_iff_right₀ hR,
          mul_le_mul_iff_right₀ hR]
    rw [Skein.discWithHoles, image_sdiff e.injective, image_iUnion, (hball _ _).2]
    simp only [fun i => (hball (c i) (1 / (2 * R))).1]
    rw [mul_zero, mul_one, show R * (1 / (2 * R)) = 1 / 2 by field_simp]
    rw [Planar.holedDisc]
    refine congrArg (closedBall (0 : ℂ) R \ ·) (Set.ext fun z => ?_)
    simp only [mem_iUnion, hc, mul_div_cancel₀ _ hR0, exists_prop]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, (a.equivFin.symm i).2, hi⟩,
      fun ⟨x, hx, hz⟩ => ⟨a.equivFin ⟨x, hx⟩, by rwa [Equiv.symm_apply_apply]⟩⟩
  exact (Skein.isOfType_discWithHoles hcfg).of_homeomorph
    ((e.image _).trans (Homeomorph.setCongr himg))

/-- The standard four-holed sphere is parametrised by the model disc with three holes. -/
theorem exists_isParam_fourHoled : ∃ Φ, GenusZero.IsParam FusionWitness.eSurface 3 Φ := by
  refine GenusZero.exists_isParam FusionWitness.eSurface (n := 4) ?_ (by norm_num)
  have h := isOfType_holedDisc (R := 4) (a := Planar.fourHoles) (by norm_num)
    (by simp [Planar.fourHoles]; norm_num) (by simp [Planar.fourHoles]; norm_num)
  rw [show Planar.fourHoles.card + 1 = 4 by norm_num [Planar.fourHoles]] at h
  exact h.of_homeomorph (Homeomorph.setCongr FusionWitness.carrier_eq.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {U : Set S} {φ : ℂ → S}

/-- The interior of the standard four-holed sphere. -/
theorem compl_boundary_sphere4 : ((𝓡∂ 2).boundary FusionWitness.Sphere4)ᶜ =
    Subtype.val ⁻¹' Planar.openHoledDisc 4 Planar.fourHoles := by
  rw [FusionWitness.boundary_eq, FusionWitness.inner_eq]
  ext p
  simp

/-- A chart of a four-holed piece of a marking, restricted to the standard four-holed sphere, is
a model of the piece. -/
theorem isInnerModel_of_pieceChart
    (hφ : IsPieceChart X (outer M U) (M.points ∪ X.markedPoints) 4 Planar.fourHoles φ)
    (hU : φ '' Planar.openHoledDisc 4 Planar.fourHoles = U) :
    IsInnerModel FusionWitness.eSurface M U fun p : FusionWitness.Sphere4 => φ p := by
  obtain ⟨hc, hi, hcut, ho, hC, hV⟩ := hφ
  set π : FusionWitness.Sphere4 → S := fun p => φ p with hπ
  have hsub : Planar.openHoledDisc 4 Planar.fourHoles ⊆ FusionWitness.sphere4.carrier :=
    FusionWitness.inner_eq ▸ FusionWitness.sphere4.inner_subset_carrier
  have himg : π '' ((𝓡∂ 2).boundary FusionWitness.Sphere4)ᶜ = U := by
    rw [compl_boundary_sphere4, hπ, ← image_image φ Subtype.val,
      Subtype.image_preimage_coe, inter_eq_right.2 hsub, hU]
  -- the boundary circles
  have hcirc : ∀ d : Set FusionWitness.Sphere4, IsBoundaryCircle (𝓡∂ 2) d →
      ∃ k, d = Subtype.val ⁻¹' sphere (FusionWitness.sphere4.centre k)
        (FusionWitness.sphere4.radius k) := by
    rintro d ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := FusionWitness.sphere4.mem_boundary.1 hp
    exact ⟨k, FusionWitness.sphere4.connectedComponentIn_boundary hk⟩
  have hmem : ∀ k, sphere (FusionWitness.sphere4.centre k) (FusionWitness.sphere4.radius k) ∈
      Planar.circles 4 Planar.fourHoles :=
    fun k => FusionWitness.circles_eq.symm.subset (mem_range_self k)
  refine ⟨⟨?_, ?_, himg.symm ▸ hU ▸ hcut, ?_, ?_, ?_, ?_, ?_, ?_⟩, himg⟩
  · exact (FusionWitness.carrier_eq.symm ▸ hc).comp_continuous continuous_subtype_val
      fun p => p.2
  · rw [compl_boundary_sphere4]
    exact fun p hp q hq h => Subtype.ext (hi hp hq h)
  · intro y hy
    have hy' : (y : ℂ) ∈ Planar.openHoledDisc 4 Planar.fourHoles :=
      compl_boundary_sphere4.subset hy
    have hval : EqOn (π ∘ FusionWitness.lift) φ (Planar.openHoledDisc 4 Planar.fourHoles) :=
      fun z hz => congrArg φ (FusionWitness.val_lift (hsub hz))
    have hopen : IsOpen (Planar.openHoledDisc 4 Planar.fourHoles) :=
      FusionWitness.inner_eq ▸ FusionWitness.sphere4.isOpen_inner
    exact ⟨FusionWitness.lift, y, _, hopen, hy', FusionWitness.continuousOn_lift.mono hsub,
      FusionWitness.injOn_lift.mono hsub, FusionWitness.lift_val y,
      FusionWitness.preservesOrientationAt_lift (FusionWitness.inner_eq.symm.subset hy'),
      (ho _ hy').congr (eventuallyEq_of_mem (hopen.mem_nhds hy') hval).symm⟩
  · exact (finite_range _).subset fun d hd => (hcirc d hd).imp fun k hk => hk.symm
  · intro d hd
    obtain ⟨k, rfl⟩ := hcirc d hd
    obtain ⟨γ, hγ, hr⟩ :=
      isSimpleClosedCurve_sphere _ (FusionWitness.sphere4.radius_pos k)
    have hm : ∀ u, γ u ∈ FusionWitness.sphere4.carrier := fun u =>
      FusionWitness.sphere4.sphere_subset_carrier k (hr.subset (mem_range_self u))
    refine ⟨codRestrict γ _ hm, hγ.codRestrict _ hm, ?_⟩
    ext p
    simp [← hr]
  · intro d hd p hp q hq h
    obtain ⟨k, rfl⟩ := hcirc d hd
    exact Subtype.ext ((hC _ (hmem k)).1 hp hq h)
  · intro d hd
    obtain ⟨k, rfl⟩ := hcirc d hd
    rw [hπ, ← image_image φ Subtype.val, Subtype.image_preimage_coe,
      inter_eq_right.2 (FusionWitness.sphere4.sphere_subset_carrier k)]
    exact (hC _ (hmem k)).2
  · exact fun p hp => hV hp

end BordismPresentation.Markings
