/-
Tests of quasi-Fuchsian surface subgroups.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic.Sanity
import Canon.Hyperbolic.QuasiFuchsian.Sanity
import Canon.Hyperbolic.SurfaceSubgroups
import Canon.Lemmas.Hyperbolic.AccidentalParabolic
import Canon.Lemmas.Hyperbolic.SurfaceSubgroupExamples
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Canon.Lemmas.Topology.NotHomeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Quasi-Fuchsian surface subgroups: tests

The orbit space of a Fuchsian surface group has such a subgroup, with limit set a geometric
circle.  Hyperbolic space has none, no such subgroup reverses orientation, and the quasi-Fuchsian
group of the sphere with three punctures is not one; nor is a discrete group of a closed surface
with a parabolic curve, whose limit set is no Jordan curve.  For a closed manifold, the setting of
the source, such a subgroup is a surface group inside the fundamental group and is never all of it.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Hyperbolic.SurfaceSubgroupsSanity

open AccidentalParabolic QuasiFuchsianExamples SurfaceSubgroupExamples

/-- The orbit space of a Fuchsian group of genus `g` at least two has a quasi-Fuchsian surface
subgroup, the whole deck group, with limit set the extended real line. -/
theorem exists_surfaceSubgroup {g : ℕ} (hg : 2 ≤ g) :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X)
      (H : S.QuasiFuchsianSurfaceSubgroup),
      H.toSubgroup = S.Γ ∧ Nonempty (S.Γ ≃* SurfaceGroup g) ∧
        limitSet H.toSubgroup = realCircle := by
  obtain ⟨H, he, hs, hq, hL⟩ := QuasiFuchsianSanity.exists_isQuasiFuchsian_surfaceGroup hg
  obtain ⟨e⟩ := he
  have hfree : ∀ f ∈ H, ∀ p : UpperHalfSpace, f p = p → f = 1 := by
    intro f hf p hp
    have hfin := isOfFinOrder_of_apply_eq_self hq.properlyDiscontinuous hf hp
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    let e' : H ≃* PresentedGroup {Surface.surfaceRelator g} :=
      e.trans (QuotientGroup.congr _ _ (MulEquiv.refl _) (by
        simp [Surface.surfaceRelator, SurfaceGroup.relator, commutatorElement_def]))
    have h1 : e' ⟨f, hf⟩ = 1 := by
      refine Surface.eq_one_of_pow_eq_one_surfaceRelator hg (Nat.pos_iff_ne_zero.1 hk) ?_
      rw [← map_pow, show (⟨f, hf⟩ : H) ^ k = 1 from Subtype.ext hpow, map_one]
    exact congrArg Subtype.val ((map_eq_one_iff e' e'.injective).1 h1)
  exact ⟨_, inferInstance, orbitStructure H hfree hq.properlyDiscontinuous,
    ⟨H, le_rfl, hq, hs⟩, rfl, ⟨e⟩, hL⟩

/-- Hyperbolic space itself has no quasi-Fuchsian surface subgroup. -/
theorem isEmpty_trivialStructure :
    IsEmpty trivialStructure.QuasiFuchsianSurfaceSubgroup :=
  ⟨fun H => by
    have h : H.toSubgroup = ⊥ := le_bot_iff.1 H.le_Γ
    have : Finite H.toSubgroup := by rw [h]; infer_instance
    exact QuasiFuchsianSanity.not_isQuasiFuchsian_of_finite _ H.isQuasiFuchsian⟩

/-- A quasi-Fuchsian surface subgroup preserves orientation, also when the manifold is not
orientable. -/
theorem le_orientationPreserving (X : Type) [TopologicalSpace X] (S : CompleteStructure X)
    (H : S.QuasiFuchsianSurfaceSubgroup) : H.toSubgroup ≤ orientationPreserving :=
  H.isQuasiFuchsian.le_orientationPreserving

/-- The group of the sphere with three punctures, quasi-Fuchsian with limit set the extended real
line, is not a quasi-Fuchsian surface subgroup: its surface is not closed. -/
theorem toSubgroup_ne_sanovGroup (H : sanovStructure.QuasiFuchsianSurfaceSubgroup) :
    H.toSubgroup ≠ sanovGroup := by
  intro h
  obtain ⟨g, hg, ⟨e⟩⟩ := H.isSurfaceGroup
  rw [h] at e
  have h1 : Nat.card (SurfaceGroup g →* Multiplicative (ZMod 2)) =
      Nat.card (sanovGroup →* Multiplicative (ZMod 2)) :=
    Nat.card_congr
      { toFun := fun φ => φ.comp e.toMonoidHom
        invFun := fun φ => φ.comp e.symm.toMonoidHom
        left_inv := fun φ => MonoidHom.ext fun x => by simp
        right_inv := fun φ => MonoidHom.ext fun x => by simp }
  rw [IsSurfaceGroupSanity.card_hom_zmod_two] at h1
  have h2 := card_hom_sanovGroup_le
  have h3 : 2 ^ (2 * 2) ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- A closed surface group of covering transformations that preserve orientation need not be
quasi-Fuchsian.  The deck group of the manifold here is one: two tori with one puncture, put
together along the punctures.  Its limit set has the extended real line as a proper part. -/
theorem toSubgroup_ne_accidentalGroup :
    IsSurfaceGroup accidentalGroup ∧ accidentalGroup ≤ orientationPreserving ∧
      ∀ H : accidentalStructure.QuasiFuchsianSurfaceSubgroup, H.toSubgroup ≠ accidentalGroup :=
  ⟨isSurfaceGroup_accidentalGroup,
    accidentalGroup_le_picard.trans (map_le_orientationPreserving _), fun H h =>
      not_isSimpleClosedCurve_limitSet (h ▸ H.isQuasiFuchsian.isSimpleClosedCurve_limitSet)⟩

/-- The group of the sphere with three punctures is quasi-Fuchsian. -/
theorem isQuasiFuchsian_sanovGroup : IsQuasiFuchsian sanovGroup := by
  refine ⟨map_le_orientationPreserving _, finite_sanovGroup,
    limitSet_sanovGroup ▸ isSimpleClosedCurve_realCircle, fun g hg p hp => ?_⟩
  rw [limitSet_sanovGroup] at hp ⊢
  exact component_eq_of_real (im_eq_zero_of_moebius_mem (sanovGroup_le_modularGroup hg)) hp

/-- A surface subgroup is determined by its group of isometries. -/
theorem toSubgroup_injective {X : Type} [TopologicalSpace X] (S : CompleteStructure X) :
    Function.Injective (CompleteStructure.QuasiFuchsianSurfaceSubgroup.toSubgroup (S := S)) := by
  rintro ⟨H, _, _, _⟩ ⟨H', _, _, _⟩ (rfl : H = H')
  rfl

/-- The limit set of the deck group of a compact orbit space is the whole sphere. -/
theorem limitSet_eq_univ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (S : CompleteStructure X) : limitSet S.Γ = Set.univ := by
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le LimitSetSanity.base
  have hfin : ∀ w : ℂ, (w : OnePoint ℂ) ∈ limitSet S.Γ := by
    intro w
    rw [LimitSetSanity.coe_mem_limitSet_iff, Metric.mem_closure_iff]
    intro ε hε
    have hE : 0 < Real.exp D := Real.exp_pos D
    set p := UpperHalfSpace.mk w (ε / (2 * Real.exp D)) (by positivity) with hp
    obtain ⟨g, hg⟩ := hD p
    refine ⟨_, ⟨g.1, g.2, rfl⟩, ?_⟩
    have h : dist (g.1 LimitSetSanity.base).coords p.coords ≤ p.t * (Real.exp D - 1) := by
      refine (HalfSpaceAux.dist_prod_le_rawDist _ p.z (g.1 LimitSetSanity.base).t_pos p.t_pos).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 ?_) _) p.t_pos.le)
      rw [show HalfSpaceAux.rawDist (g.1 LimitSetSanity.base).z (g.1 LimitSetSanity.base).t
        p.z p.t = dist (g.1 LimitSetSanity.base) p from rfl, dist_comm]
      exact hg
    have h0 : dist ((w, (0 : ℝ)) : ℂ × ℝ) p.coords = p.t := by
      simp [Prod.dist_eq, hp, UpperHalfSpace.coords, abs_of_pos hε, abs_of_pos hE]
      positivity
    have ht : p.t * Real.exp D = ε / 2 := by
      rw [show p.t = ε / (2 * Real.exp D) from rfl]
      field_simp
    calc dist ((w, (0 : ℝ)) : ℂ × ℝ) (g.1 LimitSetSanity.base).coords
        ≤ dist ((w, (0 : ℝ)) : ℂ × ℝ) p.coords +
            dist (g.1 LimitSetSanity.base).coords p.coords := dist_triangle_right _ _ _
      _ ≤ p.t + p.t * (Real.exp D - 1) := by rw [h0]; gcongr
      _ = ε / 2 := by rw [← ht]; ring
      _ < ε := half_lt_self hε
  refine Set.eq_univ_of_univ_subset ?_
  rw [← OnePoint.denseRange_coe.closure_range]
  exact closure_minimal (Set.range_subset_iff.2 hfin) LimitSetSanity.isClosed_limitSet

/-- For a closed manifold a surface subgroup is a proper subgroup of the deck group. -/
theorem toSubgroup_ne_Γ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (S : CompleteStructure X) (H : S.QuasiFuchsianSurfaceSubgroup) : H.toSubgroup ≠ S.Γ := by
  intro h
  obtain ⟨γ, hγ, hr⟩ := H.isQuasiFuchsian.isSimpleClosedCurve_limitSet
  rw [h, limitSet_eq_univ] at hr
  let e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (hγ.toHomeomorphOfSurjective (Set.range_eq_univ.1 hr)).trans
      (onePointEquivSphereOfFinrankEq (by simp))
  exact (Circle.isEmpty_homeomorph_prod_sphere PUnit.{1}).false
    ((Homeomorph.punitProd Circle).trans e)

/-- For a closed manifold the source's notion comes back: a surface subgroup gives a surface
group inside the fundamental group, other than the whole of it. -/
theorem exists_subgroup_fundamentalGroup (X : Type) [TopologicalSpace X] [CompactSpace X]
    (S : CompleteStructure X) (H : S.QuasiFuchsianSurfaceSubgroup) (x : X) :
    ∃ K : Subgroup (FundamentalGroup X x), IsSurfaceGroup K ∧ K ≠ ⊤ := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup x
  refine ⟨(H.toSubgroup.subgroupOf S.Γ).map e.symm.toMonoidHom, ?_, ?_⟩
  · obtain ⟨g, hg, ⟨f⟩⟩ := H.isSurfaceGroup
    exact ⟨g, hg, ⟨((e.symm.subgroupMap _).symm.trans
      (Subgroup.subgroupOfEquivOfLe H.le_Γ)).trans f⟩⟩
  · intro h
    refine toSubgroup_ne_Γ X S H (le_antisymm H.le_Γ fun y hy => ?_)
    have hy' := (h ▸ Subgroup.mem_top (e.symm ⟨y, hy⟩) :
      e.symm ⟨y, hy⟩ ∈ (H.toSubgroup.subgroupOf S.Γ).map e.symm.toMonoidHom)
    obtain ⟨z, hz, hze⟩ := hy'
    have hzy : z = ⟨y, hy⟩ := e.symm.injective hze
    rw [hzy] at hz
    exact hz

end Hyperbolic.SurfaceSubgroupsSanity

end
