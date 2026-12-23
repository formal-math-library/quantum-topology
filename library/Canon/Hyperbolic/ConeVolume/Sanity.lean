/-
Tests for the volume of a hyperbolic cone structure.
-/
import Canon.Hyperbolic.ConeVolume
import Canon.Hyperbolic.Volume.Sanity
import Canon.Lemmas.Hyperbolic.ConeHolonomy
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Hyperbolic.ConeOrbifold
import Canon.Lemmas.Hyperbolic.IncompleteBall
import Canon.Lemmas.Hyperbolic.KillingHopf
import Canon.Lemmas.MeasureTheory.DisjointTranslates

/-!
# Tests for `Hyperbolic.deformedVolume`

The volume `Hyperbolic.deformedVolume.metricVolume` of a metric space: for a subset of hyperbolic
3-space with the induced distance it is the hyperbolic volume `dx dy dt / t³` of the subset, so
that it is positive and finite for a ball and infinite for the whole space; for a subset of
Euclidean 3-space it is the Lebesgue measure; it is invariant under isometries; for a distance
for which the projection of a complete hyperbolic structure `X ≃ H³/Γ` is locally isometric, such
as the complete distance that the structure gives on `X`, it is the volume of the structure.

The volume `Hyperbolic.deformedVolume`: its value at `a = 0`; it is even in `a`; for `a ≠ 0` it
is at most the volume of every complete cone metric of cone angle `2π|a|`, and it is finite only
if there is one of finite volume; it is `⊤` on a one-point space, which has no cone metric;
without singular locus, on a connected space, it is the hyperbolic volume of the space for every
`a`, because the complete metrics that are locally isometric to hyperbolic space are the complete
hyperbolic structures (Killing–Hopf); so it is finite on an orbit space of finite volume, and `⊤`
on the open balls of hyperbolic space, whose hyperbolic distance has finite volume but is not
complete; for `a = 1`, where the cone angle is `2π` and the singular locus consists of smooth
points, forgetting the singular locus can only lower the value, which is therefore at least the
hyperbolic volume of the space, and `⊤` on the 3-sphere, and the singular locus need not be
closed, while a finite value for any other `a ≠ 0` forces it to be closed; it is a topological
invariant of the pair of the space and the singular locus; for `a = 1/2`, on the orbit space of
hyperbolic space by a discrete group of Möbius transformations whose point stabilisers have at
most two elements, with the image of the fixed points as singular locus, it is at most the volume
of any set meeting every orbit, so that it is finite for a group of finite covolume with fixed
points.

The holonomy of a meridian: in every complete cone metric over which the infimum is taken, the
complement of the singular locus is locally isometric to hyperbolic space and is not complete,
and in polar coordinates about a singular point the isometry with cylindrical coordinates of
hyperbolic space changes, after one turn around the singular locus, by the Möbius transformation
of the diagonal matrix with entries `exp (πi|a|)` and `exp (-πi|a|)`: the meridian acts as the
rotation through `2π|a|`.  For a link in a manifold the value at `a = 0` is the hyperbolic volume
of the link complement; for the Borromean rings in the 3-sphere it is `16 Λ(π/4) = 7.327…`, with
nothing assumed, and for the unknot in the 3-sphere the value at `a = 1` is `⊤`.

Exact values for `a ≠ 0`, and the role of completeness: a simply connected space has no complete
hyperbolic structure of finite volume, so that without singular locus the value is `⊤` on every
simply connected space, in particular on hyperbolic 3-space and on the 3-sphere, and for `a = 1`
it is `⊤` on hyperbolic 3-space whatever the singular locus; the space underlying hyperbolic
3-space does carry cone metrics of finite volume without singular locus, none of them complete.
-/

namespace Hyperbolic

open Real
open scoped ENNReal

section MetricVolume

/-- The volume of a metric space is its total three-dimensional Hausdorff measure, as studied in
the lemma file. -/
theorem deformedVolume.metricVolume_eq_hausdorffVolume (Y : Type*) [MetricSpace Y] :
    deformedVolume.metricVolume Y = hausdorffVolume 3 Y :=
  rfl

/-- The volume of a subset of hyperbolic 3-space, as a metric space with the induced distance, is
its hyperbolic volume. -/
theorem deformedVolume.metricVolume_subtype (s : Set UpperHalfSpace) :
    deformedVolume.metricVolume ↥s = MeasureTheory.volume s :=
  UpperHalfSpace.hausdorffVolume_three_subtype s

/-- Hyperbolic 3-space has infinite volume. -/
theorem deformedVolume.metricVolume_upperHalfSpace :
    deformedVolume.metricVolume UpperHalfSpace = ⊤ :=
  UpperHalfSpace.hausdorffVolume_three.trans UpperHalfSpace.volume_univ

/-- A ball of hyperbolic 3-space has positive volume. -/
theorem deformedVolume.metricVolume_ball_pos (p : UpperHalfSpace) {r : ℝ} (hr : 0 < r) :
    0 < deformedVolume.metricVolume ↥(Metric.ball p r) := by
  rw [deformedVolume.metricVolume_subtype]
  exact Metric.measure_ball_pos _ p hr

/-- A ball of hyperbolic 3-space has finite volume. -/
theorem deformedVolume.metricVolume_ball_lt_top (p : UpperHalfSpace) (r : ℝ) :
    deformedVolume.metricVolume ↥(Metric.ball p r) < ⊤ := by
  rw [deformedVolume.metricVolume_subtype]
  exact MeasureTheory.measure_ball_lt_top

/-- The volume of a subset of Euclidean 3-space, as a metric space with the induced distance, is
its Lebesgue measure. -/
theorem deformedVolume.metricVolume_euclidean (s : Set (EuclideanSpace ℝ (Fin 3))) :
    deformedVolume.metricVolume ↥s = MeasureTheory.volume s :=
  hausdorffVolume_subtype_euclidean 3 s

/-- Isometric metric spaces have the same volume. -/
theorem deformedVolume.metricVolume_eq_of_isometryEquiv {Y Z : Type*} [MetricSpace Y]
    [MetricSpace Z] (e : Y ≃ᵢ Z) :
    deformedVolume.metricVolume Y = deformedVolume.metricVolume Z :=
  hausdorffVolume_eq_of_isometryEquiv e 3

/-- If the projection of a complete hyperbolic structure `X ≃ H³/Γ` restricts, near every point,
to a distance-preserving map from a ball onto the ball of the same radius about the image of its
centre, for a distance on `X`, then the volume of `X` for this distance is the volume of the
structure. -/
theorem deformedVolume.metricVolume_eq_volume_of_locally_isometric {X : Type*}
    [TopologicalSpace X] (S : CompleteStructure X) (m : MetricSpace X)
    (hloc : ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r,
        @dist X m.toDist (S.proj q) (S.proj q') = dist q q') ∧
      S.proj '' Metric.ball p r = @Metric.ball X m.toPseudoMetricSpace (S.proj p) r) :
    @deformedVolume.metricVolume X m = S.volume := by
  have := S.isIsometricSMul
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) S.isQuotientCoveringMap_proj.disjoint
  have hinj : Set.InjOn S.proj F := by
    intro p hp q hq hpq
    obtain ⟨g, hg, hgq⟩ := S.proj_eq_proj_iff.1 hpq
    obtain ⟨g₀, -, huniq⟩ := hF q
    have h1 : (⟨g, hg⟩ : S.Γ) = g₀ :=
      huniq ⟨g, hg⟩ (show (⟨g, hg⟩ : S.Γ) • q ∈ F by rw [S.smul_def]; exact hgq ▸ hp)
    have h2 : (1 : S.Γ) = g₀ := huniq 1 (show (1 : S.Γ) • q ∈ F by rw [one_smul]; exact hq)
    have h3 : g = 1 := congrArg Subtype.val (h1.trans h2.symm)
    rw [← hgq, h3]
    rfl
  have hsurj : S.proj '' F = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨p, rfl⟩ := S.proj_surjective y
    obtain ⟨g, hg, -⟩ := hF p
    exact ⟨g • p, hg, S.proj_eq_proj_iff.2 ⟨g, g.2, rfl⟩⟩
  rw [S.volume_eq_of_isFundamentalDomain hFm
    (MeasureTheory.IsFundamentalDomain.mk' hFm.nullMeasurableSet hF),
    UpperHalfSpace.volume_eq_euclideanHausdorffMeasure]
  exact @hausdorffVolume_eq_of_locally_isometric UpperHalfSpace X _ _ _ _ m 3 S.proj hloc
    F hFm hinj hsurj

/-- A complete hyperbolic structure `X ≃ H³/Γ` gives a complete distance on `X` that induces its
topology and makes it a cone manifold without singular locus, and the volume of `X` for this
distance is the volume of the structure. -/
theorem deformedVolume.exists_metricVolume_eq_volume {X : Type*} [t : TopologicalSpace X]
    (S : CompleteStructure X) (α : X → ℝ) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      @CompleteSpace X m.toUniformSpace ∧ @IsConeManifold X m ∅ α ∧
        @deformedVolume.metricVolume X m = S.volume := by
  obtain ⟨m, hm, -, hc, -, hloc⟩ := S.exists_metricSpace_locally_isometric
  refine ⟨m, hm, hc, ⟨fun y _ => ?_, fun y hy => absurd hy (Set.notMem_empty y)⟩,
    deformedVolume.metricVolume_eq_volume_of_locally_isometric S m hloc⟩
  obtain ⟨p, rfl⟩ := S.proj_surjective y
  obtain ⟨r, hr, hiso, himg⟩ := hloc p
  exact @ConeModel.HasSmoothChart.of_image_ball X m S.proj p r hr hiso himg

/-- **Killing–Hopf.** A complete distance that induces the topology of a connected space `X` and
makes it a cone manifold without singular locus comes from a complete hyperbolic structure
`X ≃ H³/Γ` with the same volume; the hyperbolic volume of `X` is at most the volume of `X` for
this distance. -/
theorem deformedVolume.volume_le_metricVolume {X : Type*} [t : TopologicalSpace X]
    [ConnectedSpace X] (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    (hc : @CompleteSpace X m.toUniformSpace) {α : X → ℝ} (h : @IsConeManifold X m ∅ α) :
    Hyperbolic.volume X ≤ @deformedVolume.metricVolume X m := by
  subst hm
  obtain ⟨S, hS⟩ := KillingHopf.exists_completeStructure_of_hasSmoothChart X
    fun y => h.1 y (Set.notMem_empty y)
  rw [deformedVolume.metricVolume_eq_volume_of_locally_isometric S m hS]
  exact iInf_le _ S

end MetricVolume

section DeformedVolume

variable {X : Type*} [t : TopologicalSpace X]

/-- For `a = 0` the value is the hyperbolic volume of the complement of the singular locus. -/
theorem deformedVolume_zero (Sing : Set X) :
    deformedVolume Sing 0 = Hyperbolic.volume ↥(Singᶜ) :=
  if_pos rfl

/-- The value depends only on `|a|`: the rotations by the angles `2πa` and `-2πa` have the same
pair of eigenvalues. -/
theorem deformedVolume_neg (Sing : Set X) (a : ℝ) :
    deformedVolume Sing (-a) = deformedVolume Sing a := by
  unfold deformedVolume
  rw [abs_neg]
  simp only [neg_eq_zero]

/-- For `a ≠ 0` the value is at most the volume of every complete cone metric on the space with
singular locus `Sing` and cone angle `2π|a|`. -/
theorem deformedVolume_le_metricVolume {Sing : Set X} {a : ℝ} (ha : a ≠ 0) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = t) (hc : @CompleteSpace X m.toUniformSpace)
    (h : @IsConeManifold X m Sing fun _ => 2 * π * |a|) :
    deformedVolume Sing a ≤ @deformedVolume.metricVolume X m := by
  unfold deformedVolume
  rw [if_neg ha]
  exact iInf_le (fun m : {m : MetricSpace X // m.toUniformSpace.toTopologicalSpace = t ∧
    @CompleteSpace X m.toUniformSpace ∧ @IsConeManifold X m Sing fun _ => 2 * π * |a|} =>
      @deformedVolume.metricVolume X m.1) ⟨m, hm, hc, h⟩

/-- For `a ≠ 0` the value is finite exactly when the space carries a complete cone metric of
finite volume with singular locus `Sing` and cone angle `2π|a|`. -/
theorem deformedVolume_lt_top_iff {Sing : Set X} {a : ℝ} (ha : a ≠ 0) :
    deformedVolume Sing a < ⊤ ↔ ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      @CompleteSpace X m.toUniformSpace ∧ (@IsConeManifold X m Sing fun _ => 2 * π * |a|) ∧
        @deformedVolume.metricVolume X m < ⊤ := by
  unfold deformedVolume
  rw [if_neg ha, iInf_lt_top]
  constructor
  · rintro ⟨⟨m, hm, hc, h⟩, hlt⟩
    exact ⟨m, hm, hc, h, hlt⟩
  · rintro ⟨m, hm, hc, h, hlt⟩
    exact ⟨⟨m, hm, hc, h⟩, hlt⟩

/-- The more cone metrics there are, the smaller the value. -/
theorem deformedVolume_le_of_imp {Sing Sing' : Set X} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ m : MetricSpace X, (@IsConeManifold X m Sing fun _ => 2 * π * |a|) →
      @IsConeManifold X m Sing' fun _ => 2 * π * |b|) :
    deformedVolume Sing' b ≤ deformedVolume Sing a := by
  unfold deformedVolume
  rw [if_neg ha, if_neg hb]
  refine le_iInf fun m => ?_
  exact iInf_le (fun m : {m : MetricSpace X // m.toUniformSpace.toTopologicalSpace = t ∧
    @CompleteSpace X m.toUniformSpace ∧ @IsConeManifold X m Sing' fun _ => 2 * π * |b|} =>
      @deformedVolume.metricVolume X m.1) ⟨m.1, m.2.1, m.2.2.1, h m.1 m.2.2.2⟩

/-- A one-point space carries no cone metric, so that the value is `⊤` there for `a ≠ 0`. -/
theorem deformedVolume_of_subsingleton [Subsingleton X] [Nonempty X] (Sing : Set X) {a : ℝ}
    (ha : a ≠ 0) : deformedVolume Sing a = ⊤ := by
  unfold deformedVolume
  rw [if_neg ha, iInf_eq_top]
  rintro ⟨m, -, -, h⟩
  exact absurd (show _ ∧ _ from ⟨h.1, fun y hy => (h.2 y hy).2⟩)
    (@ConeModel.not_charts_of_subsingleton X m Sing _ _ fun _ => 2 * π * |a|)

/-- The value on the one-point space `Unit`, for `a = 1`. -/
theorem deformedVolume_unit (Sing : Set Unit) : deformedVolume Sing 1 = ⊤ :=
  deformedVolume_of_subsingleton Sing one_ne_zero

/-- Without singular locus the value does not depend on `a ≠ 0`: it is the infimum of the volumes
of the complete metrics that are locally isometric to hyperbolic space. -/
theorem deformedVolume_empty_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    deformedVolume (∅ : Set X) a = deformedVolume (∅ : Set X) b := by
  have hπ := pi_pos
  have key : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 →
      deformedVolume (∅ : Set X) b ≤ deformedVolume (∅ : Set X) a := by
    intro a b ha hb
    refine deformedVolume_le_of_imp ha hb fun m h => ?_
    exact ⟨h.1, fun y hy => absurd hy (Set.notMem_empty y)⟩
  exact le_antisymm (key hb ha) (key ha hb)

/-- For `a = 1` the cone angle is `2π` and the points of the singular locus are smooth points:
forgetting the singular locus can only lower the value. -/
theorem deformedVolume_empty_le (Sing : Set X) :
    deformedVolume (∅ : Set X) 1 ≤ deformedVolume Sing 1 := by
  refine deformedVolume_le_of_imp one_ne_zero one_ne_zero fun m h => ?_
  rw [abs_one, mul_one] at h ⊢
  refine ⟨fun y _ => ?_, fun y hy => absurd hy (Set.notMem_empty y)⟩
  by_cases hy : y ∈ Sing
  · exact @ConeModel.HasConeChart.hasSmoothChart X m Sing y (h.2 y hy).2
  · exact h.1 y hy

/-- Without singular locus, the value for `a ≠ 0` is at most the hyperbolic volume of the space:
every complete hyperbolic structure gives a complete cone metric of the same volume. -/
theorem deformedVolume_empty_le_volume {a : ℝ} (ha : a ≠ 0) :
    deformedVolume (∅ : Set X) a ≤ Hyperbolic.volume X := by
  refine le_iInf fun S => ?_
  obtain ⟨m, hm, hc, h, hv⟩ := deformedVolume.exists_metricVolume_eq_volume S
    fun _ => 2 * π * |a|
  exact (deformedVolume_le_metricVolume ha m hm hc h).trans hv.le

/-- A finite value: there is a group `Γ` of isometries of hyperbolic 3-space such that on the
orbit space, without singular locus, the value is finite for every `a ≠ 0`. -/
theorem exists_deformedVolume_lt_top :
    ∃ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      ∀ Sing : Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace), Sing = ∅ →
        ∀ a : ℝ, a ≠ 0 → deformedVolume Sing a < ⊤ := by
  refine ⟨Picard.isomGamma, ?_⟩
  rintro _ rfl a ha
  exact (deformedVolume_empty_le_volume ha).trans_lt volume_picard_lt_top

/-- A value for a non-empty singular locus and the cone angle `π`: let `Γ` be a group of
isometries of hyperbolic space given by matrices of `SL(2, ℂ)`, such that every closed ball meets
only finitely many of its translates and the stabiliser of every point has at most two elements.
On the orbit space, with the orbits of the fixed points as singular locus, the value for `a = 1/2`
is at most the hyperbolic volume of any set that meets every orbit. -/
theorem deformedVolume_orbitSpace_le (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    (hΓ : Γ ≤ moebius.range)
    (hstab : ∀ g ∈ Γ, ∀ h ∈ Γ, ∀ p : UpperHalfSpace, g p = p → h p = p → g = 1 ∨ h = 1 ∨ g = h)
    {F : Set UpperHalfSpace} (hF : ∀ p : UpperHalfSpace, ∃ g ∈ Γ, g p ∈ F) :
    deformedVolume {x : MulAction.orbitRel.Quotient Γ UpperHalfSpace |
        ∃ p : UpperHalfSpace, Quotient.mk _ p = x ∧ ∃ g ∈ Γ, g ≠ 1 ∧ g p = p} (1 / 2) ≤
      MeasureTheory.volume F := by
  obtain ⟨m, h1, h2, -, h4, h5, h6⟩ := ConeModel.exists_metricSpace_orbit Γ hpd hΓ hstab
  have hπ : 2 * π * |(1 / 2 : ℝ)| = π := by
    rw [abs_of_pos (by norm_num)]
    ring
  refine (deformedVolume_le_metricVolume (by norm_num) m h1 h2 ?_).trans (h6 F hF)
  rw [hπ]
  exact ⟨h4, fun y hy => ⟨pi_pos, h5 y hy⟩⟩

/-- A finite value with a non-empty singular locus: there is a group `Γ` of isometries of
hyperbolic 3-space, some element of which other than the identity has a fixed point, such that on
the orbit space, with the orbits of the fixed points as singular locus, the value for `a = 1/2`
is finite. -/
theorem exists_deformedVolume_half_lt_top :
    ∃ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      {x : MulAction.orbitRel.Quotient Γ UpperHalfSpace |
        ∃ p : UpperHalfSpace, Quotient.mk _ p = x ∧ ∃ g ∈ Γ, g ≠ 1 ∧ g p = p}.Nonempty ∧
      deformedVolume {x : MulAction.orbitRel.Quotient Γ UpperHalfSpace |
        ∃ p : UpperHalfSpace, Quotient.mk _ p = x ∧ ∃ g ∈ Γ, g ≠ 1 ∧ g p = p} (1 / 2) < ⊤ := by
  obtain ⟨g, hg, hg1, hgp⟩ := Picard.exists_fixed_isomGammaRot
  exact ⟨Picard.isomGammaRot, ⟨_, UpperHalfSpace.basePoint, rfl, g, hg, hg1, hgp⟩,
    (deformedVolume_orbitSpace_le _ (Picard.finite_closedBall_inter_map Picard.GammaRot)
      Picard.isomGammaRot_le_range Picard.isomGammaRot_stabilizer
      Picard.exists_mem_isomGammaRot_mem_coverSet).trans_lt Picard.volume_coverSet_lt_top⟩

/-- **Without singular locus the value is the hyperbolic volume.** On a connected space, for
`a ≠ 0`, the infimum of the volumes of the complete metrics that are locally isometric to
hyperbolic space is the hyperbolic volume of the space: these metrics are the complete hyperbolic
structures (Killing–Hopf). -/
theorem deformedVolume_empty [ConnectedSpace X] {a : ℝ} (ha : a ≠ 0) :
    deformedVolume (∅ : Set X) a = Hyperbolic.volume X := by
  refine le_antisymm (deformedVolume_empty_le_volume ha) ?_
  rw [deformedVolume, if_neg ha]
  exact le_iInf fun m => deformedVolume.volume_le_metricVolume m.1 m.2.1 m.2.2.1 m.2.2.2

/-- Without singular locus the value does not depend on `a` at all, on a connected space: the
value for `a ≠ 0`, given by cone metrics, is the value for `a = 0`, the hyperbolic volume. -/
theorem deformedVolume_empty_eq_zero [ConnectedSpace X] (a : ℝ) :
    deformedVolume (∅ : Set X) a = deformedVolume (∅ : Set X) 0 := by
  by_cases ha : a = 0
  · rw [ha]
  · rw [deformedVolume_empty ha, deformedVolume_zero]
    exact volume_congr
      ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr Set.compl_empty.symm))

/-- For `a = 1`, where the cone angle is `2π`, the value on a connected space is at least the
hyperbolic volume of the space, whatever the singular locus. -/
theorem volume_le_deformedVolume_one [ConnectedSpace X] (Sing : Set X) :
    Hyperbolic.volume X ≤ deformedVolume Sing 1 :=
  (deformedVolume_empty one_ne_zero).symm.le.trans (deformedVolume_empty_le Sing)

/-- On an open ball of hyperbolic space, without singular locus, the value is `⊤` for every
`a ≠ 0`, although the ball has finite volume for the hyperbolic distance: this distance is not
complete on the ball, and a complete one that is locally isometric to hyperbolic space has infinite
volume. -/
theorem deformedVolume_empty_ball (p : UpperHalfSpace) {r : ℝ} (hr : 0 < r) {a : ℝ}
    (ha : a ≠ 0) : deformedVolume (∅ : Set ↥(Metric.ball p r)) a = ⊤ := by
  have := UpperHalfSpace.contractibleSpace_ball p hr
  rw [deformedVolume_empty ha]
  exact volume_eq_top_of_simplyConnectedSpace

/-- On the 3-sphere the value for `a = 1` is `⊤`, whatever the singular locus: the cone angle is
`2π` there, and the 3-sphere carries no hyperbolic structure. -/
theorem deformedVolume_sphere_one (Sing : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    deformedVolume Sing 1 = ⊤ := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact top_le_iff.1 (volume_sphere.2.symm.le.trans (volume_le_deformedVolume_one Sing))

/-- **For `a = 1` the singular locus need not be closed.** The cone angle is then `2π`, and on a
space with a complete hyperbolic structure the image of a short open geodesic segment is a
singular locus, not closed, for which the value is at most the volume of the structure. -/
theorem exists_not_isClosed_deformedVolume_one_le (S : CompleteStructure X) :
    ∃ Sing : Set X, Sing.Nonempty ∧ ¬ IsClosed Sing ∧ deformedVolume Sing 1 ≤ S.volume := by
  obtain ⟨m, hm, -, hc, -, hloc⟩ := S.exists_metricSpace_locally_isometric
  subst hm
  obtain ⟨Sing, hne, hncl, hs, hcone⟩ :=
    @ConeModel.exists_charts_two_pi_not_isClosed X m S.proj S.proj_surjective hloc
  refine ⟨Sing, hne, hncl, ?_⟩
  have h1 := deformedVolume_le_metricVolume (Sing := Sing) one_ne_zero m rfl hc
    (by rw [abs_one, mul_one]; exact ⟨fun y _ => hs y, fun y hy => ⟨by positivity, hcone y hy⟩⟩)
  exact h1.trans (deformedVolume.metricVolume_eq_volume_of_locally_isometric S m hloc).le

/-- A finite value at `a = 1` for a singular locus that is not closed: there are a group `Γ` of
isometries of hyperbolic 3-space and a subset of the orbit space that is not closed for which the
value at `a = 1` is finite. -/
theorem exists_not_isClosed_deformedVolume_one_lt_top :
    ∃ (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
      (Sing : Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace)),
      ¬ IsClosed Sing ∧ deformedVolume Sing 1 < ⊤ := by
  obtain ⟨S, -, hS⟩ := CompleteStructure.exists_volume_lt_top
  obtain ⟨Sing, -, hncl, hle⟩ := exists_not_isClosed_deformedVolume_one_le S
  exact ⟨Picard.isomGamma, Sing, hncl, hle.trans_lt hS⟩

/-- For `a ≠ 0` with `|a| ≠ 1` the cone angle `2π|a|` is not `2π`, and a finite value forces the
singular locus to be a closed set. -/
theorem isClosed_of_deformedVolume_lt_top {Sing : Set X} {a : ℝ} (ha : a ≠ 0) (ha1 : |a| ≠ 1)
    (h : deformedVolume Sing a < ⊤) : IsClosed Sing := by
  obtain ⟨m, hm, -, hcone, -⟩ := (deformedVolume_lt_top_iff ha).1 h
  subst hm
  have hπ := pi_pos
  refine ConeModel.isClosed_of_charts (α := fun _ => 2 * π * |a|) (fun y hy => (hcone.2 y hy).1)
    (fun _ _ h2 => ha1 ?_) hcone.1 fun y hy => (hcone.2 y hy).2
  have h3 : 2 * π * (|a| - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · linarith

/-- A homeomorphism carries the complete cone metrics of one space to those of the other: the
value for the image of the singular locus is at most the value for the singular locus. -/
theorem deformedVolume_image_le {Y : Type*} [tY : TopologicalSpace Y] (e : X ≃ₜ Y)
    (Sing : Set X) (a : ℝ) : deformedVolume (e '' Sing) a ≤ deformedVolume Sing a := by
  by_cases ha : a = 0
  · subst ha
    rw [deformedVolume_zero, deformedVolume_zero]
    exact (volume_congr ((e.image Singᶜ).trans
      (Homeomorph.setCongr (Set.image_compl_eq e.bijective)))).ge
  · have key : ∀ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t →
        @CompleteSpace X m.toUniformSpace → (@IsConeManifold X m Sing fun _ => 2 * π * |a|) →
        deformedVolume (e '' Sing) a ≤ @deformedVolume.metricVolume X m := by
      intro m hm hc h
      let m' : MetricSpace Y := MetricSpace.induced e.symm e.symm.injective m
      have hm' : m'.toUniformSpace.toTopologicalSpace = tY := by
        have h1 : m'.toUniformSpace.toTopologicalSpace =
            TopologicalSpace.induced e.symm m.toUniformSpace.toTopologicalSpace := rfl
        rw [h1, hm]
        exact e.symm.isInducing.eq_induced.symm
      let E : X ≃ᵢ Y := IsometryEquiv.mk e.toEquiv (Isometry.of_dist_eq fun x y => by
        show dist (e.symm (e x)) (e.symm (e y)) = dist x y
        rw [e.symm_apply_apply, e.symm_apply_apply])
      have hc' : @CompleteSpace Y m'.toUniformSpace := by
        have := hc
        exact E.symm.completeSpace
      have hch := ConeModel.charts_of_isometryEquiv E (α := fun _ => 2 * π * |a|)
        ⟨h.1, fun y hy => (h.2 y hy).2⟩
      have h' : @IsConeManifold Y m' (e '' Sing) fun _ => 2 * π * |a| :=
        ⟨hch.1, fun z hz => ⟨mul_pos (by positivity) (abs_pos.2 ha), hch.2 z hz⟩⟩
      exact (deformedVolume_le_metricVolume ha m' hm' hc' h').trans
        (deformedVolume.metricVolume_eq_of_isometryEquiv E).ge
    conv_rhs => unfold deformedVolume
    rw [if_neg ha]
    exact le_iInf fun m => key m.1 m.2.1 m.2.2.1 m.2.2.2

/-- The value is a topological invariant of the pair of the space and the singular locus. -/
theorem deformedVolume_image {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) (Sing : Set X)
    (a : ℝ) : deformedVolume (e '' Sing) a = deformedVolume Sing a := by
  refine le_antisymm (deformedVolume_image_le e Sing a) ?_
  have h := deformedVolume_image_le e.symm (e '' Sing) a
  have h2 : e.symm '' (e '' Sing) = Sing := by
    rw [Set.image_image]
    simp
  rwa [h2] at h

end DeformedVolume

section SimplyConnected

variable {X : Type*} [t : TopologicalSpace X]

/-- An exact value for `a ≠ 0`: on a simply connected space the value without singular locus is
`⊤`.  It is the hyperbolic volume of the space, and a complete hyperbolic structure on a simply
connected space is hyperbolic space itself, of infinite volume. -/
theorem deformedVolume_empty_of_simplyConnectedSpace [SimplyConnectedSpace X] {a : ℝ}
    (ha : a ≠ 0) : deformedVolume (∅ : Set X) a = ⊤ := by
  rw [deformedVolume_empty ha]
  exact volume_eq_top_of_simplyConnectedSpace

/-- Hyperbolic 3-space itself: it carries complete cone metrics without singular locus, its own
distance being one, and the value is `⊤` for every `a ≠ 0`. -/
theorem deformedVolume_upperHalfSpace {a : ℝ} (ha : a ≠ 0) :
    deformedVolume (∅ : Set UpperHalfSpace) a = ⊤ :=
  deformedVolume_empty_of_simplyConnectedSpace ha

/-- For `a = 1` the cone angle is `2π`, the points of the singular locus are smooth points, and
the value on hyperbolic 3-space is `⊤` whatever the singular locus. -/
theorem deformedVolume_upperHalfSpace_one (Sing : Set UpperHalfSpace) :
    deformedVolume Sing 1 = ⊤ :=
  top_le_iff.1 ((deformedVolume_upperHalfSpace one_ne_zero).ge.trans (deformedVolume_empty_le Sing))

/-- The 3-sphere without singular locus: the value is `⊤` for every `a ≠ 0`.  A hyperbolic cone
structure on the 3-sphere needs a singular locus. -/
theorem deformedVolume_sphere {a : ℝ} (ha : a ≠ 0) :
    deformedVolume (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) a = ⊤ :=
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  deformedVolume_empty_of_simplyConnectedSpace ha

/-- The cone metrics have to be complete: the space underlying hyperbolic 3-space carries a
distance that induces its topology, makes it a cone manifold without singular locus and has
finite volume, and no such distance is complete, the value on this space being `⊤`. -/
theorem deformedVolume.exists_isConeManifold_metricVolume_lt_top (α : UpperHalfSpace → ℝ) :
    ∃ m : MetricSpace UpperHalfSpace,
      m.toUniformSpace.toTopologicalSpace = UpperHalfSpace.instTopologicalSpace ∧
      @IsConeManifold UpperHalfSpace m ∅ α ∧
      @deformedVolume.metricVolume UpperHalfSpace m < ⊤ ∧
      ¬ @CompleteSpace UpperHalfSpace m.toUniformSpace := by
  obtain ⟨m, hm, hsm, hv⟩ := ConeModel.exists_metricSpace_hausdorffVolume_lt_top
  have hcone : ∀ β : UpperHalfSpace → ℝ, @IsConeManifold UpperHalfSpace m ∅ β := fun β =>
    ⟨fun y _ => hsm y, fun y hy => absurd hy (Set.notMem_empty y)⟩
  refine ⟨m, hm, hcone α, hv, fun hc => ?_⟩
  have h1 := deformedVolume_le_metricVolume (Sing := ∅) one_ne_zero m hm hc (hcone _)
  rw [deformedVolume_upperHalfSpace one_ne_zero] at h1
  exact (h1.trans_lt hv).ne rfl

end SimplyConnected

section Holonomy

/-- The point of hyperbolic 3-space with cylindrical coordinates `(r, θ, ζ)` about the vertical
geodesic through `0` and `∞`: its hyperbolic distance from that geodesic is `r`, its angle about
it is `θ`, and its foot on it is at the Euclidean height `exp ζ`. -/
noncomputable def deformedVolume.cylindrical (r θ ζ : ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk (((exp ζ * tanh r : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) (exp ζ / cosh r)
    (div_pos (exp_pos ζ) (cosh_pos r))

/-- The hyperbolic structure of the metric space `Y` off the subset `Sing` has, about the point
`y`, the Möbius transformation of the matrix `g` as the holonomy of a meridian of `Sing`.  There
are a ball of radius `ε` about `y` and polar coordinates `γ r θ ζ` on it, defined for `0 ≤ r` and
`cosh ζ * cosh r < cosh ε`, with `γ 0 0 0 = y`, that fill the ball and lie on `Sing` exactly for
`r = 0`.  The angle `θ` is counted modulo a number `α > 0`, so that `θ ↦ γ r θ ζ`, for `θ` from
`0` to `α`, is a loop around `Sing`.  On two points whose angles differ by at most `π` and at
most `α / 2`, the distance of `Y` is the hyperbolic distance of the points with the same
cylindrical coordinates: `γ r θ ζ ↦ cylindrical r θ ζ` is a branch of the developing map.  After
one turn around `Sing` the branch has changed by the Möbius transformation of `g`. -/
def deformedVolume.HasMeridianHolonomy (Y : Type*) [MetricSpace Y] (Sing : Set Y)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (y : Y) : Prop :=
  ∃ (α ε : ℝ) (γ : ℝ → ℝ → ℝ → Y), 0 < α ∧ 0 < ε ∧ γ 0 0 0 = y ∧
    (∀ r θ ζ : ℝ, 0 ≤ r → cosh ζ * cosh r < cosh ε →
      dist (γ r θ ζ) y < ε ∧ (γ r θ ζ ∈ Sing ↔ r = 0)) ∧
    (∀ x : Y, dist x y < ε → ∃ r θ ζ : ℝ, 0 ≤ r ∧ cosh ζ * cosh r < cosh ε ∧ γ r θ ζ = x) ∧
    (∀ r θ ζ : ℝ, γ r (θ + α) ζ = γ r θ ζ) ∧
    (∀ r θ ζ r' θ' ζ' : ℝ, 0 ≤ r → 0 ≤ r' → cosh ζ * cosh r < cosh ε →
      cosh ζ' * cosh r' < cosh ε → |θ - θ'| ≤ α / 2 → |θ - θ'| ≤ π →
      dist (γ r θ ζ) (γ r' θ' ζ') =
        dist (deformedVolume.cylindrical r θ ζ) (deformedVolume.cylindrical r' θ' ζ')) ∧
    ∀ r θ ζ : ℝ, deformedVolume.cylindrical r (θ + α) ζ =
      moebius g (deformedVolume.cylindrical r θ ζ)

/-- The cylindrical coordinates: the point with coordinates `(r, θ, ζ)` is at the distance `r`
from the point `(0, θ', ζ)` of the vertical geodesic, and two points of the geodesic are at the
distance of their heights `ζ`. -/
theorem deformedVolume.dist_cylindrical_axis (r θ θ' ζ ζ' : ℝ) (hr : 0 ≤ r) :
    dist (deformedVolume.cylindrical r θ ζ) (deformedVolume.cylindrical 0 θ' ζ) = r ∧
      dist (deformedVolume.cylindrical 0 θ ζ) (deformedVolume.cylindrical 0 θ' ζ') = |ζ - ζ'| ∧
      (deformedVolume.cylindrical 0 θ ζ).z = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show deformedVolume.cylindrical r θ ζ = ConeModel.fermiPolar r θ ζ from rfl,
      show deformedVolume.cylindrical 0 θ' ζ = ConeModel.fermiPolar 0 θ' ζ from rfl,
      ConeModel.dist_fermiPolar]
    unfold ConeModel.cylCosh
    simp only [sub_self, cosh_zero, sinh_zero, mul_zero, zero_mul, mul_one, one_mul, sub_zero]
    exact arcosh_cosh hr
  · rw [show deformedVolume.cylindrical 0 θ ζ = ConeModel.fermiPolar 0 θ ζ from rfl,
      show deformedVolume.cylindrical 0 θ' ζ' = ConeModel.fermiPolar 0 θ' ζ' from rfl,
      ConeModel.dist_fermiPolar]
    unfold ConeModel.cylCosh
    simp only [cosh_zero, sinh_zero, mul_zero, zero_mul, mul_one, sub_zero]
    rw [← cosh_abs, arcosh_cosh (abs_nonneg _)]
  · show ((exp ζ * tanh 0 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) = 0
    simp

/-- **Holonomy of a meridian.** Let `Y` be a complete metric space that is a
cone manifold with singular locus `Sing` and cone angle `2π|a|`, `a ≠ 0`: one of the metrics
over which the infimum `deformedVolume Sing a` is taken.  Then the value is at most the volume of
`Y`; the complement of a non-empty singular locus, which is locally isometric to hyperbolic
space, is not complete; and about every point of `Sing` the holonomy of a meridian is the Möbius
transformation of the diagonal matrix with entries `exp (πi|a|)` and `exp (-πi|a|)`, the rotation
through the angle `2π|a|`. -/
theorem deformedVolume.hasMeridianHolonomy_of_isConeManifold {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] {Sing : Set Y} {a : ℝ} (ha : a ≠ 0)
    (h : IsConeManifold Y Sing fun _ => 2 * π * |a|) :
    deformedVolume Sing a ≤ deformedVolume.metricVolume Y ∧
      (Sing.Nonempty → ¬ CompleteSpace ↥(Singᶜ)) ∧
      ∀ y ∈ Sing, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        (g : Matrix (Fin 2) (Fin 2) ℂ) =
            !![Complex.exp (π * |a| * Complex.I), 0; 0, Complex.exp (-(π * |a| * Complex.I))] →
          deformedVolume.HasMeridianHolonomy Y Sing g y := by
  have hα : 0 < 2 * π * |a| := by positivity
  have key : ∀ y ∈ Sing, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (g : Matrix (Fin 2) (Fin 2) ℂ) =
          !![Complex.exp (π * |a| * Complex.I), 0; 0, Complex.exp (-(π * |a| * Complex.I))] →
        deformedVolume.HasMeridianHolonomy Y Sing g y := by
    intro y hy g hg
    obtain ⟨ε, hε, γ, h0, h1, h2, h3, h4⟩ := ConeModel.HasConeChart.exists_polar hα hy (h.2 y hy).2
    have hg' : g = ConeModel.axisRotation (2 * π * |a|) := by
      apply Subtype.ext
      rw [hg, ConeModel.coe_axisRotation]
      have e : (((2 * π * |a| / 2 : ℝ) : ℂ)) * Complex.I = π * |a| * Complex.I := by
        push_cast
        ring
      rw [e]
    refine ⟨2 * π * |a|, ε, γ, hα, hε, h0, h1, h3, h2, h4, fun r θ ζ => ?_⟩
    rw [hg']
    exact (ConeModel.moebius_axisRotation_fermiPolar (2 * π * |a|) r θ ζ).symm
  refine ⟨deformedVolume_le_metricVolume ha _ rfl inferInstance h, ?_, key⟩
  rintro ⟨y, hy⟩ hc
  obtain ⟨α, ε, γ, hα', hε, h0, h1, -, -, h4, -⟩ := key y hy (ConeModel.axisRotation (2 * π * |a|))
    (by
      rw [ConeModel.coe_axisRotation]
      have e : (((2 * π * |a| / 2 : ℝ) : ℂ)) * Complex.I = π * |a| * Complex.I := by
        push_cast
        ring
      rw [e])
  have hcl : IsClosed (Singᶜ : Set Y) := (completeSpace_coe_iff_isComplete.1 hc).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_compl_iff.1 hcl) y hy
  set r : ℝ := min δ ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by
    have := min_le_right δ ε
    linarith
  have hrδ : r < δ := by
    have := min_le_left δ ε
    linarith
  have hlt : cosh 0 * cosh r < cosh ε := by
    rw [cosh_zero, one_mul]
    exact cosh_lt_cosh.2 (by rwa [abs_of_pos hr0, abs_of_pos hε])
  have hlt0 : cosh 0 * cosh 0 < cosh ε := by
    rw [cosh_zero, one_mul]
    exact one_lt_cosh.2 hε.ne'
  have hd : dist (γ r 0 0) y = r := by
    have := h4 r 0 0 0 0 0 hr0.le le_rfl hlt hlt0 (by rw [sub_self, abs_zero]; positivity)
      (by rw [sub_self, abs_zero]; exact pi_pos.le)
    rw [h0] at this
    rw [this]
    exact (deformedVolume.dist_cylindrical_axis r 0 0 0 0 hr0.le).1
  have hmem : γ r 0 0 ∈ Sing := hball (by rw [Metric.mem_ball, hd]; exact hrδ)
  exact hr0.ne' ((h1 r 0 0 hr0.le hlt).2.1 hmem)

/-- The same for the metrics of the definition: if `a ≠ 0` and the value at `Sing` and `a` is
less than `v`, then the space carries a complete distance, inducing its topology, that makes it a
cone manifold with singular locus `Sing` and cone angle `2π|a|`, of volume less than `v`, for
which about every point of `Sing` the holonomy of a meridian is the rotation given by the
diagonal matrix with entries `exp (πi|a|)` and `exp (-πi|a|)`. -/
theorem deformedVolume.exists_hasMeridianHolonomy_of_lt {X : Type*} [t : TopologicalSpace X]
    {Sing : Set X} {a : ℝ} (ha : a ≠ 0) {v : ℝ≥0∞} (hv : deformedVolume Sing a < v) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      @CompleteSpace X m.toUniformSpace ∧ @deformedVolume.metricVolume X m < v ∧
      ∀ y ∈ Sing, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        (g : Matrix (Fin 2) (Fin 2) ℂ) =
            !![Complex.exp (π * |a| * Complex.I), 0; 0, Complex.exp (-(π * |a| * Complex.I))] →
          @deformedVolume.HasMeridianHolonomy X m Sing g y := by
  unfold deformedVolume at hv
  rw [if_neg ha, iInf_lt_iff] at hv
  obtain ⟨⟨m, hm, hc, hcone⟩, hlt⟩ := hv
  exact ⟨m, hm, hc, hlt,
    (@deformedVolume.hasMeridianHolonomy_of_isConeManifold X m hc Sing a ha hcone).2.2⟩

end Holonomy

section LinkComplement

open scoped Manifold

/-- For a link in a Hausdorff manifold the value at `a = 0` is the hyperbolic volume of the link
complement: the volume of the complete structure. -/
theorem deformedVolume_carrier_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ} (L : Knot.Link I M n) :
    deformedVolume L.carrier 0 = Hyperbolic.volume ↥L.complement :=
  deformedVolume_zero L.carrier

/-- A link complement in the 3-sphere, with nothing assumed: for the Borromean rings the value at
`a = 0` is `16 Λ(π/4)`, the hyperbolic volume of their complement, for the Lobachevsky function
`Λ`. -/
theorem deformedVolume_borromeanRings_zero :
    deformedVolume Knot.borromeanRings.carrier 0 = ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
  rw [deformedVolume_carrier_zero]
  exact volume_complement_borromeanRings

/-- Numerically, the value at `a = 0` for the Borromean rings is `7.327…`: positive and finite. -/
theorem lt_deformedVolume_borromeanRings_zero_and_lt :
    ENNReal.ofReal 7.326 < deformedVolume Knot.borromeanRings.carrier 0 ∧
      deformedVolume Knot.borromeanRings.carrier 0 < ENNReal.ofReal 7.332 := by
  rw [deformedVolume_carrier_zero]
  exact lt_volume_complement_borromeanRings_and_lt

/-- The unknot in the 3-sphere: the value at `a = 1` is `⊤`.  A cone angle `2π` along the unknot
would make the 3-sphere a complete hyperbolic manifold. -/
theorem deformedVolume_unknot_one : deformedVolume Knot.unknot.toSphere.carrier 1 = ⊤ :=
  deformedVolume_sphere_one _

end LinkComplement

end Hyperbolic
