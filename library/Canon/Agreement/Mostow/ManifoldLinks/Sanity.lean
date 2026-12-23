/-
Tests for the distance and the volume of hyperbolic manifolds in the agreements.
-/
import Canon.Agreement.Mostow.ManifoldLinks
import Canon.Lemmas.Hyperbolic.ClosedSurface
import Canon.Lemmas.Hyperbolic.GeometricNearness.Circle
import Canon.Lemmas.Hyperbolic.GeometricNearness.Line
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Lemmas.Hyperbolic.LineInterval
import Canon.Lemmas.Hyperbolic.SpaceStructure
import Canon.Lemmas.Agreement.Mostow.CuspedExample
import Canon.Lemmas.Agreement.Mostow.CuspVolume
import Canon.Lemmas.Agreement.Mostow.PathDistanceValues
import Canon.Lemmas.Agreement.Mostow.SpaceComplete
import Canon.Hyperbolic.ManifoldCompletion.Sanity

/-!
# Tests for the distance and the volume of hyperbolic manifolds

The distance is symmetric, satisfies the triangle inequality and is infinite between points that
no path joins; hyperbolic space keeps its distance and an open subset of it may have a longer one;
compact manifolds and so a closed surface are
complete of finite volume; the circle of length 1 is complete of finite volume; the line is of
infinite volume, and so is its part below height 1; an interval is of finite volume and not
complete. Hyperbolic space of every dimension is of infinite volume; the region of the upper
half-space over the unit square above height 1 is of finite volume and not compact; some
noncompact manifold of dimension three is complete of finite volume. An open set of hyperbolic
space has finite volume exactly when its measure is finite.
-/

noncomputable section

namespace RefAgreement.Mostow.ManifoldLinksTests

open scoped ENNReal
open Hyperbolic Set Filter Topology MeasureTheory

/-- The three notions are the library's. -/
theorem links {n : ℕ} {M : Type*} [TopologicalSpace M] (S : ManifoldStructure (n + 1) M) :
    structureEDist S = S.pathEDist ∧ (HasFiniteTotalVolume S ↔ S.HasFiniteVolume) ∧
      (IsCompleteOfFiniteTotalVolume S ↔ CompleteSpace S.Metrized ∧ S.HasFiniteVolume) :=
  ⟨rfl, Iff.rfl, Iff.rfl⟩

/-- For hyperbolic space itself it is the hyperbolic distance. -/
theorem structureEDist_selfStructure (n : ℕ) (x y : HalfSpaceModel n) :
    structureEDist (Space.selfStructure (n + 1)) x y = edist x y :=
  (ManifoldStructure.MetricCompletion.edist_of _ x y).symm.trans
    (ManifoldStructure.MetricCompletion.edist_of_selfStructure x y)

/-- It vanishes on the diagonal, is symmetric and satisfies the triangle inequality. -/
theorem structureEDist_axioms {d : ℕ} {M : Type*} [TopologicalSpace M] (S : ManifoldStructure d M)
    (x y z : M) :
    structureEDist S x x = 0 ∧ structureEDist S x y = structureEDist S y x ∧
      structureEDist S x z ≤ structureEDist S x y + structureEDist S y z :=
  ⟨S.pathEDist_self x, S.pathEDist_comm x y, S.pathEDist_triangle x y z⟩

/-- Points that no path joins are at infinite distance. -/
theorem structureEDist_eq_top_of_not_joined {d : ℕ} {M : Type*} [TopologicalSpace M]
    (S : ManifoldStructure d M) (x y : M) (h : ¬ Joined x y) : structureEDist S x y = ⊤ := by
  have hchart : ∀ a b : M, ¬ Joined a b → S.chartEDist a b = ⊤ := fun a b hab => by
    refine iInf_eq_top.2 fun φ => iInf_eq_top.2 fun _ => iInf_eq_top.2 fun γ => ?_
    exact absurd ⟨γ⟩ hab
  refine iInf_eq_top.2 fun l => ?_
  induction l generalizing x with
  | nil => simpa using hchart x y h
  | cons a l ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
    by_cases ha : Joined x a
    · rw [ih a fun hay => h (ha.trans hay), add_top]
    · rw [hchart x a ha, top_add]

/-- Compact manifolds of every dimension are complete of finite volume. -/
theorem isCompleteOfFiniteTotalVolume_of_compactSpace {n : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] (S : ManifoldStructure (n + 1) M) :
    HasFiniteTotalVolume S ∧ IsCompleteOfFiniteTotalVolume S :=
  ⟨S.hasFiniteVolume_of_compactSpace,
    ManifoldStructure.isCompleteOfFiniteVolume_of_compactSpace S⟩

/-- A closed hyperbolic surface has finite area. -/
theorem hasFiniteTotalVolume_closedSurface :
    HasFiniteTotalVolume (n := 1) ClosedSurface.manifoldStructure :=
  ClosedSurface.manifoldStructure.hasFiniteVolume_of_compactSpace

/-- The circle of length 1 is complete of finite volume. -/
theorem isCompleteOfFiniteTotalVolume_circle :
    IsCompleteOfFiniteTotalVolume (GeodesicCircle.manifold 1 one_pos).hyperbolicStructure :=
  (GeodesicCircle.manifold 1 one_pos).2.2

/-- The hyperbolic line has infinite volume. -/
theorem not_hasFiniteTotalVolume_line :
    ¬ HasFiniteTotalVolume (n := 0) (Space.selfStructure 1) :=
  ManifoldStructure.not_hasFiniteVolume_selfStructure_one

/-- The points of the hyperbolic line below height 1. -/
def lowPart : Set (Space 1) :=
  {p : HalfSpaceModel 0 | p.height < 1}

theorem isOpen_lowPart : IsOpen lowPart :=
  isOpen_lt HalfSpaceModel.continuous_height continuous_const

theorem height_inversion_line (p : HalfSpaceModel 0) :
    (HalfSpaceModel.inversion p).height = p.height⁻¹ := by
  have hn : ‖p.1‖ = p.height := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq p.2.le
  change ((‖p.1‖ ^ 2)⁻¹ • p.1) (Fin.last 0) = _
  rw [hn, PiLp.smul_apply, smul_eq_mul]
  change (p.height ^ 2)⁻¹ * p.height = _
  rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt p.2 : p.height ≠ 0), mul_one]

theorem tsum_image_le {α β : Type*} (g : α → β) (c : Set α) (f : β → ℝ≥0∞) :
    ∑' q : ↥(g '' c), f q ≤ ∑' p : c, f (g p) :=
  ENNReal.tsum_le_tsum_comp_of_surjective (surjective_mapsTo_image_restrict g c)
    fun q : ↥(g '' c) => f q

/-- A chart of the lower part of the line, precomposed with an isometry, is a chart of the
line. -/
theorem trans_mem_atlas_line (σ : Space 1 ≃ᵢ Space 1)
    {φ : OpenPartialHomeomorph lowPart (Space 1)}
    (hφ : φ ∈ (Space.openStructure isOpen_lowPart).atlas) [Nonempty lowPart] :
    σ.toHomeomorph.toOpenPartialHomeomorph.trans
      ((isOpen_lowPart.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        (Subtype.val : lowPart → Space 1)).symm.trans φ) ∈ (Space.selfStructure 1).atlas := by
  set i := isOpen_lowPart.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : lowPart → Space 1)
  refine (Space.selfStructure 1).maximal _ fun ψ hψ x hx => ?_
  simp only [OpenPartialHomeomorph.trans_source] at hx
  have hy : i.symm (σ x) ∈ φ.source := hx.1.2.2
  have ht : σ x ∈ i.target := hx.1.2.1
  obtain ⟨g, hg⟩ := GX.Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph
    isOpen_lowPart.isOpenEmbedding_subtypeVal.isLocalHomeomorph hφ hy
  obtain ⟨g', hg'⟩ := GX.Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph
    (Homeomorph.refl (Space 1)).isLocalHomeomorph hψ hx.2
  refine ⟨g⁻¹ * σ * g', ?_⟩
  have hc : ContinuousAt (fun z => i.symm (σ z)) x :=
    (i.symm.continuousAt ht).comp σ.continuous.continuousAt
  filter_upwards [hc.eventually hg, hg',
    σ.continuous.continuousAt.eventually (i.open_target.mem_nhds ht)] with z hz hz' hzt
  change φ (i.symm (σ z)) = (g⁻¹ * σ * g') • ψ z
  have e1 : (i.symm (σ z) : Space 1) = σ z := i.right_inv hzt
  rw [e1] at hz
  rw [mul_smul, mul_smul, ← hz', eq_inv_smul_iff, ← hz]
  rfl

/-- The part of the line below height 1 has infinite volume, though its height is bounded. -/
theorem not_hasFiniteTotalVolume_lowPart :
    ¬ HasFiniteTotalVolume (n := 0) (Space.openStructure isOpen_lowPart) := by
  rintro ⟨c, hc, hmem, hcov, hsum⟩
  have : Nonempty lowPart := ⟨⟨HalfSpaceModel.axisPoint 0 (1 / 2) one_half_pos, by
    show HalfSpaceModel.height _ < 1
    rw [HalfSpaceModel.height_axisPoint]; norm_num⟩⟩
  refine ManifoldStructure.not_hasFiniteVolume_selfStructure_one ?_
  set i := isOpen_lowPart.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : lowPart → Space 1) with hi
  let G : (Space 1 ≃ᵢ Space 1) → OpenPartialHomeomorph lowPart (Space 1) × Set lowPart →
      OpenPartialHomeomorph (Space 1) (Space 1) × Set (Space 1) := fun σ p =>
    (σ.toHomeomorph.toOpenPartialHomeomorph.trans (i.symm.trans p.1),
      σ ⁻¹' ((Subtype.val : lowPart → Space 1) '' p.2))
  let mid : OpenPartialHomeomorph (Space 1) (Space 1) × Set (Space 1) :=
    (OpenPartialHomeomorph.refl _, {HalfSpaceModel.axisPoint 0 1 one_pos})
  let inv : Space 1 ≃ᵢ Space 1 := HalfSpaceModel.inversion
  have himg : ∀ (σ : Space 1 ≃ᵢ Space 1), ∀ p ∈ c, (G σ p).1 '' (G σ p).2 ⊆ p.1 '' p.2 := by
    rintro σ p - _ ⟨z, ⟨y, hy, hyz⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    change p.1 y = p.1 (i.symm (σ z))
    rw [← hyz]
    exact congrArg p.1 (i.left_inv (mem_univ y)).symm
  refine ⟨G (IsometryEquiv.refl _) '' c ∪ (G inv '' c ∪ {mid}),
    (hc.image _).union ((hc.image _).union (countable_singleton _)), ?_, ?_, ?_⟩
  · rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | rfl)
    · exact ⟨trans_mem_atlas_line _ (hmem p hp).1, fun z hz => by
        obtain ⟨y, hy, hyz⟩ := hz
        refine ⟨mem_univ _, ?_⟩
        change (IsometryEquiv.refl _) z ∈ (i.symm.trans p.1).source
        rw [← hyz, OpenPartialHomeomorph.trans_source]
        exact ⟨i.map_source (mem_univ y), by
          rw [mem_preimage, show i.symm (y : Space 1) = y from i.left_inv (mem_univ y)]
          exact (hmem p hp).2 hy⟩⟩
    · exact ⟨trans_mem_atlas_line _ (hmem p hp).1, fun z hz => by
        obtain ⟨y, hy, hyz⟩ := hz
        refine ⟨mem_univ _, ?_⟩
        change inv z ∈ (i.symm.trans p.1).source
        rw [← hyz, OpenPartialHomeomorph.trans_source]
        exact ⟨i.map_source (mem_univ y), by
          rw [mem_preimage, show i.symm (y : Space 1) = y from i.left_inv (mem_univ y)]
          exact (hmem p hp).2 hy⟩⟩
    · exact ⟨GX.Structure.mem_atlas_ofLocalHomeomorph
        (Homeomorph.refl (Space 1)).isLocalHomeomorph fun _ _ => rfl, fun _ _ => mem_univ _⟩
  · refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ lowPart ∨ inv z ∈ lowPart ∨ z = HalfSpaceModel.axisPoint 0 1 one_pos := by
      rcases lt_trichotomy (HalfSpaceModel.height z) 1 with h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inr (GeodesicCircle.ext_logHeight ?_))
        show Real.log (HalfSpaceModel.height z) = Real.log (HalfSpaceModel.height _)
        rw [h, HalfSpaceModel.height_axisPoint]
      · refine Or.inr (Or.inl ?_)
        show HalfSpaceModel.height (HalfSpaceModel.inversion z) < 1
        exact (height_inversion_line z).trans_lt (inv_lt_one_of_one_lt₀ h)
    rcases hz with h | h | rfl
    · obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (hcov.symm.subset (mem_univ (⟨z, h⟩ : lowPart)))
      exact mem_iUnion₂.2 ⟨_, Or.inl (mem_image_of_mem _ hp), ⟨z, h⟩, hy, rfl⟩
    · obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (hcov.symm.subset (mem_univ (⟨inv z, h⟩ : lowPart)))
      exact mem_iUnion₂.2 ⟨_, Or.inr (Or.inl (mem_image_of_mem _ hp)), ⟨inv z, h⟩, hy, rfl⟩
    · exact mem_iUnion₂.2 ⟨mid, Or.inr (Or.inr rfl), rfl⟩
  · set μ := volume.withDensity fun z : EuclideanSpace ℝ (Fin 1) =>
      ENNReal.ofReal ((z (Fin.last 0)) ^ (0 + 1))⁻¹
    let f : OpenPartialHomeomorph (Space 1) (Space 1) × Set (Space 1) → ℝ≥0∞ := fun q =>
      μ (Space.coord (n := 0) '' (q.1 '' q.2))
    have key : ∀ σ : Space 1 ≃ᵢ Space 1, ∑' q : ↥(G σ '' c), f q ≤
        ∑' p : c, μ (Space.coord (n := 0) '' (p.1.1 '' p.1.2)) := fun σ =>
      (tsum_image_le (G σ) c f).trans
        (ENNReal.tsum_le_tsum fun p => measure_mono (image_mono (himg σ p p.2)))
    refine lt_of_le_of_lt ((ENNReal.tsum_union_le f _ _).trans (add_le_add (key _)
        ((ENNReal.tsum_union_le f _ _).trans (add_le_add (key inv) le_rfl)))) ?_
    have h0 : ∑' q : ↥({mid} : Set (OpenPartialHomeomorph (Space 1) (Space 1) × Set (Space 1))),
        f q = 0 := by
      rw [tsum_singleton mid f]
      simp only [mid, f, OpenPartialHomeomorph.refl_apply, id_eq, Set.image_id']
      exact withDensity_absolutelyContinuous volume _
        (((Set.subsingleton_singleton (a := HalfSpaceModel.axisPoint 0 1 one_pos)).image
          (Space.coord (n := 0))).measure_zero _)
    rw [h0, add_zero]
    exact ENNReal.add_lt_top.2 ⟨hsum, hsum⟩

/-- The line is complete, yet it is not complete of finite volume. -/
theorem not_isCompleteOfFiniteTotalVolume_line :
    ¬ IsCompleteOfFiniteTotalVolume (n := 0) (Space.selfStructure 1) :=
  fun h => not_hasFiniteTotalVolume_line h.2

/-- The line is complete for the distance of its paths. -/
theorem completeSpace_line : CompleteSpace (Space.selfStructure 1).Metrized :=
  completeSpace_selfStructure 0

/-- An interval of the line has finite volume. -/
theorem hasFiniteTotalVolume_interval :
    HasFiniteTotalVolume (n := 0) LineInterval.hypStructure :=
  LineInterval.exists_finite_cover

/-- An interval of the line is not complete of finite volume. -/
theorem not_isCompleteOfFiniteTotalVolume_interval :
    ¬ IsCompleteOfFiniteTotalVolume (n := 0) LineInterval.hypStructure :=
  fun h => LineInterval.not_completeSpace h.1

/-- An open part of the plane may be longer to cross than the plane: below a horosphere two
points are farther apart. -/
theorem exists_edist_lt_structureEDist :
    ∃ (U : Set (Space 2)) (hU : IsOpen U) (_ : ConnectedSpace U) (x y : U),
      edist (x : Space 2) y < structureEDist (Space.openStructure hU) x y := by
  obtain ⟨U, hU, hc, x, y, h⟩ :=
    ManifoldStructure.MetricCompletion.exists_edist_lt_edist_of_openStructure
  rw [ManifoldStructure.MetricCompletion.edist_of] at h
  exact ⟨U, hU, hc, x, y, h⟩

/-- Hyperbolic space of every dimension has infinite volume. -/
theorem not_hasFiniteTotalVolume_space (n : ℕ) :
    ¬ HasFiniteTotalVolume (Space.selfStructure (n + 1)) :=
  not_hasFiniteTotalVolume_selfStructure n

/-- In dimension three the region over the open unit square above height 1 has volume one half. -/
theorem volume_cusp_square :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (2 + 1)) =>
      ENNReal.ofReal ((z (Fin.last 2)) ^ (2 + 1))⁻¹)
        {z | (fun i => z (Fin.castSucc i)) ∈ Set.univ.pi (fun _ : Fin 2 => Ioo (0 : ℝ) 1) ∧
          1 < z (Fin.last 2)} = 1 / 2 :=
  Mostow.volume_cusp_square

/-- An open set of hyperbolic space has finite volume exactly when its measure is finite. -/
theorem hasFiniteTotalVolume_open_iff {n : ℕ} {U : Set (Space (n + 1))} (hU : IsOpen U) :
    HasFiniteTotalVolume (Space.openStructure hU) ↔
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' U) < ⊤ :=
  hasFiniteTotalVolume_openStructure_iff hU

/-- This region is of finite volume as a manifold and is not compact. -/
theorem hasFiniteTotalVolume_cusp_square :
    HasFiniteTotalVolume (n := 2) (Space.openStructure
        (isOpen_cusp (A := Set.univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 1)
          (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo))) ∧
      ¬ CompactSpace (Space.coord ⁻¹' {z : EuclideanSpace ℝ (Fin 3) |
        (fun i => z (Fin.castSucc i)) ∈ Set.univ.pi (fun _ : Fin 2 => Ioo (0 : ℝ) 1) ∧
          1 < z (Fin.last 2)}) :=
  ⟨hasFiniteTotalVolume_cusp two_pos (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
      (by simp [Real.volume_pi_Ioo]),
    not_compactSpace_cusp ⟨fun _ => 1 / 2, fun _ _ => by norm_num⟩⟩

/-- This region is not complete, so not complete of finite volume. -/
theorem not_isCompleteOfFiniteTotalVolume_cusp_square :
    ¬ IsCompleteOfFiniteTotalVolume (n := 2) (Space.openStructure
        (isOpen_cusp (A := Set.univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 1)
          (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo))) :=
  fun h => not_completeSpace_cusp (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
    ⟨fun _ => 1 / 2, fun _ _ => by norm_num⟩ h.1

/-- On the circle of length 1 the parameters `0` and `3 / 4` are `1 / 4` apart. -/
theorem structureEDist_circle :
    structureEDist (GeodesicCircle.hypStructure (L := 1) one_pos)
        (GeodesicCircle.proj 1 0) (GeodesicCircle.proj 1 (3 / 4)) = ENNReal.ofReal (1 / 4) := by
  have h := PathDistanceValues.pathEDist_proj_zero_three_quarters (L := 1) one_pos
  rwa [show (3 * (1 : ℝ) / 4) = 3 / 4 by norm_num] at h

/-- A noncompact connected manifold of dimension three is complete of finite volume: a quotient
of hyperbolic space with cusps. -/
theorem exists_isCompleteOfFiniteTotalVolume_cusped :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure (2 + 1) M),
      ConnectedSpace M ∧ HasFiniteTotalVolume S ∧ IsCompleteOfFiniteTotalVolume S ∧
        ¬ CompactSpace M :=
  exists_isCompleteOfFiniteTotalVolume_not_compactSpace

end RefAgreement.Mostow.ManifoldLinksTests

end
