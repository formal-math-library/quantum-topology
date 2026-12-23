/-
Tests for `G`-manifolds.
-/
import Canon.Geometry.Manifold.GeometricStructure.GManifold
import Canon.Lemmas.Manifold.CubingTransition
import Canon.Lemmas.TopManifold.NonManifolds
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `GManifold`

The first part links the notion with Mathlib, where a pseudogroup is a `StructureGroupoid` and
a space with an atlas whose transition maps lie in it is a `ChartedSpace` with `HasGroupoid`: a
Hausdorff space of that kind is a `G`-manifold with the same atlas, and a `G`-manifold is such
a space. A family of charts indexed by a set gives the same structure as the set of its members.

The second part gives first properties: every point of a `G`-manifold has an open neighbourhood
homeomorphic to an open subset of the model space, the identity of the image of each chart is
an element of `G`, and enlarging `G` keeps the structure.

The third part gives examples and spaces that are not `G`-manifolds: the space `ℝⁿ` and the
sphere `Sⁿ` are manifolds for the pseudogroup of local `C^∞` diffeomorphisms of `ℝⁿ`; the line
with the charts `x ↦ x` and `x ↦ x ^ 3` is a manifold for the pseudogroup of all local
homeomorphisms but not for that of the local `C^∞` diffeomorphisms; the line with two origins,
which has charts around every point but is not Hausdorff, is not a `G`-manifold for any `G`;
and a one-point space is not a `G`-manifold modelled on `ℝⁿ⁺¹` for any `G`.
-/

namespace GManifold

open scoped Manifold ContDiff
open Set

section General

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]

/-! ### Links with Mathlib -/

/-- A Hausdorff charted space whose coordinate changes lie in the structure groupoid `G` is a
`G`-manifold with the same atlas. -/
theorem exists_of_hasGroupoid [ChartedSpace H M] [T2Space M] (G : StructureGroupoid H)
    [HasGroupoid M G] : ∃ S : GManifold {e | e ∈ G} M, S.atlas = _root_.atlas H M :=
  ⟨⟨_root_.atlas H M, inferInstance,
    fun x => ⟨chartAt H x, chart_mem_atlas H x, mem_chart_source H x⟩,
    fun _ hφ _ hψ => ⟨_, G.compatible hφ hψ, Setoid.refl _⟩⟩, rfl⟩

/-- A `G`-manifold for a structure groupoid `G` is a Hausdorff charted space with the same
atlas, whose coordinate changes lie in `G`. -/
theorem exists_chartedSpace (G : StructureGroupoid H) (S : GManifold {e | e ∈ G} M) :
    T2Space M ∧ ∃ c : ChartedSpace H M, c.atlas = S.atlas ∧ @HasGroupoid H _ M _ c G := by
  choose f hf hx using S.cover
  let c : ChartedSpace H M :=
    { atlas := S.atlas
      chartAt := f
      mem_chart_source := hx
      chart_mem_atlas := hf }
  refine ⟨S.t2Space, c, rfl, ?_⟩
  refine @HasGroupoid.mk _ _ _ _ _ _ fun {e e'} he he' => ?_
  obtain ⟨g, hg, h⟩ := S.compatible e he e' he'
  exact G.mem_of_eqOnSource hg h

/-- A family of charts `φ i`, indexed by a set, whose sources cover a Hausdorff space and whose
transition maps are elements of `G`, gives a `G`-manifold whose atlas is the set of the
`φ i`. -/
theorem exists_of_family [T2Space M] {G : Set (OpenPartialHomeomorph H H)} {ι : Type*}
    (φ : ι → OpenPartialHomeomorph M H) (hcover : ∀ x, ∃ i, x ∈ (φ i).source)
    (hG : ∀ i j, ∃ g ∈ G, (φ i).symm ≫ₕ φ j ≈ g) :
    ∃ S : GManifold G M, S.atlas = range φ := by
  refine ⟨⟨range φ, inferInstance, fun x => ?_, ?_⟩, rfl⟩
  · obtain ⟨i, hi⟩ := hcover x
    exact ⟨φ i, mem_range_self i, hi⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hG i j

/-! ### First properties -/

/-- Every point of a `G`-manifold has an open neighbourhood homeomorphic to an open subset of the
model space. -/
theorem exists_homeomorph_open {G : Set (OpenPartialHomeomorph H H)} (S : GManifold G M)
    (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Set H, IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  obtain ⟨φ, -, hx⟩ := S.cover x
  exact ⟨φ.source, φ.open_source, hx, φ.target, φ.open_target, ⟨φ.toHomeomorphSourceTarget⟩⟩

/-- The identity map of the image of a chart of a `G`-manifold is an element of `G`: it is the
transition map from the chart to itself. -/
theorem exists_ofSet_target_eqOnSource {G : Set (OpenPartialHomeomorph H H)} (S : GManifold G M)
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ S.atlas) :
    ∃ g ∈ G, OpenPartialHomeomorph.ofSet φ.target φ.open_target ≈ g := by
  obtain ⟨g, hg, h⟩ := S.compatible φ hφ φ hφ
  exact ⟨g, hg, Setoid.trans (Setoid.symm φ.symm_trans_self) h⟩

/-- A `G`-manifold is a `G'`-manifold, with the same atlas, for every larger collection `G'`. -/
theorem exists_of_subset {G G' : Set (OpenPartialHomeomorph H H)} (h : G ⊆ G')
    (S : GManifold G M) : ∃ S' : GManifold G' M, S'.atlas = S.atlas :=
  ⟨⟨S.atlas, S.t2Space, S.cover, fun φ hφ ψ hψ =>
    let ⟨g, hg, hg'⟩ := S.compatible φ hφ ψ hψ
    ⟨g, h hg, hg'⟩⟩, rfl⟩

/-- A Hausdorff model space, with its identity chart alone, is a `G`-manifold as soon as its
identity map is an element of `G`. -/
theorem exists_model [T2Space H] {G : Set (OpenPartialHomeomorph H H)}
    (hG : OpenPartialHomeomorph.refl H ∈ G) :
    ∃ S : GManifold G H, S.atlas = {OpenPartialHomeomorph.refl H} := by
  refine ⟨⟨{OpenPartialHomeomorph.refl H}, inferInstance,
    fun x => ⟨_, rfl, mem_univ x⟩, ?_⟩, rfl⟩
  rintro _ rfl _ rfl
  exact ⟨_, hG, by simp⟩

/-- A space that is not Hausdorff has no `G`-manifold structure. -/
theorem isEmpty_of_not_t2Space {G : Set (OpenPartialHomeomorph H H)} (h : ¬ T2Space M) :
    IsEmpty (GManifold G M) :=
  ⟨fun S => h S.t2Space⟩

end General

/-! ### Examples -/

/-- The space `ℝⁿ`, with its identity chart, is a manifold for the pseudogroup of local `C^∞`
diffeomorphisms of `ℝⁿ`. -/
theorem exists_euclideanSpace (n : ℕ) :
    ∃ S : GManifold {e | e ∈ contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin n))}
      (EuclideanSpace ℝ (Fin n)), S.atlas = {OpenPartialHomeomorph.refl _} :=
  exists_model (contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).id_mem

/-- The sphere `Sⁿ`, with its stereographic charts, is a manifold for the pseudogroup of local
`C^∞` diffeomorphisms of `ℝⁿ`. -/
theorem exists_sphere (n : ℕ) :
    ∃ S : GManifold {e | e ∈ contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin n))}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      S.atlas = _root_.atlas (EuclideanSpace ℝ (Fin n)) _ :=
  exists_of_hasGroupoid _

/-- The line with the two charts `x ↦ x` and `x ↦ x ^ 3` is a manifold for the pseudogroup of
all homeomorphisms between open subsets of the line. -/
theorem exists_cubic_continuousGroupoid :
    ∃ S : GManifold {e | e ∈ continuousGroupoid ℝ} ℝ,
      S.atlas = {OpenPartialHomeomorph.refl ℝ, Manifold.cubing.toOpenPartialHomeomorph} := by
  refine ⟨⟨_, inferInstance, fun x => ⟨OpenPartialHomeomorph.refl ℝ, mem_insert _ _, mem_univ x⟩,
    fun φ _ ψ _ => ⟨φ.symm ≫ₕ ψ, ?_, Setoid.refl _⟩⟩, rfl⟩
  change φ.symm ≫ₕ ψ ∈ continuousGroupoid ℝ
  rw [continuousGroupoid, mem_groupoid_of_pregroupoid]
  simp only [and_self_iff]

/-- The line with the two charts `x ↦ x` and `x ↦ x ^ 3` is not a manifold for the pseudogroup
of local `C^∞` diffeomorphisms of the line: the transition map from the second chart to the
first is the cube root. -/
theorem atlas_ne_cubic (S : GManifold {e | e ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ)} ℝ) :
    S.atlas ≠ {OpenPartialHomeomorph.refl ℝ, Manifold.cubing.toOpenPartialHomeomorph} := by
  intro h
  obtain ⟨g, hg, hg'⟩ := S.compatible Manifold.cubing.toOpenPartialHomeomorph
    (h ▸ mem_insert_of_mem _ rfl) (OpenPartialHomeomorph.refl ℝ) (h ▸ mem_insert _ _)
  exact Manifold.not_cubing_symm_trans_refl_eqOnSource (by simp) hg hg'

/-! ### Spaces that are not `G`-manifolds -/

/-- The line with two origins, in which every point has a chart with values in `ℝ¹`, is not a
`G`-manifold for any `G`: it is not Hausdorff. -/
theorem isEmpty_lineWithTwoOrigins
    (G : Set (OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) :
    IsEmpty (GManifold G (DoubledPoint ℝ 0)) :=
  isEmpty_of_not_t2Space not_t2Space_lineWithTwoOrigins

/-- A one-point space is not a `G`-manifold modelled on `ℝⁿ⁺¹` for any `G`: no chart contains
the point. -/
theorem isEmpty_punit (n : ℕ)
    (G : Set (OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))))) : IsEmpty (GManifold G PUnit) :=
  ⟨fun S => by
    obtain ⟨φ, -, hx⟩ := S.cover PUnit.unit
    exact φ.notMem_source_of_subsingleton _ hx⟩

end GManifold
