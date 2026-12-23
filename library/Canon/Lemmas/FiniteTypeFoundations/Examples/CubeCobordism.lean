/-
The cube as a cobordism between two discs.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# The cube as a cobordism from `F_0` to `F_0`

The cube `[-1, 1]³` is a compact connected orientable 3-manifold whose boundary is the model
surface of genus `0` on both ends, so it is a cobordism from `F_0` to `F_0`.
-/

open Set Topology TopManifold AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

/-- The cube is convex. -/
theorem convex_standardCube : Convex ℝ standardCube := by
  intro v hv w hw a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    refine (abs_add_le _ _).trans ?_ <;>
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] <;>
    nlinarith [hv.1, hv.2.1, hv.2.2, hw.1, hw.2.1, hw.2.2]

/-- The cube is closed. -/
theorem isClosed_standardCube : IsClosed standardCube :=
  (isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).and
    ((isClosed_le (PiLp.continuous_apply 2 _ 1).abs continuous_const).and
      (isClosed_le (PiLp.continuous_apply 2 _ 2).abs continuous_const))

/-- The cube is bounded. -/
theorem isBounded_standardCube : Bornology.IsBounded standardCube := by
  refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [hw.1, hw.2.1, hw.2.2, abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]

/-- The cube is compact. -/
instance compactSpace_standardCube : CompactSpace standardCube :=
  isCompact_iff_compactSpace.1
    (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_standardCube, isBounded_standardCube⟩)

/-- The interior of the cube. -/
theorem interior_standardCube :
    interior standardCube = {q | |q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| < 1} := by
  have hc : ∀ i : Fin 3, Continuous fun q : Space => |q i| := fun i =>
    (PiLp.continuous_apply 2 _ i).abs
  refine Subset.antisymm (fun w hw => ?_) (interior_maximal
    (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩)
    ((isOpen_lt (hc 0) continuous_const).and
      ((isOpen_lt (hc 1) continuous_const).and (isOpen_lt (hc 2) continuous_const))))
  by_contra hne
  have : Filter.Tendsto (fun t : ℝ => t • w) (𝓝 1) (𝓝 w) := by
    have h : Continuous fun t : ℝ => t • w := by fun_prop
    simpa using h.tendsto 1
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), t • w ∈ standardCube :=
    (this.eventually (isOpen_interior.mem_nhds hw)).mono fun t ht => interior_subset ht
  obtain ⟨t, ⟨h0, h1, h2⟩, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  have ht1 : 1 < t := ht1
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (zero_lt_one.trans ht1)] at h0 h1 h2
  simp only [mem_ofPred_eq, not_and_or] at hne
  rcases hne with h | h | h <;> nlinarith [not_lt.1 h]

/-- The cube has interior points. -/
theorem nonempty_interior_standardCube : (interior standardCube).Nonempty :=
  ⟨0, by simp [interior_standardCube]⟩

/-- The cube is connected. -/
instance connectedSpace_standardCube : ConnectedSpace standardCube :=
  isConnected_iff_connectedSpace.1
    (convex_standardCube.isConnected (nonempty_interior_standardCube.mono interior_subset))

/-- The cube is a 3-manifold. -/
theorem isTopologicalManifold_standardCube : IsTopologicalManifold 3 standardCube := by
  obtain ⟨h, -, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_standardCube nonempty_interior_standardCube isBounded_standardCube
  rw [isClosed_standardCube.closure_eq] at h₂
  exact (isTopologicalManifold_closedBall (n := 3)).of_homeomorph
    ((h.image standardCube).trans (Homeomorph.setCongr h₂)).symm

/-- The boundary of the cube is its frontier. -/
theorem mem_boundary_standardCube (x : standardCube) :
    x ∈ boundary 3 standardCube ↔ ¬ (|(x : Space) 0| < 1 ∧ |(x : Space) 1| < 1 ∧
      |(x : Space) 2| < 1) := by
  rw [boundary_of_convex convex_standardCube nonempty_interior_standardCube
    isBounded_standardCube isClosed_standardCube]
  simp [isClosed_standardCube.frontier_eq, interior_standardCube]

/-- A point of the model of genus `0` is one of the frontier of the cube. -/
theorem mem_modelSurface_zero {q : Space} :
    q ∈ modelSurface 0 0 ↔ q ∈ standardCube ∧ ¬ (|q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| < 1) := by
  constructor
  · rintro ((⟨p, ⟨h0, h1, -, ⟨hp, -⟩ | ⟨i, -⟩⟩, rfl⟩ | ⟨hm, h2⟩) | ⟨p, ⟨h0, h1, -, ⟨hp, -⟩ | ⟨i, -⟩⟩, rfl⟩)
    · exact ⟨⟨by simpa [vertical] using h0, by simpa [vertical] using h1, by simp [vertical, hp]⟩,
        fun h => by simpa [vertical, hp] using h.2.2⟩
    · exact i.elim0
    · refine ⟨⟨hm ▸ le_max_left _ _, hm ▸ le_max_right _ _, h2⟩, fun h => ?_⟩
      exact absurd hm (max_lt h.1 h.2.1).ne
    · exact ⟨⟨by simpa [vertical] using h0, by simpa [vertical] using h1, by simp [vertical, hp]⟩,
        fun h => by simpa [vertical, hp] using h.2.2⟩
    · exact i.elim0
  · rintro ⟨⟨h0, h1, h2⟩, hn⟩
    by_cases hm : max |q 0| |q 1| = 1
    · exact Or.inl (Or.inr ⟨hm, h2⟩)
    · have hlt : |q 0| < 1 ∧ |q 1| < 1 := max_lt_iff.1 (lt_of_le_of_ne (max_le h0 h1) hm)
      have h2' : |q 2| = 1 := le_antisymm h2 (not_lt.1 fun h => hn ⟨hlt.1, hlt.2, h⟩)
      rcases (abs_eq zero_le_one).1 h2' with h | h
      · exact Or.inl (Or.inl ⟨q - vertical, ⟨by simpa [vertical] using h0,
          by simpa [vertical] using h1, by simp [vertical, h],
          Or.inl ⟨by simp [vertical, h], fun i => i.elim0⟩⟩, sub_add_cancel q _⟩)
      · exact Or.inr ⟨q + vertical, ⟨by simpa [vertical] using h0,
          by simpa [vertical] using h1, by simp [vertical, h],
          Or.inl ⟨by simp [vertical, h], fun i => i.elim0⟩⟩, add_sub_cancel_right q _⟩

/-- The inclusion of the model surface of genus `0` in the cube. -/
def cubeParam : C(modelSurface 0 0, standardCube) :=
  ⟨inclusion fun _ h => (mem_modelSurface_zero.1 h).1, continuous_inclusion _⟩

/-- It is onto the boundary. -/
theorem range_cubeParam : range cubeParam = manifoldBoundary 3 standardCube := by
  ext x
  show x ∈ range cubeParam ↔ x ∈ boundary 3 standardCube
  rw [mem_boundary_standardCube]
  constructor
  · rintro ⟨p, rfl⟩
    exact (mem_modelSurface_zero.1 p.2).2
  · exact fun h => ⟨⟨x, mem_modelSurface_zero.2 ⟨x.2, h⟩⟩, rfl⟩

/-- The cube is orientable. -/
theorem nonempty_orientation_standardCube : Nonempty (TopManifold.Orientation 3 standardCube) := by
  have hI : manifoldInterior 3 standardCube = Subtype.val ⁻¹' interior standardCube := by
    ext x
    rw [mem_preimage, interior_standardCube]
    refine ⟨fun h => ?_, fun h => fun {_} hb => (mem_boundary_standardCube x).1 hb h⟩
    by_contra hn
    exact h ((mem_boundary_standardCube x).2 hn)
  let g : manifoldInterior 3 standardCube → Space := fun x => x.1.1
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range g = interior standardCube := by
      ext q
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact Eq.subst (motive := fun s => x ∈ s) hI hx
      · intro hq
        have hm : (⟨q, interior_subset hq⟩ : standardCube) ∈ manifoldInterior 3 standardCube := by
          rw [hI]; exact hq
        exact ⟨⟨_, hm⟩, rfl⟩
    rw [this]
    exact isOpen_interior
  obtain ⟨ν⟩ := ROrientation.nonempty_euclideanSpace ℤ 3
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq g hg ν
  exact BorderedFloer.SolidTorus.nonempty_orientation_of_rOrientation
    (fun x => haveI : Nonempty (manifoldInterior 3 standardCube) := ⟨x⟩
      ⟨hg.toOpenPartialHomeomorph g, mem_univ x⟩) ρ

/-- The inclusion is an embedding. -/
theorem isEmbedding_cubeParam : IsEmbedding cubeParam :=
  IsEmbedding.inclusion fun _ h => (mem_modelSurface_zero.1 h).1

/-- The cube with the inclusion of its boundary, oriented by it. -/
def cubeCobordism : Cobordism 0 0 :=
  { carrier := standardCube
    isTopologicalManifold := isTopologicalManifold_standardCube
    compactSpace := inferInstance
    connectedSpace := inferInstance
    orientation := (exists_preservesBoundaryOrientation isTopologicalManifold_standardCube
      isEmbedding_cubeParam range_cubeParam nonempty_orientation_standardCube).choose
    param := cubeParam
    isEmbedding_param := isEmbedding_cubeParam
    range_param := range_cubeParam
    preservesBoundaryOrientation := (exists_preservesBoundaryOrientation
      isTopologicalManifold_standardCube isEmbedding_cubeParam range_cubeParam
        nonempty_orientation_standardCube).choose_spec }

/-- The first homology of the cube vanishes. -/
theorem subsingleton_firstHomology_cube : Subsingleton (firstHomology cubeCobordism.carrier) :=
  have : ContractibleSpace cubeCobordism.carrier :=
    convex_standardCube.contractibleSpace (nonempty_interior_standardCube.mono interior_subset)
  subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _

/-- The cube is a Lagrangian cobordism. -/
theorem isLagrangian_cubeCobordism : cubeCobordism.IsLagrangian := by
  have := subsingleton_firstHomology_cube
  exact ⟨Subsingleton.elim _ _, fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩

/-- The class of the cube. -/
def cubeClass : LagrangianClass 0 0 :=
  ⟨Quot.mk _ cubeCobordism, cubeCobordism, rfl, isLagrangian_cubeCobordism⟩

end FiniteTypeFoundations

end
