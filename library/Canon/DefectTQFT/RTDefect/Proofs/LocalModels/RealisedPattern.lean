/-
The topological walls of defect surfaces and cobordisms.
-/
import Canon.DefectTQFT.RTDefect.Data
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.ComplexPattern
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndPrisms
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RealisedEquivalence
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallVertices

/-!
# The topological walls of defect surfaces and cobordisms

The manifold of a defect cobordism is also the space of its decorated bordism with a cylinder at
each end, relative to the ends.  Read there the walls have wall vertices off the ends, so without
strata below the walls they are tame in the interior; the circles on a surface are tame everywhere.
Near the ends the front side of the walls is the product of that of the circles.

## Main definitions and results

* `FieldTheoryResults.RTDefect.collaredSpace`: the collared complex onto the manifold.
* `FieldTheoryResults.RTDefect.surfacePattern`, `FieldTheoryResults.RTDefect.cobordismPattern`: the walls.
* `FieldTheoryResults.RTDefect.isTameOn_surfacePattern`, `FieldTheoryResults.RTDefect.isTameOn_cobordismPattern`.
* `FieldTheoryResults.RTDefect.eventually_mem_front_cobordismPattern`: inside, the front is that of the
  complex; `FieldTheoryResults.RTDefect.mem_front_inEnd`, `FieldTheoryResults.RTDefect.mem_front_outEnd`: on the ends
  it is that of the circles.
-/

open Set Filter Topology CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : DefectData.{w} 3} {S S' : DefectSurface D}

/-- The data put two points around every wall. -/
def HasTwoSidedWalls (D : DefectData.{w} 3) : Prop :=
  ∀ y, ∃ la lb, D.adjacency 2 y 1 = Class.mk (twoPointSphere la lb)

/-- A complex has no strata of lines or points. -/
def HasNoLowerStrata {c : ℕ} (P : StratifiedComplex D.Label c) : Prop :=
  ∀ s x, P.label s = some x → (2 : Fin 4) ≤ x.1

/-- The chosen absorption of the collars. -/
def collarIso (M : DefectCobordism S S') :
    Iso M.shape.collaredBordism.complex M.shape.complex :=
  (DefectBordism.isoRelEnds_collared M.shape).choose

/-- The space of the collared complex of a defect cobordism is its manifold. -/
def collaredSpace (M : DefectCobordism S S') :
    M.shape.collaredBordism.complex.Space ≃ₜ M.toExtendedBordismB.toBordismB.carrier :=
  (collarIso M).toHomeomorph.trans (bordismSpace M)

/-- The strata of a point are those of the complex of the cobordism. -/
theorem labelAt_collaredSpace (M : DefectCobordism S S')
    (x : M.toExtendedBordismB.toBordismB.carrier) :
    M.shape.collaredBordism.complex.labelAt ((collaredSpace M).symm x) =
      M.shape.complex.labelAt ((bordismSpace M).symm x) := by
  rw [← (collarIso M).labelAt_eq]
  exact congrArg _ ((collarIso M).toHomeomorph.apply_symm_apply _)

/-- A collared complex has no lower strata when the complex has none. -/
theorem hasNoLowerStrata_collared (M : DefectCobordism S S')
    (h : HasNoLowerStrata M.shape.complex) : HasNoLowerStrata M.shape.collaredBordism.complex := by
  intro s x hs
  obtain ⟨a, ha⟩ := exists_support_eq (mem_faces.2 (by rw [hs]; rfl) :
    s ∈ M.shape.collaredBordism.complex.faces)
  have := (collarIso M).labelAt_eq a
  rw [labelAt, labelAt, ha, hs] at this
  exact h _ _ this

/-- An isomorphism fixing a marked complex carries a point of a marked simplex to the point with
the same coordinates in the second marking. -/
theorem exists_markPoint_eq_of_fixes {c : ℕ} {E : StratifiedComplex D.Label (c + 1)}
    {P Q : StratifiedComplex D.Label c} {e : Iso P Q} {f f' : ℕ → ℕ} (he : e.Fixes E.faces f f')
    (hf : InjOn f E.vertices) {q : P.Space} {t : Finset ℕ} (ht : t ∈ E.faces)
    (hq : t.image f = P.support q.1) :
    ∃ z : E.Space, markPoint f' E.vertexFinset z.1 = (e.toHomeomorph q).1 := by
  classical
  have hinj : InjOn f t := fun a ha b hb =>
    hf (mem_vertices_of_mem ht ha) (mem_vertices_of_mem ht hb)
  let w : ℕ → ℝ := fun a => if a ∈ t then q.1 (f a) else 0
  have h0 : ∀ a, 0 ≤ w a := fun a => by
    simp only [w]
    split_ifs
    exacts [q.2.1 _, le_rfl]
  have h1 : ∑ a ∈ t, w a = 1 := by
    rw [Finset.sum_congr rfl fun a ha => if_pos ha, ← Finset.sum_image hinj, hq]
    exact sum_eq_one _ q (Finset.filter_subset _ _) subset_rfl
  obtain ⟨y, hy, hy'⟩ := he t ht w h0 h1
  obtain rfl : y = q := Subtype.ext <| funext fun p => by
    rw [hy]
    by_cases hp : p ∈ t.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      rw [markPoint, Finset.sum_eq_single_of_mem a]
      · exact if_pos ha
      · exact Finset.mem_filter.2 ⟨ha, rfl⟩
      · exact fun b hb hne => absurd
          (hinj (Finset.mem_filter.1 hb).1 ha (Finset.mem_filter.1 hb).2) hne
    · rw [eq_zero_of_support_subset q subset_rfl (fun h => hp (hq ▸ h))]
      exact Finset.sum_eq_zero fun b hb => absurd (Finset.mem_image.2
        ⟨b, (Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2⟩) hp
  refine ⟨⟨w, mem_points_of_mem_faces ht h0 (fun a ha => if_neg ha) h1⟩, Eq.trans ?_ hy'.symm⟩
  funext p
  exact (Finset.sum_subset (Finset.filter_subset_filter _ (subset_vertexFinset ht))
    fun b hb hb' => if_neg fun h => hb' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hb).2⟩)).symm

/-- A point of a collared incoming end goes to that end of the manifold. -/
theorem exists_collaredSpace_eq_inEnd (M : DefectCobordism S S')
    (q : M.shape.collaredBordism.complex.Space) {t : Finset ℕ} (ht : t ∈ S.shape.complex.faces)
    (hq : t.image M.shape.collaredBordism.inMap = M.shape.collaredBordism.complex.support q.1) :
    ∃ z, M.toExtendedBordismB.toBordismB.inEnd z = collaredSpace M q := by
  obtain ⟨z, hz⟩ := exists_markPoint_eq_of_fixes (e := collarIso M)
    (DefectBordism.isoRelEnds_collared M.shape).choose_spec.1
    M.shape.collaredBordism.injOn_in ht hq
  exact ⟨surfaceSpace S z,
    (bordismSpace_inPoint M z).symm.trans (congrArg (bordismSpace M) (Subtype.ext hz))⟩

/-- A point of a collared outgoing end goes to that end of the manifold. -/
theorem exists_collaredSpace_eq_outEnd (M : DefectCobordism S S')
    (q : M.shape.collaredBordism.complex.Space) {t : Finset ℕ} (ht : t ∈ S'.shape.complex.faces)
    (hq : t.image M.shape.collaredBordism.outMap = M.shape.collaredBordism.complex.support q.1) :
    ∃ z, M.toExtendedBordismB.toBordismB.outEnd z = collaredSpace M q := by
  obtain ⟨z, hz⟩ := exists_markPoint_eq_of_fixes (e := collarIso M)
    (DefectBordism.isoRelEnds_collared M.shape).choose_spec.2
    M.shape.collaredBordism.injOn_out ht hq
  exact ⟨surfaceSpace S' z,
    (bordismSpace_outPoint M z).symm.trans (congrArg (bordismSpace M) (Subtype.ext hz))⟩

/-- The topological circles on a defect surface. -/
def surfacePattern (S : DefectSurface D) (col : D.Label 2 → Option (WallAlgebra θ)) :
    WallPattern θ S.toExtendedSurface.surface.carrier :=
  complexPattern (surfaceSpace S) col

/-- The topological walls of a defect cobordism. -/
def cobordismPattern (M : DefectCobordism S S') (col : D.Label 2 → Option (WallAlgebra θ)) :
    WallPattern θ M.toExtendedBordismB.toBordismB.carrier :=
  { complexPattern (collaredSpace M) col with
    front := (collaredSpace M).symm ⁻¹' endFront M.shape }

variable {col : D.Label 2 → Option (WallAlgebra θ)}

/-- **The circles on a defect surface are tame.** -/
theorem isTameOn_surfacePattern (hD : HasTwoSidedWalls D)
    (hS : HasNoLowerStrata S.shape.complex) : (surfacePattern S col).IsTameOn 2 univ :=
  isTameOn_complexPattern le_rfl rfl S.shape.frontier hS fun _ ⟨⟨_, _, hy, _⟩, _⟩ =>
    exists_isWallVertex_surface hS hD hy

/-- A point of a wall in the interior has a wall vertex in the collared complex. -/
theorem exists_isWallVertex_interior (hD : HasTwoSidedWalls D) {M : DefectCobordism S S'}
    (hM : HasNoLowerStrata M.shape.complex) {x : M.toExtendedBordismB.toBordismB.carrier}
    (hx : x ∈ (cobordismPattern M col).support)
    (hi : x ∈ (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) :
    ∃ v, 0 < ((collaredSpace M).symm x).1 v ∧
      IsWallVertex M.shape.collaredBordism.complex v := by
  obtain ⟨y, A, hy, -⟩ := hx
  have hb := Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi
  refine exists_isWallVertex_collaredBordism M.shape (hasNoLowerStrata_collared M hM) hD hy
    (fun t ht e => hb ?_) fun t ht e => hb ?_
  · obtain ⟨z, hz⟩ := exists_collaredSpace_eq_inEnd M _ ht e
    rw [M.toExtendedBordismB.toBordismB.boundary_eq]
    exact Or.inl ⟨(Manifold.halfLineMk 0, z), by simp [Manifold.halfLineMk],
      hz.trans ((collaredSpace M).apply_symm_apply x)⟩
  · obtain ⟨z, hz⟩ := exists_collaredSpace_eq_outEnd M _ ht e
    rw [M.toExtendedBordismB.toBordismB.boundary_eq]
    exact Or.inr ⟨(Manifold.halfLineMk 0, z), by simp [Manifold.halfLineMk],
      hz.trans ((collaredSpace M).apply_symm_apply x)⟩

/-- Near an interior point of a wall the front side is that of the collared complex. -/
theorem eventually_mem_front_cobordismPattern (hD : HasTwoSidedWalls D) {M : DefectCobordism S S'}
    (hM : HasNoLowerStrata M.shape.complex) {x : M.toExtendedBordismB.toBordismB.carrier}
    (hx : x ∈ (cobordismPattern M col).support)
    (hi : x ∈ (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) :
    ∀ᶠ w in 𝓝 x, w ∈ (cobordismPattern M col).front ↔
      w ∈ (complexPattern (collaredSpace M) col).front := by
  obtain ⟨y, A, hy, hA⟩ := id hx
  exact (collaredSpace M).symm.continuous.continuousAt.eventually
    (eventually_mem_endFront_iff M.shape (hasNoLowerStrata_collared M hM) hD hy
      (exists_isWallVertex_interior hD hM hx hi))

/-- **The walls of a defect cobordism are tame in the interior.** -/
theorem isTameOn_cobordismPattern (hD : HasTwoSidedWalls D) (M : DefectCobordism S S')
    (hM : HasNoLowerStrata M.shape.complex) :
    (cobordismPattern M col).IsTameOn 3 ((𝓡∂ (2 + 1)).interior _) :=
  have h : (complexPattern (collaredSpace M) col).IsTameOn 3
      ((𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) :=
    isTameOn_complexPattern zero_le_one rfl M.shape.collaredBordism.frontier
      (hasNoLowerStrata_collared M hM) fun _ hx => exists_isWallVertex_interior hD hM hx.1 hx.2
  { isClosed := h.isClosed
    eventually_colour_eq := h.eventually_colour_eq
    exists_chart := fun x hx => by
      obtain ⟨φ, hxφ, hφ⟩ := h.exists_chart x hx
      obtain ⟨U, hUsub, hU, hxU⟩ := _root_.mem_nhds_iff.1
        (eventually_mem_front_cobordismPattern hD hM hx.1 hx.2)
      refine ⟨φ.restrOpen U hU, ⟨hxφ, hxU⟩, fun w hw => ⟨(hφ w hw.1).1, fun h0 => ?_, fun h0 => ?_⟩⟩
      · exact (hUsub hw.2).2 ((hφ w hw.1).2.1 h0)
      · exact fun h' => (hφ w hw.1).2.2 h0 ((hUsub hw.2).1 h') }

/-- The collared incoming end in the manifold. -/
theorem collaredSpace_inPrism_zero (M : DefectCobordism S S') (z : S.shape.complex.Space) :
    collaredSpace M (inPrism M.shape (z, ⟨0, by norm_num⟩)) =
      M.toExtendedBordismB.toBordismB.inEnd (surfaceSpace S z) := by
  rw [← bordismSpace_inPoint]
  have h : inPrism M.shape (z, ⟨0, by norm_num⟩) = markedPoint M.shape.collaredBordism.injOn_in
      (fun _ hs => Prebordism.image_in_mem_faces M.shape.collaredBordism.hasEnds hs) z :=
    Subtype.ext (inPrism_zero M.shape z)
  rw [h]
  exact congrArg (bordismSpace M) (iso_markedPoint _
    (DefectBordism.isoRelEnds_collared M.shape).choose_spec.1 _ _ _ _ z)

/-- The collared outgoing end in the manifold. -/
theorem collaredSpace_outPrism_two (M : DefectCobordism S S') (z : S'.shape.complex.Space) :
    collaredSpace M (outPrism M.shape (z, ⟨2, by norm_num⟩)) =
      M.toExtendedBordismB.toBordismB.outEnd (surfaceSpace S' z) := by
  rw [← bordismSpace_outPoint]
  have h : outPrism M.shape (z, ⟨2, by norm_num⟩) = markedPoint M.shape.collaredBordism.injOn_out
      (fun _ hs => Prebordism.image_out_mem_faces M.shape.collaredBordism.hasEnds hs) z :=
    Subtype.ext (outPrism_two M.shape z)
  rw [h]
  exact congrArg (bordismSpace M) (iso_markedPoint _
    (DefectBordism.isoRelEnds_collared M.shape).choose_spec.2 _ _ _ _ z)

/-- The strata at the incoming end are those of the surface. -/
theorem labelAt_collaredSpace_inEnd (M : DefectCobordism S S')
    (p : S.toExtendedSurface.surface.carrier) :
    M.shape.collaredBordism.complex.labelAt
        ((collaredSpace M).symm (M.toExtendedBordismB.toBordismB.inEnd p)) =
      S.shape.complex.labelAt ((surfaceSpace S).symm p) := by
  conv_lhs => rw [← (surfaceSpace S).apply_symm_apply p, ← collaredSpace_inPrism_zero,
    Homeomorph.symm_apply_apply]
  exact labelAt_prismMap _ _ _

/-- The strata at the outgoing end are those of the surface. -/
theorem labelAt_collaredSpace_outEnd (M : DefectCobordism S S')
    (p : S'.toExtendedSurface.surface.carrier) :
    M.shape.collaredBordism.complex.labelAt
        ((collaredSpace M).symm (M.toExtendedBordismB.toBordismB.outEnd p)) =
      S'.shape.complex.labelAt ((surfaceSpace S').symm p) := by
  conv_lhs => rw [← (surfaceSpace S').apply_symm_apply p, ← collaredSpace_outPrism_two,
    Homeomorph.symm_apply_apply]
  exact labelAt_prismMap _ _ _

/-- At the incoming end the front side is that of the circles. -/
theorem mem_front_inEnd (M : DefectCobordism S S') (p : S.toExtendedSurface.surface.carrier) :
    M.toExtendedBordismB.toBordismB.inEnd p ∈ (cobordismPattern M col).front ↔
      p ∈ (surfacePattern S col).front := by
  show (collaredSpace M).symm _ ∈ endFront M.shape ↔ _
  conv_lhs => rw [← (surfaceSpace S).apply_symm_apply p, ← collaredSpace_inPrism_zero,
    Homeomorph.symm_apply_apply]
  exact mem_endFront_inPrism M.shape (by norm_num)

/-- At the outgoing end the front side is that of the circles. -/
theorem mem_front_outEnd (M : DefectCobordism S S') (p : S'.toExtendedSurface.surface.carrier) :
    M.toExtendedBordismB.toBordismB.outEnd p ∈ (cobordismPattern M col).front ↔
      p ∈ (surfacePattern S' col).front := by
  show (collaredSpace M).symm _ ∈ endFront M.shape ↔ _
  conv_lhs => rw [← (surfaceSpace S').apply_symm_apply p, ← collaredSpace_outPrism_two,
    Homeomorph.symm_apply_apply]
  exact mem_endFront_outPrism M.shape (by norm_num)

/-- The defect data of theories with surface defects put the two regions of a wall around it. -/
theorem hasTwoSidedWalls_rtDefectData {k : Type w} [Field k] {ι : Type (w + 1)}
    {C : ι → Type (w + 1)} [∀ i, Category.{w} (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (P : ∀ i j, FoldedProduct k (θ i) (θ j))
    (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)) :
    HasTwoSidedWalls (rtDefectData P E) :=
  fun (y : WallLabel P) => ⟨y.source, y.target,
    by rfl⟩

end FieldTheoryResults.RTDefect

end
