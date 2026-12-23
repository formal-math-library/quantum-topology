/-
The walls of a union of defect cobordisms.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.RoomCongr
import Canon.DefectTQFT.RTDefect.Proofs.Value.Laws
import Canon.DefectTQFT.RTDefect.Proofs.Value.Sum
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.UnionSpace
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.WallTransfer

/-!
# The walls of a union of defect cobordisms

The circles of a disjoint union of defect surfaces are those of the summands, and a homeomorphism
relative to the ends that preserves orientation carries the walls of two defect cobordisms, side
by side, to those of their union.

## Main results

* `FieldTheoryResults.RTDefect.isCarried_surfacePattern_sum`: the circles of a union.
* `FieldTheoryResults.RTDefect.exists_unionRooms`: the manifold of a union.
* `FieldTheoryResults.RTDefect.isCarried_sumPattern_roomPattern`: its walls, for every category and choice
  of labels.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect BordismB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : DefectData.{w} 3} {col : D.Label 2 → Option (WallAlgebra θ)}

/-- Where a marking keeps the stars of vertices, wall vertices go to wall vertices and near wall
points front sides to front sides. -/
theorem eventually_mem_frontSet_part {c : ℕ} (hc : c ≤ 1) {P C₀ : StratifiedComplex D.Label c}
    {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) (hfs : ∀ s ∈ P.faces, s.image f ∈ C₀.faces)
    (hlink : ∀ v ∈ P.vertices, C₀.link (f v) = (P.link v).map f ∧ C₀.label {f v} = P.label {v})
    {x : P.Space} {y : D.Label 2} (hy : P.labelAt x = some ⟨2, y⟩)
    (hv : ∃ v, 0 < x.1 v ∧ IsWallVertex P v) :
    (∃ u, 0 < (markedPoint hf hfs x).1 u ∧ IsWallVertex C₀ u) ∧
      ∀ᶠ w in 𝓝 x, markedPoint hf hfs w ∈ frontSet C₀ ↔ w ∈ frontSet P := by
  obtain ⟨v, hxv, y', la, lb, ⟨M⟩⟩ := hv
  obtain rfl : y' = y := by
    rcases M.labelAt_coord x hxv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hy] at h <;> simp at h
    exact h.symm
  have hvP : v ∈ P.vertices :=
    mem_vertices_of_mem (mem_faces.2 (by rw [M.label]; rfl)) (Finset.mem_singleton_self v)
  obtain ⟨hlk, hlb⟩ := hlink v hvP
  have hlab : C₀.label {f v} = some ⟨2, y'⟩ := hlb.trans M.label
  obtain ⟨M', -⟩ := M.exists_transfer hf hfs hlab hlk
  refine ⟨⟨f v, ?_, _, _, _, ⟨M'⟩⟩,
    eventually_markedPoint_mem_frontSet hc hf hfs M hlab hlk hxv hy⟩
  rwa [markedPoint_apply hf hfs x hvP]

section Part

variable {S S' A B : DefectSurface D} {N : DefectCobordism A B} {X : DefectCobordism S S'}
  {C₀ : StratifiedComplex D.Label 0} {f : ℕ → ℕ}
  {hf : Set.InjOn f N.shape.collaredBordism.complex.vertices}
  {hfs : ∀ s ∈ N.shape.collaredBordism.complex.faces, s.image f ∈ C₀.faces}
  {a : Iso C₀ X.shape.collaredBordism.complex}
  {j : N.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}

/-- The strata of a part in the union. -/
theorem labelAt_part
    (hl : ∀ z, C₀.labelAt (markedPoint hf hfs z) = N.shape.collaredBordism.complex.labelAt z)
    (hj : ∀ z, j (collaredSpace N z) = collaredSpace X (a.toHomeomorph (markedPoint hf hfs z)))
    (p : N.toExtendedBordismB.toBordismB.carrier) :
    X.shape.collaredBordism.complex.labelAt ((collaredSpace X).symm (j p)) =
      N.shape.collaredBordism.complex.labelAt ((collaredSpace N).symm p) := by
  obtain ⟨z, rfl⟩ := (collaredSpace N).surjective p
  rw [hj, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, a.labelAt_eq, hl]

/-- The walls of a part in the union. -/
theorem mem_support_part
    (hl : ∀ z, C₀.labelAt (markedPoint hf hfs z) = N.shape.collaredBordism.complex.labelAt z)
    (hj : ∀ z, j (collaredSpace N z) = collaredSpace X (a.toHomeomorph (markedPoint hf hfs z)))
    (p : N.toExtendedBordismB.toBordismB.carrier) :
    j p ∈ (cobordismPattern X col).support ↔ p ∈ (cobordismPattern N col).support :=
  exists_congr fun y => exists_congr fun A => by rw [labelAt_part hl hj]

/-- The colours of a part in the union. -/
theorem colour_part
    (hl : ∀ z, C₀.labelAt (markedPoint hf hfs z) = N.shape.collaredBordism.complex.labelAt z)
    (hj : ∀ z, j (collaredSpace N z) = collaredSpace X (a.toHomeomorph (markedPoint hf hfs z)))
    (p : (cobordismPattern N col).support) (hp : j p.1 ∈ (cobordismPattern X col).support) :
    (cobordismPattern X col).colour ⟨j p.1, hp⟩ = (cobordismPattern N col).colour p := by
  obtain ⟨y, A, hy, -⟩ := p.2
  exact Option.some_inj.1 <| (colour_complexPattern (h := collaredSpace X) ⟨_, hp⟩
    ((labelAt_part hl hj p.1).trans hy)).symm.trans
      (colour_complexPattern (h := collaredSpace N) p hy)

/-- The front sides of a part in the union, near interior points of walls. -/
theorem eventually_mem_front_part (hD : HasTwoSidedWalls D)
    (hN : HasNoLowerStrata N.shape.complex) (hX : HasNoLowerStrata X.shape.complex)
    (hl : ∀ z, C₀.labelAt (markedPoint hf hfs z) = N.shape.collaredBordism.complex.labelAt z)
    (hlink : ∀ v ∈ N.shape.collaredBordism.complex.vertices,
      C₀.link (f v) = (N.shape.collaredBordism.complex.link v).map f ∧
        C₀.label {f v} = N.shape.collaredBordism.complex.label {v})
    (hj : ∀ z, j (collaredSpace N z) = collaredSpace X (a.toHomeomorph (markedPoint hf hfs z)))
    (hjc : Continuous j) {p : N.toExtendedBordismB.toBordismB.carrier}
    (hp : p ∈ (cobordismPattern N col).support)
    (hpi : p ∈ (𝓡∂ (2 + 1)).interior N.toExtendedBordismB.toBordismB.carrier)
    (hji : j p ∈ (𝓡∂ (2 + 1)).interior X.toExtendedBordismB.toBordismB.carrier) :
    ∀ᶠ q in 𝓝 p, j q ∈ (cobordismPattern X col).front ↔ q ∈ (cobordismPattern N col).front := by
  obtain ⟨y, A, hy, -⟩ := id hp
  have hjp : j p ∈ (cobordismPattern X col).support := (mem_support_part hl hj p).2 hp
  set z := (collaredSpace N).symm p with hz
  obtain ⟨hQ, hpart⟩ := eventually_mem_frontSet_part zero_le_one hf hfs hlink hy
    (exists_isWallVertex_interior hD hN hp hpi)
  have hsym : ∀ q, (collaredSpace X).symm (j q) =
      a.toHomeomorph (markedPoint hf hfs ((collaredSpace N).symm q)) := fun q => by
    rw [Homeomorph.symm_apply_eq, ← hj, Homeomorph.apply_symm_apply]
  have hXv := exists_isWallVertex_interior hD hX hjp hji
  rw [hsym] at hXv
  have hiso := eventually_mem_frontSet_iso zero_le_one a ((hl z).trans hy) hQ hXv
  filter_upwards [eventually_mem_front_cobordismPattern hD hN hp hpi,
    hjc.continuousAt.eventually (eventually_mem_front_cobordismPattern hD hX hjp hji),
    (collaredSpace N).symm.continuous.continuousAt.eventually
      (((continuous_markedPoint hf hfs).continuousAt.eventually hiso).and hpart)] with q h₁ h₂ h₃
  rw [h₁, h₂]
  show (collaredSpace X).symm (j q) ∈ frontSet _ ↔ (collaredSpace N).symm q ∈ frontSet _
  rw [hsym]
  exact h₃.1.trans h₃.2

end Part

variable {S T S' T' : DefectSurface D}
  {T₁ : TriangulationB (S.toExtendedSurface.sum T.toExtendedSurface).surface.carrier}
  {v₁ : Fin T₁.numVertices → ℕ}
  {h₁ : IsRealisation (S.shape.tensor T.shape).complex T₁ v₁
    (S.toExtendedSurface.sum T.toExtendedSurface).surface.orientation 2}
  {T₁' : TriangulationB (S'.toExtendedSurface.sum T'.toExtendedSurface).surface.carrier}
  {v₁' : Fin T₁'.numVertices → ℕ}
  {h₁' : IsRealisation (S'.shape.tensor T'.shape).complex T₁' v₁'
    (S'.toExtendedSurface.sum T'.toExtendedSurface).surface.orientation 2}

/-- **The circles of a disjoint union** of surfaces without strata below the walls are those of
the summands. -/
theorem isCarried_surfacePattern_sum (hD : HasTwoSidedWalls D)
    (hS : HasNoLowerStrata S.shape.complex) (hT : HasNoLowerStrata T.shape.complex)
    (hl : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (evenPoint S.shape.complex T.shape.complex a) = Sum.inl (surfaceSpace S a))
    (hr : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (oddPoint S.shape.complex T.shape.complex a) = Sum.inr (surfaceSpace T a)) :
    (sumPattern (surfacePattern S col) (surfacePattern T col)).IsCarried id
      (surfacePattern (sumSurface S T T₁ v₁ h₁) col) := by
  let U := sumSurface S T T₁ v₁ h₁
  have hel : ∀ p, (surfaceSpace U).symm (Sum.inl p) =
      evenPoint S.shape.complex T.shape.complex ((surfaceSpace S).symm p) := fun p => by
    refine (Homeomorph.symm_apply_eq _).2 ?_
    exact ((hl _).trans (congrArg Sum.inl ((surfaceSpace S).apply_symm_apply p))).symm
  have her : ∀ p, (surfaceSpace U).symm (Sum.inr p) =
      oddPoint S.shape.complex T.shape.complex ((surfaceSpace T).symm p) := fun p => by
    refine (Homeomorph.symm_apply_eq _).2 ?_
    exact ((hr _).trans (congrArg Sum.inr ((surfaceSpace T).apply_symm_apply p))).symm
  have hll : ∀ p, U.shape.complex.labelAt ((surfaceSpace U).symm (Sum.inl p)) =
      S.shape.complex.labelAt ((surfaceSpace S).symm p) := fun p =>
    (congrArg U.shape.complex.labelAt (hel p)).trans (labelAt_evenPoint _ _ _)
  have hlr : ∀ p, U.shape.complex.labelAt ((surfaceSpace U).symm (Sum.inr p)) =
      T.shape.complex.labelAt ((surfaceSpace T).symm p) := fun p =>
    (congrArg U.shape.complex.labelAt (her p)).trans (labelAt_oddPoint _ _ _)
  have hsl : ∀ p, Sum.inl p ∈ (surfacePattern U col).support ↔ p ∈ (surfacePattern S col).support :=
    fun p => exists_congr fun y => exists_congr fun A => by rw [hll]
  have hsr : ∀ p, Sum.inr p ∈ (surfacePattern U col).support ↔ p ∈ (surfacePattern T col).support :=
    fun p => exists_congr fun y => exists_congr fun A => by rw [hlr]
  refine ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · rcases x with p | p
    · exact (hsl p).trans (inl_mem_support_sumPattern _ _ p).symm
    · exact (hsr p).trans (inr_mem_support_sumPattern _ _ p).symm
  · rcases x with p | p
    · obtain ⟨y, A, hy, -⟩ := (inl_mem_support_sumPattern _ _ p).1 hx
      rw [nhds_inl, eventually_map]
      filter_upwards [(surfaceSpace S).symm.continuous.continuousAt.eventually
        (eventually_mem_frontSet_part (C₀ := sumComplex S.shape.complex T.shape.complex) le_rfl
          (injOn_two_mul _) (image_even_mem_sumComplex _ _) (fun _ hv => link_even hv) hy
          (exists_isWallVertex_surface hS hD hy)).2] with q hq
      refine (iff_of_eq (congrArg (· ∈ frontSet U.shape.complex) (hel q))).trans (hq.trans ?_)
      simp [sumPattern, surfacePattern, complexPattern]
    · obtain ⟨y, A, hy, -⟩ := (inr_mem_support_sumPattern _ _ p).1 hx
      rw [nhds_inr, eventually_map]
      filter_upwards [(surfaceSpace T).symm.continuous.continuousAt.eventually
        (eventually_mem_frontSet_part (C₀ := sumComplex S.shape.complex T.shape.complex) le_rfl
          (injOn_two_mul_add_one _) (image_odd_mem_sumComplex _ _) (fun _ hv => link_odd hv) hy
          (exists_isWallVertex_surface hT hD hy)).2] with q hq
      refine (iff_of_eq (congrArg (· ∈ frontSet U.shape.complex) (her q))).trans (hq.trans ?_)
      simp [sumPattern, surfacePattern, complexPattern]
  · obtain ⟨p | p, hp⟩ := x
    · have hp' := (inl_mem_support_sumPattern _ _ p).1 hp
      obtain ⟨y, A, hy, -⟩ := id hp'
      exact Option.some_inj.1 <| (colour_complexPattern (h := surfaceSpace U)
        ⟨Sum.inl p, (hsl p).2 hp'⟩ ((hll p).trans hy)).symm.trans
          (colour_complexPattern (h := surfaceSpace S) ⟨p, hp'⟩ hy)
    · have hp' := (inr_mem_support_sumPattern _ _ p).1 hp
      obtain ⟨y, A, hy, -⟩ := id hp'
      exact Option.some_inj.1 <| (colour_complexPattern (h := surfaceSpace U)
        ⟨Sum.inr p, (hsr p).2 hp'⟩ ((hlr p).trans hy)).symm.trans
          (colour_complexPattern (h := surfaceSpace T) ⟨p, hp'⟩ hy)

/-- At the incoming end the walls are the circles. -/
theorem inEnd_mem_support_cobordismPattern {A B : DefectSurface D} (N : DefectCobordism A B)
    (p : A.toExtendedSurface.surface.carrier) :
    N.toExtendedBordismB.toBordismB.inEnd p ∈ (cobordismPattern N col).support ↔
      p ∈ (surfacePattern A col).support :=
  exists_congr fun z => exists_congr fun c => by rw [labelAt_collaredSpace_inEnd]

/-- At the outgoing end the walls are the circles. -/
theorem outEnd_mem_support_cobordismPattern {A B : DefectSurface D} (N : DefectCobordism A B)
    (p : B.toExtendedSurface.surface.carrier) :
    N.toExtendedBordismB.toBordismB.outEnd p ∈ (cobordismPattern N col).support ↔
      p ∈ (surfacePattern B col).support :=
  exists_congr fun z => exists_congr fun c => by rw [labelAt_collaredSpace_outEnd]

/-- Near a point of the first summand of a disjoint union only that summand matters. -/
theorem eventually_nhds_inl {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}
    {P : Y ⊕ Z → Prop} (h : ∀ᶠ q in 𝓝 y, P (Sum.inl q)) : ∀ᶠ x in 𝓝 (Sum.inl y), P x := by
  rw [nhds_inl, eventually_map]
  exact h

/-- Near a point of the second summand of a disjoint union only that summand matters. -/
theorem eventually_nhds_inr {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {z : Z}
    {P : Y ⊕ Z → Prop} (h : ∀ᶠ q in 𝓝 z, P (Sum.inr q)) : ∀ᶠ x in 𝓝 (Sum.inr z), P x := by
  rw [nhds_inr, eventually_map]
  exact h

/-- The front side of a disjoint union in the first summand. -/
theorem inl_mem_front_sumPattern {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (W : WallPattern θ Y) (W' : WallPattern θ Z) (y : Y) :
    Sum.inl y ∈ (sumPattern W W').front ↔ y ∈ W.front := by
  simp [sumPattern]

/-- The front side of a disjoint union in the second summand. -/
theorem inr_mem_front_sumPattern {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (W : WallPattern θ Y) (W' : WallPattern θ Z) (z : Z) :
    Sum.inr z ∈ (sumPattern W W').front ↔ z ∈ W'.front := by
  simp [sumPattern]

/-- A twist of a collar of a union twists that of a summand. -/
theorem collarTwist_sumCollar_inl {Y Y' Z Z' : Type*} {c : EuclideanHalfSpace 1 × Y → Z}
    {c' : EuclideanHalfSpace 1 × Y' → Z'} (hc : Injective c) (hc' : Injective c')
    (φ : ℝ → ℝ) (w : Z) :
    Manifold.collarTwist (Manifold.sumCollar c c') φ (Sum.inl w) =
      Sum.inl (Manifold.collarTwist c φ w) := by
  by_cases h : w ∈ range c
  · obtain ⟨⟨t, y⟩, rfl⟩ := h
    rw [Manifold.collarTwist_apply hc]
    exact Manifold.collarTwist_apply (Manifold.injective_sumCollar hc hc') φ (t, Sum.inl y)
  · rw [Manifold.collarTwist_of_notMem_range h, Manifold.collarTwist_of_notMem_range]
    rintro ⟨⟨t, y | y⟩, e⟩
    · exact h ⟨(t, y), Sum.inl_injective e⟩
    · exact Sum.inr_ne_inl e

/-- A twist of a collar of a union twists that of the second summand. -/
theorem collarTwist_sumCollar_inr {Y Y' Z Z' : Type*} {c : EuclideanHalfSpace 1 × Y → Z}
    {c' : EuclideanHalfSpace 1 × Y' → Z'} (hc : Injective c) (hc' : Injective c')
    (φ : ℝ → ℝ) (w : Z') :
    Manifold.collarTwist (Manifold.sumCollar c c') φ (Sum.inr w) =
      Sum.inr (Manifold.collarTwist c' φ w) := by
  by_cases h : w ∈ range c'
  · obtain ⟨⟨t, y⟩, rfl⟩ := h
    rw [Manifold.collarTwist_apply hc']
    exact Manifold.collarTwist_apply (Manifold.injective_sumCollar hc hc') φ (t, Sum.inr y)
  · rw [Manifold.collarTwist_of_notMem_range h, Manifold.collarTwist_of_notMem_range]
    rintro ⟨⟨t, y | y⟩, e⟩
    · exact Sum.inl_ne_inr e
    · exact h ⟨(t, y), Sum.inr_injective e⟩

section Collapse

variable {M : DefectCobordism S S'} {M' : DefectCobordism T T'}

/-- The collapse of a union is that of the first bordism on its part. -/
theorem endCollapse_sum_inl (p : M.toExtendedBordismB.toBordismB.carrier) :
    endCollapse (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB (Sum.inl p) =
      Sum.inl (endCollapse M.toExtendedBordismB.toBordismB p) := by
  show Manifold.collarTwist (Manifold.sumCollar _ _) _
    (Manifold.collarTwist (Manifold.sumCollar _ _) _ (Sum.inl p)) = _
  rw [collarTwist_sumCollar_inl M.toBordismB.injective_outCollar
    M'.toBordismB.injective_outCollar, collarTwist_sumCollar_inl
    M.toBordismB.injective_inCollar M'.toBordismB.injective_inCollar]
  rfl

/-- The collapse of a union is that of the second bordism on its part. -/
theorem endCollapse_sum_inr (p : M'.toExtendedBordismB.toBordismB.carrier) :
    endCollapse (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB (Sum.inr p) =
      Sum.inr (endCollapse M'.toExtendedBordismB.toBordismB p) := by
  show Manifold.collarTwist (Manifold.sumCollar _ _) _
    (Manifold.collarTwist (Manifold.sumCollar _ _) _ (Sum.inr p)) = _
  rw [collarTwist_sumCollar_inr M.toBordismB.injective_outCollar
    M'.toBordismB.injective_outCollar, collarTwist_sumCollar_inr
    M.toBordismB.injective_inCollar M'.toBordismB.injective_inCollar]
  rfl

end Collapse

/-- A map carrying rooms to rooms which is, read through the collapses, that of an isomorphism
of the decorated union with the union of the decorated bordisms carries the walls. -/
theorem isCarried_sumPattern_roomPattern (hD : HasTwoSidedWalls D)
    {M : DefectCobordism S S'} {M' : DefectCobordism T T'}
    {X : DefectCobordism (sumSurface S T T₁ v₁ h₁) (sumSurface S' T' T₁' v₁' h₁')}
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    (hXl : HasNoLowerStrata X.shape.complex)
    (hl : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (evenPoint S.shape.complex T.shape.complex a) = Sum.inl (surfaceSpace S a))
    (hr : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (oddPoint S.shape.complex T.shape.complex a) = Sum.inr (surfaceSpace T a))
    (hl' : ∀ a, surfaceSpace (sumSurface S' T' T₁' v₁' h₁')
      (evenPoint S'.shape.complex T'.shape.complex a) = Sum.inl (surfaceSpace S' a))
    (hr' : ∀ a, surfaceSpace (sumSurface S' T' T₁' v₁' h₁')
      (oddPoint S'.shape.complex T'.shape.complex a) = Sum.inr (surfaceSpace T' a))
    {e : Iso (sumComplex M.shape.complex M'.shape.complex) X.shape.complex}
    {h g : (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.carrier ≃ₜ
      X.toExtendedBordismB.toBordismB.carrier}
    (hhl : ∀ z, h (Sum.inl (bordismSpace M z)) =
      bordismSpace X (e.toHomeomorph (evenPoint _ _ z)))
    (hhr : ∀ z, h (Sum.inr (bordismSpace M' z)) =
      bordismSpace X (e.toHomeomorph (oddPoint _ _ z)))
    (hhi : ∀ y, h ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.inEnd y) =
      X.toExtendedBordismB.toBordismB.inEnd y)
    (hho : ∀ y, h ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.outEnd y) =
      X.toExtendedBordismB.toBordismB.outEnd y)
    (hgi : ∀ q, q.1.1 0 ≤ 1 →
      g ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.inCollar q) =
        X.toExtendedBordismB.toBordismB.inCollar q)
    (hgo : ∀ q, q.1.1 0 ≤ 1 →
      g ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.outCollar q) =
        X.toExtendedBordismB.toBordismB.outCollar q)
    (hgc : ∀ x, endCollapse X.toExtendedBordismB.toBordismB (g x) =
      h (endCollapse (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB x)) :
    (sumPattern (roomPattern M col) (roomPattern M' col)).IsCarried g (roomPattern X col) := by
  let V := (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB
  let V' := X.toExtendedBordismB.toBordismB
  obtain ⟨b, hb₁, hb₂⟩ := exists_iso_sum (collarIso M) (collarIso M')
  set a := b.trans (e.trans (collarIso X).symm)
  have hjl : ∀ z, (h ∘ Sum.inl) (collaredSpace M z) =
      collaredSpace X (a.toHomeomorph (evenPoint _ _ z)) := fun z => by
    show h (Sum.inl (bordismSpace M ((collarIso M).toHomeomorph z))) =
      bordismSpace X ((collarIso X).toHomeomorph ((collarIso X).toHomeomorph.symm
        (e.toHomeomorph (b.toHomeomorph (evenPoint _ _ z)))))
    rw [Homeomorph.apply_symm_apply, hb₁, hhl]
  have hjr : ∀ z, (h ∘ Sum.inr) (collaredSpace M' z) =
      collaredSpace X (a.toHomeomorph (oddPoint _ _ z)) := fun z => by
    show h (Sum.inr (bordismSpace M' ((collarIso M').toHomeomorph z))) =
      bordismSpace X ((collarIso X).toHomeomorph ((collarIso X).toHomeomorph.symm
        (e.toHomeomorph (b.toHomeomorph (oddPoint _ _ z)))))
    rw [Homeomorph.apply_symm_apply, hb₂, hhr]
  have hlS : ∀ z, (sumComplex M.shape.collaredBordism.complex
      M'.shape.collaredBordism.complex).labelAt (evenPoint _ _ z) =
        M.shape.collaredBordism.complex.labelAt z := labelAt_evenPoint _ _
  have hlT : ∀ z, (sumComplex M.shape.collaredBordism.complex
      M'.shape.collaredBordism.complex).labelAt (oddPoint _ _ z) =
        M'.shape.collaredBordism.complex.labelAt z := labelAt_oddPoint _ _
  have hcl : ∀ p, endCollapse V (Sum.inl p) =
      Sum.inl (endCollapse M.toExtendedBordismB.toBordismB p) := endCollapse_sum_inl
  have hcr : ∀ p, endCollapse V (Sum.inr p) =
      Sum.inr (endCollapse M'.toExtendedBordismB.toBordismB p) := endCollapse_sum_inr
  have hint : ∀ x ∈ (𝓡∂ (2 + 1)).interior V.carrier, h x ∈ (𝓡∂ (2 + 1)).interior V'.carrier := by
    intro x hx
    by_contra hn
    have hb' := (ModelWithCorners.compl_interior (I := 𝓡∂ (2 + 1)) (M := V'.carrier)).subset hn
    refine Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hx ?_
    rw [V'.boundary_eq] at hb'
    rw [V.boundary_eq]
    have hmk : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = Manifold.halfLineMk 0 := fun t ht => by
      rw [← ht]
      exact (Manifold.halfLineMk_coord t).symm
    rcases hb' with ⟨⟨t, y⟩, ht, he⟩ | ⟨⟨t, y⟩, ht, he⟩
    · refine Or.inl ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], h.injective ?_⟩
      rw [← he, hmk t ht]
      exact hhi y
    · refine Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], h.injective ?_⟩
      rw [← he, hmk t ht]
      exact hho y
  have hinl : ∀ p, p ∈ (𝓡∂ (2 + 1)).interior M.toBordismB.carrier ↔
      Sum.inl p ∈ (𝓡∂ (2 + 1)).interior V.carrier := fun p => by
    refine Iff.trans ?_ (Set.ext_iff.1 (ModelWithCorners.interior_disjointUnion (I := 𝓡∂ (2 + 1))
      (M := M.toBordismB.carrier) (M' := M'.toBordismB.carrier)) _).symm
    simp
  have hinr : ∀ p, p ∈ (𝓡∂ (2 + 1)).interior M'.toBordismB.carrier ↔
      Sum.inr p ∈ (𝓡∂ (2 + 1)).interior V.carrier := fun p => by
    refine Iff.trans ?_ (Set.ext_iff.1 (ModelWithCorners.interior_disjointUnion (I := 𝓡∂ (2 + 1))
      (M := M.toBordismB.carrier) (M' := M'.toBordismB.carrier)) _).symm
    simp
  have hSi := isCarried_surfacePattern_sum (col := col) hD (hasNoLowerStrata_ends hM).1
    (hasNoLowerStrata_ends hM').1 hl hr
  have hSo := isCarried_surfacePattern_sum (col := col) hD (hasNoLowerStrata_ends hM).2
    (hasNoLowerStrata_ends hM').2 hl' hr'
  refine isCarried_of_endCollapse (C₀ := sumPattern (cobordismPattern M col)
      (cobordismPattern M' col)) (C₀' := cobordismPattern X col)
    ((isWallBordism_roomPattern hD hM).sum (isWallBordism_roomPattern hD hM')).isTameOn
    (isTameOn_roomPattern hD hXl) ?_ (fun _ => notMem_front_roomPattern) ?_ ?_ (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) ?_ ?_ g h hgi hgo hgc ?_ ?_ ?_
  · rintro (p | p) hp hp'
    · exact notMem_front_roomPattern ((inl_mem_support_sumPattern _ _ p).1 hp)
        ((inl_mem_front_sumPattern _ _ p).1 hp')
    · exact notMem_front_roomPattern ((inr_mem_support_sumPattern _ _ p).1 hp)
        ((inr_mem_front_sumPattern _ _ p).1 hp')
  · rintro (p | p)
    · exact (inl_mem_support_sumPattern _ _ p).trans ((iff_of_eq (congrArg
        (· ∈ (sumPattern (cobordismPattern M col) (cobordismPattern M' col)).support)
        (hcl p))).trans
          (inl_mem_support_sumPattern _ _ _)).symm
    · exact (inr_mem_support_sumPattern _ _ p).trans ((iff_of_eq (congrArg
        (· ∈ (sumPattern (cobordismPattern M col) (cobordismPattern M' col)).support)
        (hcr p))).trans
          (inr_mem_support_sumPattern _ _ _)).symm
  · rintro (p | p)
    · exact (inl_mem_front_sumPattern _ _ p).trans ((iff_of_eq (congrArg
        (· ∈ (sumPattern (cobordismPattern M col) (cobordismPattern M' col)).front) (hcl p))).trans
          (inl_mem_front_sumPattern _ _ _)).symm
    · exact (inr_mem_front_sumPattern _ _ p).trans ((iff_of_eq (congrArg
        (· ∈ (sumPattern (cobordismPattern M col) (cobordismPattern M' col)).front) (hcr p))).trans
          (inr_mem_front_sumPattern _ _ _)).symm
  · intro y hy
    have hy' : y ∈ (sumPattern (surfacePattern S col) (surfacePattern T col)).support := by
      rcases y with p | p
      · exact (inl_mem_support_sumPattern _ _ p).2 ((inEnd_mem_support_cobordismPattern M p).1
          ((inl_mem_support_sumPattern _ _ _).1 hy))
      · exact (inr_mem_support_sumPattern _ _ p).2 ((inEnd_mem_support_cobordismPattern M' p).1
          ((inr_mem_support_sumPattern _ _ _).1 hy))
    filter_upwards [hSi.mem_front_iff y hy'] with p hp
    refine (mem_front_inEnd X p).trans (hp.trans ?_)
    rcases p with p | p
    · exact (inl_mem_front_sumPattern _ _ p).trans ((mem_front_inEnd M p).symm.trans
        (inl_mem_front_sumPattern (cobordismPattern M col) (cobordismPattern M' col) _).symm)
    · exact (inr_mem_front_sumPattern _ _ p).trans ((mem_front_inEnd M' p).symm.trans
        (inr_mem_front_sumPattern (cobordismPattern M col) (cobordismPattern M' col) _).symm)
  · intro y hy
    have hy' : y ∈ (sumPattern (surfacePattern S' col) (surfacePattern T' col)).support := by
      rcases y with p | p
      · exact (inl_mem_support_sumPattern _ _ p).2 ((outEnd_mem_support_cobordismPattern M p).1
          ((inl_mem_support_sumPattern _ _ _).1 hy))
      · exact (inr_mem_support_sumPattern _ _ p).2 ((outEnd_mem_support_cobordismPattern M' p).1
          ((inr_mem_support_sumPattern _ _ _).1 hy))
    filter_upwards [hSo.mem_front_iff y hy'] with p hp
    refine (mem_front_outEnd X p).trans (hp.trans ?_)
    rcases p with p | p
    · exact (inl_mem_front_sumPattern _ _ p).trans ((mem_front_outEnd M p).symm.trans
        (inl_mem_front_sumPattern (cobordismPattern M col) (cobordismPattern M' col) _).symm)
    · exact (inr_mem_front_sumPattern _ _ p).trans ((mem_front_outEnd M' p).symm.trans
        (inr_mem_front_sumPattern (cobordismPattern M col) (cobordismPattern M' col) _).symm)
  · rintro (p | p)
    · exact (mem_support_part hlS hjl p).trans (inl_mem_support_sumPattern _ _ p).symm
    · exact (mem_support_part hlT hjr p).trans (inr_mem_support_sumPattern _ _ p).symm
  · rintro (p | p) hp hi
    · refine eventually_nhds_inl ((eventually_mem_front_part hD hM hXl hlS
        (fun _ hv => link_even hv) hjl
        (h.continuous.comp continuous_inl) ((inl_mem_support_sumPattern _ _ p).1 hp)
        ((hinl p).2 hi) (hint _ hi)).mono fun q hq => hq.trans
          (inl_mem_front_sumPattern (cobordismPattern M col)
          (cobordismPattern M' col) q).symm)
    · refine eventually_nhds_inr ((eventually_mem_front_part hD hM' hXl hlT
        (fun _ hv => link_odd hv) hjr
        (h.continuous.comp continuous_inr) ((inr_mem_support_sumPattern _ _ p).1 hp)
        ((hinr p).2 hi) (hint _ hi)).mono fun q hq => hq.trans
          (inr_mem_front_sumPattern (cobordismPattern M col)
          (cobordismPattern M' col) q).symm)
  · rintro ⟨p | p, hp⟩ hx
    · have hp' := (inl_mem_support_sumPattern _ _ p).1 hp
      have e' : endCollapse V' (g (Sum.inl p)) =
          (h ∘ Sum.inl) (endCollapse M.toBordismB p) := (hgc _).trans (congrArg h (hcl p))
      have hq := (mem_support_part (col := col) hlS hjl (endCollapse M.toBordismB p)).2 hp'
      show (cobordismPattern X col).colour ⟨endCollapse V' (g (Sum.inl p)), hx⟩ =
        (cobordismPattern M col).colour ⟨endCollapse M.toBordismB p, hp'⟩
      rw [← colour_part hlS hjl ⟨endCollapse M.toBordismB p, hp'⟩ hq]
      exact congrArg (cobordismPattern X col).colour (Subtype.ext e')
    · have hp' := (inr_mem_support_sumPattern _ _ p).1 hp
      have e' : endCollapse V' (g (Sum.inr p)) =
          (h ∘ Sum.inr) (endCollapse M'.toBordismB p) := (hgc _).trans (congrArg h (hcr p))
      have hq := (mem_support_part (col := col) hlT hjr (endCollapse M'.toBordismB p)).2 hp'
      show (cobordismPattern X col).colour ⟨endCollapse V' (g (Sum.inr p)), hx⟩ =
        (cobordismPattern M' col).colour ⟨endCollapse M'.toBordismB p, hp'⟩
      rw [← colour_part hlT hjr ⟨endCollapse M'.toBordismB p, hp'⟩ hq]
      exact congrArg (cobordismPattern X col).colour (Subtype.ext e')

/-- **The manifold of a union, room to room.**  A homeomorphism relative to the ends of the
disjoint union of the manifolds onto that of the union preserves orientation, carries rooms to
rooms and is, read through the collapses, that of an isomorphism of the decorated bordisms, which
keeps the strata. -/
theorem exists_unionRooms {M : DefectCobordism S S'} {M' : DefectCobordism T T'}
    {X : DefectCobordism (sumSurface S T T₁ v₁ h₁) (sumSurface S' T' T₁' v₁' h₁')}
    (hX : DefectCobordism.IsUnion M M' X)
    (hl : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (evenPoint S.shape.complex T.shape.complex a) = Sum.inl (surfaceSpace S a))
    (hr : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
      (oddPoint S.shape.complex T.shape.complex a) = Sum.inr (surfaceSpace T a))
    (hl' : ∀ a, surfaceSpace (sumSurface S' T' T₁' v₁' h₁')
      (evenPoint S'.shape.complex T'.shape.complex a) = Sum.inl (surfaceSpace S' a))
    (hr' : ∀ a, surfaceSpace (sumSurface S' T' T₁' v₁' h₁')
      (oddPoint S'.shape.complex T'.shape.complex a) = Sum.inr (surfaceSpace T' a)) :
    ∃ (e : Iso (sumComplex M.shape.complex M'.shape.complex) X.shape.complex)
      (h g : (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.carrier ≃ₜ
        X.toExtendedBordismB.toBordismB.carrier),
      (∀ z, h (Sum.inl (bordismSpace M z)) =
        bordismSpace X (e.toHomeomorph (evenPoint _ _ z))) ∧
      (∀ z, h (Sum.inr (bordismSpace M' z)) =
        bordismSpace X (e.toHomeomorph (oddPoint _ _ z))) ∧
      (∀ y, h ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.inEnd y) =
        X.toExtendedBordismB.toBordismB.inEnd y) ∧
      (∀ y, h ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.outEnd y) =
        X.toExtendedBordismB.toBordismB.outEnd y) ∧
      (∀ q, q.1.1 0 ≤ 1 →
        g ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.inCollar q) =
          X.toExtendedBordismB.toBordismB.inCollar q) ∧
      (∀ q, q.1.1 0 ≤ 1 →
        g ((M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB.outCollar q) =
          X.toExtendedBordismB.toBordismB.outCollar q) ∧
      (∀ x, endCollapse X.toExtendedBordismB.toBordismB (g x) =
        h (endCollapse (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB x)) ∧
      IsOrientedRelEnds (V := (M.toExtendedBordismB.sum M'.toExtendedBordismB).toBordismB)
        (V' := X.toExtendedBordismB.toBordismB) g ∧
      (∀ p, X.shape.complex.labelAt ((bordismSpace X).symm (h (Sum.inl p))) =
        M.shape.complex.labelAt ((bordismSpace M).symm p)) ∧
      ∀ p, X.shape.complex.labelAt ((bordismSpace X).symm (h (Sum.inr p))) =
        M'.shape.complex.labelAt ((bordismSpace M').symm p) := by
  obtain ⟨e, h, hhl, hhr, hhi, hho, hor⟩ := exists_union_homeomorph hX hl hr hl' hr'
  obtain ⟨g, hgi, hgo, hsq, hgc⟩ := exists_homeomorph_rooms h hhi hho
  have hlabl : ∀ p, X.shape.complex.labelAt ((bordismSpace X).symm (h (Sum.inl p))) =
      M.shape.complex.labelAt ((bordismSpace M).symm p) := fun p => by
    obtain ⟨z, rfl⟩ := (bordismSpace M).surjective p
    rw [hhl, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, e.labelAt_eq,
      labelAt_evenPoint]
  have hlabr : ∀ p, X.shape.complex.labelAt ((bordismSpace X).symm (h (Sum.inr p))) =
      M'.shape.complex.labelAt ((bordismSpace M').symm p) := fun p => by
    obtain ⟨z, rfl⟩ := (bordismSpace M').surjective p
    rw [hhr, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, e.labelAt_eq,
      labelAt_oddPoint]
  exact ⟨e, h, g, hhl, hhr, hhi, hho, hgi, hgo, hgc,
    ⟨fun x => hgi (Manifold.halfLineMk 0, x) (by simp [Manifold.halfLineMk]),
      fun x => hgo (Manifold.halfLineMk 0, x) (by simp [Manifold.halfLineMk]),
      exists_preservesAt_rooms h g hhi hho hgi hgo hsq hor⟩, hlabl, hlabr⟩

end FieldTheoryResults.RTDefect

end
