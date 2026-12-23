/-
Tests for the coordinates at inner vertices.
-/
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.FockGoncharov.HigherTeichmuller.FramingActions.Sanity
import Mathlib.Tactic

/-!
# Tests for coordinates on decorated surfaces

The examples are a disc with three special points for `m = 4` and the sphere with four punctures
for `m = 3`, with trivial transport and integral flags.
-/

namespace FockGoncharov.InnerCoordinatesSanity

open Matrix HigherTeichmuller Surface ChartSanity FramingActionsSanity
open scoped MatrixGroups

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {P : Finset M} {F E : Type*}

/-- Coordinates are unique. -/
theorem hasInnerCoordinates_unique {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {L : FramedLocalSystem K m P} {x x' : Cluster.InnerVertex T.side m → K}
    (h : HasInnerCoordinates T L x) (h' : HasInnerCoordinates T L x') : x = x' := by
  funext v
  obtain ⟨⟨f, p⟩, hp⟩ := Quot.exists_rep v.1
  by_cases hk : ∃ k : Fin 3, Cluster.faceWeight p (k + 2) = 0
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨⟨g, l⟩, hne, hs⟩ := v.2 (f, p) hp k hk
    obtain ⟨G, a0, a1, a2, a3, hG⟩ := h.2 f g k l hs.symm fun e => hne e.symm
    obtain ⟨G', b0, b1, b2, b3, hG'⟩ := h'.2 f g k l hs.symm fun e => hne e.symm
    rw [hG v p hp.symm hk, hG' v p hp.symm hk, show G = G' from funext fun i => by
      fin_cases i
      exacts [isCornerFlag_unique a0 b0, isCornerFlag_unique a1 b1,
        isCornerFlag_unique a2 b2, isCornerFlag_unique a3 b3]]
  · have hk' : ∀ i, Cluster.faceWeight p i ≠ 0 := fun i e =>
      hk ⟨i + 1, by rwa [(by decide : ∀ j : Fin 3, j + 1 + 2 = j) i]⟩
    obtain ⟨G, hG, -, hv⟩ := h.1 f
    obtain ⟨G', hG', -, hv'⟩ := h'.1 f
    rw [hv v p hp.symm hk', hv' v p hp.symm hk',
      funext fun i => isCornerFlag_unique (hG i) (hG' i)]

/-- A decidable form of genericity. -/
theorem isGenericTriple_of_forall_mem (g : Fin 3 → GL (Fin m) K)
    (h : ∀ a ∈ Finset.Nat.antidiagonalTuple 3 m, wedgeMinor (colFrames g) a ≠ 0) :
    IsGenericTriple fun i => (g i : Flag K m) :=
  (isGenericTriple_mk_iff g).2 fun a ha => h a (Finset.Nat.mem_antidiagonalTuple.2 ha)

section Disc

/-- Three flags of `ℚ⁴`. -/
noncomputable def discFlags : Fin 3 → GL (Fin 4) ℚ :=
  ![GeneralLinearGroup.mkOfDetNeZero
      !![-1, 2, 2, -1; 0, 2, 1, 3; 2, -2, 2, -2; 1, 0, 2, -1]ᵀ (by decide +kernel),
    GeneralLinearGroup.mkOfDetNeZero
      !![-1, 3, 1, 2; 2, 1, 1, 3; -1, -1, 3, -1; 2, 1, 3, -2]ᵀ (by decide +kernel),
    GeneralLinearGroup.mkOfDetNeZero
      !![3, -2, -1, 2; -2, 0, -2, 0; 1, 2, 3, 1; 3, 1, 1, 3]ᵀ (by decide +kernel)]

/-- The disc with these flags and trivial transport. -/
noncomputable def discExample : FramedLocalSystem ℚ 4 TriangleDisc.marks :=
  discSystem fun i => (discFlags i : Flag ℚ 4)

theorem interior_of_inner (v : Cluster.InnerVertex TriangleDisc.triangulation.side 4)
    (p : Cluster.TriangleVertex 4) (hp : Quot.mk _ ((), p) = v.1) :
    ∀ i, Cluster.faceWeight p i ≠ 0 := fun i e => by
  obtain ⟨q, hq, hs⟩ := v.2 ((), p) hp (i + 1) (by rwa [(by decide : ∀ j : Fin 3, j + 1 + 2 = j) i])
  exact hq (Prod.ext rfl hs)

theorem disc_mk_injective (p q : Unit × Cluster.TriangleVertex 4)
    (h : Quot.mk (Cluster.VertexGlued TriangleDisc.triangulation.side 4) p = Quot.mk _ q) :
    p = q :=
  congrArg (Quot.lift id fun a b e => by
    obtain ⟨k, l, hne, hs, -⟩ := e
    exact absurd (Prod.ext rfl hs : (a.1, k) = (b.1, l)) hne) h

/-- A real example: a triangle has one coordinate for each vertex inside it, and at the vertex
with the weights `2, 1, 1` of the corners `0, 1, 2` that of the flags here is `-1 / 7`. -/
theorem hasInnerCoordinates_disc :
    ∃ x, HasInnerCoordinates TriangleDisc.triangulation discExample x ∧
      ∀ v, v.1 = Quot.mk _ ((), Cluster.TriangleVertex.of 2 1 1 (by decide)) →
        x v = -1 / 7 := by
  have hc : ∀ i y, IsCornerFlag TriangleDisc.triangulation discExample () i y
      (discFlags i : Flag ℚ 4) := fun i y => (isCornerFlag_disc_iff i y _).2 rfl
  have hg : IsGenericTriple fun i => (discFlags i : Flag ℚ 4) :=
    isGenericTriple_of_forall_mem _ (by decide +kernel)
  have hval : vertexXRatio (colFrames discFlags)
      (Cluster.faceWeight (Cluster.TriangleVertex.of (m := 4) 2 1 1 (by decide))) = -1 / 7 := by
    decide +kernel
  have key : ∀ (v : Cluster.InnerVertex TriangleDisc.triangulation.side 4) (u : Unit)
      (p : Cluster.TriangleVertex 4), v.1 = Quot.mk _ (u, p) → (Quot.out v.1).2 = p :=
    fun v u p hv => congrArg Prod.snd (disc_mk_injective _ (u, p) ((Quot.out_eq v.1).trans hv))
  refine ⟨fun v => vertexXRatio (colFrames discFlags) (Cluster.faceWeight (Quot.out v.1).2),
    ⟨fun _ => ⟨fun i => (discFlags i : Flag ℚ 4), fun i => hc i _, hg, fun v p hv _ => ?_⟩, ?_⟩,
    fun v hv => ?_⟩
  · refine Eq.trans ?_ (vertexCoordinate_mk discFlags _).symm
    simp only [key v _ _ hv]
  · intro f g k l hs hne
    exact absurd (Prod.ext rfl hs : (f, k) = (g, l)) hne
  · refine Eq.trans ?_ hval
    simp only [key v _ _ hv]

/-- Three equal flags are not generic: they have no coordinates, even where there is no vertex
to give a value to. -/
theorem not_hasInnerCoordinates_equal_flags :
    ¬ ∃ x, HasInnerCoordinates TriangleDisc.triangulation
        (discSystem fun _ : Fin 3 => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2)) x := by
  rintro ⟨x, h, -⟩
  obtain ⟨G, hc, hg, -⟩ := h ()
  obtain rfl : G = fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2) :=
    funext fun i => eq_of_isCornerFlag_disc (hc i)
  exact (isGenericTriple_mk_iff fun _ => (1 : GL (Fin 2) ℚ)).1 hg ![1, 1, 0] (by decide)
    (by decide +kernel)

end Disc

section Sphere

open TetrahedralSphere

/-- The other side of the edge on the side `k` of the face `f`. -/
def partner : Fin 4 → Fin 3 → Fin 4 × Fin 3 :=
  ![![(1, 2), (3, 2), (2, 0)], ![(2, 2), (3, 0), (0, 0)], ![(0, 2), (3, 1), (1, 0)],
    ![(1, 1), (2, 1), (0, 1)]]

theorem eq_partner {f g : Fin 4} {k l : Fin 3}
    (hs : TetrahedralSphere.side f k = TetrahedralSphere.side g l) (hne : (f, k) ≠ (g, l)) :
    partner f k = (g, l) := by
  revert f g k l
  decide

/-- The frames of the four corners of the quadrilateral on the side `k` of the face `f`. -/
noncomputable def quad (f : Fin 4) (k : Fin 3) : Fin 4 → GL (Fin 3) ℚ :=
  ![sphereFlags (vertex f k), sphereFlags (vertex (partner f k).1 ((partner f k).2 + 2)),
    sphereFlags (vertex f (k + 1)), sphereFlags (vertex f (k + 2))]

/-- The coordinate at a point of a face. -/
noncomputable def value (a : Fin 4 × Cluster.TriangleVertex 3) : ℚ :=
  let w := Cluster.faceWeight a.2
  if w 2 = 0 then edgeXRatio (colFrames (quad a.1 0)) (w 0) (3 - w 0)
  else if w 0 = 0 then edgeXRatio (colFrames (quad a.1 1)) (w 1) (3 - w 1)
  else if w 1 = 0 then edgeXRatio (colFrames (quad a.1 2)) (w 2) (3 - w 2)
  else vertexXRatio (colFrames fun i => sphereFlags (vertex a.1 i)) w

theorem value_glued (a b : Fin 4 × Cluster.TriangleVertex 3)
    (h : Cluster.VertexGlued TetrahedralSphere.side 3 a b) : value a = value b := by
  obtain ⟨k, l, hne, hs, hk, hl, e, -⟩ := h
  obtain ⟨f, p⟩ := a
  obtain ⟨g, q⟩ := b
  have hp := eq_partner hs hne
  have key : ∀ (f : Fin 4) (k : Fin 3) (p q : Cluster.TriangleVertex 3),
      Cluster.faceWeight p (k + 2) = 0 → Cluster.faceWeight q ((partner f k).2 + 2) = 0 →
      Cluster.faceWeight q (partner f k).2 = Cluster.faceWeight p (k + 1) →
        value (f, p) = value ((partner f k).1, q) := by
    decide +kernel
  simpa [hp] using key f k p q hk (by rwa [hp]) (by rwa [hp])

theorem value_edge : ∀ (f : Fin 4) (k : Fin 3) (p : Cluster.TriangleVertex 3),
    Cluster.faceWeight p (k + 2) = 0 → value (f, p) = edgeXRatio (colFrames (quad f k))
      (Cluster.faceWeight p k) (3 - Cluster.faceWeight p k) := by
  decide +kernel

/-- A real example with its value: the sphere with four punctures, trivial transport and four
flags.  The two faces at an edge agree, and on the edge from the corner `0` to the corner `2`,
with `1` on its right and `3` on its left, the coordinate at the vertex of weight `1` at the
tail is `-33 / 28`. -/
theorem hasInnerCoordinates_sphere :
    ∃ x, HasInnerCoordinates TetrahedralSphere.triangulation
        (sphereSystem fun i => (sphereFlags i : Flag ℚ 3)) x ∧
      ∀ v, v.1 = Quot.mk _ ((2 : Fin 4), Cluster.TriangleVertex.of 1 0 2 (by decide)) →
        x v = -33 / 28 := by
  have hc : ∀ f i y, IsCornerFlag TetrahedralSphere.triangulation
      (sphereSystem fun i => (sphereFlags i : Flag ℚ 3)) f i y
        (sphereFlags (vertex f i) : Flag ℚ 3) := fun f i y => by
    refine (isCornerFlag_constant_iff
      (p := ⟨corner (vertex f i), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)
      (TetrahedralSystem.tendsto_corner f i)).2 ?_
    exact (congrArg (fun k => (sphereFlags k : Flag ℚ 3))
      (TetrahedralSystem.cornerIndex_corner _ _)).symm
  refine ⟨fun v => Quot.lift value value_glued v.1,
    ⟨fun f => ⟨fun i => (sphereFlags (vertex f i) : Flag ℚ 3), fun i => hc f i _,
      isGenericTriple_of_forall_mem _ ?_, fun v p hv hp => ?_⟩, fun f g k l hs hne => ?_⟩,
    fun v hv => ?_⟩
  · revert f; decide +kernel
  · simp only [hv, vertexCoordinate_mk]
    show value (f, p) = _
    simp [value, hp]
  · have hp := eq_partner hs hne
    refine ⟨fun i => (quad f k i : Flag ℚ 3), hc _ _ _, ?_, hc _ _ _, hc _ _ _,
      fun v p hv hk => ?_⟩
    · simp only [quad, hp]
      exact hc _ _ _
    · simp only [hv, edgeCoordinate_mk]
      exact value_edge f k p hk
  · simp only [hv]
    show value _ = _
    decide +kernel

end Sphere

end FockGoncharov.InnerCoordinatesSanity
