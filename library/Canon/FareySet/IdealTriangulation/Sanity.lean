/-
Tests of ideal triangulations on a Farey set: the Farey tessellation of the upper half plane as a
triangulation of the torus with one puncture, the orbits of lifted edges, the laws of the deck
action, pairs that are or are not edges, faces and squares, diagonal exchanges, re-indexing,
corner numbers, the skew-adjacency matrix, the surface glued from a triangulation, polygons, the
sphere with three punctures, the modular curves, the torus with one puncture, the annulus and the
disc with one puncture, the cusps as the ends of the universal cover and their places on the
boundary circle.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FlipCover
import Canon.Lemmas.FareySet.FlipCommute
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.SquareFaces
import Canon.Lemmas.FareySet.SurfaceQuotient
import Canon.Lemmas.FareySet.SurfaceFaceCount
import Canon.Lemmas.FareySet.SurfaceUnique
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Lemmas.FareySet.SurfaceLift
import Canon.Lemmas.FareySet.SignedAdjacencyCorners
import Canon.Lemmas.FareySet.Hexagon
import Canon.Lemmas.FareySet.PolygonFan
import Canon.Lemmas.FareySet.Annulus
import Canon.Lemmas.FareySet.PuncturedDigon
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FareySet.GluedPolygon
import Canon.Lemmas.FareySet.Marking
import Canon.Lemmas.FareySet.ModelSurface
import Canon.Lemmas.FareySet.LiftUnique
import Canon.Lemmas.FareySet.MarkingUnique
import Canon.Lemmas.FareySet.FareyUnique
import Canon.Lemmas.FareySet.FlipInvariant
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.OrderForced
import Canon.Lemmas.FareySet.Tripod
import Canon.Lemmas.FareySet.DiscCusp
import Canon.Lemmas.FareySet.HalfPlane
import Canon.Lemmas.FareySet.TorusGroupFree
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

namespace FareySet

open IdealTriangulation Filter Topology

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-! ### The Farey tessellation of the torus with one puncture -/

open Modular UpperHalfPlane in
/-- The torus with one puncture is the quotient of the upper half plane by a group of matrices that
is free on two generators.  The Farey tessellation, whose edges are the pairs of cusps with
determinant `1` or `-1`, is an ideal triangulation of it with three edges; the neighbourhoods of a
cusp are the sets that contain a horoball. -/
theorem exists_isEdge_iff_halfPlane :
    Nonempty (FreeGroup (Fin 2) ≃* torusGroup) ∧
      ∃ T : IdealTriangulation torusGroup
          (Quotient.mk'' : ℍ → MulAction.orbitRel.Quotient torusGroup ℍ) horoballs (Fin 3),
        ∀ x y, T.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1 := by
  obtain ⟨T, hT⟩ := exists_label_halfPlane puncturedTorus isEdge_puncturedTorus
  refine ⟨nonempty_freeGroup_mulEquiv_torusGroup, T, fun x y => ?_⟩
  rw [← isEdge_puncturedTorus, IsEdge, IsEdge, hT]

/-! ### The lifted edges are permuted by the group -/

/-- No translate of an edge crosses an edge. -/
theorem not_crosses_translate_of_isEdge (T : IdealTriangulation G p cusp ι) (g : G) (a b c d : C)
    (hab : T.IsEdge s(a, b)) (hcd : T.IsEdge s(c, d)) : ¬ Crosses s(a, b) s(g • c, g • d) :=
  hab.not_crosses ((T.isEdge_smul_iff g).mpr hcd)

/-- The lifts of an edge form exactly one orbit of the group. -/
theorem label_eq_some_iff_translate (T : IdealTriangulation G p cusp ι) {a b : C} {i : ι}
    (h : T.label s(a, b) = some i) (t : Sym2 C) :
    T.label t = some i ↔ ∃ g : G, t = s(g • a, g • b) :=
  label_eq_some_iff_exists_smul h t

/-- For the trivial group, an index determines its edge. -/
theorem eq_of_label_eq_of_subsingleton [Subsingleton G] (T : IdealTriangulation G p cusp ι)
    {s t : Sym2 C} {i : ι} (hs : T.label s = some i) (ht : T.label t = some i) : s = t := by
  obtain ⟨g, hg⟩ := T.exists_smul_eq s t i hs ht
  have hg1 : g = 1 := Subsingleton.elim _ _
  subst hg1
  simpa using hg

/-! ### The laws of the deck action -/

/-- The group acts freely on the lifted edges: an element that maps a lift of an edge to itself,
fixing or exchanging its two ends, is the identity. -/
theorem eq_one_of_map_smul_eq_of_isEdge (T : IdealTriangulation G p cusp ι) (g : G) {s : Sym2 C}
    (hs : T.IsEdge s) (h : Sym2.map (fun x => g • x) s = s) : g = 1 := by
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      intro hab
      have h0 := T.label_eq_none_of_isDiag s(a, b) (Sym2.mk_isDiag_iff.mpr hab)
      rw [IsEdge, h0] at hs
      exact absurd hs Bool.false_ne_true
    rw [Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact T.eq_one_of_smul_eq g a b hab h1 h2
    · refine T.eq_one_of_pow_eq_one g 2 (by decide) (T.eq_one_of_smul_eq (g ^ 2) a b hab ?_ ?_)
      · rw [pow_two, mul_smul, h1, h2]
      · rw [pow_two, mul_smul, h2, h1]

/-- A surface whose universal cover has finitely many cusps is a polygon: its fundamental group
is trivial. -/
theorem subsingleton_of_finite [Finite C] (T : IdealTriangulation G p cusp ι) : Subsingleton G := by
  suffices key : ∀ g : G, g = 1 from ⟨fun g h => (key g).trans (key h).symm⟩
  intro g
  obtain ⟨a, b, -, hab, -, -⟩ := T.exists_three
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (MulAction.toPermHom G C g)).exists_pow_eq_one
  have hfix : ∀ x : C, g ^ n • x = x := by
    intro x
    have h1 : MulAction.toPermHom G C (g ^ n) x = x := by rw [map_pow, hpow]; rfl
    exact h1
  exact T.eq_one_of_pow_eq_one g n hn.ne' (T.eq_one_of_smul_eq (g ^ n) a b hab (hfix a) (hfix b))

/-- Deck transformations preserve the strict cyclic order of the cusps, in both directions. -/
theorem sbtw_smul_iff_of_triangulation (T : IdealTriangulation G p cusp ι) (g : G) (a b c : C) :
    sbtw (g • a) (g • b) (g • c) ↔ sbtw a b c := by
  have := T.isFareyAction
  exact sbtw_smul_iff g

/-- Deck transformations preserve the crossing of pairs of cusps, in both directions. -/
theorem crosses_smul_iff_of_triangulation (T : IdealTriangulation G p cusp ι) (g : G)
    (a b c d : C) :
    Crosses s(g • a, g • b) s(g • c, g • d) ↔ Crosses s(a, b) s(c, d) := by
  have := T.isFareyAction
  have h := crosses_map_smul_iff g (s := s(a, b)) (t := s(c, d))
  simpa only [Sym2.map_mk] using h

/-- A deck transformation that maps a pair of distinct cusps to itself, fixing or exchanging its
ends, is the identity. -/
theorem eq_one_of_pair_smul_eq (T : IdealTriangulation G p cusp ι) (g : G) (a b : C) (hab : a ≠ b)
    (h : s(g • a, g • b) = s(a, b)) : g = 1 := by
  have := T.isFareyAction
  exact eq_one_of_map_smul_eq (s := s(a, b)) (by simpa using hab)
    (by simpa only [Sym2.map_mk] using h)

/-- No deck transformation rotates a triangle of cusps. -/
theorem not_smul_cycle (T : IdealTriangulation G p cusp ι) (g : G) (a b c : C) (hab : a ≠ b)
    (h1 : g • a = b) (h2 : g • b = c) (h3 : g • c = a) : False := by
  have := T.isFareyAction
  have hg : g = 1 := by
    refine eq_one_of_smul_mem_of_finite (S := {a, b, c}) (Set.toFinite _) ?_ (by simp) (by simp) hab
    rintro x (rfl | rfl | rfl)
    · simp [h1]
    · simp [h2]
    · simp [h3]
  rw [hg, one_smul] at h1
  exact hab h1

/-- The fundamental group acts faithfully on the cusps. -/
theorem eq_one_of_forall_smul_eq (T : IdealTriangulation G p cusp ι) (g : G)
    (h : ∀ x : C, g • x = x) :
    g = 1 := by
  obtain ⟨a, b, -, hab, -, -⟩ := T.exists_three
  exact T.eq_one_of_smul_eq g a b hab (h a) (h b)

/-- A deck transformation is determined by the images of two distinct cusps. -/
theorem eq_of_smul_eq_smul (T : IdealTriangulation G p cusp ι) (g h : G) (a b : C) (hab : a ≠ b)
    (ha : g • a = h • a) (hb : g • b = h • b) : g = h := by
  have h1 : (h⁻¹ * g) • a = a := by rw [mul_smul, ha, inv_smul_smul]
  have h2 : (h⁻¹ * g) • b = b := by rw [mul_smul, hb, inv_smul_smul]
  exact (inv_mul_eq_one.mp (T.eq_one_of_smul_eq (h⁻¹ * g) a b hab h1 h2)).symm

/-- The rotations of a triangle preserve the cyclic order of its vertices and fix no vertex, but
they have finite order: no ideal triangulation of the triangle is invariant under them.  The
quotient would be a disc with a cone point, which is not a surface with an ideal triangulation. -/
theorem isEmpty_rotations {E : Type*} [TopologicalSpace E]
    [MulAction (Subgroup.zpowers (finRotate 3)) E] [SimplyConnectedSpace E] (p : E → S)
    (cusp : Fin 3 → Filter E) (ι : Type*) :
    IsEmpty (IdealTriangulation (Subgroup.zpowers (finRotate 3)) p cusp ι) := by
  refine ⟨fun T => ?_⟩
  have h1 := T.eq_one_of_pow_eq_one
    (⟨finRotate 3, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (finRotate 3)) 3 (by decide)
    (by
      apply Subtype.ext
      change finRotate 3 ^ 3 = 1
      decide)
  have h2 : finRotate 3 = 1 := congrArg Subtype.val h1
  exact absurd h2 (by decide)

/-- The group of all permutations of three points does not preserve their cyclic order: it is
not the group of deck transformations of a triangulated surface. -/
theorem isEmpty_perm_fin_three {E : Type*} [TopologicalSpace E] [MulAction (Equiv.Perm (Fin 3)) E]
    [SimplyConnectedSpace E] (p : E → S) (cusp : Fin 3 → Filter E) (ι : Type*) :
    IsEmpty (IdealTriangulation (Equiv.Perm (Fin 3)) p cusp ι) := by
  refine ⟨fun T => ?_⟩
  have h1 := T.btw_smul (Equiv.swap (0 : Fin 3) 1) 0 1 2 (by simp [Fin.btw_iff])
  revert h1
  simp only [Equiv.Perm.smul_def, Fin.btw_iff]
  decide

/-! ### Pairs that are forced to be edges, and pairs that cannot be edges together -/

/-- A pair of distinct cusps with no cusp between them on one side is an edge of every
triangulation: the boundary arcs of the surface are edges. -/
theorem isEdge_of_forall_not_sbtw (T : IdealTriangulation G p cusp ι) {a b : C} (hab : a ≠ b)
    (h : ∀ c, ¬ sbtw a c b) : T.IsEdge s(a, b) := by
  by_contra hn
  obtain ⟨u, v, -, hu, -⟩ := T.exists_isEdge_crosses hab hn
  exact h u hu

/-- Every triangulation of a square contains one of the two diagonals. -/
theorem isEdge_diagonal_fin_four {G : Type*} [Group G] [MulAction G (Fin 4)] {ι : Type*}
    {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 4 → Filter E}
    (T : IdealTriangulation G p cusp ι) : T.IsEdge s(0, 2) ∨ T.IsEdge s(1, 3) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨u, v, huv, h1, h2⟩ := T.exists_isEdge_crosses (x := 0) (y := 2) (by decide) h.1
  rw [Fin.sbtw_iff] at h1 h2
  have hu : u = 1 :=
    (by decide : ∀ u : Fin 4, 0 < u ∧ u < 2 ∨ u < 2 ∧ 2 < 0 ∨ 2 < 0 ∧ 0 < u → u = 1) u h1
  have hv : v = 3 :=
    (by decide : ∀ v : Fin 4, 2 < v ∧ v < 0 ∨ v < 0 ∧ 0 < 2 ∨ 0 < 2 ∧ 2 < v → v = 3) v h2
  subst hu hv
  exact h.2 huv

/-- No triangulation of a square contains both diagonals. -/
theorem not_isEdge_both_diagonals_fin_four {G : Type*} [Group G] [MulAction G (Fin 4)]
    {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 4 → Filter E}
    (T : IdealTriangulation G p cusp ι) :
    ¬ (T.IsEdge s(0, 2) ∧ T.IsEdge s(1, 3)) := by
  rintro ⟨h1, h2⟩
  refine h1.not_crosses h2 ?_
  rw [crosses_iff]
  simp [Fin.sbtw_iff]

/-- An edge and a pair crossing it are not both edges. -/
theorem not_isEdge_of_crosses (T : IdealTriangulation G p cusp ι) {s t : Sym2 C} (hs : T.IsEdge s)
    (hc : Crosses s t) : ¬ T.IsEdge t :=
  fun ht => hs.not_crosses ht hc

/-- The two ends of an edge are distinct. -/
theorem ne_of_isEdge (T : IdealTriangulation G p cusp ι) {a b : C} (h : T.IsEdge s(a, b)) : a ≠ b :=
  h.ne

/-- Every cusp is an end of an edge. -/
theorem exists_isEdge_of_cusp (T : IdealTriangulation G p cusp ι) (a : C) :
    ∃ b, T.IsEdge s(a, b) := by
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := T.exists_three
  obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by
    by_cases h : a = x
    · exact ⟨y, h ▸ hxy⟩
    · exact ⟨x, h⟩
  by_cases he : T.IsEdge s(a, b)
  · exact ⟨b, he⟩
  · obtain ⟨u, v, -, -, -, hu, -⟩ := T.exists_first_crossed hb he
    exact ⟨u, hu⟩

/-! ### The number of edges -/

/-- For the trivial group, the indices correspond bijectively to the edges: there are as many
indices as edges. -/
theorem card_eq_ncard_isEdge [Subsingleton G] (T : IdealTriangulation G p cusp ι) :
    Nat.card ι = {s : Sym2 C | T.IsEdge s}.ncard := by
  choose g hg using T.exists_label_eq
  have hinj : Function.Injective g := by
    intro i j h
    have h1 := hg i
    rw [h, hg j] at h1
    exact (Option.some.inj h1).symm
  have hrange : Set.range g = {s | T.IsEdge s} := by
    ext s
    constructor
    · rintro ⟨i, rfl⟩
      exact T.isEdge_of_label_eq_some (hg i)
    · intro hs
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hs
      exact ⟨i, eq_of_label_eq_of_subsingleton T (hg i) hi⟩
  rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]

/-- Every triangulation of a triangle has three edges. -/
theorem card_fin_three {G : Type*} [Group G] [MulAction G (Fin 3)] [Subsingleton G]
    {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 3 → Filter E}
    (T : IdealTriangulation G p cusp ι) : Nat.card ι = 3 := by
  have hside : ∀ a b : Fin 3, a ≠ b → T.IsEdge s(a, b) := by
    intro a b hab
    by_contra hn
    obtain ⟨u, v, -, hu, hv⟩ := T.exists_isEdge_crosses hab hn
    rw [Fin.sbtw_iff] at hu hv
    exact (by decide : ∀ a b u v : Fin 3, (a < u ∧ u < b ∨ u < b ∧ b < a ∨ b < a ∧ a < u) →
      (b < v ∧ v < a ∨ v < a ∧ a < b ∨ a < b ∧ b < v) → False) a b u v hu hv
  have hset : {s : Sym2 (Fin 3) | T.IsEdge s} =
      ↑({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
    ext s
    induction s using Sym2.ind with
    | _ a b =>
      have hF : a ≠ b ↔ s(a, b) ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) :=
        (by decide : ∀ a b : Fin 3,
          a ≠ b ↔ s(a, b) ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3)))) a b
      exact ⟨fun h => hF.mp h.ne, fun h => hside a b (hF.mpr h)⟩
  rw [card_eq_ncard_isEdge T, hset, Set.ncard_coe_finset]
  decide

/-- Every triangulation of a square has five edges: the four sides and one diagonal. -/
theorem card_fin_four {G : Type*} [Group G] [MulAction G (Fin 4)] [Subsingleton G]
    {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 4 → Filter E}
    (T : IdealTriangulation G p cusp ι) : Nat.card ι = 5 := by
  have hside : ∀ a : Fin 4, T.IsEdge s(a, a + 1) := by
    intro a
    refine isEdge_of_forall_not_sbtw T ?_ ?_
    · exact (by decide : ∀ a : Fin 4, a ≠ a + 1) a
    · intro c
      rw [Fin.sbtw_iff]
      exact (by decide : ∀ a c : Fin 4,
        ¬ (a < c ∧ c < a + 1 ∨ c < a + 1 ∧ a + 1 < a ∨ a + 1 < a ∧ a < c)) a c
  have hside' : ∀ a b : Fin 4, b = a + 1 ∨ a = b + 1 → T.IsEdge s(a, b) := by
    rintro a b (rfl | rfl)
    · exact hside a
    · exact T.isEdge_comm.mp (hside b)
  have hnot := not_isEdge_both_diagonals_fin_four T
  rw [card_eq_ncard_isEdge T]
  rcases isEdge_diagonal_fin_four T with h02 | h13
  · have h13 : ¬ T.IsEdge s(1, 3) := fun h => hnot ⟨h02, h⟩
    have hset : {s : Sym2 (Fin 4) | T.IsEdge s} =
        ↑({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)} : Finset (Sym2 (Fin 4))) := by
      ext s
      induction s using Sym2.ind with
      | _ a b =>
        constructor
        · intro h
          exact (by decide : ∀ a b : Fin 4, a ≠ b → s(a, b) ≠ s(1, 3) → s(a, b) ∈
            ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)} : Finset (Sym2 (Fin 4)))) a b h.ne
            (fun e => h13 (e ▸ h))
        · intro h
          rcases (by decide : ∀ a b : Fin 4, s(a, b) ∈
            ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)} : Finset (Sym2 (Fin 4))) →
            (b = a + 1 ∨ a = b + 1) ∨ s(a, b) = s(0, 2)) a b h with h | h
          · exact hside' a b h
          · exact h ▸ h02
    rw [hset, Set.ncard_coe_finset]
    decide
  · have h02 : ¬ T.IsEdge s(0, 2) := fun h => hnot ⟨h, h13⟩
    have hset : {s : Sym2 (Fin 4) | T.IsEdge s} =
        ↑({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 3)} : Finset (Sym2 (Fin 4))) := by
      ext s
      induction s using Sym2.ind with
      | _ a b =>
        constructor
        · intro h
          exact (by decide : ∀ a b : Fin 4, a ≠ b → s(a, b) ≠ s(0, 2) → s(a, b) ∈
            ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 3)} : Finset (Sym2 (Fin 4)))) a b h.ne
            (fun e => h02 (e ▸ h))
        · intro h
          rcases (by decide : ∀ a b : Fin 4, s(a, b) ∈
            ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 3)} : Finset (Sym2 (Fin 4))) →
            (b = a + 1 ∨ a = b + 1) ∨ s(a, b) = s(1, 3)) a b h with h | h
          · exact hside' a b h
          · exact h ▸ h13
    rw [hset, Set.ncard_coe_finset]
    decide

/-! ### Faces and squares -/

/-- On a side of an edge on which there is a cusp, the edge bounds exactly one face. -/
theorem existsUnique_face (T : IdealTriangulation G p cusp ι) {x y c : C} (h : T.IsEdge s(x, y))
    (hc : sbtw x c y) : ∃! z, sbtw x z y ∧ T.IsEdge s(x, z) ∧ T.IsEdge s(z, y) := by
  obtain ⟨z, hz, h1, h2⟩ := T.exists_face h hc
  exact ⟨z, ⟨hz, h1, h2⟩, fun z' ⟨hz', h1', h2'⟩ => T.face_unique hz' hz h1' h2' h1 h2⟩

/-- The diagonal of a square crosses the other diagonal, which is therefore not an edge. -/
theorem not_isEdge_other_diagonal (T : IdealTriangulation G p cusp ι) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsQuadrilateral v₁ v₂ v₃ v₄) : ¬ T.IsEdge s(v₁, v₃) := by
  intro h
  obtain ⟨h1, h2, -, -, -, -, hd⟩ := hq.1
  exact h.not_crosses hd (crosses_iff.mpr (Or.inl ⟨h1, h2⟩))

/-- The two faces along the diagonal of a square are the triangles `v₂ v₃ v₄` and
`v₄ v₁ v₂`. -/
theorem sbtw_faces_of_isQuadrilateral (T : IdealTriangulation G p cusp ι) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsQuadrilateral v₁ v₂ v₃ v₄) : sbtw v₂ v₃ v₄ ∧ sbtw v₄ v₁ v₂ :=
  hq.1.sbtw_faces

/-- A square may be read from either end of its diagonal. -/
theorem isQuadrilateral_rotate_iff (T : IdealTriangulation G p cusp ι) (v₁ v₂ v₃ v₄ : C) :
    T.IsQuadrilateral v₁ v₂ v₃ v₄ ↔ T.IsQuadrilateral v₃ v₄ v₁ v₂ :=
  ⟨IsQuadrilateral.rotate, IsQuadrilateral.rotate⟩

/-- The square cut by a given diagonal is unique. -/
theorem isQuadrilateral_unique (T : IdealTriangulation G p cusp ι) {v₁ v₂ v₃ v₄ w₁ w₃ : C}
    (h : T.IsQuadrilateral v₁ v₂ v₃ v₄) (h' : T.IsQuadrilateral w₁ v₂ w₃ v₄) :
    v₁ = w₁ ∧ v₃ = w₃ :=
  h.1.unique h'.1

/-- An edge with cusps on both sides is the diagonal of a square. -/
theorem exists_isLiftedSquare_of_sbtw (T : IdealTriangulation G p cusp ι) {v₂ v₄ c c' : C}
    (h : T.IsEdge s(v₂, v₄)) (hc : sbtw v₂ c v₄) (hc' : sbtw v₄ c' v₂) :
    ∃ v₁ v₃, T.IsLiftedSquare v₁ v₂ v₃ v₄ := by
  obtain ⟨v₃, h3, e23, e34⟩ := T.exists_face h hc
  obtain ⟨v₁, h1, e41, e12⟩ := T.exists_face (T.isEdge_comm.mp h) hc'
  refine ⟨v₁, v₃, ?_, ?_, e12, e23, e34, e41, h⟩
  · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₂
    have := hbot v₁
    have := hbot v₃
    have := hbot v₄
    simp only [hL] at *
    grind
  · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₂
    have := hbot v₁
    have := hbot v₃
    have := hbot v₄
    simp only [hL] at *
    grind

/-- The two faces along the diagonal of a lifted square lie over two different faces of the
surface exactly when no side of the square is a lift of the edge under the diagonal. -/
theorem isQuadrilateral_iff_label_side_ne (T : IdealTriangulation G p cusp ι) {v₁ v₂ v₃ v₄ : C}
    {i : ι} (hi : T.label s(v₂, v₄) = some i) :
    T.IsQuadrilateral v₁ v₂ v₃ v₄ ↔ T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧
      T.label s(v₁, v₂) ≠ some i ∧ T.label s(v₂, v₃) ≠ some i ∧ T.label s(v₃, v₄) ≠ some i ∧
      T.label s(v₄, v₁) ≠ some i := by
  have := T.isFareyAction
  refine ⟨fun hq => ?_, fun h => h.1.isQuadrilateral hi h.2.1 h.2.2.2.2⟩
  -- the sides of the face `w₄ w₁ w₂`
  have key : ∀ {w₁ w₂ w₃ w₄ : C}, T.IsQuadrilateral w₁ w₂ w₃ w₄ → T.label s(w₂, w₄) = some i →
      T.label s(w₁, w₂) ≠ some i ∧ T.label s(w₄, w₁) ≠ some i := by
    intro w₁ w₂ w₃ w₄ hw hl
    obtain ⟨-, -, e12, -, -, e41, e24⟩ := hw.1
    have f2 := hw.1.sbtw_faces.2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨g, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ :=
        hw.1.exists_smul_face hl f2.cyclic_left h e24 e41
      · exact e12.ne (eq_of_smul_cycle h1 h3 h2).symm
      · refine hw.2 g ?_
        rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h1, h2, h3]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    · obtain ⟨g, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ :=
        hw.1.exists_smul_face hl f2 h e12 e24
      · exact e24.ne (eq_of_smul_cycle h1 h2 h3)
      · refine hw.2 g ?_
        rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h1, h2, h3]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
  have hl : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
  exact ⟨hq.1, (key hq hi).1, (key hq.rotate hl).2, (key hq.rotate hl).1, (key hq hi).2⟩

/-- When no deck transformation other than the identity fixes a cusp, as on a surface whose
marked points all lie on the boundary, two sides of a face are lifts of different edges. -/
theorem label_face_ne_of_forall_smul_eq (T : IdealTriangulation G p cusp ι)
    (hfree : ∀ (g : G) (x : C), g • x = x → g = 1) {a b c : C} (habc : sbtw a b c)
    (hab : T.IsEdge s(a, b)) (hbc : T.IsEdge s(b, c)) (hca : T.IsEdge s(c, a)) :
    T.label s(a, b) ≠ T.label s(b, c) := by
  have := T.isFareyAction
  intro h
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hab
  obtain ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := T.exists_smul_eq_mk hi (h ▸ hi)
  · exact T.not_smul_rotate_face habc.cyclic_left hbc hca hab g h2 h1
  · have hg := hfree g b h2
    rw [hg, one_smul] at h1
    exact hca.ne h1.symm

/-- When no deck transformation other than the identity fixes a cusp, as on a surface whose
marked points all lie on the boundary, two sides of a square that follow each other are lifts of
different edges, and the two pairs of opposite sides are not both pairs of lifts of one edge: if
the four sides are not lifts of four different edges, then either the first and the third or the
second and the fourth are lifts of one edge, but not both. -/
theorem label_side_ne_of_forall_smul_eq (T : IdealTriangulation G p cusp ι)
    (hfree : ∀ (g : G) (x : C), g • x = x → g = 1) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) ∧ T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) ∧
      T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) ∧ T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) ∧
      ¬ (T.label s(v₁, v₂) = T.label s(v₃, v₄) ∧ T.label s(v₂, v₃) = T.label s(v₄, v₁)) := by
  have := T.isFareyAction
  -- two sides at an end of the diagonal
  have key : ∀ {w₁ w₂ w₃ w₄ : C}, T.IsLiftedSquare w₁ w₂ w₃ w₄ →
      T.label s(w₁, w₂) ≠ T.label s(w₂, w₃) := by
    intro w₁ w₂ w₃ w₄ hw h
    obtain ⟨f1, f2⟩ := hw.sbtw_faces
    obtain ⟨s1, -, e12, e23, e34, e41, e24⟩ := hw
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp e12
    obtain ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := T.exists_smul_eq_mk hi (h ▸ hi)
    · have hs : sbtw w₃ (g • w₄) w₂ := by
        have h3 := (sbtw_smul_iff g).mpr f2
        rw [h1, h2] at h3
        exact h3.cyclic_right
      have e1 : T.IsEdge s(w₃, g • w₄) := by
        have h3 := (T.isEdge_smul_iff g).mpr e24
        rwa [h2] at h3
      have e2 : T.IsEdge s(g • w₄, w₂) := by
        have h3 := (T.isEdge_smul_iff g).mpr e41
        rwa [h1] at h3
      have h4 : w₄ = g • w₄ :=
        T.face_unique f1.cyclic_left hs e34 (T.isEdge_comm.mp e24) e1 e2
      have hg := hfree g w₄ h4.symm
      rw [hg, one_smul] at h1
      exact e12.ne h1
    · have hg := hfree g w₂ h2
      rw [hg, one_smul] at h1
      have s1' : sbtw w₁ w₂ w₃ := s1
      rw [h1] at s1'
      exact sbtw_irrefl_left_right s1'
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  have hq' := hq
  obtain ⟨s1, s2, e12, e23, e34, e41, e24⟩ := hq
  have e42 : T.IsEdge s(v₄, v₂) := T.isEdge_comm.mp e24
  refine ⟨key hq', label_face_ne_of_forall_smul_eq T hfree f1 e23 e34 e42, key hq'.rotate,
    label_face_ne_of_forall_smul_eq T hfree f2 e41 e12 e24, ?_⟩
  rintro ⟨ha, hb⟩
  obtain ⟨a, hia⟩ := T.isEdge_iff_exists.mp e12
  obtain ⟨b, hib⟩ := T.isEdge_iff_exists.mp e23
  have h24 : v₂ ≠ v₄ := e24.ne
  -- a half turn of the square has order two
  have turn : ∀ g : G, g • v₂ = v₄ → g • v₄ = v₂ → g = 1 := by
    intro g h1 h2
    refine T.eq_one_of_pow_eq_one g 2 (by decide) (T.eq_one_of_smul_eq (g ^ 2) v₂ v₄ h24 ?_ ?_)
    · rw [pow_two, mul_smul, h1, h2]
    · rw [pow_two, mul_smul, h2, h1]
  obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hia (ha ▸ hia)
  · -- `g` maps the face `v₄ v₁ v₂` to the face `v₂ v₃ v₄`
    have hs : sbtw v₄ (g • v₄) v₃ := by
      have h3 := (sbtw_smul_iff g).mpr f2
      rw [g1, g2] at h3
      exact h3.cyclic_right
    have e1 : T.IsEdge s(v₄, g • v₄) := by
      have h3 := (T.isEdge_smul_iff g).mpr e24
      rwa [g2] at h3
    have e2 : T.IsEdge s(g • v₄, v₃) := by
      have h3 := (T.isEdge_smul_iff g).mpr e41
      rwa [g1] at h3
    have h4 : v₂ = g • v₄ := T.face_unique f1.cyclic_right hs e42 e23 e1 e2
    have hg := turn g g2 h4.symm
    rw [hg, one_smul] at g1
    have s1' : sbtw v₁ v₂ v₃ := s1
    rw [g1] at s1'
    exact sbtw_irrefl_left_right s1'
  obtain ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := T.exists_smul_eq_mk hib (hb ▸ hib)
  · -- `h` maps the face `v₂ v₃ v₄` to the face `v₄ v₁ v₂`
    have hs : sbtw v₁ (h • v₄) v₄ := by
      have h3 := (sbtw_smul_iff h).mpr f1
      rw [h1, h2] at h3
      exact h3.cyclic_left
    have e1 : T.IsEdge s(v₁, h • v₄) := by
      have h3 := (T.isEdge_smul_iff h).mpr e34
      rwa [h2] at h3
    have e2 : T.IsEdge s(h • v₄, v₄) := by
      have h3 := (T.isEdge_smul_iff h).mpr e42
      rwa [h1] at h3
    have h4 : v₂ = h • v₄ := T.face_unique f2.cyclic_left hs e12 e24 e1 e2
    have hh := turn h h1 h4.symm
    rw [hh, one_smul] at h1
    exact h24 h1
  · -- the two gluing maps commute, which is impossible
    have hk : (h⁻¹ * g⁻¹ * h * g) • v₂ = v₂ := by
      rw [mul_smul, mul_smul, mul_smul, g2, h2, ← g1, inv_smul_smul, ← h1, inv_smul_smul]
    have hcomm : h * g = g * h := by
      have h5 := hfree _ _ hk
      have h6 : h⁻¹ * g⁻¹ * (h * g) = 1 := by rw [← mul_assoc]; exact h5
      have h7 : (g * h)⁻¹ * (h * g) = 1 := by rw [mul_inv_rev]; exact h6
      exact (inv_mul_eq_one.mp h7).symm
    have p1 : sbtw v₄ v₃ (g • v₄) := by
      have h3 := (sbtw_smul_iff g).mpr f2.cyclic_left
      rwa [g1, g2] at h3
    have p2 : sbtw v₄ v₃ (g • v₃) := by
      have h3 := (sbtw_smul_iff g).mpr s1
      rwa [g1, g2] at h3
    have p3 : sbtw v₁ v₄ (h • v₄) := by
      have h3 := (sbtw_smul_iff h).mpr f1
      rwa [h1, h2] at h3
    have p4 : sbtw v₄ (g • v₄) (h • v₄) := by
      have h3 := (sbtw_smul_iff h).mpr p2.cyclic_left
      rw [h2, ← mul_smul, hcomm, mul_smul, h2] at h3
      exact h3
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₃
    have := hbot v₄
    have := hbot v₁
    have := hbot (g • v₄)
    have := hbot (h • v₄)
    simp only [hL] at p1 p3 p4 s2
    grind

/-! ### Diagonal exchanges -/

/-- A diagonal exchange changes the triangulation. -/
theorem not_isFlip_self (T : IdealTriangulation G p cusp ι) (i : ι) : ¬ T.IsFlip T i :=
  fun h => h.1 rfl

/-- The inverse of a diagonal exchange is the diagonal exchange in the edge of the same
index. -/
theorem isFlip_comm (T T' : IdealTriangulation G p cusp ι) (i : ι) :
    T.IsFlip T' i ↔ T'.IsFlip T i :=
  ⟨IsFlip.symm, IsFlip.symm⟩

/-- The result of the diagonal exchange in a given edge is unique. -/
theorem isFlip_right_unique {T T' T'' : IdealTriangulation G p cusp ι} {i : ι}
    (h : T.IsFlip T' i) (h' : T.IsFlip T'' i) : T' = T'' := by
  have := T.isFareyAction
  exact h.unique h'

/-- Two triangulations differ by a diagonal exchange in at most one index. -/
theorem isFlip_index_unique {T T' : IdealTriangulation G p cusp ι} {i j : ι}
    (h : T.IsFlip T' i) (h' : T.IsFlip T' j) : i = j :=
  h.index_unique h'

/-- A diagonal exchange replaces the diagonal of a square by the other diagonal, with the same
index, and keeps the four sides and their indices. -/
theorem exists_square_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) :
    ∃ (v₁ v₂ v₃ v₄ : C) (a b c d : ι), T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧
      T'.IsLiftedSquare v₂ v₃ v₄ v₁ ∧ T.label s(v₂, v₄) = some i ∧
      T'.label s(v₃, v₁) = some i ∧
      (T.label s(v₁, v₂) = some a ∧ T.label s(v₂, v₃) = some b ∧ T.label s(v₃, v₄) = some c ∧
        T.label s(v₄, v₁) = some d) ∧
      (T'.label s(v₁, v₂) = some a ∧ T'.label s(v₂, v₃) = some b ∧ T'.label s(v₃, v₄) = some c ∧
        T'.label s(v₄, v₁) = some d) := by
  have := T.isFareyAction
  exact hf.exists_square

/-- The exchanged edge is no longer an edge after the exchange. -/
theorem label_eq_none_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) {s : Sym2 C} (h : T.label s = some i) : T'.label s = none :=
  hf.label_eq_none h

/-- An edge with no cusp on one side, a boundary arc, cannot be exchanged. -/
theorem not_isFlip_of_forall_not_sbtw {T T' : IdealTriangulation G p cusp ι}
    {i : ι} {a b : C} (h : T.label s(a, b) = some i) (hb : ∀ c, ¬ sbtw a c b) :
    ¬ T.IsFlip T' i := by
  have := T.isFareyAction
  intro hf
  obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare h
  exact hb v₃ hq.sbtw_faces.1

/-- An edge that is also a side of the square that it cuts, the inner side of a face folded onto
itself, cannot be exchanged. -/
theorem label_side_ne_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C} (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (h : T.label s(v₂, v₄) = some i) :
    T.label s(v₁, v₂) ≠ some i ∧ T.label s(v₂, v₃) ≠ some i ∧ T.label s(v₃, v₄) ≠ some i ∧
      T.label s(v₄, v₁) ≠ some i := by
  have := T.isFareyAction
  exact hf.label_side_ne hq h

/-- The diagonal of a square of the surface can be exchanged, in exactly one way, and the new edge
of that index is the other diagonal. -/
theorem existsUnique_isFlip_of_isQuadrilateral {T : IdealTriangulation G p cusp ι}
    {k : ι} {v₁ v₂ v₃ v₄ : C} (hq : T.IsQuadrilateral v₁ v₂ v₃ v₄)
    (hk : T.label s(v₂, v₄) = some k) :
    ∃! T' : IdealTriangulation G p cusp ι, T.IsFlip T' k ∧ T'.label s(v₁, v₃) = some k := by
  have := T.isFareyAction
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := (isQuadrilateral_iff_label_side_ne T hk).mp hq
  obtain ⟨T', hf, hl⟩ := hq.1.exists_isFlip hk h₁ h₂ h₃ h₄
  exact ⟨T', ⟨hf, hl⟩, fun T'' h => h.1.unique hf⟩

/-- The diagonal exchange is defined exactly at the edges that are diagonals of squares of the
surface: an edge can be exchanged exactly when a lift of it cuts a square. -/
theorem exists_isFlip_iff_exists_isQuadrilateral (T : IdealTriangulation G p cusp ι) (i : ι) :
    (∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' i) ↔
      ∃ v₁ v₂ v₃ v₄ : C, T.IsQuadrilateral v₁ v₂ v₃ v₄ ∧ T.label s(v₂, v₄) = some i := by
  have := T.isFareyAction
  constructor
  · rintro ⟨T', hf⟩
    obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -⟩ := exists_square_of_isFlip hf
    exact ⟨v₁, v₂, v₃, v₄, hf.isQuadrilateral hq hi, hi⟩
  · rintro ⟨v₁, v₂, v₃, v₄, hq, hi⟩
    obtain ⟨T', hf, -⟩ := (existsUnique_isFlip_of_isQuadrilateral hq hi).exists
    exact ⟨T', hf⟩

/-- The inner edge of a triangle folded onto itself is the diagonal of no square: if a face has two
sides that are lifts of one edge, the edge has that face on both sides. -/
theorem not_isQuadrilateral_of_label_two_sides (T : IdealTriangulation G p cusp ι) {i : ι}
    {x z r : C} (hxzr : sbtw x z r) (hxr : T.label s(x, r) = some i)
    (hxz : T.label s(x, z) = some i) (hzr : T.IsEdge s(z, r)) {v₁ v₂ v₃ v₄ : C}
    (hi : T.label s(v₂, v₄) = some i) : ¬ T.IsQuadrilateral v₁ v₂ v₃ v₄ := by
  have := T.isFareyAction
  intro hq
  obtain ⟨T', hf, -⟩ := (existsUnique_isFlip_of_isQuadrilateral hq hi).exists
  exact hf.not_label_two_sides hxzr hxr hxz hzr

/-- Any two triangulations with the same finite set of indices are joined by a finite sequence
of diagonal exchanges followed by a re-indexing. -/
theorem exists_flip_sequence [Finite ι] (T T₀ : IdealTriangulation G p cusp ι) :
    ∃ α : Equiv.Perm ι,
      Relation.ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T
        (T₀.reindex α) := by
  have := T.isFareyAction
  exact exists_reflTransGen_isFlip T T₀

/-- Induction along diagonal exchanges: for finitely many indices, a property of the labellings
of the pairs of cusps that is kept by every diagonal exchange and by every renaming of the
indices holds for every ideal triangulation as soon as it holds for one. -/
theorem forall_label_of_isFlip [Finite ι] {W : (Sym2 C → Option ι) → Prop}
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → W T.label →
      W T'.label)
    (hre : ∀ (label : Sym2 C → Option ι) (α : Equiv.Perm ι), W label →
      W fun s => (label s).map α)
    {T₀ : IdealTriangulation G p cusp ι} (h₀ : W T₀.label) (T : IdealTriangulation G p cusp ι) :
    W T.label :=
  forall_of_isFlip_of_map hflip hre h₀ T

/-- Diagonal exchanges in two edges that bound no common corner commute: four exchanges,
alternately in the two edges, lead back to the first triangulation. -/
theorem exists_isFlip_cycle_of_cornerCount_eq_zero {T Tα Tβ : IdealTriangulation G p cusp ι}
    {α β : ι}
    (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h0 : T.cornerCount α β = 0) (h0' : T.cornerCount β α = 0) :
    ∃ Tαβ : IdealTriangulation G p cusp ι, Tα.IsFlip Tαβ β ∧ Tαβ.IsFlip Tβ α ∧ Tβ.IsFlip T β := by
  have := T.isFareyAction
  obtain ⟨Tαβ, h1, h2⟩ := hα.exists_isFlip_of_cornerCount_eq_zero
    (fun U k v₁ v₂ v₃ v₄ hq hk h₁ h₂ h₃ h₄ => (hq.exists_isFlip hk h₁ h₂ h₃ h₄).imp fun _ h => h.1)
    hβ hne h0 h0'
  exact ⟨Tαβ, h2, h1.symm, hβ.symm⟩

/-- The pentagon relation on any surface: when two edges that can be exchanged bound exactly one
common corner, five exchanges, alternately in the two edges, lead back to the first
triangulation with the indices of the two edges exchanged. -/
theorem exists_isFlip_cycle_of_cornerCount_add_eq_one [DecidableEq ι]
    {T Tα Tβ : IdealTriangulation G p cusp ι} {α β : ι}
    (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h1 : T.cornerCount α β + T.cornerCount β α = 1) :
    ∃ T₂ T₃ T₄ : IdealTriangulation G p cusp ι, Tα.IsFlip T₂ β ∧ T₂.IsFlip T₃ α ∧ T₃.IsFlip T₄ β ∧
      T₄.IsFlip (T.reindex (Equiv.swap α β)) α := by
  have := T.isFareyAction
  obtain ⟨Tβα, Tαβ, h2, h3, h4⟩ := hα.exists_isFlip_of_cornerCount_add_eq_one
    (fun U k v₁ v₂ v₃ v₄ hq hk h₁ h₂ h₃ h₄ => (hq.exists_isFlip hk h₁ h₂ h₃ h₄).imp fun _ h => h.1)
    hβ hne h1
  refine ⟨Tβα, Tαβ.reindex (Equiv.swap α β), Tβ.reindex (Equiv.swap α β), h2, h4, ?_, ?_⟩
  · have h := h3.symm.reindex (Equiv.swap α β)
    rwa [Equiv.symm_swap, Equiv.swap_apply_left] at h
  · have h := hβ.symm.reindex (Equiv.swap α β)
    rwa [Equiv.symm_swap, Equiv.swap_apply_right] at h

/-! ### Re-indexing -/

/-- The edge of index `i` of the re-indexed triangulation is the edge of index `α i`. -/
theorem label_reindex_iff (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (s : Sym2 C)
    (i : ι) :
    (T.reindex α).label s = some i ↔ T.label s = some (α i) :=
  label_reindex_eq_some_iff T α s i

/-- Re-indexing does not change the set of edges. -/
theorem isEdge_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (s : Sym2 C) :
    (T.reindex α).IsEdge s ↔ T.IsEdge s :=
  isEdge_reindex_iff T α s

/-- Re-indexing by the identity does nothing. -/
theorem reindex_one_eq (T : IdealTriangulation G p cusp ι) : T.reindex 1 = T :=
  reindex_one T

/-- Re-indexing by `α` and then by `β` is re-indexing by `α * β`. -/
theorem reindex_reindex_eq (T : IdealTriangulation G p cusp ι) (α β : Equiv.Perm ι) :
    (T.reindex α).reindex β = T.reindex (α * β) :=
  reindex_reindex T α β

/-- Two triangulations with the same edges differ by a re-indexing. -/
theorem exists_reindex_of_isEdge_iff_isEdge {T T' : IdealTriangulation G p cusp ι}
    (h : ∀ s, T.IsEdge s ↔ T'.IsEdge s) : ∃ α : Equiv.Perm ι, T = T'.reindex α :=
  exists_reindex_of_isEdge_iff h

/-- Re-indexing carries a diagonal exchange in the edge `i` to a diagonal exchange in the edge
whose new index is `α⁻¹ i`. -/
theorem isFlip_reindex {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    (α : Equiv.Perm ι) : (T.reindex α).IsFlip (T'.reindex α) (α.symm i) :=
  hf.reindex α

/-! ### Corner numbers and the adjacency matrix -/

/-- The corners between two edges form finitely many orbits, so that the corner number counts
them. -/
theorem finite_orbits_cornerSet (T : IdealTriangulation G p cusp ι) (i j : ι) :
    ((fun p : C × C × C => (Quotient.mk (MulAction.orbitRel G (C × C × C)) p)) ''
      T.cornerSet i j).Finite := by
  have := T.isFareyAction
  exact T.finite_image_cornerSet i j

/-- In a triangle with the vertices `0`, `1`, `2` in counterclockwise order, the side from `0` to
`1` comes first counterclockwise at the vertex `0` and the side from `0` to `2` second: there is
one corner from the first to the second and none from the second to the first. -/
theorem cornerCount_fin_three {G : Type*} [Group G] [MulAction G (Fin 3)] [Subsingleton G]
    {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 3 → Filter E}
    (T : IdealTriangulation G p cusp ι) {i j : ι} (hi : T.label s(0, 1) = some i)
    (hj : T.label s(0, 2) = some j) : T.cornerCount i j = 1 ∧ T.cornerCount j i = 0 := by
  have h12 : T.IsEdge s(1, 2) := isEdge_of_forall_not_sbtw T (by decide) (by
    intro c
    rw [Fin.sbtw_iff]
    revert c
    decide)
  have hij : T.cornerSet i j = {(0, 1, 2)} := by
    ext ⟨v, x, y⟩
    rw [T.mem_cornerSet_iff]
    constructor
    · rintro ⟨hs, h1, h2, -⟩
      have e1 := eq_of_label_eq_of_subsingleton T h1 hi
      have e2 := eq_of_label_eq_of_subsingleton T h2 hj
      rw [Fin.sbtw_iff] at hs
      rw [Sym2.eq_iff] at e1 e2
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      exact (by decide : ∀ v x y : Fin 3, v < x ∧ x < y ∨ x < y ∧ y < v ∨ y < v ∧ v < x →
        v = 0 ∧ x = 1 ∨ v = 1 ∧ x = 0 → v = 0 ∧ y = 2 ∨ v = 2 ∧ y = 0 →
        v = 0 ∧ x = 1 ∧ y = 2) v x y hs e1 e2
    · intro h
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by rw [Fin.sbtw_iff]; decide, hi, hj, h12⟩
  have hji : T.cornerSet j i = ∅ := by
    ext ⟨v, x, y⟩
    rw [T.mem_cornerSet_iff]
    constructor
    · rintro ⟨hs, h1, h2, -⟩
      have e1 := eq_of_label_eq_of_subsingleton T h1 hj
      have e2 := eq_of_label_eq_of_subsingleton T h2 hi
      rw [Fin.sbtw_iff] at hs
      rw [Sym2.eq_iff] at e1 e2
      exact (by decide : ∀ v x y : Fin 3, v < x ∧ x < y ∨ x < y ∧ y < v ∨ y < v ∧ v < x →
        v = 0 ∧ x = 2 ∨ v = 2 ∧ x = 0 → v = 0 ∧ y = 1 ∨ v = 1 ∧ y = 0 → False) v x y hs e1 e2
    · intro h
      exact absurd h (Set.notMem_empty _)
  rw [cornerCount_eq_ncard, cornerCount_eq_ncard, hij, hji]
  simp

/-- In a triangle with the vertices `0`, `1`, `2` in counterclockwise order, the entry of the
adjacency matrix from the side `0 1` to the side `0 2` is `1`. -/
theorem adjacency_fin_three {G : Type*} [Group G] [MulAction G (Fin 3)] [Subsingleton G]
    {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 3 → Filter E}
    (T : IdealTriangulation G p cusp ι) {i j : ι} (hi : T.label s(0, 1) = some i)
    (hj : T.label s(0, 2) = some j) : T.adjacency i j = 1 := by
  obtain ⟨h1, h2⟩ := cornerCount_fin_three T hi hj
  rw [adjacency, h1, h2]
  rfl

/-- In a square with the vertices `0`, `1`, `2`, `3` in counterclockwise order that is cut by the
diagonal from `0` to `2`, the sides from `0` to `1` and from `0` to `3` do not bound a common
face: there is no corner between them, in either order. -/
theorem cornerCount_fin_four_of_isEdge {G : Type*} [Group G] [MulAction G (Fin 4)]
    [Subsingleton G] {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 4 → Filter E}
    (T : IdealTriangulation G p cusp ι) {i j : ι}
    (hi : T.label s(0, 1) = some i) (hj : T.label s(0, 3) = some j) (h : T.IsEdge s(0, 2)) :
    T.cornerCount i j = 0 ∧ T.cornerCount j i = 0 := by
  have h13 : ¬ T.IsEdge s(1, 3) := fun h' => not_isEdge_both_diagonals_fin_four T ⟨h, h'⟩
  have hij : T.cornerSet i j = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨v, x, y⟩ hp
    rw [T.mem_cornerSet_iff] at hp
    obtain ⟨-, h1, h2, h3⟩ := hp
    have e1 := eq_of_label_eq_of_subsingleton T h1 hi
    have e2 := eq_of_label_eq_of_subsingleton T h2 hj
    rw [Sym2.eq_iff] at e1 e2
    obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 3 :=
      (by decide : ∀ v x y : Fin 4, v = 0 ∧ x = 1 ∨ v = 1 ∧ x = 0 →
        v = 0 ∧ y = 3 ∨ v = 3 ∧ y = 0 → x = 1 ∧ y = 3) v x y e1 e2
    exact h13 h3
  have hji : T.cornerSet j i = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨v, x, y⟩ hp
    rw [T.mem_cornerSet_iff] at hp
    obtain ⟨-, h1, h2, h3⟩ := hp
    have e1 := eq_of_label_eq_of_subsingleton T h1 hj
    have e2 := eq_of_label_eq_of_subsingleton T h2 hi
    rw [Sym2.eq_iff] at e1 e2
    obtain ⟨rfl, rfl⟩ : x = 3 ∧ y = 1 :=
      (by decide : ∀ v x y : Fin 4, v = 0 ∧ x = 3 ∨ v = 3 ∧ x = 0 →
        v = 0 ∧ y = 1 ∨ v = 1 ∧ y = 0 → x = 3 ∧ y = 1) v x y e1 e2
    exact h13 (T.isEdge_comm.mp h3)
  rw [cornerCount_eq_ncard, cornerCount_eq_ncard, hij, hji]
  simp

/-- The adjacency matrix is antisymmetric. -/
theorem adjacency_antisymm (T : IdealTriangulation G p cusp ι) (i j : ι) :
    T.adjacency j i = -T.adjacency i j := by
  rw [adjacency, adjacency]
  ring

/-- The diagonal entries of the adjacency matrix vanish. -/
theorem adjacency_self (T : IdealTriangulation G p cusp ι) (i : ι) : T.adjacency i i = 0 := by
  rw [adjacency]
  ring

/-- Re-indexing permutes the rows and the columns of the table of corner numbers. -/
theorem cornerCount_reindex_eq (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i j : ι) :
    (T.reindex α).cornerCount i j = T.cornerCount (α i) (α j) :=
  T.cornerCount_reindex α i j

/-- Re-indexing permutes the rows and the columns of the adjacency matrix. -/
theorem adjacency_reindex_eq (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i j : ι) :
    (T.reindex α).adjacency i j = T.adjacency (α i) (α j) :=
  T.adjacency_reindex α i j

section Square

variable {T : IdealTriangulation G p cusp ι} {v₁ v₂ v₃ v₄ : C} {i a b c d : ι}

/-- The corners that end on the diagonal of a square: the diagonal comes second after the sides
`v₂ v₃` and `v₄ v₁`. -/
theorem cornerCount_side_diagonal [DecidableEq ι] (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (hb : T.label s(v₂, v₃) = some b)
    (hd : T.label s(v₄, v₁) = some d) (h : ι) :
    T.cornerCount h i = (if h = b then 1 else 0) + (if h = d then 1 else 0) := by
  have := T.isFareyAction
  exact hq.cornerCount_right hi hb hd h

/-- The corners that start on the diagonal of a square: the diagonal comes first before the sides
`v₁ v₂` and `v₃ v₄`. -/
theorem cornerCount_diagonal_side [DecidableEq ι] (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hc : T.label s(v₃, v₄) = some c) (k : ι) :
    T.cornerCount i k = (if k = a then 1 else 0) + (if k = c then 1 else 0) := by
  have := T.isFareyAction
  exact hq.cornerCount_left hi ha hc k

/-- The entry of the adjacency matrix from the diagonal of a square to the side `v₁ v₂` is `1`
when this side differs from the three other sides. -/
theorem adjacency_diagonal_side_of_ne (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    T.adjacency i a = 1 := by
  have := T.isFareyAction
  classical
  rw [adjacency, hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd]
  simp [hab, hac, had]

/-- The entry of the adjacency matrix from the diagonal of a square to the side `v₁ v₂` is `2`
when this side is the same edge as the opposite side and differs from the two other sides. -/
theorem adjacency_diagonal_side_of_eq_opposite (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some a)
    (hd : T.label s(v₄, v₁) = some d) (hab : a ≠ b) (had : a ≠ d) :
    T.adjacency i a = 2 := by
  have := T.isFareyAction
  classical
  rw [adjacency, hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd]
  simp [hab, had]

/-- The entry of the adjacency matrix from the diagonal of a square to the side `v₁ v₂` is `0`
when this side is the same edge as the next side `v₂ v₃` and differs from the two other
sides. -/
theorem adjacency_diagonal_side_of_eq_next (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some a) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) (hac : a ≠ c) (had : a ≠ d) :
    T.adjacency i a = 0 := by
  have := T.isFareyAction
  classical
  rw [adjacency, hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd]
  simp [hac, had]

/-- A diagonal exchange in the edge `i` changes the sign of the entries of the adjacency matrix
in the row and the column of `i`. -/
theorem adjacency_of_isFlip {T' : IdealTriangulation G p cusp ι} (hf : T.IsFlip T' i) (h : ι) :
    T'.adjacency h i = -T.adjacency h i := by
  have := T'.isFareyAction
  exact hf.adjacency_right h

/-- A diagonal exchange in the edge `i` turns the corners that start with this edge into corners
that end with it, and conversely. -/
theorem cornerCount_of_isFlip {T' : IdealTriangulation G p cusp ι} (hf : T.IsFlip T' i) (h : ι) :
    T'.cornerCount h i = T.cornerCount i h ∧ T'.cornerCount i h = T.cornerCount h i := by
  have := T'.isFareyAction
  exact ⟨hf.cornerCount_right h, hf.cornerCount_left h⟩

/-- The mutation rule: the change, under a diagonal exchange in the edge `i`, of the entries of
the adjacency matrix away from the row and the column of `i`. -/
theorem adjacency_of_isFlip_of_ne {T' : IdealTriangulation G p cusp ι} {h k : ι}
    (hf : T.IsFlip T' i)
    (hh : h ≠ i) (hk : k ≠ i) :
    T'.adjacency h k = T.adjacency h k + T.cornerCount i k * T.adjacency h i -
      T.cornerCount i h * T.adjacency k i := by
  have := T'.isFareyAction
  exact hf.adjacency_of_ne hh hk

/-- Two edges bound at most two corners in a given order. -/
theorem cornerCount_le (T : IdealTriangulation G p cusp ι) (h k : ι) : T.cornerCount h k ≤ 2 := by
  have := T.isFareyAction
  exact T.cornerCount_le_two h k

/-- The entries of the adjacency matrix are `0`, `±1` or `±2`. -/
theorem adjacency_mem_Icc (T : IdealTriangulation G p cusp ι) (h k : ι) :
    T.adjacency h k ∈ Set.Icc (-2 : ℤ) 2 := by
  have := T.isFareyAction
  exact T.adjacency_bounds h k

/-- An edge has two sides, so that it comes first in at most two corners. -/
theorem sum_cornerCount_le [Fintype ι] (T : IdealTriangulation G p cusp ι) (h : ι) :
    ∑ k, T.cornerCount h k ≤ 2 := by
  have := T.isFareyAction
  exact T.sum_cornerCount_le_two h

/-- The diagonal of a square comes first in exactly two corners and second in exactly two
corners. -/
theorem sum_cornerCount_diagonal [DecidableEq ι] [Fintype ι] (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) :
    ∑ k, T.cornerCount i k = 2 ∧ ∑ h, T.cornerCount h i = 2 := by
  have := T.isFareyAction
  exact ⟨hq.sum_cornerCount_left hi, hq.sum_cornerCount_right hi⟩

/-- On a surface without boundary, where every edge has cusps on both sides, the faces have
twice as many corners as there are edges. -/
theorem sum_cornerCount_eq_two_mul_card [Fintype ι] (T : IdealTriangulation G p cusp ι)
    (hT : ∀ x y : C, T.IsEdge s(x, y) → ∃ z, sbtw x z y) :
    ∑ h, ∑ k, T.cornerCount h k = 2 * Fintype.card ι := by
  have := T.isFareyAction
  classical
  have key : ∀ h, ∑ k, T.cornerCount h k = 2 := by
    intro h
    obtain ⟨s, hs⟩ := T.exists_label_eq h
    induction s using Sym2.ind with
    | _ x y =>
      have he : T.IsEdge s(x, y) := T.isEdge_of_label_eq_some hs
      obtain ⟨z, hz⟩ := hT x y he
      obtain ⟨z', hz'⟩ := hT y x (T.isEdge_comm.mp he)
      obtain ⟨w₁, w₃, hq⟩ := exists_isLiftedSquare_of_sbtw T he hz hz'
      exact hq.sum_cornerCount_left hs
  rw [Finset.sum_congr rfl fun h _ => key h, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

/-- A diagonal can be exchanged exactly when it separates two different faces of the surface: no
element of the group carries one of the two faces of its square onto the other. -/
theorem exists_isFlip_iff_separates_faces (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) :
    (∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' i) ↔
      ¬ ∃ g : G, (g • v₄, g • v₁, g • v₂) = (v₂, v₃, v₄) ∨
        (g • v₄, g • v₁, g • v₂) = (v₃, v₄, v₂) ∨
        (g • v₄, g • v₁, g • v₂) = (v₄, v₂, v₃) :=
  haveI := T.isFareyAction
  hq.exists_isFlip_iff_separates hi

end Square

/-! ### The surface covered by the lift -/

/-- A corner is read counterclockwise: the same three cusps read the other way round are not a
corner. -/
theorem not_isCorner_swap {label : Sym2 C → Option ι} {v x y : C} (h : IsCorner label v x y) :
    ¬ IsCorner label v y x :=
  fun h' => sbtw_asymm h.1 (sbtw_cyclic_left h'.1)

/-- The three cusps of a corner are distinct. -/
theorem ne_of_isCorner {label : Sym2 C → Option ι} {v x y : C} (h : IsCorner label v x y) :
    v ≠ x ∧ x ≠ y ∧ y ≠ v := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact sbtw_irrefl_left h.1
  · rintro rfl
    exact sbtw_irrefl_right h.1
  · rintro rfl
    exact sbtw_irrefl_left_right h.1

/-- The corners of the lifted faces that the surface covers are the corners that are counted: a
triple of cusps is a corner between a lift of the edge `i` and a lift of the edge `j` exactly
when it is a corner of the lifted triangulation whose sides at its first cusp have the indices
`i` and `j`. -/
theorem mem_cornerSet_iff (T : IdealTriangulation G p cusp ι) {i j : ι} {v x y : C} :
    (v, x, y) ∈ T.cornerSet i j ↔
      IsCorner T.label v x y ∧ T.label s(v, x) = some i ∧ T.label s(v, y) = some j := by
  constructor
  · rintro ⟨h, hi, hj, he⟩
    have hi' : (T.label s(v, x)).isSome := by
      show (T.label s(v, x)).isSome = true
      rw [show T.label s(v, x) = some i from hi]
      rfl
    have hj' : (T.label s(y, v)).isSome := by
      show (T.label s(y, v)).isSome = true
      rw [Sym2.eq_swap, show T.label s(v, y) = some j from hj]
      rfl
    exact ⟨⟨h, hi', he, hj'⟩, hi, hj⟩
  · rintro ⟨⟨h, -, he, -⟩, hi, hj⟩
    exact ⟨h, hi, hj, he⟩

/-- Every edge of the surface is lifted: in the lift of a triangulated surface, every index is
the index of the first side of some corner. -/
theorem exists_isCorner_of_hasCornerMap {label : Sym2 C → Option ι}
    (h : HasCornerMap S G label) (i : ι) :
    ∃ v x y : C, IsCorner label v x y ∧ label s(v, x) = some i := by
  obtain ⟨n, T₀, π, h1, -, h3, -⟩ := h
  obtain ⟨f, k, hfk⟩ := T₀.side_surjective i
  obtain ⟨v, x, y, hc, hπ⟩ := h3 (f, k)
  exact ⟨v, x, y, hc, by rw [h1 v x y hc, hπ, hfk]⟩

/-- The faces of the lift that are exchanged by a deck transformation cover the same face of the
surface: when an element of the group maps a corner to a corner, the first sides of the two
corners have the same index. -/
theorem label_smul_of_hasCornerMap {label : Sym2 C → Option ι}
    (h : HasCornerMap S G label) (g : G) {v x y : C} (hc : IsCorner label v x y)
    (hc' : IsCorner label (g • v) (g • x) (g • y)) :
    label s(g • v, g • x) = label s(v, x) := by
  obtain ⟨n, T₀, π, h1, -, -, h4⟩ := h
  have e : π (v, x, y) = π (g • v, g • x, g • y) := (h4 v x y _ _ _ hc hc').mpr ⟨g, rfl⟩
  rw [h1 _ _ _ hc', h1 _ _ _ hc, e]

/-- The surface has finitely many edges: the indices of an ideal triangulation form a finite
set. -/
theorem finite_index_of_triangulation (T : IdealTriangulation G p cusp ι) : Finite ι :=
  T.finite_index

/-- For the trivial group the surface is a polygon: it has finitely many faces, so an ideal
triangulation for the trivial group has finitely many cusps. -/
theorem finite_of_subsingleton [Subsingleton G] (T : IdealTriangulation G p cusp ι) : Finite C := by
  have := T.finite_index
  have hE : {s : Sym2 C | T.IsEdge s}.Finite := by
    refine Set.Finite.of_finite_image (f := T.label) (Set.toFinite _) ?_
    intro s hs t _ hst
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
    exact eq_of_label_eq_of_subsingleton T hi (hst ▸ hi)
  have hC : (Set.univ : Set C) ⊆ ⋃ s ∈ {s : Sym2 C | T.IsEdge s}, {a | a ∈ s} := by
    intro a _
    obtain ⟨b, hb⟩ := exists_isEdge_of_cusp T a
    exact Set.mem_biUnion hb (Sym2.mem_mk_left a b)
  have hmem : ∀ s : Sym2 C, {a | a ∈ s}.Finite := by
    intro s
    induction s using Sym2.ind with
    | _ x y => exact (Set.toFinite ({x, y} : Set C)).subset fun a ha => Sym2.mem_iff.mp ha
  exact Set.finite_univ_iff.mp ((hE.biUnion fun s _ => hmem s).subset hC)

/-- For finitely many indices there is always a surface: a labelling of the pairs of cusps that
has the other laws of an ideal triangulation is the labelling of an ideal triangulation of some
surface, recorded in some universal cover whose cusps are the points of the Farey set. -/
theorem exists_label_eq_of_laws.{u} {G : Type u} {C : Type*} [Group G] [CircularOrder C]
    [MulAction G C] {ι : Type*} [Finite ι] (label : Sym2 C → Option ι)
    (eq_one_of_smul_eq : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1)
    (eq_one_of_pow_eq_one : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
    (btw_smul : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    ∃ (S : Type) (E : Type u) (_ : TopologicalSpace S) (_ : TopologicalSpace E)
      (_ : MulAction G E) (_ : SimplyConnectedSpace E) (p : E → S) (cusp : C → Filter E)
      (T : IdealTriangulation G p cusp ι), T.label = label :=
  IdealTriangulation.exists_marking_of_laws label eq_one_of_smul_eq eq_one_of_pow_eq_one btw_smul
    label_smul exists_smul_eq exists_label_eq label_eq_none_of_isDiag not_crosses finite_crosses
    exists_crosses exists_three

/-- The model marking carries them all: for finitely many indices, a labelling of the pairs of
cusps that has the other laws of an ideal triangulation is the labelling of an ideal
triangulation of the model surface, recorded in the model universal cover with the model
cusps. -/
theorem exists_modelTriangulation_label_eq.{u} {G : Type u} {C : Type*} [Group G]
    [CircularOrder C] [MulAction G C] {ι : Type*} [Finite ι] (label : Sym2 C → Option ι)
    (eq_one_of_smul_eq : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1)
    (eq_one_of_pow_eq_one : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
    (btw_smul : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    ∃ T : ModelTriangulation G C ι, T.label = label :=
  ⟨ModelMarking.ofLaws label eq_one_of_smul_eq eq_one_of_pow_eq_one btw_smul label_smul
      exists_smul_eq exists_label_eq label_eq_none_of_isDiag not_crosses finite_crosses
      exists_crosses exists_three,
    ModelMarking.ofLaws_label label eq_one_of_smul_eq eq_one_of_pow_eq_one btw_smul label_smul
      exists_smul_eq exists_label_eq label_eq_none_of_isDiag not_crosses finite_crosses
      exists_crosses exists_three⟩

/-- A universal cover carries all the triangulations of its Farey set: if the universal cover
`p : E → S` with the cusps `cusp` carries one ideal triangulation, then every labelling of the
pairs of cusps that has the laws of an ideal triangulation other than the last is the labelling
of an ideal triangulation of `S` recorded in the same universal cover, with the same cusps.  The
last field asks nothing more of the labelled pairs; it says which surface they triangulate and
where in its universal cover their lifts lie. -/
theorem exists_label_eq_of_laws_of_triangulation (T₁ : IdealTriangulation G p cusp ι)
    (label : Sym2 C → Option ι)
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t) :
    ∃ T : IdealTriangulation G p cusp ι, T.label = label :=
  T₁.exists_label_eq_of_laws label label_smul exists_smul_eq exists_label_eq
    label_eq_none_of_isDiag not_crosses finite_crosses exists_crosses

/-- The surface is determined by its Farey set: two surfaces with ideal triangulations that have
the same Farey set, with the same group, and the same set of indices are homeomorphic. -/
theorem nonempty_homeomorph_of_triangulations {S' E' : Type*} [TopologicalSpace S']
    [TopologicalSpace E'] [MulAction G E'] [SimplyConnectedSpace E'] {p' : E' → S'}
    {cusp' : C → Filter E'} (T : IdealTriangulation G p cusp ι)
    (T' : IdealTriangulation G p' cusp' ι) : Nonempty (S ≃ₜ S') :=
  T.nonempty_homeomorph T'

/-- The choice of the model marking is harmless: the model surface of a Farey set is
homeomorphic to every surface that has an ideal triangulation with this Farey set, this group
and this set of indices. -/
theorem nonempty_homeomorph_modelSurface.{u} {S : Type} [TopologicalSpace S] {G : Type u}
    {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type u} [TopologicalSpace E]
    [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {ι : Type*}
    (T : IdealTriangulation G p cusp ι) : Nonempty (ModelSurface G C ι ≃ₜ S) := by
  obtain ⟨T'⟩ := nonempty_modelTriangulation T
  exact T'.nonempty_homeomorph T

/-! ### The universal cover and its cusps -/

/-- The group is the fundamental group of the surface: for an ideal triangulation of the surface
`S` recorded in the universal cover `p : E → S` with the group `G`, the fundamental group of `S`
at every point is isomorphic to `G` with the opposite product. -/
theorem nonempty_fundamentalGroup_mulEquiv (T : IdealTriangulation G p cusp ι) (x : S) :
    Nonempty (FundamentalGroup S x ≃* Gᵐᵒᵖ) := by
  obtain ⟨e, he⟩ := T.isQuotientCoveringMap.surjective x
  exact ⟨T.isQuotientCoveringMap.fundamentalGroupEquiv ⟨e, he⟩⟩

/-- The surface decides the group: over a simply connected surface the group of an ideal
triangulation is trivial. -/
theorem subsingleton_of_simplyConnectedSpace [SimplyConnectedSpace S]
    (T : IdealTriangulation G p cusp ι) : Subsingleton G := by
  obtain ⟨e⟩ : Nonempty E := inferInstance
  obtain ⟨φ⟩ := nonempty_fundamentalGroup_mulEquiv T (p e)
  have h : Subsingleton (FundamentalGroup S (p e)) := inferInstance
  have h' : Subsingleton Gᵐᵒᵖ := φ.symm.toEquiv.subsingleton
  exact MulOpposite.opEquiv.subsingleton

/-- For the trivial group the surface is simply connected at every point: its fundamental group
is trivial. -/
theorem subsingleton_fundamentalGroup [Subsingleton G] (T : IdealTriangulation G p cusp ι)
    (x : S) : Subsingleton (FundamentalGroup S x) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv T x
  exact e.toEquiv.subsingleton

/-- The covering map of an ideal triangulation is onto the surface, continuous and open, and its
fibres are the orbits of the group. -/
theorem proj_spec (T : IdealTriangulation G p cusp ι) :
    Function.Surjective p ∧ Continuous p ∧ IsOpenMap p ∧
      ∀ e e' : E, p e = p e' ↔ ∃ g : G, g • e' = e :=
  ⟨T.isQuotientCoveringMap.surjective, T.isQuotientCoveringMap.continuous,
    T.isQuotientCoveringMap.isOpenQuotientMap.isOpenMap,
    fun _ _ => T.isQuotientCoveringMap.apply_eq_iff_mem_orbit⟩

/-- The group acts freely on the universal cover: an element which fixes a point is the
identity. -/
theorem eq_one_of_smul_eq_self (T : IdealTriangulation G p cusp ι) {g : G} {e : E}
    (h : g • e = e) : g = 1 := by
  have := T.isQuotientCoveringMap.isCancelSMul
  exact isCancelSMul_iff_eq_one_of_smul_eq.mp this g e h

/-- Different points of the Farey set are different cusps: the filters of their neighbourhoods
are different. -/
theorem cusp_injective (T : IdealTriangulation G p cusp ι) : Function.Injective cusp := by
  intro c d h
  by_contra hcd
  have hd := T.disjoint_cusp c d hcd
  rw [h, disjoint_self] at hd
  exact (T.cusp_neBot d).ne hd

/-- A map that runs into a cusp along a proper filter runs into no other cusp along it. -/
theorem cusp_eq_of_tendsto (T : IdealTriangulation G p cusp ι) {A : Type*} {l : Filter A}
    [l.NeBot] {L : A → E} {c d : C} (hc : Tendsto L l (cusp c)) (hd : Tendsto L l (cusp d)) :
    c = d := by
  by_contra hne
  exact hc.not_tendsto (T.disjoint_cusp c d hne) hd

/-- A cusp is an end of the universal cover: its neighbourhoods leave every compact set. -/
theorem cusp_le_cocompact (T : IdealTriangulation G p cusp ι) (c : C) : cusp c ≤ cocompact E := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  have hpK : IsCompact (p '' K) := hK.image T.isQuotientCoveringMap.continuous
  refine mem_of_superset (T.tendsto_cusp c hpK.compl_mem_cocompact) ?_
  intro e he
  exact hKs fun heK => he ⟨e, heK, rfl⟩

/-- Every end of the universal cover over a puncture is exactly one cusp: a proper filter on the
universal cover which leaves every compact set of the surface and has a basis of connected sets
lies in the neighbourhoods of one and only one cusp. -/
theorem existsUnique_le_cusp (T : IdealTriangulation G p cusp ι) {F : Filter E} [hF : F.NeBot]
    (ht : Tendsto p F (cocompact S))
    (hc : ∀ A ∈ F, ∃ B ∈ F, B ⊆ A ∧ IsPreconnected B) : ∃! c : C, F ≤ cusp c := by
  obtain ⟨c, hFc⟩ := T.exists_le_cusp F hF ht hc
  refine ⟨c, hFc, fun d hFd => ?_⟩
  by_contra hne
  exact hF.ne (le_bot_iff.mp ((T.disjoint_cusp d c hne) hFd hFc))

/-- A cusp is an end of the universal cover over a puncture: every compact set of the surface
is left near the cusp. -/
theorem preimage_compl_mem_cusp (T : IdealTriangulation G p cusp ι) (c : C) {K : Set S}
    (hK : IsCompact K) : p ⁻¹' Kᶜ ∈ cusp c :=
  T.tendsto_cusp c hK.compl_mem_cocompact

/-- The neighbourhoods of a cusp are carried by a deck transformation to the neighbourhoods of
its image. -/
theorem smul_mem_cusp_iff (T : IdealTriangulation G p cusp ι) (g : G) (c : C) (A : Set E) :
    A ∈ cusp (g • c) ↔ (fun e : E => g • e) ⁻¹' A ∈ cusp c := by
  rw [← T.map_smul_cusp g c]
  rfl

/-- Every lifted face is realised in the universal cover: for three cusps `v`, `x`, `y` which
span a face of the lifted triangulation there are a face of a triangulation of the surface and a
continuous lift of its characteristic map which runs into the three cusps at the three vertices
of the triangle. -/
theorem exists_lift_of_isCorner (T : IdealTriangulation G p cusp ι) {v x y : C}
    (h : IsCorner T.label v x y) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (f : Fin n) (k : Fin 3)
      (L : Surface.idealTriangle → E), Continuous L ∧ (∀ z, p (L z) = T₀.faceMap f z) ∧
      T.label s(v, x) = some (T₀.side f k) ∧
      Tendsto L (vertexFilter k) (cusp v) ∧ Tendsto L (vertexFilter (k + 1)) (cusp x) ∧
      Tendsto L (vertexFilter (k + 2)) (cusp y) := by
  obtain ⟨n, T₀, π, h1, -, -, -, h5⟩ := T.exists_surface
  obtain ⟨L, hL, hp, hv, hx, hy⟩ := h5 v x y h
  exact ⟨n, T₀, (π (v, x, y)).1, (π (v, x, y)).2, L, hL, hp, h1 v x y h, hv, hx, hy⟩

/-- The vertex filters of the ideal triangle are proper: there are points of the triangle as
close to a vertex as one wishes. -/
theorem vertexFilter_neBot (j : Fin 3) : (vertexFilter j).NeBot :=
  neBot_vertexFilter j

/-- The map `p` is a covering map of the surface. -/
theorem isCoveringMap_proj (T : IdealTriangulation G p cusp ι) : IsCoveringMap p :=
  T.isQuotientCoveringMap.isCoveringMap

/-- The surface is glued from finitely many ideal triangles along their sides. -/
theorem exists_homeomorph_idealRealization (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι), Nonempty (Surface.IdealRealization side ≃ₜ S) := by
  obtain ⟨n, T₀, -⟩ := T.exists_surface
  exact ⟨n, T₀.side, ⟨T₀.toHomeomorph⟩⟩

/-- Every cusp is approached by a lifted face: some lift of a face of a triangulation of the
surface runs into it at a vertex of the triangle.  So the points of `C` are the cusps of the
lifted triangulation in the universal cover, none is left over. -/
theorem exists_lift_tendsto_cusp (T : IdealTriangulation G p cusp ι) (c : C) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (f : Fin n) (k : Fin 3)
      (L : Surface.idealTriangle → E), Continuous L ∧ (∀ z, p (L z) = T₀.faceMap f z) ∧
      Tendsto L (vertexFilter k) (cusp c) := by
  obtain ⟨n, T₀, π, -, -, -, -, h5⟩ := T.exists_surface
  obtain ⟨f, k, L, hL⟩ := T.exists_lift_tendsto_cusp T₀ π h5 c
  exact ⟨n, T₀, f, k, L, hL⟩

/-- Three rays from a point have three ends with every property asked of the cusps of a
universal cover, but they are not a surface: as its own cover, for any group, the tripod
carries no ideal triangulation. -/
theorem isEmpty_tripod {G : Type*} [Group G] [MulAction G (Fin 3)] [MulAction G Tripod]
    (ι : Type*) : IsEmpty (IdealTriangulation G (id : Tripod → Tripod) Tripod.cusp ι) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨n, T₀, π, -, -, -, -, -⟩ := T.exists_surface
  exact Tripod.not_injOn_of_continuous (T₀.faceMap (π (0, 1, 2)).1) (T₀.continuous_faceMap _)
    fun x hx y _ h => (T₀.eq_of_faceMap_eq_of_pos hx h).2

/-! ### The triangulation of the surface under the lift -/

/-- The ideal triangulation `T` is the lift of the ideal triangulation `T₀` of a space `S'`,
glued from `n` ideal triangles, through the map `π` of the corners: the four clauses of
`FareySet.IdealTriangulation.HasCornerMap`, the combinatorial form of the last field of the
structure, for a given space, triangulation and corner map.  The first side of a lifted corner
is a lift of the edge on which the side `k` of the face `f` lies, where `(f, k)` is the image of
the corner; the next corner of a lifted face goes to `(f, k + 1)`; every corner of a face of
`T₀` is reached; and two lifted corners have the same image exactly when an element of the group
maps one to the other. -/
def IsLiftOf (T : IdealTriangulation G p cusp ι) {S' : Type*} [TopologicalSpace S'] {n : ℕ}
    (T₀ : Surface.IdealTriangulation S' (Fin n) ι) (π : C × C × C → Fin n × Fin 3) : Prop :=
  (∀ v x y : C, IsCorner T.label v x y →
    T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
  (∀ v x y : C, IsCorner T.label v x y →
    π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
  (∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c) ∧
  ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
    (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))

/-- The last field gives a triangulation of the space and a map of corners: every ideal
triangulation of the space `S` is the lift of an ideal triangulation `T₀` of `S` by finitely many
ideal triangles, through a map of the corners of the lifted faces onto the corners of the faces
of `T₀`. -/
theorem exists_isLiftOf (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3),
      IsLiftOf T T₀ π :=
  T.hasCornerMap

/-- The map `L` of the ideal triangle to the universal cover is the *lift at the corner*
`(v, x, y)` of the face of `T₀` under it, for the map `π` of corners: it is continuous, it
projects to the characteristic map of the face `f`, where `(f, k)` is the image of the corner,
and it runs into the cusps `v`, `x`, `y` at the vertices `k`, `k + 1`, `k + 2` of the
triangle. -/
def IsFaceLift (p : E → S) (cusp : C → Filter E) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3) (v x y : C)
    (L : Surface.idealTriangle → E) : Prop :=
  Continuous L ∧ (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
    Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
    Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
    Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y)

/-- The last field gives a triangulation of the surface, a map of corners, and a lift of the
face under every corner of the lifted triangulation, which runs into the three cusps of the
corner. -/
theorem exists_isLiftOf_isFaceLift (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3),
      IsLiftOf T T₀ π ∧
      ∀ v x y : C, IsCorner T.label v x y → ∃ L, IsFaceLift p cusp T₀ π v x y L := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  exact ⟨n, T₀, π, ⟨h1, h2, h3, h4⟩, h5⟩

/-- A map of the ideal triangle to the universal cover runs into at most one cusp at each
vertex: the cusps at the vertices of a lifted face are determined by the lift. -/
theorem eq_of_tendsto_vertexFilter (T : IdealTriangulation G p cusp ι)
    {L : Surface.idealTriangle → E} {k : Fin 3} {v w : C}
    (hv : Tendsto L (vertexFilter k) (cusp v)) (hw : Tendsto L (vertexFilter k) (cusp w)) :
    v = w :=
  T.eq_of_tendsto_vertexFilter hv hw

/-- The lift at a corner is unique: two lifts of the face under a corner which run into the
cusps of the corner are equal.  The lifted faces are determined by the triangulation of the
surface and the cusps that the labelling names. -/
theorem isFaceLift_unique (T : IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3} {v x y : C}
    (h : IsCorner T.label v x y) {L L' : Surface.idealTriangle → E}
    (hL : IsFaceLift p cusp T₀ π v x y L) (hL' : IsFaceLift p cusp T₀ π v x y L') : L = L' :=
  T.lift_eq_of_tendsto_cusp hL.1 hL'.1 (fun z => by rw [hL.2.1, hL'.2.1])
    (fun e => sbtw_irrefl_left (e ▸ h.1)) hL.2.2.1 hL'.2.2.1 hL.2.2.2.1 hL'.2.2.2.1

/-- The lift of a face does not run into the cusps of another corner of the same face of the
surface, unless the two corners are equal: the cusps of a lifted face are those of one corner
over each vertex. -/
theorem eq_of_isFaceLift (T : IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    {v x y v' x' y' : C} (hπ : π (v, x, y) = π (v', x', y')) {L : Surface.idealTriangle → E}
    (hL : IsFaceLift p cusp T₀ π v x y L) (hL' : IsFaceLift p cusp T₀ π v' x' y' L) :
    (v, x, y) = (v', x', y') := by
  obtain ⟨-, -, tv, tx, ty⟩ := hL
  obtain ⟨-, -, tv', tx', ty'⟩ := hL'
  rw [← hπ] at tv' tx' ty'
  rw [T.eq_of_tendsto_vertexFilter tv tv', T.eq_of_tendsto_vertexFilter tx tx',
    T.eq_of_tendsto_vertexFilter ty ty']

/-- The deck transformations permute the lifted faces as they permute the corners: the
translate by `g` of the lift at a corner is the lift at the translated corner. -/
theorem isFaceLift_smul (T : IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (h : IsLiftOf T T₀ π) (g : G) {v x y : C} (hc : IsCorner T.label v x y)
    {L : Surface.idealTriangle → E} (hL : IsFaceLift p cusp T₀ π v x y L) :
    IsFaceLift p cusp T₀ π (g • v) (g • x) (g • y) fun z => g • L z :=
  T.lift_smul T₀ π h.2.2.2 g hc hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2

/-- The lifted faces cover the universal cover: every point of it lies on the lift at some
corner of the lifted triangulation. -/
theorem exists_isFaceLift_mem_range (T : IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (h : IsLiftOf T T₀ π)
    (hL : ∀ v x y : C, IsCorner T.label v x y → ∃ L, IsFaceLift p cusp T₀ π v x y L) (e : E) :
    ∃ (v x y : C) (L : Surface.idealTriangle → E), IsCorner T.label v x y ∧
      IsFaceLift p cusp T₀ π v x y L ∧ e ∈ Set.range L := by
  obtain ⟨v, x, y, L, hc, c1, c2, c3, c4, c5, he⟩ :=
    T.exists_lift_mem_range T₀ π h.2.2.1 h.2.2.2 hL e
  exact ⟨v, x, y, L, hc, ⟨c1, c2, c3, c4, c5⟩, he⟩

/-- Isotopic triangulations are recorded by the same structure.  Let `T` and `T'` be ideal
triangulations recorded in the same universal cover, with the same cusps, of a Hausdorff,
locally compact and locally connected surface, which are the lifts of the ideal triangulations
`T₀` and `T₀'` of the surface, with a lift of the face under every corner.  If `T₀` and `T₀'`
are isotopic, the edges of the same index corresponding, then `T` and `T'` are equal. -/
theorem eq_of_isIsotopic_of_isLiftOf [T2Space S] [LocallyCompactSpace S]
    [LocallyConnectedSpace S] (T T' : IdealTriangulation G p cusp ι) {n n' : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {T₀' : Surface.IdealTriangulation S (Fin n') ι}
    {π : C × C × C → Fin n × Fin 3} {π' : C × C × C → Fin n' × Fin 3}
    (h : IsLiftOf T T₀ π) (h' : IsLiftOf T' T₀' π')
    (hL : ∀ v x y : C, IsCorner T.label v x y → ∃ L, IsFaceLift p cusp T₀ π v x y L)
    (hL' : ∀ v x y : C, IsCorner T'.label v x y → ∃ L, IsFaceLift p cusp T₀' π' v x y L)
    (hiso : T₀.IsIsotopic T₀' (Equiv.refl ι)) : T' = T :=
  ext_label <| label_eq_of_isIsotopic T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
    T.tendsto_cusp (fun l hl hc ht => T.exists_le_cusp l hl ht hc)
    ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses,
      T.exists_crosses, T.exists_three⟩
    ⟨T'.label_smul, T'.exists_smul_eq, T'.label_eq_none_of_isDiag, T'.not_crosses,
      T'.finite_crosses, T'.exists_crosses, T'.exists_three⟩
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩ ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2⟩ hL hL' hiso

/-- The cyclic order of the cusps is no free datum.  Let two ideal triangulations be recorded in
the same universal cover, the cusps being named by two cyclically ordered sets `C` and `C'`, and
let `φ` send every point of `C` to the point of `C'` which names the same cusp.  If both are
lifts of the same ideal triangulation `T₀` of the surface, with a lift of the face under every
corner, then `φ` preserves and reflects the cyclic order. -/
theorem sbtw_map_iff_of_isLiftOf {C' : Type*} [CircularOrder C'] [MulAction G C']
    {cusp' : C' → Filter E} (T : IdealTriangulation G p cusp ι)
    (T' : IdealTriangulation G p cusp' ι) {φ : C → C'} (hφ : ∀ c : C, cusp' (φ c) = cusp c)
    {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    {π' : C' × C' × C' → Fin n × Fin 3} (h' : IsLiftOf T' T₀ π')
    (hL : ∀ v x y : C, IsCorner T.label v x y → ∃ L, IsFaceLift p cusp T₀ π v x y L)
    (hL' : ∀ v x y : C', IsCorner T'.label v x y → ∃ L, IsFaceLift p cusp' T₀ π' v x y L)
    (a b c : C) : sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c := by
  have := T'.isFareyAction
  exact sbtw_map_iff_of_hasFaceLifts T.isQuotientCoveringMap T'.disjoint_cusp T'.map_smul_cusp hφ
    ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses,
      T.exists_crosses, T.exists_three⟩
    T'.label_smul h'.2.2.1 hL hL'

/-- The map `L` of the ideal triangle runs into the cusps `v`, `x`, `y` at the vertices `k`,
`k + 1`, `k + 2`. -/
def RunsInto (cusp : C → Filter E) (L : Surface.idealTriangle → E) (k : Fin 3) (v x y : C) :
    Prop :=
  Tendsto L (vertexFilter k) (cusp v) ∧ Tendsto L (vertexFilter (k + 1)) (cusp x) ∧
    Tendsto L (vertexFilter (k + 2)) (cusp y)

/-- The triangulation of the surface in the last field is no choice.  Let `T` be the lift of
the ideal triangulation `T₀` of the surface through the map `π` of corners, with a lift of the
face under every corner, and also of `T₀'` through `π'`.  Then there are a homeomorphism `Φ` of
the surface and a homeomorphism `Φ'` of the universal cover over it which commutes with the deck
transformations, such that `Φ` maps every edge of `T₀` onto the edge of `T₀'` with the same
index and the face of `T₀` under a corner onto the face of `T₀'` under the same corner, and `Φ'`
carries the lift at a corner of a face of `T₀` to a map which runs into the cusps of that
corner. -/
theorem exists_homeomorph_lift_of_isLiftOf (T : IdealTriangulation G p cusp ι) {n n' : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {T₀' : Surface.IdealTriangulation S (Fin n') ι}
    {π : C × C × C → Fin n × Fin 3} {π' : C × C × C → Fin n' × Fin 3}
    (h : IsLiftOf T T₀ π) (h' : IsLiftOf T T₀' π')
    (hL : ∀ v x y : C, IsCorner T.label v x y → ∃ L, IsFaceLift p cusp T₀ π v x y L)
    (hL' : ∀ v x y : C, IsCorner T.label v x y → ∃ L, IsFaceLift p cusp T₀' π' v x y L) :
    ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E),
      (∀ e, p (Φ' e) = Φ (p e)) ∧ (∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e) ∧
      (∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i) ∧
      ∀ v x y : C, IsCorner T.label v x y →
        Φ '' T₀.faceSet (π (v, x, y)).1 = T₀'.faceSet (π' (v, x, y)).1 ∧
        ∀ L, IsFaceLift p cusp T₀ π v x y L →
          RunsInto cusp (fun z => Φ' (L z)) (π (v, x, y)).2 v x y := by
  obtain ⟨Φ, Φ', a1, a2, a3, a4⟩ := T.exists_homeomorph_lift T₀ T₀' π π' h.1 h.2.1 h.2.2.1
    h.2.2.2 hL h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 hL'
  exact ⟨Φ, Φ', a1, a2, a3, fun v x y hc => ⟨(a4 v x y hc).1, fun L hLf =>
    (a4 v x y hc).2 L hLf.1 hLf.2.1 hLf.2.2.1 hLf.2.2.2.1⟩⟩

/-- The universal cover is determined by the labelled pairs.  Two ideal triangulations with the
same labelled pairs of cusps, recorded in two universal covers of two surfaces, for the same
group and the same Farey set, have isomorphic universal covers: there are homeomorphisms of the
surfaces and of the covers, compatible with the covering maps, such that the second commutes
with the deck transformations and carries every cusp to the cusp of the same name. -/
theorem exists_homeomorph_of_label_eq {S' E' : Type*} [TopologicalSpace S'] [TopologicalSpace E']
    [MulAction G E'] [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}
    (T : IdealTriangulation G p cusp ι) (T' : IdealTriangulation G p' cusp' ι)
    (h : T.label = T'.label) :
    ∃ (Φ : S ≃ₜ S') (Φ' : E ≃ₜ E'), (∀ e, p' (Φ' e) = Φ (p e)) ∧
      (∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e) ∧
      ∀ c : C, (map Φ' (cusp c) ⊓ cusp' c).NeBot :=
  T.exists_homeomorph_of_label_eq T' h

/-- The Farey set is determined by the triangulated surface.  Let two ideal triangulations,
recorded in two universal covers with two groups and two sets of cusps, be lifts of the same
ideal triangulation `T₀` of a space, through the maps `π` and `π'` of corners.  Then there are
an isomorphism `φ` of the groups and a bijection `f` of the sets of cusps, compatible with the
actions, which preserves the cyclic order in both directions and the indices of the pairs, and
sends every corner to a corner over the same corner of `T₀`. -/
theorem exists_equiv_of_isLiftOf {S₁ E₁ G₁ C₁ : Type*} [TopologicalSpace S₁] [TopologicalSpace E₁]
    [Group G₁] [CircularOrder C₁] [MulAction G₁ C₁] [MulAction G₁ E₁] [SimplyConnectedSpace E₁]
    {p₁ : E₁ → S₁} {cusp₁ : C₁ → Filter E₁} (T : IdealTriangulation G p cusp ι)
    (T₁ : IdealTriangulation G₁ p₁ cusp₁ ι) {S' : Type*} [TopologicalSpace S'] {n : ℕ}
    {T₀ : Surface.IdealTriangulation S' (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    {π₁ : C₁ × C₁ × C₁ → Fin n × Fin 3} (h : IsLiftOf T T₀ π) (h₁ : IsLiftOf T₁ T₀ π₁) :
    ∃ (φ : G ≃* G₁) (f : C ≃ C₁),
      (∀ (g : G) (z : C), f (g • z) = φ g • f z) ∧
      (∀ a b c : C, sbtw (f a) (f b) (f c) ↔ sbtw a b c) ∧
      (∀ s : Sym2 C, T₁.label (Sym2.map f s) = T.label s) ∧
      ∀ v x y : C, IsCorner T.label v x y →
        IsCorner T₁.label (f v) (f x) (f y) ∧ π₁ (f v, f x, f y) = π (v, x, y) := by
  have := T.isFareyAction
  have := T₁.isFareyAction
  exact exists_equiv_of_isCornerMap
    ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses,
      T.exists_crosses, T.exists_three⟩
    ⟨T₁.label_smul, T₁.exists_smul_eq, T₁.label_eq_none_of_isDiag, T₁.not_crosses,
      T₁.finite_crosses, T₁.exists_crosses, T₁.exists_three⟩
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩ ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2⟩

/-- The surface under an ideal triangulation is determined by it.  Let `T` be the lift of the
ideal triangulation `T₀` of a space `S` through the corner map `π`, and also of `T₀'` on `S'`
through `π'`.  Then `T₀` and `T₀'` have the same number of faces, and there is a homeomorphism of
`S` onto `S'` which maps the face under each lifted corner onto the face under the same corner,
and every edge onto the edge of the same index.  So the last field of the structure involves no
choice: it gives the surface of the triangulation, up to a homeomorphism which respects the
faces and the indexed edges. -/
theorem exists_homeomorph_of_isLiftOf (T : IdealTriangulation G p cusp ι) {S' S'' : Type*}
    [TopologicalSpace S'] [TopologicalSpace S''] {n n' : ℕ}
    {T₀ : Surface.IdealTriangulation S' (Fin n) ι}
    {T₀' : Surface.IdealTriangulation S'' (Fin n') ι}
    {π : C × C × C → Fin n × Fin 3} {π' : C × C × C → Fin n' × Fin 3}
    (h : IsLiftOf T T₀ π) (h' : IsLiftOf T T₀' π') :
    n = n' ∧ ∃ Φ : S' ≃ₜ S'',
      (∀ v x y : C, IsCorner T.label v x y →
        Φ '' T₀.faceSet (π (v, x, y)).1 = T₀'.faceSet (π' (v, x, y)).1) ∧
      ∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i :=
  exists_homeomorph_of_corner_maps T₀ T₀' π π' h.1 h.2.1 h.2.2.1 h.2.2.2
    h'.1 h'.2.1 h'.2.2.1 h'.2.2.2

/-- A diagonal exchange of the lifted triangulations is a diagonal exchange on the surface.  Let
`T` be the lift of the ideal triangulation `T₀` of a space `S'` through the corner map `π`, and
let `T'` differ from `T` by the diagonal exchange in the edge `i`.  Then `T'` is the lift of an
ideal triangulation `T₀'` of the same space `S'`, with the same number of faces, which is
obtained from `T₀` by the diagonal exchange at the edge `i`, the common side of two different
faces of `T₀`. -/
theorem exists_isDiagonalExchange_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) {S' : Type*} [TopologicalSpace S'] {n : ℕ}
    {T₀ : Surface.IdealTriangulation S' (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (h : IsLiftOf T T₀ π) :
    ∃ (T₀' : Surface.IdealTriangulation S' (Fin n) ι) (π' : C × C × C → Fin n × Fin 3)
      (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3),
      f₁ ≠ f₂ ∧ T₀.side f₁ k₁ = i ∧ T₀.IsDiagonalExchange T₀' f₁ k₁ f₂ k₂ ∧ IsLiftOf T' T₀' π' :=
  hf.exists_corner_map T₀ π h.1 h.2.1 h.2.2.1 h.2.2.2

/-- A diagonal exchange stays in the universal cover.  Let `T` be the lift of the ideal
triangulation `T₀` of the surface through the corner map `π`, with a lift of the face under
every corner, and let `T'` differ from `T` by the diagonal exchange in the edge `i`.  Then `T'`
is the lift of an ideal triangulation `T₀'` of the surface obtained from `T₀` by the diagonal
exchange at the edge `i`, and the faces of `T₀'` have lifts in the same universal cover which
run into the cusps of the corners of `T'`. -/
theorem exists_isDiagonalExchange_isFaceLift_of_isFlip {T T' : IdealTriangulation G p cusp ι}
    {i : ι} (hf : T.IsFlip T' i) {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (h : IsLiftOf T T₀ π)
    (hL : ∀ v x y : C, IsCorner T.label v x y → ∃ L, IsFaceLift p cusp T₀ π v x y L) :
    ∃ (T₀' : Surface.IdealTriangulation S (Fin n) ι) (π' : C × C × C → Fin n × Fin 3)
      (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3),
      f₁ ≠ f₂ ∧ T₀.side f₁ k₁ = i ∧ T₀.IsDiagonalExchange T₀' f₁ k₁ f₂ k₂ ∧ IsLiftOf T' T₀' π' ∧
      ∀ v x y : C, IsCorner T'.label v x y → ∃ L, IsFaceLift p cusp T₀' π' v x y L := by
  obtain ⟨T₀', π', f₁, f₂, k₁, k₂, hne, hs, hd, c1, c2, c3, c4, c5⟩ :=
    hf.exists_corner_map_lift T₀ π h.1 h.2.1 h.2.2.1 h.2.2.2 hL
  exact ⟨T₀', π', f₁, f₂, k₁, k₂, hne, hs, hd, ⟨c1, c2, c3, c4⟩, c5⟩

/-- The corner numbers are read on the surface.  If `T` is the lift of the ideal triangulation
`T₀` of a space through the corner map `π`, the number of corners of `T` between the edges `i`
and `j`, which counts orbits of the group on the corners of the lifted faces, is the number of
corners `(f, k)` of the faces of `T₀` whose side `k` lies on the edge `i` and whose side `k + 2`
lies on the edge `j`. -/
theorem cornerCount_eq_ncard_of_isLiftOf (T : IdealTriangulation G p cusp ι) {S' : Type*}
    [TopologicalSpace S'] {n : ℕ} {T₀ : Surface.IdealTriangulation S' (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (h : IsLiftOf T T₀ π) (i j : ι) :
    T.cornerCount i j =
      {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i ∧ T₀.side c.1 (c.2 + 2) = j}.ncard :=
  T.cornerCount_eq_ncard_of_corner_map T₀ π h.1 h.2.1 h.2.2.1 h.2.2.2 i j

/-- The adjacency matrix is read on the surface.  If `T` is the lift of the ideal triangulation
`T₀` of a space through the corner map `π`, the adjacency matrix of `T` is the matrix of the
edge form of `T₀` on the basis weights of the edges, for every surface of the last field and
not only for the one glued from the lifted faces. -/
theorem adjacency_eq_edgeForm_of_isLiftOf [DecidableEq ι] (T : IdealTriangulation G p cusp ι)
    {S' : Type*} [TopologicalSpace S'] {n : ℕ} {T₀ : Surface.IdealTriangulation S' (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (h : IsLiftOf T T₀ π) (i j : ι) :
    T.adjacency i j = Surface.edgeForm T₀.side (Pi.single i 1) (Pi.single j 1) :=
  T.adjacency_eq_edgeForm_of_corner_map T₀ π h.1 h.2.1 h.2.2.1 h.2.2.2 i j

/-- **The skew-adjacency matrix.**  The adjacency matrix is the negative of the skew-adjacency
matrix of the triangulation under the lift: around a vertex the first counts the corners
counterclockwise and the second clockwise. -/
theorem adjacency_eq_neg_skewAdjacency [DecidableEq ι] (T : IdealTriangulation G p cusp ι)
    {S' : Type*} [TopologicalSpace S'] {n : ℕ} {T₀ : Surface.IdealTriangulation S' (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (h : IsLiftOf T T₀ π) (i j : ι) :
    T.adjacency i j = -T₀.skewAdjacency i j := by
  rw [T₀.skewAdjacency_eq, LiesOver.skewAdjacency_eq ⟨π, h⟩, neg_neg]

/-- The faces of the surface under an ideal triangulation are counted on the lift.  Let `T` be
the lift of an ideal triangulation `T₀` with `n` faces, through the corner map `π`.  Then the
corners of the lifted faces form `3 * n` orbits of the group, three for each face of `T₀`: the
number of faces is the same for every surface that `T` covers. -/
theorem ncard_corner_orbits_of_isLiftOf (T : IdealTriangulation G p cusp ι) {S' : Type*}
    [TopologicalSpace S'] {n : ℕ} {T₀ : Surface.IdealTriangulation S' (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (h : IsLiftOf T T₀ π) :
    ((fun p : C × C × C => Quotient.mk (MulAction.orbitRel G (C × C × C)) p) ''
      {p | IsCorner T.label p.1 p.2.1 p.2.2}).ncard = 3 * n :=
  ncard_corner_orbits_of_corner_map π h.2.2.1 h.2.2.2

/-- The surface under a triangulation of the triangle has one face: the triangle has three
corners and the group is trivial. -/
theorem eq_one_of_isLiftOf_fin_three {G : Type*} [Group G] [MulAction G (Fin 3)] [Subsingleton G]
    {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : Fin 3 → Filter E}
    (T : IdealTriangulation G p cusp ι) {S' : Type*} [TopologicalSpace S']
    {n : ℕ} {T₀ : Surface.IdealTriangulation S' (Fin n) ι}
    {π : Fin 3 × Fin 3 × Fin 3 → Fin n × Fin 3}
    (h : IsLiftOf T T₀ π) : n = 1 := by
  have hside : ∀ a b : Fin 3, a ≠ b → T.IsEdge s(a, b) := by
    intro a b hab
    by_contra hn
    obtain ⟨u, v, -, hu, hv⟩ := T.exists_isEdge_crosses hab hn
    rw [Fin.sbtw_iff] at hu hv
    exact (by decide : ∀ a b u v : Fin 3, (a < u ∧ u < b ∨ u < b ∧ b < a ∨ b < a ∧ a < u) →
      (b < v ∧ v < a ∨ v < a ∧ a < b ∨ a < b ∧ b < v) → False) a b u v hu hv
  have hset : {p : Fin 3 × Fin 3 × Fin 3 | IsCorner T.label p.1 p.2.1 p.2.2} =
      ↑({(0, 1, 2), (1, 2, 0), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3)) := by
    ext ⟨v, x, y⟩
    have hF := (by decide : ∀ v x y : Fin 3, (v < x ∧ x < y ∨ x < y ∧ y < v ∨ y < v ∧ v < x) ↔
      (v, x, y) ∈ ({(0, 1, 2), (1, 2, 0), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3))) v x y
    rw [← Fin.sbtw_iff] at hF
    constructor
    · exact fun hc => hF.mp hc.1
    · intro hp
      obtain ⟨h1, h2, h3⟩ := (by decide : ∀ v x y : Fin 3,
        (v, x, y) ∈ ({(0, 1, 2), (1, 2, 0), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3)) →
          v ≠ x ∧ x ≠ y ∧ y ≠ v) v x y hp
      exact ⟨hF.mpr hp, hside v x h1, hside x y h2, hside y v h3⟩
  have hinj : Function.Injective
      (fun p : Fin 3 × Fin 3 × Fin 3 => Quotient.mk (MulAction.orbitRel G _) p) := by
    intro p p' hpp
    obtain ⟨g, hg⟩ := Quotient.exact hpp
    have hg' : g • p' = p := hg
    rw [← hg', Subsingleton.elim g 1, one_smul]
  have h3 := ncard_corner_orbits_of_isLiftOf T h
  rw [Set.ncard_image_of_injective _ hinj, hset, Set.ncard_coe_finset] at h3
  have h3' : 3 = 3 * n := h3
  omega

/-! ### The surface glued from a triangulation -/

/-- The structure gives back an ideal triangulation of a surface.  For an ideal triangulation `T`
with finitely many edges, the corners of the lifted faces modulo the group are the corners of `n`
triangles, whose sides are labelled by the edges through `side`; the surface
`Surface.IdealRealization side` glued from these triangles carries the ideal triangulation `T₀`
with this labelling, and the adjacency matrix of `T` is the matrix of the edge form of `side`.
The map `π` sends a corner `(v, x, y)` of the lifted triangulation to the corner of a triangle
that it covers: the side of that corner has the index of `vx` and the side before it that of
`vy`; `π` is invariant under the group, commutes with the passage to the next corner of a face,
reaches every corner, and identifies two corners only when an element of the group maps one to
the other; two corners with different images whose first sides have the same index differ by an
element of the group that exchanges the ends of that side, as the two sides are glued. -/
theorem exists_surface_lift [Finite ι] [DecidableEq ι] (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι)
      (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
      (π : C × C × C → Fin n × Fin 3),
      T₀.side = side ∧
      (∀ i j, T.adjacency i j = Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) ∧
      (∀ i j p, p ∈ T.cornerSet i j →
        side (π p).1 (π p).2 = i ∧ side (π p).1 ((π p).2 + 2) = j) ∧
      (∀ i j p (g : G), p ∈ T.cornerSet i j → π (g • p) = π p) ∧
      (∀ i j v x y, (v, x, y) ∈ T.cornerSet i j →
        π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
      (∀ c, ∃ i j, ∃ p ∈ T.cornerSet i j, π p = c) ∧
      (∀ i j i' j' p p', p ∈ T.cornerSet i j → p' ∈ T.cornerSet i' j' → π p = π p' →
        ∃ g : G, g • p = p') ∧
      ∀ i j j' v x y v' x' y', (v, x, y) ∈ T.cornerSet i j → (v', x', y') ∈ T.cornerSet i j' →
        π (v, x, y) ≠ π (v', x', y') → ∃ g : G, g • v = x' ∧ g • x = v' := by
  have := T.isFareyAction
  exact T.exists_surface_lift

/-! ### Polygons -/

section Polygon

open Polygon

attribute [local instance] Polygon.sbtwDecidable

/-- Every pair of distinct vertices of the triangle is an edge. -/
theorem triangle_isEdge (a b : Fin 3) (h : a ≠ b) : triangle.IsEdge s(a, b) := by
  rw [IsEdge, triangle_label]
  revert a b
  decide

/-- The triangle has a triangulation, for the trivial group: some space has an ideal
triangulation whose Farey set is the set of the three vertices, and whose edges are the three
sides. -/
theorem exists_isEdge_fin_three :
    ∃ (S E : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E)
      (_ : MulAction (⊥ : Subgroup (Equiv.Perm (Fin 3))) E) (_ : SimplyConnectedSpace E)
      (p : E → S) (cusp : Fin 3 → Filter E)
      (T : IdealTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) p cusp (Fin 3)),
      ∀ a b : Fin 3, a ≠ b → T.IsEdge s(a, b) :=
  ⟨_, _, _, _, _, _, _, _, triangle, triangle_isEdge⟩

/-- The triangle has no diagonal exchange: its three edges are boundary arcs. -/
theorem not_triangle_isFlip
    (T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 3)) (i : Fin 3) :
    ¬ triangle.IsFlip T' i := by
  refine not_isFlip_of_forall_not_sbtw (a := i) (b := i + 1) ?_ ?_
  · rw [triangle_label]
    revert i
    decide
  · intro c
    rw [Fin.sbtw_iff]
    revert i c
    decide

/-- The first triangulation of the square contains the diagonal from `0` to `2` and the second
the diagonal from `1` to `3`. -/
theorem square_isEdge_diagonal (d : Bool) :
    ((square d).IsEdge s(0, 2) ↔ d = true) ∧ ((square d).IsEdge s(1, 3) ↔ d = false) := by
  simp only [IsEdge, square_label]
  revert d
  decide

/-- The only diagonal exchange of the square cut by the diagonal from `0` to `2` replaces this
diagonal by the diagonal from `1` to `3`: the four sides are boundary arcs. -/
theorem square_isFlip_iff
    (T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (i : Fin 5) :
    (square true).IsFlip T' i ↔ i = 4 ∧ T' = square false := by
  constructor
  · intro hf
    have hi : i = 4 := by
      by_contra hne
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, i = Fin.castSucc k :=
        (by decide : ∀ i : Fin 5, i ≠ 4 → ∃ k : Fin 4, i = Fin.castSucc k) i hne
      refine not_isFlip_of_forall_not_sbtw (a := k) (b := k + 1) ?_ ?_ hf
      · rw [square_label]
        exact (by decide :
          ∀ k : Fin 4, Polygon.squareLabel true k (k + 1) = some (Fin.castSucc k)) k
      · intro c
        rw [Fin.sbtw_iff]
        exact (by decide : ∀ k c : Fin 4,
          ¬ (k < c ∧ c < k + 1 ∨ c < k + 1 ∧ k + 1 < k ∨ k + 1 < k ∧ k < c)) k c
    subst hi
    exact ⟨rfl, hf.unique square_isFlip⟩
  · rintro ⟨rfl, rfl⟩
    exact square_isFlip

/-- The square `3 0 1 2` is cut by the diagonal from `0` to `2` in the first triangulation of the
square, and the square `0 1 2 3` by the diagonal from `1` to `3` in the second. -/
theorem square_isLiftedSquare_both :
    (square true).IsLiftedSquare 3 0 1 2 ∧ (square false).IsLiftedSquare 0 1 2 3 := by
  simp only [IsLiftedSquare, IsEdge, square_label]
  decide

/-- In both triangulations of the square the diagonal separates the two triangles: it cuts a
square of the surface. -/
theorem square_isQuadrilateral_both :
    (square true).IsQuadrilateral 3 0 1 2 ∧ (square false).IsQuadrilateral 0 1 2 3 := by
  have := (square true).isFareyAction
  constructor
  · refine square_isLiftedSquare_both.1.isQuadrilateral (i := 4) ?_ ?_ ?_ <;>
      (simp only [square_label]; decide)
  · refine square_isLiftedSquare_both.2.isQuadrilateral (i := 4) ?_ ?_ ?_ <;>
      (simp only [square_label]; decide)

/-- The row of the diagonal in the adjacency matrix of the square cut by the diagonal from `0`
to `2`: the diagonal comes before the sides `1` and `3` and after the sides `0` and `2`. -/
theorem square_adjacency_diagonal (j : Fin 5) :
    (square true).adjacency 4 j = if j = 1 ∨ j = 3 then 1 else if j = 0 ∨ j = 2 then -1 else 0 := by
  rw [adjacency, square_cornerCount, square_cornerCount]
  revert j
  decide

/-- The pentagon relation: five successive diagonal exchanges in a pentagon, alternately in the
two diagonals, lead back to the first triangulation with the indices of the two diagonals
exchanged. -/
theorem pentagon_relation (v : Fin 5) :
    ∃ T₁ T₂ T₃ T₄ :
        ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7),
      (pentagon v true).IsFlip T₁ 5 ∧ T₁.IsFlip T₂ 6 ∧ T₂.IsFlip T₃ 5 ∧ T₃.IsFlip T₄ 6 ∧
        T₄.IsFlip ((pentagon v true).reindex (Equiv.swap 5 6)) 5 := by
  refine ⟨pentagon (v + 3) false, pentagon (v + 3 + 3) true, pentagon (v + 3 + 3 + 3) false,
    pentagon (v + 3 + 3 + 3 + 3) true, pentagon_isFlip v true, pentagon_isFlip (v + 3) false,
    pentagon_isFlip (v + 3 + 3) true, pentagon_isFlip (v + 3 + 3 + 3) false, ?_⟩
  have h := pentagon_isFlip (v + 3 + 3 + 3 + 3) true
  have hv : v + 3 + 3 + 3 + 3 + 3 = v := (by decide : ∀ v : Fin 5, v + 3 + 3 + 3 + 3 + 3 = v) v
  rw [hv] at h
  rw [pentagon_reindex_swap]
  exact h

/-- A diagonal exchange in a square with two inner sides.  In the hexagon cut by the three
diagonals from the vertex `0`, the middle diagonal, from `0` to `3`, cuts the square `4 0 2 3`,
whose sides `4 0` and `0 2` are the two other diagonals; its exchange replaces it by the diagonal
from `2` to `4` and changes the sign of its adjacency numbers with the two other diagonals. -/
theorem hexagon_isFlip_middle :
    (hexagon true).IsFlip (hexagon false) 7 ∧ (hexagon true).IsLiftedSquare 4 0 2 3 ∧
      (hexagon true).label s(0, 3) = some 7 ∧ (hexagon false).label s(2, 4) = some 7 ∧
      (hexagon true).label s(4, 0) = some 8 ∧ (hexagon true).label s(0, 2) = some 6 ∧
      (hexagon true).adjacency 6 7 = 1 ∧ (hexagon true).adjacency 8 7 = -1 ∧
      (hexagon false).adjacency 6 7 = -1 ∧ (hexagon false).adjacency 8 7 = 1 := by
  refine ⟨hexagon_isFlip, ?_, ?_, ?_, ?_, ?_, hexagon_adjacency_six_seven,
    hexagon_adjacency_eight_seven, ?_, ?_⟩
  · simp only [IsLiftedSquare, IsEdge, hexagon_label]
    decide
  · rw [hexagon_label]
    decide
  · rw [hexagon_label]
    decide
  · rw [hexagon_label]
    decide
  · rw [hexagon_label]
    decide
  · rw [adjacency_of_isFlip hexagon_isFlip, hexagon_adjacency_six_seven]
  · rw [adjacency_of_isFlip hexagon_isFlip, hexagon_adjacency_eight_seven]
    rfl

/-- The three diagonals from the vertex `0` of the hexagon form a quiver of type `A₃`: the
adjacency numbers of the diagonals `6` and `7` and of the diagonals `7` and `8` are `1`, and
the diagonals `6` and `8` bound no common corner. -/
theorem hexagon_adjacency_diagonals :
    (hexagon true).adjacency 6 7 = 1 ∧ (hexagon true).adjacency 7 8 = 1 ∧
      (hexagon true).adjacency 6 8 = 0 := by
  refine ⟨hexagon_adjacency_six_seven, ?_, ?_⟩
  · rw [adjacency, cornerCount_eq_card, cornerCount_eq_card]
    decide
  · rw [adjacency, cornerCount_eq_card, cornerCount_eq_card]
    decide

/-- There is no triangulation with fewer than three cusps. -/
theorem isEmpty_fin_two {G : Type*} [Group G] [MulAction G (Fin 2)] {ι : Type*} {E : Type*}
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] (p : E → S)
    (cusp : Fin 2 → Filter E) : IsEmpty (IdealTriangulation G p cusp ι) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨a, b, c, hab, hbc, hac⟩ := T.exists_three
  revert a b c
  decide

/-- Every polygon has an ideal triangulation for the trivial group, the fan from one vertex: in
the polygon with `m + 3` vertices it has `2 m + 3` edges, the pairs containing the vertex `0`
and the sides.  Three consecutive vertices `a`, `b`, `c` other than `0` span with `0` a square
cut by the diagonal from `b` to `0`, which can be exchanged for the diagonal from `a` to `c`;
the new triangulation is a triangulation of the same space. -/
theorem exists_idealTriangulation_fan (m : ℕ) :
    ∃ (S E : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E)
      (_ : MulAction (⊥ : Subgroup (Equiv.Perm (Fin (m + 3)))) E) (_ : SimplyConnectedSpace E)
      (p : E → S) (cusp : Fin (m + 3) → Filter E)
      (T : IdealTriangulation (⊥ : Subgroup (Equiv.Perm (Fin (m + 3)))) p cusp
        (Fin (2 * m + 3))),
      (∀ a b : Fin (m + 3), T.IsEdge s(a, b) ↔
        a ≠ b ∧ (a = 0 ∨ b = 0 ∨ b.val = a.val + 1 ∨ a.val = b.val + 1)) ∧
      ∀ a b c : Fin (m + 3), 0 < a.val → b.val = a.val + 1 → c.val = b.val + 1 →
        T.IsLiftedSquare a b c 0 ∧
          ∃ (i : Fin (2 * m + 3))
            (T' : IdealTriangulation (⊥ : Subgroup (Equiv.Perm (Fin (m + 3)))) p cusp
              (Fin (2 * m + 3))),
            T.label s(b, 0) = some i ∧ T.IsFlip T' i ∧ T'.label s(a, c) = some i :=
  ⟨_, _, _, _, _, _, _, _, fan m, fan_isEdge_iff m, fun _ _ _ ha hb hc =>
    ⟨fan_isLiftedSquare m ha hb hc, fan_exists_isFlip m ha hb hc⟩⟩

/-- The middle diagonal of the hexagon cuts a square of the surface. -/
theorem hexagon_isQuadrilateral_middle : (hexagon true).IsQuadrilateral 4 0 2 3 :=
  have := (hexagon true).isFareyAction
  hexagon_isFlip_middle.1.isQuadrilateral hexagon_isFlip_middle.2.1 hexagon_isFlip_middle.2.2.1

end Polygon

/-! ### The sphere with three punctures -/

section ThricePuncturedSphere

open Modular

/-- The Farey triangulation, an ideal triangulation of the sphere with three punctures: the cusps
are the rational numbers and the point at infinity, the group is the fundamental group of the
surface, and two cusps are joined by an edge exactly when their primitive homogeneous coordinates
have determinant `1` or `-1`. -/
theorem thricePuncturedSphere_isEdge_iff (x y : Cusp) :
    thricePuncturedSphere.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1 :=
  sphereLabel_isSome

/-- The three edges of the sphere with three punctures (as many as three times the opposite of
its Euler characteristic) lift to the classes of the pairs `0 1`, `∞ 1` and `∞ 0`. -/
theorem thricePuncturedSphere_label_values :
    thricePuncturedSphere.label s(ofRat 0, ofRat 1) = some 0 ∧
      thricePuncturedSphere.label s(infty, ofRat 1) = some 1 ∧
      thricePuncturedSphere.label s(infty, ofRat 0) = some 2 :=
  ⟨sphereLabel_zero_one, sphereLabel_infty_one, sphereLabel_infty_zero⟩

/-- The cusps `∞` and `1/2` are not joined by an edge of the Farey triangulation. -/
theorem thricePuncturedSphere_label_infty_half :
    thricePuncturedSphere.label s(infty, ofRat (1 / 2)) = none :=
  sphereLabel_infty_half

/-- A deck transformation other than the identity, the translation by `2`, maps every lift of an
edge of the Farey triangulation to a lift of the same edge. -/
theorem thricePuncturedSphere_label_translation (x y : Cusp) :
    thricePuncturedSphere.label s(translation • x, translation • y) =
      thricePuncturedSphere.label s(x, y) :=
  sphereLabel_smul ⟨translation, translation_mem⟩ x y

/-- The translation by `1`, which is not a deck transformation, maps the lift `∞ 0` of the edge
of index `2` to the lift `∞ 1` of the edge of index `1`: the two ends of the first lie over two
punctures, and the ends of the second over one of them and the third puncture. -/
theorem thricePuncturedSphere_label_ne :
    thricePuncturedSphere.label s(infty, ofRat (0 + 1)) ≠
      thricePuncturedSphere.label s(infty, ofRat 0) := by
  rw [zero_add, thricePuncturedSphere_label, thricePuncturedSphere_label, sphereLabel_infty_one,
    sphereLabel_infty_zero]
  decide

/-- The sphere with three punctures has three punctures and three edges: the cusps form three
orbits, and the surface has an ideal triangulation with three edges. -/
theorem card_orbits_thricePuncturedSphere :
    Nat.card (MulAction.orbitRel.Quotient sanov Cusp) = 3 ∧
      ∃ (S E : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E) (_ : MulAction sanov E)
        (_ : SimplyConnectedSpace E) (p : E → S) (cusp : Cusp → Filter E),
        Nonempty (IdealTriangulation sanov p cusp (Fin 3)) :=
  ⟨card_orbits, _, _, _, _, _, _, _, _, ⟨thricePuncturedSphere⟩⟩

/-- The two faces of the sphere with three punctures have the same three sides, in opposite
orders: two different edges bound one corner in each order, and no corner has twice the same
edge. -/
theorem thricePuncturedSphere_cornerCount (i j : Fin 3) :
    thricePuncturedSphere.cornerCount i j = if i = j then 0 else 1 :=
  cornerCount_thricePuncturedSphere i j

/-- The adjacency matrix of the Farey triangulation of the sphere with three punctures
vanishes. -/
theorem thricePuncturedSphere_adjacency (i j : Fin 3) :
    thricePuncturedSphere.adjacency i j = 0 :=
  adjacency_thricePuncturedSphere i j

/-- The two faces of the Farey triangulation along the lift `0 1` form the square with vertices
`∞`, `0`, `1/2`, `1`. -/
theorem thricePuncturedSphere_isLiftedSquare :
    thricePuncturedSphere.IsLiftedSquare infty (ofRat 0) (ofRat (1 / 2)) (ofRat 1) :=
  isLiftedSquare_thricePuncturedSphere

/-- On the sphere with three punctures the two faces along the lift `0 1` lie over the two
different faces of the surface. -/
theorem thricePuncturedSphere_isQuadrilateral :
    thricePuncturedSphere.IsQuadrilateral infty (ofRat 0) (ofRat (1 / 2)) (ofRat 1) := by
  have := thricePuncturedSphere.isFareyAction
  refine isLiftedSquare_thricePuncturedSphere.isQuadrilateral sphereLabel_zero_one ?_ ?_
  · rw [thricePuncturedSphere_label, sphereLabel_infty_zero]; decide
  · rw [thricePuncturedSphere_label, sphereLabel_symm, sphereLabel_infty_one]; decide

/-- Case 5 of the list of Bonahon and Liu.  On the sphere with three punctures, the square around
the lift `0 1` of the edge of index `0` has two lifts of the edge of index `2` as its first and
second sides and two lifts of the edge of index `1` as its third and fourth sides. -/
theorem thricePuncturedSphere_label_square :
    thricePuncturedSphere.label s(ofRat 0, ofRat 1) = some 0 ∧
      thricePuncturedSphere.label s(infty, ofRat 0) = some 2 ∧
      thricePuncturedSphere.label s(ofRat 0, ofRat (1 / 2)) = some 2 ∧
      thricePuncturedSphere.label s(ofRat (1 / 2), ofRat 1) = some 1 ∧
      thricePuncturedSphere.label s(ofRat 1, infty) = some 1 :=
  ⟨sphereLabel_zero_one, sphereLabel_infty_zero, sphereLabel_zero_half, sphereLabel_half_one,
    (sphereLabel_symm _ _).trans sphereLabel_infty_one⟩

/-- The diagonal exchange of the Farey triangulation in the edge of index `0`: the new edge
lifts to the other diagonal `∞ 1/2` of the square, and its two ends lie over the same puncture,
so that it is a loop on the surface. -/
theorem thricePuncturedSphere_exists_isFlip :
    ∃ T' : ModelTriangulation sanov Cusp (Fin 3),
      thricePuncturedSphere.IsFlip T' 0 ∧
        T'.label s(infty, ofRat (1 / 2)) = some 0 ∧ ∃ g : sanov, g • infty = ofRat (1 / 2) := by
  obtain ⟨T', h1, h2⟩ := exists_isFlip_thricePuncturedSphere
  refine ⟨T', h1, h2, (exists_smul_eq_iff _ _).mpr ?_⟩
  rw [vec_half, vec_infty]
  decide

/-- Case 5' of the list of Bonahon and Liu, the inverse of Case 5.  After the diagonal exchange
of the sphere with three punctures in the edge of index `0`, the square around the new edge, from
`∞` to `1/2`, has the vertices `0`, `1/2`, `1`, `∞`: its first and fourth sides are lifts of the
edge of index `2` and its second and third sides are lifts of the edge of index `1`. -/
theorem thricePuncturedSphere_isLiftedSquare_of_isFlip
    {T' : ModelTriangulation sanov Cusp (Fin 3)}
    (hf : thricePuncturedSphere.IsFlip T' 0) :
    T'.IsLiftedSquare (ofRat 0) (ofRat (1 / 2)) (ofRat 1) infty ∧
      T'.label s(ofRat (1 / 2), infty) = some 0 ∧
      T'.label s(ofRat 0, ofRat (1 / 2)) = some 2 ∧
      T'.label s(ofRat (1 / 2), ofRat 1) = some 1 ∧
      T'.label s(ofRat 1, infty) = some 1 ∧
      T'.label s(infty, ofRat 0) = some 2 := by
  have hq := isLiftedSquare_thricePuncturedSphere
  have key : ∀ {x y : Cusp} {i : Fin 3}, sphereLabel x y = some i → i ≠ 0 →
      T'.label s(x, y) = some i := by
    intro x y i h hi
    have h' : thricePuncturedSphere.label s(x, y) = some i := h
    rw [hf.label_eq_of_label_ne (thricePuncturedSphere.isEdge_of_label_eq_some h')
      (by rw [h']; exact fun e => hi (Option.some.inj e)), h']
  refine ⟨hf.isLiftedSquare hq sphereLabel_zero_one, ?_, key sphereLabel_zero_half (by decide),
    key sphereLabel_half_one (by decide),
    key ((sphereLabel_symm _ _).trans sphereLabel_infty_one) (by decide),
    key sphereLabel_infty_zero (by decide)⟩
  rw [Sym2.eq_swap]
  exact hf.label_diagonal hq sphereLabel_zero_one

/-- In the fundamental group of the sphere with three punctures, the translation by `2`, the loop
around a puncture, is not the identity and fixes the cusp at infinity: a deck transformation other
than the identity may fix one cusp. -/
theorem thricePuncturedSphere_translation :
    translation ∈ sanov ∧ translation ≠ 1 ∧ translation • infty = infty ∧
      ∀ r : ℚ, translation • ofRat r = ofRat (r + 2) := by
  refine ⟨translation_mem, ?_, translation_smul_infty, translation_smul_ofRat⟩
  intro h
  have h1 := translation_smul_ofRat 0
  rw [h, one_smul] at h1
  have h2 := ofRat_injective h1
  norm_num at h2

/-- The whole modular group is not the group of deck transformations of a triangulated surface:
the rotation of order four is an element of finite order other than the identity.  The quotient
of the upper half plane is the modular orbifold, with two cone points. -/
theorem isEmpty_modularGroup {E : Type*} [TopologicalSpace E]
    [MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) E] [SimplyConnectedSpace E] (p : E → S)
    (cusp : Cusp → Filter E) (ι : Type*) :
    IsEmpty (IdealTriangulation (Matrix.SpecialLinearGroup (Fin 2) ℤ) p cusp ι) :=
  ⟨fun T => rotation_ne_one (T.eq_one_of_pow_eq_one _ 4 (by decide) rotation_pow_four)⟩

/-- The principal congruence subgroup of level `2` contains the opposite of the identity, of
order two, which fixes every cusp: no ideal triangulation is invariant under it as a group of
deck transformations.  The fundamental group of the sphere with three punctures is a subgroup of
index two in it. -/
theorem isEmpty_level_two {E : Type*} [TopologicalSpace E]
    [MulAction (CongruenceSubgroup.Gamma 2) E] [SimplyConnectedSpace E] (p : E → S)
    (cusp : Cusp → Filter E) (ι : Type*) :
    IsEmpty (IdealTriangulation (CongruenceSubgroup.Gamma 2) p cusp ι) := by
  refine ⟨fun T => ?_⟩
  have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp
  have h1 := T.eq_one_of_pow_eq_one ⟨-1, hmem⟩ 2 (by norm_num) (by
    apply Subtype.ext
    simp)
  have h2 := congrArg (fun g : CongruenceSubgroup.Gamma 2 =>
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 0) h1
  simp at h2

/-- A subgroup `Γ` of the modular group is the fundamental group of a surface triangulated by
the Farey triangulation, whose lifted edges are the pairs of cusps with primitive homogeneous
coordinates of determinant `1` or `-1`, exactly when it has no element of finite order other
than the identity. -/
theorem exists_forall_isEdge_iff_abs_det (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    [Γ.FiniteIndex] :
    (∃ (S E : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E) (_ : MulAction Γ E)
        (_ : SimplyConnectedSpace E) (p : E → S) (cusp : Cusp → Filter E)
        (T : IdealTriangulation Γ p cusp (Edge Γ)),
        ∀ x y : Cusp, T.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1) ↔
      ∀ (g : Γ) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1 := by
  constructor
  · rintro ⟨S, E, _, _, _, _, p, cusp, T, -⟩
    exact T.eq_one_of_pow_eq_one
  · intro h
    have := (isFareyAction_iff Γ).mpr h
    exact ⟨_, _, _, _, _, _, _, _, fareyTriangulation Γ, isEdge_fareyTriangulation Γ⟩

/-- The edges of the modular curve of level `N + 3` are the orbits of the edges of the Farey
triangulation: two lifted edges have the same index exactly when an element of the group maps
one to the other. -/
theorem fareyTriangulation_Gamma_label_eq_iff (N : ℕ) {x y a b : Cusp}
    (h : (fareyTriangulation (CongruenceSubgroup.Gamma (N + 3))).IsEdge s(a, b)) :
    (fareyTriangulation (CongruenceSubgroup.Gamma (N + 3))).label s(x, y) =
        (fareyTriangulation (CongruenceSubgroup.Gamma (N + 3))).label s(a, b) ↔
      ∃ g : CongruenceSubgroup.Gamma (N + 3), s(g • x, g • y) = s(a, b) :=
  fareyTriangulation_label_eq_iff _ ((isEdge_fareyTriangulation _ a b).mp h)

/-- The modular curves of level at least `3` (the sphere with four punctures for the level `3`,
a surface of genus `3` with `24` punctures for the level `7`) are triangulated by the Farey
triangulation, and the sphere with three punctures has the same lifted edges. -/
theorem fareyTriangulation_Gamma_isEdge_iff (N : ℕ) (x y : Cusp) :
    (fareyTriangulation (CongruenceSubgroup.Gamma (N + 3))).IsEdge s(x, y) ↔
      thricePuncturedSphere.IsEdge s(x, y) := by
  rw [isEdge_fareyTriangulation]
  exact sphereLabel_isSome.symm

/-- The Farey triangulation of the upper half plane itself, with the trivial group, is not an
ideal triangulation: its edges are not the lifts of finitely many edges of a surface. -/
theorem isEmpty_idealTriangulation_bot {E : Type*} [TopologicalSpace E]
    [MulAction (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) E] [SimplyConnectedSpace E]
    (p : E → S) (cusp : Cusp → Filter E) :
    IsEmpty (IdealTriangulation (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) p cusp
      (Edge ⊥)) :=
  ⟨fun T => by
    have h1 := T.finite_index
    have h2 := infinite_edge_bot
    exact not_finite (Edge (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)))⟩

end ThricePuncturedSphere

/-! ### The glued triangle and the glued square: markings given in advance -/

section Glued

open Surface Surface.IdealRealization FiniteMarking Modular

/-- The triangle: some marking with three cusps and the group with one element carries an ideal
triangulation with three edges. -/
theorem exists_marking_fin_three :
    ∃ (S E : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E) (_ : MulAction Unit E)
      (_ : SimplyConnectedSpace E) (_ : MulAction Unit (Fin 3)) (p : E → S)
      (cusp : Fin 3 → Filter E), Nonempty (IdealTriangulation Unit p cusp (Fin 3)) :=
  ⟨_, _, _, _, _, _, _, id, _, ⟨gluedTriangle⟩⟩

/-- A marking given in advance: the space glued from one ideal triangle, which is its own
universal cover for the group with one element, with the neighbourhoods of its three ideal
vertices as cusps, carries an ideal triangulation with three edges. -/
theorem nonempty_triangle :
    Nonempty (IdealTriangulation Unit
      (id : IdealRealization triangleSide → IdealRealization triangleSide)
      isVertexLabelling_triangle.cusp (Fin 3)) :=
  ⟨gluedTriangle⟩

/-- The space glued from two ideal triangles along one side, the square, which is its own
universal cover for the group with one element, with the neighbourhoods of its four ideal
vertices as cusps, carries an ideal triangulation with five edges. -/
theorem nonempty_square :
    Nonempty (IdealTriangulation Unit
      (id : IdealRealization squareSide → IdealRealization squareSide)
      isVertexLabelling_square.cusp (Fin 5)) :=
  ⟨gluedSquare⟩

/-- The pairs of distinct cusps of the glued triangle are its three sides: the side with the
ends `a` and `b` has the index `a + b`. -/
theorem gluedTriangle_label_eq (a b : Fin 3) (h : a ≠ b) :
    gluedTriangle.label s(a, b) = some (a + b) := by
  rw [gluedTriangle_label]
  revert a b
  decide

/-- The face of the glued triangle runs into the cusp `k` at its vertex `k`: the points of the
triangle whose barycentric coordinate `k` is close to `1` are close to the cusp `k`. -/
theorem tendsto_mk_gluedTriangle (k : Fin 3) :
    Tendsto (IdealRealization.mk triangleSide 0) (vertexFilter k)
      (isVertexLabelling_triangle.cusp k) :=
  isVertexLabelling_triangle.tendsto_mk_cusp rfl

/-- The surface of the model marking of the triangle is the glued triangle. -/
theorem nonempty_homeomorph_modelSurface_gluedTriangle :
    Nonempty (ModelSurface Unit (Fin 3) (Fin 3) ≃ₜ IdealRealization triangleSide) :=
  nonempty_homeomorph_modelSurface gluedTriangle

/-- The diagonal of the glued square joins the cusps `0` and `2`, and the cusps `1` and `3` are
not joined. -/
theorem gluedSquare_isEdge_diagonal :
    gluedSquare.IsEdge s(0, 2) ∧ ¬ gluedSquare.IsEdge s(1, 3) := by
  rw [IsEdge, IsEdge, gluedSquare_label]
  decide

/-- The diagonal exchange of the glued square stays in its universal cover: there is an ideal
triangulation of the glued square, recorded in the same marking, which differs from the given
one by the diagonal exchange in the diagonal, and in which the cusps `1` and `3` are joined. -/
theorem gluedSquare_exists_isFlip :
    ∃ T' : IdealTriangulation Unit
        (id : IdealRealization squareSide → IdealRealization squareSide)
        isVertexLabelling_square.cusp (Fin 5),
      gluedSquare.IsFlip T' 4 ∧ T'.label s(3, 1) = some 4 := by
  have := gluedSquare.isFareyAction
  have hq : gluedSquare.IsLiftedSquare 3 0 1 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (rw [Fin.sbtw_iff]; decide)
      | (show (squareLabel _).isSome = true; decide)
  exact hq.exists_isFlip (by show squareLabel s(0, 2) = some 4; decide)
    (by show squareLabel _ ≠ some 4; decide) (by show squareLabel _ ≠ some 4; decide)
    (by show squareLabel _ ≠ some 4; decide) (by show squareLabel _ ≠ some 4; decide)

/-- With the trivial group the universal cover is the surface: the covering map is a
homeomorphism. -/
theorem isHomeomorph_of_subsingleton [Subsingleton G] (T : IdealTriangulation G p cusp ι) :
    IsHomeomorph p := by
  refine ⟨T.isQuotientCoveringMap.continuous,
    T.isQuotientCoveringMap.isOpenQuotientMap.isOpenMap, fun e e' h => ?_,
    T.isQuotientCoveringMap.surjective⟩
  obtain ⟨g, rfl⟩ := T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp h
  rw [Subsingleton.elim g 1]
  exact one_smul G e'

/-- The surface decides the group.  The ideal triangle `Surface.idealTriangle` is simply
connected, so in every ideal triangulation of this surface the group is trivial, whatever the
universal cover and the Farey set. -/
theorem subsingleton_of_idealTriangle {p : E → Surface.idealTriangle}
    (T : IdealTriangulation G p cusp ι) : Subsingleton G :=
  subsingleton_of_simplyConnectedSpace T

/-- The ideal triangle is not the sphere with three punctures: the Farey set of the sphere with
three punctures, with its group, is not the Farey set of any ideal triangulation of the surface
`Surface.idealTriangle`. -/
theorem isEmpty_idealTriangle_sanov {E : Type*} [TopologicalSpace E] [MulAction sanov E]
    [SimplyConnectedSpace E] (p : E → Surface.idealTriangle) (cusp : Cusp → Filter E)
    {ι : Type*} : IsEmpty (IdealTriangulation sanov p cusp ι) := by
  refine ⟨fun T => ?_⟩
  have := subsingleton_of_idealTriangle T
  have hfin := finite_of_subsingleton T
  exact (Infinite.of_injective ofRat ofRat_injective).not_finite hfin

end Glued

/-! ### The torus with one puncture -/

section PuncturedTorus

open Modular

/-- The Farey triangulation is also an ideal triangulation of the torus with one puncture, for
the subgroup `torusGroup` of the modular group: the lifted edges are the same pairs of cusps as
for the sphere with three punctures. -/
theorem puncturedTorus_isEdge_iff (x y : Cusp) :
    puncturedTorus.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1 :=
  isEdge_puncturedTorus x y

/-- The torus with one puncture has one puncture and three edges: the cusps form one orbit, and
the surface has an ideal triangulation with three edges. -/
theorem card_orbits_puncturedTorus :
    Nat.card (MulAction.orbitRel.Quotient torusGroup Cusp) = 1 ∧
      ∃ (S E : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E)
        (_ : MulAction torusGroup E) (_ : SimplyConnectedSpace E) (p : E → S)
        (cusp : Cusp → Filter E), Nonempty (IdealTriangulation torusGroup p cusp (Fin 3)) := by
  have h := (MulAction.pretransitive_iff_subsingleton_quotient torusGroup Cusp).mp inferInstance
  have : Nonempty (MulAction.orbitRel.Quotient torusGroup Cusp) := ⟨Quotient.mk'' infty⟩
  exact ⟨Nat.card_unique, _, _, _, _, _, _, _, _, ⟨puncturedTorus⟩⟩

/-- The three edges of the torus with one puncture (as many as three times the opposite of its
Euler characteristic) lift to the classes of the pairs `∞ 0`, `0 1` and `∞ 1`. -/
theorem puncturedTorus_label_values :
    puncturedTorus.label s(infty, ofRat 0) = some 0 ∧
      puncturedTorus.label s(ofRat 0, ofRat 1) = some 1 ∧
      puncturedTorus.label s(infty, ofRat 1) = some 2 :=
  ⟨torusLabel_infty_zero, torusLabel_zero_one, torusLabel_infty_one⟩

/-- The sides of a face of the torus with one puncture are lifts of its three edges: two sides of
a face of the Farey triangulation never have the same index. -/
theorem puncturedTorus_label_ne {a b c : Cusp} (hab : puncturedTorus.IsEdge s(a, b))
    (hbc : puncturedTorus.IsEdge s(b, c)) (hca : puncturedTorus.IsEdge s(c, a)) :
    puncturedTorus.label s(a, b) ≠ puncturedTorus.label s(b, c) :=
  torusLabel_ne ((isEdge_puncturedTorus a b).mp hab) ((isEdge_puncturedTorus b c).mp hbc)
    ((isEdge_puncturedTorus c a).mp hca)

/-- Case 4 of the list of Bonahon and Liu.  On the torus with one puncture, the square around
the lift `0 1` of the edge of index `1` has the vertices `∞`, `0`, `1/2`, `1`; its first and
third sides are lifts of the edge of index `0`, its second and fourth sides are lifts of the
edge of index `2`, and the adjacency number of the diagonal with the first side is `2`. -/
theorem puncturedTorus_isLiftedSquare :
    puncturedTorus.IsLiftedSquare infty (ofRat 0) (ofRat (1 / 2)) (ofRat 1) ∧
      puncturedTorus.label s(ofRat 0, ofRat 1) = some 1 ∧
      puncturedTorus.label s(infty, ofRat 0) = some 0 ∧
      puncturedTorus.label s(ofRat 0, ofRat (1 / 2)) = some 2 ∧
      puncturedTorus.label s(ofRat (1 / 2), ofRat 1) = some 0 ∧
      puncturedTorus.label s(ofRat 1, infty) = some 2 ∧
      puncturedTorus.adjacency 1 0 = 2 :=
  ⟨isLiftedSquare_puncturedTorus_one, torusLabel_zero_one, torusLabel_infty_zero,
    torusLabel_zero_half, torusLabel_half_one, (torusLabel_symm _ _).trans torusLabel_infty_one,
    adjacency_puncturedTorus 1 0⟩

/-- On the torus with one puncture, whose four sides of a square are lifts of only two edges, the
two faces along the lift `0 1` still lie over two different faces of the surface. -/
theorem puncturedTorus_isQuadrilateral :
    puncturedTorus.IsQuadrilateral infty (ofRat 0) (ofRat (1 / 2)) (ofRat 1) := by
  have := puncturedTorus.isFareyAction
  obtain ⟨hq, hi, h1, -, -, h4, -⟩ := puncturedTorus_isLiftedSquare
  refine hq.isQuadrilateral hi ?_ ?_
  · rw [h1]; decide
  · rw [h4]; decide

/-- The two faces of the torus with one puncture have their sides `0`, `1`, `2` in the same
order counterclockwise: the edge `i` comes before the edge `j` in two corners when `i` follows
`j` in the cyclic order of the indices, and in no corner otherwise. -/
theorem puncturedTorus_cornerCount (i j : Fin 3) :
    puncturedTorus.cornerCount i j = if i = j + 1 then 2 else 0 :=
  cornerCount_puncturedTorus i j

/-- The adjacency matrix of the torus with one puncture: its entries off the diagonal are `2`
and `-2`. -/
theorem puncturedTorus_adjacency :
    Matrix.of puncturedTorus.adjacency = !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  ext i j
  rw [Matrix.of_apply, adjacency_puncturedTorus]
  fin_cases i <;> fin_cases j <;> rfl

/-- The block diagonal form of Bonahon and Liu for the adjacency form of the torus with one
puncture, of genus `1`: in the basis `e₀`, `e₁`, `e₀ + e₁ + e₂` of the lattice of the edges, its
matrix consists of one block with the entries `-2` and `2`, for the genus, and one zero, for the
puncture. -/
theorem puncturedTorus_adjacency_blocks :
    (!![1, 0, 0; 0, 1, 0; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 ∧
      !![1, 0, 0; 0, 1, 0; 1, 1, 1] * Matrix.of puncturedTorus.adjacency *
        (!![1, 0, 0; 0, 1, 0; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).transpose =
          !![0, -2, 0; 2, 0, 0; 0, 0, 0] := by
  rw [puncturedTorus_adjacency]
  constructor
  · decide
  · decide

/-- Every edge of the torus with one puncture can be exchanged.  The exchange in the edge of
index `1` replaces its lift `0 1` by the other diagonal `∞ 1/2` of the square, and any diagonal
exchange changes the sign of the adjacency matrix. -/
theorem puncturedTorus_exists_isFlip :
    (∀ i : Fin 3, ∃ T' : ModelTriangulation torusGroup
        Cusp (Fin 3), puncturedTorus.IsFlip T' i) ∧
      (∃ T' : ModelTriangulation torusGroup Cusp (Fin 3),
        puncturedTorus.IsFlip T' 1 ∧ T'.label s(infty, ofRat (1 / 2)) = some 1) ∧
      ∀ (T' : ModelTriangulation torusGroup Cusp (Fin 3))
        (k : Fin 3),
        puncturedTorus.IsFlip T' k → ∀ i j, T'.adjacency i j = -puncturedTorus.adjacency i j := by
  refine ⟨?_, exists_isFlip_puncturedTorus, ?_⟩
  · intro i
    have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases key i with rfl | rfl | rfl
    · obtain ⟨T', hf, -⟩ := isLiftedSquare_puncturedTorus_zero.exists_isFlip
        ((torusLabel_symm _ _).trans torusLabel_infty_zero)
        (by rw [puncturedTorus_label, torusLabel_neg_one_zero]; decide)
        (by rw [puncturedTorus_label, torusLabel_zero_one]; decide)
        (by rw [puncturedTorus_label, torusLabel_symm, torusLabel_infty_one]; decide)
        (by rw [puncturedTorus_label, torusLabel_infty_neg_one]; decide)
      exact ⟨T', hf⟩
    · obtain ⟨T', hf, -⟩ := exists_isFlip_puncturedTorus
      exact ⟨T', hf⟩
    · obtain ⟨T', hf, -⟩ := isLiftedSquare_puncturedTorus_two.exists_isFlip
        ((torusLabel_symm _ _).trans torusLabel_infty_one)
        (by rw [puncturedTorus_label, torusLabel_zero_one]; decide)
        (by rw [puncturedTorus_label, torusLabel_one_two]; decide)
        (by rw [puncturedTorus_label, torusLabel_symm, torusLabel_infty_two]; decide)
        (by rw [puncturedTorus_label, torusLabel_infty_zero]; decide)
      exact ⟨T', hf⟩
  · intro T' k hf i j
    by_cases hj : j = k
    · subst hj
      exact adjacency_of_isFlip hf i
    · by_cases hi : i = k
      · subst hi
        have e := adjacency_of_isFlip hf j
        unfold adjacency at e ⊢
        linarith
      · rw [adjacency_of_isFlip_of_ne hf hi hj, cornerCount_puncturedTorus,
          cornerCount_puncturedTorus, adjacency_puncturedTorus, adjacency_puncturedTorus,
          adjacency_puncturedTorus]
        clear hf
        revert i j k
        decide

end PuncturedTorus

/-! ### The annulus and the disc with one puncture -/

section Annulus

open Annulus Annulus.Cusp

/-- Case 2 of the list of Bonahon and Liu.  On the annulus with one marked point on each
boundary circle, cut by the arcs of winding numbers `k`, of index `2`, and `k + 1`, of index
`3`, the square around a lift of the arc `3` has two lifts of the arc `2` as its first and third
sides and lifts of the two boundary circles, of indices `0` and `1`, as its second and fourth
sides; the adjacency number of the arc `3` with the arc `2` is `2`. -/
theorem annulus_isLiftedSquare (k : ℤ) :
    (tri k true).IsLiftedSquare (top k) (bot 0) (bot 1) (top (k + 1)) ∧
      (tri k true).label s(bot 0, top (k + 1)) = some 3 ∧
      (tri k true).label s(top k, bot 0) = some 2 ∧
      (tri k true).label s(bot 0, bot 1) = some 0 ∧
      (tri k true).label s(bot 1, top (k + 1)) = some 2 ∧
      (tri k true).label s(top (k + 1), top k) = some 1 ∧
      (tri k true).adjacency 3 2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, adjacency_spokes k true⟩
  · simp [IsLiftedSquare, IsEdge, tri_label, Annulus.sbtw_iff, bot_lt_bot, bot_lt_top, top_lt_bot,
      top_lt_top, label_bot_bot, label_top_top, label_bot_top, label_top_bot, rim_isSome,
      spoke_isSome]
  · simp [tri_label, label_bot_top, spoke_eq_some]
  · simp [tri_label, label_top_bot, spoke_eq_some]
  · simp [tri_label, label_bot_bot, rim_eq_some]
  · simp [tri_label, label_bot_top, spoke_eq_some]
  · simp [tri_label, label_top_top, rim_eq_some]

/-- Case 2' of the list of Bonahon and Liu, the inverse of Case 2.  On the annulus cut by the
arcs of winding numbers `k`, of index `2`, and `k + 1`, of index `3`, the square around a lift of
the arc `2` has two lifts of the arc `3` as its second and fourth sides and lifts of the two
boundary circles, of indices `0` and `1`, as its first and third sides; the adjacency number of
the arc `2` with the first side is `1`. -/
theorem annulus_isLiftedSquare_two (k : ℤ) :
    (tri k true).IsLiftedSquare (bot (-1)) (bot 0) (top (k + 1)) (top k) ∧
      (tri k true).label s(bot 0, top k) = some 2 ∧
      (tri k true).label s(bot (-1), bot 0) = some 0 ∧
      (tri k true).label s(bot 0, top (k + 1)) = some 3 ∧
      (tri k true).label s(top (k + 1), top k) = some 1 ∧
      (tri k true).label s(top k, bot (-1)) = some 3 ∧
      (tri k true).adjacency 2 0 = 1 := by
  have hq : (tri k true).IsLiftedSquare (bot (-1)) (bot 0) (top (k + 1)) (top k) := by
    simp [IsLiftedSquare, IsEdge, tri_label, Annulus.sbtw_iff, bot_lt_bot, bot_lt_top, top_lt_bot,
      top_lt_top, label_bot_bot, label_top_top, label_bot_top, label_top_bot, rim_isSome,
      spoke_isSome]
  have h2 : (tri k true).label s(bot 0, top k) = some 2 := by
    simp [tri_label, label_bot_top, spoke_eq_some]
  have h0 : (tri k true).label s(bot (-1), bot 0) = some 0 := by
    simp [tri_label, label_bot_bot, rim_eq_some]
  have h3 : (tri k true).label s(bot 0, top (k + 1)) = some 3 := by
    simp [tri_label, label_bot_top, spoke_eq_some]
  have h1 : (tri k true).label s(top (k + 1), top k) = some 1 := by
    simp [tri_label, label_top_top, rim_eq_some]
  have h3' : (tri k true).label s(top k, bot (-1)) = some 3 := by
    simp [tri_label, label_top_bot, spoke_eq_some]
  exact ⟨hq, h2, h0, h3, h1, h3',
    adjacency_diagonal_side_of_ne hq h2 h0 h3 h1 h3' (by decide) (by decide) (by decide)⟩

/-- Both arcs of a triangulation of the annulus cut squares of the surface: the two triangles
along each are different. -/
theorem annulus_isQuadrilateral_both (k : ℤ) :
    (tri k true).IsQuadrilateral (top k) (bot 0) (bot 1) (top (k + 1)) ∧
      (tri k true).IsQuadrilateral (bot (-1)) (bot 0) (top (k + 1)) (top k) := by
  have := (tri k true).isFareyAction
  obtain ⟨hq, hi, h1, -, -, h4, -⟩ := annulus_isLiftedSquare k
  obtain ⟨hq', hi', h1', -, -, h4', -⟩ := annulus_isLiftedSquare_two k
  exact ⟨hq.isQuadrilateral hi (by rw [h1]; decide) (by rw [h4]; decide),
    hq'.isQuadrilateral hi' (by rw [h1']; decide) (by rw [h4']; decide)⟩

/-- No deck transformation of the annulus other than the identity fixes a cusp, the two marked
points being on the boundary: in every square of its triangulations, two sides that follow each
other are lifts of different edges, and the two pairs of opposite sides are not both pairs of
lifts of one edge. -/
theorem annulus_label_side_ne (k : ℤ) (b : Bool) {v₁ v₂ v₃ v₄ : Annulus.Cusp}
    (hq : (tri k b).IsLiftedSquare v₁ v₂ v₃ v₄) :
    (tri k b).label s(v₁, v₂) ≠ (tri k b).label s(v₂, v₃) ∧
      (tri k b).label s(v₂, v₃) ≠ (tri k b).label s(v₃, v₄) ∧
      (tri k b).label s(v₃, v₄) ≠ (tri k b).label s(v₄, v₁) ∧
      (tri k b).label s(v₄, v₁) ≠ (tri k b).label s(v₁, v₂) ∧
      ¬ ((tri k b).label s(v₁, v₂) = (tri k b).label s(v₃, v₄) ∧
        (tri k b).label s(v₂, v₃) = (tri k b).label s(v₄, v₁)) := by
  refine label_side_ne_of_forall_smul_eq (tri k b) ?_ hq
  intro g x hx
  have h0 : Multiplicative.toAdd g = 0 := by
    rcases x with n | n
    · rw [smul_bot, bot_eq_bot] at hx
      omega
    · rw [smul_top, top_eq_top] at hx
      omega
  exact Multiplicative.toAdd.injective h0

end Annulus

section PuncturedDigon

open PuncturedPolygon

/-- Case 3 of the list of Bonahon and Liu.  On the disc with one puncture and two marked points
on its boundary, cut by the two arcs from the marked points to the puncture, the square around a
lift of the arc of index `3`, read from the puncture, has two lifts of the other arc, of index
`2`, as its first and second sides and lifts of the two boundary arcs, of indices `0` and `1`, as
its third and fourth sides; the adjacency number of the arc `3` with the arc `2` is `0`. -/
theorem digon_isLiftedSquare_puncture :
    digon.IsLiftedSquare (vertex 2 2) (puncture 2) (vertex 2 0) (vertex 2 1) ∧
      digon.label s(puncture 2, vertex 2 1) = some 3 ∧
      digon.label s(vertex 2 2, puncture 2) = some 2 ∧
      digon.label s(puncture 2, vertex 2 0) = some 2 ∧
      digon.label s(vertex 2 0, vertex 2 1) = some 0 ∧
      digon.label s(vertex 2 1, vertex 2 2) = some 1 ∧
      digon.adjacency 3 2 = 0 := by
  have hq := digon_isLiftedSquare.rotate
  exact ⟨hq, rfl, rfl, rfl, rfl, rfl,
    adjacency_diagonal_side_of_eq_next hq (i := 3) (a := 2) (c := 0) (d := 1) rfl rfl rfl rfl rfl
      (by decide) (by decide)⟩

/-- The arc of index `3` of the once-punctured digon can be exchanged: the new edge is a loop
around the puncture, from the lift `0` to the lift `2` of one marked point. -/
theorem digon_exists_isFlip :
    ∃ T' : ModelTriangulation (Multiplicative ℤ) (PuncturedPolygon.Cusp 2) (Fin 4),
      digon.IsFlip T' 3 ∧ T'.label s(vertex 2 0, vertex 2 2) = some 3 := by
  obtain ⟨h3, h0, h1, h2, h2'⟩ := digon_label_square
  exact digon_isLiftedSquare.exists_isFlip h3 (by rw [h0]; decide) (by rw [h1]; decide)
    (by rw [h2]; decide) (by rw [h2']; decide)

/-- In the once-punctured digon the two faces along the arc of index `3` are different. -/
theorem digon_isQuadrilateral :
    digon.IsQuadrilateral (vertex 2 0) (vertex 2 1) (vertex 2 2) (puncture 2) := by
  have := digon.isFareyAction
  obtain ⟨h3, h0, h1, h2, h2'⟩ := digon_label_square
  exact PuncturedPolygon.digon_isLiftedSquare.isQuadrilateral h3 (by rw [h0]; decide)
    (by rw [h2']; decide)

/-- Case 3' of the list of Bonahon and Liu, the inverse of Case 3.  After the diagonal exchange
of the once-punctured digon in the arc of index `3`, the square around the new edge, read from
the puncture, has two lifts of the arc of index `2` as its first and fourth sides and lifts of
the two boundary arcs, of indices `0` and `1`, as its second and third sides. -/
theorem digon_isLiftedSquare_of_isFlip
    {T' : ModelTriangulation (Multiplicative ℤ) (PuncturedPolygon.Cusp 2) (Fin 4)}
    (hf : digon.IsFlip T' 3) :
    T'.IsLiftedSquare (puncture 2) (vertex 2 0) (vertex 2 1) (vertex 2 2) ∧
      T'.label s(puncture 2, vertex 2 0) = some 2 ∧
      T'.label s(vertex 2 0, vertex 2 1) = some 0 ∧
      T'.label s(vertex 2 1, vertex 2 2) = some 1 ∧
      T'.label s(vertex 2 2, puncture 2) = some 2 := by
  have := digon.isFareyAction
  have hq := digon_isLiftedSquare
  obtain ⟨h3, h0, h1, h2, h2'⟩ := digon_label_square
  have key : ∀ {s : Sym2 (PuncturedPolygon.Cusp 2)} {i : Fin 4}, digon.label s = some i → i ≠ 3 →
      T'.label s = some i := by
    intro s i h hi
    rw [hf.label_eq_of_label_ne (digon.isEdge_of_label_eq_some h)
      (by rw [h]; exact fun e => hi (Option.some.inj e)), h]
  exact ⟨(hf.isLiftedSquare hq h3).rotate, key h2' (by decide), key h0 (by decide),
    key h1 (by decide), key h2 (by decide)⟩

/-- A triangle folded onto itself.  After the exchange of the arc of index `3`, the arc of index
`2` is the only one that runs to the puncture, and one triangle lies on both of its sides: the
lift `(∞, 2)` of it has two faces, which form a lifted square, but it cuts no square of the
surface and cannot be exchanged. -/
theorem digon_not_isQuadrilateral_folded
    {T' : ModelTriangulation (Multiplicative ℤ) (PuncturedPolygon.Cusp 2) (Fin 4)}
    (hf : digon.IsFlip T' 3) :
    T'.IsLiftedSquare (vertex 2 0) (vertex 2 2) (vertex 2 4) (puncture 2) ∧
      T'.label s(vertex 2 2, puncture 2) = some 2 ∧
      ¬ T'.IsQuadrilateral (vertex 2 0) (vertex 2 2) (vertex 2 4) (puncture 2) ∧
      ¬ ∃ T'' : ModelTriangulation (Multiplicative ℤ) (PuncturedPolygon.Cusp 2) (Fin 4),
        T'.IsFlip T'' 2 := by
  have := digon.isFareyAction
  obtain ⟨-, l0, -, -, l2⟩ := digon_isLiftedSquare_of_isFlip hf
  obtain ⟨T₁, hf₁, h02⟩ := digon_exists_isFlip
  rw [hf₁.unique hf] at h02
  -- the translate of the face `∞ 0 2` by two steps is the face `∞ 2 4`
  obtain ⟨g, hv, hp⟩ : ∃ g : Multiplicative ℤ,
      (∀ a : ℤ, g • vertex 2 a = vertex 2 (a + 2)) ∧ g • puncture 2 = puncture 2 :=
    ⟨Multiplicative.ofAdd 1, fun a => by rw [smul_vertex]; congr 1, smul_puncture 2 _⟩
  have h24 : T'.label s(vertex 2 2, vertex 2 4) = some 3 := by
    have h := T'.label_smul_mk g (vertex 2 0) (vertex 2 2)
    rw [hv, hv, h02] at h
    exact h
  have h4p : T'.label s(vertex 2 4, puncture 2) = some 2 := by
    have h := T'.label_smul_mk g (vertex 2 2) (puncture 2)
    rw [hv, hp, l2] at h
    exact h
  have e2 : T'.label s(puncture 2, vertex 2 2) = some 2 := by rw [Sym2.eq_swap]; exact l2
  have hs : sbtw (puncture 2) (vertex 2 0) (vertex 2 2) := by
    rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
    exact Or.inr (Or.inl ⟨by omega, vertex_lt_puncture 2⟩)
  have no : ∀ {v₁ v₂ v₃ v₄ : PuncturedPolygon.Cusp 2}, T'.label s(v₂, v₄) = some 2 →
      ¬ T'.IsQuadrilateral v₁ v₂ v₃ v₄ := fun hi =>
    not_isQuadrilateral_of_label_two_sides T' hs e2 l0 (T'.isEdge_of_label_eq_some h02) hi
  refine ⟨⟨?_, ?_, T'.isEdge_of_label_eq_some h02, T'.isEdge_of_label_eq_some h24,
    T'.isEdge_of_label_eq_some h4p, T'.isEdge_of_label_eq_some l0, T'.isEdge_of_label_eq_some l2⟩,
    l2, no l2, fun h => ?_⟩
  · rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex, vertex_lt_vertex]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
    exact Or.inr (Or.inr ⟨by omega, vertex_lt_puncture 4⟩)
  · obtain ⟨v₁, v₂, v₃, v₄, hq, hi⟩ := (exists_isFlip_iff_exists_isQuadrilateral T' 2).mp h
    exact no hi hq

end PuncturedDigon

/-! ### The Farey set: the ends of the universal cover, on the boundary circle -/

section Ends

open Surface Surface.IdealRealization FiniteMarking

/-- The filter `F` on the universal cover is an *end over a puncture*: it is proper, the covering
map leaves every compact set of the surface along it, and every set of `F` contains a connected
set of `F`. -/
def IsEndOverPuncture (p : E → S) (F : Filter E) : Prop :=
  F.NeBot ∧ Tendsto p F (cocompact S) ∧ ∀ A ∈ F, ∃ B ∈ F, B ⊆ A ∧ IsPreconnected B

/-- The neighbourhoods of a cusp form an end of the universal cover over a puncture. -/
theorem isEndOverPuncture_cusp (T : IdealTriangulation G p cusp ι) (c : C) :
    IsEndOverPuncture p (cusp c) :=
  ⟨T.cusp_neBot c, T.tendsto_cusp c, T.exists_isPreconnected_cusp c⟩

/-- No end over a puncture is larger than a cusp: an end which contains the neighbourhoods of a
cusp consists of them. -/
theorem eq_cusp_of_cusp_le (T : IdealTriangulation G p cusp ι) {F : Filter E}
    (hF : IsEndOverPuncture p F) {c : C} (hc : cusp c ≤ F) : F = cusp c := by
  obtain ⟨d, hd⟩ := T.exists_le_cusp F hF.1 hF.2.1 hF.2.2
  have hcd : c = d := by
    by_contra hne
    exact (T.cusp_neBot c).ne (le_bot_iff.mp (T.disjoint_cusp c d hne le_rfl (hc.trans hd)))
  subst hcd
  exact le_antisymm hd hc

/-- The points of the Farey set are the ends of the universal cover over the punctures, each
once: a filter on the universal cover is the filter of the neighbourhoods of a cusp exactly when
it is an end over a puncture which lies in no other one. -/
theorem exists_cusp_eq_iff (T : IdealTriangulation G p cusp ι) (F : Filter E) :
    (∃ c : C, cusp c = F) ↔
      IsEndOverPuncture p F ∧ ∀ F' : Filter E, IsEndOverPuncture p F' → F ≤ F' → F' = F := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨isEndOverPuncture_cusp T c, fun F' hF' hle => eq_cusp_of_cusp_le T hF' hle⟩
  · rintro ⟨hF, hmax⟩
    obtain ⟨c, hc⟩ := T.exists_le_cusp F hF.1 hF.2.1 hF.2.2
    exact ⟨c, hmax _ (isEndOverPuncture_cusp T c) hc⟩

/-- The Farey set is determined by the universal cover.  Let two ideal triangulations be
recorded in the same universal cover, the cusps being named by two sets `C` and `C'`, with any
groups and indices.  Then exactly one bijection of `C` onto `C'` sends every cusp to the cusp
with the same neighbourhoods. -/
theorem existsUnique_equiv_cusp_eq {G' C' ι' : Type*} [Group G'] [CircularOrder C']
    [MulAction G' C'] [MulAction G' E] {cusp' : C' → Filter E}
    (T : IdealTriangulation G p cusp ι) (T' : IdealTriangulation G' p cusp' ι') :
    ∃! φ : C ≃ C', ∀ c : C, cusp' (φ c) = cusp c := by
  have h1 : ∀ c : C, ∃ c' : C', cusp' c' = cusp c := fun c =>
    (exists_cusp_eq_iff T' (cusp c)).2 ((exists_cusp_eq_iff T (cusp c)).1 ⟨c, rfl⟩)
  have h2 : ∀ c' : C', ∃ c : C, cusp c = cusp' c' := fun c' =>
    (exists_cusp_eq_iff T (cusp' c')).2 ((exists_cusp_eq_iff T' (cusp' c')).1 ⟨c', rfl⟩)
  choose f hf using h1
  have hinj : Function.Injective f := fun c d hcd =>
    cusp_injective T ((hf c).symm.trans ((congrArg cusp' hcd).trans (hf d)))
  have hsurj : Function.Surjective f := fun c' => by
    obtain ⟨c, hc⟩ := h2 c'
    exact ⟨c, cusp_injective T' ((hf c).trans hc)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf, fun ψ hψ => ?_⟩
  ext c
  exact cusp_injective T' ((hψ c).trans (hf c).symm)

/-- The glued triangle has three cusps, whatever they are called: every ideal triangulation
recorded in the glued triangle as its own universal cover, for any group, any set of cusps and
any family of neighbourhoods, has exactly three cusps. -/
theorem card_cusp_of_gluedTriangle {G' C' ι' : Type*} [Group G'] [CircularOrder C']
    [MulAction G' C'] [MulAction G' (IdealRealization triangleSide)]
    {cusp' : C' → Filter (IdealRealization triangleSide)}
    (T' : IdealTriangulation G'
      (id : IdealRealization triangleSide → IdealRealization triangleSide) cusp' ι') :
    Nat.card C' = 3 := by
  obtain ⟨φ, -, -⟩ := existsUnique_equiv_cusp_eq gluedTriangle T'
  rw [← Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The cusps with their neighbourhoods are determined by the labelled pairs.  Two ideal
triangulations with the same labelled pairs of cusps, recorded in two universal covers of two
surfaces for the same group and the same Farey set, have isomorphic universal covers, by
homeomorphisms compatible with the covering maps and the deck transformations which carry the
neighbourhoods of every cusp onto the neighbourhoods of the cusp of the same name. -/
theorem exists_homeomorph_map_cusp_eq {S' E' : Type*} [TopologicalSpace S'] [TopologicalSpace E']
    [MulAction G E'] [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}
    (T : IdealTriangulation G p cusp ι) (T' : IdealTriangulation G p' cusp' ι)
    (h : T.label = T'.label) :
    ∃ (Φ : S ≃ₜ S') (Φ' : E ≃ₜ E'), (∀ e, p' (Φ' e) = Φ (p e)) ∧
      (∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e) ∧ ∀ c : C, map Φ' (cusp c) = cusp' c := by
  obtain ⟨Φ, Φ', hp, hsmul, hne⟩ := exists_homeomorph_of_label_eq T T' h
  -- the image of an end over a puncture under a homeomorphism of the covers is one
  have hend : ∀ c : C, IsEndOverPuncture p' (map Φ' (cusp c)) := by
    intro c
    have := T.cusp_neBot c
    refine ⟨map_neBot, ?_, fun A hA => ?_⟩
    · rw [tendsto_map'_iff]
      have hcomp : p' ∘ Φ' = Φ ∘ p := funext hp
      rw [hcomp]
      exact Φ.isClosedEmbedding.tendsto_cocompact.comp (T.tendsto_cusp c)
    · obtain ⟨B, hB, hBA, hBc⟩ := T.exists_isPreconnected_cusp c _ (mem_map.1 hA)
      exact ⟨Φ' '' B, image_mem_map hB, Set.image_subset_iff.2 hBA,
        hBc.image _ Φ'.continuous.continuousOn⟩
  have hle : ∀ c : C, map Φ' (cusp c) ≤ cusp' c := by
    intro c
    obtain ⟨d, hd⟩ := T'.exists_le_cusp _ (hend c).1 (hend c).2.1 (hend c).2.2
    have hcd : d = c := by
      by_contra hdc
      have := hne c
      exact this.ne (le_bot_iff.mp (T'.disjoint_cusp d c hdc
        (inf_le_left.trans hd) inf_le_right))
    exact hcd ▸ hd
  refine ⟨Φ, Φ', hp, hsmul, fun c => ?_⟩
  -- the neighbourhoods of the cusp `c` of `E'`, pulled back, form an end over a puncture
  have hback : IsEndOverPuncture p (comap Φ' (cusp' c)) := by
    refine ⟨(T'.cusp_neBot c).comap_of_surj Φ'.surjective, ?_, fun A hA => ?_⟩
    · have hcomp : p = Φ.symm ∘ p' ∘ Φ' := funext fun e => by simp [hp e]
      rw [hcomp]
      exact Φ.symm.isClosedEmbedding.tendsto_cocompact.comp
        ((T'.tendsto_cusp c).comp tendsto_comap)
    · obtain ⟨t, ht, htA⟩ := hA
      obtain ⟨B, hB, hBt, hBc⟩ := T'.exists_isPreconnected_cusp c t ht
      refine ⟨Φ' ⁻¹' B, preimage_mem_comap hB, (Set.preimage_mono hBt).trans htA, ?_⟩
      rw [← Φ'.image_symm]
      exact hBc.image _ Φ'.symm.continuous.continuousOn
  have hc : comap Φ' (cusp' c) = cusp c :=
    eq_cusp_of_cusp_le T hback (map_le_iff_le_comap.1 (hle c))
  rw [← hc, map_comap_of_surjective Φ'.surjective]

/-- The universal cover is a Hausdorff space: it is drawn in the plane. -/
theorem t2Space_of_triangulation (T : IdealTriangulation G p cusp ι) : T2Space E := by
  obtain ⟨h, θ, hc, hinj, -⟩ := T.exists_disc
  exact T2Space.of_injective_continuous hinj hc

/-- The universal cover has a chart in the open unit disc in which the cusps lie at different
points of the unit circle and every lifted face is drawn counterclockwise: the cusps of a corner
`(v, x, y)` lie at three points that follow each other counterclockwise on the circle. -/
theorem exists_disc_injective (T : IdealTriangulation G p cusp ι) :
    ∃ (h : E → ℂ) (θ : C → Real.Angle), Continuous h ∧ Function.Injective h ∧
      (∀ e : E, ‖h e‖ < 1) ∧ (∀ c : C, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
      Function.Injective θ ∧ ∀ v x y : C, IsCorner T.label v x y → sbtw (θ v) (θ x) (θ y) := by
  obtain ⟨h, θ, hc, hinj, hlt, hlim, hθ⟩ := T.exists_disc
  exact ⟨h, θ, hc, hinj, hlt, hlim, angle_injective_of_sbtw_iff hθ T.exists_three,
    fun v x y hvxy => (hθ v x y).1 hvxy.1⟩

/-- The cyclic order of the Farey set is the order of the lifted faces: a map of the cusps to
the circle which draws every lifted face counterclockwise preserves and reflects the cyclic
order, so that it places the cusps on the circle in the cyclic order of the Farey set. -/
theorem sbtw_iff_of_forall_isCorner (T : IdealTriangulation G p cusp ι) {θ : C → Real.Angle}
    (hθ : ∀ v x y : C, IsCorner T.label v x y → sbtw (θ v) (θ x) (θ y)) (a b c : C) :
    sbtw a b c ↔ sbtw (θ a) (θ b) (θ c) := by
  have := T.isFareyAction
  have hT : IsLabelling G T.label := ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag,
    T.not_crosses, T.finite_crosses, T.exists_crosses, T.exists_three⟩
  refine ⟨fun h => hT.sbtw_map_of_forall_isCorner hθ h, fun h => ?_⟩
  have hab : a ≠ b := fun e => sbtw_irrefl_left (e ▸ h)
  have hac : a ≠ c := fun e => sbtw_irrefl_left_right (e ▸ h)
  have hbc : b ≠ c := fun e => sbtw_irrefl_right (e ▸ h)
  rcases sbtw_or_sbtw hab hac hbc with h' | h'
  · exact h'
  · exact absurd (hT.sbtw_map_of_forall_isCorner hθ h').cyclic_left (sbtw_asymm h)

/-- The cyclic order of the Farey set is read in a chart.  Let two ideal triangulations be
recorded in the same universal cover, the cusps being named by two cyclically ordered sets `C`
and `C'`, and let `φ` send every point of `C` to the point of `C'` which names the same cusp.
If one map of the universal cover to the plane runs into points of the unit circle along the
neighbourhoods of the cusps and places both sets of cusps on the circle in their cyclic orders,
then `φ` preserves and reflects the cyclic order. -/
theorem sbtw_map_iff_of_chart {G' C' ι' : Type*} [Group G'] [CircularOrder C'] [MulAction G' C']
    [MulAction G' E] {cusp' : C' → Filter E} (T : IdealTriangulation G p cusp ι)
    (_T' : IdealTriangulation G' p cusp' ι') {φ : C → C'} (hφ : ∀ c : C, cusp' (φ c) = cusp c)
    {h : E → ℂ} {θ : C → Real.Angle} {θ' : C' → Real.Angle}
    (hlim : ∀ c : C, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ)))
    (hθ : ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c))
    (hlim' : ∀ c : C', Tendsto h (cusp' c) (𝓝 ((θ' c).toCircle : ℂ)))
    (hθ' : ∀ a b c : C', sbtw a b c ↔ sbtw (θ' a) (θ' b) (θ' c)) (a b c : C) :
    sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c := by
  have key : ∀ c : C, θ' (φ c) = θ c := fun c => by
    have := T.cusp_neBot c
    exact angle_eq_of_tendsto_toCircle (hφ c ▸ hlim' (φ c)) (hlim c)
  rw [hθ', hθ, key, key, key]

/-- The glued square has a chart in the open unit disc which places its four cusps `0`, `1`,
`2`, `3` counterclockwise on the unit circle: the two faces `0, 1, 2` and `2, 3, 0` are drawn
counterclockwise, and the cusps `0`, `2`, `1` do not follow each other counterclockwise. -/
theorem gluedSquare_exists_disc :
    ∃ (h : IdealRealization squareSide → ℂ) (θ : Fin 4 → Real.Angle), Continuous h ∧
      Function.Injective h ∧ (∀ e, ‖h e‖ < 1) ∧
      (∀ c, Tendsto h (isVertexLabelling_square.cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
      sbtw (θ 0) (θ 1) (θ 2) ∧ sbtw (θ 2) (θ 3) (θ 0) ∧ ¬ sbtw (θ 0) (θ 2) (θ 1) := by
  obtain ⟨h, θ, hc, hinj, hlt, hlim, hθ⟩ := gluedSquare.exists_disc
  exact ⟨h, θ, hc, hinj, hlt, hlim, (hθ 0 1 2).1 (Fin.sbtw_iff.mpr (by decide)),
    (hθ 2 3 0).1 (Fin.sbtw_iff.mpr (by decide)),
    fun h' => absurd (Fin.sbtw_iff.mp ((hθ 0 2 1).2 h')) (by decide)⟩

end Ends

/-! ### Squares of surfaces -/

section SquareExistence

open PuncturedPolygon Modular

/-- A lifted square need not lie over a square of the surface: some surface has a triangulation
with an edge that has one triangle on both sides. -/
theorem exists_isLiftedSquare_not_isQuadrilateral :
    ∃ (S E G C : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E) (_ : Group G)
      (_ : CircularOrder C) (_ : MulAction G C) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → S) (cusp : C → Filter E) (T : IdealTriangulation G p cusp (Fin 4))
      (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧ ¬ T.IsQuadrilateral v₁ v₂ v₃ v₄ := by
  obtain ⟨T', hf, -⟩ := digon_exists_isFlip
  obtain ⟨h1, -, h2, -⟩ := digon_not_isQuadrilateral_folded hf
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, T', _, _, _, _, h1, h2⟩

/-- A square need be neither embedded nor have a diagonal that joins two punctures: some surface,
the torus with one puncture, has a square whose opposite sides are lifts of one edge and whose
diagonal is a loop. -/
theorem exists_isQuadrilateral_not_embedded :
    ∃ (S E G C : Type) (_ : TopologicalSpace S) (_ : TopologicalSpace E) (_ : Group G)
      (_ : CircularOrder C) (_ : MulAction G C) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → S) (cusp : C → Filter E) (T : IdealTriangulation G p cusp (Fin 3))
      (v₁ v₂ v₃ v₄ : C), T.IsQuadrilateral v₁ v₂ v₃ v₄ ∧
        T.label s(v₁, v₂) = T.label s(v₃, v₄) ∧ T.label s(v₂, v₃) = T.label s(v₄, v₁) ∧
        ∃ g : G, g • v₂ = v₄ := by
  obtain ⟨-, -, h1, h2, h3, h4, -⟩ := puncturedTorus_isLiftedSquare
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, puncturedTorus, _, _, _, _,
    puncturedTorus_isQuadrilateral, h1.trans h3.symm, h2.trans h4.symm, ?_⟩
  exact MulAction.exists_smul_eq _ _ _

end SquareExistence

end FareySet
