import Canon.CombinatorialMap.Disc
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

/-!
# Tests for regions of a combinatorial map that lie in a disc

The tests characterise null-homotopic lists of darts by a universal property (trivial holonomy
for every flat function on the darts), prove the formal properties of regions that lie in a disc,
and decide which sets of faces lie in a disc on four small maps: on the theta graph and the
tetrahedron on the sphere every set but the full one does, on the theta graph on the torus only
the empty set does, and on the theta graph on the torus with a vertex cut off the triangle does
while the face of nine sides, which contains a loop around the torus, does not. On a surface
with two components, two spheres, a set of faces lies in a disc exactly when it contains no
sphere: the face outside the set has to lie on the sphere of the set. On a dumbbell on the sphere
the ring between the two loops lies in a disc, though a loop can be contracted only outside it. On
a surface of genus two the ring around the waist does not, though its loop bounds. On the torus two
bigons that form a ring do not lie in a disc, though each of them does.
-/

namespace CombinatorialMapB

namespace DiscTest

universe u

section General

variable {D : Type u} {V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- A list of darts is null-homotopic exactly when every flat function on the darts, with values
in any group, has trivial product along it. -/
theorem isNullHomotopic_iff_forall_flat (γ : List D) :
    M.IsNullHomotopic γ ↔
      ∀ (G : Type u) [Group G] (c : D → G), M.IsFlat c → (γ.map c).prod = 1 := by
  constructor
  · intro h G _ c hc
    refine prod_map_eq_one_of_mem_normalClosure (fun w hw => ?_) h
    rcases hw with ⟨d, rfl⟩ | ⟨d, n, hn, rfl⟩
    · exact hc.lift_of_mul_of_flip d
    · exact hc.lift_faceWord d n hn
  · intro h
    exact mem_normalClosure_of_forall_flat M _
      (fun d => Subgroup.subset_normalClosure (Or.inl ⟨d, rfl⟩))
      (fun d n hn => Subgroup.subset_normalClosure (Or.inr ⟨d, n, hn, rfl⟩)) γ fun c hc => h _ c hc

/-- The empty list of darts is null-homotopic. -/
theorem isNullHomotopic_nil : M.IsNullHomotopic [] := by
  rw [isNullHomotopic_iff_forall_flat]
  intro G _ c _
  simp

/-- An edge run there and back is null-homotopic. -/
theorem isNullHomotopic_backtrack (d : D) : M.IsNullHomotopic [d, M.flip d] := by
  rw [isNullHomotopic_iff_forall_flat]
  intro G _ c hc
  simp [hc.1 d]

/-- A walk along the boundary of a face that returns to its first dart is null-homotopic. -/
theorem isNullHomotopic_faceWalk (d : D) (n : ℕ) (h : ((M.rot⁻¹ * M.flip) ^ n) d = d) :
    M.IsNullHomotopic ((List.range n).map fun k => ((M.rot⁻¹ * M.flip) ^ k) d) := by
  rw [isNullHomotopic_iff_forall_flat]
  intro G _ c hc
  rw [List.map_map]
  exact hc.2 d n h

/-- Two null-homotopic lists of darts have a null-homotopic concatenation. -/
theorem isNullHomotopic_append {γ₁ γ₂ : List D} (h₁ : M.IsNullHomotopic γ₁)
    (h₂ : M.IsNullHomotopic γ₂) : M.IsNullHomotopic (γ₁ ++ γ₂) := by
  rw [isNullHomotopic_iff_forall_flat] at h₁ h₂ ⊢
  intro G _ c hc
  rw [List.map_append, List.prod_append, h₁ G c hc, h₂ G c hc, one_mul]

/-- Null-homotopy of a closed walk does not depend on where the walk starts: a list of darts is
null-homotopic exactly when each of its cyclic rotations is. -/
theorem isNullHomotopic_append_comm (γ₁ γ₂ : List D) :
    M.IsNullHomotopic (γ₁ ++ γ₂) ↔ M.IsNullHomotopic (γ₂ ++ γ₁) := by
  simp only [isNullHomotopic_iff_forall_flat, List.map_append, List.prod_append]
  exact forall_congr' fun G => forall_congr' fun _ => forall_congr' fun c =>
    imp_congr_right fun _ => mul_eq_one_comm

/-- A null-homotopic list of darts stays null-homotopic when run backwards. -/
theorem isNullHomotopic_reverse_flip {γ : List D} (h : M.IsNullHomotopic γ) :
    M.IsNullHomotopic (γ.reverse.map M.flip) := by
  rw [isNullHomotopic_iff_forall_flat] at h ⊢
  intro G _ c hc
  have h1 := h G c hc
  have h2 : ((γ.reverse.map M.flip).map c).prod = ((γ.map c).prod)⁻¹ := by
    rw [List.map_map, List.prod_inv_reverse, List.map_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun d _ => by simp [hc.1 d]
  rw [h2, h1, inv_one]

/-- A smaller set of faces lies in a disc if a larger one does. -/
theorem liesInDisc_mono {S T : Set F} (h : S ⊆ T) (hT : M.LiesInDisc T) : M.LiesInDisc S := by
  obtain ⟨⟨d₀, hd₀, hc⟩, hT2⟩ := hT
  exact ⟨⟨d₀, fun h' => hd₀ (h h'), fun d hd => hc d (h hd)⟩,
    fun γ v hγ hS => hT2 γ v hγ fun d hd => (hS d hd).imp (fun x => h x) fun x => h x⟩

/-- The set of all faces does not lie in a disc: a closed surface is not contained in a disc. -/
theorem not_liesInDisc_univ : ¬ M.LiesInDisc Set.univ := by
  rintro ⟨⟨d₀, hd₀, -⟩, -⟩
  exact hd₀ (Set.mem_univ _)

/-- The empty set of faces lies in a disc exactly when the map has a dart, that is, when the
surface is not empty. -/
theorem liesInDisc_empty_iff : M.LiesInDisc ∅ ↔ Nonempty D := by
  constructor
  · rintro ⟨⟨d₀, -, -⟩, -⟩
    exact ⟨d₀⟩
  · rintro ⟨d₀⟩
    refine ⟨⟨d₀, fun h => h, fun d hd => hd.elim⟩, fun γ v _ hS => ?_⟩
    cases γ with
    | nil => exact isNullHomotopic_nil M
    | cons d γ => exact ((hS d List.mem_cons_self).elim id id).elim

/-- A set of faces all of whose closed boundary walks are null-homotopic lies in a disc as soon
as it misses a face of a connected map. -/
theorem liesInDisc_of_forall_isNullHomotopic {S : Set F}
    (hconn : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') (hS : S ≠ Set.univ)
    (hnull : ∀ (γ : List D) (v : V), M.IsPath γ v v →
      (∀ d ∈ γ, M.face d ∈ S ∨ M.face (M.flip d) ∈ S) → M.IsNullHomotopic γ) :
    M.LiesInDisc S := by
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS
  obtain ⟨d₀, rfl⟩ := M.face_surjective p
  exact ⟨⟨d₀, hp, fun d _ => hconn d₀ d⟩, hnull⟩

end General

section ThetaSphere

/-- On the theta graph on the sphere every closed edge path is null-homotopic. -/
theorem thetaSphere_isNullHomotopic {γ : List (Fin 6)} {v : Fin 2}
    (h : thetaSphere.IsPath γ v v) : thetaSphere.IsNullHomotopic γ :=
  (isNullHomotopic_iff_forall_flat _ _).mpr fun _ _ _ hc => thetaSphere_holonomy hc h

/-- On the theta graph on the sphere a set of faces lies in a disc exactly when it is not the set
of all three faces. -/
theorem thetaSphere_liesInDisc_iff (S : Set (Fin 3)) :
    thetaSphere.LiesInDisc S ↔ S ≠ Set.univ :=
  ⟨fun h hS => not_liesInDisc_univ thetaSphere (hS ▸ h), fun hS =>
    liesInDisc_of_forall_isNullHomotopic thetaSphere thetaSphere_connected hS
      fun _ _ hγ _ => thetaSphere_isNullHomotopic hγ⟩

/-- On the theta graph on the sphere the closed faces that meet the edge `0` are the two faces on
its sides, and they lie in a disc. -/
theorem thetaSphere_liesInDisc_faces_edge :
    thetaSphere.LiesInDisc {p | ∃ d, thetaSphere.face d = p ∧ thetaSphere.edge d = 0} := by
  rw [thetaSphere_liesInDisc_iff]
  intro h
  have h1 : (1 : Fin 3) ∈ {p | ∃ d, thetaSphere.face d = p ∧ thetaSphere.edge d = 0} :=
    h ▸ Set.mem_univ _
  exact absurd h1 (by decide)

/-- On the theta graph on the sphere all three closed faces meet the vertex `0`, so the closed
faces that meet this vertex do not lie in a disc. -/
theorem thetaSphere_not_liesInDisc_faces_vert :
    ¬ thetaSphere.LiesInDisc {p | ∃ d, thetaSphere.face d = p ∧ thetaSphere.vert d = 0} := by
  rw [thetaSphere_liesInDisc_iff, not_not]
  refine Set.eq_univ_of_forall fun p => ?_
  revert p
  decide

end ThetaSphere

section Tetrahedron

/-- On the tetrahedron every closed edge path is null-homotopic. -/
theorem tetrahedron_isNullHomotopic {γ : List (Fin 12)} {v : Fin 4}
    (h : tetrahedron.IsPath γ v v) : tetrahedron.IsNullHomotopic γ :=
  (isNullHomotopic_iff_forall_flat _ _).mpr fun _ _ _ hc => tetrahedron_holonomy hc h

/-- On the tetrahedron a set of faces lies in a disc exactly when it is not the set of all four
faces. -/
theorem tetrahedron_liesInDisc_iff (S : Set (Fin 4)) :
    tetrahedron.LiesInDisc S ↔ S ≠ Set.univ :=
  ⟨fun h hS => not_liesInDisc_univ tetrahedron (hS ▸ h), fun hS =>
    liesInDisc_of_forall_isNullHomotopic tetrahedron tetrahedron_connected hS
      fun _ _ hγ _ => tetrahedron_isNullHomotopic hγ⟩

/-- On the tetrahedron the closed faces that meet the vertex `0` are the three faces around it;
they miss the opposite face and lie in a disc. -/
theorem tetrahedron_liesInDisc_faces_vert :
    tetrahedron.LiesInDisc {p | ∃ d, tetrahedron.face d = p ∧ tetrahedron.vert d = 0} := by
  rw [tetrahedron_liesInDisc_iff]
  intro h
  have h1 : (3 : Fin 4) ∈ {p | ∃ d, tetrahedron.face d = p ∧ tetrahedron.vert d = 0} :=
    h ▸ Set.mem_univ _
  exact absurd h1 (by decide)

end Tetrahedron

section ThetaTorus

/-- On the theta graph on the torus the loop that goes out along one edge and comes back along
another is a closed edge path that is not null-homotopic. -/
theorem thetaTorus_not_isNullHomotopic_loop : ¬ thetaTorus.IsNullHomotopic [0, 4] := by
  intro h
  have h1 := (isNullHomotopic_iff_forall_flat _ _).mp h _ _ thetaTorus_isFlat_sign
  revert h1
  decide

/-- The same two darts form a null-homotopic closed edge path on the theta graph on the sphere,
where they bound a face. -/
theorem thetaSphere_isNullHomotopic_loop : thetaSphere.IsNullHomotopic [0, 4] :=
  thetaSphere_isNullHomotopic (v := 0) ⟨rfl, rfl, rfl⟩

/-- On the theta graph on the torus, whose single face is the whole surface, only the empty set
of faces lies in a disc. -/
theorem thetaTorus_liesInDisc_iff (S : Set (Fin 1)) : thetaTorus.LiesInDisc S ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hS
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hS
    have hu : S = Set.univ := Set.eq_univ_of_forall fun q => by
      rwa [Subsingleton.elim q p]
    exact not_liesInDisc_univ thetaTorus (hu ▸ h)
  · rintro rfl
    exact (liesInDisc_empty_iff thetaTorus).mpr ⟨0⟩

end ThetaTorus

section TruncatedThetaTorus

/-- On the theta graph on the torus with a vertex cut off, the triangle lies in a disc. -/
theorem truncatedThetaTorus_liesInDisc_triangle : truncatedThetaTorus.LiesInDisc {1} := by
  refine ⟨⟨0, by decide, fun d _ => truncatedThetaTorus_connected 0 d⟩, fun γ v hγ hS => ?_⟩
  exact (isNullHomotopic_iff_forall_flat _ _).mpr fun _ _ _ hc =>
    truncatedThetaTorus_holonomy_triangle hc hγ hS

/-- On the theta graph on the torus with a vertex cut off, the face of nine sides does not lie in
a disc: its boundary contains a loop around the torus. -/
theorem truncatedThetaTorus_not_liesInDisc_nonagon : ¬ truncatedThetaTorus.LiesInDisc {0} := by
  rintro ⟨-, h⟩
  have h1 := h [0, 4, 9] 0 truncatedThetaTorus_isPath_loop (by decide)
  have h2 := (isNullHomotopic_iff_forall_flat _ _).mp h1 _ _ truncatedThetaTorus_isFlat_sign
  revert h2
  decide

/-- On the theta graph on the torus with a vertex cut off, the sets of faces that lie in a disc
are the empty set and the triangle alone. -/
theorem truncatedThetaTorus_liesInDisc_iff (S : Set (Fin 2)) :
    truncatedThetaTorus.LiesInDisc S ↔ S = ∅ ∨ S = {1} := by
  constructor
  · intro h
    have h0 : (0 : Fin 2) ∉ S := fun h0 => truncatedThetaTorus_not_liesInDisc_nonagon
      (liesInDisc_mono truncatedThetaTorus (Set.singleton_subset_iff.mpr h0) h)
    by_cases h1 : (1 : Fin 2) ∈ S
    · right
      ext p
      fin_cases p
      · simpa using h0
      · simpa using h1
    · left
      ext p
      fin_cases p
      · simpa using h0
      · simpa using h1
  · rintro (rfl | rfl)
    · exact (liesInDisc_empty_iff truncatedThetaTorus).mpr ⟨0⟩
    · exact truncatedThetaTorus_liesInDisc_triangle

end TruncatedThetaTorus

section Disconnected

/-- A set of faces that contains all the faces of a connected component of the surface does not
lie in a disc, whatever it misses elsewhere: a closed surface is not contained in a disc. -/
theorem not_liesInDisc_of_component {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
    {S : Set F} (d : D) (h : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, M.face (s d) ∈ S) :
    ¬ M.LiesInDisc S := by
  rintro ⟨⟨d₀, hd₀, hc⟩, -⟩
  obtain ⟨s, hs, rfl⟩ := hc d (by simpa using h 1 (one_mem _))
  exact hd₀ (by simpa using h s⁻¹ (inv_mem hs))

/-- Two spheres: one carries a loop, with the darts `0, 1` at the vertex `0`, the edge `0` and
the faces `0` and `1` on its two sides; the other carries a single edge, with the darts `2, 3` at
the vertices `1, 2`, the edge `1` and the face `2`. -/
def loopSegmentSpheres : CombinatorialMapB (Fin 4) (Fin 3) (Fin 2) (Fin 3) :=
  ofTables ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ![0, 0, 1, 2] ![0, 0, 1, 1] ![0, 1, 2, 2] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- On the two spheres every flat function has trivial product along every closed edge path. -/
theorem loopSegmentSpheres_holonomy {G : Type*} [Group G] {c : Fin 4 → G}
    (hc : loopSegmentSpheres.IsFlat c) {γ : List (Fin 4)} {v : Fin 3}
    (h : loopSegmentSpheres.IsPath γ v v) : (γ.map c).prod = 1 := by
  have f2 : c 3 = (c 2)⁻¹ := hc.1 2
  have c0 : c 0 = 1 := by simpa using hc.prod_cycle 0 1 [0] (by decide) (by decide)
  have c1 : c 1 = 1 := by simpa using hc.prod_cycle 1 1 [1] (by decide) (by decide)
  have key := h.prod_map_eq_of_potential (c := c) (g := ![1, 1, c 2]) ?_
  · simpa using key
  · intro d _
    fin_cases d <;> simp [loopSegmentSpheres, ofTables, f2, c0, c1]

/-- On the two spheres every closed edge path is null-homotopic. -/
theorem loopSegmentSpheres_isNullHomotopic {γ : List (Fin 4)} {v : Fin 3}
    (h : loopSegmentSpheres.IsPath γ v v) : loopSegmentSpheres.IsNullHomotopic γ :=
  (isNullHomotopic_iff_forall_flat _ _).mpr fun _ _ _ hc => loopSegmentSpheres_holonomy hc h

/-- The darts of the second sphere are carried to darts of the second sphere by the rotation and
the flip, hence by everything that they generate. -/
theorem loopSegmentSpheres_face_apply {s : Equiv.Perm (Fin 4)}
    (hs : s ∈ Subgroup.closure {loopSegmentSpheres.rot, loopSegmentSpheres.flip}) (d : Fin 4) :
    loopSegmentSpheres.face (s d) = 2 ↔ loopSegmentSpheres.face d = 2 := by
  induction hs using Subgroup.closure_induction generalizing d with
  | mem x hx =>
    rcases hx with rfl | rfl <;> revert d <;> decide
  | one => rfl
  | mul x y _ _ hx hy => exact (hx (y d)).trans (hy d)
  | inv x _ hx => simpa using (hx (x⁻¹ d)).symm

/-- On the two spheres one of the two faces of the loop lies in a disc: the other face of the
loop lies outside it on the same sphere. -/
theorem loopSegmentSpheres_liesInDisc_loop : loopSegmentSpheres.LiesInDisc {0} := by
  refine ⟨⟨1, by decide, fun d hd =>
    ⟨loopSegmentSpheres.rot, Subgroup.subset_closure (by simp), ?_⟩⟩,
    fun γ v hγ _ => loopSegmentSpheres_isNullHomotopic hγ⟩
  revert d
  decide

/-- On the two spheres the face of the single edge does not lie in a disc: it is the whole of the
second sphere, although it misses the two faces of the first sphere and all closed edge paths are
null-homotopic. -/
theorem loopSegmentSpheres_not_liesInDisc_segment : ¬ loopSegmentSpheres.LiesInDisc {2} :=
  not_liesInDisc_of_component loopSegmentSpheres 2 fun _ hs =>
    (loopSegmentSpheres_face_apply hs 2).2 rfl

/-- On the two spheres a set of faces lies in a disc exactly when it contains neither the face of
the single edge nor both faces of the loop: the faces of each sphere that it meets must miss a
face of that sphere. -/
theorem loopSegmentSpheres_liesInDisc_iff (S : Set (Fin 3)) :
    loopSegmentSpheres.LiesInDisc S ↔ 2 ∉ S ∧ ¬ ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) := by
  constructor
  · intro h
    refine ⟨fun h2 => loopSegmentSpheres_not_liesInDisc_segment
      (liesInDisc_mono _ (Set.singleton_subset_iff.2 h2) h), fun h01 => ?_⟩
    refine not_liesInDisc_of_component loopSegmentSpheres 0 (fun s hs => ?_) h
    have hne : loopSegmentSpheres.face (s 0) ≠ 2 := fun h2 =>
      absurd ((loopSegmentSpheres_face_apply hs 0).1 h2) (by decide)
    have hcases : ∀ p : Fin 3, p ≠ 2 → p = 0 ∨ p = 1 := by decide
    rcases hcases _ hne with h0 | h1
    · rw [h0]
      exact h01.1
    · rw [h1]
      exact h01.2
  · rintro ⟨h2, h01⟩
    have hsub : S ⊆ {0} ∨ S ⊆ {1} := by
      by_cases h0 : (0 : Fin 3) ∈ S
      · left
        intro p hp
        have hcases : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide
        rcases hcases p with rfl | rfl | rfl
        · rfl
        · exact absurd ⟨h0, hp⟩ h01
        · exact absurd hp h2
      · right
        intro p hp
        have hcases : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide
        rcases hcases p with rfl | rfl | rfl
        · exact absurd hp h0
        · rfl
        · exact absurd hp h2
    rcases hsub with hsub | hsub
    · exact liesInDisc_mono _ hsub loopSegmentSpheres_liesInDisc_loop
    · refine liesInDisc_mono _ hsub ⟨⟨0, by decide, fun d hd =>
        ⟨loopSegmentSpheres.rot, Subgroup.subset_closure (by simp), ?_⟩⟩,
        fun γ v hγ _ => loopSegmentSpheres_isNullHomotopic hγ⟩
      revert d
      decide

end Disconnected

section TwoLoopSpheres

/-- Two spheres, each cut into two faces by a loop: the darts `0, 1` at the vertex `0`, on the
edge `0`, with the faces `0` and `1` on the two sides of the first loop, and the darts `2, 3` at
the vertex `1`, on the edge `1`, with the faces `2` and `3` on the two sides of the second. -/
def twoLoopSpheres : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 4) :=
  ofTables ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ![0, 0, 1, 1] ![0, 0, 1, 1] ![0, 1, 2, 3] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- On the two spheres with loops every flat function has trivial product along every closed
edge path. -/
theorem twoLoopSpheres_holonomy {G : Type*} [Group G] {c : Fin 4 → G}
    (hc : twoLoopSpheres.IsFlat c) {γ : List (Fin 4)} {v : Fin 2}
    (h : twoLoopSpheres.IsPath γ v v) : (γ.map c).prod = 1 := by
  have c0 : c 0 = 1 := by simpa using hc.prod_cycle 0 1 [0] (by decide) (by decide)
  have c1 : c 1 = 1 := by simpa using hc.prod_cycle 1 1 [1] (by decide) (by decide)
  have c2 : c 2 = 1 := by simpa using hc.prod_cycle 2 1 [2] (by decide) (by decide)
  have c3 : c 3 = 1 := by simpa using hc.prod_cycle 3 1 [3] (by decide) (by decide)
  have key := h.prod_map_eq_of_potential (c := c) (g := ![1, 1]) ?_
  · simpa using key
  · intro d _
    fin_cases d <;> simp [twoLoopSpheres, ofTables, c0, c1, c2, c3]

/-- On the two spheres with loops every closed edge path is null-homotopic. -/
theorem twoLoopSpheres_isNullHomotopic {γ : List (Fin 4)} {v : Fin 2}
    (h : twoLoopSpheres.IsPath γ v v) : twoLoopSpheres.IsNullHomotopic γ :=
  (isNullHomotopic_iff_forall_flat _ _).mpr fun _ _ _ hc => twoLoopSpheres_holonomy hc h

/-- The rotation and the flip of the two spheres with loops, hence everything that they
generate, carry each dart to a dart of the same sphere. -/
theorem twoLoopSpheres_vert_apply {s : Equiv.Perm (Fin 4)}
    (hs : s ∈ Subgroup.closure {twoLoopSpheres.rot, twoLoopSpheres.flip}) (d : Fin 4) :
    twoLoopSpheres.vert (s d) = twoLoopSpheres.vert d := by
  induction hs using Subgroup.closure_induction generalizing d with
  | mem x hx =>
    rcases hx with rfl | rfl <;> revert d <;> decide
  | one => rfl
  | mul x y _ _ hx hy => exact (hx (y d)).trans (hy d)
  | inv x _ hx => simpa using (hx (x⁻¹ d)).symm

/-- On the two spheres with loops each single face lies in a disc: the other face of its sphere
lies outside it. -/
theorem twoLoopSpheres_liesInDisc_singleton (p : Fin 4) : twoLoopSpheres.LiesInDisc {p} := by
  refine ⟨⟨twoLoopSpheres.rot p, ?_, fun d hd =>
    ⟨twoLoopSpheres.rot, Subgroup.subset_closure (by simp), ?_⟩⟩,
    fun γ v hγ _ => twoLoopSpheres_isNullHomotopic hγ⟩
  · revert p
    decide
  · revert d p
    decide

/-- On the two spheres with loops one face of the first sphere and one face of the second do not
lie in a disc together, although each sphere has a face that they miss and all closed edge paths
are null-homotopic: a disc lies in one component of the surface. -/
theorem twoLoopSpheres_not_liesInDisc_pair : ¬ twoLoopSpheres.LiesInDisc {0, 2} := by
  rintro ⟨⟨d₀, -, hc⟩, -⟩
  obtain ⟨s, hs, h0⟩ := hc 0 (by decide)
  obtain ⟨t, ht, h2⟩ := hc 2 (by decide)
  have e0 := twoLoopSpheres_vert_apply hs d₀
  have e2 := twoLoopSpheres_vert_apply ht d₀
  rw [h0] at e0
  rw [h2] at e2
  exact absurd (e0.trans e2.symm) (by decide)

/-- On the two spheres with loops a set of faces lies in a disc exactly when it has at most one
face: two faces of one sphere cover it, and faces of different spheres lie in no common disc. -/
theorem twoLoopSpheres_liesInDisc_iff (S : Set (Fin 4)) :
    twoLoopSpheres.LiesInDisc S ↔ ∃ p, S ⊆ {p} := by
  constructor
  · rintro ⟨⟨d₀, hd₀, hc⟩, -⟩
    have hface : ∀ d : Fin 4, twoLoopSpheres.face d = d := by decide
    refine ⟨twoLoopSpheres.rot d₀, fun q hq => ?_⟩
    obtain ⟨s, hs, hsd⟩ := hc q (by rwa [hface])
    have hv := twoLoopSpheres_vert_apply hs d₀
    rw [hsd] at hv
    have hne : q ≠ d₀ := fun h => hd₀ (by rw [hface, ← h]; exact hq)
    have key : ∀ q d₀ : Fin 4, twoLoopSpheres.vert q = twoLoopSpheres.vert d₀ → q ≠ d₀ →
        q = twoLoopSpheres.rot d₀ := by decide
    exact key q d₀ hv hne
  · rintro ⟨p, hp⟩
    exact liesInDisc_mono _ hp (twoLoopSpheres_liesInDisc_singleton p)

end TwoLoopSpheres

section Dumbbell

/-- The dumbbell on the sphere: a loop with the darts `0, 1`, an edge with the darts `2, 3` and a
loop with the darts `4, 5`.  The faces `0` and `2` are the insides of the loops; the face `1`, with
the darts `1, 2, 5, 3`, is the ring between the loops. -/
def dumbbell : CombinatorialMapB (Fin 6) (Fin 2) (Fin 3) (Fin 3) :=
  ofTables ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
    ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1] ![0, 0, 1, 1, 2, 2] ![0, 1, 1, 1, 2, 1] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- On the dumbbell every flat function has trivial product along every closed edge path. -/
theorem dumbbell_holonomy {G : Type*} [Group G] {c : Fin 6 → G} (hc : dumbbell.IsFlat c)
    {γ : List (Fin 6)} {v : Fin 2} (h : dumbbell.IsPath γ v v) : (γ.map c).prod = 1 := by
  have c0 : c 0 = 1 := by simpa using hc.prod_cycle 0 1 [0] (by decide) (by decide)
  have c4 : c 4 = 1 := by simpa using hc.prod_cycle 4 1 [4] (by decide) (by decide)
  have c1 : c 1 = (c 0)⁻¹ := hc.1 0
  have c3 : c 3 = (c 2)⁻¹ := hc.1 2
  have c5 : c 5 = (c 4)⁻¹ := hc.1 4
  have key := h.prod_map_eq_of_potential (c := c) (g := ![1, c 2]) ?_
  · simpa using key
  · intro d _
    fin_cases d <;> simp [dumbbell, ofTables, c0, c1, c3, c4, c5]

/-- **On the dumbbell a set of faces lies in a disc exactly when it is not the set of all three.**
So the ring between the loops does, though a loop can be contracted only outside it, and so do the
insides of the two loops together, which do not meet. -/
theorem dumbbell_liesInDisc_iff (S : Set (Fin 3)) : dumbbell.LiesInDisc S ↔ S ≠ Set.univ :=
  ⟨fun h hS => not_liesInDisc_univ dumbbell (hS ▸ h), fun hS =>
    liesInDisc_of_forall_isNullHomotopic dumbbell
      (connected_of_parent dumbbell 0 ![0, 0, 1, 2, 3, 4] ![0, 1, 2, 3, 4, 5] (by decide)) hS
      fun _ _ hγ _ => (isNullHomotopic_iff_forall_flat _ _).mpr fun _ _ _ hc =>
        dumbbell_holonomy hc hγ⟩

end Dumbbell

section Waist

/-- A surface of genus two with one vertex: two tori with a hole, the faces `0` and `2` of five
sides, and between them the face `1`, a ring with the two sides `4` and `7` around the waist. -/
def waist : CombinatorialMapB (Fin 12) (Fin 1) (Fin 6) (Fin 3) :=
  ofTables ⟨![4, 3, 1, 0, 6, 2, 10, 5, 7, 11, 9, 8], ![3, 2, 5, 1, 0, 7, 4, 8, 11, 10, 6, 9],
      by decide, by decide⟩
    ⟨![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10], ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10],
      by decide, by decide⟩
    0 ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5] ![0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 2, 2] 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The loop around the waist is the boundary of either torus, so it has trivial product for every
flat function with values in a commutative group. -/
theorem waist_prod_eq_one {G : Type*} [CommGroup G] {c : Fin 12 → G} (hc : waist.IsFlat c) :
    c 4 = 1 := by
  have h := hc.prod_cycle 0 5 [0, 2, 1, 3, 5] (by decide) (by decide)
  have c1 : c 1 = (c 0)⁻¹ := hc.1 0
  have c3 : c 3 = (c 2)⁻¹ := hc.1 2
  have c5 : c 5 = (c 4)⁻¹ := hc.1 4
  simpa [c1, c3, c5, mul_left_comm (c 2)] using h

/-- **The ring around the waist of a surface of genus two does not lie in a disc**, although its
loop bounds: it is the boundary of a torus with a hole, but cannot be contracted. -/
theorem waist_not_liesInDisc : ¬ waist.LiesInDisc {1} := by
  rintro ⟨-, h⟩
  have h1 := h [4] 0 ⟨rfl, rfl⟩ (by decide)
  have h2 := (isNullHomotopic_iff_forall_flat _ _).mp h1 (DihedralGroup 3)
    ![.sr 0, .sr 0, .sr 1, .sr 1, .r 2, .r 1, .r 2, .r 1, .sr 1, .sr 1, .sr 0, .sr 0]
    (isFlat_of_checks waist _ 6 (by decide) (by decide))
  revert h2
  decide

end Waist

section Ring

/-- The theta graph on the torus with two of its edges doubled: the faces `0` and `2` are the
bigons between the copies, with the darts `0, 6` and `2, 8`, and the face `1` has six sides. -/
def doubledThetaTorus : CombinatorialMapB (Fin 10) (Fin 2) (Fin 5) (Fin 3) :=
  ofTables ⟨![1, 2, 3, 4, 0, 8, 5, 9, 7, 6], ![4, 0, 1, 2, 3, 6, 9, 8, 5, 7], by decide, by decide⟩
    ⟨![5, 6, 7, 8, 9, 0, 1, 2, 3, 4], ![5, 6, 7, 8, 9, 0, 1, 2, 3, 4], by decide, by decide⟩
    ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1] ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    ![0, 1, 2, 1, 1, 1, 0, 1, 2, 1] 10
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A closed edge path along the two sides of one bigon has trivial product for every flat
function. -/
theorem doubledThetaTorus_holonomy {G : Type*} [Group G] {c : Fin 10 → G}
    (hc : doubledThetaTorus.IsFlat c) {p : Fin 3} (hp : p ≠ 1) {γ : List (Fin 10)} {v : Fin 2}
    (h : doubledThetaTorus.IsPath γ v v) (hγ : ∀ d ∈ γ, doubledThetaTorus.face d = p ∨
      doubledThetaTorus.face (doubledThetaTorus.flip d) = p) : (γ.map c).prod = 1 := by
  have c0 : c 0 * c 6 = 1 := by simpa using hc.prod_cycle 0 2 [0, 6] (by decide) (by decide)
  have c2 : c 2 * c 8 = 1 := by simpa using hc.prod_cycle 2 2 [2, 8] (by decide) (by decide)
  have e5 : c 5 = (c 0)⁻¹ := hc.1 0
  have e6 : c 6 = (c 0)⁻¹ := eq_inv_of_mul_eq_one_right c0
  have e1 : c 1 = c 0 := by rw [← inv_inv (c 0), ← e6]; exact hc.1 6
  have e7 : c 7 = (c 2)⁻¹ := hc.1 2
  have e8 : c 8 = (c 2)⁻¹ := eq_inv_of_mul_eq_one_right c2
  have e3 : c 3 = c 2 := by rw [← inv_inv (c 2), ← e8]; exact hc.1 8
  have key := h.prod_map_eq_of_potential (c := c) (g := ![1, if p = 0 then c 0 else c 2]) ?_
  · simpa using key
  · intro d hd
    have hface := hγ d hd
    revert hface hp
    fin_cases p <;> fin_cases d <;>
      simp [doubledThetaTorus, ofTables, e1, e3, e5, e6, e7, e8]

/-- **Two bigons that lie in discs one by one need not lie in a disc together**: on the torus they
can form a ring, which contains a loop that neither of them has. -/
theorem doubledThetaTorus_liesInDisc : doubledThetaTorus.LiesInDisc {0} ∧
    doubledThetaTorus.LiesInDisc {2} ∧ ¬ doubledThetaTorus.LiesInDisc {0, 2} := by
  have key (p : Fin 3) (hp : p ≠ 1) : doubledThetaTorus.LiesInDisc {p} :=
    liesInDisc_of_forall_isNullHomotopic doubledThetaTorus
      (connected_of_parent doubledThetaTorus 0 ![0, 0, 1, 2, 3, 0, 1, 2, 5, 7]
        ![0, 1, 2, 3, 4, 1, 2, 3, 2, 4] (by decide))
      (fun h => hp (h ▸ Set.mem_univ (1 : Fin 3) : (1 : Fin 3) ∈ ({p} : Set _)).symm)
      fun _ _ hγ hS => (isNullHomotopic_iff_forall_flat _ _).mpr fun _ _ _ hc =>
        doubledThetaTorus_holonomy hc hp hγ hS
  refine ⟨key 0 (by decide), key 2 (by decide), fun ⟨_, h⟩ => ?_⟩
  have h1 := h [0, 7] 0 ⟨rfl, rfl, rfl⟩ (by decide)
  have h2 := (isNullHomotopic_iff_forall_flat _ _).mp h1 ℤˣ ![-1, -1, 1, 1, 1, -1, -1, 1, 1, 1]
    (isFlat_of_checks doubledThetaTorus _ 7 (by decide) (by decide))
  revert h2
  decide

end Ring

end DiscTest

end CombinatorialMapB
