/-
Meridians of the standard rim and the cohomology of the exterior of a grid knot mod two.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedCorridor
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Longitude
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Meridian
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift

/-!
# Meridians of the standard rim

On the exterior of a grid knot an edge function mod two which is even on every triangle is a
multiple of the linking cocycle up to a coboundary.  So it has one total on all boundary cycles
that cross the standard rim once with odd linking number, and there is such a cycle through each
edge crossed by the rim: the circle over an arc crosses it once, and adding the sides of a triangle
of the corridor moves the crossing along.

## Main definitions

* `LowDimensionalTopology.GridJoin.rimMeridians`: the cycles.

## Main results

* `LowDimensionalTopology.GridJoin.hasEqualParity_rimMeridians`, `isExact_exterior`.
* `LowDimensionalTopology.GridJoin.exists_rimMeridian`: one through each edge crossed by the rim.
-/

open Finset Canon
open scoped symmDiff

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Matching.Rim n}

open Classical in
/-- The cycles of boundary edges with odd linking number that cross the rim once. -/
noncomputable def rimMeridians (G : Grid.Diagram n) (R : Matching.Rim n) :
    Finset (Finset (Finset (Fin (exterior G).numVertices))) :=
  {μ | (∀ e ∈ μ, e.card = 2 ∧ (exterior G).tetraComplex.IsBoundaryEdge e) ∧
    (∀ v, ∑ e ∈ μ, (if v ∈ e then (1 : ZMod 2) else 0) = 0) ∧
    (μ ∩ rimEdges G R).card = 1 ∧ ∑ e ∈ μ, linkParity G e = 1}

/-- Membership in the meridians. -/
theorem mem_rimMeridians {μ : Finset (Finset (Fin (exterior G).numVertices))} :
    μ ∈ rimMeridians G R ↔ (∀ e ∈ μ, e.card = 2 ∧ (exterior G).tetraComplex.IsBoundaryEdge e) ∧
      (∀ v, ∑ e ∈ μ, (if v ∈ e then (1 : ZMod 2) else 0) = 0) ∧
      (μ ∩ rimEdges G R).card = 1 ∧ ∑ e ∈ μ, linkParity G e = 1 := by
  simp [rimMeridians]

/-- A sum over a cycle of the totals of a function at the ends of its edges vanishes. -/
theorem sum_ends_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {μ : Finset (Finset V)}
    (h : ∀ v, ∑ e ∈ μ, (if v ∈ e then (1 : ZMod 2) else 0) = 0) (f : V → ZMod 2) :
    ∑ e ∈ μ, ∑ v ∈ e, f v = 0 := by
  calc ∑ e ∈ μ, ∑ v ∈ e, f v = ∑ e ∈ μ, ∑ v, (if v ∈ e then (1 : ZMod 2) else 0) * f v :=
        sum_congr rfl fun e _ => by simp
    _ = ∑ v, (∑ e ∈ μ, (if v ∈ e then (1 : ZMod 2) else 0)) * f v := by
        rw [sum_comm]
        simp only [sum_mul]
    _ = 0 := by simp [h]

/-- The linking cocycle mod two is even on every triangle. -/
theorem sum_linkParity_triangle (hn : 3 ≤ n)
    (hX : IsPLManifoldSet 3 (exterior G).geometricComplex.space)
    {F : Finset (Fin (exterior G).numVertices)} (hF : F ∈ (exterior G).tetraComplex.triangles) :
    ∑ e ∈ F.powersetCard 2, linkParity G e = 0 := by
  obtain ⟨hFf, h3⟩ := (Triangulation.mem_triangles_iff hX).1 hF
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
  have hp : ({a, b, c} : Finset (Fin (exterior G).numVertices)).powersetCard 2 =
      {{a, b}, {b, c}, {a, c}} := by
    ext e
    simp only [mem_powersetCard, card_eq_two, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hsub, x, y, hxy, rfl⟩
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hsub
      rcases hsub.1 with rfl | rfl | rfl <;> rcases hsub.2 with rfl | rfl | rfl <;>
        simp_all [pair_comm]
    · rintro (rfl | rfl | rfl)
      exacts [⟨by simp [insert_subset_iff], a, b, hab, rfl⟩, ⟨by simp, b, c, hbc, rfl⟩,
        ⟨by simp [insert_subset_iff], a, c, hac, rfl⟩]
  have hsub : ∀ x y, x ∈ ({a, b, c} : Finset (Fin (exterior G).numVertices)) →
      y ∈ ({a, b, c} : Finset (Fin (exterior G).numVertices)) →
      ({x, y} : Finset _) ∈ (exterior G).complex.faces := fun x y hx hy =>
    ((exterior G).complex.isRelLowerSet_faces hFf).2
      (insert_subset hx (singleton_subset_iff.2 hy)) (insert_nonempty _ _)
  have n₁ : ({a, b} : Finset (Fin (exterior G).numVertices)) ≠ {b, c} := fun e => by
    simpa [hab, hac] using Finset.ext_iff.1 e a
  have n₂ : ({a, b} : Finset (Fin (exterior G).numVertices)) ≠ {a, c} := fun e => by
    simpa [hab.symm, hbc] using Finset.ext_iff.1 e b
  have n₃ : ({b, c} : Finset (Fin (exterior G).numVertices)) ≠ {a, c} := fun e => by
    simpa [hab.symm, hbc] using Finset.ext_iff.1 e b
  rw [hp, sum_insert (by simp [n₁, n₂]), sum_insert (by simp [n₃]), sum_singleton,
    linkParity_pair hn (hsub a b (by simp) (by simp)),
    linkParity_pair hn (hsub b c (by simp) (by simp)),
    linkParity_pair hn (hsub a c (by simp) (by simp)),
    linkValue_add (a := a) (b := b) (c := c) hn hFf (by simp) (by simp) (by simp), Int.cast_add]
  generalize (linkValue G a b : ZMod 2) = p
  generalize (linkValue G b c : ZMod 2) = q
  revert p q
  decide

open Classical in
/-- The circle over the arc at an `O` is a meridian of the rim. -/
theorem exists_circle_meridian (hn : 3 ≤ n)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    (hR : R.IsRimOf G) (c : Fin n) {x : Fin 8 → Fin (exterior G).numVertices}
    (hinj : Function.Injective x)
    (hx : ∀ i, vertexPair G (x i) = ({.inl c, .inr (G.O c)}, meridianFace G c i)) :
    univ.image (fun i => ({x i, x (i + 1)} : Finset _)) ∈ rimMeridians G R := by
  have hX := isPLManifoldSet_exterior G e
  have hi1 : ∀ i : Fin 8, i ≠ i + 1 := by decide
  have einj : Function.Injective fun i => ({x i, x (i + 1)} : Finset _) := fun i j h => by
    have key : ∀ i j : Fin 8, (i = j ∨ i = j + 1) → (i + 1 = j ∨ i + 1 = j + 1) → i = j := by decide
    refine key i j ?_ ?_
    · simpa [hinj.eq_iff] using (Finset.ext_iff.1 h (x i)).1 (mem_insert_self _ _)
    · simpa [hinj.eq_iff] using
        (Finset.ext_iff.1 h (x (i + 1))).1 (mem_insert_of_mem (mem_singleton_self _))
  refine mem_rimMeridians.2 ⟨fun d hd => ?_, fun v => ?_, ?_, ?_⟩
  · -- a triangle at the edge, with its column alone as the first member of the third vertex
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    have key : ∀ a b, meridianFace G c a ⊆ meridianFace G c b → a ≠ b →
        ({x a, x b} : Finset _).card = 2 ∧
          (exterior G).tetraComplex.IsBoundaryEdge {x a, x b} := fun a b h hne => by
      obtain ⟨z, hz⟩ : ∃ z : Fin (exterior G).numVertices,
          vertexPair G z = ({.inl c}, meridianFace G c a) :=
        exists_halvedPair_eq (.inr (singleton_mem_arcFaces G _))
          (meridianFace_spec (G := G) hn c a).1.1 (meridianFace_spec (G := G) hn c a).1.2
          (singleton_subset_iff.2 ((meridianFace_spec (G := G) hn c a).2 (mem_insert_self _ _)))
      have hzx : ∀ j, z ≠ x j := fun j e' => by
        have := congrArg Prod.fst ((hz.symm.trans (e' ▸ rfl)).trans (hx j))
        simpa using (Finset.ext_iff.1 this (.inr (G.O c))).2 (by simp)
      have hface : ({z, x a, x b} : Finset _) ∈ (exterior G).complex.faces := mem_faces_of_le
        (by rw [hz, hx]; exact ⟨singleton_subset_iff.2 (mem_insert_self _ _), le_rfl⟩)
        (by rw [hx, hx]; exact ⟨le_rfl, h⟩)
        (by rw [hz, hx]; exact (meridianFace_spec hn c a).2)
      have hF : (exterior G).tetraComplex.IsBoundaryTriangle {z, x a, x b} :=
        (isBoundaryTriangle_exterior_iff G e).2
          ⟨(Triangulation.mem_triangles_iff hX).2 ⟨hface, by
            rw [card_insert_of_notMem (by simp [hzx a, hzx b]), card_pair (hinj.ne hne)]⟩,
          by simp [hz, hx]⟩
      exact ⟨card_pair (hinj.ne hne), _, mem_filter.2 ⟨hF.1, subset_insert _ _⟩, hF⟩
    rcases meridianFace_comparable (G := G) c i with h | h
    · exact key _ _ h (hi1 i)
    · rw [pair_comm]
      exact key _ _ h (hi1 i).symm
  · rw [sum_image fun a _ b _ h => einj h]
    by_cases hv : ∃ j, v = x j
    · obtain ⟨j, rfl⟩ := hv
      simp only [mem_insert, mem_singleton, hinj.eq_iff]
      revert j
      decide
    · push Not at hv
      exact sum_eq_zero fun i _ => if_neg (by simp [hv i, hv (i + 1)])
  · -- only the edge from the slab at the arc to the gap on its right
    have hup : ∀ i j, meridianFace G c i ⊆ meridianFace G c j →
        vertexPair G (x i) ≤ vertexPair G (x j) := fun i j h => by
      rw [hx, hx]
      exact ⟨le_rfl, h⟩
    have hrow : rowOfLevel (R.hi c - 1) = (rowOfLevel (R.hi c) : Fin n) - 1 := by
      rw [eq_sub_iff_add_eq, ← rowOfLevel_add_one, sub_add_cancel]
    have harc : ({.inl c, .inr (G.O c)} : Finset (Vertex n)) ≠ {.inl c} := fun h => by
      simpa using (Finset.ext_iff.1 h (.inr (G.O c))).1 (by simp)
    -- the spine vertices of the circle
    have hspine : ∀ j C, IsSpine G R (vertexPair G (x j)) C → C = {sideGap G R c} ∧
        ((rowOfLevel (R.lo c) = G.O c ∧
            meridianFace G c j = insert (.inl c) (slabFace (G.O c))) ∨
          (rowOfLevel (R.hi c) = G.O c ∧
            meridianFace G c j = insert (.inl c) (slabFace (G.O c - 1)))) := by
      intro j C h
      rw [hx j] at h
      generalize hp₁ : ({.inl c, .inr (G.O c)} : Finset (Vertex n)) = p₁ at h
      generalize hp₂ : meridianFace G c j = p₂ at h ⊢
      cases h with
      | page s l => simpa using (Finset.ext_iff.1 hp₁ (.inr (G.O c))).1 (by simp)
      | slab s l => simpa using (Finset.ext_iff.1 hp₁ (.inr (G.O c))).1 (by simp)
      | startRow s => simpa using (Finset.ext_iff.1 hp₁ (.inl c)).1 (by simp)
      | stopRow s => simpa using (Finset.ext_iff.1 hp₁ (.inl c)).1 (by simp)
      | startMiddle s => simpa using (Finset.ext_iff.1 hp₁ (.inl c)).1 (by simp)
      | stopMiddle s => simpa using (Finset.ext_iff.1 hp₁ (.inl c)).1 (by simp)
      | startArc s =>
        obtain rfl : c = s := by simpa using (Finset.ext_iff.1 hp₁ (.inl c)).1 (by simp)
        have hk : rowOfLevel (R.lo c) = G.O c := by
          simpa [eq_comm] using (Finset.ext_iff.1 hp₁ (.inr (G.O c))).1 (by simp)
        exact ⟨rfl, .inl ⟨hk, by rw [hk]⟩⟩
      | stopArc s =>
        obtain rfl : c = s := by simpa using (Finset.ext_iff.1 hp₁ (.inl c)).1 (by simp)
        have hk : rowOfLevel (R.hi c) = G.O c := by
          simpa [eq_comm] using (Finset.ext_iff.1 hp₁ (.inr (G.O c))).1 (by simp)
        exact ⟨rfl, .inr ⟨hk, by rw [hrow, hk]⟩⟩
    have hexcl : rowOfLevel (R.lo c) = G.O c → (rowOfLevel (R.hi c) : Fin n) ≠ G.O c :=
      fun h h' => by
      rcases rows_rim hR c with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact G.O_ne_X c (h'.symm.trans e₂)
      · exact G.O_ne_X c (h.symm.trans e₁)
    -- the two vertices of an edge of the rim on the circle are determined
    have hdet : ∀ i i', IsRightOf G R (x i) (x i') → ∀ j j', IsRightOf G R (x j) (x j') →
        i = j ∧ i' = j' := by
      intro i i' hi j j' hj
      obtain ⟨hfi, -, C, hCi, hgi⟩ := hi
      obtain ⟨hfj, -, D, hDj, hgj⟩ := hj
      obtain ⟨rfl, hi'⟩ := hspine i C hCi
      obtain ⟨rfl, hj'⟩ := hspine j D hDj
      have hij : meridianFace G c i = meridianFace G c j := by
        rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨a', b'⟩ | ⟨a', b'⟩
        · rw [b, b']
        · exact absurd a' (hexcl a)
        · exact absurd a (hexcl a')
        · rw [b, b']
      refine ⟨meridianFace_injective (G := G) hn c hij, meridianFace_injective (G := G) hn c ?_⟩
      -- the gap with the slab
      have hsq : ∀ k k', IsSpine G R (vertexPair G (x k)) {sideGap G R c} →
          ({x k, x k'} : Finset _) ∈ (exterior G).complex.faces →
          IsInGaps {sideGap G R c} (vertexPair G (x k')).2 →
          (meridianFace G c k').toLeft = {sideGap G R c, sideGap G R c + 1} ∧
            (meridianFace G c k).toRight ⊆ (meridianFace G c k').toRight := by
        intro k k' hk hf hg
        obtain ⟨hle, -, -⟩ := le_or_le_of_face hf
        have hkk := hk.le_of_isInGaps hR hg hle
        rw [hx, hx] at hkk
        rw [hx] at hg
        refine ⟨?_, toRight_subset_toRight hkk.2⟩
        rcases hg with ⟨a, ha, h⟩ | ⟨a, ha, ha', -⟩
        · rwa [mem_singleton.1 ha] at h
        · rw [mem_singleton] at ha ha'
          rw [ha] at ha'
          exact absurd (sub_eq_iff_eq_add.1 ha').symm (add_one_ne hn _)
      obtain ⟨l₁, r₁⟩ := hsq i i' hCi hfi hgi
      obtain ⟨l₂, r₂⟩ := hsq j j' hDj hfj hgj
      rw [hij] at r₁
      have hcard : ∀ k, (meridianFace G c k).toRight.card ≤ 2 := fun k => by
        rw [(meridianFace_data hn c k).2.2.2]
        revert k
        decide
      have h2 : (meridianFace G c j).toRight.card = 2 := by
        obtain ⟨k, hk⟩ : ∃ k, meridianFace G c j = insert (.inl c) (slabFace k) := by
          rcases hj' with ⟨-, b⟩ | ⟨-, b⟩ <;> exact ⟨_, b⟩
        rw [hk, show (insert (Sum.inl c) (slabFace k) : Finset (Vertex n)).toRight = {k, k + 1} by
          ext a; simp [slabFace, eq_comm], card_pair (add_one_ne hn k).symm]
      rw [← toLeft_disjSum_toRight (u := meridianFace G c i'),
        ← toLeft_disjSum_toRight (u := meridianFace G c j'), l₁, l₂,
        ← eq_of_subset_of_card_le r₁ (h2 ▸ hcard i'), ← eq_of_subset_of_card_le r₂ (h2 ▸ hcard j')]
    -- there is one
    obtain ⟨i, i', hmem, hadj⟩ : ∃ i i', ({x i, x i'} : Finset _) ∈ rimEdges G R ∧
        (i' = i + 1 ∨ i = i' + 1) := by
      rcases rows_rim hR c with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · have hg : sideGap G R c = c - 1 := if_neg (by rw [e₁]; exact G.O_ne_X c)
        refine ⟨0, 7, (IsSpine.mem_rimEdges hR (C := {sideGap G R c}) ?_
          (hup 0 7 (meridianFace_subset c 0 (.inl rfl)).2) (by rw [hx, hx]; exact
            (meridianFace_spec hn c 0).2) ?_).1, .inr (by decide)⟩
        · rw [hx]
          have h := IsSpine.startArc (G := G) (R := R) c
          rw [e₁] at h
          simpa [meridianFace] using h
        · rw [hx]
          exact .inl ⟨_, mem_singleton_self _, by simp [meridianFace, toLeft_squareFace, hg]⟩
      · have hg : sideGap G R c = c := if_pos e₁
        refine ⟨4, 3, (IsSpine.mem_rimEdges hR (C := {sideGap G R c}) ?_
          (hup 4 3 (meridianFace_subset c 4 (.inr (.inr (.inl rfl)))).2) (by rw [hx, hx]; exact
            (meridianFace_spec hn c 4).2) ?_).1, .inr (by decide)⟩
        · rw [hx]
          have h := IsSpine.stopArc (G := G) (R := R) c
          rw [hrow, e₂] at h
          simpa [meridianFace] using h
        · rw [hx]
          exact .inl ⟨_, mem_singleton_self _, by simp [meridianFace, toLeft_squareFace, hg]⟩
    have horient : ∀ a b, ({x a, x b} : Finset _) ∈ rimEdges G R →
        IsRightOf G R (x a) (x b) ∨ IsRightOf G R (x b) (x a) := fun a b h => by
      obtain ⟨v, w, hvw, -, hr⟩ := GridJoin.mem_rimEdges.1 h
      have hv : v = x a ∨ v = x b := by simpa using (Finset.ext_iff.1 hvw v).2 (by simp)
      have hw : w = x a ∨ w = x b := by simpa using (Finset.ext_iff.1 hvw w).2 (by simp)
      have ha : x a = v ∨ x a = w := by simpa using (Finset.ext_iff.1 hvw (x a)).1 (by simp)
      have hb : x b = v ∨ x b = w := by simpa using (Finset.ext_iff.1 hvw (x b)).1 (by simp)
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
    refine card_eq_one.2 ⟨{x i, x i'}, eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨?_, hmem⟩,
      fun d hd => ?_⟩⟩
    · rcases hadj with rfl | rfl
      · exact mem_image_of_mem _ (mem_univ _)
      · rw [pair_comm]
        exact mem_image_of_mem (fun i => ({x i, x (i + 1)} : Finset _)) (mem_univ i')
    · obtain ⟨hd₁, hd₂⟩ := mem_inter.1 hd
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd₁
      rcases horient _ _ hd₂ with hd' | hd' <;> rcases horient _ _ hmem with hm | hm <;>
        obtain ⟨h₁, h₂⟩ := hdet _ _ hd' _ _ hm
      · rw [h₂, h₁]
      · rw [h₂, h₁, pair_comm]
      · rw [h₁, h₂, pair_comm]
      · rw [h₁, h₂]
  · rw [sum_image fun a _ b _ h => einj h, sum_congr rfl fun i _ => linkParity_pair hn
      (meridian_edge_mem c hx i), ← Int.cast_sum, sum_meridian_linkValue hn c hx, Int.cast_one]

/-- A sum mod two over the difference of two sets is the sum over both. -/
theorem sum_symmDiff_zmod {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ZMod 2) :
    ∑ a ∈ s ∆ t, f a = ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  rw [symmDiff_def, sup_eq_union, sum_union disjoint_sdiff_sdiff, ← sum_sdiff (inter_subset_left :
    s ∩ t ⊆ s), ← sum_sdiff (inter_subset_right : s ∩ t ⊆ t), sdiff_inter_self_left,
    sdiff_inter_self_right]
  generalize ∑ a ∈ s \ t, f a = p
  generalize ∑ a ∈ t \ s, f a = q
  generalize ∑ a ∈ s ∩ t, f a = r
  revert p q r
  decide

open Classical in
/-- **Each edge crossed by the rim lies on a meridian.** -/
theorem exists_rimMeridian (hn : 3 ≤ n)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    (hR : R.IsRimOf G)
    (hknot : R.IsKnot) {d : Finset (Fin (exterior G).numVertices)} (hd : d ∈ rimEdges G R) :
    ∃ μ ∈ rimMeridians G R, d ∈ μ := by
  have : Nonempty (Fin (exterior G).numVertices) :=
    let ⟨v, _⟩ := GridJoin.mem_rimEdges.1 hd; ⟨v⟩
  have hC := isCorridor_rimEdges e hR hknot
  obtain ⟨x, hinj, hx⟩ := exists_meridian (G := G) hn 0
  have h₀ := exists_circle_meridian hn e hR 0 hinj hx
  obtain ⟨d₀, hd₀⟩ := card_eq_one.1 (mem_rimMeridians.1 h₀).2.2.1
  obtain ⟨hd₀μ, hd₀E⟩ := mem_inter.1 (hd₀.symm ▸ mem_singleton_self d₀)
  let f : Finset (Fin (exterior G).numVertices) → Bool :=
    fun a => decide (∃ μ ∈ rimMeridians G R, a ∈ μ)
  suffices h : f d = true by simpa [f] using h
  rw [hC.connected f (fun F hF a ha haF b hb hbF => ?_) d hd d₀ hd₀E]
  · simpa [f] using ⟨_, h₀, hd₀μ⟩
  -- the crossing moves over a triangle
  suffices h : ∀ a ∈ rimEdges G R, a ⊆ F → ∀ b ∈ rimEdges G R, b ⊆ F →
      (∃ μ ∈ rimMeridians G R, a ∈ μ) → ∃ μ ∈ rimMeridians G R, b ∈ μ from
    decide_eq_decide.2 ⟨h a ha haF b hb hbF, h b hb hbF a ha haF⟩
  rintro a ha haF b hb hbF ⟨μ, hμ, haμ⟩
  rcases eq_or_ne b a with rfl | hne
  · exact ⟨μ, hμ, haμ⟩
  obtain ⟨hbd, heven, hone, hlink⟩ := mem_rimMeridians.1 hμ
  have honly : ∀ a' ∈ rimEdges G R, a' ∈ μ → a' = a := fun a' h₁ h₂ =>
    card_le_one.1 hone.le a' (mem_inter.2 ⟨h₂, h₁⟩) a (mem_inter.2 ⟨haμ, ha⟩)
  have hside : ∀ {s}, s ∈ F.powersetCard 2 → s ⊆ F := fun h => (mem_powersetCard.1 h).1
  have hF₂ : ∀ {s}, s ∈ rimEdges G R → s ⊆ F → s ∈ F.powersetCard 2 := fun h h' =>
    mem_powersetCard.2 ⟨h', hC.card_eq_two _ h⟩
  refine ⟨μ ∆ F.powersetCard 2, mem_rimMeridians.2 ⟨fun s hs => ?_, fun v => ?_, ?_, ?_⟩,
    mem_symmDiff.2 (.inr ⟨hF₂ hb hbF, fun h => hne (honly b hb h)⟩)⟩
  · rcases mem_symmDiff.1 hs with ⟨h, -⟩ | ⟨h, -⟩
    · exact hbd s h
    · exact ⟨(mem_powersetCard.1 h).2, F, mem_filter.2 ⟨hF.1, hside h⟩, hF⟩
  · rw [sum_symmDiff_zmod, heven v, zero_add]
    obtain ⟨a', b', c', h₁, h₂, h₃, rfl⟩ :=
      card_eq_three.1 (TetraComplex.card_of_mem_triangles hF.1)
    rw [sum_boole]
    by_cases hv : v ∈ ({a', b', c'} : Finset _)
    · have : {s ∈ ({a', b', c'} : Finset _).powersetCard 2 | v ∈ s} =
          (({a', b', c'} : Finset (Fin (exterior G).numVertices)).erase v).image
            fun u => {v, u} := by
        ext s
        simp only [mem_filter, mem_powersetCard, Finset.mem_image, mem_erase]
        constructor
        · rintro ⟨⟨hs, hcard⟩, hvs⟩
          obtain ⟨u, hu⟩ := card_eq_one.1 (show (s.erase v).card = 1 by
            rw [card_erase_of_mem hvs, hcard])
          have hus : u ∈ s.erase v := hu.symm ▸ mem_singleton_self u
          exact ⟨u, ⟨(mem_erase.1 hus).1, hs (mem_erase.1 hus).2⟩, by rw [← hu, insert_erase hvs]⟩
        · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
          exact ⟨⟨insert_subset hv (singleton_subset_iff.2 hu'), card_pair hu.symm⟩,
            mem_insert_self _ _⟩
      rw [this, card_image_of_injOn, card_erase_of_mem hv, card_insert_of_notMem (by simp [h₁, h₂]),
        card_pair h₃]
      · rfl
      · intro u hu u' hu' h
        simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hu hu'
        simpa [hu.2] using (Finset.ext_iff.1 h u).1 (by simp)
    · rw [filter_eq_empty_iff.2 fun s hs h => hv ((mem_powersetCard.1 hs).1 h), card_empty,
        Nat.cast_zero]
  · refine card_eq_one.2 ⟨b, eq_singleton_iff_unique_mem.2 ⟨mem_inter.2
      ⟨mem_symmDiff.2 (.inr ⟨hF₂ hb hbF, fun h => hne (honly b hb h)⟩), hb⟩, fun s hs => ?_⟩⟩
    obtain ⟨hs, hsE⟩ := mem_inter.1 hs
    rcases mem_symmDiff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain rfl := honly s hsE h
      exact absurd (hF₂ hsE haF) h'
    · exact hC.other_unique F hF a ha haF b hb hbF hne s hsE (hside h) fun e => h' (e ▸ haμ)
  · rw [sum_symmDiff_zmod, hlink, sum_linkParity_triangle hn (isPLManifoldSet_exterior G e) hF.1,
      add_zero]

/-- **The exterior of a grid knot is exact.** -/
theorem isExact_exterior (hn : 3 ≤ n)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    (hR : R.IsRimOf G)
    (hknot : ∀ a b, G.next.SameCycle a b) : (exterior G).tetraComplex.IsExact := fun m hm h0 => by
  have hpure := fun s hs =>
    Triangulation.exists_tet_superset (T := exterior G) (s := s) (isPLManifoldSet_exterior G e) hs
  obtain ⟨x, hinj, hx⟩ := exists_meridian (G := G) hn 0
  refine exists_potential_exterior hpure hn hknot hm (c₀ := 0) ?_
  rw [← sum_meridian_eq_dualSum hpure hn hm 0 hx]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨t, ht, hsub⟩ := hpure _ (meridian_edge_mem 0 hx i)
  exact h0 _ ((exterior G).tetraComplex.mem_edges.2 ⟨t, ht, hsub,
    card_pair (hinj.ne ((by decide : ∀ i : Fin 8, i ≠ i + 1) i))⟩)
    ((mem_rimMeridians.1 (exists_circle_meridian hn e hR 0 hinj hx)).1 _
      (Finset.mem_image_of_mem _ (mem_univ i))).2

/-- **Even edge functions have one total on all meridians of the rim.** -/
theorem hasEqualParity_rimMeridians (hn : 3 ≤ n)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    (hknot : ∀ a b, G.next.SameCycle a b) :
    (exterior G).tetraComplex.HasEqualParity (rimMeridians G R) := by
  have hX := isPLManifoldSet_exterior G e
  have hpure := fun s hs => Triangulation.exists_tet_superset (T := exterior G) (s := s) hX hs
  have hedge' : ∀ μ ∈ rimMeridians G R, ∀ d ∈ μ, d ∈ (exterior G).tetraComplex.edges :=
    fun μ hμ d hd => by
      obtain ⟨hd2, F, hF, -⟩ := (mem_rimMeridians.1 hμ).1 d hd
      obtain ⟨t, ht, hFt, -⟩ := (exterior G).tetraComplex.mem_triangles.1 (mem_filter.1 hF).1
      exact (exterior G).tetraComplex.mem_edges.2 ⟨t, ht, (mem_filter.1 hF).2.trans hFt, hd2⟩
  refine ⟨hedge', fun μ hμ d hd => ?_, fun m hm μ hμ μ' hμ' => ?_⟩
  · obtain ⟨-, F, hF, hF'⟩ := (mem_rimMeridians.1 hμ).1 d hd
    exact ⟨F, hF, hF'.2⟩
  obtain ⟨x, -, hx⟩ := exists_meridian (G := G) hn 0
  -- change by the linking cocycle to kill the value on the circle
  let ε := ∑ i, m {x i, x (i + 1)}
  have hm' : ∀ F ∈ (exterior G).tetraComplex.triangles,
      ∑ d ∈ F.powersetCard 2, (m d + ε * linkParity G d) = 0 := fun F hF => by
    rw [sum_add_distrib, ← mul_sum, hm F hF, sum_linkParity_triangle hn hX hF]
    simp
  obtain ⟨f, hf⟩ := exists_potential_exterior hpure hn hknot hm' (c₀ := 0) (by
    rw [← sum_meridian_eq_dualSum hpure hn hm' 0 hx, sum_add_distrib, ← mul_sum,
      sum_congr rfl fun i _ => linkParity_pair hn (meridian_edge_mem 0 hx i), ← Int.cast_sum,
      sum_meridian_linkValue hn 0 hx, Int.cast_one, mul_one]
    exact CharTwo.add_self_eq_zero ε)
  have key : ∀ ν ∈ rimMeridians G R, ∑ d ∈ ν, m d = ε := fun ν hν => by
    obtain ⟨-, heven, -, hlink⟩ := mem_rimMeridians.1 hν
    have h := sum_ends_eq_zero heven f
    rw [← sum_congr rfl fun d hd => hf d (hedge' ν hν d hd), sum_add_distrib, ← mul_sum, hlink,
      mul_one] at h
    exact CharTwo.add_eq_zero.1 h
  rw [key μ hμ, key μ' hμ']


/-- **Exactness and meridians of equal parity.**  The two inputs from cohomology for a vertex
pattern with the standard rim of a grid knot. -/
theorem exists_parity_exterior (hn : 3 ≤ n) (hR : R.IsRimOf G) (hknot : R.IsKnot)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n)) :
    (exterior G).tetraComplex.IsExact ∧
      ∃ M : Finset (Finset (Finset (Fin (exterior G).numVertices))),
        (exterior G).tetraComplex.HasEqualParity M ∧ M.Nonempty ∧
        (∀ μ ∈ M, (μ ∩ rimEdges G R).card = 1) ∧ ∀ d ∈ rimEdges G R, ∃ μ ∈ M, d ∈ μ := by
  have hcyc := sameCycle_next hR hknot
  obtain ⟨x, hinj, hx⟩ := exists_meridian (G := G) hn 0
  exact ⟨isExact_exterior hn e hR hcyc, rimMeridians G R,
    hasEqualParity_rimMeridians hn e hcyc, ⟨_, exists_circle_meridian hn e hR 0 hinj hx⟩,
    fun μ hμ => (mem_rimMeridians.1 hμ).2.2.1, fun d hd => exists_rimMeridian hn e hR hknot hd⟩

end LowDimensionalTopology.GridJoin
