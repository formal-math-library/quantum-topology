/-
Triangles, pages and slabs of the exterior of a grid diagram, by pairs.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Triples
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Exact
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Rim
import Mathlib.Data.ZMod.Basic

/-!
# Pages and slabs of the exterior, by pairs

A triangle of the exterior is three pairs in order.  A tetrahedron has two rows in its largest
face, and these give its slab; a page consists of the triangles whose faces have one row.  The
triangles in the boundary are sorted by slabs in the same way, and round each slab at most two
triangles of the pages and the boundary meet at an edge.

## Main definitions

* `LowDimensionalTopology.GridJoin.vertexSet`: the vertices with the given pairs.
* `LowDimensionalTopology.GridJoin.tetSlab`, `pageTris`, `bdryTris`, `sphereTris`.

## Main results

* `LowDimensionalTopology.GridJoin.card_sphereTris_le`: at most two at an edge.
-/

open Canon Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n}
  {p q r x y : Finset (Vertex n) × Finset (Vertex n)}

/-- The row of a residue. -/
def rowOf (k : ZMod n) : Fin n :=
  ⟨k.val, ZMod.val_lt k⟩

/-- A residue is that of its row. -/
@[simp]
theorem natCast_rowOf (k : ZMod n) : (((rowOf k).val : ℕ) : ZMod n) = k :=
  ZMod.natCast_zmod_val k

/-- A row is that of its residue. -/
@[simp]
theorem rowOf_natCast (r : Fin n) : rowOf ((r.val : ℕ) : ZMod n) = r :=
  Fin.ext (ZMod.val_natCast_of_lt r.isLt)

/-- Different residues have different rows. -/
theorem rowOf_injective : Function.Injective (rowOf : ZMod n → Fin n) := fun a b h => by
  rw [← natCast_rowOf a, h, natCast_rowOf]

/-- The next residue has the next row. -/
theorem rowOf_add_one (k : ZMod n) : rowOf (k + 1) = rowOf k + 1 := by
  refine Fin.ext ?_
  simp only [rowOf, Fin.val_add, Fin.val_one', ZMod.val_add, ZMod.val_one_eq_one_mod]

/-- The row of a level is that of its residue. -/
theorem rowOfLevel_eq (l : ℤ) : (rowOfLevel l : Fin n) = rowOf (l : ZMod n) := by
  refine Fin.ext (Int.ofNat.inj ?_)
  show ((l % n).toNat : ℤ) = ((l : ZMod n).val : ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg l (Int.natCast_ne_zero.2 (NeZero.ne n))),
    ZMod.val_intCast]

variable (G) in
/-- The vertices with one of the given pairs. -/
noncomputable def vertexSet (S : Finset (Finset (Vertex n) × Finset (Vertex n))) :
    Finset (Fin (exterior G).numVertices) :=
  {v | vertexPair G v ∈ S}

/-- The members of the set of vertices of some pairs. -/
@[simp]
theorem mem_vertexSet {S : Finset (Finset (Vertex n) × Finset (Vertex n))}
    {v : Fin (exterior G).numVertices} : v ∈ vertexSet G S ↔ vertexPair G v ∈ S := by
  simp [vertexSet]

/-- The vertices with the pairs of given vertices are these. -/
theorem vertexSet_image (s : Finset (Fin (exterior G).numVertices)) :
    vertexSet G (s.image (vertexPair G)) = s := by
  ext v
  simp [(vertexPair_injective G).eq_iff]

/-- Pairs are found at their vertices. -/
theorem image_vertexSet {S : Finset (Finset (Vertex n) × Finset (Vertex n))}
    (h : ∀ p ∈ S, IsPair G p) : (vertexSet G S).image (vertexPair G) = S := by
  refine Subset.antisymm (image_subset_iff.2 fun v hv => mem_vertexSet.1 hv) fun p hp => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h p hp
  obtain ⟨v, hv⟩ := exists_halvedPair_eq h₁ h₂ h₃ h₄
  exact mem_image.2 ⟨v, mem_vertexSet.2 (by rwa [show vertexPair G v = p from hv]), hv⟩

/-- As many vertices as pairs. -/
theorem card_vertexSet {S : Finset (Finset (Vertex n) × Finset (Vertex n))}
    (h : ∀ p ∈ S, IsPair G p) : (vertexSet G S).card = S.card := by
  conv_rhs => rw [← image_vertexSet h, card_image_of_injective _ (vertexPair_injective G)]

/-- Sets of pairs are compared at their vertices. -/
theorem vertexSet_subset_iff {S T : Finset (Finset (Vertex n) × Finset (Vertex n))}
    (h : ∀ p ∈ S, IsPair G p) : vertexSet G S ⊆ vertexSet G T ↔ S ⊆ T := by
  refine ⟨fun hST p hp => ?_, fun hST v hv => mem_vertexSet.2 (hST (mem_vertexSet.1 hv))⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 ((image_vertexSet h).symm ▸ hp)
  exact mem_vertexSet.1 (hST hv)

omit [NeZero n] in
/-- Three pairs in order are distinct. -/
theorem card_triple (h₁ : p < q) (h₂ : q < r) : ({p, q, r} : Finset _).card = 3 :=
  card_eq_three.2 ⟨p, q, r, h₁.ne, (h₁.trans h₂).ne, h₂.ne, rfl⟩

/-- Three pairs in order give a face. -/
theorem vertexSet_mem_faces (hp : IsPair G p) (hq : IsPair G q) (hr : IsPair G r) (h₁ : p < q)
    (h₂ : q < r) (hc : r.1 ⊆ p.2) :
    vertexSet G {p, q, r} ∈ (exterior G).complex.faces ∧ (vertexSet G {p, q, r}).card = 3 := by
  have hS : ∀ z ∈ ({p, q, r} : Finset _), IsPair G z := by simp [hp, hq, hr]
  have hcard : (vertexSet G {p, q, r}).card = 3 := (card_vertexSet hS).trans (card_triple h₁ h₂)
  refine ⟨mem_faces_exterior.2 ⟨card_pos.1 (hcard ▸ Nat.succ_pos 2), ?_, fun v hv w hw => ?_⟩,
    hcard⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ -
    simp only [mem_coe, mem_vertexSet, mem_insert, mem_singleton] at hv hw
    rcases hv with e | e | e <;> rcases hw with e' | e' | e' <;>
      simp [e, e', h₁.le, h₂.le, h₁.le.trans h₂.le]
  · simp only [mem_vertexSet, mem_insert, mem_singleton] at hv hw
    have h₁' : (vertexPair G v).1 ⊆ r.1 := by
      rcases hv with e | e | e <;> rw [e]
      exacts [(h₁.trans h₂).le.1, h₂.le.1]
    refine (h₁'.trans hc).trans ?_
    rcases hw with e | e | e <;> rw [e]
    exacts [h₁.le.2, (h₁.trans h₂).le.2]

/-- A face with three vertices is three pairs in order. -/
theorem exists_sorted {F : Finset (Fin (exterior G).numVertices)}
    (hF : F ∈ (exterior G).complex.faces) (h3 : F.card = 3) :
    ∃ p q r, IsPair G p ∧ IsPair G q ∧ IsPair G r ∧ p < q ∧ q < r ∧ r.1 ⊆ p.2 ∧
      F = vertexSet G {p, q, r} := by
  obtain ⟨-, hch, hcr⟩ := mem_faces_exterior.1 hF
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
  have total : ∀ v ∈ ({a, b, c} : Finset _), ∀ w ∈ ({a, b, c} : Finset _), v ≠ w →
      vertexPair G v < vertexPair G w ∨ vertexPair G w < vertexPair G v := fun v hv w hw hne =>
    (hch.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw)).imp
      (fun h => lt_of_le_of_ne h ((vertexPair_injective G).ne hne))
      fun h => lt_of_le_of_ne h ((vertexPair_injective G).ne hne.symm)
  have fin : ∀ u v w : Fin (exterior G).numVertices,
      ({u, v, w} : Finset _) = {a, b, c} → vertexPair G u < vertexPair G v →
      vertexPair G v < vertexPair G w → ∃ p q r, IsPair G p ∧ IsPair G q ∧ IsPair G r ∧ p < q ∧
        q < r ∧ r.1 ⊆ p.2 ∧ ({a, b, c} : Finset _) = vertexSet G {p, q, r} := fun u v w e h₁ h₂ =>
    ⟨_, _, _, isPair_vertexPair G u, isPair_vertexPair G v, isPair_vertexPair G w, h₁, h₂,
      hcr w (e ▸ by simp) u (e ▸ by simp),
      by rw [← vertexSet_image (G := G) {a, b, c}, ← e]; simp⟩
  rcases total a (by simp) b (by simp) hab with h₁ | h₁ <;>
    rcases total b (by simp) c (by simp) hbc with h₂ | h₂ <;>
    rcases total a (by simp) c (by simp) hac with h₃ | h₃
  · exact fin a b c rfl h₁ h₂
  · exact absurd (h₁.trans h₂) h₃.asymm
  · exact fin a c b (by simp [Finset.ext_iff]; tauto) h₃ h₂
  · exact fin c a b (by simp [Finset.ext_iff]; tauto) h₃ h₁
  · exact fin b a c (by simp [Finset.ext_iff]; tauto) h₁ h₃
  · exact fin b c a (by simp [Finset.ext_iff]; tauto) h₂ h₃
  · exact absurd (h₂.trans h₁) h₃.asymm
  · exact fin c b a (by simp [Finset.ext_iff]; tauto) h₂ h₁

/-- The rows of the largest face of a tetrahedron are those of a slab, which has all the others. -/
theorem exists_slab_of_tet {s : Finset (Fin (exterior G).numVertices)}
    (hs : s ∈ (exterior G).tetraComplex.tets) :
    ∃ j : Fin n, (∃ v ∈ s, (vertexPair G v).2.toRight = {j, j + 1}) ∧
      ∀ v ∈ s, (vertexPair G v).2.toRight ⊆ {j, j + 1} := by
  obtain ⟨hsf, h4⟩ : s ∈ (exterior G).complex.faces ∧ s.card = 3 + 1 := by
    simpa [Triangulation.tetraComplex, Triangulation.simplicesOfDim] using hs
  obtain ⟨-, hch, hcr⟩ := mem_faces_exterior.1 hsf
  let f v := (vertexPair G v).1.card + (vertexPair G v).2.card
  have hlt : ∀ v ∈ s, ∀ w ∈ s, v ≠ w →
      (f v < f w ∧ vertexPair G v ≤ vertexPair G w) ∨
        (f w < f v ∧ vertexPair G w ≤ vertexPair G v) := fun v hv w hw hne =>
    (hch.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw)).imp
      (fun h => ⟨pairDims_lt (lt_of_le_of_ne h ((vertexPair_injective G).ne hne)), h⟩)
      fun h => ⟨pairDims_lt (lt_of_le_of_ne h ((vertexPair_injective G).ne hne.symm)), h⟩
  obtain ⟨a, ha, hamin⟩ := s.exists_min_image f (card_pos.1 (by omega))
  obtain ⟨c, hc, hcmax⟩ := s.exists_max_image f (card_pos.1 (by omega))
  have hrange : f a + 3 ≤ f c := by
    have h := card_le_card (show s.image f ⊆ Icc (f a) (f c) from
      image_subset_iff.2 fun v hv => mem_Icc.2 ⟨hamin v hv, hcmax v hv⟩)
    rw [card_image_of_injOn fun v hv w hw e => by_contra fun hne => by
      rcases hlt v hv w hw hne with h | h <;> omega, Nat.card_Icc] at h
    omega
  have htop : ∀ v ∈ s, (vertexPair G v).2 ⊆ (vertexPair G c).2 := fun v hv => by
    rcases eq_or_ne v c with rfl | hne
    · rfl
    · rcases hlt v hv c hc hne with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.2
      · exact absurd (hcmax v hv) h.not_ge
  have hca := (isPair_vertexPair G a).card_snd
  have hcc := (isPair_vertexPair G c).card_fst_le
  have hc3 := (isPair_vertexPair G a).three_le_of_card_fst (isPair_vertexPair G c) (hcr c hc a ha)
  obtain ⟨t, j, hL, hR⟩ := exists_subset_of_mem_joinFaces (isPair_vertexPair G c).2.1
  refine ⟨j, ⟨c, hc, eq_of_subset_of_card_le hR ?_⟩, fun v hv =>
    (toRight_subset_toRight (htop v hv)).trans hR⟩
  refine card_le_two.trans ?_
  by_contra hlt2
  obtain ⟨k, hk⟩ : ∃ k, (vertexPair G c).2.toRight ⊆ {k} := by
    rcases Finset.eq_empty_or_nonempty (vertexPair G c).2.toRight with h | ⟨x, hx⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨x, fun y hy => mem_singleton.2 (card_le_one.1 (by omega) y hy x hx)⟩
  have := card_le_three_of_page (isPair_vertexPair G c).2.1 hk
  simp only [f] at hrange
  omega

open Classical in
variable (G) in
/-- The slab of a tetrahedron: that of the rows of its largest face. -/
noncomputable def tetSlab (s : Finset (Fin (exterior G).numVertices)) : ZMod n :=
  if h : ∃ j : Fin n, ∃ v ∈ s, (vertexPair G v).2.toRight = {j, j + 1} then
    (h.choose.val : ZMod n) else 0

/-- The rows of a tetrahedron are those of its slab, and both occur. -/
theorem rows_tetSlab (hn : 3 ≤ n) {s : Finset (Fin (exterior G).numVertices)}
    (hs : s ∈ (exterior G).tetraComplex.tets) {v : Fin (exterior G).numVertices} (hv : v ∈ s) :
    (vertexPair G v).2.toRight ⊆ {rowOf (tetSlab G s), rowOf (tetSlab G s) + 1} := by
  obtain ⟨j, hj, hall⟩ := exists_slab_of_tet hs
  have h : ∃ j : Fin n, ∃ v ∈ s, (vertexPair G v).2.toRight = {j, j + 1} := ⟨j, hj⟩
  obtain ⟨w, hw, hwj⟩ := h.choose_spec
  obtain rfl : h.choose = j := eq_of_pair_eq hn (eq_of_subset_of_card_le (hwj ▸ hall w hw)
    (by rw [card_pair (add_one_ne hn _).symm, card_pair (add_one_ne hn _).symm]))
  rw [tetSlab, dif_pos h, rowOf_natCast]
  exact hall v hv

/-- A vertex with two rows gives the slab. -/
theorem tetSlab_eq (hn : 3 ≤ n) {s : Finset (Fin (exterior G).numVertices)}
    (hs : s ∈ (exterior G).tetraComplex.tets) {v : Fin (exterior G).numVertices} (hv : v ∈ s)
    {j : Fin n} (hj : (vertexPair G v).2.toRight = {j, j + 1}) :
    tetSlab G s = ((j.val : ℕ) : ZMod n) := by
  rw [← natCast_rowOf (tetSlab G s)]
  refine congrArg (fun r : Fin n => ((r.val : ℕ) : ZMod n)) (eq_of_pair_eq hn ?_).symm
  exact eq_of_subset_of_card_le (hj ▸ rows_tetSlab hn hs hv)
    (by rw [card_pair (add_one_ne hn _).symm, card_pair (add_one_ne hn _).symm])

variable (G) in
/-- The triangles of a page. -/
noncomputable def pageTris (k : ZMod n) : Finset (Finset (Fin (exterior G).numVertices)) :=
  {F ∈ (exterior G).tetraComplex.triangles | ∀ v ∈ F, (vertexPair G v).2.toRight ⊆ {rowOf k}}

variable (G) in
/-- The triangles of the boundary in a slab. -/
noncomputable def bdryTris (j : ZMod n) : Finset (Finset (Fin (exterior G).numVertices)) :=
  {F ∈ (exterior G).tetraComplex.triangles | ∀ v ∈ F, (vertexPair G v).1 ≠ ∅ ∧
    (vertexPair G v).2.toRight ⊆ {rowOf j, rowOf j + 1}}

variable (G) in
/-- The triangles round a slab. -/
noncomputable def sphereTris (j : ZMod n) : Finset (Finset (Fin (exterior G).numVertices)) :=
  pageTris G j ∪ pageTris G (j + 1) ∪ bdryTris G j

/-- Membership of a page. -/
theorem mem_pageTris {k : ZMod n} {F : Finset (Fin (exterior G).numVertices)} :
    F ∈ pageTris G k ↔ F ∈ (exterior G).tetraComplex.triangles ∧
      ∀ v ∈ F, (vertexPair G v).2.toRight ⊆ {rowOf k} := by
  simp [pageTris]

/-- Membership of the boundary in a slab. -/
theorem mem_bdryTris {j : ZMod n} {F : Finset (Fin (exterior G).numVertices)} :
    F ∈ bdryTris G j ↔ F ∈ (exterior G).tetraComplex.triangles ∧ ∀ v ∈ F,
      (vertexPair G v).1 ≠ ∅ ∧ (vertexPair G v).2.toRight ⊆ {rowOf j, rowOf j + 1} := by
  simp [bdryTris]

/-- The triangles round a slab are triangles. -/
theorem sphereTris_subset (j : ZMod n) :
    sphereTris G j ⊆ (exterior G).tetraComplex.triangles :=
  union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)

variable (htri : ∀ F, F ∈ (exterior G).tetraComplex.triangles ↔
  F ∈ (exterior G).complex.faces ∧ F.card = 3)

include htri

/-- A triangle round a slab is three pairs of the kind there. -/
theorem exists_sphereTriple {j : ZMod n} {F : Finset (Fin (exterior G).numVertices)}
    (hF : F ∈ sphereTris G j) :
    ∃ p q r, IsSphereTriple G (rowOf j) p q r ∧ F = vertexSet G {p, q, r} := by
  obtain ⟨hFf, h3⟩ := (htri F).1 (sphereTris_subset j hF)
  obtain ⟨p, q, r, hp, hq, hr, h₁, h₂, hc, rfl⟩ := exists_sorted hFf h3
  refine ⟨p, q, r, ⟨hp, hq, hr, h₁, h₂, hc, ?_⟩, rfl⟩
  have hS : ∀ z ∈ ({p, q, r} : Finset _), IsPair G z := by simp [hp, hq, hr]
  obtain ⟨v, hv, hvp⟩ := mem_image.1 ((image_vertexSet hS).symm ▸ mem_insert_self p {q, r})
  obtain ⟨w, hw, hwr⟩ := mem_image.1 ((image_vertexSet hS).symm ▸
    (by simp : r ∈ ({p, q, r} : Finset _)))
  simp only [sphereTris, mem_union, mem_pageTris, mem_bdryTris] at hF
  rcases hF with (hF | hF) | hF
  · exact .inl ⟨rowOf j, .inl rfl, hwr ▸ hF.2 w hw⟩
  · exact .inl ⟨rowOf j + 1, .inr rfl, hwr ▸ rowOf_add_one j ▸ hF.2 w hw⟩
  · exact .inr ⟨hvp ▸ (hF.2 v hv).1, hwr ▸ (hF.2 w hw).2⟩

/-- A triangle of a page has one row in its largest face and no two vertices of the boundary. -/
theorem exists_pageTriple {k : ZMod n} {F : Finset (Fin (exterior G).numVertices)}
    (hF : F ∈ pageTris G k) :
    ∃ p q r, IsSphereTriple G (rowOf k) p q r ∧ r.2.toRight ⊆ {rowOf k} ∧
      F = vertexSet G {p, q, r} := by
  obtain ⟨p, q, r, h, rfl⟩ := exists_sphereTriple htri (j := k)
    (mem_union_left _ (mem_union_left _ hF))
  refine ⟨p, q, r, h, ?_, rfl⟩
  have hS : ∀ z ∈ ({p, q, r} : Finset _), IsPair G z := by simp [h.pair₁, h.pair₂, h.pair₃]
  obtain ⟨w, hw, hwr⟩ := mem_image.1 ((image_vertexSet hS).symm ▸
    (by simp : r ∈ ({p, q, r} : Finset _)))
  exact hwr ▸ (mem_pageTris.1 hF).2 w hw

/-- Three pairs in a page give one of its triangles. -/
theorem vertexSet_mem_pageTris {k : ZMod n} (hp : IsPair G p) (hq : IsPair G q) (hr : IsPair G r)
    (h₁ : p < q) (h₂ : q < r) (hc : r.1 ⊆ p.2) (hk : r.2.toRight ⊆ {rowOf k}) :
    vertexSet G {p, q, r} ∈ pageTris G k := by
  refine mem_pageTris.2 ⟨(htri _).2 (vertexSet_mem_faces hp hq hr h₁ h₂ hc), fun v hv => ?_⟩
  simp only [mem_vertexSet, mem_insert, mem_singleton] at hv
  refine subset_trans (toRight_subset_toRight ?_) hk
  rcases hv with e | e | e <;> rw [e]
  exacts [(h₁.trans h₂).le.2, h₂.le.2]

/-- Three pairs in the boundary of a slab give one of its triangles. -/
theorem vertexSet_mem_bdryTris {j : ZMod n} (hp : IsPair G p) (hq : IsPair G q) (hr : IsPair G r)
    (h₁ : p < q) (h₂ : q < r) (hc : r.1 ⊆ p.2) (ha : p.1 ≠ ∅)
    (hj : r.2.toRight ⊆ {rowOf j, rowOf j + 1}) :
    vertexSet G {p, q, r} ∈ bdryTris G j := by
  refine mem_bdryTris.2 ⟨(htri _).2 (vertexSet_mem_faces hp hq hr h₁ h₂ hc), fun v hv => ?_⟩
  simp only [mem_vertexSet, mem_insert, mem_singleton] at hv
  rcases hv with e | e | e <;> rw [e]
  · exact ⟨ha, (toRight_subset_toRight (h₁.trans h₂).le.2).trans hj⟩
  · exact ⟨fun e => ha (subset_empty.1 (e ▸ h₁.le.1)), (toRight_subset_toRight h₂.le.2).trans hj⟩
  · exact ⟨fun e => ha (subset_empty.1 (e ▸ (h₁.trans h₂).le.1)), hj⟩

/-- A triangle round a slab at an edge is given by its third pair. -/
theorem exists_third {j : ZMod n} {F : Finset (Fin (exterior G).numVertices)}
    (hF : F ∈ sphereTris G j) (hx : IsPair G x) (hy : IsPair G y) (hxy : x < y)
    (he : vertexSet G {x, y} ⊆ F) :
    ∃ z, IsThird G (rowOf j) x y z ∧ F = vertexSet G {x, y, z} := by
  obtain ⟨p, q, r, h, rfl⟩ := exists_sphereTriple htri hF
  have h' := (vertexSet_subset_iff (G := G) (by simp [hx, hy])).1 he
  have hpq := h.lt₁
  have hqr := h.lt₂
  simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at h'
  obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := h'
  · exact absurd rfl hxy.ne
  · exact ⟨r, .inr (.inr h), rfl⟩
  · exact ⟨q, .inr (.inl h), by rw [pair_comm q y]⟩
  · exact absurd hxy hpq.asymm
  · exact absurd rfl hxy.ne
  · exact ⟨p, .inl h, by rw [insert_comm p x, pair_comm p y]⟩
  · exact absurd hxy (hpq.trans hqr).asymm
  · exact absurd hxy hqr.asymm
  · exact absurd rfl hxy.ne

/-- **At most two triangles round a slab at an edge.** -/
theorem card_sphereTris_le (hn : 3 ≤ n) (j : ZMod n) {e : Finset (Fin (exterior G).numVertices)}
    (he : e.card = 2) : ((sphereTris G j).filter (e ⊆ ·)).card ≤ 2 := by
  classical
  by_cases hne : ((sphereTris G j).filter (e ⊆ ·)).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.1 hne]
  obtain ⟨F₀, hF₀⟩ := hne
  obtain ⟨hF₀, heF⟩ := mem_filter.1 hF₀
  obtain ⟨-, hch, -⟩ := mem_faces_exterior.1 ((htri F₀).1 (sphereTris_subset j hF₀)).1
  obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 he
  obtain ⟨x, y, hx, hy, hxy, hev⟩ : ∃ x y, IsPair G x ∧ IsPair G y ∧ x < y ∧
      ({v, w} : Finset _) = vertexSet G {x, y} := by
    have hv : v ∈ F₀ := heF (mem_insert_self _ _)
    have hw : w ∈ F₀ := heF (mem_insert_of_mem (mem_singleton_self _))
    rcases hch.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw) with h | h
    · exact ⟨_, _, isPair_vertexPair G v, isPair_vertexPair G w,
        lt_of_le_of_ne h ((vertexPair_injective G).ne hvw),
        by rw [← vertexSet_image (G := G) {v, w}]; simp⟩
    · exact ⟨_, _, isPair_vertexPair G w, isPair_vertexPair G v,
        lt_of_le_of_ne h ((vertexPair_injective G).ne hvw.symm),
        by rw [← vertexSet_image (G := G) {v, w}, pair_comm v w]; simp⟩
  obtain ⟨D, hD, hDz⟩ := exists_thirds (j := rowOf j) hn hx hy hxy
  refine (card_le_card (fun F hF => ?_)).trans
    ((card_image_le (f := fun z => vertexSet G {x, y, z})).trans hD)
  obtain ⟨hF, heF'⟩ := mem_filter.1 hF
  obtain ⟨z, hz, rfl⟩ := exists_third htri hF hx hy hxy (hev ▸ heF')
  exact mem_image_of_mem _ (hDz z hz)

end LowDimensionalTopology.GridJoin
