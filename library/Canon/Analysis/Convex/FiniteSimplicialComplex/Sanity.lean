import Canon.Analysis.Convex.FiniteSimplicialComplex
import Canon.Combinatorics.FiniteSimplicialComplex
import Canon.Lemmas.Analysis.Convex.NatPointsComplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.StdBasis

namespace Geometry.FiniteSimplicialComplex

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The simplices of the source and the two requirements -/

/-- Every member of the collection is a simplex of the source: finitely many points `p` such
that the differences `p - p₁` from one of them are linearly independent. -/
theorem exists_linearIndependent_of_mem (K : FiniteSimplicialComplex E) {σ : Finset E}
    (hσ : σ ∈ K.simplices) :
    ∃ p₁ : σ, LinearIndependent ℝ fun p : {p : σ // p ≠ p₁} => ((p : σ) : E) - p₁ := by
  obtain ⟨p₁, hp₁⟩ := K.nonempty_of_mem σ hσ
  exact ⟨⟨p₁, hp₁⟩, (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨p₁, hp₁⟩ : σ)).1
    (K.affineIndependent_of_mem σ hσ)⟩

/-- Requirement (2) in the form of Mathlib: two simplices of a complex meet in the convex hull
of the vertices that they share (which is empty if they share none). -/
theorem convexHull_inter_convexHull (K : FiniteSimplicialComplex E) {σ τ : Finset E}
    (hσ : σ ∈ K.simplices) (hτ : τ ∈ K.simplices) :
    convexHull ℝ (σ : Set E) ∩ convexHull ℝ (τ : Set E) = convexHull ℝ ((σ : Set E) ∩ τ) := by
  have hge : convexHull ℝ ((σ : Set E) ∩ τ) ⊆ convexHull ℝ (σ : Set E) ∩ convexHull ℝ (τ : Set E) :=
    subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)
  rcases K.inter_eq σ hσ τ hτ with h | ⟨ρ, -, hρσ, hρτ, h⟩
  · rw [h] at hge ⊢
    exact (subset_empty_iff.1 hge).symm
  · refine Subset.antisymm ?_ hge
    rw [h]
    exact convexHull_mono (subset_inter (Finset.coe_subset.2 hρσ) (Finset.coe_subset.2 hρτ))

/-- A simplicial complex is determined by its simplices. -/
theorem eq_of_simplices_eq {K L : FiniteSimplicialComplex E} (h : K.simplices = L.simplices) :
    K = L := by
  cases K
  cases L
  cases h
  rfl

/-- Conversely, a finite collection of nonempty affinely independent vertex sets that contains
the faces of its members, and in which two members meet inside the convex hull of their common
vertices, is the collection of simplices of a simplicial complex. -/
theorem exists_simplices_eq (F : Finset (Finset E)) (hne : ∀ s ∈ F, s.Nonempty)
    (hind : ∀ s ∈ F, AffineIndependent ℝ ((↑) : s → E))
    (hface : ∀ s ∈ F, ∀ t : Finset E, t ⊆ s → t.Nonempty → t ∈ F)
    (hinter : ∀ s ∈ F, ∀ t ∈ F, convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ t)) :
    ∃ K : FiniteSimplicialComplex E, K.simplices = F := by
  classical
  refine ⟨⟨F, hne, hind, hface, fun s hs t ht => ?_⟩, rfl⟩
  have heq : convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact Subset.antisymm (hinter s hs t ht)
      (subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
  rcases (s ∩ t).eq_empty_or_nonempty with h | h
  · left
    rw [heq, h, Finset.coe_empty, convexHull_empty]
  · exact Or.inr ⟨s ∩ t, hface s hs _ Finset.inter_subset_left h, Finset.inter_subset_left,
      Finset.inter_subset_right, heq⟩

/-! ### The link with Mathlib's geometric simplicial complexes -/

/-- Link: a simplicial complex is one of Mathlib's geometric simplicial complexes over `ℝ`, with
the same simplices as faces. -/
def toSimplicialComplex (K : FiniteSimplicialComplex E) : SimplicialComplex ℝ E where
  faces := (K.simplices : Set (Finset E))
  isRelLowerSet_faces := fun s hs =>
    ⟨K.nonempty_of_mem s hs, fun _ hts ht => K.face_mem s hs _ hts ht⟩
  indep := fun {s} hs => K.affineIndependent_of_mem s hs
  inter_subset_convexHull := fun {_ _} hs ht => (K.convexHull_inter_convexHull hs ht).subset

/-- Link: the geometric simplicial complexes of Mathlib that come from a simplicial complex are
those with finitely many faces, and each comes from exactly one. -/
theorem existsUnique_toSimplicialComplex_eq_iff (L : SimplicialComplex ℝ E) :
    (∃! K : FiniteSimplicialComplex E, K.toSimplicialComplex = L) ↔ L.faces.Finite := by
  constructor
  · rintro ⟨K, rfl, -⟩
    exact K.simplices.finite_toSet
  · intro hL
    obtain ⟨K, hK⟩ := exists_simplices_eq hL.toFinset
      (fun s hs => L.nonempty_of_mem_faces (hL.mem_toFinset.1 hs))
      (fun s hs => L.indep (hL.mem_toFinset.1 hs))
      (fun s hs t hts ht => hL.mem_toFinset.2 (L.down_closed (hL.mem_toFinset.1 hs) hts ht))
      (fun s hs t ht => L.inter_subset_convexHull (hL.mem_toFinset.1 hs) (hL.mem_toFinset.1 ht))
    have hKL : K.toSimplicialComplex = L := by
      refine SimplicialComplex.ext ?_
      change (K.simplices : Set (Finset E)) = L.faces
      rw [hK, hL.coe_toFinset]
    refine ⟨K, hKL, fun K' hK' => eq_of_simplices_eq (Finset.coe_injective ?_)⟩
    change K'.toSimplicialComplex.faces = K.toSimplicialComplex.faces
    rw [hK', hKL]

/-! ### First properties -/

/-- Property: a simplicial complex has finitely many vertices. -/
theorem finite_vertices (K : FiniteSimplicialComplex E) :
    (⋃ σ ∈ K.simplices, (σ : Set E)).Finite :=
  K.simplices.finite_toSet.biUnion fun s _ => s.finite_toSet

/-- Property: the underlying space of a simplicial complex, the union of its simplices, is
compact. -/
theorem isCompact_space [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : FiniteSimplicialComplex E) :
    IsCompact (⋃ σ ∈ K.simplices, convexHull ℝ (σ : Set E)) :=
  K.simplices.finite_toSet.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

/-- Property: every simplex of a complex has a vertex, and each of its vertices is a simplex of
the complex. -/
theorem exists_singleton_mem_of_mem (K : FiniteSimplicialComplex E) {σ : Finset E}
    (hσ : σ ∈ K.simplices) : ∃ x ∈ σ, ({x} : Finset E) ∈ K.simplices := by
  obtain ⟨x, hx⟩ := K.nonempty_of_mem σ hσ
  exact ⟨x, hx, K.face_mem σ hσ {x} (Finset.singleton_subset_iff.2 hx)
    (Finset.singleton_nonempty x)⟩

/-- Property: a complex that contains a segment contains its two end points. -/
theorem singleton_mem_of_pair_mem [DecidableEq E] (K : FiniteSimplicialComplex E) {a b : E}
    (h : ({a, b} : Finset E) ∈ K.simplices) :
    ({a} : Finset E) ∈ K.simplices ∧ ({b} : Finset E) ∈ K.simplices :=
  ⟨K.face_mem _ h _ (by simp) (Finset.singleton_nonempty a),
    K.face_mem _ h _ (by simp) (Finset.singleton_nonempty b)⟩

/-! ### Examples -/

/-- Example: a simplex with all its faces. The nonempty subsets of an affinely independent
finite set `s` are the simplices of a simplicial complex, whose space is the simplex spanned by
`s`; if `s` has `n + 1` points, there are `2 ^ (n + 1) - 1` of them. -/
theorem exists_simplices_eq_subsets (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ K : FiniteSimplicialComplex E, (∀ t : Finset E, t ∈ K.simplices ↔ t ⊆ s ∧ t.Nonempty) ∧
      (s.Nonempty → ⋃ σ ∈ K.simplices, convexHull ℝ (σ : Set E) = convexHull ℝ (s : Set E)) ∧
      K.simplices.card = 2 ^ s.card - 1 := by
  classical
  have hmem : ∀ t : Finset E, t ∈ s.powerset.erase ∅ ↔ t ⊆ s ∧ t.Nonempty := fun t => by
    rw [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty, and_comm]
  obtain ⟨K, hK⟩ := exists_simplices_eq (s.powerset.erase ∅)
    (fun t ht => ((hmem t).1 ht).2)
    (fun t ht => hs.mono (Finset.coe_subset.2 ((hmem t).1 ht).1))
    (fun t ht u hut hu => (hmem u).2 ⟨hut.trans ((hmem t).1 ht).1, hu⟩)
    (fun t ht u hu => (hs.convexHull_inter ((hmem t).1 ht).1 ((hmem u).1 hu).1).ge)
  refine ⟨K, fun t => by rw [hK, hmem], fun hne => ?_, ?_⟩
  · refine Subset.antisymm (iUnion₂_subset fun t ht => convexHull_mono (Finset.coe_subset.2 ?_)) ?_
    · exact ((hmem t).1 (hK ▸ ht)).1
    · exact subset_biUnion_of_mem (u := fun t : Finset E => convexHull ℝ (t : Set E))
        (show s ∈ K.simplices from hK ▸ (hmem s).2 ⟨subset_rfl, hne⟩)
  · rw [hK, Finset.card_erase_of_mem (Finset.empty_mem_powerset s), Finset.card_powerset]

/-- Example: the boundary of a simplex. The nonempty proper subsets of an affinely independent
finite set are the simplices of a simplicial complex. -/
theorem exists_simplices_eq_ssubsets (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ K : FiniteSimplicialComplex E, ∀ t : Finset E, t ∈ K.simplices ↔ t ⊂ s ∧ t.Nonempty := by
  classical
  have hmem : ∀ t : Finset E, t ∈ s.ssubsets.erase ∅ ↔ t ⊂ s ∧ t.Nonempty := fun t => by
    rw [Finset.mem_erase, Finset.mem_ssubsets, Finset.nonempty_iff_ne_empty, and_comm]
  obtain ⟨K, hK⟩ := exists_simplices_eq (s.ssubsets.erase ∅)
    (fun t ht => ((hmem t).1 ht).2)
    (fun t ht => hs.mono (Finset.coe_subset.2 ((hmem t).1 ht).1.subset))
    (fun t ht u hut hu => (hmem u).2 ⟨lt_of_le_of_lt hut ((hmem t).1 ht).1, hu⟩)
    (fun t ht u hu =>
      (hs.convexHull_inter ((hmem t).1 ht).1.subset ((hmem u).1 hu).1.subset).ge)
  exact ⟨K, fun t => by rw [hK, hmem]⟩

/-- Example: the standard `n`-simplex of the source. The standard basis vectors of `ℝ^{n+1}`
are the vertices of a simplicial complex whose space is the standard simplex. -/
theorem exists_space_eq_stdSimplex (n : ℕ) :
    ∃ K : FiniteSimplicialComplex (Fin (n + 1) → ℝ),
      (∀ x : Fin (n + 1) → ℝ, {x} ∈ K.simplices ↔ ∃ i, x = Pi.single i 1) ∧
        ⋃ σ ∈ K.simplices, convexHull ℝ (σ : Set (Fin (n + 1) → ℝ)) =
          stdSimplex ℝ (Fin (n + 1)) := by
  classical
  let p : Fin (n + 1) → Fin (n + 1) → ℝ := fun i => Pi.single i 1
  have hp : AffineIndependent ℝ p := by
    have hpb : p = ⇑(Pi.basisFun ℝ (Fin (n + 1))) := by
      funext i
      simp [p]
    rw [hpb]
    exact (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.affineIndependent
  have hs : AffineIndependent ℝ ((↑) : (Finset.univ.image p) → Fin (n + 1) → ℝ) := by
    have h := hp.range
    exact h.mono (by simp)
  obtain ⟨K, hK, hsp, -⟩ := exists_simplices_eq_subsets (Finset.univ.image p) hs
  refine ⟨K, fun x => ?_, ?_⟩
  · rw [hK]
    simp [p, eq_comm]
  · rw [hsp ⟨p 0, Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩, Finset.coe_image,
      Finset.coe_univ, image_univ, ← convexHull_basis_eq_stdSimplex]
    congr 2
    funext i j
    simp [p, Pi.single_apply, eq_comm]

/-! ### What fails -/

/-- Non-example: two segments of the real line that overlap in a segment, `[0, 2]` and
`[1, 3]`, are not both simplices of one simplicial complex, since their intersection `[1, 2]`
is not a common face. -/
theorem not_exists_overlapping_segments :
    ¬∃ K : FiniteSimplicialComplex ℝ, ({0, 2} : Finset ℝ) ∈ K.simplices ∧
      ({1, 3} : Finset ℝ) ∈ K.simplices := by
  rintro ⟨K, h₁, h₂⟩
  have hmem : (3 / 2 : ℝ) ∈ convexHull ℝ ((({0, 2} : Finset ℝ) : Set ℝ)) ∩
      convexHull ℝ ((({1, 3} : Finset ℝ) : Set ℝ)) := by
    simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc,
      zero_le_two, show (1 : ℝ) ≤ 3 by norm_num]
    constructor <;> constructor <;> norm_num
  rw [K.convexHull_inter_convexHull h₁ h₂] at hmem
  have he : ((({0, 2} : Finset ℝ) : Set ℝ) ∩ (({1, 3} : Finset ℝ) : Set ℝ)) = ∅ := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, h | h⟩ <;> norm_num at h
  rw [he, convexHull_empty] at hmem
  exact hmem

/-- Non-example: a point in the interior of a segment. The segment `[0, 2]` of the real line and
the point `1` are not both simplices of one simplicial complex: they meet, in the point `1`,
which is not a face of the segment. -/
theorem not_exists_segment_and_interior_point :
    ¬∃ K : FiniteSimplicialComplex ℝ, ({0, 2} : Finset ℝ) ∈ K.simplices ∧
      ({1} : Finset ℝ) ∈ K.simplices := by
  rintro ⟨K, h₁, h₂⟩
  have hmem : (1 : ℝ) ∈ convexHull ℝ ((({0, 2} : Finset ℝ) : Set ℝ)) ∩
      convexHull ℝ ((({1} : Finset ℝ) : Set ℝ)) := by
    simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc,
      zero_le_two, convexHull_singleton]
    exact ⟨⟨zero_le_one, one_le_two⟩, rfl⟩
  rw [K.convexHull_inter_convexHull h₁ h₂] at hmem
  have he : ((({0, 2} : Finset ℝ) : Set ℝ) ∩ (({1} : Finset ℝ) : Set ℝ)) = ∅ := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, h⟩ <;> norm_num at h
  rw [he, convexHull_empty] at hmem
  exact hmem

/-- Non-example: three points on a line span no simplex. The set `{0, 1, 2}` of the real line is
a simplex of no simplicial complex. -/
theorem not_exists_collinear_simplex :
    ¬∃ K : FiniteSimplicialComplex ℝ, ({0, 1, 2} : Finset ℝ) ∈ K.simplices := by
  rintro ⟨K, h⟩
  have hcard := AffineIndependent.card_le_finrank_succ (K.affineIndependent_of_mem _ h)
  have hle := Submodule.finrank_le
    (vectorSpan ℝ (range ((↑) : (({0, 1, 2} : Finset ℝ) : Set ℝ) → ℝ)))
  rw [Module.finrank_self] at hle
  rw [Fintype.card_coe,
    Finset.card_eq_three.2 ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, rfl⟩] at hcard
  omega

/-- Non-example: the points `0, 1, 2, …` of the real line form one of Mathlib's simplicial
complexes, `natPointsComplex`, with infinitely many simplices; it is the complex of no
simplicial complex. -/
theorem toSimplicialComplex_ne_natPointsComplex (L : FiniteSimplicialComplex ℝ) :
    L.toSimplicialComplex ≠ natPointsComplex := fun hL =>
  not_finite_vertices_natPointsComplex <| by
    rw [← hL, SimplicialComplex.vertices_eq]
    exact L.finite_vertices

/-! ### The vertex scheme -/

/-- Link: the vertex sets of the simplices of a simplicial complex `K`, together with the empty
set, form a finite simplicial complex on the vertices of `K` in the combinatorial sense
(`FiniteSimplicialComplex`, where the empty set counts as a simplex). -/
theorem exists_vertexScheme (K : Geometry.FiniteSimplicialComplex E)
    [Finite {x : E // ({x} : Finset E) ∈ K.simplices}] :
    ∃ L : _root_.FiniteSimplicialComplex {x : E // ({x} : Finset E) ∈ K.simplices},
      ∀ σ : Set {x : E // ({x} : Finset E) ∈ K.simplices},
        σ ∈ L.simplices ↔ σ = ∅ ∨ ∃ s ∈ K.simplices, (s : Set E) = Subtype.val '' σ := by
  classical
  refine ⟨{ simplices := {σ | σ = ∅ ∨ ∃ s ∈ K.simplices, (s : Set E) = Subtype.val '' σ}
            subset_mem := ?_
            singleton_mem := ?_ }, fun σ => Iff.rfl⟩
  · rintro σ τ hσ hτσ
    rcases τ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact Or.inl rfl
    rcases hσ with rfl | ⟨s, hs, hsσ⟩
    · exact absurd (hτσ hv) (notMem_empty v)
    refine Or.inr ⟨s.filter (· ∈ Subtype.val '' τ), K.face_mem s hs _ (Finset.filter_subset _ _)
      ⟨v, Finset.mem_filter.2 ⟨?_, v, hv, rfl⟩⟩, ?_⟩
    · exact Finset.mem_coe.1 (hsσ ▸ mem_image_of_mem _ (hτσ hv))
    · ext x
      simp only [Finset.coe_filter, mem_ofPred_eq, and_iff_right_iff_imp]
      rintro ⟨w, hw, rfl⟩
      exact Finset.mem_coe.1 (hsσ ▸ mem_image_of_mem _ (hτσ hw))
  · intro v
    exact Or.inr ⟨{(v : E)}, v.2, by simp⟩

end Geometry.FiniteSimplicialComplex
