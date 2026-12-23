import Canon.DouglasReutter.SingularManifold
import Canon.Lemmas.DouglasReutter.BistellarOriented
import Canon.Lemmas.DouglasReutter.MarkedSheets
import Canon.Lemmas.DouglasReutter.OrientedPLHomeomorphic
import Canon.Lemmas.DouglasReutter.SingularManifoldExamples
import Canon.Lemmas.SimplicialComplex.FacetUnion
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap
import Canon.Lemmas.Triangulation.SimplexBoundary
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Canon.Topology.PiecewiseLinear.Triangulated.Sanity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Tests for singular combinatorial manifolds and their oriented equivalences

* Singular combinatorial manifolds: the boundary of the 5-simplex and two of them sharing a
  vertex, for dimension four; the graphs, for dimension one; a point in every dimension;
  non-examples by dimension (an edge), by boundary (a triangle) and by finiteness.
* Bistellar equivalence: reflexivity and symmetry; the odd relabelling of the boundary of the 5-simplex, which
  reverses the orientation; the subdivision of one of its facets; the invariance of the number of
  vertices without 4-simplices, and so a non-example; a marked sphere that one step does not
  take to its opposite; the signs that a (2,4) move carries over to the new simplices; equivalent
  complexes are piecewise linearly homeomorphic with their orientations.
* Piecewise linear homeomorphism: it is symmetric and transitive; the identity preserves an
  orientation and not the opposite one; a homeomorphism carries an orientation to one orientation
  only; the odd relabelling reverses; the subdivided sphere; a point as non-example, and two
  orientations of one complex that no homeomorphism exchanges.
-/

noncomputable section

namespace PreAbstractSimplicialComplex.SingularCombinatorialManifoldSanity

open SingularExamples

open Geometry.SimplicialComplex (omittingFaces onFinsupp exists_single_eq_of_mem_vertices_onFinsupp
  finite_faces_onFinsupp link_single_onFinsupp link_single_onFinsupp_omittingFaces
  isCombinatorialSphere_onFinsupp_omittingFaces_self exists_image_single_eq_of_mem_faces_onFinsupp
  image_single_mem_faces_onFinsupp image_single_mem_faces_link_onFinsupp_iff
  single_mem_vertices_onFinsupp not_isCombinatorialManifold_onFinsupp_omittingFaces_edge
  IsCombinatorialSphere)

/-- The union of the boundaries of the simplices with the vertex sets `A` and `B`. -/
def twoBoundaries {N : ℕ} (A B : Finset (Fin N)) : PreAbstractSimplicialComplex (Fin N) where
  faces := (omittingFaces A A).faces ∪ (omittingFaces B B).faces
  isRelLowerSet_faces := by
    rintro s (hs | hs)
    · exact ⟨((omittingFaces A A).isRelLowerSet_faces hs).1, fun t ht hne =>
        Or.inl (((omittingFaces A A).isRelLowerSet_faces hs).2 ht hne)⟩
    · exact ⟨((omittingFaces B B).isRelLowerSet_faces hs).1, fun t ht hne =>
        Or.inr (((omittingFaces B B).isRelLowerSet_faces hs).2 ht hne)⟩

theorem twoBoundaries_self {N : ℕ} (A : Finset (Fin N)) :
    twoBoundaries A A = omittingFaces A A :=
  PreAbstractSimplicialComplex.ext (Set.union_self _)

theorem twoBoundaries_comm {N : ℕ} (A B : Finset (Fin N)) :
    twoBoundaries A B = twoBoundaries B A :=
  PreAbstractSimplicialComplex.ext (Set.union_comm _ _)

theorem mem_omittingFaces_erase_iff {N : ℕ} {A : Finset (Fin N)} {v : Fin N} (hv : v ∈ A)
    {t : Finset (Fin N)} :
    t ∈ (omittingFaces (A.erase v) (A.erase v)).faces ↔
      t.Nonempty ∧ Disjoint t {v} ∧ t ∪ {v} ∈ (omittingFaces A A).faces := by
  constructor
  · rintro ⟨hne, hsub, k, hk, hkt⟩
    have hvt : v ∉ t := fun h => (Finset.mem_erase.1 (hsub h)).1 rfl
    have hk' := Finset.mem_erase.1 hk
    refine ⟨hne, Finset.disjoint_singleton_right.2 hvt, hne.mono Finset.subset_union_left,
      Finset.union_subset (hsub.trans (Finset.erase_subset _ _)) (Finset.singleton_subset_iff.2 hv),
      k, hk'.2, ?_⟩
    simp [hkt, hk'.1]
  · rintro ⟨hne, hd, -, hsub, k, hk, hkt⟩
    have hvt : v ∉ t := Finset.disjoint_singleton_right.1 hd
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hkt
    exact ⟨hne, fun x hx => Finset.mem_erase.2 ⟨fun h => hvt (h ▸ hx),
      hsub (Finset.mem_union_left _ hx)⟩, k, Finset.mem_erase.2 ⟨hkt.2, hk⟩, hkt.1⟩

/-- The link of a vertex of `A` that is no vertex of `B` is the link in the first boundary. -/
theorem link_twoBoundaries_of_notMem {N : ℕ} {A B : Finset (Fin N)} {v : Fin N} (hA : v ∈ A)
    (hB : v ∉ B) : (twoBoundaries A B).link {v} = omittingFaces (A.erase v) (A.erase v) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  rw [mem_omittingFaces_erase_iff hA]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h.resolve_right fun h' =>
    hB (h'.2.1 (Finset.mem_union_right _ (Finset.mem_singleton_self v))), Or.inl⟩

/-- The link of a common vertex is the union of the two links. -/
theorem link_twoBoundaries_of_mem {N : ℕ} {A B : Finset (Fin N)} {v : Fin N} (hA : v ∈ A)
    (hB : v ∈ B) : (twoBoundaries A B).link {v} = twoBoundaries (A.erase v) (B.erase v) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  show _ ↔ t ∈ (omittingFaces _ _).faces ∨ t ∈ (omittingFaces _ _).faces
  rw [mem_omittingFaces_erase_iff hA, mem_omittingFaces_erase_iff hB]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr h3⟩

/-- The boundaries of two simplices with `m + 3` vertices each, disjoint or equal, form a
combinatorial `(m + 1)`-manifold. -/
theorem isCombinatorialManifold_twoBoundaries {N m : ℕ} {A B : Finset (Fin N)}
    (hA : A.card = m + 3) (hB : B.card = m + 3) (hAB : Disjoint A B ∨ A = B) :
    (twoBoundaries A B).realization.IsCombinatorialManifold (m + 1) := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, hk, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  show IsCombinatorialSphere _ m
  have key : ∀ A B : Finset (Fin N), A.card = m + 3 → (Disjoint A B ∨ A = B) → k ∈ A →
      ((twoBoundaries A B).realization.link {Finsupp.single k 1}).IsCombinatorialSphere m := by
    intro A B hA hAB hkA
    have hl : (twoBoundaries A B).realization.link {Finsupp.single k 1} =
        onFinsupp (omittingFaces (A.erase k) (A.erase k)) := by
      rcases hAB with hd | rfl
      · refine link_single_onFinsupp _ _ k fun u => ?_
        rw [← link_twoBoundaries_of_notMem hkA (Finset.disjoint_left.1 hd hkA)]
        show u.Nonempty ∧ Disjoint u {k} ∧ u ∪ {k} ∈ _ ↔ _
        rw [disjoint_comm, Finset.union_comm]
        exact ⟨fun h => ⟨((twoBoundaries A B).isRelLowerSet_faces h.2.2).2
          Finset.subset_union_right h.1, h.2⟩, fun h =>
            ⟨((twoBoundaries A B).isRelLowerSet_faces h.1).1, h.2⟩⟩
      · rw [twoBoundaries_self]
        exact link_single_onFinsupp_omittingFaces _ _ hkA
    rw [hl]
    refine isCombinatorialSphere_onFinsupp_omittingFaces_self ?_
    rw [Finset.card_erase_of_mem hkA, hA]
    rfl
  rcases hk with hk | hk
  · exact key A B hA hAB (hk.2.1 (Finset.mem_singleton_self k))
  · rw [twoBoundaries_comm]
    exact key B A hB (hAB.imp (fun h => Disjoint.symm h) Eq.symm) (hk.2.1 (Finset.mem_singleton_self k))

/-- Example. Two boundaries of 5-simplices with one common vertex form a singular combinatorial
4-manifold: the link of the common vertex is two disjoint 3-spheres. -/
theorem isSingularCombinatorialManifold_twoBoundaries :
    (twoBoundaries ({0, 1, 2, 3, 4, 5} : Finset (Fin 11))
      {5, 6, 7, 8, 9, 10}).IsSingularCombinatorialManifold 4 := by
  refine ⟨Set.toFinite _, fun v hv => ?_⟩
  show ((twoBoundaries _ _).link {v}).realization.IsCombinatorialManifold (2 + 1)
  by_cases h5 : v = 5
  · subst h5
    rw [link_twoBoundaries_of_mem (by decide) (by decide)]
    exact isCombinatorialManifold_twoBoundaries (by decide) (by decide) (Or.inl (by decide))
  by_cases hA : v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11))
  · rw [link_twoBoundaries_of_notMem hA (by clear hv; revert h5 hA; revert v; decide), ← twoBoundaries_self]
    refine isCombinatorialManifold_twoBoundaries ?_ ?_ (Or.inr rfl) <;>
      · rw [Finset.card_erase_of_mem hA]; rfl
  · have hB : v ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)) := by
      clear hv; revert h5 hA; revert v; decide
    rw [twoBoundaries_comm, link_twoBoundaries_of_notMem hB hA, ← twoBoundaries_self]
    refine isCombinatorialManifold_twoBoundaries ?_ ?_ (Or.inr rfl) <;>
      · rw [Finset.card_erase_of_mem hB]; rfl

/-- Example. The boundary of the 5-simplex is a singular combinatorial 4-manifold. -/
theorem isSingularCombinatorialManifold_simplexBoundary :
    IsSingularCombinatorialManifold
      (AbstractSimplicialComplex.simplexBoundaryB 4).toPreAbstractSimplicialComplex 4 := by
  have h : (AbstractSimplicialComplex.simplexBoundaryB 4).toPreAbstractSimplicialComplex =
      twoBoundaries Finset.univ Finset.univ := by
    rw [twoBoundaries_self]
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ⟨hs.1, ?_, ?_⟩, ?_⟩)
    · exact Finset.subset_univ s
    · obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
        by_contra h
        exact hs.2 (Finset.eq_univ_iff_forall.2 fun k => not_not.1 fun hk => h ⟨k, hk⟩)
      exact ⟨k, Finset.mem_univ k, hk⟩
    · rintro ⟨hne, -, k, -, hk⟩
      exact ⟨hne, fun h => hk (h ▸ Finset.mem_univ k)⟩
  rw [h]
  refine ⟨Set.toFinite _, fun v _ => ?_⟩
  show ((twoBoundaries _ _).link {v}).realization.IsCombinatorialManifold (2 + 1)
  rw [link_twoBoundaries_of_mem (Finset.mem_univ v) (Finset.mem_univ v)]
  refine isCombinatorialManifold_twoBoundaries ?_ ?_ (Or.inr rfl) <;>
    · rw [Finset.card_erase_of_mem (Finset.mem_univ v)]; rfl

/-- In dimension zero the condition says that there are finitely many faces, all of them
points. -/
theorem isSingularCombinatorialManifold_zero_iff {V : Type*} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) :
    K.IsSingularCombinatorialManifold 0 ↔ K.faces.Finite ∧ ∀ s ∈ K.faces, s.card = 1 := by
  refine and_congr_right fun _ => ⟨fun h s hs => ?_, fun h v _ => Set.eq_empty_iff_forall_notMem.2
    fun t ht => ?_⟩
  · obtain ⟨hne, hlow⟩ := K.isRelLowerSet_faces hs
    obtain ⟨v, hv⟩ := hne
    by_contra hc
    have hne' : (s.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      have := Finset.card_pos.2 ⟨v, hv⟩
      omega
    have hmem : s.erase v ∈ (K.link {v}).faces := ⟨hne', by simp, by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]; exact hs⟩
    have hvert : {v} ∈ K.faces :=
      hlow (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    exact Set.eq_empty_iff_forall_notMem.1 (h v hvert) _ hmem
  · have := h _ ht.2.2
    rw [Finset.card_union_of_disjoint ht.2.1, Finset.card_singleton] at this
    exact (Finset.card_pos.2 ht.1).ne' (by omega)

/-- In dimension one the condition says that the complex is a finite graph: the links of the
vertices are sets of points. -/
theorem isSingularCombinatorialManifold_one_iff {V : Type*} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) :
    K.IsSingularCombinatorialManifold 1 ↔ K.faces.Finite ∧ ∀ s ∈ K.faces, s.card ≤ 2 := by
  refine and_congr_right fun hfin => ⟨fun h s hs => ?_, fun h v _ => ?_⟩
  · obtain ⟨hne, hlow⟩ := K.isRelLowerSet_faces hs
    obtain ⟨v, hv⟩ := hne
    by_contra hc
    have hcard : 2 ≤ (s.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < (s.erase v).card by omega)
    have hmem : s.erase v ∈ (K.link {v}).faces :=
      ⟨⟨w, hw⟩, by simp, by
        rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]; exact hs⟩
    have hvert : {v} ∈ K.faces :=
      hlow (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hempty := (h v hvert).2 (Finsupp.single w 1) ((single_mem_vertices_onFinsupp _ _).2
      (((K.link {v}).isRelLowerSet_faces hmem).2 (Finset.singleton_subset_iff.2 hw)
        (Finset.singleton_nonempty w)))
    have hne2 : ((s.erase v).erase w).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hw]; omega
    refine Set.eq_empty_iff_forall_notMem.1 hempty _
      ((Finset.image_singleton (fun i : V => Finsupp.single i (1 : ℝ)) w) ▸
        (image_single_mem_faces_link_onFinsupp_iff (K.link {v}) {w} ((s.erase v).erase w)).2
          ⟨((K.link {v}).isRelLowerSet_faces hmem).2 (Finset.erase_subset _ _) hne2, by simp, ?_⟩)
    rw [← Finset.insert_eq, Finset.insert_erase hw]
    exact hmem
  · have hlink : ∀ t ∈ (K.link {v}).faces, t.card = 1 := fun t ht => by
      have := h _ ht.2.2
      rw [Finset.card_union_of_disjoint ht.2.1, Finset.card_singleton] at this
      have := Finset.card_pos.2 ht.1
      omega
    refine ⟨(hfin.subset fun t ht => (K.isRelLowerSet_faces ht.2.2).2 Finset.subset_union_left
      ht.1).image _, fun x hx => Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_⟩
    obtain ⟨w, hw, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hx
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    have := ((image_single_mem_faces_link_onFinsupp_iff (K.link {v}) {w} u).1
      (by rw [Finset.image_singleton]; exact ht))
    have hc := hlink _ this.2.2
    rw [Finset.card_union_of_disjoint this.2.1, Finset.card_singleton, hlink _ hu] at hc
    omega

/-- Example. Three edges at one vertex form a singular combinatorial 1-manifold, although the
link of that vertex is no sphere. -/
theorem isSingularCombinatorialManifold_starGraph :
    starGraph.IsSingularCombinatorialManifold 1 :=
  (isSingularCombinatorialManifold_one_iff _).2 ⟨Set.toFinite _, fun _ hs => by
    rcases hs.2 with h | h <;> omega⟩

/-- An edge is a singular combinatorial manifold in dimension one alone: it is not one of
dimension `n + 2`, the link of an end being a point. -/
theorem not_isSingularCombinatorialManifold_edge (n : ℕ) :
    ¬ (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsSingularCombinatorialManifold (n + 2) := by
  rintro ⟨-, h⟩
  obtain ⟨-, hl⟩ := h 0 (Finset.singleton_nonempty 0)
  have h1 : ({1} : Finset (Fin 2)) ∈
      ((⊤ : PreAbstractSimplicialComplex (Fin 2)).link {0}).faces :=
    ⟨Finset.singleton_nonempty 1, by decide, (Finset.singleton_nonempty 1).mono
      Finset.subset_union_left⟩
  have hs : IsCombinatorialSphere (((⊤ : PreAbstractSimplicialComplex (Fin 2)).link {0})
      |>.realization.link {Finsupp.single 1 1}) n :=
    hl _ ((single_mem_vertices_onFinsupp _ _).2 h1)
  obtain ⟨e⟩ := hs
  have hp := (Geometry.SimplicialComplex.single_zero_mem_space_stdSimplex_and_boundary n).2
  obtain ⟨t, ht, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (e.toEquiv.symm ⟨_, hp⟩).2
  obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
  have hu' := ((image_single_mem_faces_link_onFinsupp_iff
    ((⊤ : PreAbstractSimplicialComplex (Fin 2)).link {0}) {1} u).1
      (by rw [Finset.image_singleton]; exact ht))
  obtain ⟨x, hx⟩ := hu.1
  have hx0 : x ≠ 0 := fun h => Finset.disjoint_singleton_right.1 hu.2.1 (h ▸ hx)
  have hx1 : x ≠ 1 := fun h => Finset.disjoint_singleton_left.1 hu'.2.1 (h ▸ hx)
  omega

/-- A full triangle is no singular combinatorial surface: the links of its vertices are segments,
and segments have boundary points. -/
theorem not_isSingularCombinatorialManifold_triangle :
    ¬ (⊤ : PreAbstractSimplicialComplex (Fin 3)).IsSingularCombinatorialManifold 2 := by
  rintro ⟨-, h⟩
  have hl : (⊤ : PreAbstractSimplicialComplex (Fin 3)).link {0} =
      omittingFaces Finset.univ {0} := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨?_, ?_⟩)
    · rintro ⟨hne, hd, -⟩
      exact ⟨hne, Finset.subset_univ _, 0, Finset.mem_singleton_self 0,
        Finset.disjoint_singleton_right.1 hd⟩
    · rintro ⟨hne, -, k, hk, hkt⟩
      rw [Finset.mem_singleton.1 hk] at hkt
      exact ⟨hne, Finset.disjoint_singleton_right.2 hkt, hne.mono Finset.subset_union_left⟩
  have := h 0 (Finset.singleton_nonempty 0)
  exact not_isCombinatorialManifold_onFinsupp_omittingFaces_edge (hl ▸ this)

theorem link_points {V : Type*} [DecidableEq V] (v : V) : ((points V).link {v}).faces = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun t ⟨hne, hd, (hc : (t ∪ {v}).card = 1)⟩ => by
    rw [Finset.card_union_of_disjoint hd, Finset.card_singleton] at hc
    exact hne.card_pos.ne' (by omega)

/-- Example. An isolated vertex is allowed: a point is a singular combinatorial manifold of
every dimension. -/
theorem isSingularCombinatorialManifold_point (n : ℕ) :
    (points (Fin 1)).IsSingularCombinatorialManifold n := by
  refine ⟨Set.toFinite _, fun v _ => ?_⟩
  cases n with
  | zero => exact link_points v
  | succ m =>
    refine ⟨finite_faces_onFinsupp _, fun x hx => ?_⟩
    obtain ⟨i, hi, -⟩ := exists_single_eq_of_mem_vertices_onFinsupp hx
    rw [link_points v] at hi
    exact hi.elim

/-- Infinitely many points form no singular combinatorial manifold: the complex is finite. -/
theorem not_isSingularCombinatorialManifold_infinite (n : ℕ) :
    ¬ (points ℕ).IsSingularCombinatorialManifold n := fun h =>
  (Set.infinite_range_of_injective (Finset.singleton_injective (α := ℕ)))
    (h.1.subset (by rintro _ ⟨i, rfl⟩; exact Finset.card_singleton i))

end PreAbstractSimplicialComplex.SingularCombinatorialManifoldSanity

namespace AbstractSimplicialComplex.OrientedEquivalenceSanity

open TriangulationB (IsOrientedBistellarEquivalent IsOrientedPLHomeomorphic)

open SingularExamples TriangulationB

open Geometry.SimplicialComplex (omittingFaces finite_faces_onFinsupp PLEquiv coordSum_eq_sum
  mem_space_onFinsupp_iff_support)

variable {n m : ℕ}

/-- Two increasing listings related by a permutation are the same listing. -/
theorem eq_one_of_strictMono_comp {f g : Fin 5 → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    {π : Equiv.Perm (Fin 5)} (h : ∀ i, g i = f (π i)) : π = 1 := by
  have key : StrictMono π := fun i j hij => hf.lt_iff_lt.1 (h i ▸ h j ▸ hg hij)
  refine Equiv.ext fun i => ?_
  exact congrFun ((StrictMono.range_inj key strictMono_id).1 (by simp)) i

/-- A 4-simplex is known by its listing. -/
theorem eq_of_vertex_eq {K : AbstractSimplicialComplex (Fin n)}
    {s t : K.stdTriangulation.Simplex 4} (h : ∀ i, s.vertex i = t.vertex i) : s = t := by
  refine Subtype.ext ?_
  rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, ← Finset.map_orderEmbOfFin_univ t.1 t.2.2]
  exact congrArg (Finset.map · Finset.univ) (Function.Embedding.ext h)

/-- Without renaming an orientation agrees with itself. -/
theorem agreeUnderRenaming_refl {K : AbstractSimplicialComplex (Fin n)}
    (o : K.stdTriangulation.Orientation 4) :
    AgreeUnderRenaming Fin.valEmbedding Fin.valEmbedding o o := by
  intro s t π h
  obtain rfl : π = 1 := eq_one_of_strictMono_comp
    (Fin.val_strictMono.comp s.vertex.strictMono) (Fin.val_strictMono.comp t.vertex.strictMono) h
  rw [eq_of_vertex_eq (K := K) fun i => Fin.val_injective (h i)]
  simp

/-- Without renaming an orientation does not agree with its opposite. -/
theorem not_agreeUnderRenaming_negOrientation :
    ¬ AgreeUnderRenaming Fin.valEmbedding Fin.valEmbedding sphere (negOrientation sphere) :=
  fun h => by
    have h1 := h (TriangulationB.simplexBoundaryB.facet 0) (TriangulationB.simplexBoundaryB.facet 0)
      1 fun _ => rfl
    simp only [negOrientation, Equiv.Perm.sign_one, one_mul] at h1
    rcases Int.units_eq_one_or (sphere.sign (TriangulationB.simplexBoundaryB.facet 0))
      with e | e <;> rw [e] at h1 <;> exact absurd h1 (by decide)

/-- Property. Bistellar equivalence is reflexive. -/
theorem isOrientedBistellarEquivalent_refl {K : AbstractSimplicialComplex (Fin n)}
    (o : K.stdTriangulation.Orientation 4) : IsOrientedBistellarEquivalent o o :=
  Relation.ReflTransGen.refl

/-- Agreement under renamings is symmetric. -/
theorem agreeUnderRenaming_symm {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} {φ : Fin n ↪ ℕ} {ψ : Fin m ↪ ℕ}
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (h : AgreeUnderRenaming φ ψ o o') : AgreeUnderRenaming ψ φ o' o := by
  intro t s π hv
  have h' := h s t π.symm fun i => by
    have := hv (π.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  rw [Equiv.Perm.sign_symm] at h'
  rw [h', ← mul_assoc, Int.units_mul_self, one_mul]

/-- Property. Bistellar equivalence is symmetric, as every move is undone by a move. -/
theorem isOrientedBistellarEquivalent_symm {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} {o : K.stdTriangulation.Orientation 4}
    {o' : L.stdTriangulation.Orientation 4} (h : IsOrientedBistellarEquivalent o o') :
    IsOrientedBistellarEquivalent o' o := by
  have key : ∀ x y, IsOrientedBistellarStep x y → IsOrientedBistellarStep y x := by
    rintro x y ⟨φ, ψ, hmove, hagree⟩
    refine ⟨ψ, φ, hmove.imp Eq.symm ?_, agreeUnderRenaming_symm hagree⟩
    exact PreAbstractSimplicialComplex.TriangulatedSanity.isBistellarMoveOfDim_symm
  suffices ∀ x y, Relation.ReflTransGen IsOrientedBistellarStep x y →
      Relation.ReflTransGen IsOrientedBistellarStep y x from this _ _ h
  intro x y hxy
  induction hxy with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head (key _ _ hs)

theorem sign_swapped_aux : ∀ a b : Fin 6, ∀ π : Equiv.Perm (Fin 5),
    (∀ i, Equiv.swap (0 : Fin 6) 1 (b.succAbove i) = a.succAbove (π i)) →
      -((-1 : ℤˣ) ^ (b : ℕ)) = Equiv.Perm.sign π * (-1) ^ (a : ℕ) := by
  decide +kernel

/-- Exchanging two vertices of the boundary of the 5-simplex carries the orientation to the
opposite one. -/
theorem agreeUnderRenaming_swap :
    AgreeUnderRenaming Fin.valEmbedding swapped sphere (negOrientation sphere) := by
  intro s t π h
  obtain ⟨a, rfl⟩ := (TriangulationB.simplexBoundaryB.facetEquiv 4).surjective s
  obtain ⟨b, rfl⟩ := (TriangulationB.simplexBoundaryB.facetEquiv 4).surjective t
  show -sphere.sign _ = _ * sphere.sign _
  rw [TriangulationB.simplexBoundaryB.facetEquiv_apply,
    TriangulationB.simplexBoundaryB.facetEquiv_apply,
    TriangulationB.simplexBoundaryB.orientation_sign_facet,
    TriangulationB.simplexBoundaryB.orientation_sign_facet]
  refine sign_swapped_aux a b π fun i => ?_
  rw [← TriangulationB.simplexBoundaryB.facet_vertex a, ←
    TriangulationB.simplexBoundaryB.facet_vertex b]
  exact Fin.val_injective (h i)

theorem map_swapped :
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex.map Fin.valEmbedding =
      (simplexBoundaryB 4).toPreAbstractSimplicialComplex.map swapped := by
  have key : ∀ u : Finset (Fin 6), u.Nonempty ∧ u ≠ Finset.univ →
      (u.image (Equiv.swap (0 : Fin 6) 1)).Nonempty ∧
        u.image (Equiv.swap (0 : Fin 6) 1) ≠ Finset.univ := by decide +kernel
  refine PreAbstractSimplicialComplex.ext (Set.ext fun w => ⟨?_, ?_⟩) <;> rintro ⟨u, hu, rfl⟩ <;>
    refine ⟨u.image (Equiv.swap (0 : Fin 6) 1), key u hu, ?_⟩ <;>
    · dsimp only
      rw [Finset.image_image]
      exact Finset.image_congr fun x _ => by simp

/-- Example. A simplicial isomorphism may reverse the vertex order: the boundary of the
5-simplex is bistellar equivalent to itself with the opposite signs. -/
theorem isOrientedBistellarEquivalent_negOrientation :
    IsOrientedBistellarEquivalent sphere (negOrientation sphere) :=
  Relation.ReflTransGen.single
    ⟨Fin.valEmbedding, swapped, Or.inl map_swapped, agreeUnderRenaming_swap⟩

/-- Faces of the two complexes, compared on the vertices `0, …, 6`. -/
theorem mem_map_simplexBoundary (u : Finset (Fin 7)) :
    u.image Fin.valEmbedding ∈
        ((simplexBoundaryB 4).toPreAbstractSimplicialComplex.map Fin.valEmbedding).faces ↔
      u.Nonempty ∧ 6 ∉ u ∧ u ≠ Finset.univ.erase 6 := by
  have hcomp : ∀ v : Finset (Fin 6), v.image Fin.valEmbedding =
      (v.image Fin.castSucc).image Fin.valEmbedding := fun v => by
    simp [Finset.image_image, Function.comp_def]
  have key : ∀ v : Finset (Fin 6), v.Nonempty ∧ v ≠ Finset.univ →
      (v.image Fin.castSucc).Nonempty ∧ (6 : Fin 7) ∉ v.image Fin.castSucc ∧
        v.image Fin.castSucc ≠ Finset.univ.erase 6 := by decide +kernel
  have key' : ∀ u : Finset (Fin 7), u.Nonempty ∧ 6 ∉ u ∧ u ≠ Finset.univ.erase 6 →
      ∃ v : Finset (Fin 6), (v.Nonempty ∧ v ≠ Finset.univ) ∧ v.image Fin.castSucc = u := by
    decide +kernel
  constructor
  · rintro ⟨v, hv, he⟩
    dsimp only at he
    rw [hcomp] at he
    exact Finset.image_injective Fin.valEmbedding.injective he ▸ key v hv
  · intro hu
    obtain ⟨v, hv, rfl⟩ := key' u hu
    exact ⟨v, hv, hcomp v⟩

theorem mem_map_subdivided (u : Finset (Fin 7)) :
    u.image Fin.valEmbedding ∈
        (subdivided.toPreAbstractSimplicialComplex.map Fin.valEmbedding).faces ↔
      u ∈ subdivided.faces :=
  (Finset.image_injective Fin.valEmbedding.injective).mem_set_image

/-- The subdivision is one bistellar move. -/
theorem isBistellarMoveOfDim_subdivided :
    ((simplexBoundaryB 4).toPreAbstractSimplicialComplex.map
        Fin.valEmbedding).IsBistellarMoveOfDim 4
      (subdivided.toPreAbstractSimplicialComplex.map Fin.valEmbedding) := by
  let A : Finset (Fin 7) := {0, 1, 2, 3, 4}
  let B : Finset (Fin 7) := {6}
  have hsmall : ∀ w ∈ ((simplexBoundaryB 4).toPreAbstractSimplicialComplex.map
      Fin.valEmbedding).faces, ∃ u : Finset (Fin 7), u.image Fin.valEmbedding = w := by
    rintro _ ⟨v, -, rfl⟩
    exact ⟨v.image Fin.castSucc, by simp [Finset.image_image, Function.comp_def]⟩
  refine ⟨A.image Fin.valEmbedding, B.image Fin.valEmbedding,
    (mem_map_simplexBoundary A).2 (by decide), by decide, by decide,
    fun h => absurd ((mem_map_simplexBoundary B).1 h) (by decide), ?_, by decide, ?_⟩
  · refine Set.ext fun t => ⟨?_, ?_⟩
    · rintro ⟨hne, hd, hu⟩
      obtain ⟨u, hu'⟩ := hsmall _ (((((simplexBoundaryB 4).toPreAbstractSimplicialComplex.map
        Fin.valEmbedding)).isRelLowerSet_faces hu).2 Finset.subset_union_left hne)
      subst hu'
      rw [← Finset.image_union, mem_map_simplexBoundary] at hu
      rw [Finset.disjoint_image Fin.valEmbedding.injective] at hd
      exact absurd (Finset.image_nonempty.1 hne)
        (by revert hu hd; revert u; decide +kernel)
    · rintro ⟨hne, hss⟩
      rw [show B.image Fin.valEmbedding = ({6} : Finset ℕ) from rfl] at hss
      exact absurd (Finset.ssubset_singleton_iff.1 hss) hne.ne_empty
  · refine PreAbstractSimplicialComplex.ext (Set.ext fun w => ?_)
    have key : ∀ u : Finset (Fin 7), u ∈ subdivided.faces ↔
        ((u.Nonempty ∧ 6 ∉ u ∧ u ≠ Finset.univ.erase 6) ∧ ¬ A ⊆ u) ∨
          (u.Nonempty ∧ u ⊆ A ∪ B ∧ ¬ A ⊆ u) := by
      show ∀ u : Finset (Fin 7), (u.Nonempty ∧ ∃ s ∈ subdividedFacets, u ⊆ s) ↔ _
      decide +kernel
    by_cases hw : ∃ u : Finset (Fin 7), u.image Fin.valEmbedding = w
    · obtain ⟨u, rfl⟩ := hw
      show _ ↔ (_ ∧ _) ∨ (_ ∧ _ ∧ _)
      rw [mem_map_subdivided, mem_map_simplexBoundary, ← Finset.image_union,
        Finset.image_subset_image_iff Fin.valEmbedding.injective,
        Finset.image_subset_image_iff Fin.valEmbedding.injective, Finset.image_nonempty]
      exact key u
    · refine ⟨fun ⟨u, _, h⟩ => absurd ⟨u, h⟩ hw, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h, -⟩)
      · exact absurd (hsmall w h) hw
      · rw [← Finset.image_union] at h
        obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 h
        exact absurd ⟨u, rfl⟩ hw

/-- The subdivided sphere has the standard signs outside the subdivided facet. -/
theorem agreeUnderRenaming_subdivided :
    AgreeUnderRenaming Fin.valEmbedding Fin.valEmbedding sphere subdividedOrientation := by
  intro s t π h
  obtain rfl : π = 1 := eq_one_of_strictMono_comp
    (Fin.val_strictMono.comp s.vertex.strictMono) (Fin.val_strictMono.comp t.vertex.strictMono) h
  obtain ⟨a, rfl⟩ := (TriangulationB.simplexBoundaryB.facetEquiv 4).surjective s
  rw [TriangulationB.simplexBoundaryB.facetEquiv_apply] at h ⊢
  rw [TriangulationB.simplexBoundaryB.orientation_sign_facet, Equiv.Perm.sign_one, one_mul]
  show (-1 : ℤˣ) ^ ((∑ x ∈ t.1, (x : ℕ)) + 1) = _
  have ht : (Finset.univ.erase a).image Fin.castSucc = t.1 := by
    rw [← Finset.map_orderEmbOfFin_univ t.1 t.2.2]
    have ha := (Finset.map_orderEmbOfFin_univ (TriangulationB.simplexBoundaryB.facet (n := 4) a).1
      (TriangulationB.simplexBoundaryB.facet (n := 4) a).2.2).symm
    refine (congrArg (Finset.image Fin.castSucc) ha).trans ?_
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => Fin.val_injective (h i).symm
  have hmem : t.1 ∈ subdividedFacets := by
    obtain ⟨⟨-, u, hu, hsu⟩, hcard⟩ := t.2
    have : t.1 = u := Finset.eq_of_subset_of_card_le hsu
      (hcard.symm ▸ ((Finset.mem_powersetCard.1 (Finset.mem_filter.1 hu).1).2.le))
    exact this ▸ hu
  revert hmem
  rw [← ht]
  revert a
  intro a _ _
  clear * -
  revert a
  decide +kernel

/-- Example. Subdividing a facet of the boundary of the 5-simplex at a new vertex gives a
bistellar equivalent oriented complex with seven vertices. -/
theorem isOrientedBistellarEquivalent_subdivided :
    IsOrientedBistellarEquivalent sphere subdividedOrientation :=
  Relation.ReflTransGen.single ⟨Fin.valEmbedding, Fin.valEmbedding,
    Or.inr isBistellarMoveOfDim_subdivided, agreeUnderRenaming_subdivided⟩

/-- Renaming does not change which numbers of vertices the faces have. -/
theorem exists_card_of_mem_map {K : AbstractSimplicialComplex (Fin n)} {f : Fin n ↪ ℕ}
    {w : Finset ℕ} (hw : w ∈ (K.toPreAbstractSimplicialComplex.map f).faces) :
    ∃ u ∈ K.faces, u.card = w.card := by
  obtain ⟨u, hu, rfl⟩ := hw
  exact ⟨u, hu, (Finset.card_image_of_injective u f.injective).symm⟩

/-- Property. A complex without 4-simplices admits no move of dimension four, so it is equivalent
to complexes with the same number of vertices only. -/
theorem numVertices_eq_of_isEmpty_simplex {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} {o : K.stdTriangulation.Orientation 4}
    {o' : L.stdTriangulation.Orientation 4} (h : IsOrientedBistellarEquivalent o o')
    (hK : IsEmpty (K.stdTriangulation.Simplex 4)) : m = n := by
  suffices ∀ y, Relation.ReflTransGen IsOrientedBistellarStep
      ⟨n, K, o⟩ y → y.1 = n ∧ ∀ u ∈ y.2.1.faces, u.card ≤ 4 from (this _ h).1
  intro y hy
  induction hy with
  | refl =>
    refine ⟨rfl, fun u hu => ?_⟩
    by_contra hc
    obtain ⟨w, hw, hw5⟩ := Finset.exists_subset_card_eq (show 5 ≤ u.card by omega)
    exact hK.false ⟨w, (K.isRelLowerSet_faces hu).2 hw (Finset.card_pos.1 (by omega)), hw5⟩
  | @tail b c _ hstep ih =>
    obtain ⟨φ, ψ, hor, -⟩ := hstep
    have hdim : ∀ w ∈ (b.2.1.toPreAbstractSimplicialComplex.map φ).faces, w.card ≤ 4 :=
      fun w hw => let ⟨u, hu, he⟩ := exists_card_of_mem_map hw; he ▸ ih.2 u hu
    rcases hor with he | hmove
    · have hv : ∀ (k : ℕ) (M : AbstractSimplicialComplex (Fin k)) (f : Fin k ↪ ℕ) (x : ℕ),
          {x} ∈ (M.toPreAbstractSimplicialComplex.map f).faces ↔ x ∈ Finset.univ.map f := by
        intro k M f x
        constructor
        · rintro ⟨u, -, hu⟩
          have : x ∈ u.image f := by
            rw [show u.image f = {x} from hu]; exact Finset.mem_singleton_self x
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 this
          exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
        · intro hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
          exact ⟨{i}, M.singleton_mem i, Finset.image_singleton _ _⟩
      have hcard : (Finset.univ.map φ).card = (Finset.univ.map ψ).card :=
        congrArg Finset.card (Finset.ext fun x => by rw [← hv _ b.2.1, he, hv])
      rw [Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin] at hcard
      refine ⟨hcard ▸ ih.1, fun u hu => ?_⟩
      rw [← Finset.card_image_of_injective u ψ.injective]
      exact hdim _ (he.symm ▸ ⟨u, hu, rfl⟩)
    · obtain ⟨A, B, hA, ⟨x, hx⟩, hd, -, hlink, hsum, -⟩ := hmove
      exfalso
      have hA4 := hdim A hA
      have hne : (B.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
      have hmem : B.erase x ∈ ((b.2.1.toPreAbstractSimplicialComplex.map φ).link A).faces := by
        rw [hlink]; exact ⟨hne, Finset.erase_ssubset hx⟩
      have := hdim _ hmem.2.2
      rw [Finset.card_union_of_disjoint hmem.2.1, Finset.card_erase_of_mem hx] at this
      omega

theorem isEmpty_simplex_point : IsEmpty (point.stdTriangulation.Simplex 4) :=
  ⟨fun s => by
    have := Finset.card_le_univ s.1
    rw [s.2.2, Fintype.card_fin] at this
    exact absurd (show 5 ≤ 1 from this) (by decide)⟩

/-- A point is not bistellar equivalent to the sphere. -/
theorem not_isOrientedBistellarEquivalent_point :
    ¬ IsOrientedBistellarEquivalent pointOrientation sphere := fun h =>
  absurd (numVertices_eq_of_isEmpty_simplex h isEmpty_simplex_point) (by decide)

theorem subset_six_of_mem_marked {u : Finset (Fin 11)} (hu : u ∈ marked.faces) (hc : u.card = 5) :
    u ⊆ six := by
  obtain ⟨-, s, hs, hus⟩ := hu
  have key : ∀ s ∈ markedFacets, s ⊆ six ∨ s.card ≤ 2 := by decide +kernel
  rcases key s hs with h | h
  · exact hus.trans h
  · exact absurd (Finset.card_le_card hus) (by omega)

theorem mem_marked_of_subset_six {u : Finset (Fin 11)} (hu : u ⊆ six) (hne : u.Nonempty)
    (hc : u.card ≤ 5) : u ∈ marked.faces := by
  obtain ⟨w, huw, hw, hw5⟩ :=
    Finset.exists_subsuperset_card_eq hu hc (show 5 ≤ six.card by decide)
  exact ⟨hne, w, Finset.mem_union_left _ (Finset.mem_powersetCard.2 ⟨hw, hw5⟩), huw⟩

/-- The vertices joined to `x` by an edge of the marked sphere. -/
def neighbours (x : Fin 11) : Finset (Fin 11) :=
  Finset.univ.filter fun y => y ≠ x ∧ ∃ s ∈ markedFacets, x ∈ s ∧ y ∈ s

/-- One step does not take the marked sphere to its opposite: no move of dimension four keeps the
number of vertices and of facets, and every automorphism fixes the six vertices of the sphere. -/
theorem not_isOrientedBistellarStep_marked :
    ¬ IsOrientedBistellarStep ⟨11, marked, markedOrientation⟩
      ⟨11, marked, negOrientation markedOrientation⟩ := by
  rintro ⟨φ, ψ, hor, hagree⟩
  rcases hor with he | hmove
  · have hex : ∀ i, ∃ j, ψ j = φ i := fun i => by
      have : ({φ i} : Finset ℕ) ∈ (marked.toPreAbstractSimplicialComplex.map φ).faces :=
        ⟨{i}, marked.singleton_mem i, Finset.image_singleton _ _⟩
      rw [show marked.toPreAbstractSimplicialComplex.map φ =
        marked.toPreAbstractSimplicialComplex.map ψ from he] at this
      obtain ⟨u, hu, hu'⟩ := this
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1
        (show φ i ∈ u.image ψ by
          rw [show u.image ψ = {φ i} from hu']; exact Finset.mem_singleton_self _)
      exact ⟨j, hj⟩
    choose σ hσ using hex
    have hinj : Function.Injective σ := fun i j h => φ.injective (by rw [← hσ i, ← hσ j, h])
    have hface : ∀ u ∈ marked.faces, u.image σ ∈ marked.faces := fun u hu => by
      have : u.image φ ∈ (marked.toPreAbstractSimplicialComplex.map ψ).faces := he ▸ ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hv'⟩ := this
      have heq : v.image ψ = (u.image σ).image ψ := by
        rw [Finset.image_image]
        exact hv'.trans (Finset.image_congr fun i _ => (hσ i).symm)
      exact Finset.image_injective ψ.injective heq ▸ hv
    have hsix : ∀ i ∈ six, σ i ∈ six := fun i hi => by
      obtain ⟨w, hiw, hw, hw5⟩ := Finset.exists_subsuperset_card_eq
        (Finset.singleton_subset_iff.2 hi) (show ({i} : Finset (Fin 11)).card ≤ 5 by simp)
        (show 5 ≤ six.card by decide)
      exact subset_six_of_mem_marked
        (hface w (mem_marked_of_subset_six hw (Finset.card_pos.1 (by omega)) hw5.le))
        (by rw [Finset.card_image_of_injective w hinj, hw5])
        (Finset.mem_image_of_mem σ (hiw (Finset.mem_singleton_self i)))
    have hnbr : ∀ i, (neighbours i).card ≤ (neighbours (σ i)).card := fun i => by
      refine Finset.card_le_card_of_injOn σ (fun y hy => ?_) hinj.injOn
      obtain ⟨-, hyi, s, hs, his, hys⟩ := Finset.mem_filter.1 hy
      obtain ⟨-, t, ht, hst⟩ := hface ({i, y} : Finset (Fin 11))
        ⟨Finset.insert_nonempty _ _, s, hs,
          Finset.insert_subset his (Finset.singleton_subset_iff.2 hys)⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj.ne hyi, t, ht,
        hst (Finset.mem_image_of_mem σ (Finset.mem_insert_self _ _)),
        hst (Finset.mem_image_of_mem σ (by simp))⟩
    have hle : ∀ i ∈ six, (σ i : ℕ) ≤ i := fun i hi => by
      have key : ∀ i ∈ six, ∀ j ∈ six,
          (neighbours i).card ≤ (neighbours j).card → (j : ℕ) ≤ i := by decide +kernel
      exact key i hi _ (hsix i hi) (hnbr i)
    have hfix : ∀ k : ℕ, ∀ i ∈ six, (i : ℕ) = k → σ i = i := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hi hik
        rcases Nat.lt_or_eq_of_le (hle i hi) with hlt | heq
        · have := ih _ (hik ▸ hlt) _ (hsix i hi) rfl
          exact absurd (congrArg Fin.val (hinj this)) hlt.ne
        · exact Fin.ext heq
    let s : marked.stdTriangulation.Simplex 4 :=
      ⟨({1, 2, 3, 4, 5} : Finset (Fin 11)),
        mem_marked_of_subset_six (by decide) (by decide) (by decide), rfl⟩
    have hs := hagree s s 1 fun i => by
      have hi : s.vertex i ∈ six :=
        (by decide : ({1, 2, 3, 4, 5} : Finset (Fin 11)) ⊆ six) (s.1.orderEmbOfFin_mem s.2.2 i)
      exact (congrArg ψ (hfix _ _ hi rfl).symm).trans (hσ _)
    simp only [negOrientation, Equiv.Perm.sign_one, one_mul] at hs
    rcases Int.units_eq_one_or (markedOrientation.sign s) with e | e <;> rw [e] at hs <;>
      exact absurd hs (by decide)
  · obtain ⟨A, B, hA, hB, hd, hBnot, hlink, hsum, hL⟩ := hmove
    obtain ⟨a, ha, rfl⟩ := hA
    dsimp only at hd hlink hsum hL
    rcases eq_or_ne B.card 1 with h1 | h1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      have hx : x ∉ (Finset.univ.map φ) := fun hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
        exact hBnot ⟨{i}, marked.singleton_mem i, Finset.image_singleton _ _⟩
      have hA5 : (a.image φ).card = 5 := by omega
      have hsub : insert x (Finset.univ.map φ) ⊆ Finset.univ.map ψ := by
        intro y hy
        have hnot : ¬ a.image φ ⊆ {y} := fun h => by
          have := Finset.card_le_card h
          simp at this
          omega
        have : ({y} : Finset ℕ) ∈ (marked.toPreAbstractSimplicialComplex.map ψ).faces := by
          rw [show marked.toPreAbstractSimplicialComplex.map ψ = _ from hL]
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Or.inr ⟨Finset.singleton_nonempty _, Finset.subset_union_right, hnot⟩
          · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
            exact Or.inl ⟨⟨{i}, marked.singleton_mem i, Finset.image_singleton _ _⟩, hnot⟩
        obtain ⟨u, -, hu⟩ := this
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1
          (show y ∈ u.image ψ by
            rw [show u.image ψ = {y} from hu]; exact Finset.mem_singleton_self y)
        exact Finset.mem_map.2 ⟨j, Finset.mem_univ j, hj⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx, Finset.card_map, Finset.card_map] at this
      exact absurd this (by simp)
    · have h2 : 2 ≤ B.card := by
        have := hB.card_pos
        omega
      have hBsix : B ⊆ six.image φ := by
        intro x hx
        obtain ⟨b, hb, hbx⟩ := Finset.exists_mem_ne h2 x
        have hne : (B.erase b).Nonempty := ⟨x, Finset.mem_erase.2 ⟨hbx.symm, hx⟩⟩
        have hmem : B.erase b ∈ ((marked.toPreAbstractSimplicialComplex.map φ).link
            (a.image φ)).faces := by
          rw [hlink]; exact ⟨hne, Finset.erase_ssubset hb⟩
        obtain ⟨w, hw, hw'⟩ := hmem.2.2
        have hw5 : w.card = 5 := by
          rw [← Finset.card_image_of_injective w φ.injective,
            show w.image φ = _ from hw', Finset.card_union_of_disjoint hmem.2.1,
            Finset.card_erase_of_mem hb]
          omega
        refine Finset.image_subset_image (subset_six_of_mem_marked hw hw5) ?_
        rw [show w.image φ = _ from hw']
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hbx.symm, hx⟩)
      obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.1 hBsix
      refine hBnot ⟨v, mem_marked_of_subset_six hv (Finset.image_nonempty.1 hB) ?_, rfl⟩
      have := Finset.card_pos.2 ((marked.isRelLowerSet_faces ha).1.image φ)
      rw [Finset.card_image_of_injective v φ.injective] at hsum
      omega

theorem reflPL_apply {K : AbstractSimplicialComplex (Fin n)}
    (x : K.toPreAbstractSimplicialComplex.realization.space) : (reflPL K).toEquiv x = x :=
  Subtype.ext rfl

/-- Property. The identity preserves every orientation. -/
theorem isOrientationPreservingPL_refl {K : AbstractSimplicialComplex (Fin n)}
    (o : K.stdTriangulation.Orientation 4) : IsOrientationPreservingPL (reflPL K) o o := by
  intro s t p _ ht _
  simp only [reflPL_apply] at ht ⊢
  by_cases hst : s = t
  · subst hst
    exact mul_self_nonneg _
  · obtain ⟨j, hj⟩ : ∃ j, s.vertex j ∉ t.1 := by
      by_contra hcon
      refine hst (Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (le_of_eq (t.2.2.trans s.2.2.symm))))
      rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, Finset.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact not_not.1 fun hj => hcon ⟨j, hj⟩
    rw [Matrix.det_eq_zero_of_column_eq_zero j fun i => ht i _ hj]
    simp

/-- Property. Piecewise linear homeomorphism is reflexive. -/
theorem isOrientedPLHomeomorphic_refl {K : AbstractSimplicialComplex (Fin n)}
    (o : K.stdTriangulation.Orientation 4) : IsOrientedPLHomeomorphic o o :=
  ⟨reflPL K, isOrientationPreservingPL_refl o⟩

/-- The corners of a 4-simplex, as points of the realisation. -/
def corner {K : AbstractSimplicialComplex (Fin n)} (s : K.stdTriangulation.Simplex 4) (i : Fin 5) :
    K.toPreAbstractSimplicialComplex.realization.space :=
  ⟨Finsupp.single (s.vertex i) 1, K.toPreAbstractSimplicialComplex.realization.subset_space
    ((Geometry.SimplicialComplex.image_single_mem_faces_onFinsupp _ s.1).2 s.2.1)
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (s.1.orderEmbOfFin_mem s.2.2 i)))⟩

theorem det_corner {K : AbstractSimplicialComplex (Fin n)} (s : K.stdTriangulation.Simplex 4) :
    (Matrix.of fun i j => (corner s i : Fin n →₀ ℝ) (s.vertex j)).det = 1 := by
  have : (Matrix.of fun i j => (corner s i : Fin n →₀ ℝ) (s.vertex j)) = 1 := by
    refine Matrix.ext fun i j => ?_
    simp [corner, Matrix.one_apply, Finsupp.single_apply]
  rw [this, Matrix.det_one]

/-- The identity does not carry the orientation of the sphere to the opposite one. -/
theorem not_isOrientationPreservingPL_refl_negOrientation :
    ¬ IsOrientationPreservingPL (reflPL (simplexBoundaryB 4)) sphere (negOrientation sphere) := by
  intro h
  let s : (simplexBoundaryB 4).stdTriangulation.Simplex 4 :=
    TriangulationB.simplexBoundaryB.facet 0
  have hz : ∀ i, ∀ v ∉ s.1, (corner s i : Fin 6 →₀ ℝ) v = 0 := fun i v hv =>
    Finsupp.single_eq_of_ne fun e => hv (e ▸ s.1.orderEmbOfFin_mem s.2.2 i)
  have h1 := h s s (corner s) hz (by simpa only [reflPL_apply] using hz)
    (fun w _ x hx => by simp only [reflPL_apply]; exact hx)
  simp only [reflPL_apply, det_corner] at h1
  have hs : (negOrientation sphere).sign s = -sphere.sign s := rfl
  rw [hs] at h1
  rcases Int.units_eq_one_or (sphere.sign s) with e | e <;> rw [e] at h1 <;> norm_num at h1

/-- The exchange of two vertices as a piecewise linear homeomorphism of the sphere. -/
theorem bijOn_swap : Set.BijOn (Finsupp.lmapDomain ℝ ℝ (Equiv.swap (0 : Fin 6) 1))
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization.space
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization.space := by
  have hmap : (simplexBoundaryB 4).toPreAbstractSimplicialComplex.map (Equiv.swap (0 : Fin 6) 1) =
      (simplexBoundaryB 4).toPreAbstractSimplicialComplex := by
    have key : ∀ u : Finset (Fin 6), (u.Nonempty ∧ u ≠ Finset.univ) →
        ((u.image (Equiv.swap (0 : Fin 6) 1)).Nonempty ∧
          u.image (Equiv.swap (0 : Fin 6) 1) ≠ Finset.univ) := by decide +kernel
    refine PreAbstractSimplicialComplex.ext (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
    · rintro ⟨u, hu, rfl⟩
      exact key u hu
    · exact ⟨_, key w hw, by simp [Finset.image_image, Function.comp_def]⟩
  have himg := Geometry.SimplicialComplex.image_lmapDomain_space_onFinsupp
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex (Equiv.swap (0 : Fin 6) 1)
  rw [hmap] at himg
  exact ⟨fun x hx => himg ▸ Set.mem_image_of_mem _ hx,
    (Finsupp.mapDomain_injective (Equiv.injective _)).injOn, himg.ge⟩

/-- The homeomorphism induced by exchanging the vertices `0` and `1`. -/
def swapPL : PLEquiv (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization :=
  PLEquiv.ofLinearBijOn (finite_faces_onFinsupp _) (finite_faces_onFinsupp _) _ bijOn_swap

theorem swapPL_apply (x : (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization.space)
    (v : Fin 6) :
    (swapPL.toEquiv x : Fin 6 →₀ ℝ) v = (x : Fin 6 →₀ ℝ) (Equiv.swap (0 : Fin 6) 1 v) := by
  show Finsupp.mapDomain _ (x : Fin 6 →₀ ℝ) v = _
  conv_lhs => rw [← Equiv.apply_symm_apply (Equiv.swap (0 : Fin 6) 1) v]
  rw [Finsupp.mapDomain_apply (Equiv.injective _), Equiv.symm_swap]

/-- Example. Exchanging two vertices carries the orientation of the sphere to the opposite one. -/
theorem isOrientedPLHomeomorphic_negOrientation :
    IsOrientedPLHomeomorphic sphere (negOrientation sphere) := by
  suffices IsOrientationPreservingPL swapPL sphere (negOrientation sphere) from ⟨swapPL, this⟩
  intro s t p hs ht _
  simp only [swapPL_apply] at ht ⊢
  set σ := Equiv.swap (0 : Fin 6) 1 with hσ
  by_cases hst : ∀ i, σ (t.vertex i) ∈ s.1
  · have hr : ∀ i, ∃ j, s.vertex j = σ (t.vertex i) := fun i => by
      have := hst i
      rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, Finset.mem_map] at this
      obtain ⟨j, -, hj⟩ := this
      exact ⟨j, hj⟩
    choose f hf using hr
    have hfi : Function.Injective f := fun i j hij =>
      t.vertex.injective (σ.injective (by rw [← hf i, ← hf j, hij]))
    let π : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
    have hsign := agreeUnderRenaming_swap s t π fun i =>
      congrArg (Fin.val (n := 6)) (hf i).symm
    have hdet : (Matrix.of fun i j => (p i : Fin 6 →₀ ℝ) (σ (t.vertex j))).det =
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          (Matrix.of fun i j => (p i : Fin 6 →₀ ℝ) (s.vertex j)).det := by
      have : (Matrix.of fun i j => (p i : Fin 6 →₀ ℝ) (σ (t.vertex j))) =
          (Matrix.of fun i j => (p i : Fin 6 →₀ ℝ) (s.vertex j)).submatrix id π := by
        refine Matrix.ext fun i j => ?_
        show (p i : Fin 6 →₀ ℝ) _ = (p i : Fin 6 →₀ ℝ) (s.vertex (f j))
        rw [hf]
      rw [this, Matrix.det_permute']
    rw [hdet, hsign]
    rw [Units.val_mul, Int.cast_mul]
    generalize (Matrix.of fun i j => (p i : Fin 6 →₀ ℝ) (s.vertex j)).det = d
    generalize ((sphere.sign s : ℤ) : ℝ) = a
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> rw [e] <;> push_cast <;>
      nlinarith [mul_self_nonneg (a * d)]
  · push Not at hst
    obtain ⟨j, hj⟩ := hst
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := Matrix.of fun i j =>
      (p i : Fin 6 →₀ ℝ) (σ (t.vertex j))) j fun i => hs i _ hj]
    simp

/-- A point is not piecewise linearly homeomorphic to the sphere. -/
theorem not_isOrientedPLHomeomorphic_point :
    ¬ IsOrientedPLHomeomorphic pointOrientation sphere := by
  rintro ⟨e, -⟩
  have one : ∀ x : point.toPreAbstractSimplicialComplex.realization.space,
      (x : Fin 1 →₀ ℝ) = Finsupp.single 0 1 := by
    intro x
    obtain ⟨-, h1, -⟩ :=
      (Geometry.SimplicialComplex.mem_space_onFinsupp_iff_support _ _).1 x.2
    rw [Geometry.SimplicialComplex.coordSum_eq_sum (s := Finset.univ)
      fun i hi => absurd (Finset.mem_univ i) hi, Fin.sum_univ_one] at h1
    exact Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h1, Finsupp.single_eq_same]
  let c := fun i => corner (K := simplexBoundaryB 4) (TriangulationB.simplexBoundaryB.facet 0) i
  have h01 : c 0 = c 1 := e.toEquiv.symm.injective
    (Subtype.ext ((one (e.toEquiv.symm (c 0))).trans (one (e.toEquiv.symm (c 1))).symm))
  have := Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val h01)
  exact absurd ((TriangulationB.simplexBoundaryB.facet (n := 4) 0).vertex.injective this)
    (by decide)

/-- The facets of a suspension with poles `2` and `4` of the boundary of a 4-simplex on
`0, 1, 3, 5, 6`: a 4-sphere containing the ball `I` of the (2,4) move of the source. -/
def twoFourBefore : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 5).filter fun s => ¬ (2 ∈ s ↔ 4 ∈ s)

/-- The facets after the (2,4) move that puts the ball `J` in the place of `I`. -/
def twoFourAfter : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 5).filter fun s =>
    (¬ (2 ∈ s ↔ 4 ∈ s) ∧ 6 ∈ s) ∨ (2 ∈ s ∧ 4 ∈ s ∧ 6 ∉ s)

/-- The sphere before the move. -/
abbrev twoFourI : AbstractSimplicialComplex (Fin 7) := ofFacets twoFourBefore (by decide +kernel)

/-- The sphere after the move. -/
abbrev twoFourJ : AbstractSimplicialComplex (Fin 7) := ofFacets twoFourAfter (by decide +kernel)

/-- The orientation with the signs `+`, `+` on the simplices `01235` and `01345` of `I`. -/
def twoFourOrientationI : twoFourI.stdTriangulation.Orientation 4 :=
  orientationOfSigns _ _ (by decide +kernel)
    (fun s => if s ∈ ({{0, 1, 2, 3, 6}, {1, 2, 3, 5, 6}, {1, 3, 4, 5, 6}, {0, 1, 4, 5, 6},
      {0, 1, 3, 4, 6}} : Finset (Finset (Fin 7))) then -1 else 1) (by decide +kernel)

/-- The orientation with the source's signs `+`, `+`, `+`, `-` on the simplices of `J`. -/
def twoFourOrientationJ : twoFourJ.stdTriangulation.Orientation 4 :=
  orientationOfSigns _ _ (by decide +kernel)
    (fun s => if s ∈ ({{0, 1, 2, 3, 6}, {1, 2, 3, 5, 6}, {1, 3, 4, 5, 6}, {0, 1, 4, 5, 6},
      {0, 1, 3, 4, 6}, {1, 2, 3, 4, 5}} : Finset (Finset (Fin 7))) then -1 else 1)
      (by decide +kernel)

/-- Faces of a renamed complex whose renaming is the inclusion in the numbers. -/
theorem mem_map_val {N : ℕ} (K : AbstractSimplicialComplex (Fin N)) (u : Finset (Fin N)) :
    u.image Fin.valEmbedding ∈ (K.toPreAbstractSimplicialComplex.map Fin.valEmbedding).faces ↔
      u ∈ K.faces :=
  (Finset.image_injective Fin.valEmbedding.injective).mem_set_image

/-- The exchange of `I` for `J` is a bistellar move. -/
theorem isBistellarMoveOfDim_twoFour :
    (twoFourI.toPreAbstractSimplicialComplex.map Fin.valEmbedding).IsBistellarMoveOfDim 4
      (twoFourJ.toPreAbstractSimplicialComplex.map Fin.valEmbedding) := by
  let A : Finset (Fin 7) := {0, 1, 3, 5}
  let B : Finset (Fin 7) := {2, 4}
  have hsmall : ∀ w ∈ (twoFourI.toPreAbstractSimplicialComplex.map Fin.valEmbedding).faces,
      ∃ u : Finset (Fin 7), u.image Fin.valEmbedding = w := by
    rintro _ ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩
  have hK : ∀ u : Finset (Fin 7), u.image Fin.valEmbedding ∈
      (twoFourI.toPreAbstractSimplicialComplex.map Fin.valEmbedding).faces ↔
        u.Nonempty ∧ ∃ s ∈ twoFourBefore, u ⊆ s := mem_map_val twoFourI
  have hL : ∀ u : Finset (Fin 7), u.image Fin.valEmbedding ∈
      (twoFourJ.toPreAbstractSimplicialComplex.map Fin.valEmbedding).faces ↔
        u.Nonempty ∧ ∃ s ∈ twoFourAfter, u ⊆ s := mem_map_val twoFourJ
  refine ⟨A.image Fin.valEmbedding, B.image Fin.valEmbedding, (hK A).2 (by decide +kernel),
    by decide, by decide, fun h => absurd ((hK B).1 h) (by decide +kernel), ?_, by decide, ?_⟩
  · refine Set.ext fun t => ⟨?_, ?_⟩
    · rintro ⟨hne, hd, hu⟩
      obtain ⟨u, rfl⟩ := hsmall _ (((twoFourI.toPreAbstractSimplicialComplex.map
        Fin.valEmbedding).isRelLowerSet_faces hu).2 Finset.subset_union_left hne)
      rw [← Finset.image_union, hK] at hu
      rw [Finset.disjoint_image Fin.valEmbedding.injective] at hd
      refine ⟨hne, (Finset.image_ssubset_image Fin.valEmbedding.injective).2 ?_⟩
      have hne' := Finset.image_nonempty.1 hne
      clear hK hL hsmall hne
      revert hu hd hne'
      revert u
      decide +kernel
    · rintro ⟨hne, hss⟩
      obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hss.subset
      rw [Finset.image_ssubset_image Fin.valEmbedding.injective] at hss
      refine ⟨hne, ?_, ?_⟩
      · rw [Finset.disjoint_image Fin.valEmbedding.injective]
        clear hK hL hsmall
        revert hss
        revert u
        decide +kernel
      · rw [← Finset.image_union, hK]
        clear hK hL hsmall
        have hne' := Finset.image_nonempty.1 hne
        clear hne
        revert hss hne'
        revert u
        decide +kernel
  · refine PreAbstractSimplicialComplex.ext (Set.ext fun w => ?_)
    have key : ∀ u : Finset (Fin 7), (u.Nonempty ∧ ∃ s ∈ twoFourAfter, u ⊆ s) ↔
        ((u.Nonempty ∧ ∃ s ∈ twoFourBefore, u ⊆ s) ∧ ¬ A ⊆ u) ∨
          (u.Nonempty ∧ u ⊆ A ∪ B ∧ ¬ A ⊆ u) := by decide +kernel
    by_cases hw : ∃ u : Finset (Fin 7), u.image Fin.valEmbedding = w
    · obtain ⟨u, rfl⟩ := hw
      show _ ↔ (_ ∧ _) ∨ (_ ∧ _ ∧ _)
      rw [hL, hK, ← Finset.image_union,
        Finset.image_subset_image_iff Fin.valEmbedding.injective,
        Finset.image_subset_image_iff Fin.valEmbedding.injective, Finset.image_nonempty]
      exact key u
    · refine ⟨fun ⟨u, _, h⟩ => absurd ⟨u, h⟩ hw, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h, -⟩)
      · exact absurd (hsmall w h) hw
      · rw [← Finset.image_union] at h
        obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 h
        exact absurd ⟨u, rfl⟩ hw

/-- Without renaming two orientations agree as soon as they do on the common simplices. -/
theorem agreeUnderRenaming_val {N : ℕ} {K L : AbstractSimplicialComplex (Fin N)}
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (h : ∀ (s : K.stdTriangulation.Simplex 4) (t : L.stdTriangulation.Simplex 4), s.1 = t.1 →
      o'.sign t = o.sign s) :
    AgreeUnderRenaming Fin.valEmbedding Fin.valEmbedding o o' := by
  intro s t π hv
  obtain rfl : π = 1 := eq_one_of_strictMono_comp
    (Fin.val_strictMono.comp s.vertex.strictMono) (Fin.val_strictMono.comp t.vertex.strictMono) hv
  rw [Equiv.Perm.sign_one, one_mul]
  refine h s t ?_
  rw [← Finset.map_orderEmbOfFin_univ t.1 t.2.2, ← Finset.map_orderEmbOfFin_univ s.1 s.2.2]
  exact (congrArg (Finset.map · Finset.univ)
    (Function.Embedding.ext fun i => Fin.val_injective (hv i))).symm

/-- Example. The (2,4) move takes the orientation with `+01235`, `+01345` to the one with
`+01234`, `+01245`, `+02345`, `-12345`. -/
theorem isOrientedBistellarEquivalent_twoFour :
    IsOrientedBistellarEquivalent twoFourOrientationI twoFourOrientationJ := by
  refine Relation.ReflTransGen.single ⟨Fin.valEmbedding, Fin.valEmbedding,
    Or.inr isBistellarMoveOfDim_twoFour, agreeUnderRenaming_val fun s t hst => ?_⟩
  show (if t.1 ∈ _ then _ else _) = (if s.1 ∈ _ then (-1 : ℤˣ) else 1)
  have hs : s.1 ∈ twoFourBefore := by
    obtain ⟨⟨-, u, hu, hsu⟩, hcard⟩ := s.2
    exact (Finset.eq_of_subset_of_card_le hsu
      (by rw [hcard, (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hu).1).2])) ▸ hu
  rw [← hst]
  revert hs
  generalize s.1 = u
  revert u
  decide +kernel

/-- An orientation agreeing with that of `I` outside the move has on `J` the signs of the source:
`ε(01234) = ε(01245) = ε(02345) = 1` and `ε(12345) = -1`. -/
theorem sign_eq_of_agreeUnderRenaming_twoFour {o' : twoFourJ.stdTriangulation.Orientation 4}
    (h : AgreeUnderRenaming Fin.valEmbedding Fin.valEmbedding twoFourOrientationI o')
    (t : twoFourJ.stdTriangulation.Simplex 4) (ht : 6 ∉ t.1) :
    o'.sign t = if t.1 = {1, 2, 3, 4, 5} then -1 else 1 := by
  classical
  let F : Finset (Fin 7) → ℤˣ := fun u =>
    if hu : u ∈ twoFourJ.faces ∧ u.card = 5 then o'.sign ⟨u, hu⟩ else 1
  have hF : ∀ t : twoFourJ.stdTriangulation.Simplex 4, F t.1 = o'.sign t := fun t => dif_pos t.2
  have hmem : ∀ u ∈ twoFourAfter, u ∈ twoFourJ.faces ∧ u.card = 5 := fun u hu => by
    have hc := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hu).1).2
    exact ⟨⟨Finset.card_pos.1 (by omega), u, hu, subset_rfl⟩, hc⟩
  have hold : ∀ u ∈ twoFourAfter, 6 ∈ u →
      F u = if u ∈ ({{0, 1, 2, 3, 6}, {1, 2, 3, 5, 6}, {1, 3, 4, 5, 6}, {0, 1, 4, 5, 6},
        {0, 1, 3, 4, 6}} : Finset (Finset (Fin 7))) then -1 else 1 := by
    intro u hu h6
    have hu' : u ∈ twoFourBefore := by
      revert u
      decide +kernel
    have hc := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hu).1).2
    let s : twoFourI.stdTriangulation.Simplex 4 :=
      ⟨u, ⟨Finset.card_pos.1 (by omega), u, hu', subset_rfl⟩, hc⟩
    have := h s ⟨u, hmem u hu⟩ 1 fun i => rfl
    rw [Equiv.Perm.sign_one, one_mul] at this
    exact (dif_pos (hmem u hu)).trans this
  have hcyc : ∀ r ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
      ∑ u ∈ twoFourAfter, ∑ v ∈ u,
        (if u.erase v = r then (-1 : ℤ) ^ (u.filter (· < v)).card * (F u : ℤ) else 0) = 0 := by
    intro r hr
    rw [Finset.mem_powersetCard] at hr
    by_cases hrf : r ∈ twoFourJ.faces
    swap
    · refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => if_neg ?_
      intro e
      exact hrf ((twoFourJ.isRelLowerSet_faces (hmem u hu).1).2 (e ▸ Finset.erase_subset _ _)
        (Finset.card_pos.1 (by omega)))
    have hb := o'.boundary_eq_zero r hrf
    rw [finsum_eq_sum_of_fintype] at hb
    refine Eq.trans ?_ hb
    symm
    refine Finset.sum_bij (fun s _ => s.1) (fun s _ => ?_) (fun _ _ _ _ e => Subtype.ext e)
      (fun b hb => ⟨⟨b, hmem b hb⟩, Finset.mem_univ _, rfl⟩) (fun s _ => ?_)
    · obtain ⟨⟨-, u, hu, hsu⟩, hcard⟩ := s.2
      exact (Finset.eq_of_subset_of_card_le hsu
        (by rw [hcard, (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hu).1).2])) ▸ hu
    · conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.map_orderEmbOfFin_univ, RelEmbedding.coe_toEmbedding,
        card_filter_lt_orderEmbOfFin, hF]
      rfl
  have ht' : t.1 ∈ twoFourAfter := by
    obtain ⟨⟨-, u, hu, hsu⟩, hcard⟩ := t.2
    exact (Finset.eq_of_subset_of_card_le hsu
      (by rw [hcard, (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hu).1).2])) ▸ hu
  rw [← hF]
  have e0 := hcyc {0, 1, 2, 3} (by decide)
  have e1 := hcyc {0, 1, 2, 5} (by decide)
  have e2 := hcyc {0, 2, 3, 5} (by decide)
  have e3 := hcyc {1, 2, 3, 5} (by decide)
  have g0 := hold {0, 1, 2, 3, 6} (by decide +kernel) (by decide)
  have g1 := hold {0, 1, 2, 5, 6} (by decide +kernel) (by decide)
  have g2 := hold {0, 2, 3, 5, 6} (by decide +kernel) (by decide)
  have g3 := hold {1, 2, 3, 5, 6} (by decide +kernel) (by decide)
  have hA : twoFourAfter = {{0, 1, 2, 3, 6}, {0, 1, 2, 5, 6}, {0, 1, 3, 4, 6}, {0, 1, 4, 5, 6},
      {0, 2, 3, 5, 6}, {0, 3, 4, 5, 6}, {1, 2, 3, 5, 6}, {1, 3, 4, 5, 6}, {0, 1, 2, 3, 4},
      {0, 1, 2, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}} := by decide +kernel
  have p0 : ((F {0, 1, 2, 3, 4} : ℤˣ) : ℤ) = 1 := by
    simp (decide := true) [hA, g0] at e0
    omega
  have p1 : ((F {0, 1, 2, 4, 5} : ℤˣ) : ℤ) = 1 := by
    simp (decide := true) [hA, g1] at e1
    omega
  have p2 : ((F {0, 2, 3, 4, 5} : ℤˣ) : ℤ) = 1 := by
    simp (decide := true) [hA, g2] at e2
    omega
  have p3 : ((F {1, 2, 3, 4, 5} : ℤˣ) : ℤ) = -1 := by
    simp (decide := true) [hA, g3] at e3
    omega
  have hcases : ∀ u ∈ twoFourAfter, (6 : Fin 7) ∉ u → u = {0, 1, 2, 3, 4} ∨ u = {0, 1, 2, 4, 5} ∨
      u = {0, 2, 3, 4, 5} ∨ u = {1, 2, 3, 4, 5} := by decide +kernel
  apply Units.ext
  rcases hcases _ ht' ht with e | e | e | e <;> rw [e] <;>
    first
    | rw [if_neg (by decide), p0]; rfl
    | rw [if_neg (by decide), p1]; rfl
    | rw [if_neg (by decide), p2]; rfl
    | rw [if_pos rfl, p3]; rfl

/-- Property. Oriented bistellar equivalence implies orientation-preserving piecewise linear
homeomorphism, for complexes of dimension four. -/
theorem isOrientedPLHomeomorphic_of_isOrientedBistellarEquivalent
    {K : AbstractSimplicialComplex (Fin n)} {L : AbstractSimplicialComplex (Fin m)}
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (hdim : ∀ s ∈ K.faces, s.card ≤ 5) (h : IsOrientedBistellarEquivalent o o') :
    IsOrientedPLHomeomorphic o o' :=
  IsOrientedBistellarEquivalent.isOrientedPLHomeomorphic hdim h

/-- Property. Piecewise linear homeomorphism of oriented complexes is symmetric. -/
theorem isOrientedPLHomeomorphic_symm {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} {o : K.stdTriangulation.Orientation 4}
    {o' : L.stdTriangulation.Orientation 4} (h : IsOrientedPLHomeomorphic o o') :
    IsOrientedPLHomeomorphic o' o :=
  IsOrientedPLHomeomorphic.symm h

/-- Property. Piecewise linear homeomorphism of oriented complexes of dimension four is
transitive. -/
theorem isOrientedPLHomeomorphic_trans {l : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} {M : AbstractSimplicialComplex (Fin l)}
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    {o'' : M.stdTriangulation.Orientation 4} (hdim : ∀ t ∈ L.faces, t.card ≤ 5)
    (h : IsOrientedPLHomeomorphic o o') (h' : IsOrientedPLHomeomorphic o' o'') :
    IsOrientedPLHomeomorphic o o'' :=
  IsOrientedPLHomeomorphic.trans hdim h h'

/-- Property. A homeomorphism carries an orientation to one orientation only. -/
theorem sign_eq_of_isOrientationPreservingPL {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
    {e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization} {o : K.stdTriangulation.Orientation 4}
    {o₁ o₂ : L.stdTriangulation.Orientation 4} (h₁ : IsOrientationPreservingPL e o o₁)
    (h₂ : IsOrientationPreservingPL e o o₂) : o₁.sign = o₂.sign :=
  IsOrientationPreservingPL.sign_eq hdim h₁ h₂

theorem card_le_of_mem_simplexBoundary {s : Finset (Fin 6)}
    (hs : s ∈ (simplexBoundaryB 4).faces) : s.card ≤ 5 := by
  have h : s.card < Fintype.card (Fin 6) := s.card_lt_iff_ne_univ.2 hs.2
  rw [Fintype.card_fin] at h
  omega

/-- No homeomorphism preserves the orientation of the sphere to both of its orientations. -/
theorem not_isOrientationPreservingPL_both {e : PLEquiv
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization}
    (h : IsOrientationPreservingPL e sphere sphere) :
    ¬ IsOrientationPreservingPL e sphere (negOrientation sphere) := fun h' => by
  have := congrFun (sign_eq_of_isOrientationPreservingPL
    (fun _ hs => card_le_of_mem_simplexBoundary hs) h h')
    (TriangulationB.simplexBoundaryB.facet 0)
  simp only [negOrientation] at this
  rcases Int.units_eq_one_or (sphere.sign (TriangulationB.simplexBoundaryB.facet 0))
    with e' | e' <;> rw [e'] at this <;> exact absurd this (by decide)

/-- A piecewise linear homeomorphism given by a linear map preserves orientations when, for the
4-simplices `s` and `t` with the images of the vertices of `s` in the plane of `t`, the signs and
the determinant of the map have non-negative product. -/
theorem isOrientationPreservingPL_of_linear {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} {o : K.stdTriangulation.Orientation 4}
    {o' : L.stdTriangulation.Orientation 4}
    {e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization}
    (Φ : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin m →₀ ℝ))
    (he : ∀ x, (e.toEquiv x : Fin m →₀ ℝ) = Φ (x : Fin n →₀ ℝ))
    (h : ∀ (s : K.stdTriangulation.Simplex 4) (t : L.stdTriangulation.Simplex 4),
      (∀ j, ∀ v ∉ t.1, Φ (Finsupp.single (s.vertex j) 1) v = 0) →
        0 ≤ ((o.sign s : ℤ) : ℝ) * ((o'.sign t : ℤ) : ℝ) *
          (Matrix.of fun j l => Φ (Finsupp.single (s.vertex j) 1) (t.vertex l)).det) :
    IsOrientationPreservingPL e o o' := by
  intro s t p hs ht _
  simp only [he] at ht ⊢
  set P := Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j) with hP
  have hp : ∀ i, (p i : Fin n →₀ ℝ) = ∑ j, P i j • Finsupp.single (s.vertex j) (1 : ℝ) := by
    intro i
    refine Finsupp.ext fun v => ?_
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_single, smul_eq_mul, mul_one,
      hP, Matrix.of_apply, Finsupp.single_apply]
    by_cases hv : v ∈ s.1
    · rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, Finset.mem_map] at hv
      obtain ⟨l, -, rfl⟩ := hv
      show _ = ∑ j, if s.vertex j = s.vertex l then _ else _
      rw [Finset.sum_eq_single l (fun j _ hj => if_neg fun he => hj (s.vertex.injective he))
        fun hl => absurd (Finset.mem_univ l) hl]
      exact (if_pos rfl).symm
    · rw [hs i v hv]
      refine (Finset.sum_eq_zero fun j _ => if_neg ?_).symm
      intro hj
      exact hv (hj ▸ s.1.orderEmbOfFin_mem s.2.2 j)
  have hΦ : ∀ i v, Φ (p i : Fin n →₀ ℝ) v =
      ∑ j, P i j * Φ (Finsupp.single (s.vertex j) 1) v := by
    intro i v
    rw [hp i, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  have hM : (Matrix.of fun i l => Φ (p i : Fin n →₀ ℝ) (t.vertex l)) =
      P * Matrix.of fun j l => Φ (Finsupp.single (s.vertex j) 1) (t.vertex l) :=
    Matrix.ext fun i l => by rw [Matrix.mul_apply]; exact hΦ i _
  rw [hM, Matrix.det_mul]
  by_cases hin : ∀ j, ∀ v ∉ t.1, Φ (Finsupp.single (s.vertex j) 1) v = 0
  · refine (mul_nonneg (h s t hin) (mul_self_nonneg P.det)).trans_eq ?_
    ring
  · push Not at hin
    obtain ⟨j, v, hv, hne⟩ := hin
    have hP0 : P.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1
      ⟨fun j => Φ (Finsupp.single (s.vertex j) 1) v, fun h0 => hne (congrFun h0 j),
        funext fun i => (hΦ i v).symm.trans (ht i v hv)⟩
    simp [hP0]

/-- The linear map that puts the new vertex `6` of the subdivided sphere at the barycentre of the
facet `01234`. -/
def collapseSix : (Fin 7 →₀ ℝ) →ₗ[ℝ] (Fin 6 →₀ ℝ) where
  toFun x := Finsupp.equivFunOnFinite.symm
    fun i => x i.castSucc + if i = 5 then 0 else x 6 / 5
  map_add' x y := Finsupp.ext fun i => by
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := Finsupp.ext fun i => by
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

@[simp] theorem collapseSix_apply (x : Fin 7 →₀ ℝ) (i : Fin 6) :
    collapseSix x i = x i.castSucc + if i = 5 then 0 else x 6 / 5 := rfl

theorem mem_space_iff_of_univ {N : ℕ} (K : AbstractSimplicialComplex (Fin N)) (x : Fin N →₀ ℝ) :
    x ∈ K.toPreAbstractSimplicialComplex.realization.space ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ x.support ∈ K.faces := by
  refine (mem_space_onFinsupp_iff_support _ _).trans ?_
  rw [coordSum_eq_sum (s := Finset.univ) fun i hi => absurd (Finset.mem_univ i) hi]

/-- A face of the subdivided sphere leaves out one of the old vertices `0, …, 4`, and a face at
the new vertex leaves out `5`. -/
theorem exists_notMem_of_mem_subdivided {u : Finset (Fin 7)} (hu : u ∈ subdivided.faces) :
    (∃ i : Fin 6, i ≠ 5 ∧ i.castSucc ∉ u) ∧ ((6 : Fin 7) ∈ u → (5 : Fin 7) ∉ u) := by
  obtain ⟨-, w, hw, huw⟩ := hu
  have key : ∀ w ∈ subdividedFacets, (∃ i : Fin 6, i ≠ 5 ∧ i.castSucc ∉ w) ∧
      ((6 : Fin 7) ∈ w → (5 : Fin 7) ∉ w) := by decide +kernel
  obtain ⟨⟨i, hi, hiw⟩, h65⟩ := key w hw
  exact ⟨⟨i, hi, fun h => hiw (huw h)⟩, fun h6 h5 => h65 (huw h6) (huw h5)⟩

theorem bijOn_collapseSix : Set.BijOn collapseSix
    subdivided.toPreAbstractSimplicialComplex.realization.space
    (simplexBoundaryB 4).toPreAbstractSimplicialComplex.realization.space := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h1, hf⟩ := (mem_space_iff_of_univ _ x).1 hx
    obtain ⟨⟨i, hi5, hi⟩, h65⟩ := exists_notMem_of_mem_subdivided hf
    have hsum : ∑ i, collapseSix x i = 1 := by
      rw [← h1]
      simp (decide := true) only [collapseSix_apply, Fin.sum_univ_six, Fin.sum_univ_seven,
        if_false, if_true]
      show x 0 + _ + (x 1 + _) + (x 2 + _) + (x 3 + _) + (x 4 + _) + (x 5 + 0) = _
      ring
    refine (mem_space_iff_of_univ _ _).2 ⟨fun j => ?_, hsum, ?_, ?_⟩
    · rw [collapseSix_apply]
      have := h0 6
      split_ifs <;> linarith [h0 j.castSucc]
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      rw [hne] at hsum
      simp at hsum
    · intro huniv
      by_cases h6 : (6 : Fin 7) ∈ x.support
      · have h5 : x 5 = 0 := Finsupp.notMem_support_iff.1 (h65 h6)
        have : (5 : Fin 6) ∈ (collapseSix x).support := huniv ▸ Finset.mem_univ _
        rw [Finsupp.mem_support_iff, collapseSix_apply, if_pos rfl, add_zero] at this
        exact this h5
      · have : i ∈ (collapseSix x).support := huniv ▸ Finset.mem_univ _
        rw [Finsupp.mem_support_iff, collapseSix_apply, if_neg hi5,
          Finsupp.notMem_support_iff.1 h6, Finsupp.notMem_support_iff.1 hi] at this
        simp at this
  · obtain ⟨x0, -, xf⟩ := (mem_space_iff_of_univ _ x).1 hx
    obtain ⟨y0, -, yf⟩ := (mem_space_iff_of_univ _ y).1 hy
    obtain ⟨⟨i, hi5, hi⟩, -⟩ := exists_notMem_of_mem_subdivided xf
    obtain ⟨⟨j, hj5, hj⟩, -⟩ := exists_notMem_of_mem_subdivided yf
    have e : ∀ k : Fin 6, x k.castSucc + (if k = 5 then 0 else x 6 / 5) =
        y k.castSucc + (if k = 5 then 0 else y 6 / 5) := fun k => by
      rw [← collapseSix_apply, ← collapseSix_apply, hxy]
    have hi' := e i
    have hj' := e j
    rw [if_neg hi5, if_neg hi5, Finsupp.notMem_support_iff.1 hi] at hi'
    rw [if_neg hj5, if_neg hj5, Finsupp.notMem_support_iff.1 hj] at hj'
    have h6 : x 6 = y 6 := le_antisymm (by linarith [x0 j.castSucc]) (by linarith [y0 i.castSucc])
    refine Finsupp.ext fun k => ?_
    rcases Fin.eq_castSucc_or_eq_last k with ⟨l, rfl⟩ | rfl
    · have := e l
      rw [h6] at this
      exact add_right_cancel this
    · exact h6
  · obtain ⟨h0, h1, hf⟩ := (mem_space_iff_of_univ _ y).1 hy
    have hsup : ∃ k : Fin 6, y k = 0 := by
      by_contra hc
      exact hf.2 (Finset.eq_univ_iff_forall.2 fun k => Finsupp.mem_support_iff.2 fun h => hc ⟨k, h⟩)
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image ((Finset.univ : Finset (Fin 6)).erase 5)
      (fun k => y k) ⟨0, by decide⟩
    have ha5 : a ≠ 5 := (Finset.mem_erase.1 ha).1
    let x : Fin 7 →₀ ℝ := Finsupp.equivFunOnFinite.symm
      (Fin.snoc (fun k : Fin 6 => if k = 5 then y k else y k - y a) (5 * y a))
    have hxc : ∀ k : Fin 6, x k.castSucc = if k = 5 then y k else y k - y a := fun k => by
      simp [x]
    have hx6 : x 6 = 5 * y a := by
      show (Fin.snoc (fun k : Fin 6 => if k = 5 then y k else y k - y a) (5 * y a) :
        Fin 7 → ℝ) (Fin.last 6) = _
      rw [Fin.snoc_last]
    have himg : collapseSix x = y := Finsupp.ext fun k => by
      rw [collapseSix_apply, hxc, hx6]
      split_ifs <;> ring
    have hxpos : ∀ k, 0 ≤ x k := fun k => by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨l, rfl⟩ | rfl
      · rw [hxc]
        split_ifs with hl
        · exact h0 l
        · linarith [hmin l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)]
      · exact hx6 ▸ mul_nonneg (by norm_num) (h0 a)
    have hxsum : ∑ k, x k = 1 := by
      rw [Fin.sum_univ_castSucc, show x (Fin.last 6) = _ from hx6, ← h1]
      simp only [hxc, Fin.sum_univ_six]
      simp (decide := true) only [if_false, if_true]
      ring
    refine ⟨x, (mem_space_iff_of_univ _ _).2 ⟨hxpos, hxsum, ?_, ?_⟩, himg⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      rw [hne] at hxsum
      simp at hxsum
    · have key : ∀ u : Finset (Fin 7), ∀ a : Fin 6, a ≠ 5 → a.castSucc ∉ u →
          ((6 : Fin 7) ∉ u ∨ (5 : Fin 7) ∉ u) → ∃ w ∈ subdividedFacets, u ⊆ w := by
        decide +kernel
      refine key _ a ha5 (Finsupp.notMem_support_iff.2 (by rw [hxc, if_neg ha5, sub_self])) ?_
      by_cases hya : y a = 0
      · exact Or.inl (Finsupp.notMem_support_iff.2 (by rw [hx6, hya, mul_zero]))
      · obtain ⟨k, hk⟩ := hsup
        have hk5 : k = 5 := by
          by_contra hk5
          exact hya (le_antisymm
            ((hmin k (Finset.mem_erase.2 ⟨hk5, Finset.mem_univ k⟩)).trans hk.le) (h0 a))
        refine Or.inr (Finsupp.notMem_support_iff.2 ?_)
        show x (Fin.castSucc 5) = 0
        rw [hxc, if_pos rfl, ← hk5, hk]

/-- Example. The boundary of the 5-simplex with a facet subdivided is orientation-preservingly
piecewise linearly homeomorphic to it: a complex with another number of vertices. -/
theorem isOrientedPLHomeomorphic_subdivided :
    IsOrientedPLHomeomorphic subdividedOrientation sphere := by
  refine ⟨PLEquiv.ofLinearBijOn (finite_faces_onFinsupp _) (finite_faces_onFinsupp _) collapseSix
    bijOn_collapseSix, isOrientationPreservingPL_of_linear collapseSix (fun _ => rfl)
      fun s t hst => ?_⟩
  obtain ⟨b, rfl⟩ := (TriangulationB.simplexBoundaryB.facetEquiv 4).surjective t
  rw [TriangulationB.simplexBoundaryB.facetEquiv_apply] at hst ⊢
  rw [TriangulationB.simplexBoundaryB.orientation_sign_facet]
  show 0 ≤ ((((-1 : ℤˣ) ^ ((∑ x ∈ s.1, (x : ℕ)) + 1) : ℤˣ) : ℤ) : ℝ) * _ * _
  let M : Fin 7 → Fin 6 → ℤ := fun j i =>
    if j = 6 then (if i = 5 then 0 else 1) else (if i.castSucc = j then 1 else 0)
  let d : Fin 7 → ℝ := fun j => if j = 6 then 1 / 5 else 1
  have hΦ : ∀ j i, collapseSix (Finsupp.single j 1) i = d j * (M j i : ℝ) := by
    intro j i
    rw [collapseSix_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [M, d]
    by_cases hj : j = 6
    · subst hj
      have h6 : (6 : Fin 7) ≠ i.castSucc := fun e => (Fin.castSucc_lt_last i).ne e.symm
      simp only [if_neg h6, if_true, zero_add]
      split_ifs <;> simp
    · rw [if_neg hj, if_neg hj, if_neg hj]
      by_cases hji : i.castSucc = j
      · rw [if_pos hji.symm, if_pos hji]; simp
      · rw [if_neg (fun e => hji e.symm), if_neg hji]; simp
  have hdet : (Matrix.of fun j l => collapseSix (Finsupp.single (s.vertex j) 1)
      (b.succAbove l)).det = (∏ j, d (s.vertex j)) *
        (((Matrix.of fun j l => M (s.vertex j) (b.succAbove l)).det : ℤ) : ℝ) := by
    simp only [hΦ]
    rw [← eq_intCast (Int.castRingHom ℝ), RingHom.map_det]
    exact Matrix.det_mul_column (fun j => d (s.vertex j))
      (Matrix.of fun j l => (M (s.vertex j) (b.succAbove l) : ℝ))
  have hz : ∀ j, M (s.vertex j) b = 0 := by
    intro j
    have hb : b ∉ (TriangulationB.simplexBoundaryB.facet (n := 4) b).1 :=
      Finset.notMem_erase b _
    have := hst j b hb
    rw [hΦ] at this
    rcases mul_eq_zero.1 this with h | h
    · simp only [d] at h
      split_ifs at h <;> norm_num at h
    · exact_mod_cast h
  have hsign : 0 ≤ ((((-1 : ℤˣ) ^ ((∑ x ∈ s.1, (x : ℕ)) + 1) : ℤˣ) : ℤ)) *
      ((((-1 : ℤˣ) ^ (b : ℕ) : ℤˣ)) : ℤ) *
        (Matrix.of fun j l => M (s.vertex j) (b.succAbove l)).det := by
    let f : Fin 7 → Fin 6 → Fin 5 → Fin 7 := fun a c j => a.succAbove (c.succAbove j)
    have key : ∀ (a : Fin 7) (c b : Fin 6), Finset.univ.image (f a c) ∈ subdividedFacets →
        (∀ j, M (f a c j) b = 0) →
        0 ≤ ((((-1 : ℤˣ) ^ ((∑ x ∈ Finset.univ.image (f a c), (x : ℕ)) + 1) : ℤˣ) : ℤ)) *
          ((((-1 : ℤˣ) ^ (b : ℕ) : ℤˣ)) : ℤ) *
            (Matrix.of fun j l => M (f a c j) (b.succAbove l)).det := by
      decide +kernel
    have hs : s.1 ∈ subdividedFacets := by
      obtain ⟨⟨-, u, hu, hsu⟩, hcard⟩ := s.2
      exact (Finset.eq_of_subset_of_card_le hsu
        (by rw [hcard, (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hu).1).2])) ▸ hu
    obtain ⟨a, c, hac⟩ : ∃ a c, Finset.univ.image (f a c) = s.1 := by
      revert hs
      generalize s.1 = u
      revert u
      decide +kernel
    have hv : (s.vertex : Fin 5 → Fin 7) = f a c := by
      refine (Finset.orderEmbOfFin_unique s.2.2 (fun j => ?_) ?_).symm
      · rw [← hac]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · exact (Fin.strictMono_succAbove a).comp (Fin.strictMono_succAbove c)
    simp only [funext_iff] at hv
    simp only [hv] at hz ⊢
    rw [← hac] at hs ⊢
    exact key a c b hs hz
  have hvx : (Matrix.of fun j l => collapseSix (Finsupp.single (s.vertex j) 1)
      ((TriangulationB.simplexBoundaryB.facet (n := 4) b).vertex l)) =
      Matrix.of fun j l => collapseSix (Finsupp.single (s.vertex j) 1) (b.succAbove l) :=
    Matrix.ext fun j l => congrArg (fun i => collapseSix (Finsupp.single (s.vertex j) 1) i)
      (TriangulationB.simplexBoundaryB.facet_vertex b l)
  refine le_of_le_of_eq ?_ (congrArg (fun A : Matrix (Fin 5) (Fin 5) ℝ => _ * _ * A.det) hvx.symm)
  rw [hdet]
  have hsign' : (0 : ℝ) ≤ ((((-1 : ℤˣ) ^ ((∑ x ∈ s.1, (x : ℕ)) + 1) : ℤˣ) : ℤ) : ℝ) *
      (((((-1 : ℤˣ) ^ (b : ℕ) : ℤˣ)) : ℤ) : ℝ) *
        (((Matrix.of fun j l => M (s.vertex j) (b.succAbove l)).det : ℤ) : ℝ) := by
    exact_mod_cast hsign
  have hd : (0 : ℝ) ≤ ∏ j, d (s.vertex j) := Finset.prod_nonneg fun j _ => by
    simp only [d]
    split_ifs <;> norm_num
  nlinarith [mul_nonneg hd hsign']

/-- Example. In either direction, and with either orientation of the sphere. -/
theorem isOrientedPLHomeomorphic_subdivided_negOrientation :
    IsOrientedPLHomeomorphic subdividedOrientation (negOrientation sphere) ∧
      IsOrientedPLHomeomorphic sphere subdividedOrientation :=
  ⟨isOrientedPLHomeomorphic_trans (fun _ hs => card_le_of_mem_simplexBoundary hs)
    isOrientedPLHomeomorphic_subdivided isOrientedPLHomeomorphic_negOrientation,
    isOrientedPLHomeomorphic_symm isOrientedPLHomeomorphic_subdivided⟩

/-- Non-example. Two orientations of one complex, four cones over the boundary of a 4-simplex with
an edge between two apices, are not piecewise linearly homeomorphic although the complex is
homeomorphic to itself: the relation depends on the orientations. -/
theorem not_isOrientedPLHomeomorphic_markedSheets :
    Nonempty (PLEquiv MarkedSheets.complex.toPreAbstractSimplicialComplex.realization
        MarkedSheets.complex.toPreAbstractSimplicialComplex.realization) ∧
      ¬ IsOrientedPLHomeomorphic MarkedSheets.alike MarkedSheets.unlike :=
  ⟨⟨reflPL MarkedSheets.complex⟩, MarkedSheets.not_isOrientedPLHomeomorphic⟩

end AbstractSimplicialComplex.OrientedEquivalenceSanity

end
