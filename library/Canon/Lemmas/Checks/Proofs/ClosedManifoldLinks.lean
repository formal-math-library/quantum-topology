/-
Closed combinatorial manifolds by the links of their vertices alone.
-/
import Canon.Bridge.Proofs.Pachner.SphereLinks
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Combinatorial manifolds by the links of their vertices

A finite simplicial complex whose vertex links are combinatorial `(n - 1)`-spheres is pure of
dimension `n`.  So a closed combinatorial manifold is given by its links alone.
-/

open Finset Geometry.SimplicialComplex PreAbstractSimplicialComplex Pachner

noncomputable section

namespace Checks.CombinatorialManifold

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- In a finite complex whose vertex links are `(n - 1)`-spheres every simplex is a face of an
`n`-simplex. -/
theorem exists_facet (hK : K.faces.Finite)
    (hl : ∀ v ∈ K.vertices, Nonempty (PLEquiv (K.link {v}).realization (stdSimplexBoundary n)))
    {s : Finset V} (hs : s ∈ K.faces) : ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1 := by
  have hsne := (K.isRelLowerSet_faces hs).1
  obtain ⟨v, hv⟩ := hsne
  have hvK : v ∈ K.vertices :=
    (K.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hv) (singleton_nonempty v)
  have hlink : ∀ k, (onFinsupp (𝕜 := ℝ) K).link {Finsupp.single k 1} = onFinsupp (K.link {k}) := by
    intro k
    refine link_single_onFinsupp _ _ _ fun u => ?_
    rw [disjoint_comm, union_comm]
    refine ⟨fun hu => ⟨?_, hu.2⟩, fun hu => ⟨(K.isRelLowerSet_faces hu.1).1, hu.2⟩⟩
    exact (K.isRelLowerSet_faces hu.2.2).2 subset_union_left hu.1
  cases n with
  | zero =>
    obtain ⟨e⟩ := hl v hvK
    refine ⟨s, hs, Subset.rfl, ?_⟩
    by_contra hc
    have hne : (s.erase v).Nonempty := card_pos.1 (by
      have := card_pos.2 ⟨v, hv⟩
      rw [card_erase_of_mem hv]
      omega)
    have hf : s.erase v ∈ (K.link {v}).faces :=
      ⟨hne, disjoint_singleton_right.2 (notMem_erase v s), by
        rwa [union_comm, ← insert_eq, insert_erase hv]⟩
    obtain ⟨w, hw⟩ := hne
    have hw' : Finsupp.single w (1 : ℝ) ∈ ((K.link {v}).realization).space :=
      mem_space_iff.2 ⟨_, ⟨_, hf, rfl⟩, subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hw))⟩
    obtain ⟨_, ⟨u, hu, -⟩, -⟩ := mem_space_iff.1 (e.toEquiv ⟨_, hw'⟩).2
    obtain ⟨i, hi⟩ := hu.1
    exact hu.2 (eq_univ_of_forall fun j => Subsingleton.elim (α := Fin 1) i j ▸ hi)
  | succ m =>
    have hM : (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifold (m + 1) := by
      refine ⟨hK.image _, fun w hw => ?_⟩
      obtain ⟨k, hk, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hw
      exact hlink k ▸ hl k hk
    have : Nonempty V := ⟨v⟩
    obtain ⟨e⟩ := nonempty_plEquiv_onFinsupp _ hM.1
    have hlinks := hasSphereLinks_of_plEquiv hM.1 hM e
    let f : V → V →₀ ℝ := fun i => Finsupp.single i 1
    have hf : Function.Injective f := Finsupp.single_left_injective one_ne_zero
    have hsf : s.image f ∈ augment (onFinsupp (𝕜 := ℝ) K).toPreAbstractSimplicialComplex :=
      (mem_augment_iff_of_nonempty ⟨_, mem_image_of_mem f hv⟩).2 ⟨s, hs, rfl⟩
    obtain ⟨hc, hS⟩ := hlinks.isSphere_link (isFiniteComplex_augment hM.1) (by omega)
      ⟨_, mem_image_of_mem f hv⟩ hsf
    obtain ⟨g, hg, -, hgc⟩ := hS.exists_facet (t := ∅)
      (Pachner.mem_link.2 ⟨disjoint_empty_right _, by rwa [union_empty]⟩)
    obtain ⟨hd, hu⟩ := Pachner.mem_link.1 hg
    obtain ⟨t, ht, htg⟩ := (mem_augment_iff_of_nonempty
      (⟨_, mem_union_left _ (mem_image_of_mem f hv)⟩)).1 hu
    change t.image f = s.image f ∪ g at htg
    refine ⟨t, ht, (image_subset_image_iff hf).1 (htg ▸ subset_union_left), ?_⟩
    rw [← card_image_of_injective t hf, htg, card_union_of_disjoint hd, hgc]
    omega

/-- The source defines closed combinatorial `n`-manifolds by links alone: the complex has to be
finite, and its vertex links have to be combinatorial spheres of dimension `n - 1`. -/
theorem isClosedCombinatorialManifold_iff :
    K.IsClosedCombinatorialManifold n ↔ K.faces.Finite ∧
      ∀ v ∈ K.vertices, Nonempty (PLEquiv (K.link {v}).realization (stdSimplexBoundary n)) :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ hs => exists_facet h.1 h.2 hs, h.2⟩⟩

end Checks.CombinatorialManifold
