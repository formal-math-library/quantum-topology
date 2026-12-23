/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DouglasReutter.SingularManifold
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.Triangulated.Proofs

/-!
# The links of the simplices of a combinatorial manifold are spheres

Barrett and Westbury (page 16) define the link of a simplex and remark that in an `n`-manifold the
link of a `k`-simplex is a sphere of dimension `n - k - 1`.  Douglas and Reutter (page 59) make the
same remark on singular combinatorial manifolds, for `k ≥ 1`.  Both are proved here, with the link
of an `n`-simplex, which has no faces, as the sphere of dimension `-1`.

## Main results

* `Checks.SimplexLinks.isSphere_link`: links in a combinatorial manifold.
* `Checks.SimplexLinks.isSphere_link_of_singular`: links in a singular combinatorial manifold.
-/

open PreAbstractSimplicialComplex Geometry.SimplicialComplex Pachner

noncomputable section

namespace Checks.SimplexLinks

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- A complex whose faces form a sphere for bistellar moves is piecewise linearly homeomorphic to
the boundary of a simplex. -/
theorem nonempty_plEquiv_of_isSphere {d : ℕ} (h : IsSphere d (augment K)) :
    Nonempty (PLEquiv K.realization (stdSimplexBoundary d)) := by
  obtain ⟨Δ, hΔ, hch⟩ := id h
  let g : Fin (d + 1) ↪ V := (Δ.equivFinOfCardEq hΔ).symm.toEmbedding.trans
    (Function.Embedding.subtype _)
  have hg : Finset.univ.image g = Δ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ => hi ▸ ((Δ.equivFinOfCardEq hΔ).symm i).2, fun hx =>
      ⟨Δ.equivFinOfCardEq hΔ ⟨x, hx⟩, by simp [g]⟩⟩
  -- the boundary of `Δ` is the renamed boundary of the standard simplex
  have hP : augment ((properFaces d).map g) = boundary Δ := by
    ext t
    rw [augment_map, mem_boundary, ← hg]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Finset.image_subset_image (Finset.subset_univ u), fun hs => ?_⟩
      rw [Finset.image_subset_image_iff g.injective, Finset.univ_subset_iff] at hs
      rcases hu with hu | hu
      · exact Finset.univ_nonempty.ne_empty (hs.symm.trans hu)
      · exact hu.2 hs
    · rintro ⟨hsub, hn⟩
      obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hsub
      refine ⟨u, ?_, rfl⟩
      obtain rfl | hne := u.eq_empty_or_nonempty
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, fun hu => hn (hu ▸ subset_rfl)⟩
  have hfin : (properFaces d).faces.Finite := Set.toFinite _
  have hfin' : ((properFaces d).map g).faces.Finite := hfin.image _
  obtain ⟨e₁⟩ : Nonempty (PLEquiv (stdSimplexBoundary d) ((properFaces d).map g).realization) :=
    nonempty_plEquiv_of_injOn hfin (f := g) g.injective.injOn rfl
  cases d with
  | zero =>
    have h0 : K.faces = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (Finset.card_pos.2 (K.isRelLowerSet_faces ht).1).not_ge (h.card_le (Or.inr ht))
    have h1 : (properFaces 0).faces = ∅ := Set.eq_empty_of_forall_notMem fun t ht => by
      obtain ⟨i, hi⟩ := ht.1
      exact ht.2 (Finset.eq_univ_of_forall fun j => Subsingleton.elim (α := Fin 1) i j ▸ hi)
    obtain ⟨e⟩ := nonempty_plEquiv_of_injOn hfin (Q := K) (f := g) g.injective.injOn
      (by rw [h0, h1, Set.image_empty])
    exact ⟨e.symm⟩
  | succ m =>
    obtain ⟨X, π, hmoves, hX⟩ := hch.exists_moves_rename
    rw [← hP] at hmoves
    obtain ⟨L, hL, rfl⟩ := exists_reflTransGen_isBistellarMoveOfDim hmoves
    obtain ⟨hLfin, ⟨e₂⟩⟩ := finite_and_nonempty_plEquiv_of_chain hfin'
      (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hL)
    have hKL : K = L.map π := augment_injective (by rw [augment_map, hX])
    obtain ⟨e₃⟩ := nonempty_plEquiv_of_injOn hLfin (Q := K) (f := π) π.injective.injOn
      (by rw [hKL]; rfl)
    exact ⟨((e₁.trans e₂).trans e₃).symm⟩

/-- **Links in a combinatorial manifold.**  A simplex of a combinatorial `n`-manifold has at most
`n + 1` vertices, and the link of a `k`-simplex is a sphere of dimension `n - k - 1`: it is
piecewise linearly homeomorphic to the boundary of a simplex of dimension `n - k`. -/
theorem isSphere_link (hK : K.realization.IsCombinatorialManifold n) {σ : Finset V}
    (hσ : σ ∈ K.faces) {k : ℕ} (hk : σ.card = k + 1) :
    k ≤ n ∧ Nonempty (PLEquiv (K.link σ).realization (stdSimplexBoundary (n - k))) := by
  have hfin : K.faces.Finite := by
    refine Set.Finite.of_finite_image hK.1 (Finset.image_injective ?_).injOn
    exact Finsupp.single_left_injective one_ne_zero
  -- the complex on an infinite type of vertices
  let f : V → V ⊕ ℕ := Sum.inl
  have hf : Function.Injective f := Sum.inl_injective
  obtain ⟨e⟩ : Nonempty (PLEquiv K.realization (K.map f).realization) :=
    nonempty_plEquiv_of_injOn hfin hf.injOn rfl
  have hfin' : (K.map f).faces.Finite := hfin.image _
  have hσ' : σ.image f ∈ (K.map f).faces := ⟨σ, hσ, rfl⟩
  have hne := (K.isRelLowerSet_faces hσ).1
  obtain ⟨hc, hS⟩ := (hasSphereLinks_of_plEquiv hfin' hK e.symm).isSphere_link
    (isFiniteComplex_augment hfin') n.succ_pos (hne.image f) (Or.inr hσ')
  rw [Finset.card_image_of_injective σ hf, hk] at hc hS
  rw [← augment_link _ hσ', link_map K hf, Nat.add_sub_add_right] at hS
  have hlink : (K.link σ).faces.Finite := hfin.subset (link_le K σ)
  obtain ⟨e₁⟩ : Nonempty (PLEquiv (K.link σ).realization ((K.link σ).map f).realization) :=
    nonempty_plEquiv_of_injOn hlink hf.injOn rfl
  obtain ⟨e₂⟩ := nonempty_plEquiv_of_isSphere hS
  exact ⟨by omega, ⟨e₁.trans e₂⟩⟩

/-- **Links in a singular combinatorial manifold.**  For `k ≥ 1` the link of a `k`-simplex of a
singular combinatorial `n`-manifold is a sphere of dimension `n - k - 1`. -/
theorem isSphere_link_of_singular (hK : K.IsSingularCombinatorialManifold n) {σ : Finset V}
    (hσ : σ ∈ K.faces) {k : ℕ} (hk : σ.card = k + 1) (h1 : 1 ≤ k) :
    k ≤ n ∧ Nonempty (PLEquiv (K.link σ).realization (stdSimplexBoundary (n - k))) := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have hvK : v ∈ K.vertices :=
    (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hd : Disjoint {v} (σ.erase v) := by simp
  have hu : {v} ∪ σ.erase v = σ := by rw [← Finset.insert_eq, Finset.insert_erase hv]
  have hc : (σ.erase v).card = k := by rw [Finset.card_erase_of_mem hv, hk, Nat.add_sub_cancel]
  have hτ : σ.erase v ∈ (K.link {v}).faces :=
    ⟨Finset.card_pos.1 (by omega), hd.symm, by rwa [Finset.union_comm, hu]⟩
  have h := hK.2 v hvK
  cases n with
  | zero => exact absurd (h ▸ hτ) (Set.notMem_empty _)
  | succ m =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    obtain ⟨hj, he⟩ := isSphere_link h hτ hc
    rw [PreAbstractSimplicialComplex.link_link K hd, hu] at he
    exact ⟨by omega, by rwa [Nat.add_sub_add_right]⟩

end Checks.SimplexLinks
