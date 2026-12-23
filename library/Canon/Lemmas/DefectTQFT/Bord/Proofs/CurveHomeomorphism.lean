/-
Homeomorphic bordisms of dimension one are isomorphic.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CoordinateMaps
import Canon.Lemmas.DefectTQFT.Bord.SmallMaps
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges
import Canon.Lemmas.PL.Proofs.GraphApproximation

/-!
# Homeomorphic bordisms of dimension one

A homeomorphism of the realisations of two bordisms of dimension one that keeps labels, orientations
and the ends gives an isomorphism of bordisms: it becomes piecewise linear after a homeomorphism
that keeps the simplices.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isPLAt_of_card_le_two`
* `DefectTQFT.DefectBordism.isoRelEnds_of_homeomorph_one`
-/

open Set Geometry Canon

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A complex of vertices and edges is a graph in the coordinates at its vertices; every point lies
in a vertex or an edge of the graph that is part of its simplex. -/
theorem exists_graph (hP : ∀ s ∈ P.faces, s.card ≤ 2) :
    ∃ (K : SimplicialComplex ℝ (P.vertexFinset → ℝ)) (e : P.Space ≃ₜ K.space), K.faces.Finite ∧
      (∀ x, (e x : P.vertexFinset → ℝ) = P.coords x.1) ∧ (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∀ x, ∃ s ∈ K.faces, (e x : P.vertexFinset → ℝ) ∈ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ∧
        ∀ y, (e y : P.vertexFinset → ℝ) ∈ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) →
          P.support y.1 ⊆ P.support x.1 := by
  obtain ⟨K, e, ⟨hK, he, hfull, hcard⟩, -⟩ := P.exists_isFullSubdivision one_pos
  have key : ∀ s ∈ K.faces, ∀ x : P.Space, (e x : P.vertexFinset → ℝ) ∈ openFace s →
      convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part {P.support x.1} := fun s hs x hx =>
    hfull _ (singleton_subset_iff.2 x.2.2.2.1) s hs
      (.inr ⟨_, hx, by rw [he, mem_part]; exact ⟨_, rfl, subset_rfl⟩⟩)
  refine ⟨K, e, hK, he, fun s hs => ?_, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨x, hx⟩ := e.surjective
      ⟨y, K.convexHull_subset_space hs (openFace_subset_convexHull s hy)⟩
    have h := key s hs x (by rwa [hx])
    exact (hcard s hs _ x.2.2.2.1 ((subset_convexHull ℝ _).trans h)).trans (hP _ x.2.2.2.1)
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (e x).2
    refine ⟨s, hs, openFace_subset_convexHull s hxs, fun y hy => ?_⟩
    have h := key s hs x hxs hy
    rw [he, mem_part] at h
    obtain ⟨t, rfl, ht⟩ := h
    exact ht

/-- A homeomorphism of complexes of vertices and edges is piecewise linear after a homeomorphism
that keeps the simplices. -/
theorem exists_isPLAt_of_card_le_two (hP : ∀ s ∈ P.faces, s.card ≤ 2)
    (hQ : ∀ s ∈ Q.faces, s.card ≤ 2) (g : P.Space ≃ₜ Q.Space) :
    ∃ u : P.Space ≃ₜ P.Space, (∀ x, P.support (u x).1 = P.support x.1) ∧
      ∀ x, IsPLAt (u.trans g) x := by
  obtain ⟨K, e, hK, he, hK2, hsupp⟩ := exists_graph hP
  obtain ⟨K', e', hK', he', hK2', -⟩ := exists_graph hQ
  obtain ⟨u, τ, hτ, hu, hface⟩ :=
    PL.exists_graph_approximation hK hK' hK2 hK2' ((e.symm.trans g).trans e')
  have heu : ∀ x, e (((e.trans u).trans e.symm) x) = u (e x) := fun x => by simp
  refine ⟨(e.trans u).trans e.symm, fun x => subset_antisymm ?_ ?_,
    isPLAt_of_coords e he hτ fun x => ?_⟩
  · obtain ⟨s, hs, hxs, h⟩ := hsupp x
    exact h _ (by rw [heu]; exact (hface s hs _).2 hxs)
  · obtain ⟨s, hs, hxs, h⟩ := hsupp ((e.trans u).trans e.symm x)
    exact h _ ((hface s hs _).1 (by rwa [heu] at hxs))
  · rw [hu, ← he']
    simp

/-- The mark of a vertex is a vertex. -/
theorem markPoint_single {f : ℕ → ℕ} {s : Finset ℕ} {v : ℕ} (hv : v ∈ s) :
    markPoint f s (Pi.single v 1) = Pi.single (f v) 1 := funext fun u => by
  rw [markPoint, Finset.sum_pi_single']
  simp [hv, Pi.single_apply, eq_comm]

/-- An isomorphism is the identity on a marked set of vertices if it is so at each of them. -/
theorem Iso.fixes_of_card_le_one {c' : ℕ} {K : StratifiedComplex L c'}
    (hK : ∀ s ∈ K.faces, s.card ≤ 1) {f f' : ℕ → ℕ} (hf : ∀ s ∈ K.faces, s.image f ∈ P.faces)
    (e : Iso P Q) (he : ∀ (x : P.Space) (y : K.Space) (v : ℕ), P.support x.1 = {v} →
      x.1 = markPoint f K.vertexFinset y.1 →
        (e.toHomeomorph x).1 = markPoint f' K.vertexFinset y.1) : e.Fixes K.faces f f' := by
  intro s hs w _ hw
  obtain ⟨v, rfl⟩ : ∃ v, s = {v} := Finset.card_eq_one.1
    ((hK s hs).antisymm (nonempty_of_mem_faces hs).card_pos)
  rw [Finset.sum_singleton] at hw
  have h1 : ∀ r : ℕ → ℕ, markPoint r {v} w = markPoint r {v} (Pi.single v 1) := fun r =>
    funext fun u => Finset.sum_congr rfl fun a ha => by
      rw [Finset.mem_singleton.1 (Finset.mem_filter.1 ha).1, hw, Pi.single_eq_same]
  have hv : v ∈ K.vertexFinset := mem_vertexFinset.2 hs
  have hfv : f v ∈ P.vertices := hf _ hs
  rw [h1, h1, markPoint_single (Finset.mem_singleton_self v),
    markPoint_single (Finset.mem_singleton_self v)]
  refine ⟨⟨_, single_mem_points hfv⟩, rfl, ?_⟩
  rw [he _ ⟨_, single_mem_points hs⟩ (f v) ?_ (markPoint_single hv).symm, markPoint_single hv]
  ext u
  rw [← ne_zero_iff_mem_support]
  simp [Pi.single_apply]

end StratifiedComplex

namespace DefectBordism

variable {D : DefectData.{u} 1} {M N : DefectObj D}

/-- **Homeomorphic bordisms of dimension one are isomorphic**: a homeomorphism that keeps labels,
orientations and the ends gives an isomorphism that is the identity of the ends. -/
theorem isoRelEnds_of_homeomorph_one (W W' : DefectBordism M N)
    (g : W.complex.Space ≃ₜ W'.complex.Space) (hg : StratifiedComplex.IsTopIso g)
    (hin : ∀ (x : W.complex.Space) (y : M.complex.Space),
      x.1 = StratifiedComplex.markPoint W.inMap M.complex.vertexFinset y.1 →
        (g x).1 = StratifiedComplex.markPoint W'.inMap M.complex.vertexFinset y.1)
    (hout : ∀ (x : W.complex.Space) (y : N.complex.Space),
      x.1 = StratifiedComplex.markPoint W.outMap N.complex.vertexFinset y.1 →
        (g x).1 = StratifiedComplex.markPoint W'.outMap N.complex.vertexFinset y.1) :
    W.toPrebordism.IsoRelEnds W'.toPrebordism := by
  have h2 : ∀ (P : StratifiedComplex D.Label 0), ∀ s ∈ P.faces, s.card ≤ 2 := fun P s hs => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    have := P.card_le hz
    have := z.1.is_le
    omega
  obtain ⟨u, hu, hPL⟩ := StratifiedComplex.exists_isPLAt_of_card_le_two (h2 _) (h2 _) g
  obtain ⟨U, -, hU, hUu⟩ := W.exists_isTopIso
  have h := (hUu u (fun x => by rw [StratifiedComplex.labelAt, hu, StratifiedComplex.labelAt])
    (fun x hx => by simpa only [ends, mem_ofPred_eq, hu] using hx)
    fun x => hU _ _ (hu x).subset).trans hg
  obtain ⟨i, hi⟩ := h.exists_iso hPL
  have h1 : ∀ (P : StratifiedComplex D.Label 1), ∀ s ∈ P.faces, s.card ≤ 1 := fun P s hs => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    have := P.card_le hz
    have := z.1.is_le
    omega
  have hig : ∀ x v, W.complex.support x.1 = {v} → i.toHomeomorph x = g x := fun x v hx => by
    rw [hi, Homeomorph.trans_apply]
    exact congrArg g (Subtype.ext ((StratifiedComplex.eq_single_of_support_eq (u x).2
      ((hu x).trans hx)).trans (StratifiedComplex.eq_single_of_support_eq x.2 hx).symm))
  refine ⟨i, i.fixes_of_card_le_one (h1 _) (fun s hs => ?_) fun x y v hx hxy => ?_,
    i.fixes_of_card_le_one (h1 _) (fun s hs => ?_) fun x y v hx hxy => ?_⟩
  · exact (congrArg Option.isSome (W.label_in s hs)).trans hs
  · exact hig x v hx ▸ hin x y hxy
  · exact (congrArg Option.isSome (W.label_out s hs)).trans hs
  · exact hig x v hx ▸ hout x y hxy

end DefectBordism

end DefectTQFT
