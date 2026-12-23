import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SimplexChart
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex

/-!
# The boundary of a tetrahedron

The boundary of a tetrahedron is the union of its four facets: a connected set of Euler
characteristic two.

* `Canon.Ends.plBoundary_convexHull`
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {q : Finset E}

/-- **The boundary of a tetrahedron consists of its facets, is connected and has Euler
characteristic two.** -/
theorem plBoundary_convexHull (hq : AffineIndependent ℝ ((↑) : q → E)) (hc : q.card = 4) :
    plBoundary 3 (convexHull ℝ (q : Set E)) =
        ⋃ j ∈ q, convexHull ℝ ((q.erase j : Finset E) : Set E) ∧
      IsPreconnected (plBoundary 3 (convexHull ℝ (q : Set E))) ∧
      HasPLEulerChar (plBoundary 3 (convexHull ℝ (q : Set E))) 2 := by
  classical
  have hne : q.Nonempty := Finset.card_pos.1 (by omega)
  let K : SimplicialComplex ℝ E :=
    { faces := {s | s ⊆ q ∧ s.Nonempty}
      isRelLowerSet_faces := fun s hs ↦ ⟨hs.2, fun u hu hne ↦ ⟨hu.trans hs.1, hne⟩⟩
      indep := fun hs ↦ hq.mono (Finset.coe_subset.2 hs.1)
      inter_subset_convexHull := fun hs hu ↦ by
        exact (AffineIndependent.convexHull_inter' (hq.mono
          (Finset.coe_subset.2 (Finset.union_subset hs.1 hu.1)))).ge }
  have hK : K.faces.Finite := q.powerset.finite_toSet.subset fun s hs ↦
    Finset.mem_powerset.2 hs.1
  have hqK : q ∈ K.faces := ⟨subset_rfl, hne⟩
  have hspace : K.space = convexHull ℝ (q : Set E) := by
    refine subset_antisymm (fun x hx ↦ ?_) (K.convexHull_subset_space hqK)
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact convexHull_mono (Finset.coe_subset.2 hs.1) hxs
  have hX : IsPLManifoldSet 3 K.space := hspace ▸ isPLManifoldSet_convexHull hq hc
  have htop : topFaces hK 3 = {q} := by
    ext s
    rw [mem_topFaces, Finset.mem_singleton]
    refine ⟨fun ⟨hs, hsc⟩ ↦ Finset.eq_of_subset_of_card_le hs.1 (by omega), ?_⟩
    rintro rfl
    exact ⟨hqK, hc⟩
  have hiff : ∀ {s x}, s ∈ K.faces → x ∈ openFace s →
      (x ∈ plBoundary 3 K.space ↔ s ≠ q) := fun {s x} hs hxs ↦ by
    obtain ⟨U, f, hf, hxU⟩ := hX x (openFace_subset_space hs hxs)
    rw [mem_plBoundary_iff_isBoundaryFace hK hf hs hxs hxU, htop]
    constructor
    · rintro ⟨u, hu, hsu, -⟩ rfl
      have := Finset.card_le_card hsu
      omega
    · intro hsq
      obtain ⟨j, hj, hjs⟩ : ∃ j ∈ q, j ∉ s := by
        by_contra! h
        exact hsq (hs.1.antisymm h)
      refine ⟨q.erase j, by rw [Finset.card_erase_of_mem hj, hc],
        Finset.subset_erase.2 ⟨hs.1, hjs⟩, ?_⟩
      simp [degree, Finset.filter_singleton, Finset.erase_subset]
  have heq : plBoundary 3 K.space = ⋃ j ∈ q, convexHull ℝ ((q.erase j : Finset E) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
      obtain ⟨j, hj, hjs⟩ : ∃ j ∈ q, j ∉ s := by
        by_contra! h
        exact (hiff hs hxs).1 hx (hs.1.antisymm h)
      exact mem_iUnion₂.2 ⟨j, hj, convexHull_mono (Finset.coe_subset.2
        (Finset.subset_erase.2 ⟨hs.1, hjs⟩))
          (openFace_subset_convexHull s hxs)⟩
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      have hej : q.erase j ∈ K.faces :=
        ⟨Finset.erase_subset j q, Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj]; omega)⟩
      obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (K.convexHull_subset_space hej hxj)
      refine (hiff hs hxs).2 fun hsq ↦ ?_
      have := face_subset_of_mem hs hej hxs hxj
      rw [hsq] at this
      exact Finset.notMem_erase j q (this hj)
  rw [← hspace]
  refine ⟨heq, ?_, ?_⟩
  · -- any two facets share a vertex
    rw [heq]
    refine IsPreconnected.biUnion_of_reflTransGen
      (fun j _ ↦ (convex_convexHull ℝ _).isPreconnected) fun i hi j hj ↦ .single ⟨?_, hi⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < ((q.erase i).erase j).card by
      have := Finset.pred_card_le_card_erase (a := j) (s := q.erase i)
      rw [Finset.card_erase_of_mem hi] at this
      omega)
    obtain ⟨haj, hai⟩ := Finset.mem_erase.1 ha
    exact ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 hai),
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2
        ⟨haj, Finset.mem_of_mem_erase hai⟩))⟩
  · have hcell := isCellUnion_plBoundary hK hX
    convert hcell.hasPLEulerChar hK using 1
    have hset : hK.toFinset.filter
        (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ plBoundary 3 K.space) =
        (q.powerset.filter (·.Nonempty)).erase q := by
      ext s
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_erase, Finset.mem_powerset]
      constructor
      · rintro ⟨hs, hsb⟩
        obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
        exact ⟨(hiff hs hx).1 (hsb (openFace_subset_convexHull s hx)), hs⟩
      · rintro ⟨hsq, hs⟩
        obtain ⟨x, hx⟩ := openFace_nonempty hs.2
        exact ⟨hs, hcell.convexHull_subset s hs ⟨x, hx, (hiff hs hx).2 hsq⟩⟩
    rw [cellEulerSum, hset, Finset.sum_erase_eq_sub (by simp [hne])]
    have hsum := (sum_neg_one_pow_succ_card q).trans (if_neg hne.ne_empty)
    rw [Finset.sum_congr rfl fun s hs ↦ ?_, hsum, hc]
    · norm_num
    · obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
        ⟨s.card - 1, by have := (Finset.mem_filter.1 hs).2.card_pos; omega⟩
      simp [hk, pow_succ]

end Canon.Ends
