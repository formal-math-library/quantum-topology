/-
Fine complexes of low dimension around a compact set.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Thin
import Canon.Lemmas.DefectTQFT.Gray.Realise.Triangulation
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.GeneralPoint
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedra
import Canon.Lemmas.RegularNeighbourhood.Existence
import Canon.Lemmas.StatementNotions.PLPolytope.Skeleton

/-!
# Fine complexes of low dimension

A thin compact subset of a compact semilinear set `P` lies in the polyhedron of a finite complex in
`P` of low dimension, each simplex of which lies in one set of a given open covering.

* `KirbySiebenmann.exists_subset_affineSubspace`: a simplex in finitely many affine subspaces lies
  in one of them.
* `KirbySiebenmann.IsThin.exists_complex`: the complex.
-/

open Set Geometry Metric

namespace KirbySiebenmann

/-- A simplex that lies in the union of finitely many affine subspaces lies in one of them. -/
theorem exists_subset_affineSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} (hs : s.Nonempty) {𝒜 : Finset (AffineSubspace ℝ E)}
    (h : convexHull ℝ (s : Set E) ⊆ ⋃ A ∈ 𝒜, (A : Set E)) : ∃ A ∈ 𝒜, (s : Set E) ⊆ A := by
  classical
  by_contra! hA
  let v : Fin s.card → E := fun i => s.equivFin.symm i
  have : NeZero s.card := ⟨hs.card_pos.ne'⟩
  let U (A : AffineSubspace ℝ E) (p : E) : Submodule ℝ (Fin s.card → ℝ) :=
    A.direction.comap (Fintype.linearCombination ℝ fun i => v i - p)
  have hU {A : AffineSubspace ℝ E} (h : A ∈ 𝒜) {p : E} (hp : p ∈ A) : U A p ≠ ⊤ := fun htop => by
    refine hA A h fun x hx => ?_
    have := htop ▸ (Submodule.mem_top : Pi.single (s.equivFin ⟨x, hx⟩) (1 : ℝ) ∈ _)
    have h' : x - p ∈ A.direction := by
      simpa [U, v, Submodule.mem_comap, Fintype.linearCombination_apply_single] using this
    simpa using AffineSubspace.vadd_mem_of_mem_direction h' hp
  choose! p hp using fun A (hA : A ∈ 𝒜 ∧ (A : Set E).Nonempty) => hA.2
  have hfin : {A | A ∈ 𝒜 ∧ (A : Set E).Nonempty}.Finite := 𝒜.finite_toSet.subset fun A hA => hA.1
  obtain ⟨a, ha, hsum, hau⟩ := DefectTQFT.StratifiedComplex.exists_pos_forall_notMem
    (hfin.toFinset.image fun A => U A (p A)) fun u hu => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hu
      have hA' := hfin.mem_toFinset.1 hA
      exact hU hA'.1 (hp A hA')
  have hx : ∑ i, a i • v i ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => (ha i).le) hsum fun i _ =>
      subset_convexHull ℝ _ (s.equivFin.symm i).2
  obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.1 (h hx)
  refine hau _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨hA, _, hxA⟩)) ?_
  have := AffineSubspace.vsub_mem_direction hxA (hp A ⟨hA, _, hxA⟩)
  simpa [U, Submodule.mem_comap, Fintype.linearCombination_apply, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hsum] using this

variable {N : ℕ}

/-- **Fine complexes of low dimension.**  A compact set `X` of dimension at most `d` in the compact
semilinear set `P` lies in the polyhedron of a finite complex of dimension at most `d` in `P`, each
simplex of which lies in one set of a given open covering of `X`. -/
theorem IsThin.exists_complex {P X : Set (Fin N → ℝ)} {d : ℕ} (h : IsThin d X) (hPc : IsCompact P)
    (hP : PiecewiseLinear.IsSemilinear P) (hX : IsCompact X) (hXP : X ⊆ P) {ι : Type*}
    {c : ι → Set (Fin N → ℝ)} (hc : ∀ i, IsOpen (c i)) (hXc : X ⊆ ⋃ i, c i) :
    ∃ K : SimplicialComplex ℝ (Fin N → ℝ), K.faces.Finite ∧ X ⊆ K.space ∧ K.space ⊆ P ∧
      (∀ s ∈ K.faces, s.card ≤ d + 1) ∧
      ∀ s ∈ K.faces, ∃ i, convexHull ℝ (s : Set (Fin N → ℝ)) ⊆ c i := by
  classical
  obtain ⟨𝒜, hd, hXA⟩ := h
  let Q : Set (Fin N → ℝ) := P ∩ ⋃ A ∈ 𝒜, (A : Set (Fin N → ℝ))
  have hQc : IsCompact Q := hPc.inter_right
    (isClosed_biUnion_finset fun A _ => A.closed_of_finiteDimensional)
  obtain ⟨Λ, hΛ⟩ := hP.and (PiecewiseLinear.IsSemilinear.exists_mem 𝒜.finite_toSet
    (p := fun A x => x ∈ A) fun A _ => PLBlob.isSemilinear_affineSubspace A)
  have hQ : DefectTQFT.IsSemilinear fun x => x ∈ Q := ⟨Λ, fun x y h => by
    have h' {z : Fin N → ℝ} : z ∈ Q ↔ z ∈ P ∧ ∃ A ∈ 𝒜, z ∈ A := by simp [Q]
    exact propext ⟨fun hx => h'.2 (hΛ x y h (h'.1 hx)),
      fun hy => h'.2 (hΛ y x (fun l hl => (h l hl).symm) (h'.1 hy))⟩⟩
  obtain ⟨S, hS, hQS⟩ := ComparisonTheorems.RegularNeighbourhood.exists_finite_complex_superset hQc
  obtain ⟨K, hK, hKQ, -⟩ := DefectTQFT.exists_subcomplex_of_isSemilinear hQ hQ hQc.isClosed S hS
    (hQS.trans interior_subset)
  obtain ⟨δ, hδ, hδc⟩ := lebesgue_number_lemma_of_metric hX hc hXc
  obtain ⟨T, hT, hTK, hdist⟩ :=
    FurtherTheory.SmoothTriangulation.exists_fine_subdivision hK (half_pos hδ)
  have hTQ : T.space = Q := hTK.trans hKQ
  have hsQ {s : Finset (Fin N → ℝ)} (hs : s ∈ T.faces) : convexHull ℝ (s : Set (Fin N → ℝ)) ⊆ Q :=
    hTQ ▸ T.convexHull_subset_space hs
  let near (s : Finset (Fin N → ℝ)) : Prop :=
    ∃ t ∈ T.faces, s ⊆ t ∧ (convexHull ℝ (t : Set (Fin N → ℝ)) ∩ X).Nonempty
  refine ⟨HandleCalculus.restrictFaces T near fun s t hts ⟨u, hu, hsu, h⟩ =>
    ⟨u, hu, hts.trans hsu, h⟩, hT.subset fun s hs => hs.1, fun x hx => ?_, ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · have hxT : x ∈ T.space := hTQ ▸ ⟨hXP hx, hXA hx⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxT
    exact SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, s, hs, subset_rfl, x, hxs, hx⟩, hxs⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact (hsQ hs.1 hxs).1
  · obtain ⟨A, hA, hsA⟩ := exists_subset_affineSubspace (T.nonempty_of_mem_faces hs.1)
      ((hsQ hs.1).trans inter_subset_right)
    have hle : vectorSpan ℝ (range ((↑) : s → Fin N → ℝ)) ≤ A.direction :=
      (vectorSpan_mono ℝ (by simpa using hsA)).trans_eq A.direction_eq_vectorSpan.symm
    exact (Fintype.card_coe s).symm.trans_le ((T.indep hs.1).card_le_finrank_succ.trans
      (Nat.succ_le_succ ((Submodule.finrank_mono hle).trans (hd A hA))))
  · obtain ⟨t, ht, hst, x, hxt, hx⟩ := hs.2
    obtain ⟨i, hi⟩ := hδc x hx
    refine ⟨i, fun y hy => hi (mem_ball.2 ?_)⟩
    exact (hdist t ht y (convexHull_mono (Finset.coe_subset.2 hst) hy) x hxt).trans_lt
      (half_lt_self hδ)

end KirbySiebenmann
