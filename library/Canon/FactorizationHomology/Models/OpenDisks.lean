import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.Manifold.Sanity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open disks around finitely many points of a manifold

Around finitely many points of a finitary manifold there are pairwise disjoint open copies of
Euclidean space, as small as wanted: an open embedding of a finite disjoint union of Euclidean
spaces whose image contains the points.  Every point has such a copy whose points lie, with
the point, in one sheet of an open embedding that also covers a given finite set away from the
point.

## Main results

* `FactorizationHomology.isOpenEmbedding_sigma_of_pairwise_disjoint`: open embeddings with
  pairwise disjoint images form an open embedding of the disjoint union.
* `FactorizationHomology.IsFinitaryManifold.exists_isOpenEmbedding_euclidean`: a chart at a
  point with image in a closed subset of a given open neighbourhood.
* `FactorizationHomology.Mfld.exists_hom_isOpen_range`: an open embedding of a disk that covers
  a finite subset of an open set, with image in the open set.
* `FactorizationHomology.Mfld.exists_hom_isOpen_range_of_notMem`: an open embedding of a disk
  that covers a finite set and has a sheet that is a neighbourhood of a point outside it.
-/

universe u

open CategoryTheory Opposite Topology Simplicial

namespace FactorizationHomology

variable {n : ℕ}

/-- Open embeddings with pairwise disjoint images form an open embedding of the disjoint
union. -/
theorem isOpenEmbedding_sigma_of_pairwise_disjoint {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] (f : ∀ i, X i → Y)
    (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    IsOpenEmbedding fun x : Σ i, X i => f x.1 x.2 := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_sigma fun i => (hf i).continuous) ?_
    (isOpenMap_sigma.2 fun i => (hf i).isOpenMap)
  rintro ⟨i, x⟩ ⟨j, y⟩ hxy
  by_cases hij : i = j
  · subst hij
    exact congrArg _ ((hf i).injective hxy)
  · exact (Set.disjoint_left.1 (hd hij) ⟨x, rfl⟩ ⟨y, hxy.symm⟩).elim

/-- A finitary manifold has, at every point of an open subset, a chart centred at the point
whose image lies in a closed subset of the open subset: the image of a small ball of a
chart. -/
theorem IsFinitaryManifold.exists_isOpenEmbedding_euclidean {M : Type u} [TopologicalSpace M]
    (h : IsFinitaryManifold n M) {O : Set M} (hO : IsOpen O) {p : M} (hp : p ∈ O) :
    ∃ (χ : EuclideanSpace ℝ (Fin n) → M) (K : Set M), IsOpenEmbedding χ ∧ χ 0 = p ∧
      IsClosed K ∧ Set.range χ ⊆ K ∧ K ⊆ O := by
  have : T2Space M := h.1
  obtain ⟨V, hpV, ⟨e⟩⟩ := h.exists_chart p
  have hψ : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin n) => (e.symm v : M) :=
    V.isOpen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hψv : (e.symm (e ⟨p, hpV⟩) : M) = p := by rw [Homeomorph.symm_apply_apply]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hψ.continuous) (e ⟨p, hpV⟩)
    (show (e.symm (e ⟨p, hpV⟩) : M) ∈ O from hψv.symm ▸ hp)
  have hr2 : 0 < r / 2 := half_pos hr
  let b : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall (e ⟨p, hpV⟩) (r / 2)
  have hb : IsOpenEmbedding b := b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  refine ⟨fun v => (e.symm (b v) : M),
    (fun v : EuclideanSpace ℝ (Fin n) => (e.symm v : M)) ''
      Metric.closedBall (e ⟨p, hpV⟩) (r / 2), hψ.comp hb, ?_, ?_, ?_, ?_⟩
  · change (e.symm (b 0) : M) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact hψv
  · exact ((isCompact_closedBall _ _).image hψ.continuous).isClosed
  · rintro _ ⟨v, rfl⟩
    have h1 : b v ∈ b.target :=
      b.map_source ((OpenPartialHomeomorph.univBall_source (e ⟨p, hpV⟩) (r / 2)).symm ▸
        Set.mem_univ _)
    rw [OpenPartialHomeomorph.univBall_target _ hr2] at h1
    exact ⟨b v, Metric.ball_subset_closedBall h1, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hv) (half_lt_self hr))

/-- Around the points of a finite subset of an open subset of a finitary manifold there are
pairwise disjoint charts centred at the points, with images in the open subset. -/
theorem IsFinitaryManifold.exists_isOpenEmbedding_family {M : Type u} [TopologicalSpace M]
    (h : IsFinitaryManifold n M) {O : Set M} (hO : IsOpen O) {P : Set M} (hP : P.Finite)
    (hPO : P ⊆ O) :
    ∃ χ : P → EuclideanSpace ℝ (Fin n) → M, (∀ p, IsOpenEmbedding (χ p)) ∧
      (∀ p, χ p 0 = p) ∧ (∀ p, Set.range (χ p) ⊆ O) ∧
      Pairwise fun p p' => Disjoint (Set.range (χ p)) (Set.range (χ p')) := by
  have : T2Space M := h.1
  obtain ⟨U, hU, hdisj⟩ := hP.t2_separation
  have key : ∀ p : P, ∃ χ : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding χ ∧ χ 0 = p ∧
      Set.range χ ⊆ O ∩ U p := fun p => by
    obtain ⟨χ, K, hχ, h0, -, hK, hKO⟩ := h.exists_isOpenEmbedding_euclidean
      (hO.inter (hU p).2) (⟨hPO p.2, (hU p).1⟩ : (p : M) ∈ O ∩ U p)
    exact ⟨χ, hχ, h0, hK.trans hKO⟩
  choose χ hχ h0 hr using key
  refine ⟨χ, hχ, h0, fun p => (hr p).trans Set.inter_subset_left, fun p p' hpp' => ?_⟩
  exact (hdisj p.2 p'.2 fun hc => hpp' (Subtype.ext hc)).mono
    ((hr p).trans Set.inter_subset_right) ((hr p').trans Set.inter_subset_right)

/-- The vertex of a disjoint union of copies of `ℝ^n` indexed by a finite type lies in
`DiskOp n`. -/
theorem pt_sigma_euclidean_mem_diskOp (ι : Type) [Finite ι]
    (h : IsFinitaryManifold n (Σ _ : ι, EuclideanSpace ℝ (Fin n))) :
    MfldOp.pt (⟨TopCat.of (Σ _ : ι, EuclideanSpace ℝ (Fin n)), h⟩ : Mfld.{0} n) ∈
      (DiskOp.{0} n).obj (op ⦋0⦌) :=
  (pt_mem_diskOp_iff _).2 (exists_homeomorph_sigma_fin_prod fun _ =>
    ⟨1, ⟨(Homeomorph.uniqueProd (Fin 1) (EuclideanSpace ℝ (Fin n))).symm⟩⟩)

/-- Two points of one sheet of a disjoint union of copies of `ℝ^n` lie in one connected
component. -/
theorem connectedComponents_mk_sigma_euclidean {ι : Type} (i : ι)
    (v w : EuclideanSpace ℝ (Fin n)) :
    (ConnectedComponents.mk (⟨i, v⟩ : Σ _ : ι, EuclideanSpace ℝ (Fin n)) :
        ConnectedComponents (Σ _ : ι, EuclideanSpace ℝ (Fin n))) =
      ConnectedComponents.mk ⟨i, w⟩ :=
  ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range (continuous_sigmaMk (σ := fun _ : ι => EuclideanSpace ℝ (Fin n))
      (i := i))).subset_connectedComponent (Set.mem_range_self w) (Set.mem_range_self v))

/-- **Open disks around a finite set.**  A finite subset `P` of an open subset `O` of a
finitary manifold is covered by the image of an open embedding, with image in `O`, of a finite
disjoint union of Euclidean spaces. -/
theorem Mfld.exists_hom_isOpen_range (M : Mfld.{0} n) {O : Set M} (hO : IsOpen O) {P : Set M}
    (hP : P.Finite) (hPO : P ⊆ O) :
    ∃ (D : Mfld.{0} n) (_ : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (κ : D ⟶ M),
      IsOpen (Set.range κ.1) ∧ P ⊆ Set.range κ.1 ∧ Set.range κ.1 ⊆ O := by
  obtain ⟨χ, hχ, h0, hr, hd⟩ := M.2.exists_isOpenEmbedding_family hO hP hPO
  have : Finite P := hP.to_subtype
  have hemb := isOpenEmbedding_sigma_of_pairwise_disjoint χ hχ hd
  have hfin : IsFinitaryManifold n (Σ _ : P, EuclideanSpace ℝ (Fin n)) :=
    isFinitaryManifold_sigma fun _ => isFinitaryManifold_euclidean n
  refine ⟨⟨TopCat.of (Σ _ : P, EuclideanSpace ℝ (Fin n)), hfin⟩,
    pt_sigma_euclidean_mem_diskOp P hfin,
    ⟨⟨fun x => χ x.1 x.2, hemb.continuous⟩, hemb.isEmbedding⟩, hemb.isOpen_range, ?_, ?_⟩
  · intro p hp
    exact ⟨⟨⟨p, hp⟩, 0⟩, h0 ⟨p, hp⟩⟩
  · rintro _ ⟨⟨p, v⟩, rfl⟩
    exact hr p ⟨v, rfl⟩

/-- **An open disk with a sheet around a point.**  For a finite subset `R` of a finitary
manifold and a point `x` outside it, there is an open embedding of a finite disjoint union of
Euclidean spaces whose image contains `R` and of which one sheet covers a neighbourhood of
`x`. -/
theorem Mfld.exists_hom_isOpen_range_of_notMem (M : Mfld.{0} n) {R : Set M} (hR : R.Finite)
    {x : M} (hx : x ∉ R) :
    ∃ (D : Mfld.{0} n) (_ : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (κ : D ⟶ M),
      IsOpen (Set.range κ.1) ∧ R ⊆ Set.range κ.1 ∧
      ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∃ x' y' : D, κ.1 x' = x ∧ κ.1 y' = y ∧
        (ConnectedComponents.mk x' : ConnectedComponents D) = ConnectedComponents.mk y' := by
  have : T2Space M := M.2.1
  obtain ⟨χ₀, K, hχ₀, h00, hK, hrK, hKR⟩ :=
    M.2.exists_isOpenEmbedding_euclidean hR.isClosed.isOpen_compl hx
  obtain ⟨χ, hχ, h0, hr, hd⟩ := M.2.exists_isOpenEmbedding_family hK.isOpen_compl hR
    (fun r hr hrK' => hKR hrK' hr)
  have : Finite R := hR.to_subtype
  let g : Option R → EuclideanSpace ℝ (Fin n) → M := fun o => o.elim χ₀ χ
  have hg : ∀ o, IsOpenEmbedding (g o) := fun o => by
    cases o with
    | none => exact hχ₀
    | some r => exact hχ r
  have hgd : Pairwise fun o o' => Disjoint (Set.range (g o)) (Set.range (g o')) := by
    intro o o' hoo'
    cases o with
    | none =>
      cases o' with
      | none => exact (hoo' rfl).elim
      | some r =>
        exact Set.disjoint_left.2 fun z hz hz' => hr r hz' (hrK hz)
    | some r =>
      cases o' with
      | none => exact Set.disjoint_left.2 fun z hz hz' => hr r hz (hrK hz')
      | some r' => exact hd fun hc => hoo' (congrArg some hc)
  have hemb := isOpenEmbedding_sigma_of_pairwise_disjoint g hg hgd
  have hfin : IsFinitaryManifold n (Σ _ : Option R, EuclideanSpace ℝ (Fin n)) :=
    isFinitaryManifold_sigma fun _ => isFinitaryManifold_euclidean n
  refine ⟨⟨TopCat.of (Σ _ : Option R, EuclideanSpace ℝ (Fin n)), hfin⟩,
    pt_sigma_euclidean_mem_diskOp (Option R) hfin,
    ⟨⟨fun z => g z.1 z.2, hemb.continuous⟩, hemb.isEmbedding⟩, hemb.isOpen_range, ?_,
    Set.range χ₀, hχ₀.isOpen_range.mem_nhds ⟨0, h00⟩, ?_⟩
  · intro r hr
    exact ⟨⟨some ⟨r, hr⟩, 0⟩, h0 ⟨r, hr⟩⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨⟨none, 0⟩, ⟨none, w⟩, h00, rfl, connectedComponents_mk_sigma_euclidean none 0 w⟩

end FactorizationHomology
