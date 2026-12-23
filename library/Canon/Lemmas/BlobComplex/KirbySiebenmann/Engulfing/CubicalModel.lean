/-
Compact piecewise-linear manifolds as unions of faces of lattice cubes.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.CubicalCoordinates
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.CubicalSkeleta
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.PlanarComplex
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Thin
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.StatementNotions.PLTopology.Covers

/-!
# Compact manifolds as unions of faces of lattice cubes

A compact piecewise-linear manifold has triangulations with small simplices.  In the cubical
coordinates, which come from the barycentric ones, it is a union of faces of lattice cubes.

## Main results

* `KirbySiebenmann.exists_fine_triangulation`: triangulations with small simplices.
* `KirbySiebenmann.exists_cubicalModel`: the union of faces of lattice cubes.
-/

open Set Topology Geometry PLBlob PLTopology

namespace KirbySiebenmann

variable {k : ℕ}

/-- A compact manifold lies in finitely many affine subspaces of its dimension. -/
theorem isThin_carrier (W : Manifold k) : IsThin k W.carrier := by
  classical
  choose! B hB hBx e using W.isLocallyCube
  obtain ⟨t, ht, htW⟩ := W.isCompact.elim_nhdsWithin_subcover B hBx
  suffices h : ∀ u ⊆ t, IsThin k (⋃ x ∈ u, B x) from (h t subset_rfl).mono htW
  intro u hu
  induction u using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert x u _ ih =>
    rw [Finset.set_biUnion_insert]
    refine .union ?_ (ih ((Finset.subset_insert x u).trans hu))
    obtain ⟨e⟩ := e x (ht x (hu (Finset.mem_insert_self x u)))
    obtain ⟨f, hf⟩ := exists_extension e.symm
    refine (IsThin.image (f := f) (S := cube k) ⟨{⊤}, fun _ _ =>
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ), by simp⟩
      (isPLOn_of_isCompact isCompact_Icc ((isPL_iff_isPLOn hf).1 e.symm.isPL))).mono fun y hy => ?_
    exact ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).2, by rw [hf, e.symm_apply_apply]⟩

/-- A compact manifold has triangulations with small simplices. -/
theorem exists_fine_triangulation (W : Manifold k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : SimplicialComplex ℝ (Fin W.ambientDim → ℝ),
      K.faces.Finite ∧ K.space = W.carrier ∧ (∀ s ∈ K.faces, s.card ≤ k + 1) ∧
      ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set (Fin W.ambientDim → ℝ)),
        ∀ y ∈ convexHull ℝ (s : Set (Fin W.ambientDim → ℝ)), dist x y < ε := by
  obtain ⟨K, hK, h1, h2, hc, hd⟩ := (isThin_carrier W).exists_complex W.isCompact
    (isSemilinear_of_isLocallyCube W.isCompact W.isLocallyCube) W.isCompact subset_rfl
    (fun p : Fin W.ambientDim → ℝ => Metric.isOpen_ball (x := p) (ε := ε / 2))
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  refine ⟨K, hK, h2.antisymm h1, hc, fun s hs x hx y hy => ?_⟩
  obtain ⟨p, hp⟩ := hd s hs
  exact (dist_triangle_right x y p).trans_lt ((add_lt_add (hp hx) (hp hy)).trans_eq (add_halves ε))

/-- The cubical coordinates are piecewise linear. -/
theorem isPLOn_cubical {V : Type*} [Fintype V] (s : Set (V → ℝ)) : IsPLOn (cubical (V := V)) s := by
  classical
  refine isPLOn_pi fun v => ?_
  suffices h : ∀ t : Finset V, IsPLOn (fun b : V → ℝ => ∑ w ∈ t, min (b v) (b w)) s from
    h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using isPLOn_const (0 : ℝ) s
  | insert w t hw ih =>
    simp only [Finset.sum_insert hw]
    exact ((isPLOn_apply v s).min (isPLOn_apply w s)).add ih

open SimplicialComplex in
/-- A compact manifold is a union of faces of lattice cubes.  The parts in the cubes are small. -/
theorem exists_cubicalModel (W : Manifold k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (Q : Set (Fin N → ℝ)) (e : PLHomeo W.carrier Q),
      (∀ x ∈ Q, latticeFace x ⊆ Q) ∧ (∀ x ∈ Q, {i | ∀ j : ℤ, x i ≠ j}.ncard ≤ k) ∧
      ∀ x y z : Q, y.1 ∈ latticeFace x.1 → z.1 ∈ latticeFace x.1 →
        dist (e.symm y) (e.symm z) < ε := by
  classical
  obtain ⟨K, hK, hKW, hcard, hsmall⟩ := exists_fine_triangulation W hε
  have hV : K.vertices.Finite := by
    refine (hK.preimage (f := fun x => ({x} : Finset (Fin W.ambientDim → ℝ)))
      Finset.singleton_injective.injOn).subset fun x hx => hx
  have := hV.fintype
  let σ := Fintype.equivFin K.vertices
  let p (i : Fin (Fintype.card K.vertices)) : Fin W.ambientDim → ℝ := σ.symm i
  have hp : Function.Injective p := Subtype.val_injective.comp σ.symm.injective
  have hps {s : Finset (Fin W.ambientDim → ℝ)} (hs : s ∈ K.faces) {v} (hv : v ∈ s) :
      ∃ i, p i = v :=
    ⟨σ ⟨v, K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩,
      by simp [p]⟩
  -- the barycentric coordinates
  have hB : ∀ x ∈ K.space, ∃ y ∈ (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space,
      weightedSum _ y = x := fun x hx => by rwa [← image_weightedSum_space K] at hx
  choose! B hB hBx using hB
  have huniq {y} (hy : y ∈ (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space) :
      B (weightedSum _ y) = y := by
    have hx := image_weightedSum_space K ▸ mem_image_of_mem (weightedSum _) hy
    exact injOn_weightedSum K (hB _ hx) hy (hBx _ hx)
  let b (x : Fin W.ambientDim → ℝ) (i : Fin (Fintype.card K.vertices)) : ℝ := B x (p i)
  have hb : IsPLOn b K.space := by
    have := hK.to_subtype
    have h : K.space = ⋃ s : K.faces, convexHull ℝ (s.1 : Set (Fin W.ambientDim → ℝ)) :=
      biUnion_eq_iUnion _ _
    rw [h]
    refine isPLOn_iUnion (fun s => s.1.finite_toSet.isClosed_convexHull ℝ) fun s => ?_
    obtain ⟨c, hc⟩ := exists_affineMap_weights K s.2
    refine (isPLOn_affine ((LinearMap.pi fun i => Finsupp.lapply (p i)).toAffineMap.comp c)
      _).congr fun x hx => ?_
    rw [← image_weightedSum_convexHull] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := convexHull_subset_space ((image_single_mem_faces_onFinsupp _ s.1).2 s.2) hy
    funext i
    simp [b, huniq hy', hc y hy]
  have hsupp {x} (hx : x ∈ K.space) : ∃ s ∈ K.faces, 0 ≤ b x ∧ ∑ i, b x i = 1 ∧
      ∀ v ∉ s, B x v = 0 := by
    obtain ⟨s, hs, h0, h1, h2⟩ := (mem_space_onFinsupp _ _).1 (hB x hx)
    refine ⟨s, hs, fun i => h0 _, ?_, h2⟩
    rw [← h1]
    refine Finset.sum_bij_ne_zero (fun i _ _ => p i) (fun i _ hi => by_contra fun h => hi (h2 _ h))
      (fun i _ _ j _ _ h => hp h) (fun v hv h => ?_) fun i _ _ => rfl
    obtain ⟨i, rfl⟩ := hps hs hv
    exact ⟨i, Finset.mem_univ i, h, rfl⟩
  have hlift {s} (hs : s ∈ K.faces) {c : Fin (Fintype.card K.vertices) → ℝ} (hc0 : 0 ≤ c)
      (hc1 : ∑ i, c i = 1) (hcs : ∀ i, p i ∉ s → c i = 0) :
      ∃ x ∈ convexHull ℝ (s : Set (Fin W.ambientDim → ℝ)), b x = c := by
    let y := Finsupp.embDomain ⟨p, hp⟩ (Finsupp.equivFunOnFinite.symm c)
    have hy (i) : y (p i) = c i := Finsupp.embDomain_apply_self ..
    have hy0 {v} (hv : v ∉ range p) : y v = 0 := Finsupp.embDomain_of_notMem_range _ _ _ hv
    have hys : y ∈ convexHull ℝ ((s.image fun i => Finsupp.single i (1 : ℝ) :
        Finset ((Fin W.ambientDim → ℝ) →₀ ℝ)) : Set ((Fin W.ambientDim → ℝ) →₀ ℝ)) := by
      refine (mem_convexHull_image_single s y).2 ⟨fun v => ?_, ?_, fun v hv => ?_⟩
      · by_cases hv : v ∈ range p
        · obtain ⟨i, rfl⟩ := hv
          exact (hc0 i).trans_eq (hy i).symm
        · exact (hy0 hv).ge
      · rw [← hc1]
        refine (Finset.sum_bij_ne_zero (fun i _ _ => p i)
          (fun i _ hi => by_contra fun h => hi (hcs _ h))
          (fun i _ _ j _ _ h => hp h) (fun v hv h => ?_) fun i _ _ => (hy i).symm).symm
        obtain ⟨i, rfl⟩ := hps hs hv
        exact ⟨i, Finset.mem_univ i, hy i ▸ h, rfl⟩
      · by_cases hv' : v ∈ range p
        · obtain ⟨i, rfl⟩ := hv'
          exact (hy i).trans (hcs i hv)
        · exact hy0 hv'
    refine ⟨weightedSum _ y, image_weightedSum_convexHull s ▸ mem_image_of_mem _ hys, ?_⟩
    have hy' := convexHull_subset_space ((image_single_mem_faces_onFinsupp _ s).2 hs) hys
    funext i
    exact (congrArg (fun z => z (p i)) (huniq hy')).trans (hy i)
  -- the cubical coordinates
  let F (x : Fin W.ambientDim → ℝ) : Fin (Fintype.card K.vertices) → ℝ := cubical (b x)
  have hinj : InjOn F K.space := by
    intro x hx x' hx' h
    obtain ⟨s, hs, h0, -, h2⟩ := hsupp hx
    obtain ⟨s', hs', h0', -, h2'⟩ := hsupp hx'
    have hbb : b x = b x' := cubical_injOn h0 h0' h
    rw [← hBx x hx, ← hBx x' hx']
    congr 1
    ext v
    by_cases hv : v ∈ range p
    · obtain ⟨i, rfl⟩ := hv
      exact congrFun hbb i
    · rw [h2 v fun h => hv (hps hs h), h2' v fun h => hv (hps hs' h)]
  obtain ⟨e, he⟩ := exists_plHomeo_image (X := W) (F := F)
    (hKW ▸ (isPLOn_cubical univ).comp hb (mapsTo_univ _ _)) (hKW ▸ hinj)
  have key {x} (hx : x ∈ K.space) : {i | ∀ j : ℤ, F x i ≠ j}.ncard ≤ k ∧ ∃ s ∈ K.faces,
      ∀ y ∈ latticeFace (F x), ∃ x' ∈ convexHull ℝ (s : Set (Fin W.ambientDim → ℝ)), F x' = y := by
    obtain ⟨s, hs, h0, h1, h2⟩ := hsupp hx
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, b x i ≤ b x i₀ := by
      have : Nonempty (Fin (Fintype.card K.vertices)) := by
        by_contra h
        have := not_nonempty_iff.1 h
        simp at h1
      exact Finite.exists_max _
    have hF₀ : F x i₀ = 1 := (cubical_eq_sum hi₀).trans h1
    have hF1 (i) : F x i ≤ 1 := cubical_le_sum.trans_eq h1
    have hF0 {i} (hi : p i ∉ s) : F x i = 0 := by
      have h3 : b x i = 0 := h2 _ hi
      simp only [F, cubical, h3]
      exact Finset.sum_eq_zero fun w _ => min_eq_left (h0 w)
    have hFn (i) : 0 ≤ F x i := Finset.sum_nonneg fun w _ => le_min (h0 i) (h0 w)
    refine ⟨?_, s, hs, fun y hy => ?_⟩
    · have hsub : {i | ∀ j : ℤ, F x i ≠ j} ⊆
          ((Finset.univ.filter fun i => p i ∈ s).erase i₀ : Finset (Fin _)) := fun i hi => by
        refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ i,
          by_contra fun h => hi 0 (by simpa using hF0 h)⟩⟩)
        rintro rfl
        exact hi 1 (by simpa using hF₀)
      have hi₀ : i₀ ∈ Finset.univ.filter fun i => p i ∈ s := by
        by_contra h
        exact zero_ne_one ((hF0 (by simpa using h)).symm.trans hF₀)
      have hle : (Finset.univ.filter fun i => p i ∈ s).card ≤ s.card :=
        Finset.card_le_card_of_injOn p (by simp [MapsTo]) hp.injOn
      have h3 := hcard s hs
      refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [ncard_coe_finset, Finset.card_erase_of_mem hi₀]
      omega
    · have hy0 : 0 ≤ y := fun i => (Int.cast_nonneg (Int.floor_nonneg.2 (hFn i))).trans (hy.1 i)
      have hy1 (i) : y i ≤ 1 := (hy.2 i).trans ((Int.cast_le.2 (Int.ceil_le.2
        ((hF1 i).trans_eq Int.cast_one.symm))).trans_eq Int.cast_one)
      have hyi₀ : y i₀ = 1 := (hy1 i₀).antisymm (by simpa [hF₀] using hy.1 i₀)
      obtain ⟨c, hc0, rfl, hcz⟩ := exists_cubical_eq hy0
      have : Nonempty (Fin (Fintype.card K.vertices)) := ⟨i₀⟩
      obtain ⟨i₁, hi₁⟩ := Finite.exists_max c
      obtain ⟨x', hx', hbx'⟩ := hlift hs hc0 (((cubical_eq_sum hi₁).symm.trans_le (hy1 i₁)).antisymm
        (hyi₀.symm.trans_le cubical_le_sum)) fun i hi => (hcz i).2 ((by
          simpa [hF0 hi] using hy.2 i : cubical c i ≤ 0).antisymm (hy0 i))
      exact ⟨x', hx', by simp only [F, hbx']⟩
  refine ⟨_, F '' W.carrier, e, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy
    obtain ⟨-, s, hs, h⟩ := key (hKW ▸ hx)
    obtain ⟨x', hx', rfl⟩ := h y hy
    exact mem_image_of_mem F (hKW ▸ K.convexHull_subset_space hs hx')
  · rintro _ ⟨x, hx, rfl⟩
    exact (key (hKW ▸ hx)).1
  · rintro ⟨_, x, hx, rfl⟩ ⟨y, hyQ⟩ ⟨z, hzQ⟩ hy hz
    obtain ⟨-, s, hs, h⟩ := key (hKW ▸ hx)
    have he' {y} (hy : y ∈ convexHull ℝ (s : Set (Fin W.ambientDim → ℝ)))
        (hyQ : F y ∈ F '' W.carrier) : (e.symm ⟨F y, hyQ⟩ : Fin W.ambientDim → ℝ) = y := by
      have hyW : y ∈ W.carrier := hKW ▸ K.convexHull_subset_space hs hy
      rw [show (⟨F y, hyQ⟩ : F '' W.carrier) = e ⟨y, hyW⟩ from Subtype.ext (he ⟨y, hyW⟩).symm,
        e.symm_apply_apply]
    obtain ⟨y', hy', rfl⟩ := h y hy
    obtain ⟨z', hz', rfl⟩ := h z hz
    rw [Subtype.dist_eq, he' hy', he' hz']
    exact hsmall s hs y' hy' z' hz'

end KirbySiebenmann
