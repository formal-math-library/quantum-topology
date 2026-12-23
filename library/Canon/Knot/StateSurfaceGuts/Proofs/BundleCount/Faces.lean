/-
The number of faces of a disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Euler
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Faces

/-!
# Counting the faces of a disc system

The discs of a disc system cut the part `P` of the boundary along their edges into the faces, and
these are discs.  So the number of faces is the Euler characteristic of `P` plus the number of
edges.

## Main results

* `SkeinStructure.Guts.DiscSystem.ncard_faces`
-/

open Set Topology Metric Manifold3 AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The strip of `P` across the edge `s` of a disc. -/
def edgeStrip (s : Σ i, Fin (D.sides i)) (p : I × ℝ) : P :=
  ⟨D.slab s.1 (rimPoint (Real.pi * (2 * (s.2 : ℕ) + p.1) / D.sides s.1), p.2),
    (D.slab_mem_iff _ _).2 (edgeArc_subset_edges s.1 s.2 ⟨_, edgeBand_param_mem s.2 p.1, rfl⟩)⟩

/-- Every point of an edge has a parameter. -/
theorem exists_edgeStrip_eq {i : Fin m} {j : Fin (D.sides i)} {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ D.edgeArc i j) (t : ℝ) :
    ∃ u : I, (D.edgeStrip ⟨i, j⟩ (u, t) : X) = D.slab i (z, t) := by
  obtain ⟨θ, ⟨h1, h2⟩, rfl⟩ := hz
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  rw [div_le_iff₀ hk] at h1
  rw [le_div_iff₀ hk] at h2
  refine ⟨⟨θ * D.sides i / Real.pi - 2 * (j : ℕ), ?_, ?_⟩, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ Real.pi_pos]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
    linarith
  · simp only [edgeStrip]
    congr 3
    field_simp
    ring

/-- The strips are disjoint. -/
theorem edgeStrip_inj [T2Space X] {s s' : Σ i, Fin (D.sides i)} {p p' : I × ℝ}
    (h : (D.edgeStrip s p : X) = D.edgeStrip s' p') : s = s' ∧ p = p' := by
  obtain ⟨i, j⟩ := s
  obtain ⟨i', j'⟩ := s'
  obtain rfl : i = i' := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne) ⟨_, h⟩ (mem_range_self _)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_slab i).injective h)
  obtain rfl : j = j' := eq_of_mem_edgeArc (z := rimPoint _)
    ⟨_, edgeBand_param_mem j p.1, rfl⟩ ⟨_, edgeBand_param_mem j' p'.1, h1.symm⟩
  have h3 := D.rimPoint_injOn i j (edgeBand_param_mem j p.1) (edgeBand_param_mem j p'.1) h1
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  field_simp at h3
  exact ⟨rfl, Prod.ext (Subtype.ext (by linarith)) h2⟩

/-- The strips are open in `P`. -/
theorem isOpenEmbedding_edgeStrip [T2Space X] (s : Σ i, Fin (D.sides i)) :
    IsOpenEmbedding (D.edgeStrip s) := by
  obtain ⟨i, j⟩ := s
  let r : I → closedBall (0 : ℂ) 1 := fun u =>
    rimPoint (Real.pi * (2 * (j : ℕ) + u) / D.sides i)
  have hr : Continuous r := continuous_rimPoint.comp (by fun_prop)
  have hri : Function.Injective r := fun u v h => congrArg Prod.fst
    (edgeStrip_inj (s := ⟨i, j⟩) (s' := ⟨i, j⟩) (p := (u, 0)) (p' := (v, 0))
      (congrArg (fun z => D.slab i (z, 0)) h)).2
  have hf : IsEmbedding fun p : I × ℝ => D.slab i (r p.1, p.2) :=
    (D.isOpenEmbedding_slab i).isEmbedding.comp
      ((hr.isClosedEmbedding hri).isEmbedding.prodMap IsEmbedding.id)
  refine ⟨IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf, ?_⟩
  have hopen : IsOpen (D.slab i '' {p | p.1 ∉ ⋃ j' ∈ {j' | j' ≠ j}, D.edgeArc i j'}) :=
    (D.isOpenEmbedding_slab i).isOpenMap _ (((toFinite _).isClosed_biUnion fun j' _ =>
      isClosed_edgeArc i j').isOpen_compl.preimage continuous_fst)
  convert hopen.preimage (continuous_subtype_val : Continuous fun y : P => (y : X)) using 1
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨p, e⟩
    refine ⟨_, fun h => ?_, congrArg Subtype.val e⟩
    obtain ⟨j', hne, hj'⟩ := mem_iUnion₂.1 h
    exact hne (eq_of_mem_edgeArc hj' ⟨_, edgeBand_param_mem j p.1, rfl⟩)
  · rintro ⟨⟨w, t⟩, hw, rfl : D.slab i (w, t) = y⟩
    obtain ⟨j', hj'⟩ := exists_mem_edgeArc ((D.slab_mem_iff i _).1 hy) j.pos.ne'
    obtain rfl : j = j' := by
      by_contra hne
      exact hw (mem_iUnion₂.2 ⟨j', Ne.symm hne, hj'⟩)
    obtain ⟨u, hu⟩ := exists_edgeStrip_eq hj' t
    exact ⟨(u, t), Subtype.ext hu⟩

/-- **The number of faces** is the Euler characteristic of `P` plus the number of edges. -/
theorem ncard_faces (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hsides : ∀ i, D.sides i ≠ 0) :
    (D.face '' (P ∩ D.cut)).Finite ∧
      ((D.face '' (P ∩ D.cut)).ncard : ℤ) = eulerCharacteristic ↥P + ∑ i, (D.sides i : ℤ) := by
  have := hX.t2Space
  have := hX.compactSpace
  have hP2 : TopManifold.IsTopologicalManifold 2 ↥P := hP.2.2.2.2.2.2.1
  have := hP2.locallyPathConnectedSpace
  have : CompactSpace P := isCompact_iff_compactSpace.1 hX.isClosed.isCompact
  -- the strips in the product of `P` and an interval, where they are slabs of squares
  let e : (Σ i, Fin (D.sides i)) → (I × I) × ℝ → P × I := fun s q =>
    (D.edgeStrip s (q.1.1, q.2), q.1.2)
  have he : ∀ s, IsOpenEmbedding (e s) := fun s =>
    ((isOpenEmbedding_edgeStrip s).prodMap IsOpenEmbedding.id).comp
      (Homeomorph.isOpenEmbedding
        { toFun := fun q : (I × I) × ℝ => ((q.1.1, q.2), q.1.2)
          invFun := fun q => ((q.1.1, q.2), q.1.2)
          left_inv := fun q => rfl
          right_inv := fun q => rfl })
  have hd : Pairwise fun s s' => Disjoint (range (e s)) (range (e s')) := fun s s' hne =>
    disjoint_left.2 fun y ⟨q, hq⟩ ⟨q', hq'⟩ =>
      hne (edgeStrip_inj (congrArg (fun z : P × I => (z.1 : X)) (hq.trans hq'.symm))).1
  -- what is left of the slabs lies over the faces
  have hslab : ∀ y : P × I, y ∈ univ \ slabs e ↔ (y.1 : X) ∈ D.cut := by
    refine fun y => ⟨?_, fun hy => ⟨mem_univ y, fun h => ?_⟩⟩
    · rintro ⟨-, hy⟩ i ⟨⟨z, t⟩, ht, hz⟩
      obtain ⟨j, hj⟩ := exists_mem_edgeArc ((D.slab_mem_iff i (z, t)).1 (hz ▸ y.1.2)) (hsides i)
      obtain ⟨u, hu⟩ := exists_edgeStrip_eq hj t
      exact hy (mem_iUnion.2 ⟨⟨i, j⟩, ((u, y.2), t), ht, Prod.ext (Subtype.ext (hu.trans hz)) rfl⟩)
    · obtain ⟨s, q, hq, rfl⟩ := mem_iUnion.1 h
      exact hy s.1 ⟨_, hq, rfl⟩
  let Φ : Set X → Set (P × I) := fun F => {y | (y.1 : X) ∈ F}
  have hΦ : InjOn Φ (D.face '' (P ∩ D.cut)) := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ h
    ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · exact (h ▸ hy : ((⟨y, (face_subset x hy).1⟩, 0) : P × I) ∈ Φ (D.face x'))
    · exact (h ▸ hy : ((⟨y, (face_subset x' hy).1⟩, 0) : P × I) ∈ Φ (D.face x))
  have hpiece : ∀ y : P × I, y ∈ univ \ slabs e →
      connectedComponentIn (univ \ slabs e) y = Φ (D.face y.1) := by
    intro y hy
    refine Subset.antisymm (fun z hz => ?_) ?_
    · exact (isPreconnected_connectedComponentIn.image (fun w : P × I => (w.1 : X))
        (by fun_prop)).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hy)) (by
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨w.1.2, (hslab w).1 (connectedComponentIn_subset _ _ hw)⟩) (mem_image_of_mem _ hz)
    · have hF : IsPreconnected (Subtype.val ⁻¹' D.face y.1 : Set P) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 fun x hx => (face_subset _ hx).1]
        exact isPreconnected_connectedComponentIn
      have hF' := hF.prod (isPreconnected_univ (α := I))
      rw [prod_univ] at hF'
      exact hF'.subset_connectedComponentIn (mem_connectedComponentIn ⟨y.1.2, (hslab y).1 hy⟩)
        fun z hz => (hslab z).2 (face_subset _ hz).2
  have himage : connectedComponentIn (univ \ slabs e) '' (univ \ slabs e) =
      Φ '' (D.face '' (P ∩ D.cut)) := by
    ext W
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y.1, ⟨y.1.2, (hslab y).1 hy⟩, rfl⟩, (hpiece y hy).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(⟨x, hx.1⟩, 0), (hslab _).2 hx.2, hpiece _ ((hslab _).2 hx.2)⟩
  -- the faces are discs
  have hprism : ∀ y ∈ univ \ slabs e, IsPrism {y : P × I | y.2 = 0 ∨ y.2 = 1}
      (connectedComponentIn (univ \ slabs e) y) := by
    intro y hy
    obtain ⟨f, hf, hr, -⟩ := D.exists_disc_face hX hP hm (fun i _ _ _ => hsides i)
      ⟨y.1.2, (hslab y).1 hy⟩
    have hfP : ∀ z, f z ∈ P := fun z => (face_subset _ (hr ▸ mem_range_self z)).1
    refine ⟨fun q => (⟨f q.1, hfP _⟩, q.2), (hf.codRestrict P hfP).prodMap IsEmbedding.id, ?_,
      fun q => Iff.rfl⟩
    rw [hpiece y hy]
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨q, rfl⟩
      exact hr ▸ mem_range_self q.1
    · obtain ⟨w, hw⟩ := hr.symm ▸ hz
      exact ⟨(w, z.2), Prod.ext (Subtype.ext hw) rfl⟩
  have hfin : (connectedComponentIn (univ : Set (P × I)) '' univ).Finite := by
    have := TopManifold.isTopologicalManifold_unitInterval.locallyPathConnectedSpace
    refine (finite_range fun c : ConnectedComponents (P × I) =>
      ConnectedComponents.mk ⁻¹' {c}).subset ?_
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, connectedComponents_preimage_singleton.trans (connectedComponentIn_univ y).symm⟩
  have hχ := eulerCharacteristic_eq_of_pieces isClosed_univ hfin he hd (fun _ => subset_univ _)
    fun y hy => Or.inl (hprism y hy)
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _),
    eulerCharacteristic_eq_of_homotopyEquiv (((ContinuousMap.HomotopyEquiv.refl P).prodCongr
      (ContractibleSpace.hequiv_unit I).some).trans (Homeomorph.prodPUnit P).toHomotopyEquiv),
    sep_eq_self_iff_mem_true.2 (by rintro _ ⟨y, hy, rfl⟩; exact hprism y hy), himage,
    hΦ.ncard_image, Fintype.card_sigma] at hχ
  refine ⟨Finite.of_finite_image (himage ▸ finite_pieces isClosed_univ hfin he hd
    fun _ => subset_univ _) hΦ, ?_⟩
  rw [hχ]
  simp

end SkeinStructure.Guts.DiscSystem

end
