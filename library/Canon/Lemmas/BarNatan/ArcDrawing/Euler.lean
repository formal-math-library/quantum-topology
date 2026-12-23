/-
The Euler characteristic of a placed surface.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Renaming
import Canon.Lemmas.BarNatan.Underlying.Arcs

/-!
# The Euler characteristic of a placed surface

A component of a placed surface arises from components of the surfaces in the holes and from
cylinders over closed strands, if they are glued along vertical lines to the walls over the other
strands. Walls and vertical lines are contractible, so its Euler characteristic is determined by
those of the components in the holes.

## Main result

* `RefinedNotions.ArcPicture.eulerCharacteristic_component_surface`
-/

open Set Metric Function FurtherNotions BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  AlgebraicTopology RealAlgebraic

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k} {S S' : Fin d → Set ℂ} {C : Fin d → Set (ℂ × ℝ)}
  (hP : P.IsPictureOf D) (hS : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S i))
  {hS' : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S' i)}
include hS

/-- **The strands with ends are retracts** of the plane. -/
theorem exists_retraction_strand (x : ArcEnd (Fin d) ks k) :
    ∃ r : ℂ → ℂ, Continuous r ∧ (∀ z, r z ∈ hP.strand (Sum.inl x)) ∧
      EqOn r id (hP.strand (Sum.inl x)) := by
  have hK := subset_of_mem_pieces (hP.strand_mem_pieces (Sum.inl x))
  obtain ⟨θ, hθ⟩ := exists_injective_real_of_subset (P.isSmoothing_curve hS)
    (hK.trans subset_union_left) (hP.isConnected_strand (Sum.inl x)) fun h hd => by
      rcases x with q | ⟨i, j⟩
      · exact disjoint_left.1 hd (hP.point_mem_strand (Sum.inl q))
          (P.strands_inter_sphere.symm.subset (mem_range_self q)).2
      -- the arc of the curve in the hole would consist of marked points
      set L := connectedComponentIn (S i) (markedPoint (ks i) j)
      have hj := mem_of_isSmoothing (hS i) j
      have hL1 : L ⊆ closedBall 0 1 := (connectedComponentIn_subset _ _).trans (hS i).2.2.1
      have hLK : (fun z => P.hole i (expand z)) '' L ⊆ hP.strand (Sum.inl (Sum.inr ⟨i, j⟩)) := by
        obtain ⟨y, -, hy⟩ := h
        have h1 := hP.point_mem_strand (Sum.inr ⟨i, j⟩)
        rw [← hy] at h1 ⊢
        rw [connectedComponentIn_eq h1]
        refine (isPreconnected_connectedComponentIn.image _
          ((P.contDiff_hole i).continuous.comp_continuousOn
            (continuousOn_expand.mono hL1))).subset_connectedComponentIn
          ⟨_, mem_connectedComponentIn hj.1, congrArg Prod.fst (P.place_markedPoint i j 0)⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨h2, h3⟩ := expand_spec (mem_closedBall_zero_iff.1 (hL1 hz))
        exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨mem_closedBall_zero_iff.2 h2,
          mem_preimage.2 (mem_of_eq_of_mem h3 (connectedComponentIn_subset _ _ hz))⟩, rfl⟩)
      have hfin : L.Finite := (finite_range (markedPoint (ks i))).subset fun z hz => by
        obtain ⟨m, hm⟩ := P.exists_eq_of_place_mem_strands (q := (z, 0)) ⟨hL1 hz, by simp⟩
          (hK (hLK (mem_image_of_mem _ hz)))
        exact ⟨m, (congrArg Prod.fst hm).symm⟩
      obtain ⟨m, ⟨hm, hm'⟩, -⟩ := existsUnique_ne_mem_component
        (injective_of_strictMono_arg (strictMono_arg_markedPoint (ks i))) (hS i) j
      exact isPreconnected_connectedComponentIn.infinite_of_nontrivial
        ⟨_, hm', _, mem_connectedComponentIn hj.1, fun h => hm
          (injective_of_strictMono_arg (strictMono_arg_markedPoint (ks i)) h)⟩ hfin
  exact exists_retraction_of_injective (hP.isCompact_strand _) (hP.isConnected_strand _) hθ

/-- **The strands without ends are loops** of a placed curve. -/
theorem strand_mem_pieces_curve (l : Fin D.loops) :
    hP.strand (Sum.inr l) ∈ pieces (P.curve S) ∧
      Disjoint (hP.strand (Sum.inr l)) (sphere 0 1) := by
  set K := hP.strand (Sum.inr l)
  have hx : ∀ x, P.point x ∉ K := fun x hx => by
    rcases hP.eq_or_of_mem_strand hx (hP.point_mem_strand x) with h | ⟨y, h, -⟩
    exacts [Sum.inr_ne_inl h, Sum.inr_ne_inl h]
  have hK := subset_of_mem_pieces (hP.strand_mem_pieces (Sum.inr l))
  constructor
  · set R := (⋃ a ∈ {a | a ≠ Sum.inr l}, hP.strand a) ∪
      ⋃ i, P.hole i '' (closedBall 0 2 ∩ shrink ⁻¹' S i)
    have hR : IsClosed R :=
      ((toFinite _).isClosed_biUnion fun a _ => (hP.isCompact_strand a).isClosed).union
        (isClosed_iUnion_of_finite fun i => (((isCompact_closedBall 0 2).inter_right
          ((hS i).2.1.isClosed.preimage contDiff_shrink.continuous)).image
            (P.contDiff_hole i).continuous).isClosed)
    have hKR : Disjoint K R := disjoint_left.2 fun z hz h => by
      rcases h with h | h
      · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
        rcases hP.eq_or_of_mem_strand h hz with h | ⟨y, -, h⟩
        exacts [ha h, Sum.inr_ne_inl h]
      · obtain ⟨i, w, ⟨hw, -⟩, rfl⟩ := mem_iUnion.1 h
        rw [mem_closedBall_zero_iff] at hw
        obtain ⟨j, r, hr, rfl⟩ := (P.hole_mem_strands_iff i (hw.trans (by norm_num))).1 (hK hz)
        rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)] at hw
        obtain rfl := le_antisymm hw hr
        exact hx (Sum.inr ⟨i, j⟩) (by simpa [point] using hz)
    have hU : P.curve S = K ∪ R := by
      rw [← union_assoc]
      refine congrArg (· ∪ _) (Subset.antisymm (fun z hz => ?_) (union_subset hK
        (iUnion₂_subset fun a _ => subset_of_mem_pieces (hP.strand_mem_pieces a))))
      obtain ⟨a, ha⟩ := hP.exists_mem_strand hz
      rcases eq_or_ne a (Sum.inr l) with rfl | h
      exacts [Or.inl ha, Or.inr (mem_iUnion₂.2 ⟨a, h, ha⟩)]
    obtain ⟨z, hz⟩ := (hP.isConnected_strand (Sum.inr l)).nonempty
    refine ⟨z, Or.inl (hK hz), ?_⟩
    rw [hU, connectedComponentIn_union_left (hP.isCompact_strand _).isClosed hR hKR hz]
    exact (connectedComponentIn_subset _ _).antisymm
      ((hP.isConnected_strand (Sum.inr l)).isPreconnected.subset_connectedComponentIn hz subset_rfl)
  · refine disjoint_left.2 fun z hz hz1 => ?_
    obtain ⟨q, rfl⟩ := P.strands_inter_sphere.subset ⟨hK hz, hz1⟩
    exact hx (Sum.inl q) hz

variable {hS} (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i))
  {X : ∀ i, Cobordism (holeSmoothing hS i) (holeSmoothing hS' i)}
  (hX : ∀ i, IsUnderlying _ (hS i) (hS' i) (C i) (X i)) (hD : D.IsDrawable)
include hC hX hD

/-- **The Euler characteristic of a component of a placed surface** is the sum of the weights of the
components of the surfaces in the holes that it is made of, plus half the number of its boundary
points. -/
theorem eulerCharacteristic_component_surface (a : Cell D (holeSmoothing hS) (holeSmoothing hS')) :
    eulerCharacteristic ↥(component (P.surface C) (cell hP hS hS' C a)) =
      D.mapWeight X (D.mapCls X (cellVertex D _ _ a)) + (pointCount (Finset.univ.filter fun x =>
        D.outPort _ _ x ∈ D.mapCls X (cellVertex D _ _ a)) / 2 : ℕ) := by
  have hcells := isCellUnion_surface hP hC (hS := hS) (hS' := hS')
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (holeSmoothing hS i).even
  set K := D.mapCls X (cellVertex D _ _ a) with hKdef
  have hK : ∀ v v', (D.mapGlue X).r v v' → v ∈ K → v' ∈ K := fun v v' h hv =>
    (D.mem_mapCls X).2 ((D.mapGlue X).trans ((D.mem_mapCls X).1 hv) h)
  set V := component (P.surface C) (cell hP hS hS' C a) with hVdef
  have hV : V = ⋃ b ∈ {b | cellVertex D _ _ b ∈ K}, cell hP hS hS' C b := by
    rw [hVdef, hcells.component_cell]
    refine congrArg (fun s : Set (Cell D _ _) => ⋃ b ∈ s, cell hP hS hS' C b) (Set.ext fun b => ?_)
    exact hcells.component_eq_iff.symm.trans ((component_cell_eq_iff hP hC hX hD).trans
      (D.mem_mapCls X).symm)
  -- the walls over the strands with ends
  set E := Finset.univ.filter fun x : ArcEnd (Fin d) ks k =>
    t x = true ∧ D.endVertex (holeSmoothing hS) (holeSmoothing hS') x ∈ K with hE
  set B := ⋃ x ∈ E, hP.strand (Sum.inl x) ×ˢ Icc (0 : ℝ) 1 with hB
  -- the surfaces in the holes and the cylinders over the closed strands
  set T := fun i => Finset.univ.filter fun x =>
    D.holePort (holeSmoothing hS) (holeSmoothing hS') i x ∈ K with hT
  set L := Finset.univ.filter fun l : Fin D.loops =>
    D.botLoop (holeSmoothing hS) (holeSmoothing hS') (Sum.inl l) ∈ K with hL
  set F : Fin d ⊕ Fin D.loops → Set (ℂ × ℝ) :=
    Sum.elim (fun i => P.place i '' ⋃ x ∈ T i, holePiece hS hS' C ⟨i, x⟩)
      fun l => hP.strand (Sum.inr l) ×ˢ Icc 0 1 with hF
  set A := ⋃ m ∈ Finset.univ.disjSum L, F m with hA
  -- the vertical lines over the marked points of the holes
  set M := Finset.univ.filter fun y : Σ i, Fin (ks i) =>
    D.holePort (holeSmoothing hS) (holeSmoothing hS') y.1 (Sum.inl y.2) ∈ K with hM
  have hTm : ∀ {i x}, x ∈ T i ↔ D.holePort _ _ i x ∈ K := by simp [hT]
  have hLm : ∀ {l}, l ∈ L ↔ D.botLoop _ _ (Sum.inl l) ∈ K := by simp [hL]
  have hMm : ∀ {i j}, ⟨i, j⟩ ∈ M ↔ D.holePort _ _ i (Sum.inl j) ∈ K := by simp [hM]
  have hbase : ∀ x, D.endVertex _ _ x ∈ K →
      ∃ y ∈ E, hP.strand (Sum.inl y) = hP.strand (Sum.inl x) := fun x hx =>
    ⟨D.arcBase t x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ArcDiagram.t_arcBase ht x,
      hK _ _ (D.mapGlue_endVertex_arcBase t X x) hx⟩, by
        unfold ArcDiagram.arcBase
        split_ifs
        exacts [rfl, hP.strand_pair x]⟩
  have hFA : ∀ m ∈ Finset.univ.disjSum L, F m ⊆ A := fun m hm =>
    subset_iUnion₂ (s := fun m (_ : m ∈ Finset.univ.disjSum L) => F m) m hm
  have hEB : ∀ x ∈ E, hP.strand (Sum.inl x) ×ˢ Icc (0 : ℝ) 1 ⊆ B := fun x hx =>
    subset_iUnion₂ (s := fun x (_ : x ∈ E) => hP.strand (Sum.inl x) ×ˢ Icc (0 : ℝ) 1) x hx
  have hTF : ∀ {i x}, x ∈ T i → P.place i '' holePiece hS hS' C ⟨i, x⟩ ⊆ F (Sum.inl i) :=
    fun {i x} hx => image_mono
      (subset_iUnion₂ (s := fun x (_ : x ∈ T i) => holePiece hS hS' C ⟨i, x⟩) x hx)
  have hVAB : V = A ∪ B := by
    rw [hV]
    refine Subset.antisymm (iUnion₂_subset fun b hb => ?_)
      (union_subset (iUnion₂_subset fun m hm => ?_) (iUnion₂_subset fun x hx =>
        subset_iUnion₂_of_subset (Sum.inl (Sum.inl x)) (Finset.mem_filter.1 hx).2.2 subset_rfl))
    · rcases b with (x | l) | ⟨i, x⟩
      · obtain ⟨y, hy, h⟩ := hbase x hb
        exact (prod_mono h.ge subset_rfl).trans ((hEB y hy).trans subset_union_right)
      · exact (hFA _ (Finset.inr_mem_disjSum.2 (hLm.2 hb))).trans subset_union_left
      · exact (hTF (hTm.2 hb)).trans ((hFA _ (Finset.inl_mem_disjSum.2 (Finset.mem_univ i))).trans
          subset_union_left)
    · rcases m with i | l
      · rw [hF, Sum.elim_inl, image_iUnion₂]
        exact iUnion₂_subset fun x hx => subset_iUnion₂_of_subset (Sum.inr ⟨i, x⟩) (hTm.1 hx)
          subset_rfl
      · exact subset_iUnion₂_of_subset (Sum.inl (Sum.inr l)) (hLm.1 (Finset.inr_mem_disjSum.1 hm))
          subset_rfl
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hnot : ∀ {x l z}, z ∈ hP.strand (Sum.inl x) → z ∈ hP.strand (Sum.inr l) → False :=
    fun {x l z} h h' => by
      rcases hP.eq_or_of_mem_strand h h' with h | ⟨y, -, h⟩
      exacts [Sum.inl_ne_inr h, Sum.inr_ne_inl h]
  have hAB : A ∩ B = ⋃ y ∈ M, {P.point (Sum.inr y)} ×ˢ Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ (iUnion₂_subset ?_)
    · rintro ⟨z, τ⟩ ⟨h, h'⟩
      obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h
      obtain ⟨x, hx, h'⟩ := mem_iUnion₂.1 h'
      rcases m with i | l
      · obtain ⟨q, hq, hqz⟩ := h
        obtain ⟨x', hx', hq⟩ := mem_iUnion₂.1 hq
        obtain ⟨j, hj, hjx⟩ := exists_markedPoint_of_mem_strands hC hX hq (by
          rw [hqz]
          exact subset_of_mem_pieces (hP.strand_mem_pieces _) h'.1)
        exact mem_iUnion₂.2 ⟨⟨i, j⟩, hMm.2 (hK _ _ (.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl,
          (X i).rel.symm hjx⟩)) (hTm.1 hx')), congrArg Prod.fst (hqz.symm.trans hj), h'.2⟩
      · exact (hnot h'.1 h.1).elim
    · rintro ⟨i, j⟩ hij ⟨z, τ⟩ ⟨rfl, hτ⟩
      obtain ⟨y, hy, h⟩ := hbase (Sum.inr ⟨i, j⟩) (hMm.1 hij)
      refine ⟨hFA (Sum.inl i) (Finset.inl_mem_disjSum.2 (Finset.mem_univ i))
        (hTF (hTm.2 (hMm.1 hij)) ⟨(markedPoint (ks i) j, τ), subset_component
          (edge_subset _ (hS i) (hC i) _) ⟨rfl, hτ⟩, P.place_markedPoint i j τ⟩),
        hEB y hy ⟨h.symm.subset (hP.point_mem_strand _), hτ⟩⟩
  -- the walls
  obtain ⟨hrB, hχB⟩ := eulerCharacteristic_biUnion_of_retraction (s := E)
    (K := fun x => hP.strand (Sum.inl x) ×ˢ Icc (0 : ℝ) 1)
    (fun x _ => (hP.isCompact_strand _).prod hI)
    (fun x hx x' hx' hne => disjoint_left.2 fun q h h' => by
      rcases hP.eq_or_of_mem_strand h.1 h'.1 with e | ⟨y, e, e'⟩
      · exact hne (Sum.inl_injective e)
      · obtain rfl := Sum.inl_injective e
        obtain rfl := Sum.inl_injective e'
        have h1 := (Finset.mem_filter.1 hx').2.1
        rw [ht.1, (Finset.mem_filter.1 hx).2.1] at h1
        exact Bool.false_ne_true h1)
    fun x _ => exists_retraction_prod (exists_retraction_strand hP hS x)
  -- the vertical lines
  obtain ⟨hrM, hχM⟩ := eulerCharacteristic_biUnion_of_retraction (s := M)
    (K := fun y => {P.point (Sum.inr y)} ×ˢ Icc (0 : ℝ) 1)
    (fun y _ => isCompact_singleton.prod hI) (fun y _ y' _ hne => disjoint_left.2 fun q h h' => hne
      (P.point_inr_injective (h.1.symm.trans h'.1)))
    fun y _ => exists_retraction_prod ⟨fun _ => P.point (Sum.inr y), continuous_const,
      fun _ => rfl, fun z hz => (mem_singleton_iff.1 hz).symm⟩
  -- the surfaces in the holes
  have hχF : ∀ i, (∃ N, IsHomologyFinite ↥(F (Sum.inl i)) N) ∧
      eulerCharacteristic ↥(F (Sum.inl i)) = ∑ r ∈ (T i).image (X i).cls,
        partWeight _ _ (r.sup (X i).genus) r + (pointCount (T i) / 2 : ℕ) := fun i => by
    obtain ⟨⟨N, hN⟩, hχ⟩ := (hX i).eulerCharacteristic_iUnion (hC i) (T i) fun x hx y hxy =>
      hTm.2 (hK _ _ (.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, hxy⟩)) (hTm.1 hx))
    obtain ⟨e⟩ := P.nonempty_homeomorph_place i
      (iUnion₂_subset fun x (_ : x ∈ T i) => holePiece_subset hC ⟨i, x⟩)
    exact ⟨⟨N, hN.of_homeomorph e⟩, (eulerCharacteristic_eq_of_homeomorph e).symm.trans hχ⟩
  -- the cylinders over the closed strands
  have : ContractibleSpace (Icc (0 : ℝ) 1) := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  have hχL : ∀ l, (∃ N, IsHomologyFinite ↥(F (Sum.inr l)) N) ∧
      eulerCharacteristic ↥(F (Sum.inr l)) = 0 := fun l => by
    obtain ⟨hl, hl1⟩ := strand_mem_pieces_curve hP hS l
    have hT := P.isSmoothing_curve hS
    obtain ⟨hn, hc, -, hb, -⟩ := isNeatCurve_of_mem_pieces hT hl
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_isNeatCurve hn hc hb
    have e := Homeomorph.Set.prod (hP.strand (Sum.inr l)) (Icc (0 : ℝ) 1)
    have h := hN.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)
    exact ⟨⟨N, h.1.of_homeomorph e.symm⟩, (eulerCharacteristic_eq_of_homeomorph e).trans
      (h.2.trans (eulerCharacteristic_part (hb := P.strictMono_arg) (hS := hT)
        (Sum.inr ⟨_, hl, hl1⟩)))⟩
  have hFc : ∀ m, IsCompact (F m) := by
    rintro (i | l)
    · have hpc : ∀ x, IsCompact (holePiece hS hS' C ⟨i, x⟩) := fun x =>
        (hC i).2.2.1.of_isClosed_subset
          (isClosed_of_mem_pieces (hC i).2.2.1.isClosed (holePiece_mem_pieces hC ⟨i, x⟩))
          (subset_of_mem_pieces (holePiece_mem_pieces hC ⟨i, x⟩))
      exact ((T i).isCompact_biUnion fun x _ => hpc x).image_of_continuousOn
        ((P.continuousOn_place i).mono (iUnion₂_subset fun x _ => holePiece_subset hC ⟨i, x⟩))
    · exact (hP.isCompact_strand _).prod hI
  have hFd : Pairwise (Disjoint on F) := by
    have key : ∀ i l, Disjoint (F (Sum.inl i)) (F (Sum.inr l)) := fun i l => by
      refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ h
      obtain ⟨x, -, hq⟩ := mem_iUnion₂.1 hq
      obtain ⟨j, hj, -⟩ := exists_markedPoint_of_mem_strands hC hX hq
        (subset_of_mem_pieces (hP.strand_mem_pieces _) h.1)
      rw [hj] at h
      exact hnot (hP.point_mem_strand (Sum.inr ⟨i, j⟩)) h.1
    rintro (i | l) (i' | l') hne
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      obtain ⟨x, -, hq⟩ := mem_iUnion₂.1 hq
      obtain ⟨x', -, hq'⟩ := mem_iUnion₂.1 hq'
      exact hne (congrArg Sum.inl (P.eq_of_place_eq (holePiece_subset hC ⟨i', x'⟩ hq')
        (holePiece_subset hC ⟨i, x⟩ hq) h).1.symm)
    · exact key i l'
    · exact (key i' l).symm
    · refine disjoint_left.2 fun q h h' => ?_
      rcases hP.eq_or_of_mem_strand h.1 h'.1 with h | ⟨y, h, -⟩
      exacts [hne (congrArg Sum.inr (Sum.inr_injective h)), Sum.inr_ne_inl h]
  obtain ⟨hfA, hχA⟩ := eulerCharacteristic_biUnion (s := Finset.univ.disjSum L) (K := F)
    (fun m _ => hFc m) (fun m _ m' _ h => hFd h) fun m _ => by
      rcases m with i | l
      exacts [(hχF i).1, (hχL l).1]
  have hχ := (SkeinStructure.PlaneCurve.eulerCharacteristic_union_add_inter_of_finite
    ((Finset.univ.disjSum L).isCompact_biUnion fun m _ => hFc m)
    (E.isCompact_biUnion fun x _ => (hP.isCompact_strand (Sum.inl x)).prod hI) hfA hrB
    (hAB ▸ hrM)).2
  -- the numbers
  rw [Finset.sum_disjSum, Finset.sum_congr rfl fun i _ => (hχF i).2,
    Finset.sum_congr (s₁ := L) rfl fun l _ => (hχL l).2, Finset.sum_const_zero, add_zero,
    Finset.sum_add_distrib] at hχA
  have hpc : ∀ i, pointCount (T i) = (Finset.univ.filter fun j : Fin (ks i) =>
      D.holePort (holeSmoothing hS) (holeSmoothing hS') i (Sum.inl j) ∈ K).card := fun i =>
    congrArg Finset.card (Finset.filter_congr fun j _ => hTm)
  have h1 := ArcDiagram.card_filter_endVertex ht X K hK
  have h2 : M.card = ∑ i, pointCount (T i) :=
    (card_filter_sigma _).trans (Finset.sum_congr rfl fun i _ => (hpc i).symm)
  have h3 : ∀ i, ∃ m, pointCount (T i) = 2 * m := fun i =>
    ⟨_, (hpc i).trans ((holeSmoothing hS i).card_filter_eq_two_mul _ fun j hj =>
      hK _ _ (.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, (X i).rel_pair j⟩)) hj)⟩
  have h4 : pointCount (Finset.univ.filter fun x =>
      D.outPort (holeSmoothing hS) (holeSmoothing hS') x ∈ K) = (Finset.univ.filter fun q : Fin k =>
        D.outPort (holeSmoothing hS) (holeSmoothing hS') (Sum.inl q) ∈ K).card := by
    simp [pointCount]
  choose m hm using h3
  have h6 : ∑ i, pointCount (T i) = 2 * ∑ i, m i :=
    (Finset.sum_congr rfl fun i _ => hm i).trans (Finset.mul_sum _ _ _).symm
  rw [← h4, ← Finset.sum_congr rfl fun i _ => hpc i, h6] at h1
  change _ = 2 * E.card at h1
  simp only [hm, Nat.mul_div_cancel_left _ two_pos] at hχA
  have h5 : D.mapWeight X K = ∑ i, ∑ r ∈ (T i).image (X i).cls,
      partWeight (holeSmoothing hS i) (holeSmoothing hS' i) (r.sup (X i).genus) r := rfl
  rw [hAB, hχM, hχA, hχB, ← h5, h2, h6, ← hVAB, ← Nat.cast_sum] at hχ
  omega

end RefinedNotions.ArcPicture

end
