import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# A part of a polygon that holds the vertex of a straight dual graph

Let a piece of a disc be carried by an injective affine map into the polygon of a face, reaching
the crossing points on its rim only in that of the first side.  In the piece a straight dual graph
is then a star whose first leg ends at that crossing point.

## Main results

* `BordismPresentation.StringNets.exists_exit`: the segment out of a piece meets its frontier.
* `BordismPresentation.StringNets.DualPlaces.exists_isStar_piece`: the star in the piece.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology CategoryTheory MonoidalCategory BordismPresentation.StringNet
open scoped Manifold

universe s v u t

/-- A segment from inside a piece to a point not inside meets the frontier. -/
theorem exists_exit {Q : Set ℂ} (hQ : IsPiece Q) {m w : ℂ} (hm : m ∈ interior Q)
    (hw : w ∉ interior Q) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ((1 - r : ℝ) : ℂ) * m + (r : ℂ) * w ∈ frontier Q := by
  obtain ⟨x, hx, hxf⟩ : ∃ x ∈ segment ℝ m w, x ∈ frontier Q := by
    by_contra h
    push Not at h
    have hsub : segment ℝ m w ⊆ interior Q ∪ Qᶜ := fun x hx => by
      by_cases hxQ : x ∈ Q
      · by_cases hxi : x ∈ interior Q
        · exact .inl hxi
        · exact absurd ⟨subset_closure hxQ, hxi⟩ (h x hx)
      · exact .inr hxQ
    exact hw ((convex_segment m w).isPreconnected.subset_left_of_subset_union isOpen_interior
      hQ.isCompact.isClosed.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)) hsub
      ⟨m, left_mem_segment ℝ m w, hm⟩ (right_mem_segment ℝ m w))
  obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hx
  refine ⟨r, ⟨hr.1.lt_of_ne fun h0 => hxf.2 ?_, hr.2⟩, hxf⟩
  simpa [← h0] using hm

/-- An affine map keeps the points of segments. -/
theorem affineMap_segment_point (L : ℂ →ᵃ[ℝ] ℂ) (a b : ℂ) (r : ℝ) :
    L (((1 - r : ℝ) : ℂ) * a + (r : ℂ) * b) = (1 - r) • L a + r • L b := by
  have h := L.apply_lineMap a b r
  simp only [AffineMap.lineMap_apply_module] at h
  simpa only [Complex.real_smul] using h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The segment across a dart, read in the polygon on its left. -/
theorem DualPlaces.halfPath_of_face (P : DualPlaces M) (Δ : CellDecomposition σ M base) {f : F}
    {y : D} (hy : M.face y = f) (s : ℝ) :
    P.halfPath Δ y s = Δ.cell f ((1 - s) • P.apex f + s • P.sidePoint base y) := by
  subst hy
  rfl

/-- An edge of a straight dual graph is drawn by the segments of the two darts. -/
theorem DualPlaces.exists_edge_eq_halfPath (P : DualPlaces M) (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) (e : Fin (Nat.card E))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ y, ∃ s ∈ Icc (0 : ℝ) 1, (P.dualGraph Δ o X ψ).edge e t = P.halfPath Δ y s := by
  show ∃ y, ∃ s ∈ Icc (0 : ℝ) 1, P.crossPath Δ _ t = _
  unfold DualPlaces.crossPath
  split_ifs with h
  · exact ⟨_, _, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact ⟨_, _, ⟨by linarith [ht.2], by linarith⟩, rfl⟩

/-- **The star in a piece of a polygon.**  In the piece `Q` of the disc `h`, which the affine map
`L` carries into the polygon of `f`, the straight dual graph is the vertex of `f` with straight
legs, the first to the point `c` over the crossing of the first side and the others off the rim. -/
theorem DualPlaces.exists_isStar_piece (P : DualPlaces M) (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) {h : ℂ → S} {Q : Set ℂ}
    (hQ : IsPiece Q) {f : F} {L : ℂ →ᵃ[ℝ] ℂ} (hLi : Function.Injective L)
    (hL : ∀ w ∈ Q, L w ∈ unitSquare ∧ h w = Δ.cell f (L w))
    {m c : ℂ} (hm : m ∈ interior Q) (hzm : P.apex f = L m) (hc : c ∈ frontier Q)
    (hc0 : L c = P.sidePoint base (base.1 f))
    (hmid : ∀ w ∈ Q, ∀ y, M.face y = f → L w = P.sidePoint base y → y = base.1 f) :
    ∃ q : List ℂ, (∀ x ∈ q, x ∈ frontier Q ∧ L x ∈ openUnitSquare) ∧
      (P.dualGraph Δ o X ψ).toGraphData.IsStar h Q (faceNumber M f) m (c :: q) := by
  obtain ⟨l, hwalk⟩ : ∃ l, _root_.StringNet.walk M (base.1 f) = base.1 f :: l :=
    ⟨_, CombinatorialMapB.iterate_eq_cons_tail _ _
      (Function.minimalPeriod_pos_of_mem_periodicPts
        ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (base.1 f)))⟩
  have hmem : ∀ y ∈ base.1 f :: l, M.face y = f := fun y hy =>
    (_root_.StringNet.mem_walk_base_iff M base.2 f y).1 (hwalk ▸ hy)
  have hnd : (base.1 f :: l).Nodup := hwalk ▸ _root_.StringNet.nodup_walk M _
  have hsurj : Function.Surjective L := fun y => by
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective (L.linear_injective_iff.2 hLi) (y - L 0)
    refine ⟨x, ?_⟩
    have h := L.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    rw [h, hx, sub_add_cancel]
  choose p hp using fun y => hsurj (P.sidePoint base y)
  have hpc : p (base.1 f) = c := hLi ((hp _).trans hc0.symm)
  -- the segment to a crossing leaves the piece once
  have hex : ∀ y, M.face y = f → ∃ r ∈ Ioc (0 : ℝ) 1,
      ((1 - r : ℝ) : ℂ) * m + (r : ℂ) * p y ∈ frontier Q ∧
        (y = base.1 f → r = 1) ∧ (y ≠ base.1 f → r < 1) := by
    intro y hy
    by_cases hi : y = base.1 f
    · subst hi
      exact ⟨1, ⟨one_pos, le_rfl⟩, by simpa [hpc] using hc, fun _ => rfl, fun h => absurd rfl h⟩
    · have hpQ : p y ∉ Q := fun hp' => hi (hmid _ hp' y hy (hp y))
      obtain ⟨r, hr, hrf⟩ := exists_exit hQ hm fun hp' => hpQ (interior_subset hp')
      refine ⟨r, hr, hrf, fun h => absurd h hi, fun _ => hr.2.lt_of_ne fun h1 => hpQ ?_⟩
      subst h1
      simpa using hQ.frontier_subset hrf
  choose! r hr hrf hr1 hrlt using hex
  set q : D → ℂ := fun y => ((1 - r y : ℝ) : ℂ) * m + (r y : ℂ) * p y with hq
  have hq0 : q (base.1 f) = c := by simp [hq, hr1 _ (base.2 f) rfl, hpc]
  have hLq : ∀ y, L (q y) = (1 - r y) • P.apex f + r y • P.sidePoint base y := fun y => by
    rw [affineMap_segment_point, hp, ← hzm]
  have hG : (P.dualGraph Δ o X ψ).halfEdges (faceNumber M f) =
      (base.1 f :: l).map (dualHalfEdge o) := by
    show ((_root_.StringNet.walk M (base.1 ((faceNumber M).symm (faceNumber M f)))).map _) = _
    rw [Equiv.symm_apply_apply, hwalk]
  have hvert : ∀ g, (P.dualGraph Δ o X ψ).vertex (faceNumber M g) = Δ.cell g (P.apex g) := fun g =>
      by
    show Δ.cell ((faceNumber M).symm (faceNumber M g))
      (P.apex ((faceNumber M).symm (faceNumber M g))) = _
    rw [Equiv.symm_apply_apply]
  have hskel : ∀ w ∈ Q, L w ∉ openUnitSquare → Δ.cell f (L w) ∈ Δ.skeleton := fun w hw hLw => by
    obtain ⟨x, hx, hxe⟩ := exists_rim_eq
      (show L w ∈ unitSquare \ openUnitSquare from ⟨(hL w hw).1, hLw⟩)
    obtain ⟨i, v, hv, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) hx
    rw [← hxe, Δ.cell_rim f i v (Ico_subset_Icc_self hv)]
    exact .inr (mem_iUnion.2 ⟨_, v, Ico_subset_Icc_self hv, rfl⟩)
  refine ⟨l.map q, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hne : y ≠ base.1 f := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hy)
    have hy' := hmem y (.tail _ hy)
    refine ⟨hrf y hy', ?_⟩
    have h2 := (P.segment_mem (base := base) y ⟨(hr y hy').1.le, (hr y hy').2⟩).2 (hrlt y hy' hne)
    rw [hy'] at h2
    rwa [hLq]
  have hpts : c :: l.map q = (base.1 f :: l).map q := by rw [List.map_cons, hq0]
  refine ⟨hm, fun x hx => ?_,
    by rw [hG, hpts]; exact (List.length_map _).trans (List.length_map _).symm,
    ?_, fun i a x ha hx => ?_, fun v hv => ?_,
    fun e t ht he => ?_⟩
  · rw [hpts] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hrf y (hmem y hy)
  · rw [hvert, (hL m (interior_subset hm)).2, hzm]
  · rw [hpts, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hG] at ha
    erw [List.getElem?_map, hy, Option.map_some, Option.some.injEq] at ha
    subst ha
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    set y := (base.1 f :: l)[i]
    have hyf : M.face y = f := hmem y (List.getElem_mem hi)
    have hr' := hr y hyf
    refine ⟨fun t => r y * t / 2, by simp, fun a _ b _ hab => ?_, by fun_prop, fun t ht => ?_,
      fun t ht => ?_⟩
    · have := mul_lt_mul_of_pos_left hab hr'.1
      simp only
      linarith
    · have := mul_le_one₀ hr'.2 ht.1 ht.2
      exact ⟨by have := mul_nonneg hr'.1.le ht.1; linarith, by linarith⟩
    · have := mul_le_one₀ hr'.2 ht.1 ht.2
      show (P.dualData Δ o X ψ).germ _ _ = _
      rw [P.germ_dualHalfEdge, DualPlaces.crossPath, if_pos (by linarith),
        show 2 * (r y * t / 2) = r y * t by ring, P.halfPath_of_face Δ hyf,
        (hL _ (hQ.segment_subset hm (hrf y hyf) (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩))).2,
        affineMap_segment_point, hLq, ← hzm]
      congr 1
      module
  · obtain ⟨g, rfl⟩ := (faceNumber M).surjective v
    obtain ⟨y, hy, he⟩ := hv
    refine congrArg (faceNumber M) ?_
    by_contra hne
    rw [hvert, (hL y hy).2] at he
    by_cases hLo : L y ∈ openUnitSquare
    · exact Δ.cell_disjoint f g (Ne.symm hne) _ hLo _ (P.apex_mem g) he
    · exact Δ.cell_notMem g _ (P.apex_mem g) (he ▸ hskel y hy hLo)
  · obtain ⟨w, hw, hwe⟩ := he
    obtain ⟨y, s, hs, hys⟩ := P.exists_edge_eq_halfPath Δ o X ψ e ht
    rw [hpts]
    suffices hseg : ∃ y, M.face y = f ∧ w ∈ segment ℝ m (q y) by
      obtain ⟨y', hy', hw'⟩ := hseg
      refine ⟨q y', List.mem_map_of_mem ?_, hwe ▸ mem_image_of_mem h hw'⟩
      exact hwalk ▸ (_root_.StringNet.mem_walk_base_iff M base.2 f y').2 hy'
    have he' : Δ.cell f (L w) = P.halfPath Δ y s := ((hL w hw).2.symm.trans hwe).trans hys
    rcases hs.2.lt_or_eq with hs1 | rfl
    · have hLo : L w ∈ openUnitSquare := by
        by_contra hLo
        exact P.halfPath_notMem Δ y ⟨hs.1, hs1⟩ (he' ▸ hskel w hw hLo)
      have hPo := (P.segment_mem (base := base) y hs).2 hs1
      obtain rfl : f = M.face y := by
        by_contra hne
        exact Δ.cell_disjoint f _ hne _ hLo _ hPo he'
      refine ⟨y, rfl, ?_⟩
      have hwy : w = ((1 - s : ℝ) : ℂ) * m + (s : ℂ) * p y := by
        refine hLi ((Δ.cell_injOn _ hLo hPo he').trans ?_)
        rw [affineMap_segment_point, hp, ← hzm]
      have hr' := hr y rfl
      have hsr : s ≤ r y := by
        by_contra hlt
        rw [not_le] at hlt
        refine (hrf y rfl).2 (hQ.convex.openSegment_interior_closure_subset_interior hm
          (subset_closure hw) ⟨1 - r y / s, r y / s, ?_, ?_, sub_add_cancel 1 _, ?_⟩)
        · exact sub_pos.2 ((div_lt_one (hr'.1.trans hlt)).2 hlt)
        · exact div_pos hr'.1 (hr'.1.trans hlt)
        · have h1 : r y / s * s = r y := div_mul_cancel₀ _ (hr'.1.trans hlt).ne'
          rw [hwy, Complex.real_smul, Complex.real_smul]
          conv_rhs => rw [← h1]
          push_cast
          ring
      refine mem_segment_iff_exists.2 ⟨s / r y, ⟨div_nonneg hs.1 hr'.1.le,
        (div_le_one hr'.1).2 hsr⟩, ?_⟩
      have h1 : (r y : ℂ) ≠ 0 := by exact_mod_cast hr'.1.ne'
      rw [hwy, hq]
      push_cast
      field_simp
      ring
    · rw [P.halfPath_one] at he'
      obtain ⟨i, v, hv, hiv⟩ := eq_side_of_cell_eq_arc Δ (hL w hw).1 (P.time_mem y) he'
      set x := (_root_.StringNet.walk M (base.1 f)).get i with hx
      have hxf : M.face x = f := face_side f i
      have hvx : v = P.time x := by
        rcases hiv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, P.time_flip]
      have hsx : P.sidePoint base x = L w := by
        have key : ∀ (g : F) (hg : M.face x = g)
            (j : Fin (_root_.StringNet.walk M (base.1 g)).length),
            (_root_.StringNet.walk M (base.1 g)).get j = x → P.sidePoint base x =
              rim ((j + P.time x) / (_root_.StringNet.walk M (base.1 g)).length) := by
          rintro g rfl j hj
          rw [DualPlaces.sidePoint, side_injective _ ((get_sideIndex x).trans hj.symm)]
        rw [key f hxf i rfl, hv, hvx]
      refine ⟨x, hxf, ?_⟩
      have hx0 := hmid w hw x hxf hsx.symm
      rw [hx0, hq0, show w = c from hLi (hsx.symm.trans ((congrArg _ hx0).trans hc0.symm))]
      exact right_mem_segment ℝ m _

end BordismPresentation.StringNets
