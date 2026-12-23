/-
The surface made by the truncation triangles at one vertex of a gluing, and its Euler
characteristic.
-/
import Canon.Bridge.Proofs.TuraevViro.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.EulerCharacteristic

/-!
# The surface at an ideal vertex

For a vertex class `c` of a gluing of tetrahedra, the points with coordinate `2 / 3` at a corner
of class `c` form a connected closed surface, triangulated by the cusp triangles.  The points at
which a set of two, three or four vertices is on top cover it; each of these regions shrinks onto
its classes of flags, so the Euler characteristic is the number of edge ends at `c` less half the
number of corners in `c`.

## Main results

* `Canon.TetrahedralGluing.hasEulerChar_cuspSurface`
* `Canon.TetrahedralGluing.cuspSurface_eq_connectedComponentIn`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.TetrahedralGluing

variable (G : TetrahedralGluing) (c : G.Vertex)

/-- The point has coordinate `2 / 3` at a corner of class `c`. -/
def OnCusp (p : G.TruncatedPieces) : Prop :=
  ∃ a, G.vertex p.1.1 a = c ∧ (p.1.2 : Fin 4 → ℝ) a = 2 / 3

variable {G c}

/-- Only one coordinate of a point is `2 / 3`. -/
theorem eq_of_eq_two_thirds (p : G.TruncatedPieces) {a b : Fin 4}
    (ha : (p.1.2 : Fin 4 → ℝ) a = 2 / 3) (hb : (p.1.2 : Fin 4 → ℝ) b = 2 / 3) : a = b := by
  by_contra hne
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
    fun i _ _ ↦ p.1.2.2.1 i
  rw [Finset.sum_pair hne, p.1.2.2.2] at this
  change (p.1.2 : Fin 4 → ℝ) a + (p.1.2 : Fin 4 → ℝ) b ≤ 1 at this
  linarith

/-- The other coordinates of such a point are at most `1 / 3`. -/
theorem le_third (p : G.TruncatedPieces) {a b : Fin 4} (ha : (p.1.2 : Fin 4 → ℝ) a = 2 / 3)
    (hne : b ≠ a) : (p.1.2 : Fin 4 → ℝ) b ≤ 1 / 3 := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
    fun i _ _ ↦ p.1.2.2.1 i
  rw [Finset.sum_pair hne.symm, p.1.2.2.2] at this
  change (p.1.2 : Fin 4 → ℝ) a + (p.1.2 : Fin 4 → ℝ) b ≤ 1 at this
  linarith

/-- A set on top contains the corner. -/
theorem IsTopSet.corner_mem {A : Finset (Fin 4)} (p : G.TruncatedPieces) {a : Fin 4}
    (ha : (p.1.2 : Fin 4 → ℝ) a = 2 / 3) (hA : IsTopSet A p.1.2) (hne : A.Nonempty) : a ∈ A := by
  by_contra h
  obtain ⟨b, hb⟩ := hne
  have := hA.1 b hb a h
  have := le_third p ha (show b ≠ a from fun e ↦ h (e ▸ hb))
  linarith

/-- Gluing carries the corner along. -/
theorem vertex_glue {p : G.TruncatedPieces} {a i : Fin 4} (hi : (p.1.2 : Fin 4 → ℝ) i = 0)
    (ha : (p.1.2 : Fin 4 → ℝ) a = 2 / 3) :
    G.vertex (G.partner (p.1.1, i)).1 (G.vertexMap (p.1.1, i) a) = G.vertex p.1.1 a :=
  (Quot.sound ⟨i, fun h ↦ by
    change i = a at h
    rw [← h, hi] at ha
    norm_num at ha, rfl⟩).symm

/-- Gluing keeps the cusp. -/
theorem onCusp_iff_of_pointRel {p q : G.TruncatedPieces} (h : G.PointRel p q) :
    G.OnCusp c p ↔ G.OnCusp c q := by
  suffices ∀ {p q : G.TruncatedPieces}, G.OnCusp c p → G.PointRel p q → G.OnCusp c q from
    ⟨(this · h), (this · (G.pointRel_symm h))⟩
  rintro p q ⟨a, hc, ha⟩ ⟨i, hi, hq, hv⟩
  exact ⟨_, by rw [hq, vertex_glue hi ha, hc], (hv a).trans ha⟩

variable (G c)

/-- The surface at the vertex `c`. -/
def cuspSurface : Set G.GluedSpace :=
  Quot.lift (G.OnCusp c) fun _ _ h ↦ propext (onCusp_iff_of_pointRel h)

/-- The points of the tetrahedra on the surface at `c`. -/
abbrev CuspPiece : Type := {p : G.TruncatedPieces // G.OnCusp c p}

/-- The glued point. -/
def cuspMap (p : G.CuspPiece c) : G.cuspSurface c := ⟨Quot.mk _ p.1, p.2⟩

/-- The points on the cusp form a closed set. -/
theorem isClosed_setOf_onCusp : IsClosed {p : G.TruncatedPieces | G.OnCusp c p} := by
  classical
  have : {p : G.TruncatedPieces | G.OnCusp c p} = ⋃ z : G.Tetrahedron × Fin 4,
      if G.vertex z.1 z.2 = c then {p | p.1.1 = z.1} ∩ {p | (p.1.2 : Fin 4 → ℝ) z.2 = 2 / 3}
      else ∅ := by
    ext p
    simp only [OnCusp, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨a, h, ha⟩
      exact ⟨(p.1.1, a), by rw [if_pos h]; exact ⟨rfl, ha⟩⟩
    · rintro ⟨z, hz⟩
      split_ifs at hz with h
      · obtain ⟨ht, ha⟩ := hz
        change p.1.1 = z.1 at ht
        exact ⟨z.2, by rw [ht, h], ha⟩
      · exact hz.elim
  rw [this]
  refine isClosed_iUnion_of_finite fun z ↦ ?_
  split_ifs
  · refine IsClosed.inter ?_ (isClosed_eq ((continuous_apply _).comp (continuous_coords G))
      continuous_const)
    exact (isClosed_sigma_iff.2 fun t ↦ by
      by_cases h : t = z.1 <;> simp [h, preimage] :
      IsClosed {p : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4) | p.1 = z.1}).preimage
        continuous_subtype_val
  · exact isClosed_empty

/-- The surface is a closed set. -/
theorem isClosed_cuspSurface : IsClosed (G.cuspSurface c) :=
  isQuotientMap_quot_mk.isClosed_preimage.1 (G.isClosed_setOf_onCusp c)

/-- The surface is glued from the points on the cusp. -/
theorem isQuotientMap_cuspMap [T2Space G.GluedSpace] : IsQuotientMap (G.cuspMap c) := by
  have := G.compactSpace_truncatedPieces
  have : CompactSpace (G.CuspPiece c) :=
    isCompact_iff_compactSpace.1 (G.isClosed_setOf_onCusp c).isCompact
  have hc : Continuous (G.cuspMap c) :=
    (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  refine hc.isClosedMap.isQuotientMap hc fun y ↦ ?_
  obtain ⟨p, hp⟩ := Quot.exists_rep y.1
  exact ⟨⟨p, (Eq.mp (congrArg (· ∈ G.cuspSurface c) hp.symm) y.2 : G.OnCusp c p)⟩, Subtype.ext hp⟩

/-- A corner in `c` with nested sets containing it, one of each size in `ks`. -/
abbrev CuspFlag (ks : Finset ℕ) : Type :=
  {z : G.Tetrahedron × Fin 4 × TopFlag ks //
    G.vertex z.1 z.2.1 = c ∧ ∀ k, z.2.1 ∈ (z.2.2.1 k).1}

/-- Flags at `c` that are glued. -/
def CuspFlagRel (ks : Finset ℕ) (x y : G.CuspFlag c ks) : Prop :=
  ∃ i, (∀ k, i ∉ (x.1.2.2.1 k).1) ∧
    y.1 = ((G.partner (x.1.1, i)).1, G.vertexMap (x.1.1, i) x.1.2.1,
      x.1.2.2.map (G.vertexMap (x.1.1, i)))

/-- The flags at `c` up to gluing. -/
abbrev CuspFlagClass (ks : Finset ℕ) : Type := Quot (G.CuspFlagRel c ks)

/-- A point on the cusp with a set of every size in `ks` on top. -/
def InCuspRegion (ks : Finset ℕ) (p : G.TruncatedPieces) : Prop :=
  G.OnCusp c p ∧ ∀ k ∈ ks, ∃ A : Finset (Fin 4), A.card = k ∧ IsTopSet A p.1.2

variable {G c}

/-- Gluing keeps the regions. -/
theorem inCuspRegion_iff_of_pointRel {ks : Finset ℕ} {p q : G.TruncatedPieces}
    (h : G.PointRel p q) : G.InCuspRegion c ks p ↔ G.InCuspRegion c ks q := by
  suffices ∀ {p q : G.TruncatedPieces}, G.InCuspRegion c ks p → G.PointRel p q →
      G.InCuspRegion c ks q from ⟨(this · h), (this · (G.pointRel_symm h))⟩
  rintro p q ⟨hp, hk⟩ hpq
  refine ⟨(onCusp_iff_of_pointRel hpq).1 hp, fun k hk' ↦ ?_⟩
  obtain ⟨A, hA, hAt⟩ := hk k hk'
  obtain ⟨i, -, -, hv⟩ := hpq
  exact ⟨_, (Finset.card_map _).trans hA, hAt.map hv⟩

variable (G c) in
/-- A region of the surface. -/
def cuspRegion (ks : Finset ℕ) : Set (G.cuspSurface c) :=
  Subtype.val ⁻¹'
    Quot.lift (G.InCuspRegion c ks) fun _ _ h ↦ propext (inCuspRegion_iff_of_pointRel h)

/-- Regions meet in the region of all the sizes. -/
theorem cuspRegion_inter (ks ls : Finset ℕ) :
    G.cuspRegion c ks ∩ G.cuspRegion c ls = G.cuspRegion c (ks ∪ ls) := by
  ext ⟨y, hy⟩
  induction y using Quot.ind with
  | _ p =>
    show G.InCuspRegion c ks p ∧ G.InCuspRegion c ls p ↔ G.InCuspRegion c (ks ∪ ls) p
    simp only [InCuspRegion, Finset.mem_union]
    grind

/-- Regions are open in the surface. -/
theorem isOpen_cuspRegion [T2Space G.GluedSpace] (ks : Finset ℕ) :
    IsOpen (G.cuspRegion c ks) := by
  refine (G.isQuotientMap_cuspMap c).isOpen_preimage.1 ?_
  have hcont : Continuous fun p : G.CuspPiece c ↦ (p.1.1.2 : Fin 4 → ℝ) :=
    (continuous_coords G).comp continuous_subtype_val
  have : G.cuspMap c ⁻¹' G.cuspRegion c ks = ⋂ k : ks, ⋃ A : {A : Finset (Fin 4) // A.card = k},
      {p : G.CuspPiece c | IsTopSet A.1 p.1.1.2} := by
    ext p
    show G.InCuspRegion c ks p.1 ↔ _
    simp only [InCuspRegion, p.2, true_and, mem_iInter, mem_iUnion, mem_ofPred_eq, Subtype.exists,
      exists_prop, Subtype.forall]
  rw [this]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_iUnion fun A ↦
    (isOpen_isTopSet A.1).preimage hcont

variable {ks : Finset ℕ}

/-- The corner at which a point is on the cusp. -/
def InCuspRegion.corner {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p) : Fin 4 :=
  h.1.choose

theorem InCuspRegion.vertex_corner {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p) :
    G.vertex p.1.1 h.corner = c :=
  h.1.choose_spec.1

theorem InCuspRegion.coord_corner {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p) :
    (p.1.2 : Fin 4 → ℝ) h.corner = 2 / 3 :=
  h.1.choose_spec.2

/-- The top sets at a point, as a flag. -/
def InCuspRegion.topFlag {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p) : TopFlag ks :=
  ⟨fun k ↦ ⟨(h.2 k k.2).choose, (h.2 k k.2).choose_spec.1⟩, fun k l hkl ↦
    (h.2 k k.2).choose_spec.2.subset (h.2 l l.2).choose_spec.2
      (by rw [(h.2 k k.2).choose_spec.1, (h.2 l l.2).choose_spec.1]; exact hkl)⟩

theorem InCuspRegion.isTopSet_topFlag {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p)
    (k : ks) : IsTopSet (h.topFlag.1 k).1 p.1.2 :=
  (h.2 k k.2).choose_spec.2

section Slide

variable [Nonempty ks] (hks : ∀ k ∈ ks, 2 ≤ k)
include hks

/-- The flag of a point of a region. -/
def InCuspRegion.flag {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p) : G.CuspFlag c ks :=
  ⟨(p.1.1, h.corner, h.topFlag), h.vertex_corner, fun k ↦
    IsTopSet.corner_mem p h.coord_corner (h.isTopSet_topFlag k) (Finset.card_pos.1 (by
      rw [(h.topFlag.1 k).2]
      exact (hks k k.2).trans_lt' two_pos))⟩

omit [Nonempty ks] in
/-- The flags of glued points are glued. -/
theorem InCuspRegion.exists_flag_eq {p q : G.TruncatedPieces} (hp : G.InCuspRegion c ks p)
    (hq : G.InCuspRegion c ks q) (h : G.PointRel p q) :
    ∃ i, (∀ k, i ∉ ((hp.flag hks).1.2.2.1 k).1) ∧ (p.1.2 : Fin 4 → ℝ) i = 0 ∧
      (hq.flag hks).1 = ((G.partner (p.1.1, i)).1, G.vertexMap (p.1.1, i) hp.corner,
        hp.topFlag.map (G.vertexMap (p.1.1, i))) ∧
      ∀ v, (q.1.2 : Fin 4 → ℝ) (G.vertexMap (p.1.1, i) v) = (p.1.2 : Fin 4 → ℝ) v := by
  obtain ⟨i, hi, hq', hv⟩ := h
  exact ⟨i, fun k ↦ (hp.isTopSet_topFlag k).notMem hi, hi, Prod.ext hq' (Prod.ext
    (eq_of_eq_two_thirds q hq.coord_corner ((hv hp.corner).trans hp.coord_corner))
    (TopFlag.eq_of_isTopSet hq.isTopSet_topFlag fun k ↦ (hp.isTopSet_topFlag k).map hv)), hv⟩

omit hks [Nonempty ks] in
/-- The centre of a flag: `2 / 3` at the corner, and the rest in proportion to the number of sets
containing a vertex. -/
def cuspCentre (z : G.CuspFlag c ks) (v : Fin 4) : ℝ :=
  if v = z.1.2.1 then 2 / 3 else
    (Finset.univ.filter fun k : ks ↦ v ∈ (z.1.2.2.1 k).1).card / (3 * ∑ k : ks, ((k : ℝ) - 1))

/-- The divisor is positive. -/
theorem sum_sub_one_pos : (0 : ℝ) < ∑ k : ks, ((k : ℝ) - 1) :=
  Finset.sum_pos (fun k _ ↦ by
    have : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hks k k.2
    linarith) Finset.univ_nonempty

/-- Coordinates away from the corner are between `0` and `1 / 3`. -/
theorem cuspCentre_le (z : G.CuspFlag c ks) {v : Fin 4} (hv : v ≠ z.1.2.1) :
    cuspCentre z v ≤ 1 / 3 := by
  rw [cuspCentre, if_neg hv, div_le_div_iff₀ (by linarith [sum_sub_one_pos hks]) three_pos]
  have : ((Finset.univ.filter fun k : ks ↦ v ∈ (z.1.2.2.1 k).1).card : ℝ) ≤
      ∑ k : ks, ((k : ℝ) - 1) := by
    calc ((Finset.univ.filter fun k : ks ↦ v ∈ (z.1.2.2.1 k).1).card : ℝ)
        ≤ (Finset.univ : Finset ks).card := Nat.cast_le.2 (Finset.card_filter_le _ _)
      _ = ∑ _k : ks, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
          have : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hks k k.2
          linarith
  linarith

/-- The centre is at most `2 / 3` everywhere. -/
theorem cuspCentre_le_two_thirds (z : G.CuspFlag c ks) (v : Fin 4) :
    cuspCentre z v ≤ 2 / 3 := by
  by_cases hv : v = z.1.2.1
  · exact le_of_eq (if_pos hv)
  · linarith [cuspCentre_le hks z hv]

/-- The centre is a point of the tetrahedron. -/
theorem cuspCentre_mem (z : G.CuspFlag c ks) : cuspCentre z ∈ stdSimplex ℝ (Fin 4) := by
  have hD := sum_sub_one_pos hks
  refine ⟨fun v ↦ ?_, ?_⟩
  · unfold cuspCentre
    split_ifs
    · norm_num
    · positivity
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z.1.2.1)]
    have hrest : ∀ v ∈ Finset.univ.erase z.1.2.1, cuspCentre z v =
        ((Finset.univ.filter fun k : ks ↦ v ∈ (z.1.2.2.1 k).1).card : ℝ) /
          (3 * ∑ k : ks, ((k : ℝ) - 1)) := fun v hv ↦ if_neg (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_congr rfl hrest, ← Finset.sum_div,
      show cuspCentre z z.1.2.1 = 2 / 3 from if_pos rfl]
    have hcount : ∑ v ∈ Finset.univ.erase z.1.2.1,
        ((Finset.univ.filter fun k : ks ↦ v ∈ (z.1.2.2.1 k).1).card : ℝ) =
        ∑ k : ks, ((k : ℝ) - 1) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Nat.cast_sum, ← Finset.card_filter,
        show (Finset.univ.erase z.1.2.1).filter (· ∈ (z.1.2.2.1 k).1) =
          (z.1.2.2.1 k).1.erase z.1.2.1 by ext; simp [and_comm],
        Finset.card_erase_of_mem (z.2.2 k), (z.1.2.2.1 k).2,
        Nat.cast_sub (by have := hks k k.2; omega)]
      simp
    rw [hcount, mul_comm, div_mul_cancel_left₀ hD.ne']
    norm_num

/-- The sets of a flag are on top at its centre. -/
theorem isTopSet_cuspCentre (z : G.CuspFlag c ks) (k : ks) :
    IsTopSet (z.1.2.2.1 k).1 (cuspCentre z) := by
  have hD : (0 : ℝ) < 3 * ∑ k : ks, ((k : ℝ) - 1) := by linarith [sum_sub_one_pos hks]
  refine ⟨fun u hu w hw ↦ ?_, fun u hu ↦ ?_⟩
  · have hwa : w ≠ z.1.2.1 := fun e ↦ hw (e ▸ z.2.2 k)
    by_cases hua : u = z.1.2.1
    · have h1 : cuspCentre z u = 2 / 3 := if_pos hua
      linarith [cuspCentre_le hks z hwa]
    · rw [cuspCentre, cuspCentre, if_neg hua, if_neg hwa]
      refine div_lt_div_of_pos_right (Nat.cast_lt.2 (Finset.card_lt_card ?_)) hD
      refine (Finset.ssubset_iff_of_subset fun l hl ↦ ?_).2 ⟨k, by simpa, by simpa⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rcases le_total (k : ℕ) l with h | h
      · exact z.1.2.2.2 k l h hu
      · exact (hw (z.1.2.2.2 l k h hl)).elim
  · unfold cuspCentre
    split_ifs
    · norm_num
    · exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, by simpa⟩)) hD

omit hks [Nonempty ks] in
/-- The centre moves along with the flag. -/
theorem cuspCentre_map {x y : G.CuspFlag c ks} (e : Equiv.Perm (Fin 4))
    (h1 : y.1.2.1 = e x.1.2.1) (h2 : y.1.2.2 = x.1.2.2.map e) (v : Fin 4) :
    cuspCentre y (e v) = cuspCentre x v := by
  simp [cuspCentre, h1, h2, TopFlag.map]

/-- The centre of a flag as a point. -/
def centrePiece (z : G.CuspFlag c ks) : G.TruncatedPieces :=
  ⟨⟨z.1.1, cuspCentre z, cuspCentre_mem hks z⟩, fun v _ ↦ cuspCentre_le_two_thirds hks z v⟩

theorem inCuspRegion_centrePiece (z : G.CuspFlag c ks) :
    G.InCuspRegion c ks (centrePiece hks z) :=
  ⟨⟨z.1.2.1, z.2.1, if_pos rfl⟩,
    fun k hk ↦ ⟨_, (z.1.2.2.1 ⟨k, hk⟩).2, isTopSet_cuspCentre hks z ⟨k, hk⟩⟩⟩

/-- A point moved towards the centre of its flag. -/
def cuspSlide {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p) (s : I) : G.TruncatedPieces :=
  ⟨⟨p.1.1, AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) (cuspCentre (h.flag hks)) (s : ℝ),
    (convex_stdSimplex ℝ (Fin 4)).lineMap_mem p.1.2.2 (cuspCentre_mem hks _) s.2⟩, fun v hv ↦ by
      show AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) (cuspCentre (h.flag hks)) (s : ℝ) v ≤ 2 / 3
      rw [AffineMap.lineMap_apply_module]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [p.2 v hv, cuspCentre_le_two_thirds hks (h.flag hks) v, s.2.1, s.2.2]⟩

theorem inCuspRegion_cuspSlide {p : G.TruncatedPieces} (h : G.InCuspRegion c ks p) (s : I) :
    G.InCuspRegion c ks (cuspSlide hks h s) := by
  refine ⟨⟨h.corner, h.vertex_corner, ?_⟩, fun k hk ↦ ⟨_, (h.topFlag.1 ⟨k, hk⟩).2,
    (h.isTopSet_topFlag ⟨k, hk⟩).lineMap (isTopSet_cuspCentre hks (h.flag hks) ⟨k, hk⟩) s⟩⟩
  show AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) (cuspCentre (h.flag hks)) (s : ℝ) h.corner = _
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.coord_corner,
    show cuspCentre (h.flag hks) h.corner = 2 / 3 from if_pos rfl]
  ring

open Classical in
/-- The glued point to which a point slides; points off the region stay. -/
def cuspSlidePiece (c : G.Vertex) (s : I) (p : G.TruncatedPieces) : G.GluedSpace :=
  if h : G.InCuspRegion c ks p then Quot.mk _ (cuspSlide hks h s) else Quot.mk _ p

theorem cuspSlidePiece_eq (s : I) {p q : G.TruncatedPieces} (h : G.PointRel p q) :
    cuspSlidePiece hks c s p = cuspSlidePiece hks c s q := by
  by_cases hp : G.InCuspRegion c ks p
  · have hq := (inCuspRegion_iff_of_pointRel h).1 hp
    obtain ⟨i, hi, hpi, hfl, hv⟩ := hp.exists_flag_eq hks hq h
    refine (dif_pos hp).trans (Eq.trans ?_ (dif_pos hq).symm)
    refine Quot.sound ⟨i, ?_, congrArg Prod.fst hfl, fun v ↦ ?_⟩
    · show AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) (cuspCentre (hp.flag hks)) (s : ℝ) i = 0
      have hne : i ≠ (hp.flag hks).1.2.1 := fun e ↦ by
        have := hp.coord_corner
        rw [show hp.corner = i from e.symm, hpi] at this
        norm_num at this
      simp [AffineMap.lineMap_apply_module, hpi, cuspCentre, hi, hne]
    · show AffineMap.lineMap (q.1.2 : Fin 4 → ℝ) (cuspCentre (hq.flag hks)) (s : ℝ)
          (G.vertexMap (p.1.1, i) v) =
        AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) (cuspCentre (hp.flag hks)) (s : ℝ) v
      simp [AffineMap.lineMap_apply_module, hv, cuspCentre_map (x := hp.flag hks)
        (y := hq.flag hks) (G.vertexMap (p.1.1, i)) (congrArg (·.2.1) hfl) (congrArg (·.2.2) hfl)]
  · refine (dif_neg hp).trans (Eq.trans ?_
      (dif_neg fun hq ↦ hp ((inCuspRegion_iff_of_pointRel h).2 hq)).symm)
    exact Quot.sound h

omit [Nonempty ks] in
/-- The flag of a point is constant nearby. -/
theorem eventually_cuspFlag_eq (p : {p : G.TruncatedPieces // G.InCuspRegion c ks p}) :
    ∀ᶠ q : {q : G.TruncatedPieces // G.InCuspRegion c ks q} in 𝓝 p,
      q.2.flag hks = p.2.flag hks := by
  have hcont : Continuous fun q : {q : G.TruncatedPieces // G.InCuspRegion c ks q} ↦
      (q.1.1.2 : Fin 4 → ℝ) := (continuous_coords G).comp continuous_subtype_val
  have hfst : ∀ᶠ q : {q : G.TruncatedPieces // G.InCuspRegion c ks q} in 𝓝 p,
      q.1.1.1 = p.1.1.1 :=
    (((isOpen_sigma_fst_preimage {p.1.1.1}).preimage continuous_subtype_val).preimage
      continuous_subtype_val).mem_nhds rfl
  have hcorner : ∀ᶠ q : {q : G.TruncatedPieces // G.InCuspRegion c ks q} in 𝓝 p,
      1 / 3 < (q.1.1.2 : Fin 4 → ℝ) p.2.corner :=
    (isOpen_lt continuous_const ((continuous_apply _).comp hcont)).mem_nhds
      (show (1 / 3 : ℝ) < (p.1.1.2 : Fin 4 → ℝ) p.2.corner by
        rw [p.2.coord_corner]; norm_num)
  filter_upwards [hfst, hcorner, Filter.eventually_all.2 fun k : ks ↦
    ((isOpen_isTopSet _).preimage hcont).mem_nhds (p.2.isTopSet_topFlag k)] with q h1 h2 h3
  refine Subtype.ext (Prod.ext h1 (Prod.ext ?_ (TopFlag.eq_of_isTopSet q.2.isTopSet_topFlag h3)))
  show q.2.corner = p.2.corner
  by_contra hne
  linarith [le_third q.1 q.2.coord_corner (Ne.symm hne)]

/-- A region shrinks onto its classes of flags. -/
theorem hasEulerChar_cuspRegion [T2Space G.GluedSpace] :
    HasEulerChar ↥(G.cuspRegion c ks) (Nat.card (G.CuspFlagClass c ks)) := by
  classical
  let _ : TopologicalSpace (G.CuspFlagClass c ks) := ⊥
  have : DiscreteTopology (G.CuspFlagClass c ks) := ⟨rfl⟩
  let O := G.cuspRegion c ks
  let P := G.cuspMap c ⁻¹' O
  let q' : P → O := O.restrictPreimage (G.cuspMap c)
  have hq' : IsQuotientMap q' :=
    (G.isQuotientMap_cuspMap c).restrictPreimage_isOpen (isOpen_cuspRegion ks)
  have hP : ∀ p : P, G.InCuspRegion c ks p.1.1 := fun p ↦ p.2
  -- the class of flags of a point
  let clsPiece : G.TruncatedPieces → Option (G.CuspFlagClass c ks) := fun p ↦
    if h : G.InCuspRegion c ks p then some (Quot.mk _ (h.flag hks)) else none
  have hrel : ∀ a b, G.PointRel a b → clsPiece a = clsPiece b := fun a b h ↦ by
    by_cases ha : G.InCuspRegion c ks a
    · have hb := (inCuspRegion_iff_of_pointRel h).1 ha
      obtain ⟨i, hi, -, hfl, -⟩ := ha.exists_flag_eq hks hb h
      simp only [clsPiece, dif_pos ha, dif_pos hb, Option.some.injEq]
      exact Quot.sound ⟨i, hi, hfl⟩
    · simp only [clsPiece, dif_neg ha,
        dif_neg fun hb ↦ ha ((inCuspRegion_iff_of_pointRel h).2 hb)]
  let cls : G.GluedSpace → Option (G.CuspFlagClass c ks) := Quot.lift clsPiece hrel
  have hcls : ∀ p : P, cls (q' p).1.1 = some (Quot.mk _ ((hP p).flag hks)) := fun p ↦
    dif_pos (hP p)
  have hsome : ∀ y : O, (cls y.1.1).isSome := fun y ↦ by
    obtain ⟨p, rfl⟩ := hq'.surjective y
    rw [hcls]; rfl
  let toClass : O → G.CuspFlagClass c ks := fun y ↦ (cls y.1.1).get (hsome y)
  have htoClass : ∀ p : P, toClass (q' p) = Quot.mk _ ((hP p).flag hks) := fun p ↦
    Option.get_of_eq_some _ (hcls p)
  -- the centres
  let fromClass : G.CuspFlagClass c ks → O :=
    Quot.lift (fun z ↦ q' ⟨⟨centrePiece hks z, (inCuspRegion_centrePiece hks z).1⟩,
      inCuspRegion_centrePiece hks z⟩) fun a b ⟨i, hi, hb⟩ ↦ by
      refine Subtype.ext (Subtype.ext (Quot.sound ⟨i, ?_, congrArg Prod.fst hb,
        fun v ↦ cuspCentre_map _ (congrArg (·.2.1) hb) (congrArg (·.2.2) hb) v⟩))
      show cuspCentre a i = 0
      obtain ⟨k⟩ := ‹Nonempty ks›
      have hne : i ≠ a.1.2.1 := fun e ↦ hi k (e ▸ a.2.2 k)
      simp [cuspCentre, hi, hne]
  -- the slide
  let slid : I → G.GluedSpace → G.GluedSpace := fun s ↦
    Quot.lift (cuspSlidePiece hks c s) fun _ _ ↦ cuspSlidePiece_eq hks s
  let slideP : I → P → P := fun s p ↦
    ⟨⟨cuspSlide hks (hP p) s, (inCuspRegion_cuspSlide hks (hP p) s).1⟩,
      inCuspRegion_cuspSlide hks (hP p) s⟩
  have hslid : ∀ s (p : P), slid s (q' p).1.1 = (q' (slideP s p)).1.1 :=
    fun s p ↦ dif_pos (hP p)
  have hmem : ∀ s (y : O), ∃ h : slid s y.1.1 ∈ G.cuspSurface c, ⟨_, h⟩ ∈ O := fun s y ↦ by
    obtain ⟨p, rfl⟩ := hq'.surjective y
    rw [hslid]
    exact ⟨_, (q' (slideP s p)).2⟩
  let slidO : I → O → O := fun s y ↦ ⟨⟨_, (hmem s y).1⟩, (hmem s y).2⟩
  have hev : ∀ p : P, ∀ᶠ p' : P in 𝓝 p, (hP p').flag hks = (hP p).flag hks := fun p ↦ by
    have hf : Continuous fun p' : P ↦
        (⟨p'.1.1, hP p'⟩ : {q : G.TruncatedPieces // G.InCuspRegion c ks q}) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (hf.tendsto p).eventually (eventually_cuspFlag_eq hks ⟨p.1.1, hP p⟩)
  have hc1 : Continuous toClass := hq'.continuous_iff.2 <| continuous_iff_continuousAt.2 fun p ↦
    continuousAt_const.congr (f := fun _ ↦ toClass (q' p)) <| by
      filter_upwards [hev p] with p' hp'
      show toClass (q' p) = toClass (q' p')
      rw [htoClass, htoClass, hp']
  have hc2 : Continuous fun x : I × O ↦ slidO x.1 x.2 := by
    refine hq'.continuous_lift_prod_right ?_
    refine (continuous_iff_continuousAt.2 fun x ↦ ?_ :
      Continuous fun x : I × P ↦ slidO x.1 (q' x.2))
    rw [IsInducing.subtypeVal.continuousAt_iff, IsInducing.subtypeVal.continuousAt_iff]
    show ContinuousAt (fun y : I × P ↦ slid y.1 (q' y.2).1.1) x
    obtain ⟨s, p⟩ := x
    have hevU : ∀ᶠ y : I × P in 𝓝 (s, p), (hP y.2).flag hks = (hP p).flag hks :=
      (continuous_snd.tendsto (s, p)).eventually (hev p)
    -- near the point the slide is affine in one tetrahedron
    let U : Set (I × P) := {y | (hP y.2).flag hks = (hP p).flag hks}
    let w : U → Fin 4 → ℝ := fun y ↦
      AffineMap.lineMap (y.1.2.1.1.1.2 : Fin 4 → ℝ) (cuspCentre ((hP p).flag hks)) (y.1.1 : ℝ)
    have hw : Continuous w := by
      simp only [w, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val))).smul ((continuous_coords G).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))).add
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul
          continuous_const)
    let z : U → G.TruncatedPieces := fun y ↦ cuspSlide hks (hP y.1.2) y.1.1
    have hwz : ∀ y : U, ((z y).1.2 : Fin 4 → ℝ) = w y := fun y ↦ by
      show AffineMap.lineMap (y.1.2.1.1.1.2 : Fin 4 → ℝ) (cuspCentre ((hP y.1.2).flag hks))
        (y.1.1 : ℝ) = w y
      rw [show (hP y.1.2).flag hks = (hP p).flag hks from y.2]
    have hz : Continuous z := by
      refine IsInducing.subtypeVal.continuous_iff.2 ?_
      have : Subtype.val ∘ z = fun y ↦ Sigma.mk p.1.1.1.1 ((z y).1.2) := funext fun y ↦
        Sigma.ext (congrArg (fun f : G.CuspFlag c ks ↦ f.1.1) y.2) HEq.rfl
      refine (congrArg Continuous this).mpr ?_
      exact continuous_sigmaMk.comp (IsInducing.subtypeVal.continuous_iff.2
        ((congrArg Continuous (funext hwz)).mpr hw))
    have hGU : ContinuousOn (fun y : I × P ↦ slid y.1 (q' y.2).1.1) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_quot_mk.comp hz).congr fun y ↦ (hslid y.1.1 y.1.2).symm
    exact hGU.continuousAt hevU
  let H : C(I × O, O) := ⟨fun x ↦ slidO x.1 x.2, hc2⟩
  refine (((hasEulerChar_of_contractible (X := Unit)).prod_finite
    (G.CuspFlagClass c ks)).of_homeomorph
    (Homeomorph.uniqueProd Unit _)).of_homotopyEquiv (ContinuousMap.HomotopyEquiv.symm
    { toFun := ⟨toClass, hc1⟩
      invFun := ⟨fromClass, continuous_of_discreteTopology⟩
      left_inv := ⟨{
        toFun := fun x ↦ H (unitInterval.symm x.1, x.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun y ↦ ?_
        map_one_left := fun y ↦ ?_ }⟩
      right_inv := ?_ }) |> (by simpa using ·)
  · obtain ⟨p, rfl⟩ := hq'.surjective y
    refine Subtype.ext (Subtype.ext ?_)
    show slid (unitInterval.symm 0) (q' p).1.1 = (fromClass (toClass (q' p))).1.1
    rw [hslid, htoClass, unitInterval.symm_zero]
    exact congrArg (Quot.mk _) (Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (AffineMap.lineMap_apply_one _ _)))))
  · obtain ⟨p, rfl⟩ := hq'.surjective y
    refine Subtype.ext (Subtype.ext ?_)
    show slid (unitInterval.symm 1) (q' p).1.1 = (q' p).1.1
    rw [hslid, unitInterval.symm_one]
    exact congrArg (Quot.mk _) (Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (AffineMap.lineMap_apply_zero _ _)))))
  · refine ⟨ContinuousMap.Homotopy.cast (.refl _) rfl (ContinuousMap.ext fun x ↦ ?_)⟩
    induction x using Quot.ind with
    | _ a =>
      have ha := inCuspRegion_centrePiece hks a
      show toClass (q' ⟨⟨centrePiece hks a, ha.1⟩, ha⟩) = Quot.mk _ a
      rw [htoClass]
      refine congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)))
      · exact eq_of_eq_two_thirds (centrePiece hks a) ha.coord_corner (if_pos rfl)
      · exact TopFlag.eq_of_isTopSet ha.isTopSet_topFlag fun k ↦ isTopSet_cuspCentre hks a k

end Slide

/-- The number of flags of a shape at one corner gives the number at `c`. -/
theorem card_cuspFlag (ks : Finset ℕ) (n : ℕ)
    (hn : ∀ a : Fin 4, Nat.card {F : TopFlag ks // ∀ k, a ∈ (F.1 k).1} = n) :
    Nat.card (G.CuspFlag c ks) =
      Nat.card {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = c} * n := by
  classical
  let e : G.CuspFlag c ks ≃ Σ x : {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = c},
      {F : TopFlag ks // ∀ k, x.1.2 ∈ (F.1 k).1} :=
    { toFun := fun z ↦ ⟨⟨(z.1.1, z.1.2.1), z.2.1⟩, ⟨z.1.2.2, z.2.2⟩⟩
      invFun := fun z ↦ ⟨(z.1.1.1, z.1.1.2, z.2.1), z.1.2, z.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Fintype {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = c} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun x _ ↦ hn x.1.2, Finset.sum_const,
    Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]

/-- Flags with all four vertices in a set are not glued. -/
theorem card_cuspFlagClass_of_four_mem {ks : Finset ℕ} (h4 : 4 ∈ ks) :
    Nat.card (G.CuspFlagClass c ks) = Nat.card (G.CuspFlag c ks) := by
  have hno : ∀ x y, ¬ G.CuspFlagRel c ks x y := fun x y ⟨i, hi, _⟩ ↦ hi ⟨4, h4⟩ (by
    rw [Finset.eq_univ_of_card _ ((x.1.2.2.1 ⟨4, h4⟩).2.trans (Fintype.card_fin 4).symm)]
    exact Finset.mem_univ i)
  exact Nat.card_congr ⟨Quot.lift id fun a b h ↦ (hno a b h).elim, Quot.mk _,
    Quot.ind fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Flags with a set of three vertices and none larger are glued in pairs. -/
theorem two_mul_card_cuspFlagClass {ks : Finset ℕ} (h3 : 3 ∈ ks) (hle : ∀ k ∈ ks, k ≤ 3) :
    2 * Nat.card (G.CuspFlagClass c ks) = Nat.card (G.CuspFlag c ks) := by
  classical
  have hex : ∀ F : TopFlag ks, ∃ i : Fin 4, ∀ v, v ∈ (F.1 ⟨3, h3⟩).1 ↔ v ≠ i := fun F ↦ by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (show (F.1 ⟨3, h3⟩).1ᶜ.card = 1 by
      rw [Finset.card_compl, (F.1 ⟨3, h3⟩).2]; rfl)
    refine ⟨i, fun v ↦ ?_⟩
    simpa using (Finset.ext_iff.1 hi v).not
  choose i hi using hex
  have hnot : ∀ (F : TopFlag ks) k, i F ∉ (F.1 k).1 := fun F k h ↦
    (hi F _).1 (F.2 k ⟨3, h3⟩ (hle k k.2) h) rfl
  have huniq : ∀ (F : TopFlag ks) v, v ∉ (F.1 ⟨3, h3⟩).1 → v = i F := fun F v hv ↦
    not_not.1 (mt (hi F v).2 hv)
  have hne' : ∀ z : G.CuspFlag c ks, i z.1.2.2 ≠ z.1.2.1 := fun z h ↦
    hnot _ ⟨3, h3⟩ (h ▸ z.2.2 ⟨3, h3⟩)
  let f : G.CuspFlag c ks → G.CuspFlag c ks := fun z ↦
    ⟨((G.partner (z.1.1, i z.1.2.2)).1, G.vertexMap (z.1.1, i z.1.2.2) z.1.2.1,
      z.1.2.2.map (G.vertexMap (z.1.1, i z.1.2.2))),
      ((Quot.sound ⟨i z.1.2.2, hne' z, rfl⟩).symm.trans z.2.1 :),
      fun k ↦ by simpa [TopFlag.map] using z.2.2 k⟩
  have hmap : ∀ z : G.CuspFlag c ks,
      i (f z).1.2.2 = (G.partner (z.1.1, i z.1.2.2)).2 := fun z ↦ by
    rw [← G.vertexMap_opposite]
    refine (huniq _ _ ?_).symm
    simpa [f, TopFlag.map] using hnot z.1.2.2 ⟨3, h3⟩
  have hff : ∀ z, f (f z) = z := fun z ↦ by
    have hp : ((f z).1.1, i (f z).1.2.2) = G.partner (z.1.1, i z.1.2.2) := Prod.ext rfl (hmap z)
    refine Subtype.ext ?_
    show ((G.partner ((f z).1.1, i (f z).1.2.2)).1,
      G.vertexMap ((f z).1.1, i (f z).1.2.2) (f z).1.2.1,
      (f z).1.2.2.map (G.vertexMap ((f z).1.1, i (f z).1.2.2))) = z.1
    rw [hp, G.partner_partner, G.vertexMap_partner]
    refine Prod.ext rfl (Prod.ext (by simp [f]) (Subtype.ext (funext fun k ↦ Subtype.ext ?_)))
    simp [f, TopFlag.map, Finset.map_map]
  have hne : ∀ z, f z ≠ z := fun z h ↦ G.partner_ne (z.1.1, i z.1.2.2) (Prod.ext
    (congrArg (fun w : G.CuspFlag c ks ↦ w.1.1) h : (f z).1.1 = z.1.1)
    ((hmap z).symm.trans (by rw [h])))
  rw [← two_mul_natCard_quot_of_involutive f hff hne]
  refine congrArg (2 * ·) (Nat.card_congr (Quot.congrRight fun a b ↦ ⟨?_, fun hb ↦
    ⟨i a.1.2.2, hnot a.1.2.2, congrArg Subtype.val hb⟩⟩))
  rintro ⟨v, hv, hb⟩
  refine Subtype.ext (hb.trans ?_)
  rw [huniq a.1.2.2 v (hv _)]

/-- The Euler characteristic of the surface at `c`: the ends of edges less half the corners. -/
theorem hasEulerChar_cuspSurface [T2Space G.GluedSpace] :
    ∃ χ : ℤ, HasEulerChar ↥(G.cuspSurface c) χ ∧
      2 * χ = 2 * (Nat.card (G.CuspFlagClass c {2}) : ℤ) -
        Nat.card {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = c} := by
  classical
  set F := Nat.card {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = c}
  have region : ∀ ks : Finset ℕ, ks.Nonempty → (∀ k ∈ ks, 2 ≤ k) →
      HasEulerChar ↥(G.cuspRegion c ks) (Nat.card (G.CuspFlagClass c ks)) := fun ks h0 hks ↦
    have := h0.to_subtype
    hasEulerChar_cuspRegion hks
  have c3 : 2 * Nat.card (G.CuspFlagClass c {3}) = F * 3 := by
    rw [two_mul_card_cuspFlagClass (by simp) (by simp), card_cuspFlag _ 3 fun a ↦ by
      rw [Nat.card_eq_fintype_card]; revert a; decide +kernel]
  have c23 : 2 * Nat.card (G.CuspFlagClass c ({2} ∪ {3})) = F * 6 := by
    rw [two_mul_card_cuspFlagClass (by simp) (by simp), card_cuspFlag _ 6 fun a ↦ by
      rw [Nat.card_eq_fintype_card]; revert a; decide +kernel]
  have c4 : Nat.card (G.CuspFlagClass c {4}) = F * 1 := by
    rw [card_cuspFlagClass_of_four_mem (by simp), card_cuspFlag _ 1 fun a ↦ by
      rw [Nat.card_eq_fintype_card]; revert a; decide +kernel]
  have c24 : Nat.card (G.CuspFlagClass c ({2} ∪ {4})) = F * 3 := by
    rw [card_cuspFlagClass_of_four_mem (by simp), card_cuspFlag _ 3 fun a ↦ by
      rw [Nat.card_eq_fintype_card]; revert a; decide +kernel]
  have c34 : Nat.card (G.CuspFlagClass c ({3} ∪ {4})) = F * 3 := by
    rw [card_cuspFlagClass_of_four_mem (by simp), card_cuspFlag _ 3 fun a ↦ by
      rw [Nat.card_eq_fintype_card]; revert a; decide +kernel]
  have c234 : Nat.card (G.CuspFlagClass c (({2} ∪ {4}) ∪ ({3} ∪ {4}))) = F * 6 := by
    rw [card_cuspFlagClass_of_four_mem (by simp), card_cuspFlag _ 6 fun a ↦ by
      rw [Nat.card_eq_fintype_card]; revert a; decide +kernel]
  have union : ∀ {U V : Set (G.cuspSurface c)}, IsOpen U → IsOpen V → ∀ {a b d : ℤ},
      HasEulerChar U a → HasEulerChar V b → HasEulerChar ↥(U ∩ V) d →
        HasEulerChar ↥(U ∪ V) (a + b - d) := fun {U V} hU hV {a b d} ha hb hd ↦
    (HasEulerChar.of_cover_subset (A := U ∪ V) hU hV (inter_eq_left.2 subset_union_left).symm
      (inter_eq_left.2 subset_union_right).symm subset_rfl hd).1 ha hb
  have h23 := union (isOpen_cuspRegion {2}) (isOpen_cuspRegion {3})
    (region {2} (by simp) (by simp)) (region {3} (by simp) (by simp))
    ((region ({2} ∪ {3}) (by simp) (by simp)).of_homeomorph
      (Homeomorph.setCongr (cuspRegion_inter _ _).symm))
  have h2434 := union (isOpen_cuspRegion ({2} ∪ {4})) (isOpen_cuspRegion ({3} ∪ {4}))
    (region _ (by simp) (by simp)) (region _ (by simp) (by simp))
    ((region (({2} ∪ {4}) ∪ ({3} ∪ {4})) (by simp) (by simp)).of_homeomorph
      (Homeomorph.setCongr (cuspRegion_inter _ _).symm))
  have h := union ((isOpen_cuspRegion {2}).union (isOpen_cuspRegion {3})) (isOpen_cuspRegion {4})
    h23 (region {4} (by simp) (by simp)) (h2434.of_homeomorph (Homeomorph.setCongr (by
      rw [union_inter_distrib_right, cuspRegion_inter, cuspRegion_inter])))
  have hcover : G.cuspRegion c {2} ∪ G.cuspRegion c {3} ∪ G.cuspRegion c {4} = univ := by
    refine eq_univ_of_forall fun ⟨y, hy⟩ ↦ ?_
    induction y using Quot.ind with | mk p => ?_
    obtain ⟨a, -, ha⟩ := id (hy : G.OnCusp c p)
    set x := (p.1.2 : Fin 4 → ℝ)
    set A := Finset.univ.filter fun v ↦ 0 < x v
    have htop : IsTopSet A x := ⟨fun u hu w hw ↦
      (not_lt.1 (by simpa [A] using hw)).trans_lt (by simpa [A] using hu),
      fun u hu ↦ by simpa [A] using hu⟩
    have hsum : ∑ v ∈ A, x v = 1 := by
      rw [Finset.sum_filter, ← p.1.2.2.2]
      exact Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hv
        exacts [rfl, le_antisymm (p.1.2.2.1 v) (not_lt.1 hv)]
    have h2 : 2 ≤ A.card := by
      by_contra h
      obtain h | h : A.card = 0 ∨ A.card = 1 := by omega
      · simp [Finset.card_eq_zero.1 h] at hsum
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
        rw [hv, Finset.sum_singleton] at hsum
        by_cases hva : v = a
        · rw [hva, ha] at hsum; norm_num at hsum
        · linarith [le_third p ha hva]
    have h4 : A.card ≤ 4 := A.card_le_univ.trans_eq (Fintype.card_fin 4)
    have key : ∀ k, A.card = k → (⟨Quot.mk _ p, hy⟩ : G.cuspSurface c) ∈ G.cuspRegion c {k} :=
      fun k hk ↦ ⟨hy, fun k' hk' ↦ ⟨A, (Finset.mem_singleton.1 hk').symm ▸ hk, htop⟩⟩
    obtain h | h | h : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    exacts [Or.inl (Or.inl (key 2 h)), Or.inl (Or.inr (key 3 h)), Or.inr (key 4 h)]
  refine ⟨_, h.of_homeomorph ((Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ _)), ?_⟩
  rw [c4, c24, c34, c234]
  push_cast
  omega

end Canon.TetrahedralGluing

end
