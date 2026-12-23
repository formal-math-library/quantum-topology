/-
A prepared network with the standard columns at one insertion.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.MiddleLine
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.StandardColumn
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Straighten

/-!
# The standard columns at one insertion

The two vertical ribbons at a bulk insertion of a prepared network are exchanged for the standard
ones.  The network stays prepared, and it is carried when their beginnings were standard.

## Main definitions

* `DefectTQFT.FRS.Network.recolumn`: the network with the standard columns at `b`.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.column_end`: the end of a vertical ribbon.
* `DefectTQFT.FRS.Network.isPrepared_recolumn`, `DefectTQFT.FRS.Network.exists_isCarried_recolumn`:
  it is prepared and carried.
-/

open CategoryTheory Set
open RibbonGraphB (unitSquare level outward)
open DGGPR (DecoratedCobordism DecoratedSurface)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {D : Double X} {N : Network X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b}

/-- The derivative of an affine square of a frame. -/
theorem squareDeriv_field {c : Fin N.graph.coupons}
    (h : ∀ q ∈ unitSquare, N.plaque c q = F b (4 * q.1, 1 + q.2)) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (v : ℝ × ℝ) :
    squareDeriv (N.plaque c) q v = (F b).diff (4 * q.1, 1 + q.2) (4 * v.1, v.2) := by
  have hd : ((4 * q.1, 1 + q.2) : ℝ × ℝ) ∈ (F b).dom :=
    (F b).rect_subset ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
      by linarith [hq.2.2]⟩
  have haff : HasFDerivAt (fun q : ℝ × ℝ => ((4 * q.1, 1 + q.2) : ℝ × ℝ))
      (((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (hasFDerivAt_fst.const_mul 4).prodMk (hasFDerivAt_snd.const_add 1)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡∂ 2)
    (f := fun q : ℝ × ℝ => ((4 * q.1, 1 + q.2) : ℝ × ℝ)) (g := F b) (s := unitSquare) q
    (((F b).contMDiffOn.contMDiffAt ((F b).isOpen_dom.mem_nhds hd)).mdifferentiableAt (by simp))
    haff.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt hu
  rw [haff.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hu] at h1
  exact congrArg (fun L => L v) ((mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 2)
    (f := F b ∘ fun q : ℝ × ℝ => ((4 * q.1, 1 + q.2) : ℝ × ℝ)) (f₁ := N.plaque c) h (h q hq)
    ).trans h1)

/-- The place of a point of a vertical ribbon lies in its frame. -/
theorem IsPrepared.column_mem_rect (hN : N.IsPrepared D depth proj F) {above : Bool}
    {r : Fin N.graph.ribbons} (hr : N.IsVertical b above r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (N.strand r s).1 ∈ F b '' frameRect := by
  obtain ⟨g, hmono, h0, h1, hp, -⟩ := ((hN.clear b).column above r hr).profile
  rw [hp s hs]
  exact mem_image_of_mem _ (columnPoint_mem above
    ⟨h0 ▸ hmono (left_mem_Icc.2 zero_le_one) hs hs.1,
      h1 ▸ hmono hs (right_mem_Icc.2 zero_le_one) hs.2⟩)

/-- **The end of a vertical ribbon**: the slot on the bottom base of the field, entered upwards,
framed vertically. -/
theorem IsPrepared.column_end (hN : N.IsPrepared D depth proj F) {above : Bool}
    {r : Fin N.graph.ribbons} (hr : N.IsVertical b above r) :
    N.strand r 1 = (F b (columnSlot above, 1), 0) ∧ N.framing r 1 = (0, 1) ∧
      ∃ c l : ℝ, 0 < l ∧
        curveVelocity (N.strand r) 1 = ((F b).diff (columnSlot above, 1) (c, l), 0) := by
  obtain ⟨g, -, -, hg1, hp, -⟩ := ((hN.clear b).column above r hr).profile
  have h1 : N.strand r 1 = (F b (columnSlot above, 1), 0) :=
    Prod.ext ((hp 1 (right_mem_Icc.2 zero_le_one)).trans (by rw [hg1, mul_one])) hr.end_snd
  obtain ⟨cc, hk, hl⟩ := hr
  obtain ⟨x, hx, hx0, ⟨a, β, hβ, hv⟩, hν⟩ := exists_isAttachedAt N (List.mem_of_getElem? hl)
  have hlev : level true = (1 : ℝ) := rfl
  have hlev0 : level false = (0 : ℝ) := rfl
  have hsq : ((x, level false) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by simp [level]⟩
  rw [hlev, h1, (hN.clear b).field cc hk _ hsq, hlev0, add_zero] at hx0
  have hd0 : ((columnSlot above, 1) : ℝ × ℝ) ∈ (F b).dom := by
    simpa using (F b).slot_mem_dom above (g := 1) ⟨zero_le_one, le_rfl⟩
  have hxe : 4 * x = columnSlot above := by
    refine (congrArg Prod.fst ((F b).injOn hd0 ((F b).rect_subset
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num, by norm_num⟩)
      (congrArg Prod.fst hx0))).symm
  refine ⟨h1, by rw [← hlev]; exact hν, -(4 * a), β, hβ, ?_⟩
  rw [squareDeriv_field ((hN.clear b).field cc hk) hsq,
    squareDeriv_field ((hN.clear b).field cc hk) hsq, ← map_smul, ← map_smul, ← map_add, hlev,
    hlev0, add_zero, hxe] at hv
  simp only [outward, Bool.false_eq_true, if_false, if_true, Prod.smul_mk, smul_eq_mul,
    mul_one, mul_zero, mul_neg, neg_smul, one_smul] at hv
  rw [← neg_neg (curveVelocity (N.strand r) 1), hv, Prod.neg_mk, neg_zero, ← map_neg]
  congr 2
  ext <;> simp
  ring

variable (N) in
open scoped Classical in
/-- The strands with the standard columns at `b`. -/
def recolumnStrand (F : BulkFrame X b) (D : Double X) (m : ℝ) (r : Fin N.graph.ribbons) :
    ℝ → X.carrier × ℝ :=
  if N.IsVertical b true r then F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m true
  else if N.IsVertical b false r then F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m false
  else N.strand r

variable (N) in
open scoped Classical in
/-- The framings with the standard columns at `b`. -/
def recolumnFraming (F : BulkFrame X b) (a : ℝ) (r : Fin N.graph.ribbons) :
    ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
  if N.IsVertical b true r then F.columnFraming a true
  else if N.IsVertical b false r then F.columnFraming a false
  else N.framing r

variable {m a : ℝ}

theorem recolumn_of_vertical {above : Bool} {r : Fin N.graph.ribbons}
    (hr : N.IsVertical b above r) :
    N.recolumnStrand (F b) D m r = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above ∧
      N.recolumnFraming (F b) a r = (F b).columnFraming a above := by
  cases above
  · have hnot : ¬ N.IsVertical b true r := fun h => Bool.false_ne_true (hr.unique h).2
    exact ⟨by rw [recolumnStrand, if_neg hnot, if_pos hr],
      by rw [recolumnFraming, if_neg hnot, if_pos hr]⟩
  · exact ⟨by rw [recolumnStrand, if_pos hr], by rw [recolumnFraming, if_pos hr]⟩

theorem recolumn_of_not {r : Fin N.graph.ribbons} (hr : ∀ above, ¬ N.IsVertical b above r) :
    N.recolumnStrand (F b) D m r = N.strand r ∧ N.recolumnFraming (F b) a r = N.framing r :=
  ⟨by rw [recolumnStrand, if_neg (hr true), if_neg (hr false)],
    by rw [recolumnFraming, if_neg (hr true), if_neg (hr false)]⟩

/-- A ribbon is a column at `b` or keeps its strand. -/
theorem column_or_not (N : Network X) (b : X.Bulk) (r : Fin N.graph.ribbons) :
    (∃ above, N.IsVertical b above r) ∨ ∀ above, ¬ N.IsVertical b above r := by
  by_cases h : ∃ above, N.IsVertical b above r
  · exact Or.inl h
  · exact Or.inr fun above ha => h ⟨above, ha⟩

section

variable (hN : N.IsPrepared D depth proj F) (b) (a : ℝ) (hm : 0 < m)
  (hbelow : ∀ q ∈ frameRect, m ^ 2 < D.height (F b q))

omit [RightRigidCategory C] in
include hm hbelow in
/-- A standard column meets the slice at its end only. -/
theorem eq_one_of_height_eq_zero {above : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ((F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s).2 = 0) : s = 1 := by
  rcases hs.2.eq_or_lt with rfl | h1
  · rfl
  refine absurd h (mul_ne_zero (fun e => ?_)
    (columnHeight_pos hm (BulkFrame.bound_le_sqrt D (F b) hbelow) h1).ne')
  simpa [e] using columnSide_mul_self above

include hN hm hbelow in
/-- A point of a standard column is on no other ribbon. -/
theorem eq_of_recolumn_eq {above : Bool} {r r' : Fin N.graph.ribbons}
    (hr : N.IsVertical b above r) (hr' : ∀ ab, ¬ N.IsVertical b ab r') {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s ≠ N.strand r' s' := by
  intro e
  by_cases hpl : N.IsPlanar r'
  · obtain rfl := eq_one_of_height_eq_zero b hm hbelow hs
      ((congrArg Prod.snd e).trans (hN.slice r' hpl s' hs'))
    have e' : N.strand r 1 = N.strand r' s' := by
      rw [(hN.column_end hr).1, ← ((F b).columnStrand_end _ m 0 above).1]
      exact e
    exact hr' above ((N.strand_injective r r' 1 (right_mem_Icc.2 zero_le_one) s' hs' e').1 ▸ hr)
  · simp only [IsPlanar, not_forall, not_not] at hpl
    obtain ⟨b', ab, hv⟩ := hpl
    have hne : b' ≠ b := fun h => hr' ab (h ▸ hv)
    refine disjoint_left.1 (hN.disjoint b b' hne.symm)
      (mem_image_of_mem _ ((F b).columnPoint_mem_dom above hs)) ?_
    rw [show (F b (columnSlot above * columnProfile s, columnProfile s)) = (N.strand r' s').1 from
      congrArg Prod.fst e]
    exact image_mono (F b').rect_subset (hN.column_mem_rect hv hs')

/-- **The network with the standard columns at `b`.** -/
def recolumn : Network X where
  graph := N.graph
  colouring := N.colouring
  kind := N.kind
  strand := N.recolumnStrand (F b) D m
  framing := N.recolumnFraming (F b) a
  plaque := N.plaque
  dir_eq := N.dir_eq
  annular_eq := N.annular_eq
  strand_contMDiffOn r := by
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · rw [(recolumn_of_vertical (m := m) (a := a) h).1]
      exact (F b).contMDiff_columnStrand _ _ ab
    · rw [(recolumn_of_not (m := m) (a := a) h).1]
      exact N.strand_contMDiffOn r
  framing_continuousOn r := by
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · rw [(recolumn_of_vertical (D := D) (m := m) (a := a) h).1,
        (recolumn_of_vertical (D := D) (m := m) (a := a) h).2]
      exact ((F b).contMDiff_columnFraming _ _ a ab).continuousOn
    · rw [(recolumn_of_not (D := D) (m := m) (a := a) h).1,
        (recolumn_of_not (D := D) (m := m) (a := a) h).2]
      exact N.framing_continuousOn r
  framing_independent r s hs := by
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · rw [(recolumn_of_vertical (D := D) (m := m) (a := a) h).1,
        (recolumn_of_vertical (D := D) (m := m) (a := a) h).2]
      exact (F b).independent_columnStrand hm (BulkFrame.bound_le_sqrt D (F b) hbelow) a hs
    · rw [(recolumn_of_not (D := D) (m := m) (a := a) h).1,
        (recolumn_of_not (D := D) (m := m) (a := a) h).2]
      exact N.framing_independent r s hs
  plaque_contMDiffOn := N.plaque_contMDiffOn
  plaque_interior := N.plaque_interior
  plaque_positive := N.plaque_positive
  plaque_injective := N.plaque_injective
  strand_injective r r' s hs s' hs' e := by
    rcases column_or_not N b r with ⟨ab, h⟩ | h <;>
      rcases column_or_not N b r' with ⟨ab', h'⟩ | h'
    · rw [(recolumn_of_vertical (a := a) h).1, (recolumn_of_vertical (a := a) h').1] at e
      by_cases hab : ab = ab'
      · subst hab
        exact ⟨hN.assembled.eq_of_isVertical h h',
          (F b).injOn_columnStrand hm (BulkFrame.bound_le_sqrt D (F b) hbelow) ab hs hs' e⟩
      · exfalso
        have hz : ((F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m ab s).2 = 0 := by
          have e2 : columnSide ab * columnHeight _ m s = columnSide ab' * columnHeight _ m s' :=
            congrArg Prod.snd e
          have h1 := columnHeight_nonneg hm (BulkFrame.bound_le_sqrt D (F b) hbelow) hs.2
          have h2 := columnHeight_nonneg hm (BulkFrame.bound_le_sqrt D (F b) hbelow) hs'.2
          show columnSide ab * columnHeight _ m s = 0
          cases ab <;> cases ab' <;> first
            | exact absurd rfl hab
            | (simp [columnSide] at e2 ⊢; linarith)
        obtain rfl := eq_one_of_height_eq_zero b hm hbelow hs hz
        obtain rfl := eq_one_of_height_eq_zero b hm hbelow hs'
          ((congrArg Prod.snd e).symm.trans hz)
        rw [((F b).columnStrand_end _ m a ab).1, ((F b).columnStrand_end _ m a ab').1] at e
        have := congrArg Prod.fst ((F b).injOn
          (by simpa using (F b).slot_mem_dom ab (g := 1) ⟨zero_le_one, le_rfl⟩)
          (by simpa using (F b).slot_mem_dom ab' (g := 1) ⟨zero_le_one, le_rfl⟩)
          (congrArg Prod.fst e))
        cases ab <;> cases ab' <;> first
          | exact hab rfl
          | norm_num [columnSlot] at this
    · rw [(recolumn_of_vertical (a := a) h).1, (recolumn_of_not (a := a) h').1] at e
      exact absurd e (eq_of_recolumn_eq b hN hm hbelow h h' hs hs')
    · rw [(recolumn_of_not (a := a) h).1, (recolumn_of_vertical (a := a) h').1] at e
      exact absurd e.symm (eq_of_recolumn_eq b hN hm hbelow h' h hs' hs)
    · rw [(recolumn_of_not (a := a) h).1, (recolumn_of_not (a := a) h').1] at e
      exact N.strand_injective r r' s hs s' hs' e
  strand_plaque r c s hs q hq e := by
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · rw [(recolumn_of_vertical (a := a) h).1] at e
      obtain rfl := eq_one_of_height_eq_zero b hm hbelow hs (congrArg Prod.snd e)
      rw [((F b).columnStrand_end _ m a ab).1, ← (hN.column_end h).1] at e
      exact N.strand_plaque r c 1 hs q hq e
    · rw [(recolumn_of_not (a := a) h).1] at e
      exact N.strand_plaque r c s hs q hq e
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {p x} hpx => ?_⟩
    have hold := h3.2 hpx
    obtain ⟨r, e⟩ := p
    have hmem : (r, e) ∈ N.graph.legs c top := (List.of_mem_zip hpx).1
    have hxI := h2 x (List.of_mem_zip hpx).2
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · rw [(recolumn_of_vertical (D := D) (m := m) (a := a) h).1,
        (recolumn_of_vertical (D := D) (m := m) (a := a) h).2]
      obtain rfl : e = true := by
        cases e
        · exact ((hN.assembled.isFree_vertical h).2 c top hmem).elim
        · rfl
      obtain ⟨hend, hν, hv⟩ := (F b).columnStrand_end (Real.sqrt (D.height (X.bulkPt b))) m a ab
      obtain ⟨cc, hk, hl⟩ := id h
      obtain ⟨rfl, rfl⟩ := N.graph.eq_of_mem_legs hmem (List.mem_of_getElem? hl)
      have hlev : level true = (1 : ℝ) := rfl
      have hlev0 : level false = (0 : ℝ) := rfl
      have hsq : ((x, level false) : ℝ × ℝ) ∈ unitSquare :=
        ⟨Ioo_subset_Icc_self hxI, by simp [level]⟩
      have hx0 := hold.1
      rw [hlev, (hN.column_end h).1] at hx0
      have hxe : 4 * x = columnSlot ab := by
        have e1 := (congrArg Prod.fst hx0).trans ((hN.clear b).field _ hk _ hsq)
        refine (congrArg Prod.fst ((F b).injOn
          (by simpa using (F b).slot_mem_dom ab (g := 1) ⟨zero_le_one, le_rfl⟩)
          ((F b).rect_subset ⟨⟨by linarith [hxI.1], by linarith [hxI.2]⟩,
            by norm_num [hlev0], by norm_num [hlev0]⟩) e1)).symm
      refine ⟨?_, ⟨-(columnSlot ab * deriv columnProfile 1 / 4), deriv columnProfile 1,
        deriv_columnProfile_pos (by norm_num), ?_⟩, ?_⟩
      · rw [hlev, hend]
        exact hx0
      · rw [hlev, hv, squareDeriv_field ((hN.clear b).field _ hk) hsq,
          squareDeriv_field ((hN.clear b).field _ hk) hsq, ← map_smul, ← map_smul, ← map_add,
          hlev0, add_zero, hxe]
        simp only [outward, if_true, neg_smul, one_smul, Prod.neg_mk, neg_zero, ← map_neg]
        congr 2
        ext <;> simp
      · rw [hlev]
        exact hν
    · rw [(recolumn_of_not (D := D) (m := m) (a := a) h).1,
        (recolumn_of_not (D := D) (m := m) (a := a) h).2]
      exact hold

/-- Its vertical ribbons at `b` are standard. -/
theorem recolumn_standard {above : Bool} {r : Fin N.graph.ribbons}
    (hr : N.IsVertical b above r) :
    (recolumn b hN a hm hbelow).strand r =
        (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above ∧
      (recolumn b hN a hm hbelow).framing r = (F b).columnFraming a above :=
  recolumn_of_vertical hr

/-- The other ribbons are kept. -/
theorem recolumn_kept {r : Fin N.graph.ribbons} (hr : ∀ above, ¬ N.IsVertical b above r) :
    (recolumn b hN a hm hbelow).strand r = N.strand r ∧
      (recolumn b hN a hm hbelow).framing r = N.framing r :=
  recolumn_of_not hr

/-- The shadow is kept. -/
theorem shadow_recolumn : (recolumn b hN a hm hbelow).shadow = N.shadow :=
  congrArg₂ (· ∪ ·) rfl (iUnion_congr fun _ => iUnion_congr_Prop Iff.rfl fun hr =>
    image_congr fun s _ => congrArg (fun f : ℝ → X.carrier × ℝ => (f s).1)
      (recolumn_kept b hN a hm hbelow (hr b)).1)

/-- The boundary lines are kept. -/
theorem isOnBoundaryLine_recolumn (x : X.carrier) :
    (recolumn b hN a hm hbelow).IsOnBoundaryLine x ↔ N.IsOnBoundaryLine x := by
  refine or_congr (exists_congr fun r => and_congr_right fun hr => ?_) Iff.rfl
  rw [(recolumn_kept b hN a hm hbelow ((EndsAsModule.isPlanar (N := N) hr) b)).1]

/-- **It is prepared.** -/
theorem isPrepared_recolumn : (recolumn b hN a hm hbelow).IsPrepared D depth proj F := by
  set N' := recolumn b hN a hm hbelow with hN'
  have hkeep : ∀ r, N.IsPlanar r → N'.strand r = N.strand r ∧ N'.framing r = N.framing r :=
    fun r hr => recolumn_kept b hN a hm hbelow (hr b)
  have hplain : ∀ b' above (r : Fin N.graph.ribbons), N.IsVertical b' above r →
      IsPlainColumn D.height (F b') above (N'.strand r) (N'.framing r) := fun b' above r hr => by
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · obtain ⟨rfl, rfl⟩ := h.unique hr
      rw [(recolumn_standard b hN a hm hbelow h).1, (recolumn_standard b hN a hm hbelow h).2]
      exact (F b).isPlainColumn_columnStrand hm hbelow a ab
    · rw [(recolumn_kept b hN a hm hbelow h).1, (recolumn_kept b hN a hm hbelow h).2]
      exact (hN.clear b').column above r hr
  obtain ⟨s1, s2, s3, s4, s5⟩ := hN.shifted
  exact
  { assembled := hN.assembled
    isCollar := hN.isCollar
    shifted := by
      refine ⟨fun x hx => (isOnBoundaryLine_recolumn b hN a hm hbelow x).2 (s1 x hx),
        fun r hr s hs => ?_, s3, fun b' x hx => ?_, fun x hx => ?_⟩
      · rw [(hkeep r (EndsAsModule.isPlanar (N := N) hr)).1]
        exact s2 r hr s hs
      · refine (s4 b' x hx).imp_left fun ⟨r, hr, h⟩ => ⟨r, hr, ?_⟩
        rwa [(hkeep r (IsBoundaryLeg.isPlanar (N := N) hr)).1]
      · rw [shadow_recolumn b hN a hm hbelow] at hx
        rcases s5 x hx with h | ⟨b', r, hr, h⟩
        · exact Or.inl ((isOnBoundaryLine_recolumn b hN a hm hbelow x).2 h)
        · refine Or.inr ⟨b', r, hr, ?_⟩
          rwa [(hkeep r (IsBoundaryLeg.isPlanar (N := N) hr)).1]
    faces := by
      rw [shadow_recolumn b hN a hm hbelow]
      exact hN.faces
    slice := fun r hr s hs => by rw [(hkeep r hr).1]; exact hN.slice r hr s hs
    inside := fun r hr s hs => by rw [(hkeep r hr).1]; exact hN.inside r hr s hs
    framing := fun r hr hpos s hs => by rw [(hkeep r hr).2]; exact hN.framing r hr hpos s hs
    leg := fun b' r hr => by
      rw [(hkeep r (IsBoundaryLeg.isPlanar (N := N) hr)).1,
        (hkeep r (IsBoundaryLeg.isPlanar (N := N) hr)).2]
      exact hN.leg b' r hr
    deep := hN.deep
    disjoint := hN.disjoint
    region :=
    { inner := fun r s hs => by
        rcases column_or_not N b r with ⟨ab, h⟩ | h
        · rw [(recolumn_standard b hN a hm hbelow h).1]
          exact ((F b).columnStrand_side hm hbelow hs).2
        · rw [(recolumn_kept b hN a hm hbelow h).1]
          exact hN.region.inner r s hs
      free_end := fun p hp => by
        obtain ⟨r, e⟩ := p
        have he : e = false := ((hN.assembled.2.2.2.2.2 r e).1 hp).1
        subst he
        rcases column_or_not N b r with ⟨ab, h⟩ | h
        · rw [(recolumn_standard b hN a hm hbelow h).1,
            show level false = (0 : ℝ) from rfl,
            ((F b).isPlainColumn_columnStrand hm hbelow a ab).start, mul_pow,
            Real.sq_sqrt (D.isBoundaryDefining.nonneg _), sq, columnSide_mul_self, one_mul]
        · rw [(recolumn_kept b hN a hm hbelow h).1]
          exact hN.region.free_end (r, false) hp }
    clear := fun b₁ =>
    { field := (hN.clear b₁).field
      coupon := (hN.clear b₁).coupon
      shadow := by
        rw [shadow_recolumn b hN a hm hbelow]
        exact (hN.clear b₁).shadow
      vertical := fun b' above r hr s hs hmem => by
        rcases column_or_not N b r with ⟨ab, h⟩ | h
        · obtain ⟨rfl, rfl⟩ := h.unique (b' := b') hr
          by_contra hne
          rw [(recolumn_standard b hN a hm hbelow h).1] at hmem
          exact disjoint_left.1 (hN.disjoint b b₁ hne)
            (mem_image_of_mem _ ((F b).columnPoint_mem_dom ab hs))
            (image_mono (F b₁).rect_subset hmem)
        · rw [(recolumn_kept b hN a hm hbelow h).1] at hmem
          exact (hN.clear b₁).vertical b' above r hr s hs hmem
      column := fun above r hr => hplain b₁ above r hr } }

variable {M : DecoratedCobordism DecoratedSurface.empty D.surface} {s₁ : ℝ}

omit b in
/-- A carried prepared network is fitted to the manifold of the filling. -/
theorem IsPrepared.isFitted (hN : N.IsPrepared D depth proj F)
    {e : M.toBordismB.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold M.toBordismB e)
    (hf : HasFigureOf M e N) : IsFitted D M.toBordismB e N :=
  isFitted_of_agreeOn he hf isClosed_empty ⟨rfl, rfl⟩ (fun _ _ hs => hN.region.le hs)
    (fun _ _ hs hne => hN.region.lt hs hne)
    (fun p hp => ⟨notMem_empty _, hN.region.free_end p hp⟩) (fun _ _ => notMem_empty _)
    fun _ _ _ h => h.elim

/-- **It is carried** when the beginnings were standard. -/
theorem exists_isCarried_recolumn (hM : IsCarried D N M) (hs₁ : 0 < s₁)
    (hstart : ∀ above r, N.IsVertical b above r → ∀ s ∈ Icc 0 s₁,
      N.strand r s = (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s ∧
        N.framing r s = (F b).columnFraming a above s) :
    ∃ M', IsCarried D (recolumn b hN a hm hbelow) M' := by
  obtain ⟨-, e, he, hf, -⟩ := hM
  have hfit := hN.isFitted he hf
  have hP := isPrepared_recolumn b hN a hm hbelow
  refine ⟨_, (IsFitted.exists_isCarried he (N := recolumn b hN a hm hbelow)
    ⟨fun r => ?_, fun r s hs => hP.region.le hs, fun r s hs hne => hP.region.lt hs hne,
      fun p hp => ?_, fun mk hmk => ?_⟩).choose_spec⟩
  · rcases column_or_not N b r with ⟨ab, h⟩ | h
    · rw [(recolumn_standard b hN a hm hbelow h).1, (recolumn_standard b hN a hm hbelow h).2]
      exact ⟨_, (F b).contMDiff_columnFraming _ _ a ab,
        fun s _ => ⟨1, 0, one_pos, by rw [one_smul, zero_smul, add_zero]⟩⟩
    · rw [(recolumn_kept b hN a hm hbelow h).1, (recolumn_kept b hN a hm hbelow h).2]
      exact hfit.exists_smoothFraming r
  · obtain ⟨r, e'⟩ := p
    obtain ⟨mk, hmk, hc, hp', hpt, hev⟩ := hfit.free_end (r, e') hp
    obtain rfl : e' = false := ((hN.assembled.2.2.2.2.2 r e').1 hp).1
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · refine ⟨mk, hmk, hc, hp', ?_, ?_⟩
      · rw [(recolumn_standard b hN a hm hbelow h).1, ← hpt]
        exact ((hstart ab r h 0 (left_mem_Icc.2 hs₁.le)).1).symm
      · filter_upwards [hev, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
          (show level false < s₁ by simpa [level] using hs₁)), self_mem_nhdsWithin]
          with s ⟨σ, β, γ, hβ, hs, hν⟩ hlt hsI
        obtain ⟨hs', hν'⟩ := hstart ab r h s ⟨hsI.1, le_of_lt hlt⟩
        have heq : (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) m ab
            =ᶠ[𝓝[Icc 0 1] s] N.strand r := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin]
            with t ht htI
          exact ((hstart ab r h t ⟨htI.1, le_of_lt ht⟩).1).symm
        refine ⟨σ, β, γ, hβ, ?_, ?_⟩ <;>
          rw [(recolumn_standard b hN a hm hbelow h).1]
        · exact hs'.symm.trans hs
        · rw [(recolumn_standard b hN a hm hbelow h).2]
          rw [← hν', hν, curveVelocity, curveVelocity, heq.mfderivWithin_eq hs'.symm]
          rfl
    · refine ⟨mk, hmk, hc, hp', ?_, ?_⟩ <;>
        rw [(recolumn_kept b hN a hm hbelow h).1]
      · exact hpt
      · rw [(recolumn_kept b hN a hm hbelow h).2]
        exact hev
  · obtain ⟨⟨r, e'⟩, hp, hpt⟩ := hfit.marks_covered mk hmk
    obtain rfl : e' = false := ((hN.assembled.2.2.2.2.2 r e').1 hp).1
    refine ⟨(r, false), hp, ?_⟩
    rcases column_or_not N b r with ⟨ab, h⟩ | h
    · rw [(recolumn_standard b hN a hm hbelow h).1, ← hpt]
      exact ((hstart ab r h 0 (left_mem_Icc.2 hs₁.le)).1).symm
    · rw [(recolumn_kept b hN a hm hbelow h).1]
      exact hpt

end

end DefectTQFT.FRS.Network

end
