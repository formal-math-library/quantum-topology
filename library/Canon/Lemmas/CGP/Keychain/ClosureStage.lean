/-
The closure of three open Hopf links as a system of framed closed curves.
-/
import Canon.Lemmas.CGP.HopfRingStraighten
import Canon.Lemmas.CGP.Keychain.SlabMoves
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Course

/-!
# The closure of three open Hopf links as framed closed curves

The figure of the closure of three stacked open Hopf links, the last one negative, consists of
the outer parts of the loop, of a piece of the loop in each of three slabs and of the ring of
each slab.  A system of framed closed curves with this figure is a stage of the moves in the
slabs: each curve lies on the loop or on one of the rings.

## Main definitions

* `RibbonDiagramB.HopfRing.threeLinks`: the three stacked open Hopf links.

## Main results

* `RibbonDiagramB.HopfRing.exists_stage_closure`: the closure is the first stage.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-- The sign of the `j`-th of the three links. -/
def linkSign : Fin 3 → ℝ :=
  ![1, 1, -1]

/-- The profile of the strand of the `j`-th link. -/
def startProfile (j : Fin 3) (τ : ℝ) : ℝ × ℝ :=
  (strandX (linkSign j) τ, strandY τ)

/-- The colour of the loop, or of the ring of the slab. -/
def stageColour {C : Type*} (V : C) (A : Fin 3 → C) (k : Option (Fin 3)) : C :=
  k.elim V A

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Three stacked open Hopf links on one strand coloured `V`, the third one negative. -/
def threeLinks (V : C) (A : Fin 3 → C) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  (openHopf V (A 0)).comp ((openHopf V (A 1)).comp (openHopfInv V (A 2)))

/-- The closure of the three links is drawn by a ribbon diagram of the cube. -/
theorem isDrawn_closure_threeLinks (V : C) (A : Fin 3 → C) :
    (threeLinks V A).closure.IsDrawn :=
  isDrawn_of_couponsDrawn _ (by
    simp only [RibbonDiagramB.closure, nestedCup, nestedCap, dualRow, threeLinks, openHopf,
      openHopfInv, CouponsDrawn, and_self])

theorem figure_threeLinks_snd (V : C) (A : Fin 3 → C) : (threeLinks V A).figure.2 = ∅ := by
  simp only [threeLinks, openHopf, openHopfInv, figure, Figure.map, Prod.snd_sup,
    Boundary.tubeFigure_snd, Boundary.cylinder, Boundary.braidFigure, Boundary.arcsFigure,
    arcFigure, Prod.snd_iSup, iSup_eq_iUnion, iUnion_empty, image_empty, Set.sup_eq_union,
    union_empty]

/-! ### The points of the figure -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The strand of a link is an element of the loop in its slab, a ring an element of the ring. -/
theorem slab_cases {j : Fin 3} {V W : C} {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (h : IsElem (linkSign j) V W w) :
    (∃ τ ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        piece j w.1 = strandCurve j (startProfile j) τ ∧
          pieceLin j w.2.1 = a • deriv (strandCurve j (startProfile j)) τ ∧
            pieceLin j w.2.2.1 = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • pieceLin j w.2.1) ∧
        w.2.2.2 = V ∨
      IsRingElem (linkSign j) w.1 w.2.1 w.2.2.1 ∧ w.2.2.2 = W := by
  rcases h with ⟨τ, hτ, a, ha, b, hb, e, rfl⟩ | h | h | h | h
  · refine Or.inl ⟨⟨τ, hτ, a, ha, b, hb, e / a, rfl, ?_, ?_⟩, rfl⟩
    · have hd : HasDerivAt (strandCurve j (startProfile j))
          (pieceLin j (deriv (strandX (linkSign j)) τ, deriv strandY τ, 1)) τ := by
        rw [← fderiv_piece j]
        exact ((contDiff_slab _ _ _ _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
          (((contDiff_strandX _).differentiable (by simp) τ).hasDerivAt.prodMk
            ((contDiff_strandY.differentiable (by simp) τ).hasDerivAt.prodMk (hasDerivAt_id τ)))
      rw [hd.deriv, mul_one, pieceLin_smul]
    · simp only [pieceLin, mul_one, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
        zero_add, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
  all_goals obtain ⟨s, hs, a, ha, b, hb, e, rfl⟩ := h
  · exact Or.inr ⟨Or.inl ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
  · exact Or.inr ⟨Or.inr (Or.inl ⟨s, hs, a, ha, b, hb, e, rfl⟩), rfl⟩
  · exact Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨s, hs, a, ha, b, hb, e, rfl⟩)), rfl⟩
  · exact Or.inr ⟨Or.inr (Or.inr (Or.inr ⟨s, hs, a, ha, b, hb, e, rfl⟩)), rfl⟩

/-- **The points of the closure of the three links.** -/
theorem mem_closure_cases {V : C} {A : Fin 3 → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (threeLinks V A).closure.figure.1) :
    UnknotLoop.IsLoopElem z.1 z.2.1 z.2.2.1 ∧ IsOuter z.1 ∧ z.2.2.2 = V ∨
      ∃ j, ∃ w, IsElem (linkSign j) V (A j) w ∧
        z = (piece j w.1, pieceLin j w.2.1, pieceLin j w.2.2.1, w.2.2.2) := by
  rw [figure_closure] at hz
  simp only [Boundary.braidFigure,
    Boundary.tubeFigure_eq_iSup_curveFigure _ Block.contDiff_fullTurn,
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_cross Block.front Block.lHalf
      Block.rHalf),
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_cross Block.back Block.rHalf
      Block.lHalf),
    Boundary.cylinder_eq_iSup_curveFigure, point, iSup_singleton, Figure.map_sup, Prod.fst_sup,
    Set.sup_eq_union, mem_union] at hz
  rcases hz with hz | (((hz | hz) | hz) | (hz | hz) | hz)
  · refine Or.inl ⟨UnknotLoop.isLoopElem_low hz, ?_⟩
    obtain ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩ := hz
    refine ⟨Or.inl ?_, rfl⟩
    have := arcHeight_nonneg hs
    simp [squeeze, level, arc, outward]
    linarith
  · refine Or.inr ?_
    simp only [squeeze_false_eq_slab, squeeze_true_eq_slab, tube_lHalf_eq_slab,
      map_slab_map_slab, threeLinks, figure, Figure.map_sup, Prod.fst_sup, Set.sup_eq_union,
      mem_union] at hz
    norm_num at hz
    have hp : ∀ j, piece j = slab (1 / 2) 0 (slabHeight j) (slabBottom j) := fun _ => rfl
    rcases hz with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · refine ⟨0, w, by simpa [linkSign] using isElem_openHopf hw, ?_⟩
      rw [← e]
      simp [hp, fderiv_slab, pieceLin, slabHeight, slabBottom]
    · refine ⟨1, w, by simpa [linkSign] using isElem_openHopf hw, ?_⟩
      rw [← e]
      simp [hp, fderiv_slab, pieceLin, slabHeight, slabBottom]
    · refine ⟨2, w, by simpa [linkSign] using isElem_openHopfInv hw, ?_⟩
      rw [← e]
      simp [hp, fderiv_slab, pieceLin, slabHeight, slabBottom]
  · refine Or.inl ⟨UnknotLoop.isLoopElem_leftTurn hz, ?_⟩
    obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
    refine ⟨Or.inr (Or.inl ?_), rfl⟩
    simp [squeeze, level, Block.tube]
    linarith [ht.1]
  · refine Or.inl ⟨UnknotLoop.isLoopElem_rightLine hz, ?_⟩
    obtain ⟨_, ⟨_, ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
    refine ⟨Or.inr (Or.inr ?_), rfl⟩
    simp [squeeze, level, Block.tube, Block.rHalf, Block.app_rect]
    norm_num
  · refine Or.inl ⟨UnknotLoop.isLoopElem_frontCross hz, ?_⟩
    obtain ⟨_, ⟨_, ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
    refine ⟨Or.inr (Or.inl ?_), rfl⟩
    simp [squeeze, level]
    linarith [ht.1]
  · refine Or.inl ⟨UnknotLoop.isLoopElem_backCross hz, ?_⟩
    obtain ⟨_, ⟨_, ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
    refine ⟨Or.inr (Or.inl ?_), rfl⟩
    simp [squeeze, level]
    linarith [ht.1]
  · refine Or.inl ⟨UnknotLoop.isLoopElem_high hz, ?_⟩
    obtain ⟨_, ⟨_, ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
    refine ⟨Or.inr (Or.inl ?_), rfl⟩
    have := arcHeight_nonneg hs
    simp [squeeze, level, arc, outward]
    linarith

/-! ### The closed sets of the loop and of the rings -/

/-- The points of the ring of the open Hopf link of sign `ε`. -/
def ringSet (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun τ => (upX ε τ, upY τ, τ)) '' Icc (3 / 4 : ℝ) (251 / 256) ∪
    (fun τ => (downX τ, downY τ, τ)) '' Icc (3 / 4 : ℝ) (251 / 256) ∪
    (lowArc '' Icc 0 1 ∪ highArc '' Icc 0 1)

/-- The points of the loop or of one of the rings at the start. -/
def startSet : Option (Fin 3) → Set (ℝ × ℝ × ℝ)
  | none => {p | UnknotLoop.OnLoop p ∧ IsOuter p} ∪
      ⋃ j, strandCurve j (startProfile j) '' Icc 0 1
  | some j => piece j '' ringSet (linkSign j)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem IsRingElem.mem_ringSet {ε : ℝ} {p v n : ℝ × ℝ × ℝ} (h : IsRingElem ε p v n) :
    p ∈ ringSet ε := by
  rcases h with ⟨s, hs, a, -, b, -, e, h⟩ | ⟨s, hs, a, -, b, -, e, h⟩ |
    ⟨s, hs, a, -, b, -, e, h⟩ | ⟨s, hs, a, -, b, -, e, h⟩ <;>
    simp only [Prod.mk.injEq] at h <;> rw [h.1]
  · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
  · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
  · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
  · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem exists_isRingElem {ε : ℝ} {p : ℝ × ℝ × ℝ} (h : p ∈ ringSet ε) :
    ∃ v n, IsRingElem ε p v n := by
  rcases h with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact ⟨_, _, Or.inl ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩⟩
  · exact ⟨_, _, Or.inr (Or.inl ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩)⟩
  · exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩))⟩
  · exact ⟨_, _, Or.inr (Or.inr (Or.inr ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩))⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem isClosed_startSet (k : Option (Fin 3)) : IsClosed (startSet k) := by
  rcases k with _ | j
  · have harc : Continuous arcHeight := contDiff_arcHeight.continuous
    have hss : Continuous (smoothStep (1 / 3 : ℝ) (2 / 3)) := (contDiff_smoothStep _ _).continuous
    have h1 := UnknotLoop.contDiff_crossOffset.continuous
    have h2 := UnknotLoop.contDiff_crossSide.continuous
    have hloop : {p | UnknotLoop.OnLoop p} = UnknotLoop.lowPoint '' Icc 0 1 ∪
        UnknotLoop.highPoint '' Icc 0 1 ∪
        (UnknotLoop.midPoint 1 '' Icc (1 / 2) (7 / 8) ∪
          UnknotLoop.midPoint (-1) '' Icc (1 / 2) (7 / 8)) := by
      ext p
      constructor
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, hz, ε, (rfl | rfl), rfl⟩)
        · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
        · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
        · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
        · exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
      · rintro ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact Or.inl ⟨s, hs, rfl⟩
        · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
        · exact Or.inr (Or.inr ⟨z, hz, 1, Or.inl rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨z, hz, -1, Or.inr rfl, rfl⟩)
    refine IsClosed.union (IsClosed.inter ?_ ?_) (isClosed_iUnion_of_finite fun j =>
      (isCompact_Icc.image ?_).isClosed)
    · show IsClosed {p | UnknotLoop.OnLoop p}
      rw [hloop]
      refine ((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union
        ((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)) |>.isClosed <;>
        first
          | (unfold UnknotLoop.lowPoint; fun_prop)
          | (unfold UnknotLoop.highPoint; fun_prop)
          | (unfold UnknotLoop.midPoint; fun_prop)
    · exact (isClosed_le continuous_snd.snd continuous_const).union
        ((isClosed_le continuous_const continuous_snd.snd).union
          (isClosed_le continuous_const continuous_snd.fst))
    · exact (contDiff_strandCurve j ((contDiff_strandX _).prodMk contDiff_strandY)).continuous
  · have harc : Continuous arcHeight := contDiff_arcHeight.continuous
    have hss : Continuous (smoothStep (1 / 3 : ℝ) (2 / 3)) := (contDiff_smoothStep _ _).continuous
    refine ((((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union
      ((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_))).image
        (contDiff_slab _ _ _ _).continuous).isClosed
    · exact (contDiff_upX _).continuous.prodMk (contDiff_upY.continuous.prodMk continuous_id)
    · exact contDiff_downX.continuous.prodMk (contDiff_downY.continuous.prodMk continuous_id)
    · unfold lowArc; fun_prop
    · unfold highArc; fun_prop

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The strand of a link rests at the two faces and stays in the square. -/
theorem startProfile_props (j : Fin 3) :
    (∀ τ, τ ≤ 0 ∨ 1 ≤ τ → startProfile j τ = (1 / 2, 1 / 2)) ∧
      ∀ τ, startProfile j τ ∈ openSquare := by
  have hm := isMove_straighten (ε := linkSign j) (by fin_cases j <;> simp [linkSign])
  have e : straightenStrand (linkSign j) 0 = startProfile j := by
    funext τ
    simp [straightenStrand, startProfile]
  exact ⟨fun τ hτ => e ▸ hm.strand_rest 0 τ hτ,
    fun τ => e ▸ hm.strand_mem 0 (left_mem_Icc.2 zero_le_one) τ⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ring of a link lies in the cube, away from the strand. -/
theorem ring_apart {j : Fin 3} {q v n : ℝ × ℝ × ℝ} (h : IsRingElem (linkSign j) q v n) :
    q ∈ openCube ∧ startProfile j q.2.2 ≠ (q.1, q.2.1) := by
  have hm := isMove_straighten (ε := linkSign j) (by fin_cases j <;> simp [linkSign])
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := hm.ring_mem 0 h0 q v n h
  have h2 := hm.ring_off_strand 0 h0 q v n h
  rw [hm.ring_zero] at h1 h2
  refine ⟨h1, ?_⟩
  simpa [straightenStrand, startProfile] using h2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem startSet_disjoint {p : ℝ × ℝ × ℝ} {k k' : Option (Fin 3)}
    (h : p ∈ startSet k) (h' : p ∈ startSet k') : k = k' := by
  have hring : ∀ j, p ∈ startSet (some j) → ∃ q v n, IsRingElem (linkSign j) q v n ∧
      p = piece j q ∧ p.2.1 < 1 / 2 ∧
        p.2.2 ∈ Ioo (slabBottom j) (slabBottom j + slabHeight j) := by
    rintro j ⟨q, hq, rfl⟩
    obtain ⟨v, n, hv⟩ := exists_isRingElem hq
    exact ⟨q, v, n, hv, rfl, piece_mem (ring_apart hv).1⟩
  have hLR : ∀ j, p ∈ startSet none → p ∈ startSet (some j) → False := by
    intro j hl hr
    obtain ⟨q, v, n, hv, e, hy, hz⟩ := hring j hr
    obtain ⟨hb1, hb2⟩ := slab_bounds j
    rcases hl with ⟨-, ho⟩ | hl
    · rcases ho with ho | ho | ho <;> linarith [hz.1, hz.2]
    · obtain ⟨i, τ, hτ, ei⟩ := mem_iUnion.1 hl
      by_cases hij : i = j
      · subst hij
        have := piece_injective i (ei.trans e)
        subst this
        exact (ring_apart hv).2 rfl
      · have hk := slabHeight_pos i
        have hpz : p.2.2 = slabHeight i * τ + slabBottom i := by rw [← ei]; rfl
        rcases slab_separate hij with h3 | h3 <;> nlinarith [hτ.1, hτ.2, hz.1, hz.2]
  rcases k with _ | i <;> rcases k' with _ | i'
  · rfl
  · exact (hLR i' h h').elim
  · exact (hLR i h' h).elim
  · obtain ⟨-, -, -, -, -, -, hz⟩ := hring i h
    obtain ⟨-, -, -, -, -, -, hz'⟩ := hring i' h'
    congr 1
    by_contra hne
    rcases slab_separate hne with h3 | h3 <;> linarith [hz.1, hz.2, hz'.1, hz'.2]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A path that stays in finitely many disjoint closed sets stays in one of them. -/
theorem exists_forall_mem_closed {ι E : Type*} [Finite ι] [TopologicalSpace E] {f : ℝ → E}
    (hf : Continuous f) {K : ι → Set E} (hK : ∀ i, IsClosed (K i))
    (hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i, f s ∈ K i)
    (hdis : ∀ p i i', p ∈ K i → p ∈ K i' → i = i') : ∃ i, ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ K i := by
  obtain ⟨i, hi⟩ := hcov 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨i, fun s hs => ?_⟩
  by_contra hne
  obtain ⟨i', hi'⟩ := hcov s hs
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc (f ⁻¹' K i)
    (⋃ k ∈ {k | k ≠ i}, f ⁻¹' K k) ((hK i).preimage hf)
    ((toFinite _).isClosed_biUnion fun k _ => (hK k).preimage hf)
    (fun x hx => by
      obtain ⟨k, hk⟩ := hcov x hx
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr (mem_biUnion hki hk))
    ⟨0, left_mem_Icc.2 zero_le_one, hi⟩
    ⟨s, hs, mem_biUnion (show i' ≠ i from fun e => hne (e ▸ hi')) hi'⟩
  obtain ⟨k, hki, hk⟩ := mem_iUnion₂.1 hx'
  exact hki (hdis _ _ _ hk hx)

/-- The lowest point of the cup of a ring is a point of the figure of its link. -/
theorem exists_lowArc_mem (V W : C) :
    (∃ z ∈ (openHopf V W).figure.1, z.1 = lowArc (1 / 2)) ∧
      ∃ z ∈ (openHopfInv V W).figure.1, z.1 = lowArc (1 / 2) := by
  have h0 : ∃ z ∈ (arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) W).1,
      z.1 = arc true 0 (1 / 2, 1 / 2) (1 / 2) :=
    ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  obtain ⟨w, hw, hw1⟩ := h0
  have e : squeeze true (squeeze false (Block.tube (fun _ => Block.rHalf)
      (arc true 0 (1 / 2, 1 / 2) (1 / 2)))) = lowArc (1 / 2) := by
    simp only [squeeze, Block.tube, level, arc, outward, lowArc, Block.rHalf, Block.app_rect]
    norm_num
    constructor <;> ring
  constructor <;> simp only [openHopf, openHopfInv, figure, arcsFigure_point, Figure.map_sup,
    Prod.fst_sup, Set.sup_eq_union, mem_union]
  all_goals exact ⟨_, Or.inr (Or.inl (Or.inr ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩)), by
    simp only [hw1, e]⟩

/-- The closure meets the loop and every ring. -/
theorem exists_mem_closure_startSet (V : C) (A : Fin 3 → C) (k : Option (Fin 3)) :
    ∃ z ∈ (threeLinks V A).closure.figure.1, z.1 ∈ startSet k := by
  rw [figure_closure]
  rcases k with _ | j
  · refine ⟨_, Or.inl ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩,
      rfl⟩, Or.inl ⟨Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, Or.inl ?_⟩⟩
    · simp only [squeeze, arc, UnknotLoop.lowPoint, level, outward]
      norm_num
    · simp only [squeeze, arc, level, outward, arcHeight_half]
      norm_num
  · simp only [squeeze_false_eq_slab, squeeze_true_eq_slab, tube_lHalf_eq_slab, map_slab_map_slab,
      threeLinks, figure, Figure.map_sup, Prod.fst_sup, Set.sup_eq_union, mem_union]
    have hp : piece j (lowArc (1 / 2)) ∈ startSet (some j) :=
      ⟨_, Or.inr (Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩), rfl⟩
    fin_cases j
    · obtain ⟨w, hw, hw1⟩ := (exists_lowArc_mem V (A 0)).1
      refine ⟨_, Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨w, hw, rfl⟩)))), ?_⟩
      convert hp using 1
      simp only [hw1]
      norm_num [piece, slab, slabHeight, slabBottom]
    · obtain ⟨w, hw, hw1⟩ := (exists_lowArc_mem V (A 1)).1
      refine ⟨_, Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨w, hw, rfl⟩))))), ?_⟩
      convert hp using 1
      simp only [hw1]
      norm_num [piece, slab, slabHeight, slabBottom]
    · obtain ⟨w, hw, hw1⟩ := (exists_lowArc_mem V (A 2)).2
      refine ⟨_, Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨w, hw, rfl⟩))))), ?_⟩
      convert hp using 1
      simp only [hw1]
      norm_num [piece, slab, slabHeight, slabBottom]

/-! ### The first stage -/

/-- **The closure of the three links is a stage**: its figure is the one of framed closed curves
on the loop and on the rings, each coloured by the colour of its place, and every place is met. -/
theorem exists_stage_closure (V : C) (A : Fin 3 → C) :
    ∃ (m : ℕ) (γ ν : Fin m → ℝ → ℝ × ℝ × ℝ) (kind : Fin m → Option (Fin 3))
      (h : IsStage γ kind startProfile (fun j => IsRingElem (linkSign j)) γ ν),
      (Diagram.ofLoops h.system fun r => stageColour V A (kind r)).figure =
        (threeLinks V A).closure.figure ∧ ∀ k, ∃ r, kind r = k := by
  obtain ⟨D, hD⟩ : ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (threeLinks V A).closure.figure := isDrawn_closure_threeLinks V A
  have hnc : D.figure.2 = ∅ := by
    rw [hD]
    exact figure_closure_snd _ (figure_threeLinks_snd V A)
  obtain ⟨m, γ, ν, hsys, col, hfig⟩ := D.exists_ofLoops_figure_eq hnc
  rw [hD] at hfig
  -- the element of a parameter
  have helem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ k, γ r s ∈ startSet k ∧ col r = stageColour V A k ∧
      (k = none → IsSlabLoopPoint startProfile (γ r s) (deriv (γ r) s) (ν r s)) ∧
        ∀ j, k = some j → IsSlabRingPoint j (IsRingElem (linkSign j)) (γ r s) (deriv (γ r) s)
          (ν r s) := by
    intro r s hs
    have hmem : ((γ r s, deriv (γ r) s, ν r s, col r) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ (threeLinks V A).closure.figure.1 := by
      rw [← hfig, Diagram.figure_ofLoops]
      exact mem_iUnion.2 ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, by simp⟩
    rcases mem_closure_cases hmem with ⟨h1, h2, h3⟩ | ⟨j, w, hw, e⟩
    · exact ⟨none, Or.inl ⟨h1.1.onLoop, h2⟩, h3, fun _ => Or.inl ⟨h1, h2⟩, fun j hj => by
        simp at hj⟩
    · simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      rw [e1, e2, e3]
      rcases slab_cases hw with ⟨⟨τ, hτ, a, ha, b, hb, c, f1, f2, f3⟩, f4⟩ | ⟨hring, f4⟩
      · refine ⟨none, Or.inr (mem_iUnion.2 ⟨j, τ, hτ, f1.symm⟩), e4.trans f4, fun _ =>
          Or.inr ⟨j, τ, hτ, a, ha, b, hb, c, f1, f2, f3⟩, fun i hi => by simp at hi⟩
      · refine ⟨some j, ⟨w.1, hring.mem_ringSet, rfl⟩, e4.trans f4, fun h => by simp at h,
          fun i hi => ?_⟩
        obtain rfl := Option.some.inj hi
        exact ⟨w.1, w.2.1, w.2.2.1, hring, (ring_apart hring).1, rfl, 1, one_pos, 1, one_pos,
          0, by rw [one_smul], by rw [one_smul, zero_smul, add_zero]⟩
  -- the place of a curve
  have hkind : ∀ r, ∃ k, col r = stageColour V A k ∧
      (k = none → ∀ s, IsSlabLoopPoint startProfile (γ r s) (deriv (γ r) s) (ν r s)) ∧
        ∀ j, k = some j → ∀ s, IsSlabRingPoint j (IsRingElem (linkSign j)) (γ r s)
          (deriv (γ r) s) (ν r s) := by
    intro r
    obtain ⟨k, hk⟩ := exists_forall_mem_closed (hsys.strand_contDiff r).continuous
      isClosed_startSet (fun s hs => by
        obtain ⟨k, hk, -⟩ := helem r s hs
        exact ⟨k, hk⟩) fun p i i' h h' => startSet_disjoint h h'
    have hfr : ∀ s, ∃ u ∈ Icc (0 : ℝ) 1, γ r u = γ r s ∧ deriv (γ r) u = deriv (γ r) s ∧
        ν r u = ν r s := fun s => by
      refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_, ?_, ?_⟩
      · simpa using (hsys.periodic r).1.sub_int_mul_eq (x := s) ⌊s⌋
      · simpa using (UnknotLoop.periodic_deriv (hsys.periodic r).1).sub_int_mul_eq (x := s) ⌊s⌋
      · simpa using (hsys.periodic r).2.sub_int_mul_eq (x := s) ⌊s⌋
    have hat : ∀ s, col r = stageColour V A k ∧
        (k = none → IsSlabLoopPoint startProfile (γ r s) (deriv (γ r) s) (ν r s)) ∧
          ∀ j, k = some j → IsSlabRingPoint j (IsRingElem (linkSign j)) (γ r s) (deriv (γ r) s)
            (ν r s) := fun s => by
      obtain ⟨u, hu, e1, e2, e3⟩ := hfr s
      obtain ⟨k', hk', hrest⟩ := helem r u hu
      rw [startSet_disjoint hk' (hk u hu), e1, e2, e3] at hrest
      exact hrest
    exact ⟨k, (hat 0).1, fun h s => (hat s).2.1 h, fun j h s => (hat s).2.2 j h⟩
  choose kind hcol hloop hringk using hkind
  have hst : IsStage γ kind startProfile (fun j => IsRingElem (linkSign j)) γ ν :=
    { system := hsys
      profile := fun j => ⟨(contDiff_strandX _).prodMk contDiff_strandY,
        startProfile_props j⟩
      loop := fun r hr s => ⟨hloop r hr s, rfl, Iff.rfl, fun _ => rfl⟩
      ring := fun r j hj s => hringk r j hj s }
  refine ⟨m, γ, ν, kind, hst, ?_, fun k => ?_⟩
  · rw [show (fun r => stageColour V A (kind r)) = col from funext fun r => (hcol r).symm]
    exact hfig
  · obtain ⟨z, hz, hzk⟩ : ∃ z ∈ (threeLinks V A).closure.figure.1, z.1 ∈ startSet k :=
      exists_mem_closure_startSet V A k
    rw [← hfig, Diagram.figure_ofLoops] at hz
    obtain ⟨r, s, hs, a, -, b, -, e, rfl⟩ := mem_iUnion.1 hz
    refine ⟨r, startSet_disjoint (p := γ r s) ?_ hzk⟩
    rcases hk : kind r with _ | j
    · rcases hloop r hk s with ⟨h1, h2⟩ | ⟨i, τ, hτ, -, -, -, -, -, h1, -⟩
      · exact Or.inl ⟨h1.1.onLoop, h2⟩
      · exact Or.inr (mem_iUnion.2 ⟨i, τ, hτ, h1.symm⟩)
    · obtain ⟨q, u, w, hR, -, h1, -⟩ := hringk r j hk s
      exact ⟨q, hR.mem_ringSet, h1.symm⟩

end RibbonDiagramB.HopfRing

end
