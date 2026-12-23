/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LegGauge
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Turned
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookDegrees

/-!
# The labels of the rows at the two ends of a cut book

The vertices of the row are points of the boundary.  When the legs and circles at the two ends of a
cut book have given labels, a gauge at these vertices gives the tree of the edges of the row these
labels at the start and, read through the monodromy, at the end.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.IsRowLabelledAt`: a row with labels.
* `DefectTQFT.SurgeryHQFT.OpenBook.vertexPt`: a vertex of the row in the plane without the slots.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.deg_rowPath_leg`, `deg_rowPath_halves`: the row by legs and
  circles.
* `DefectTQFT.SurgeryHQFT.OpenBook.exists_rowGauge`: the gauge.
* `DefectTQFT.SurgeryHQFT.OpenBook.exists_gauge_isRowLabelledAt`: the gauge from the meridians.
-/

open Complex (I)
open Set Braid

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open Stages TetraSystem
open Model (Vertex slitDir straighten position mid peak)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {G : Type w'} [Group G]

variable (w) in
/-- **A row with labels**: on a tree of its edges, each read from its lower end, the labels of
the slots and of the circles, or one. -/
structure IsRowLabelledAt (η : PathDegree (punctured n) G) (t d : Fin n → G) : Prop where
  /-- The edge from the bottom to the left end of a slit has the label of the slot. -/
  leg : ∀ k, η.deg (rowPath w (.inl (k, false)) 0 1) = t k
  /-- The lower half of a slit has the degree one. -/
  lower : ∀ k, η.deg (rowPath w (.inl (k, false)) 1 2) = 1
  /-- The upper half of a slit has the label of its circle. -/
  upper : ∀ k, η.deg (rowPath w (.inl (k, true)) 0 1) = d k
  /-- The sides of the rim but the last have the degree one. -/
  rim : ∀ j : Fin 6, j ≠ 5 → η.deg (rowPath w (boundEdge n (.inl j)).1
    ((boundEdge n (.inl j)).2.succAbove 0) ((boundEdge n (.inl j)).2.succAbove 1)) = 1

/-- A vertex of the row in the plane without the slots. -/
def vertexPt (v : Vertex n) : punctured n :=
  ⟨rowPoint v, page_subset_punctured (rowPoint_mem_page v)⟩

theorem rowPath_vertex (x : Index n) (a : Fin 3) :
    (⟨(bookSchedule w).tri 0 (number n x) (stdSimplex.vertex a),
      page_subset_punctured (Subtype.prop _)⟩ : punctured n) =
        vertexPt (row x (turnover (rowClockwise x) a)) :=
  Subtype.ext (coe_tri_zero_vertex w x a)

/-- A gauge on an edge of the row. -/
theorem deg_rowPath_gauge {N : Type} [TopologicalSpace N] (ρ : PathDegree N G)
    (f : C(punctured n, N)) (m : N → G) (x : Index n) (a b : Fin 3) :
    ((ρ.gauge m).comap f).deg (rowPath w x a b) =
      (m (f (vertexPt (row x (turnover (rowClockwise x) a)))))⁻¹ *
        (ρ.comap f).deg (rowPath w x a b) *
        m (f (vertexPt (row x (turnover (rowClockwise x) b)))) := by
  rw [← rowPath_vertex (w := w), ← rowPath_vertex (w := w)]
  rfl

theorem im_vertexPt_bottom : (vertexPt (n := n) .bottom : ℂ).im < 0 := by
  obtain ⟨c, e, hc⟩ := exists_im_straighten (n := n) (position (slotCentres n) .bottom)
  show (straighten n _).im < 0
  rw [e]
  have : (position (slotCentres n) (.bottom : Vertex n)).im < 0 := by
    simp [position]; linarith [Model.one_lt_peak n]
  exact mul_neg_of_pos_of_neg (hc this.ne) this

/-- The straight path from the bottom to the base point. -/
def bottomPath (n : ℕ) : Path (vertexPt (n := n) .bottom) (basePt n) :=
  straightBelow _ _ im_vertexPt_bottom (by simp [basePt])

/-- **The leg of a row by the leg of the slot.** -/
theorem deg_rowPath_leg (η : PathDegree (punctured n) G) (k : Fin n) :
    η.deg (rowPath w (.inl (k, false)) 0 1) =
      η.deg (bottomPath n) * η.deg (leg k) * η.deg (quarterPath k) := by
  rw [← η.deg_trans, ← η.deg_trans]
  refine η.deg_eq_of_starConvex (s := {z | z.im < 0})
    ((convex_halfSpace_im_lt 0).starConvex (x := -I) (by simp))
    (fun z hz => mem_punctured_of_im_ne (ne_of_lt hz)) _ _ ?_ ?_ (im_rowPath_leg w k) fun s => ?_
  · exact (rowPath_vertex (.inl (k, false)) 0).trans
      (congrArg vertexPt (by simp [row, rowClockwise, turnover, Equiv.swap_apply_def]))
  · refine (rowPath_vertex (.inl (k, false)) 1).trans (Subtype.ext ?_)
    rw [show (row (.inl (k, false)) (turnover (rowClockwise (.inl (k, false))) 1) : Vertex n)
      = bif false then .rightEnd k else .leftEnd k by simp [row, rowClockwise, turnover]]
    exact rowPoint_end k false
  · have hq : ∀ {a b : punctured n} (ha : (a : ℂ).im < 0) (hb : (b : ℂ).im < 0) (u : unitInterval),
        (straightBelow a b ha hb u : ℂ).im < 0 := fun ha hb u => straight_mem_of_im_neg ha hb u
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · exact hq _ _ _
      · exact hq _ _ _
    · exact hq _ _ _

/-- **The halves of a slit of a row enclose the hole.** -/
theorem deg_rowPath_halves (η : PathDegree (punctured n) G) (k : Fin n) :
    η.deg (quarterPath k) * (η.deg (rowPath w (.inl (k, true)) 0 1) *
        (η.deg (rowPath w (.inl (k, false)) 1 2))⁻¹) * (η.deg (quarterPath k))⁻¹ =
      η.deg (arcLeft k) * η.deg (arcRight k) := by
  have hu₀ := (coe_tri_zero_vertex w (.inl (k, true)) 0).trans
    (show _ = (k.val : ℂ) + endOffset false from rowPoint_end k false)
  have hu₁ := (coe_tri_zero_vertex w (.inl (k, true)) 1).trans
    (show _ = (k.val : ℂ) + endOffset true from rowPoint_end k true)
  have hl₀ := (coe_tri_zero_vertex w (.inl (k, false)) 1).trans
    (show _ = (k.val : ℂ) + endOffset false from rowPoint_end k false)
  have hl₁ := (coe_tri_zero_vertex w (.inl (k, false)) 2).trans
    (show _ = (k.val : ℂ) + endOffset true from rowPoint_end k true)
  let u : Path (endPt k false) (endPt k true) :=
    (rowPath w (.inl (k, true)) 0 1).cast (Subtype.ext hu₀.symm) (Subtype.ext hu₁.symm)
  let l : Path (endPt k false) (endPt k true) :=
    (rowPath w (.inl (k, false)) 1 2).cast (Subtype.ext hl₀.symm) (Subtype.ext hl₁.symm)
  have key := deg_halves η k u l (fun s => ?_) fun s => ?_
  · rw [← η.deg_eq_of_apply_eq u (rowPath w (.inl (k, true)) 0 1) fun _ => rfl,
      ← η.deg_eq_of_apply_eq l (rowPath w (.inl (k, false)) 1 2) fun _ => rfl, key]
    group
  · obtain ⟨y, hy, hn, e⟩ := coe_rowPath_arc w k true s
    exact e.symm ▸ upper_mem_rayless k hy hn
  · obtain ⟨y, hy, hn, e⟩ := coe_rowPath_arc w k false s
    exact e.symm ▸ lower_mem_rayless k hy hn

/-- A side of the rim runs on the circle of the disc. -/
theorem norm_rowPath_rim (j : Fin 6) (s : unitInterval) :
    ‖(rowPath w (boundEdge n (.inl j)).1 ((boundEdge n (.inl j)).2.succAbove 0)
      ((boundEdge n (.inl j)).2.succAbove 1) s : ℂ) + 9‖ = (n : ℝ) + 9 := by
  set x := (boundEdge n (.inl j)).1
  set a := (boundEdge n (.inl j)).2.succAbove 0
  set b := (boundEdge n (.inl j)).2.succAbove 1
  have hst := (bookSchedule w).isStage_start (Nat.zero_le _)
  set T := after (rowTable n) ((bookFlips w).take 0)
  show ‖(((bookSchedule w).tri 0 (number n x) (edgeCurve a b s) : page n) : ℂ) + 9‖ = _
  have hT : T (number n x) = rowTable n (number n x) := by simp [T, after_nil]
  have hw := weight_edgeCurve T (number n x) a b s
  obtain ⟨e, he, hab⟩ : ∃ e ∈ Model.rimEdges n,
      ((T (number n x)).1 a = e.1 ∧ (T (number n x)).1 b = e.2) ∨
        ((T (number n x)).1 a = e.2 ∧ (T (number n x)).1 b = e.1) := by
    refine ⟨Model.rimPair n j, ?_, ?_⟩
    · fin_cases j <;> simp [Model.rimPair, Model.rimEdges]
    · rw [hT, show (rowTable n (number n x)).1 = fun l => row x (turnover (rowClockwise x) l) by
        rw [rowTable_number]; rfl]
      fin_cases j <;> simp [x, a, b, boundEdge, turnover, rowClockwise, row, Fin.succAbove,
        gapLeft, gapRight, Model.rimPair, Model.rimEdges, Equiv.swap_apply_def]
  have hq : Model.OnEdge (fun i => anticlockwise (T i)) (number n x)
      (stdSimplex.map (turnover (T (number n x)).2) (edgeCurve a b s)) e.1 e.2 := by
    show _ + _ = (1 : ℝ)
    rw [hw, hw]
    have hne : e.1 ≠ e.2 := Model.ne_of_mem_rimEdges he
    have h1 := stdSimplex.add_eq_one (stdSimplexHomeomorphUnitInterval.symm s)
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, hne, hne.symm] <;> linarith
  have hc : Model.centres (bookWord w) ((bookSchedule w).depth 0) = slotCentres n :=
    funext fun l => by simp [Model.centres, slotCentres, (bookSchedule w).depth_zero,
      Braid.strand_zero]
  have h := (bookSchedule w).motion_tri (Nat.zero_le _) (number n x) (edgeCurve a b s)
  rw [(bookSchedule w).motion_zero] at h
  simp only at h
  rw [h, Model.stage_apply, Model.stagePoint, turnInv_of_nonpos _ (bookSchedule w).depth_zero.le]
  exact (Model.Triangulates.lift_of_rim hst he hq).2

variable {R : Set (page n)} {C : Set (Fin n)}

/-- Near a hole the end, read through the monodromy, is the start at the slot before. -/
theorem pageBack_near {p q : punctured n} {k : Fin n} {v : ℂ} (hv₀ : v ≠ 0) (hv : ‖v‖ ≤ 1 / 20)
    (hp : (p : ℂ) = (strandPerm w k).val + v) (hq : (q : ℂ) = k.val + v) :
    pageBack w R p = pageFront w R q := by
  have hv' : ‖((1 / 20 / ‖v‖ : ℝ) : ℂ) * v‖ = 1 / 20 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv₀)]
  have e : pageMonodromy w (toPage n q) = toPage n p := Subtype.ext <| by
    rw [coe_pageMonodromy_slot (coe_toPage_of_near k hv₀ hv hq) (by rw [hv']; norm_num),
      coe_toPage_of_near _ hv₀ hv hp]
  show cutQuot w R ((pageMonodromyHomeo w).symm (toPage n p), _) = cutQuot w R (toPage n q, _)
  rw [← e, show (pageMonodromyHomeo w).symm (pageMonodromy w (toPage n q)) = toPage n q from
    (pageMonodromyHomeo w).symm_apply_apply _]
  exact cutQuot_collapse (fun h => slot_add_notMem_pageInterior k hv'
    (coe_toPage_of_near k hv₀ hv hq ▸ h)) _ _

/-- Near a hole out of the cut the start is the start at the slot before. -/
theorem pageFront_near (hR : InBand R C) {p q : punctured n} {k : Fin n} {v : ℂ} (hv₀ : v ≠ 0)
    (hv : ‖v‖ ≤ 1 / 20) (hk : strandPerm w k ∉ C) (hp : (p : ℂ) = (strandPerm w k).val + v)
    (hq : (q : ℂ) = k.val + v) : pageFront w R p = pageFront w R q := by
  refine Eq.trans ?_ (pageBack_near hv₀ hv hp hq)
  refine ((cutQuot_eq_iff w R).2 (.rel _ _ (Or.inl ⟨rfl, rfl, pageMonodromy_symm_apply w _,
    notMem_of_near_slot hR hk ?_⟩))).symm
  refine (Complex.abs_re_le_norm ((toPage n p : ℂ) - (strandPerm w k).val)).trans' ?_ |>.trans ?_
  · simp
  · rw [coe_toPage_of_near _ hv₀ hv hp, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv₀)]
    norm_num

/-- A point of the circle of the disc is out of a cut in the band. -/
theorem notMem_of_norm_eq (hR : InBand R C) {p : page n}
    (hp : ‖(p : ℂ) + 9‖ = (n : ℝ) + 9) : p ∉ R := fun h => by
  obtain ⟨him, j, -, hj⟩ := hR p h
  have hj' : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  obtain ⟨a, b⟩ := abs_le.1 hj
  exact (norm_add_nine_lt_of_safe (n := n) (p := (p : ℂ)) (by linarith)
    (by linarith [(j.val.cast_nonneg : (0 : ℝ) ≤ (j.val : ℝ))]) (by linarith)).ne hp

/-- The quarter from the bottom of a hole, from its centre. -/
def quarterOffset (s : unitInterval) : ℂ :=
  (1 - (s : ℝ) : ℂ) * (((-1 / 20 : ℝ) : ℂ) * I) + (s : ℂ) * endOffset false

theorem quarterOffset_spec (s : unitInterval) :
    quarterOffset s ≠ 0 ∧ ‖quarterOffset s‖ ≤ 1 / 20 := by
  constructor
  · intro e
    have := congrArg Complex.im e
    simp [quarterOffset, endOffset, slitDir] at this
    nlinarith [s.2.1, s.2.2]
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    rw [norm_endOffset, Complex.norm_I, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg s.2.1,
      Real.norm_of_nonneg (by linarith [s.2.2]), show ‖(-1 / 20 : ℝ)‖ = 1 / 20 by norm_num]
    linarith

theorem coe_quarterPath (k : Fin n) (s : unitInterval) :
    (quarterPath k s : ℂ) = k.val + quarterOffset s := by
  refine (straight_apply _ _ _ s).trans ?_
  show (1 - (s : ℝ) : ℂ) * (_ + _) + (s : ℂ) * (_ + _) = _
  rw [quarterOffset]
  ring

/-- The lower half of a slit sits alike at every hole. -/
theorem exists_lower_offset (k k' : Fin n) (s : unitInterval) : ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ ≤ 1 / 20 ∧
    (rowPath w (.inl (k, false)) 1 2 s : ℂ) = k.val + v ∧
    (rowPath w (.inl (k', false)) 1 2 s : ℂ) = k'.val + v := by
  obtain ⟨y, hy₀, hy, e⟩ := coe_rowPath_arc w k false s
  obtain ⟨y', hy₀', hy', e'⟩ := coe_rowPath_arc w k' false s
  simp only [cond_false] at hy hy' e e'
  refine ⟨_, fun h0 => by rw [h0, norm_zero] at hy; norm_num at hy, hy.le, e, e'.trans ?_⟩
  rw [norm_mul, Model.norm_slitDir, one_mul, Complex.norm_def] at hy hy'
  have hsq := congrArg (· ^ 2) (hy.trans hy'.symm)
  simp only [Real.sq_sqrt (Complex.normSq_nonneg _)] at hsq
  simp [Complex.normSq_apply] at hsq
  rw [show y' = y by nlinarith]

variable (ρ : PathDegree (CutBook w R) G) (hR : InBand R C) (hC : HolesInCut R C)

include hR in
theorem deg_bottomPath_back (hn : 0 < n) :
    (ρ.comap (pageBack w R)).deg (bottomPath n) = (ρ.comap (pageFront w R)).deg (bottomPath n) := by
  have hre : (vertexPt (n := n) .bottom : ℂ).re = mid n := by
    show (straighten n _).re = _
    simp [straighten, Model.radialMove, position]
  have hnorm : ‖(vertexPt (n := n) .bottom : ℂ) + 9‖ = (n : ℝ) + 9 := norm_rowPoint_rimPair 3
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have him : (vertexPt (n := n) .bottom : ℂ).im ≤ -1 := by
    have h := im_vertexPt_bottom (n := n)
    have hsq : Complex.normSq ((vertexPt (n := n) .bottom : ℂ) + 9) = ((n : ℝ) + 9) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]
    simp [Complex.normSq_apply, hre, mid] at hsq
    nlinarith
  have him' : ∀ s, (bottomPath n s : ℂ).im ≤ -1 := fun s => by
    show ((1 - (s : ℝ) : ℂ) * (vertexPt (n := n) .bottom : ℂ) + (s : ℂ) * (-I)).im ≤ -1
    simp
    nlinarith [s.2.1, s.2.2]
  have hpage : ∀ s, (bottomPath n s : ℂ) ∈ page n := fun s => by
    refine ⟨?_, fun j => le_trans ?_ (Complex.abs_im_le_norm _)⟩
    · have h₁ : ‖-I + (9 : ℂ)‖ ≤ n + 9 := by
        rw [Complex.norm_def, Real.sqrt_le_iff]
        simp [Complex.normSq_apply]
        constructor <;> nlinarith
      show ‖(1 - (s : ℝ) : ℂ) * (vertexPt (n := n) .bottom : ℂ) + (s : ℂ) * (-I) + 9‖ ≤ _
      rw [show (1 - (s : ℝ) : ℂ) * (vertexPt (n := n) .bottom : ℂ) + (s : ℂ) * (-I) + 9 =
          ((1 - s : ℝ) : ℂ) * ((vertexPt (n := n) .bottom : ℂ) + 9) +
            ((s : ℝ) : ℂ) * (-I + 9) by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [s.2.2]), Real.norm_of_nonneg s.2.1, hnorm]
      nlinarith [s.2.1, s.2.2]
    · simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
      linarith [neg_le_abs (bottomPath n s : ℂ).im, him' s]
  exact deg_back_eq_front ρ _ hpage fun s => notMem_of_im_le hR ((him' s).trans (by norm_num))

/-- The boundary vertices of the row: the corners of the rim and the ends of the slits. -/
def boundVertex : Fin 6 ⊕ (Fin n × Bool) → Vertex n :=
  Sum.elim (fun j => (Model.rimPair n j).1) fun z => bif z.2 then .rightEnd z.1 else .leftEnd z.1

theorem coe_vertexPt_end (k : Fin n) (b : Bool) :
    (vertexPt (boundVertex (.inr (k, b))) : ℂ) = k.val + endOffset b :=
  rowPoint_end k b

include hC in
/-- **Vertices that are one in the cut book** are a corner of the rim or like ends of slits of one
chain. -/
theorem boundVertex_factors {α : Type*} {val : Fin 6 ⊕ (Fin n × Bool) → α}
    (hval : ∀ b, IsChainMap w C fun k => val (.inr (k, b))) :
    Function.FactorsThrough val fun z => pageFront w R (vertexPt (boundVertex z)) := by
  intro z z' e
  have hpage : ∀ z, (vertexPt (boundVertex (n := n) z) : ℂ) ∈ page n := fun _ => rowPoint_mem_page _
  simp only [pageFront_of_mem (hpage _)] at e
  have rimFix : ∀ {p q : page n}, ‖(p : ℂ) + 9‖ = (n : ℝ) + 9 → Reach w R p q → q = p := by
    rintro p q hp ⟨i, rfl, -⟩
    exact Function.iterate_fixed (pageMonodromy_rim w hp) i
  -- a point on the rim is equal only to itself
  have rim : ∀ {p q : page n}, ‖(p : ℂ) + 9‖ = (n : ℝ) + 9 →
      cutQuot w R (p, ⟨0, le_rfl, zero_le_one⟩) = cutQuot w R (q, ⟨0, le_rfl, zero_le_one⟩) →
      q = p := fun {p q} hp e => by
    rcases (eqvGen_glueOff_iff w R).1 ((cutQuot_eq_iff w R).1 e) with e | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, -, r | r⟩
    · exact (Prod.mk.inj e).1.symm
    · exact absurd h zero_ne_one
    · exact absurd h zero_ne_one
    · exact rimFix hp r
    · obtain ⟨i, e', -⟩ := r
      exact ((pageMonodromy_injective w).iterate i
        ((Function.iterate_fixed (pageMonodromy_rim w hp) i).trans e'.symm)).symm
  rcases z with j | ⟨k, b⟩
  · have h := rim (p := ⟨_, hpage (.inl j)⟩) (norm_rowPoint_rimPair j) e
    have hv := rowPoint_injective (congrArg Subtype.val h).symm
    rcases z' with j' | ⟨k', b'⟩
    · fin_cases j <;> fin_cases j' <;> simp [boundVertex, Model.rimPair, Model.rimEdges] at hv ⊢
    · fin_cases j <;> cases b' <;> simp [boundVertex, Model.rimPair, Model.rimEdges] at hv
  · rcases z' with j' | ⟨k', b'⟩
    · have h := rim (p := ⟨_, hpage (.inl j')⟩) (norm_rowPoint_rimPair j') e.symm
      exact absurd (norm_rowPoint_rimPair j')
        (show ‖rowPoint (boundVertex (n := n) (.inl j')) + 9‖ ≠ _ by
          rw [← show rowPoint (boundVertex (.inr (k, b))) = rowPoint (boundVertex (.inl j')) from
            congrArg Subtype.val h, show rowPoint (boundVertex (.inr (k, b))) = _ from
            coe_vertexPt_end k b]
          exact norm_slot_add_ne k (norm_endOffset b))
    · obtain ⟨hF, hb⟩ := eq_of_cutQuot_slot_eq hC (F := fun k => (val (.inr (k, false)),
          val (.inr (k, true)))) (fun l hl => Prod.ext (hval false l hl) (hval true l hl))
        (norm_endOffset b) (norm_endOffset b') (p := ⟨_, hpage (.inr (k, b))⟩)
        (q := ⟨_, hpage (.inr (k', b'))⟩) (coe_vertexPt_end k b) (coe_vertexPt_end k' b') e
      obtain rfl := endOffset_injective hb
      cases b
      exacts [congrArg Prod.fst hF, congrArg Prod.snd hF]

include hR hC in
/-- **A gauge gives the rows at the two ends the labels of their legs and circles.** -/
theorem exists_rowGauge {T B D : Fin n → G}
    (hT : ∀ k, (ρ.comap (pageFront w R)).deg (leg k) = T k)
    (hB : ∀ k, (ρ.comap (pageBack w R)).deg (leg k) = B k)
    (hD : ∀ k, (ρ.comap (pageFront w R)).deg (arcLeft k) *
      (ρ.comap (pageFront w R)).deg (arcRight k) = D k) :
    ∃ m : CutBook w R → G,
      IsRowLabelledAt w ((ρ.gauge m).comap (pageFront w R)) T D ∧
      (IsRowLabelledAt w ((ρ.gauge m).comap (pageBack w R)) B
        fun j => D ((strandPerm w).symm j)) ∧
      m (pageFront w R (vertexPt .bottom)) = (ρ.comap (pageFront w R)).deg (bottomPath n) := by
  classical
  set η := ρ.comap (pageFront w R)
  set η' := ρ.comap (pageBack w R)
  set σ := strandPerm w
  let edge : Fin 6 → PathDegree (punctured n) G → G := fun j θ =>
    θ.deg (rowPath w (boundEdge n (.inl j)).1 ((boundEdge n (.inl j)).2.succAbove 0)
      ((boundEdge n (.inl j)).2.succAbove 1))
  set A : Fin n → G := fun k => η.deg (quarterPath k)
  set L : Fin n → G := fun k => η.deg (rowPath w (.inl (k, false)) 1 2)
  have hAσ : ∀ k, η'.deg (quarterPath (σ k)) = A k := fun k => by
    simp only [A, η, η', PathDegree.comap_deg]
    exact ρ.deg_eq_of_apply_eq _ _ fun s => pageBack_near (quarterOffset_spec s).1
      (quarterOffset_spec s).2 (coe_quarterPath _ s) (coe_quarterPath _ s)
  have hLσ : ∀ k, η'.deg (rowPath w (.inl (σ k, false)) 1 2) = L k := fun k => by
    simp only [L, η, η', PathDegree.comap_deg]
    exact ρ.deg_eq_of_apply_eq _ _ fun s => by
      obtain ⟨v, hv₀, hv, e, e'⟩ := exists_lower_offset (w := w) (σ k) k s
      exact pageBack_near hv₀ hv e e'
  have hA : IsChainMap w C A := fun k hk => by
    simp only [A, η, PathDegree.comap_deg]
    exact ρ.deg_eq_of_apply_eq _ _ fun s => pageFront_near hR (quarterOffset_spec s).1
      (quarterOffset_spec s).2 hk (coe_quarterPath _ s) (coe_quarterPath _ s)
  have hL : IsChainMap w C L := fun k hk => by
    simp only [L, η, PathDegree.comap_deg]
    exact ρ.deg_eq_of_apply_eq _ _ fun s => by
      obtain ⟨v, hv₀, hv, e, e'⟩ := exists_lower_offset (w := w) (σ k) k s
      exact pageFront_near hR hv₀ hv hk e e'
  set β := η.deg (bottomPath n)
  let mD : G := (edge 2 η)⁻¹ * β
  let mR : G := (edge 3 η)⁻¹ * β
  let val : Fin 6 ⊕ (Fin n × Bool) → G :=
    Sum.elim ![(edge 0 η)⁻¹ * ((edge 1 η)⁻¹ * mD), (edge 1 η)⁻¹ * mD, mD, β, mR,
      (edge 4 η)⁻¹ * mR] fun z => bif z.2 then (L z.1)⁻¹ * (A z.1)⁻¹ else (A z.1)⁻¹
  let m : CutBook w R → G :=
    Function.extend (fun z => pageFront w R (vertexPt (boundVertex z))) val 1
  have hm : ∀ z, m (pageFront w R (vertexPt (boundVertex z))) = val z := fun z =>
    (boundVertex_factors hC fun b k hk => by
      cases b <;> simp only [val, Sum.elim_inr, cond_false, cond_true, hA k hk, hL k hk])
      |>.extend_apply 1 z
  have hrimOut : ∀ (j : Fin 6) s, (⟨rowPath w (boundEdge n (.inl j)).1
      ((boundEdge n (.inl j)).2.succAbove 0) ((boundEdge n (.inl j)).2.succAbove 1) s,
      ((bookSchedule w).tri 0 _ _).2⟩ : page n) ∉ R := fun j s =>
    notMem_of_norm_eq hR (norm_rowPath_rim j s)
  have hmrim' : ∀ j : Fin 6, m (pageBack w R (vertexPt (boundVertex (n := n) (.inl j)))) =
      val (.inl j) := fun j => by
    rw [pageBack_eq_pageFront (p := vertexPt (boundVertex (n := n) (.inl j)))
      (rowPoint_mem_page _) (notMem_of_norm_eq hR (norm_rowPoint_rimPair j)), hm]
  have hmend' : ∀ (k : Fin n) b,
      m (pageBack w R (vertexPt (boundVertex (.inr (σ k, b))))) = val (.inr (k, b)) := fun k b => by
    rw [pageBack_near (q := vertexPt (boundVertex (.inr (k, b))))
      (v := endOffset b) (fun e => by simpa [e] using norm_endOffset b) (norm_endOffset b).le
      (coe_vertexPt_end _ b) (coe_vertexPt_end k b), hm]
  -- the gauged rows, given the values at their vertices
  have rimRow : ∀ (f : C(punctured n, CutBook w R)),
      (∀ j, m (f (vertexPt (boundVertex (n := n) (.inl j)))) = val (.inl j)) →
      (∀ j, edge j (ρ.comap f) = edge j η) → ∀ j : Fin 6, j ≠ 5 →
      edge j ((ρ.gauge m).comap f) = 1 := by
    intro f hf he j hj
    have hf' : ∀ i : Fin 6, m (f (vertexPt (Model.rimPair n i).1)) = val (.inl i) := hf
    simp only [edge] at he ⊢
    rw [deg_rowPath_gauge, he]
    fin_cases j
    · show (m (f (vertexPt .leftUp)))⁻¹ * edge 0 η * m (f (vertexPt .top)) = 1
      rw [show m (f (vertexPt .leftUp)) = _ from hf' 1, show m (f (vertexPt .top)) = _ from hf' 0]
      simp [val]
    · show (m (f (vertexPt .leftDown)))⁻¹ * edge 1 η * m (f (vertexPt .leftUp)) = 1
      rw [show m (f (vertexPt .leftDown)) = _ from hf' 2,
        show m (f (vertexPt .leftUp)) = _ from hf' 1]
      simp [val, mul_assoc]
    · show (m (f (vertexPt .bottom)))⁻¹ * edge 2 η * m (f (vertexPt .leftDown)) = 1
      rw [show m (f (vertexPt .bottom)) = _ from hf' 3,
        show m (f (vertexPt .leftDown)) = _ from hf' 2]
      simp [val, mD, mul_assoc]
    · show (m (f (vertexPt .bottom)))⁻¹ * edge 3 η *
        m (f (vertexPt (row (.inr (.inl (Fin.last n, false))) 1))) = 1
      rw [show row (.inr (.inl (Fin.last n, false))) 1 = (Vertex.rightDown : Vertex n) by
        simp [row, gapRight], show m (f (vertexPt .bottom)) = _ from hf' 3,
        show m (f (vertexPt .rightDown)) = _ from hf' 4]
      simp [val, mR, mul_assoc]
    · show (m (f (vertexPt .rightDown)))⁻¹ * edge 4 η * m (f (vertexPt .rightUp)) = 1
      rw [show m (f (vertexPt .rightDown)) = _ from hf' 4,
        show m (f (vertexPt .rightUp)) = _ from hf' 5]
      simp [val, mul_assoc]
    · exact absurd rfl hj
  have slotRow : ∀ (f : C(punctured n, CutBook w R)) (j k : Fin n) (t d : G),
      m (f (vertexPt .bottom)) = β → (∀ b, m (f (vertexPt (boundVertex (.inr (j, b))))) =
        val (.inr (k, b))) →
      (ρ.comap f).deg (bottomPath n) = β → (ρ.comap f).deg (leg j) = t →
      (ρ.comap f).deg (quarterPath j) = A k →
      (ρ.comap f).deg (rowPath w (.inl (j, false)) 1 2) = L k →
      (ρ.comap f).deg (arcLeft j) * (ρ.comap f).deg (arcRight j) = d →
      ((ρ.gauge m).comap f).deg (rowPath w (.inl (j, false)) 0 1) = t ∧
      ((ρ.gauge m).comap f).deg (rowPath w (.inl (j, false)) 1 2) = 1 ∧
      ((ρ.gauge m).comap f).deg (rowPath w (.inl (j, true)) 0 1) = d := by
    intro f j k t d hb he hβ ht hA' hL' hd
    have hleft : m (f (vertexPt (.leftEnd j))) = (A k)⁻¹ := he false
    have hright : m (f (vertexPt (.rightEnd j))) = (L k)⁻¹ * (A k)⁻¹ := he true
    refine ⟨?_, ?_, ?_⟩
    · rw [deg_rowPath_gauge, deg_rowPath_leg, hβ, ht, hA']
      simp only [row, rowClockwise, turnover, Bool.not_false, cond_true, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide)
          (show (0 : Fin 3) ≠ 2 by decide), Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [hb, hleft]
      group
    · rw [deg_rowPath_gauge, hL']
      show (m (f (vertexPt (.leftEnd j))))⁻¹ * L k * m (f (vertexPt (.rightEnd j))) = 1
      rw [hleft, hright]
      group
    · rw [deg_rowPath_gauge]
      show (m (f (vertexPt (.leftEnd j))))⁻¹ * _ * m (f (vertexPt (.rightEnd j))) = d
      rw [hleft, hright, ← hd, ← deg_rowPath_halves (w := w), hA', hL']
      group
  have front : ∀ k, _ := fun k => slotRow (pageFront w R) k k (T k) (D k) (hm (.inl 3))
    (fun b => hm (.inr (k, b))) rfl (hT k) rfl rfl (hD k)
  have back : ∀ k, _ := fun k => slotRow (pageBack w R) (σ k) k (B (σ k)) (D k) (hmrim' 3)
    (hmend' k) (deg_bottomPath_back ρ hR (Fin.pos k)) (hB _) (hAσ k) (hLσ k)
    ((circle_back ρ k).trans (hD k))
  refine ⟨m, ⟨fun k => (front k).1, fun k => (front k).2.1, fun k => (front k).2.2,
    rimRow _ (fun j => hm (.inl j)) fun _ => rfl⟩, ⟨fun j => ?_, fun j => ?_, fun j => ?_,
    rimRow _ hmrim' fun j => deg_back_eq_front ρ _ (fun s => ((bookSchedule w).tri 0 _ _).2)
      (hrimOut j)⟩, hm (.inl 3)⟩
  all_goals obtain ⟨k, rfl⟩ := σ.surjective j
  · exact (back k).1
  · exact (back k).2.1
  · show _ = D (σ.symm (σ k))
    rw [σ.symm_apply_apply]
    exact (back k).2.2

include hR hC in
/-- **A gauge gives the rows at the two ends the labels read on the meridians**, one at the
bottom up to the path to the base point. -/
theorem exists_gauge_isRowLabelledAt {T B D : Fin n → G}
    (hmer : ∀ a, (ρ.comap (pageFront w R)).deg (slotPath a (1 / 4) (by norm_num) le_rfl) =
      T a * D a * (T a)⁻¹)
    (hrow : wordRow (fun j => D ((strandPerm w).symm j)) w (List.ofFn fun j => (B j, j)) =
      List.ofFn fun k => (T k, strandPerm w k))
    (hpass : ∀ j ∉ C, B j = T j) :
    ∃ m : CutBook w R → G,
      IsRowLabelledAt w ((ρ.gauge m).comap (pageFront w R)) T D ∧
      (IsRowLabelledAt w ((ρ.gauge m).comap (pageBack w R)) B
        fun j => D ((strandPerm w).symm j)) ∧
      m (pageFront w R (vertexPt .bottom)) = (ρ.comap (pageFront w R)).deg (bottomPath n) := by
  obtain ⟨l, h₁, h₂, h₃, h₄, h₅⟩ := exists_legGauge ρ hR hC hmer hrow hpass
  obtain ⟨m, hm, hm', hm''⟩ := exists_rowGauge (ρ.gauge l) hR hC h₁ h₂ h₃
  rw [PathDegree.gauge_gauge] at hm hm'
  refine ⟨_, hm, hm', ?_⟩
  simp only [hm'', PathDegree.comap_deg, PathDegree.gauge_deg, h₄,
    h₅ (vertexPt .bottom) (rowPoint_mem_page _) (norm_rowPoint_rimPair 3), inv_one, one_mul,
    mul_one]

end DefectTQFT.SurgeryHQFT.OpenBook

end
