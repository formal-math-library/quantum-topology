/-
The flat graph of straight data in the sites of curves.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.LegSystem
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Graph

/-!
# The flat graph of a filling

A filling of the sites of curves by straight data is a flat graph on the surface: its coupons are
the rectangles of the data in their sites, its ribbons the continued curves and the inner ribbons
of the data, all of one colour.

## Main definitions

* `FieldTheoryResults.RTDefect.LegSystem.Filling.flatGraph`: the flat graph.

## Main results

* `FieldTheoryResults.RTDefect.LegSystem.Filling.coupon_flatGraph`,
  `FieldTheoryResults.RTDefect.LegSystem.Filling.legs_flatGraph`: its coupons and their legs.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT.RTDefect
open RibbonGraphB (level outward unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect.LegSystem.Filling

variable {F : BordismB.ClosedOrientedManifold 2} {E S : Type} {L : LegSystem F E S}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} (R : L.Filling A)

/-- The rectangles of all sites. -/
abbrev Block : Type :=
  Σ t, (R.data t).Coupon

/-- The pieces at a base of a rectangle. -/
def legPieces (c : R.Block) (top : Bool) : List R.Piece :=
  (if top then (R.data c.1).above c.2 else (R.data c.1).below c.2).map (Sigma.mk c.1)

/-- A rectangle in its site. -/
def blockSquare (c : R.Block) (q : ℝ × ℝ) : F.carrier :=
  L.site c.1 (((R.data c.1).rect c.2).1.1 +
      (((R.data c.1).rect c.2).1.2 - ((R.data c.1).rect c.2).1.1) * q.1,
    ((R.data c.1).rect c.2).2.1 + (((R.data c.1).rect c.2).2.2 - ((R.data c.1).rect c.2).2.1) * q.2)

/-- A piece at a base ends there in the column. -/
theorem legPieces_spec {c : R.Block} {top : Bool} {p : R.Piece} (hp : p ∈ R.legPieces c top) :
    p.1 = c.1 ∧
      (if !top then (R.pieceY p).2 else (R.pieceY p).1) =
        (if top then ((R.data c.1).rect c.2).2.2 else ((R.data c.1).rect c.2).2.1) ∧
      R.pieceX p ∈ Ioo ((R.data c.1).rect c.2).1.1 ((R.data c.1).rect c.2).1.2 ∧
      (if !top then (R.pieceY p).2 else (R.pieceY p).1) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  have hR := R.rect_mem c.1 c.2
  have hlt := ((R.data c.1).rect_mem c.2).2.2.2
  cases top <;>
    simp only [Bool.false_eq_true, if_false, if_true, Bool.not_true, Bool.not_false] at hr ⊢
  · obtain ⟨h1, h2⟩ := (R.data c.1).below_end c.2 r hr
    exact ⟨trivial, h1, h2, by rw [h1]; exact ⟨hR.1, hlt.trans hR.2⟩⟩
  · obtain ⟨h1, h2⟩ := (R.data c.1).above_end c.2 r hr
    exact ⟨trivial, h1, h2, by rw [h1]; exact ⟨hR.1.trans hlt, hR.2⟩⟩

/-- A piece is at one base of one rectangle. -/
theorem block_eq {c c' : R.Block} {top : Bool} {p : R.Piece} (hp : p ∈ R.legPieces c top)
    (hp' : p ∈ R.legPieces c' top) : c = c' := by
  obtain ⟨h1, h2, h3, -⟩ := R.legPieces_spec hp
  obtain ⟨h1', h2', h3', -⟩ := R.legPieces_spec hp'
  obtain ⟨t, d⟩ := c
  obtain ⟨t', d'⟩ := c'
  dsimp only at h1 h2 h3 h1' h2' h3'
  obtain rfl : t = t' := h1.symm.trans h1'
  by_contra hne
  have hl := ((R.data t).rect_mem d).2.2.2
  have hl' := ((R.data t).rect_mem d').2.2.2
  have he := h2.symm.trans h2'
  rcases (R.data t).rect_disjoint d d' (fun h => hne (h ▸ rfl)) with h | h | h | h
  · linarith [h3.2, h3'.1]
  · linarith [h3.1, h3'.2]
  all_goals cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at he <;> linarith

variable [Finite E] [Finite S]

/-- There are finitely many pieces. -/
instance : Finite R.Piece :=
  inferInstance

/-- The numbers of the ribbons. -/
def strandNo : R.Strand ≃ Fin (Nat.card R.Strand) :=
  Finite.equivFin _

/-- The numbers of the coupons. -/
def blockNo : R.Block ≃ Fin (Nat.card R.Block) :=
  Finite.equivFin _

/-- The legs at a base. -/
def legs (c : Fin (Nat.card R.Block)) (top : Bool) : List (Fin (Nat.card R.Strand) × Bool) :=
  (R.legPieces (R.blockNo.symm c) top).map fun p => (R.strandNo (R.strandOf p), !top)

/-- A leg is the ribbon of a piece at the base. -/
theorem mem_legs {c : Fin (Nat.card R.Block)} {top : Bool}
    {x : Fin (Nat.card R.Strand) × Bool} (hx : x ∈ R.legs c top) :
    ∃ p ∈ R.legPieces (R.blockNo.symm c) top, x = (R.strandNo (R.strandOf p), !top) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact ⟨p, hp, rfl⟩

/-- The graph of a filling. -/
def filledRibbonGraph : RibbonGraphB where
  ribbons := Nat.card R.Strand
  coupons := Nat.card R.Block
  dir _ := true
  annular _ := false
  legs := R.legs
  legs_nodup c top := by
    have hnd : (R.legPieces (R.blockNo.symm c) top).Nodup := by
      refine List.Nodup.map (fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 h).2) ?_
      cases top <;> simp only [Bool.false_eq_true, if_false, if_true]
      · exact ((R.data _).below_sorted _).imp fun h e => (e ▸ h).false
      · exact ((R.data _).above_sorted _).imp fun h e => (e ▸ h).false
    refine List.Nodup.map_on (fun p hp p' hp' h => ?_) hnd
    exact R.eq_of_strandOf_eq (!top) (R.legPieces_spec hp).2.2.2 (R.legPieces_spec hp').2.2.2
      (R.strandNo.injective (congrArg Prod.fst h))
  legs_disjoint c top c' top' hne x hx hx' := by
    obtain ⟨p, hp, rfl⟩ := R.mem_legs hx
    obtain ⟨p', hp', he⟩ := R.mem_legs hx'
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain rfl : top = top' := Bool.not_inj_iff.1 he2
    obtain rfl : p = p' := R.eq_of_strandOf_eq (!top) (R.legPieces_spec hp).2.2.2
      (R.legPieces_spec hp').2.2.2 (R.strandNo.injective he1)
    exact hne (Prod.ext (R.blockNo.symm.injective (R.block_eq hp hp')) rfl)
  annular_not_leg _ _ _ _ h := by simp at h

/-- All bases read as powers of the colour. -/
theorem baseColour_filled (c : Fin (Nat.card R.Block)) (top : Bool) [RightRigidCategory C] :
    R.filledRibbonGraph.baseColour (fun _ => A) c top = RibbonGraphB.tensorList
      ((if top then (R.data (R.blockNo.symm c).1).above (R.blockNo.symm c).2
        else (R.data (R.blockNo.symm c).1).below (R.blockNo.symm c).2).map fun _ => A) := by
  unfold RibbonGraphB.baseColour
  refine congrArg RibbonGraphB.tensorList ?_
  show (R.legs c top).map _ = _
  simp only [legs, legPieces, List.map_map]
  refine (List.map_map ..).trans (List.map_congr_left fun p _ => ?_)
  cases top <;> simp [RibbonGraphB.legColour, RibbonGraphB.upward, filledRibbonGraph]

variable [RightRigidCategory C]

/-- The colours of a filling. -/
def filledColouring : R.filledRibbonGraph.Colouring C where
  ribbon _ := A
  coupon c := eqToHom (R.baseColour_filled c false) ≫
    (R.data (R.blockNo.symm c).1).morph (R.blockNo.symm c).2 ≫
      eqToHom (R.baseColour_filled c true).symm

/-- The derivative of an affine map of the plane along the axes. -/
theorem hasFDerivAt_rect (l r b t : ℝ) (q : ℝ × ℝ) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => (l + (r - l) * q.1, b + (t - b) * q.2)) D q ∧
        ∀ v, D v = ((r - l) * v.1, (t - b) * v.2) :=
  ⟨_, ((hasFDerivAt_fst.const_mul (r - l)).const_add l).prodMk
    ((hasFDerivAt_snd.const_mul (t - b)).const_add b), fun v => by simp⟩

omit [Finite E] [Finite S] [RightRigidCategory C] in
/-- The derivative of a rectangle in its site. -/
theorem mfderiv_blockSquare (c : R.Block) (q v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (R.blockSquare c) q v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site c.1)
        (((R.data c.1).rect c.2).1.1 +
            (((R.data c.1).rect c.2).1.2 - ((R.data c.1).rect c.2).1.1) * q.1,
          ((R.data c.1).rect c.2).2.1 +
            (((R.data c.1).rect c.2).2.2 - ((R.data c.1).rect c.2).2.1) * q.2)
        ((((R.data c.1).rect c.2).1.2 - ((R.data c.1).rect c.2).1.1) * v.1,
          (((R.data c.1).rect c.2).2.2 - ((R.data c.1).rect c.2).2.1) * v.2) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_rect ((R.data c.1).rect c.2).1.1 ((R.data c.1).rect c.2).1.2
    ((R.data c.1).rect c.2).2.1 ((R.data c.1).rect c.2).2.2 q
  have h := ((L.site_smooth c.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    hD.hasMFDerivAt
  exact (DFunLike.congr_fun h.mfderiv v).trans (congrArg _ (hDv v))

omit [Finite E] [Finite S] [RightRigidCategory C] in
/-- A point of a rectangle in the column. -/
theorem blockSquare_coords (c : R.Block) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((R.data c.1).rect c.2).1.1 +
          (((R.data c.1).rect c.2).1.2 - ((R.data c.1).rect c.2).1.1) * q.1 ∈
        Icc ((R.data c.1).rect c.2).1.1 ((R.data c.1).rect c.2).1.2 ∧
      ((R.data c.1).rect c.2).2.1 +
          (((R.data c.1).rect c.2).2.2 - ((R.data c.1).rect c.2).2.1) * q.2 ∈
        Icc ((R.data c.1).rect c.2).2.1 ((R.data c.1).rect c.2).2.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := (R.data c.1).rect_mem c.2
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

omit [Finite E] [Finite S] [RightRigidCategory C] in
/-- Rectangles are smooth. -/
theorem contMDiff_blockSquare (c : R.Block) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (R.blockSquare c) :=
  (L.site_smooth c.1).comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff

/-- **The flat graph of a filling.** -/
def flatGraph : FlatGraph F C where
  graph := R.filledRibbonGraph
  colouring := R.filledColouring
  curve ρ := R.curveOf (R.strandNo.symm ρ)
  square c := R.blockSquare (R.blockNo.symm c)
  dir_eq _ := rfl
  annular_eq _ := rfl
  curve_smooth ρ := R.contMDiff_curveOf _
  curve_regular ρ _ hs := R.curveOf_regular _ hs
  square_smooth c := R.contMDiff_blockSquare _
  square_positive c q _ := by
    set b := R.blockNo.symm c
    obtain ⟨D, hD, hDv⟩ := hasFDerivAt_rect ((R.data b.1).rect b.2).1.1
      ((R.data b.1).rect b.2).1.2 ((R.data b.1).rect b.2).2.1 ((R.data b.1).rect b.2).2.2 q
    obtain ⟨-, h2, -, h4⟩ := (R.data b.1).rect_mem b.2
    refine (L.site_positive b.1 _).comp ?_ ((L.site_smooth b.1).mdifferentiableAt (by simp))
      hD.hasMFDerivAt.mdifferentiableAt
    have hf : 2 = Module.finrank ℝ (ℝ × ℝ) := by simp [Module.finrank_prod]
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hf.symm hf.symm
      (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) rfl rfl ?_
    have key : 0 < (Module.Basis.finTwoProd ℝ).det fun i => D (Module.Basis.finTwoProd ℝ i) := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply, hDv]
      exact mul_pos (sub_pos.2 h2) (sub_pos.2 h4)
    exact key.trans_eq (congrArg _ (funext fun i =>
      (DFunLike.congr_fun hD.hasMFDerivAt.mfderiv _).symm))
  curve_injective ρ ρ' s hs s' hs' h := by
    obtain ⟨h1, h2⟩ := R.curveOf_injective hs hs' h
    exact ⟨R.strandNo.symm.injective h1, h2⟩
  square_injective c c' q hq q' hq' h := by
    obtain ⟨⟨t, d⟩, rfl⟩ := R.blockNo.surjective c
    obtain ⟨⟨t', d'⟩, rfl⟩ := R.blockNo.surjective c'
    simp only [Equiv.symm_apply_apply] at h
    obtain ⟨a1, a2⟩ := R.blockSquare_coords ⟨t, d⟩ hq
    obtain ⟨b1, b2⟩ := R.blockSquare_coords ⟨t', d'⟩ hq'
    obtain ⟨rfl, he⟩ := L.site_injective _ _ _ _ h
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain rfl : d = d' := by
      by_contra hne
      rw [e1] at a1; rw [e2] at a2
      rcases (R.data t).rect_disjoint d d' hne with h | h | h | h <;>
        linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
    obtain ⟨-, h2, -, h4⟩ := (R.data t).rect_mem d
    exact ⟨rfl, Prod.ext (mul_left_cancel₀ (sub_pos.2 h2).ne' (add_left_cancel e1))
      (mul_left_cancel₀ (sub_pos.2 h4).ne' (add_left_cancel e2))⟩
  curve_square ρ c s hs q hq h := by
    obtain ⟨σ, rfl⟩ := R.strandNo.surjective ρ
    obtain ⟨⟨t, d⟩, rfl⟩ := R.blockNo.surjective c
    simp only [Equiv.symm_apply_apply] at h
    obtain ⟨a1, a2⟩ := R.blockSquare_coords ⟨t, d⟩ hq
    obtain ⟨hl, -, hr, hbt⟩ := (R.data t).rect_mem d
    have hR := R.rect_mem t d
    rcases R.point_cases σ hs with ⟨e, rfl, hm⟩ | ⟨⟨t', r⟩, rfl, hp, -⟩
    · exact absurd ((R.eventually_edgeCurve_core hm).self_of_nhds.symm.trans h)
        (core_ne_piecePoint hm ⟨⟨hl.le.trans a1.1, a1.2.trans hr.le⟩,
          by linarith [a2.1, hR.1], by linarith [a2.2, hR.2]⟩)
    rw [(R.curveOf_strandOf hp).1] at h
    obtain ⟨rfl, he⟩ := L.site_injective _ _ _ _ h
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain ⟨-, ⟨u1, u2⟩, -⟩ := R.time_mem hp
    dsimp only [pieceX, pieceY] at e1 e2 u1 u2
    have fin : ∀ top : Bool, r ∈ (if top then (R.data t').above d else (R.data t').below d) →
        R.time ⟨t', r⟩ s = (if top then ((R.data t').rect d).2.2 else ((R.data t').rect d).2.1) →
        ∃ e top', (R.strandNo (R.strandOf ⟨t', r⟩), e) ∈
            R.filledRibbonGraph.legs (R.blockNo ⟨t', d⟩) top' ∧
          s = level e ∧ q.2 = level top' := by
      intro top hr' hu
      have hmem : (⟨t', r⟩ : R.Piece) ∈ R.legPieces ⟨t', d⟩ top := List.mem_map_of_mem hr'
      obtain ⟨-, h2, -, h4⟩ := R.legPieces_spec hmem
      refine ⟨!top, top, ?_, ?_, ?_⟩
      · show _ ∈ R.legs _ _
        simp only [legs, Equiv.symm_apply_apply]
        exact List.mem_map_of_mem hmem
      · refine (R.strictMono_time _).injective (hu.trans ?_)
        rw [(R.time_level _ (!top) h4).2, h2]
      · have e2' := e2.symm.trans hu
        cases top <;> simp only [Bool.false_eq_true, if_false, if_true, level] at e2' ⊢
        · have : (((R.data t').rect d).2.2 - ((R.data t').rect d).2.1) * q.2 = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 hbt).ne'
        · have : (((R.data t').rect d).2.2 - ((R.data t').rect d).2.1) * (q.2 - 1) = 0 := by
            linarith
          linarith [(mul_eq_zero.1 this).resolve_left (sub_pos.2 hbt).ne']
    rcases (R.data t').apart r d with hm | hm | hm | hm | hm | hm
    · refine fin false hm (le_antisymm ?_ ?_)
      · exact u2.trans ((R.data t').below_end d r hm).1.le
      · rw [e2]; exact a2.1
    · refine fin true hm (le_antisymm ?_ ?_)
      · rw [e2]; exact a2.2
      · exact ((R.data t').above_end d r hm).1.symm.le.trans u1
    all_goals exfalso; linarith [a1.1, a1.2, a2.1, a2.2]
  legs_attached c top := by
    show ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧ List.Forall₂ _
      ((R.legPieces (R.blockNo.symm c) top).map fun p => (R.strandNo (R.strandOf p), !top)) xs
    generalize R.blockNo.symm c = b
    obtain ⟨t, d⟩ := b
    set l := ((R.data t).rect d).1.1
    set r₀ := ((R.data t).rect d).1.2
    obtain ⟨hl, hlr, hr, hbt⟩ := (R.data t).rect_mem d
    set rs := if top then (R.data t).above d else (R.data t).below d with hrs
    have hsorted : rs.Pairwise fun a b => (R.data t).place a < (R.data t).place b := by
      cases top <;> simp only [hrs, Bool.false_eq_true, if_false, if_true]
      exacts [(R.data t).below_sorted d, (R.data t).above_sorted d]
    refine ⟨rs.map fun r => ((R.data t).place r - l) / (r₀ - l), ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      exact hsorted.imp fun h => (div_lt_div_iff_of_pos_right (sub_pos.2 hlr)).2 (by linarith)
    · intro x hx
      obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, -, h3, -⟩ := R.legPieces_spec (c := ⟨t, d⟩) (top := top) (List.mem_map_of_mem hr')
      dsimp only [pieceX] at h3
      exact ⟨div_pos (by linarith [h3.1]) (sub_pos.2 hlr),
        (div_lt_one (sub_pos.2 hlr)).2 (by linarith [h3.2])⟩
    simp only [legPieces, List.map_map, ← hrs]
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun r hr' => ⟨rfl, ?_⟩))
    have hmem : (⟨t, r⟩ : R.Piece) ∈ R.legPieces ⟨t, d⟩ top := List.mem_map_of_mem hr'
    obtain ⟨-, h2, h3, h4⟩ := R.legPieces_spec hmem
    obtain ⟨hspan, htime⟩ := R.time_level _ (!top) h4
    rw [h2] at htime
    have hu : R.time ⟨t, r⟩ (level (!top)) ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) := by
      rw [htime, ← h2]; exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    obtain ⟨hpt, hev⟩ := R.curveOf_strandOf hspan
    have hq : ((((R.data t).place r - l) / (r₀ - l)) : ℝ) * (r₀ - l) = (R.data t).place r - l :=
      div_mul_cancel₀ _ (sub_pos.2 hlr).ne'
    have hbase : R.blockSquare ⟨t, d⟩ (((R.data t).place r - l) / (r₀ - l), level top) =
        L.site t ((R.data t).place r,
          if top then ((R.data t).rect d).2.2 else ((R.data t).rect d).2.1) := by
      refine congrArg (L.site t) (Prod.ext ?_ ?_)
      · show l + (r₀ - l) * _ = _
        rw [mul_comm, hq]; ring
      · cases top <;> simp [level]
    refine ⟨?_, 0, deriv (R.time ⟨t, r⟩) (level (!top)) /
      (((R.data t).rect d).2.2 - ((R.data t).rect d).2.1),
      div_pos ((R.time_facts _).2 _) (sub_pos.2 hbt), ?_⟩
    · rw [hpt, hbase, piecePoint, htime]
    · rw [(hev hu).mfderiv_eq]
      refine (R.mfderiv_piecePoint ⟨t, r⟩ (level (!top))).trans ?_
      dsimp only
      rw [R.mfderiv_blockSquare, R.mfderiv_blockSquare]
      set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site t) ((R.data t).place r,
          if top then ((R.data t).rect d).2.2 else ((R.data t).rect d).2.1) with hD
      have e1 : ∀ y, y = ((R.data t).place r,
          if top then ((R.data t).rect d).2.2 else ((R.data t).rect d).2.1) →
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site t) y : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = D :=
        fun y hy => by rw [hy]
      have hx : l + (r₀ - l) * (((R.data t).place r - l) / (r₀ - l)) = (R.data t).place r := by
        rw [mul_comm, hq]; ring
      have hy : ((R.data t).rect d).2.1 +
          (((R.data t).rect d).2.2 - ((R.data t).rect d).2.1) * level top =
            if top then ((R.data t).rect d).2.2 else ((R.data t).rect d).2.1 := by
        cases top <;> simp [level]
      rw [e1 (R.pieceX ⟨t, r⟩, R.time ⟨t, r⟩ (level (!top))) (Prod.ext rfl htime),
        e1 (_, _) (Prod.ext hx hy)]
      have key : ∀ (a c : ℝ) (w v : ℝ × ℝ), c ≠ 0 → v = ((0 : ℝ), c) →
          a • D ((0 : ℝ), (1 : ℝ)) = (0 : ℝ) • D w + (a / c) • D v := fun a c w v hc hv => by
        rw [zero_smul, zero_add, ← map_smul, ← map_smul, hv]
        exact congrArg D (Prod.ext (by simp) (by simp [hc]))
      exact key _ _ _ _ (sub_pos.2 hbt).ne' (by simp)
  attached ρ e := by
    obtain ⟨σ, rfl⟩ := R.strandNo.surjective ρ
    have found : ∀ p : R.Piece, R.strandOf p = σ →
        (if e then (R.pieceY p).2 else (R.pieceY p).1) ∈ Ioo (0 : ℝ) 1 →
        ∃ c top, (R.strandNo σ, e) ∈ R.filledRibbonGraph.legs c top := by
      intro p hσ hp
      obtain ⟨c, hc⟩ : ∃ c, p.2 ∈ (if !e then (R.data p.1).above c else (R.data p.1).below c) := by
        cases e <;> simp only [Bool.false_eq_true, if_false, if_true, Bool.not_true,
          Bool.not_false] at hp ⊢
        exacts [R.attached_start p.1 p.2 hp, R.attached_finish p.1 p.2 hp]
      refine ⟨R.blockNo ⟨p.1, c⟩, !e, ?_⟩
      show _ ∈ R.legs _ _
      simp only [legs, Equiv.symm_apply_apply]
      exact List.mem_map.2 ⟨p, List.mem_map.2 ⟨p.2, hc, rfl⟩, by simp [hσ]⟩
    rcases σ with x | q
    · refine found (R.endPiece x e) (R.endPiece_spec x e).1 ?_
      have hl := R.levels_line x e
      cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at hl ⊢
      exacts [hl.1, hl.2]
    · refine found q.1 (R.inner_spec q).1 ?_
      obtain ⟨h1, h2⟩ := R.levels_inner q.1 q.2
      cases e <;> simp only [Bool.false_eq_true, if_false, if_true]
      exacts [h1, h2]

/-- The coupons of a filling read as their data. -/
theorem coupon_flatGraph (c : Fin (Nat.card R.Block)) :
    Arrow.mk (R.flatGraph.colouring.coupon c) =
      Arrow.mk ((R.data (R.blockNo.symm c).1).morph (R.blockNo.symm c).2) :=
  arrowMk_conj_eqToHom _ _ _

/-- The legs of a coupon of a filling. -/
theorem legs_flatGraph (c : Fin (Nat.card R.Block)) (top : Bool) :
    R.flatGraph.graph.legs c top =
      (R.legPieces (R.blockNo.symm c) top).map fun p => (R.strandNo (R.strandOf p), !top) :=
  rfl

end FieldTheoryResults.RTDefect.LegSystem.Filling

end
