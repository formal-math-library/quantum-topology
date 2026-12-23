/-
A network at a bulk insertion of the disc.
-/
import Canon.DefectTQFT.FRS.Witnesses.OneFieldDisc

/-!
# The fragment of a bulk field on the disc

The disc with a bulk insertion at its centre, the germ upwards, has three coupons: below, the pair;
in the middle, the field; above, an edge which takes the outgoing ribbon of the field and the
second of the pair.  The ribbons of the two objects descend from the heights `±1` over the centre
to the field, framed sideways until they reach the slice.

## Main definitions

* `DefectTQFT.FRS.BulkFieldDisc.sheet`: the disc with the insertion.
* `DefectTQFT.FRS.BulkFieldDisc.network`: the network.

## Main results

* `DefectTQFT.FRS.BulkFieldDisc.isAssembled`: its fragments are put together by the rules.
* `DefectTQFT.FRS.BulkFieldDisc.isPlacedIn`: it is placed as prescribed in the region `t² ≤ 1`.
-/

open CategoryTheory MonoidalCategory MonObj Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.BulkFieldDisc

open DiscWitness SpiralDisc

/-- A pair of numbers as a point of the plane, shrunk by the factor ten. -/
def place (q : ℝ × ℝ) : Plane := !₂[q.1 / 10, q.2 / 10]

/-- The domain of the chart at the insertion. -/
def domain : Set (ℝ × ℝ) := Ioo (-3) 7 ×ˢ Ioo (-3) 7

/-- The chart at the insertion. -/
def chart (q : ℝ × ℝ) : Disc := toDisc (place q)

theorem isOpen_domain : IsOpen domain := isOpen_Ioo.prod isOpen_Ioo

theorem norm_place_lt {q : ℝ × ℝ} (hq : q ∈ domain) : ‖place q‖ < 1 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
  simp [Fin.sum_univ_two, place]
  nlinarith

theorem contDiff_place : ContDiff ℝ ∞ place :=
  contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [place] <;> fun_prop

/-- The derivative of a linear map of the plane is itself. -/
theorem fderiv_place (q v : ℝ × ℝ) : fderiv ℝ place q v = place v := by
  let L : ℝ × ℝ →ₗ[ℝ] Plane :=
    { toFun := place
      map_add' := fun x y => by ext i; fin_cases i <;> simp [place, add_div]
      map_smul' := fun a x => by ext i; fin_cases i <;> simp [place, mul_div_assoc] }
  exact DFunLike.congr_fun
    ((LinearMap.toContinuousLinearMap L).hasFDerivAt (x := q)).fderiv v

theorem place_injective : Function.Injective place := fun q q' h => by
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [place] at h0 h1
  exact Prod.ext h0 h1

theorem chart_injOn : InjOn chart domain := fun _ hq _ hq' h =>
  place_injective (toDisc_inj (norm_place_lt hq).le (norm_place_lt hq').le h)

theorem contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ chart domain :=
  contMDiffOn_toDisc_comp contDiff_place.contDiffOn fun _ h => (norm_place_lt h).le

theorem chart_interior {q : ℝ × ℝ} (hq : q ∈ domain) : chart q ∈ (𝓡∂ 2).interior Disc := by
  show toDisc (place q) ∈ _
  rw [ClosedBall.interior_eq, mem_ofPred_eq, val_toDisc (norm_place_lt hq).le]
  exact norm_place_lt hq

theorem mfderiv_chart {q : ℝ × ℝ} (hq : q ∈ domain) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) chart q v : EuclideanSpace ℝ (Fin 2)) =
      chartCoord (chart q) (place v) := by
  rw [← mfderivWithin_of_mem_nhds (isOpen_domain.mem_nhds hq)]
  exact (mfderivWithin_toDisc_comp contDiff_place (fun _ h => (norm_place_lt h).le) hq
    (isOpen_domain.uniqueDiffWithinAt hq) v).trans (congrArg (discVector _) (fderiv_place q v))

/-- The disc with the field `φ` at the centre, the germ upwards, and boundary condition `M`. -/
abbrev sheet {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    {A : C} [MonObj A] (M : Mod C A) (U V : C) (φ : bulkFields k A U V) : WorldSheet k A where
  carrier := Disc
  orientation := ClosedBall.orientation 2
  Bulk := Unit
  bulkPt _ := chart (0, 0)
  bulkPt_interior _ := chart_interior ⟨by norm_num, by norm_num⟩
  bulkPt_injective _ _ _ := rfl
  bulkVec _ := discVector _ (EuclideanSpace.single 1 1)
  bulkVec_ne_zero _ := discVector_ne_zero _ (by simp)
  bulkLeft _ := U
  bulkRight _ := V
  bulkField _ := φ.1
  bulkField_mem _ := φ.2
  Bdry := Empty
  bdryPt := Empty.elim
  bdryPt_boundary b := b.elim
  bdryPt_injective b := b.elim
  bdryVec b := b.elim
  bdryVec_ne_zero b := b.elim
  bdryVec_tangent b := b.elim
  bdryColour := Empty.elim
  bdrySource := Empty.elim
  bdryTarget := Empty.elim
  bdryField b := b.elim
  bdryField_mem b := b.elim
  segmentLabel _ := M
  isLocallyConstant_segmentLabel := IsLocallyConstant.const M
  segmentLabel_near b := b.elim

/-- The field takes three ribbons and sends one, the pair sends two, the edge takes two. -/
abbrev graph : RibbonGraphB where
  ribbons := 5
  coupons := 3
  dir _ := true
  annular _ := false
  legs c top :=
    if top then ![[(4, false)], [(2, false), (3, false)], []] c
    else ![[(0, true), (2, true), (1, true)], [], [(4, true), (3, true)]] c
  legs_nodup := by decide
  legs_disjoint := by unfold List.Disjoint; decide
  annular_not_leg _ _ _ _ h := by simp at h

/-- Where the projection of a ribbon starts, in the chart. -/
def start : Fin 5 → ℝ × ℝ := ![(0, 0), (0, 0), (2, -1), (9 / 2, -1), (2, 2)]

/-- The direction of the projection of a ribbon, in the chart. -/
def course : Fin 5 → ℝ × ℝ := ![(1, 1), (3, 1), (0, 2), (0, 4), (0, 1)]

/-- The side of the slice from which a ribbon descends. -/
def side : Fin 5 → ℝ := ![1, -1, 0, 0, 0]

/-- The projection of a ribbon, in the chart. -/
def path (r : Fin 5) (s : ℝ) : ℝ × ℝ :=
  ((start r).1 + (course r).1 * s, (start r).2 + (course r).2 * s)

/-- The height of a ribbon. -/
def height (r : Fin 5) (s : ℝ) : ℝ := side r * (1 - s) ^ 2

/-- The vertical part of a framing. -/
def rise (r : Fin 5) (s : ℝ) : ℝ := if side r = 0 then 1 else s

/-- The corners of the squares. -/
def corner : Fin 3 → ℝ × ℝ := ![(0, 1), (1, -2), (1, 3)]

/-- The squares, in the chart. -/
def square (c : Fin 3) (q : ℝ × ℝ) : ℝ × ℝ := ((corner c).1 + 4 * q.1, (corner c).2 + q.2)

theorem path_mem (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : path r s ∈ domain := by
  obtain ⟨h0, h1⟩ := hs
  fin_cases r <;> norm_num [path, start, course, domain] <;> grind

theorem square_mem (c : Fin 3) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    square c q ∈ domain := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  fin_cases c <;> norm_num [square, corner, domain] <;> grind

theorem square_inj {c c' : Fin 3} {q q' : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (hq' : q' ∈ RibbonGraphB.unitSquare) (h : square c q = square c' q') : c = c' ∧ q = q' := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  obtain ⟨⟨a0', a1'⟩, b0', b1'⟩ := hq'
  obtain rfl : c = c' := by
    fin_cases c <;> fin_cases c' <;> first
      | rfl
      | (exfalso; norm_num [square, corner] at h0 h1; linarith)
  simp only [square] at h0 h1
  exact ⟨rfl, Prod.ext (by linarith) (by linarith)⟩

theorem height_eq_zero {r : Fin 5} {s : ℝ} (h : height r s = 0) : side r = 0 ∨ s = 1 := by
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · right
    have := eq_zero_of_pow_eq_zero h
    linarith

/-- Distinct parameters give distinct points of the ribbons. -/
theorem strand_inj {r r' : Fin 5} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : path r s = path r' s') (ht : height r s = height r' s') : r = r' ∧ s = s' := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  have := hs.1; have := hs.2; have := hs'.1; have := hs'.2
  fin_cases r <;> fin_cases r'
  all_goals try norm_num [path, start, course] at h0
  all_goals try norm_num [path, start, course] at h1
  all_goals try norm_num [height, side] at ht
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | rfl
    | assumption
    | linarith
    | grind

/-- A ribbon meets a square only at the end by which it is attached. -/
theorem path_eq_square {r : Fin 5} {c : Fin 3} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ RibbonGraphB.unitSquare) (h : path r s = square c q) (ht : height r s = 0) :
    ∃ e top, (r, e) ∈ graph.legs c top ∧ s = RibbonGraphB.level e ∧
      q.2 = RibbonGraphB.level top := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  obtain ⟨s0, s1⟩ := hs
  rcases height_eq_zero ht with hz | rfl <;> fin_cases c <;> fin_cases r
  all_goals first
    | (exfalso; revert hz; norm_num [side]; done)
    | (norm_num [path, start, course, square, corner] at h0 h1)
  all_goals first
    | (exfalso; linarith)
    | (refine ⟨true, false, by decide, ?_, ?_⟩ <;> simp [RibbonGraphB.level] <;> linarith)
    | (refine ⟨false, true, by decide, ?_, ?_⟩ <;> simp [RibbonGraphB.level] <;> linarith)

theorem contDiff_path (r : Fin 5) : ContDiff ℝ ∞ (path r) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem contDiff_square (c : Fin 3) : ContDiff ℝ ∞ (square c) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_const.add contDiff_snd)

theorem fderiv_place_path (r : Fin 5) (s : ℝ) :
    fderiv ℝ (fun s => place (path r s)) s 1 = place (course r) := by
  have h : HasDerivAt (path r) (course r) s := by
    show HasDerivAt (fun x => ((start r).1 + (course r).1 * x, (start r).2 + (course r).2 * x)) _ _
    simpa using ((((hasDerivAt_id s).const_mul (course r).1).const_add (start r).1).prodMk
      (((hasDerivAt_id s).const_mul (course r).2).const_add (start r).2))
  rw [fderiv_apply_one_eq_deriv]
  have := ((contDiff_place.differentiable (by simp)) (path r s)).hasFDerivAt.comp_hasDerivAt s h
  rw [fderiv_place] at this
  exact this.deriv

theorem fderiv_place_square (c : Fin 3) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => place (square c q)) q v = place (4 * v.1, v.2) := by
  have h : HasDerivAt (fun t : ℝ => square c (q + t • v)) (4 * v.1, v.2) 0 := by
    simpa [square] using (((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).const_mul
      4).const_add (corner c).1).prodMk
      ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).const_add (corner c).2)
  have hd := ((contDiff_place.comp (contDiff_square c)).differentiable (by simp) q).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)).unique ?_
  have := ((contDiff_place.differentiable (by simp)) (square c q)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h (by simp)
  rwa [fderiv_place] at this

theorem norm_path (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖place (path r s)‖ ≤ 1 :=
  (norm_place_lt (path_mem r hs)).le

theorem norm_square (c : Fin 3) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    ‖place (square c q)‖ ≤ 1 :=
  (norm_place_lt (square_mem c hq)).le

/-- A ribbon. -/
def strand (r : Fin 5) (s : ℝ) : Disc × ℝ := (chart (path r s), height r s)

/-- A framing: sideways at the start of a column, vertical in the slice. -/
def framing (r : Fin 5) (s : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (chartCoord (chart (path r s)) (place (side r * (1 - s), 0)), rise r s)

theorem planeVector_zero (p : Disc) : planeVector p 0 = 0 := map_zero _

theorem framing_of_side {r : Fin 5} (hr : side r = 0) (s : ℝ) : framing r s = (0, 1) := by
  refine Prod.ext ?_ (if_pos hr)
  apply planeVector_injective (chart (path r s))
  show planeVector _ (discVector _ _) = planeVector _ 0
  rw [planeVector_discVector, hr, MulZeroClass.zero_mul]
  rw [planeVector_zero]; ext i; fin_cases i <;> simp [place]

theorem framing_one (r : Fin 5) : framing r 1 = (0, 1) := by
  refine Prod.ext ?_ (by simp [framing, rise])
  apply planeVector_injective (chart (path r 1))
  show planeVector _ (discVector _ _) = planeVector _ 0
  rw [planeVector_discVector, sub_self, MulZeroClass.mul_zero]
  rw [planeVector_zero]; ext i; fin_cases i <;> simp [place]

theorem contMDiffOn_strand (r : Fin 5) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (strand r) (Icc 0 1) :=
  (contMDiffOn_toDisc_comp (contDiff_place.comp (contDiff_path r)).contDiffOn
      fun _ h => norm_path r h).prodMk
    (contMDiffOn_iff_contDiffOn.2
      ((contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)).contDiffOn))

theorem continuousOn_framing (r : Fin 5) : ContinuousOn (fun s => (⟨strand r s, framing r s⟩ :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Disc × ℝ))) (Icc 0 1) := by
  have hT : ContinuousOn (tangentMapWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) chart domain)
      (Bundle.TotalSpace.proj ⁻¹' domain) :=
    contMDiffOn_chart.continuousOn_tangentMapWithin (by simp) isOpen_domain.uniqueMDiffOn
  have hv : Continuous fun s : ℝ => (⟨path r s, (side r * (1 - s), 0)⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      ((contDiff_path r).continuous.prodMk (by fun_prop))
  have h1 : ContinuousOn (fun s : ℝ => (⟨(strand r s).1, (framing r s).1⟩ :
      TangentBundle (𝓡∂ 2) Disc)) (Icc 0 1) := by
    refine (hT.comp hv.continuousOn fun s hs => path_mem r hs).congr fun s hs => ?_
    refine congrArg (Bundle.TotalSpace.mk (chart (path r s))) ?_
    rw [mfderivWithin_of_mem_nhds (isOpen_domain.mem_nhds (path_mem r hs))]
    exact (mfderiv_chart (path_mem r hs) _).symm
  have h2 : Continuous fun s : ℝ =>
      (⟨(strand r s).2, (framing r s).2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      ((show Continuous (height r) by unfold height; fun_prop).prodMk
        (show Continuous (rise r) by unfold rise; split <;> fun_prop))
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := Disc)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
    (h1.prodMk h2.continuousOn)

theorem curveVelocity_strand (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (strand r) s =
      (chartCoord (chart (path r s)) (place (course r)), -(2 * side r * (1 - s))) := by
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖place (path r x)‖ ≤ 1 := fun x h => norm_path r h
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs
  have hh : HasDerivAt (height r) (-(2 * side r * (1 - s))) s := by
    refine ((((hasDerivAt_id s).const_sub 1).pow 2).const_mul (side r)).congr_deriv ?_
    simp; ring
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => chart (path r s)) (Icc 0 1) s :=
    (contMDiffOn_toDisc_comp (contDiff_place.comp (contDiff_path r)).contDiffOn hb s
      hs).mdifferentiableWithinAt (by simp)
  unfold curveVelocity
  erw [(hd.hasMFDerivWithinAt.prodMk
    hh.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt).mfderivWithin hu.uniqueMDiffWithinAt]
  refine Prod.ext ?_ (by
    show (1 : ℝ) * -(2 * side r * (1 - s)) = _
    exact MulOneClass.one_mul _)
  exact (mfderivWithin_toDisc_comp (contDiff_place.comp (contDiff_path r)) hb hs hu 1).trans
    (congrArg (discVector _) (fderiv_place_path r s))

theorem framing_independent (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![curveVelocity (strand r) s, framing r s] := by
  erw [curveVelocity_strand r hs]
  rw [LinearIndependent.pair_iff]
  intro a b hab
  simp only [framing, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul] at hab
  obtain ⟨hh, hz⟩ := hab
  rw [chartCoord_combination] at hh
  have hp := congrArg (planeVector (chart (path r s))) hh
  erw [planeVector_discVector, planeVector_zero] at hp
  have h0 := congrArg (fun v : Plane => v 0) hp
  have h1 := congrArg (fun v : Plane => v 1) hp
  have := hs.1; have := hs.2
  fin_cases r <;> simp [place, course, side, rise] at h0 h1 hz ⊢ <;> grind

theorem squareDeriv_square (c : Fin 3) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (v : ℝ × ℝ) :
    squareDeriv (fun q => chart (square c q)) q v =
      chartCoord (chart (square c q)) (place (4 * v.1, v.2)) :=
  (mfderivWithin_toDisc_comp (contDiff_place.comp (contDiff_square c))
    (fun _ h => norm_square c h) hq
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq) v).trans
      (congrArg (discVector _) (fderiv_place_square c q v))

/-- A leg is attached where its end lies on the base and it runs across it. -/
theorem isAttachedAt_strand (r : Fin 5) (c : Fin 3) (e top : Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hne : e ≠ top)
    (hp : path r (RibbonGraphB.level e) = square c (x, RibbonGraphB.level top))
    (hh : side r = 0 ∨ e = true) (hy : 0 < (course r).2) :
    IsAttachedAt (strand r) (framing r) (fun q => chart (square c q)) e top x := by
  have hl : ∀ b : Bool, RibbonGraphB.level b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [RibbonGraphB.level]
  have hq : (x, RibbonGraphB.level top) ∈ RibbonGraphB.unitSquare := ⟨hx, hl top⟩
  have hflat : side r * (1 - RibbonGraphB.level e) = 0 := by
    rcases hh with h | rfl
    · simp [h]
    · simp [RibbonGraphB.level]
  refine ⟨?_, ⟨-RibbonGraphB.outward e * (course r).1 / 4, (course r).2, hy, ?_⟩, ?_⟩
  · refine Prod.ext (congrArg chart hp) ?_
    show side r * _ ^ 2 = 0
    rw [sq, ← _root_.mul_assoc, hflat, MulZeroClass.zero_mul]
  · rw [curveVelocity_strand r (hl e), squareDeriv_square c hq, squareDeriv_square c hq, hp,
      show -(2 * side r * (1 - RibbonGraphB.level e)) = 0 by linarith, Prod.smul_mk, smul_zero]
    refine Prod.ext ?_ rfl
    refine Eq.trans ?_ (chartCoord_combination _ _ _ _ _).symm
    have := chartCoord_combination (chart (square c (x, RibbonGraphB.level top)))
      (-RibbonGraphB.outward e) 0 (place (course r)) 0
    simp only [zero_smul, add_zero] at this
    rw [this]
    refine congrArg (chartCoord _) ?_
    ext i
    cases e <;> cases top <;> first
      | exact absurd rfl hne
      | (fin_cases i <;> simp [place, RibbonGraphB.outward] <;> ring)
  · rcases hh with h | rfl
    · exact framing_of_side h _
    · simpa [RibbonGraphB.level] using framing_one r

section Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] (M : Mod C A) (U V : C)
  (φ : bulkFields k A U V)

/-- The colours: the objects of the field on the columns, `A` elsewhere. -/
def colouring : graph.Colouring C where
  ribbon := ![U, V, A, A, A]
  coupon := fun
    | ⟨0, _⟩ => (α_ U A V).inv ≫ φ.1
    | ⟨1, _⟩ => pairMorphism A
    | ⟨2, _⟩ => edgeMorphism A

/-- The fragments. -/
def kindOf : Fin 3 → CouponKind (sheet M U V φ) := ![.bulkField (), .pair (), .edge]

/-- **The network at the bulk insertion.** -/
abbrev network : Network (sheet M U V φ) where
  graph := graph
  colouring := colouring U V φ
  kind := kindOf M U V φ
  strand := strand
  framing := framing
  plaque c q := chart (square c q)
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn := contMDiffOn_strand
  framing_continuousOn := continuousOn_framing
  framing_independent r _ hs := framing_independent r hs
  plaque_contMDiffOn c :=
    contMDiffOn_toDisc_comp (contDiff_place.comp (contDiff_square c)).contDiffOn
      fun _ h => norm_square c h
  plaque_interior c q hq := chart_interior (square_mem c hq)
  plaque_positive c q hq := by
    refine (isPositivePair_iff (chart (square c q)) _ _).2 ?_
    erw [squareDeriv_square c hq, squareDeriv_square c hq, planeVector_discVector,
      planeVector_discVector]
    norm_num [area, place]
  plaque_injective c c' q hq q' hq' h :=
    square_inj hq hq' (chart_injOn (square_mem c hq) (square_mem c' hq') h)
  strand_injective r r' s hs s' hs' h :=
    strand_inj hs hs' (chart_injOn (path_mem r hs) (path_mem r' hs') (congrArg Prod.fst h))
      (congrArg Prod.snd h)
  strand_plaque r c s hs q hq h :=
    path_eq_square hs hq (chart_injOn (path_mem r hs) (square_mem c hq) (congrArg Prod.fst h))
      (congrArg Prod.snd h)
  legs_attached c top := by
    fin_cases c <;> cases top
    case _ =>
      refine ⟨[1 / 4, 1 / 2, 3 / 4], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
        .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩ <;>
      refine isAttachedAt_strand _ _ true false (by norm_num) (by decide) ?_ (Or.inr rfl)
        (by simp [course]) <;>
      simp [path, start, course, square, corner, RibbonGraphB.level] <;> norm_num
    case _ =>
      refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
        .cons ?_ .nil⟩
      refine isAttachedAt_strand _ _ false true (by norm_num) (by decide) ?_ (Or.inl (by rfl))
        (by simp [course])
      simp [path, start, course, square, corner, RibbonGraphB.level]
      norm_num
    case _ =>
      exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil,
        fun _ hx => absurd hx List.not_mem_nil, List.Forall₂.nil⟩
    case _ =>
      refine ⟨[1 / 4, 7 / 8], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
        .cons ?_ (.cons ?_ .nil)⟩ <;>
      refine isAttachedAt_strand _ _ false true (by norm_num) (by decide) ?_ (Or.inl (by rfl))
        (by simp [course]) <;>
      simp [path, start, course, square, corner, RibbonGraphB.level] <;> norm_num
    case _ =>
      refine ⟨[1 / 4, 7 / 8], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
        .cons ?_ (.cons ?_ .nil)⟩ <;>
      refine isAttachedAt_strand _ _ true false (by norm_num) (by decide) ?_ (Or.inr rfl)
        (by simp [course]) <;>
      simp [path, start, course, square, corner, RibbonGraphB.level] <;> norm_num
    case _ =>
      exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil,
        fun _ hx => absurd hx List.not_mem_nil, List.Forall₂.nil⟩

theorem isVertical_iff {p : Unit} {above : Bool} {r : Fin 5} :
    (network M U V φ).IsVertical p above r ↔ r = if above then 0 else 1 := by
  constructor
  · rintro ⟨c, hc, hl⟩
    fin_cases c <;> simp [kindOf] at hc
    cases above <;> simp at hl ⊢ <;> exact hl.symm
  · rintro rfl
    exact ⟨0, rfl, by cases above <;> rfl⟩

theorem isPlanar_iff {r : Fin 5} : (network M U V φ).IsPlanar r ↔ side r = 0 := by
  constructor
  · intro h
    fin_cases r
    · exact absurd ((isVertical_iff M U V φ).2 rfl) (h () true)
    · exact absurd ((isVertical_iff M U V φ).2 rfl) (h () false)
    all_goals rfl
  · intro h p above hv
    obtain rfl := (isVertical_iff M U V φ).1 hv
    cases above <;> norm_num [side] at h

/-- The fragments are put together by the rules. -/
theorem isAssembled : (network M U V φ).IsAssembled := by
  refine ⟨fun c => ?_, fun _ => ⟨(0 : Fin 3), rfl, fun c hc => ?_⟩,
    fun _ => ⟨(1 : Fin 3), rfl, fun c hc => ?_⟩, fun b => b.elim, fun c i r h => ?_, ?_⟩
  · fin_cases c
    · exact ⟨[(0 : Fin 5), 2, 1], [4], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨[], [(2 : Fin 5), 3], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨[(4 : Fin 5), 3], [], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · fin_cases c <;> simp [kindOf] at hc ⊢
  · fin_cases c <;> simp [kindOf] at hc ⊢
  · have hE : ∀ r : Fin 5, (r, true) ∈ graph.legs 2 false →
        (network M U V φ).EndsAtEdge r := fun r hr => ⟨2, rfl, hr⟩
    fin_cases c
    · match i, h with
      | 0, h => exact hE r (by simp at h; subst h; decide)
      | n + 1, h => simp at h
    · match i, h with
      | 0, h => exact ⟨0, rfl, by simp at h ⊢; exact h⟩
      | 1, h => exact hE r (by simp at h; subst h; decide)
      | n + 2, h => simp at h
    · simp at h
  · intro r e
    have key : ∀ (r : Fin 5) (e : Bool), (¬ ∃ c top, (r, e) ∈ graph.legs c top) ↔
        e = false ∧ (r = 0 ∨ r = 1) := by decide
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨he, hr⟩ := (key r e).1 fun ⟨c, top, hc⟩ => h c top hc
      refine ⟨he, Or.inl ?_⟩
      rcases hr with rfl | rfl
      · exact ⟨(), true, (isVertical_iff M U V φ).2 rfl⟩
      · exact ⟨(), false, (isVertical_iff M U V φ).2 rfl⟩
    · rintro ⟨he, ⟨p, above, hv⟩ | ⟨b, -⟩⟩
      · refine ⟨rfl, fun c top hc => (key r e).2 ⟨he, ?_⟩ ⟨c, top, hc⟩⟩
        obtain rfl := (isVertical_iff M U V φ).1 hv
        cases above <;> simp
      · exact b.elim

/-- It is placed as prescribed in the region `t² ≤ 1`. -/
theorem isPlacedIn : (network M U V φ).IsPlacedIn fun _ => 1 := by
  refine ⟨fun r hr => ⟨fun s _ => ?_, fun s hs => chart_interior
      (path_mem r (Ioc_subset_Icc_self hs))⟩,
    fun r hr _ s _ => framing_of_side ((isPlanar_iff M U V φ).1 hr) s, fun b => b.elim,
    fun _ => chart, fun _ => domain, fun p p' h => absurd rfl h, fun p =>
    ⟨isOpen_domain, ?_, chart_injOn, contMDiffOn_chart, fun q hq => chart_interior hq,
      fun q hq => ?_, rfl, ⟨1 / 10, by norm_num, ?_⟩, fun c hc q hq => ?_, ?_⟩⟩
  · show side r * _ = 0
    rw [(isPlanar_iff M U V φ).1 hr, MulZeroClass.zero_mul]
  · rintro q ⟨⟨a0, a1⟩, b0, b1⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine (isPositivePair_iff (chart q) _ _).2 ?_
    erw [mfderiv_chart hq, mfderiv_chart hq, planeVector_discVector, planeVector_discVector]
    norm_num [area, place]
  · erw [mfderiv_chart (q := ((0 : ℝ), (0 : ℝ))) ⟨by norm_num, by norm_num⟩]
    have := chartCoord_combination (chart (0, 0)) (1 / 10) 0 (EuclideanSpace.single 1 1) 0
    simp only [zero_smul, add_zero] at this
    refine Eq.trans (congrArg (chartCoord _) ?_) this.symm
    ext i; fin_cases i <;> simp [place]
  · fin_cases c <;> simp [kindOf] at hc
    show chart (square 0 q) = _
    simp [square, corner]
  · intro above r hv
    obtain rfl := (isVertical_iff M U V φ).1 hv
    refine ⟨id, monotone_id.monotoneOn _, rfl, rfl, fun s _ => ?_, ?_, fun s hs => ?_,
      fun s hs => ⟨0, 1 - s, ?_, by linarith [hs.2], fun h => absurd h (by linarith [hs.2]),
        fun _ => rfl⟩⟩
    · cases above <;> simp [strand, path, start, course]
    · cases above <;> simp [strand, height, side]
    · have := hs.1; have := hs.2
      have hsq : 0 < (1 - s) ^ 2 := by positivity
      cases above <;> simp [strand, height, side] <;>
        refine ⟨hsq, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
    · have hd : ((if above then (1 : ℝ) else 3) * id s, id s) ∈ domain := by
        obtain ⟨h0, h1⟩ := hs
        cases above <;> exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith,
          by simp; linarith⟩
      rw [zero_smul, add_zero]
      erw [mfderiv_chart hd (1, 0)]
      have := chartCoord_combination (chart ((if above then (1 : ℝ) else 3) * id s, id s))
        ((if above then (1 : ℝ) else -1) * (1 - s)) 0 (place (1, 0)) 0
      simp only [zero_smul, add_zero] at this
      refine Eq.trans ?_ this.symm
      cases above <;> simp [framing, path, start, course, side] <;>
        (congr 1; ext i; fin_cases i <;> simp [place]; try ring)

end Network

end DefectTQFT.FRS.BulkFieldDisc

end
