/-
Two sites of fingers under the rows of the standard surface.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.RowFilling
import Canon.DGGPR.StateSpace.Proofs.Model.TopDisc
import Canon.DGGPR.StateSpace.Proofs.Presentation.SitePair

/-!
# The sites on the standard surface

The two halves of the segment for marks carry two sites of fingers of the standard surface without
marked points.  The surface under a finger at one of them is the surface with a row of two marks in
that half, and the surface under fingers at both is the surface with the evenly spread row of four.

## Main definitions

* `FieldTheoryResults.DGGPR.Shrink.half`: the shrinkings to the two halves.
* `FieldTheoryResults.DGGPR.rowSite`: the sites.
* `FieldTheoryResults.DGGPR.rowSitePair`: the pair of sites.

## Main results

* `FieldTheoryResults.DGGPR.marks_surface_rowSite`: the surface under a finger at one of the sites.
* `FieldTheoryResults.DGGPR.marks_double_rowSitePair`: the surface under fingers at both.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open BordismB RibbonGraphB Set Filter Function DGGPR
open DGGPR.Finger (squash E2 Site)
open DGGPR.StateSpace
open CGP (tubeWidth)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- The sign of the left half (`false`) and of the right one (`true`). -/
def halfSign (b : Bool) : ℝ := outward b

/-- The shrinkings to the two halves, the right one at `true`. -/
@[simps] def Shrink.half (b : Bool) : Shrink where
  scale := 3 / 5
  shift := 9 / 25 * halfSign b
  scale_pos := by norm_num
  abs_shift_le := by cases b <;> norm_num [halfSign, outward]

variable (g : ℕ)

/-- The row of a finger of colour `A`. -/
abbrev fingerRow {C : Type u} (A : C) : List (C × Bool) :=
  [(A, true), (A, false)]

/-- The centre of the disc of a half. -/
def halfCentre (b : Bool) : ℝ × ℝ :=
  (9 / 25 * halfSign b, 27 / 10)

/-- The stretch of a disc that puts the feet of a leg at a given depth. -/
def siteStretch (n : ℕ) : ℝ :=
  3 * √2 / tubeWidth n

theorem sqrt_ten_mem : √10 ∈ Ioo (3 : ℝ) (16 / 5) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

/-- The disc of a site among `n` discs. -/
@[simps] def siteDisc (n : ℕ) (b : Bool) : TopDisc where
  centre := halfCentre b
  wide := 9 / 50 * (√10 / 3)
  high := rowScale g * (√10 / 3)
  stretch := siteStretch n
  wide_pos := by positivity
  high_pos := mul_pos (rowScale_pos g) (by positivity)
  stretch_pos := div_pos (by positivity) (CGP.tubeWidth_pos _)
  abs_add_lt := by
    have := sqrt_ten_mem.2
    cases b <;> norm_num [halfCentre, halfSign, outward] <;> linarith
  abs_sub_add_lt := by
    have := sqrt_ten_mem.2
    have h1 := bendHeight_le g
    have h2 : DefectTQFT.HandlebodyModel.layer ≤ 1 := by
      rw [DefectTQFT.HandlebodyModel.layer]
      have hle : ∀ x, expNegInvGlue x ≤ 1 := fun x => by
        rcases le_or_gt x 0 with h | h
        · rw [expNegInvGlue.zero_of_nonpos h]
          exact zero_le_one
        · simp [expNegInvGlue, not_le.2 h, h.le]
      have he : Canon.HandlebodyProfile.edge ≤ 1 := hle _
      linarith [(Real.sqrt_le_one).2 he]
    have h3 : rowScale g ≤ 1 / 600 := by
      rw [rowScale]
      nlinarith [bendHeight_pos g, DefectTQFT.HandlebodyModel.layer_pos]
    norm_num [halfCentre]
    nlinarith [rowScale_pos g, sqrt_ten_mem.1]

/-- The small disc about a mark of a row of two in a half. -/
@[simps] def footDisc (b top : Bool) : TopDisc where
  centre := (9 / 25 * halfSign b + 9 / 50 * outward top, 27 / 10)
  wide := 1 / 100
  high := 1 / 100
  stretch := 1
  wide_pos := by norm_num
  high_pos := by norm_num
  stretch_pos := one_pos
  abs_add_lt := by cases b <;> cases top <;> norm_num [halfSign, outward]
  abs_sub_add_lt := by norm_num

variable {C : Type u}

/-- The mark of a half at the side `top`. -/
def halfMark (b : Bool) (A : C) (top : Bool) : MarkedPoint C (Handlebody.surface g) :=
  rowMark g (Shrink.half b) (fingerRow A) (if top then 1 else 0)

theorem rowSpot_half (b top : Bool) (A : C) :
    rowSpot (Shrink.half b) (fingerRow A).length (if top then 1 else 0) =
      (9 / 25 * halfSign b + 9 / 50 * outward top, 27 / 10) := by
  cases top <;>
    norm_num [rowSpot, Shrink.half, Handlebody.rowPlace, DGGPR.Spanning.legPlace, outward] <;> ring

theorem pt_halfMark (b : Bool) (A : C) (top : Bool) :
    (halfMark g b A top).pt = topPoint g (9 / 25 * halfSign b + 9 / 50 * outward top, 27 / 10) :=
  congrArg (topPoint g) (rowSpot_half b top A)

/-- The spot of a site. -/
def siteSpot (b : Bool) (A : C) : MarkedPoint C (Handlebody.surface g) where
  pt := topPoint g (halfCentre b)
  positive := true
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (halfCentre b) (0, -1)
  vec_ne_zero h := (neg_ne_zero.2 (one_ne_zero (α := ℝ))) <| congrArg Prod.snd
    (injective_mfderiv_topPoint g
      (by simpa [siteDisc_centre, TopDisc.place_zero] using (siteDisc g 0 b).place_mem 0)
      (h.trans (map_zero _).symm))
  colour := A

/-- The surface without marked points. -/
abbrev baseSurface : DecoratedSurface C :=
  DefectTQFT.HandlebodyModel.handleSurface g

/-! ### The feet of a disc of a site -/

theorem squash_site (n : ℕ) (w : E2) :
    siteStretch n • squash (tubeWidth n) w = (3 * √2) • squash 1 w := by
  rw [squash_eq (CGP.tubeWidth_pos _), squash_eq one_pos, smul_smul, smul_smul, siteStretch]
  congr 1
  have := (CGP.tubeWidth_pos n).ne'
  field_simp

theorem norm_legFoot (top : Bool) : ‖Site.legFoot top‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  cases top <;> simp [Site.legFoot, outward]

theorem place_siteDisc_foot (n : ℕ) (b top : Bool) :
    (siteDisc g n b).place (squash (tubeWidth n) (Site.legFoot top)) =
      (9 / 25 * halfSign b + 9 / 50 * outward top, 27 / 10) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hfoot : siteStretch n • squash (tubeWidth n) (Site.legFoot top) =
      (3 : ℝ) • Site.legFoot top := by
    rw [squash_site, squash_eq one_pos, norm_legFoot, one_mul, smul_smul,
      show (1 : ℝ) + 1 = 2 by norm_num]
    congr 1
    field_simp
  simp only [TopDisc.place, siteDisc_centre, siteDisc_wide, siteDisc_high, siteDisc_stretch,
    hfoot, squash_eq one_pos, norm_smul, mul_pow, norm_legFoot]
  norm_num
  constructor
  · simp [halfCentre, Site.legFoot]
    field_simp
  · simp [halfCentre, Site.legFoot]

theorem fderiv_siteDisc_foot (n : ℕ) (b top : Bool) :
    fderiv ℝ (fun w => (siteDisc g n b).place (squash (tubeWidth n) w)) (Site.legFoot top)
      (EuclideanSpace.single 0 1) = (0, -rowScale g) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  set e : E2 := EuclideanSpace.single 0 1
  have horth : ⟪Site.legFoot top, e⟫ = 0 := by
    simp [e, Site.legFoot, EuclideanSpace.inner_single_right]
  have hfoot : siteStretch n • squash (tubeWidth n) (Site.legFoot top) =
      (3 : ℝ) • Site.legFoot top := by
    rw [squash_site, squash_eq one_pos, norm_legFoot, one_mul, smul_smul,
      show (1 : ℝ) + 1 = 2 by norm_num]
    congr 1
    field_simp
  have hd := fderiv_comp (𝕜 := ℝ) (f := squash (tubeWidth n)) (g := (siteDisc g n b).place)
    (Site.legFoot top) ((siteDisc g n b).contDiff_place.differentiable (by simp) _)
    ((DGGPR.Finger.contDiff_squash _).differentiable (by simp) _)
  refine (congrArg (fun L => L e) hd).trans ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_squash_of_inner_eq_zero (CGP.tubeWidth_pos _) horth,
    norm_legFoot, TopDisc.fderiv_place, siteDisc_stretch, hfoot, map_smul, map_smul,
    fderiv_squash_of_inner_eq_zero one_pos (by rw [inner_smul_left, horth, mul_zero]),
    norm_smul, mul_pow, norm_legFoot]
  have hw := (CGP.tubeWidth_pos n).ne'
  norm_num [e, siteStretch]
  field_simp

/-! ### Sites -/

/-- The tubes of a site: one disc about its spot. -/
def rowTubes (b : Bool) (A : C) (h : (siteSpot g b A).pt ∉
    MarkedPoint.pt '' (baseSurface (C := C) g).marks) :
    MarkTubes ((baseSurface (C := C) g).withMark (siteSpot g b A) h) 1 where
  mark _ := siteSpot g b A
  mark_mem _ := mem_insert _ _
  exists_mark p hp := ⟨0, (hp.resolve_right (notMem_empty p)).symm⟩
  disc _ := (siteDisc g 1 b).map g
  injective_disc _ := (siteDisc g 1 b).injective_map g
  contMDiff_disc _ := (siteDisc g 1 b).contMDiff_map g
  preserves_disc _ v := (siteDisc g 1 b).preservesAt_map g v
  disc_zero _ := (siteDisc g 1 b).map_zero g
  eq_of_disc_eq _ _ _ _ _ := Subsingleton.elim _ _
  frameVec _ := (rowScale g * (√10 / 3) * siteStretch 1)⁻¹ • EuclideanSpace.single 0 1
  mfderiv_frameVec _ := by
    show @Eq E2 _ _
    refine ((siteDisc g 1 b).mfderiv_map g 0 _).trans ?_
    rw [(siteDisc g 1 b).fderiv_place, TopDisc.place_zero, smul_zero,
      fderiv_squash_of_inner_eq_zero one_pos (inner_zero_left _)]
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (halfCentre b) _ : E2) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (halfCentre b) (0, -1)
    congr 1
    have := rowScale_pos g
    have := (siteDisc g 1 b).stretch_pos
    simp at this ⊢
    field_simp
    rfl

/-- **The site of a half, of colour `A`.** -/
def rowSite (b : Bool) (A : C) : Site (baseSurface (C := C) g) where
  spot := siteSpot g b A
  notMem := by rintro ⟨_, ⟨⟩, -⟩
  count := 1
  tubes := rowTubes g b A _
  index := 0
  mark_index := rfl

theorem plane_rowSite (b : Bool) (A : C) (a : E2) :
    (rowSite g b A).plane a = (siteDisc g 1 b).map g (squash (tubeWidth 1) a) :=
  rfl

/-- A mark under a leg is the point of the top sheet with the framing of a row. -/
theorem eq_halfMark_of_plane {b : Bool} {n : ℕ} {A : C} {P : E2 → (Handlebody.surface g).carrier}
    (hP : P = fun a => (siteDisc g n b).map g (squash (tubeWidth n) a))
    {p : MarkedPoint C (Handlebody.surface g)} {top : Bool} (hpt : p.pt = P (Site.legFoot top))
    (hpos : p.positive = !top)
    (hvec : @Eq E2 p.vec (mfderiv (𝓡 2) (𝓡 2) P (Site.legFoot top) (EuclideanSpace.single 0 1)))
    (hcol : p.colour = A) : p = halfMark g b A top := by
  have e := place_siteDisc_foot g n b top
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
      (fun a => (siteDisc g n b).place (squash (tubeWidth n) a)) (Site.legFoot top) :=
    ((siteDisc g n b).contDiff_place.comp
      (DGGPR.Finger.contDiff_squash _)).contMDiff.mdifferentiableAt (by simp)
  refine MarkedPoint.ext_of ?_ ?_ ?_ ?_
  · rw [hpt, hP, pt_halfMark, ← e]
    rfl
  · cases top <;> simpa [halfMark, rowMark] using hpos
  · show @Eq E2 p.vec _
    rw [hvec, hP]
    have hc := mfderiv_comp (Site.legFoot top)
      (f := fun a => (siteDisc g n b).place (squash (tubeWidth n) a))
      ((contMDiffAt_topPoint g ((siteDisc g n b).place_mem _)).mdifferentiableAt (by simp)) hd
    refine (congrArg (fun L => (L (EuclideanSpace.single 0 1 : E2) : E2)) hc).trans ?_
    refine (congrArg (fun v => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g)
      ((siteDisc g n b).place (squash (tubeWidth n) (Site.legFoot top))) v : E2))
      ((congrArg (fun L => L (EuclideanSpace.single 0 1 : E2)) (mfderiv_eq_fderiv
        (f := fun a => (siteDisc g n b).place (squash (tubeWidth n) a)))).trans
        (fderiv_siteDisc_foot g n b top))).trans ?_
    rw [e, ← rowSpot_half b top A]
    rfl
  · cases top <;> exact hcol.trans rfl

theorem mark_rowSite (b : Bool) (A : C) (top : Bool) :
    (rowSite g b A).mark top = halfMark g b A top :=
  eq_halfMark_of_plane g (n := 1) rfl rfl rfl rfl rfl

theorem range_halfMark (b : Bool) (A : C) :
    range (halfMark g b A) = range (rowMark g (Shrink.half b) (fingerRow A)) := by
  refine Subset.antisymm (range_subset_iff.2 fun top => mem_range_self _)
    (range_subset_iff.2 fun i => ?_)
  fin_cases i
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- **The surface under a finger at a half is that with a row of two there.** -/
theorem marks_surface_rowSite (b : Bool) (A : C) :
    (rowSite g b A).surface.marks = (rowSurface g (Shrink.half b) (fingerRow A)).marks := by
  show _ = range (rowMark g (Shrink.half b) (fingerRow A))
  rw [← range_halfMark]
  ext p
  refine (rowSite g b A).mem_marks_surface.trans ⟨?_, ?_⟩
  · rintro (⟨top, rfl⟩ | hp)
    exacts [⟨top, (mark_rowSite g b A top).symm⟩, absurd hp (notMem_empty p)]
  · rintro ⟨top, rfl⟩
    exact Or.inl ⟨top, (mark_rowSite g b A top).symm⟩

/-! ### The pair of sites -/

theorem siteSpot_notMem (b : Bool) (A B : C) :
    (siteSpot g (!b) B).pt ∉ MarkedPoint.pt '' (rowSite g b A).surface.marks := by
  rintro ⟨p, hp, e⟩
  obtain ⟨top, rfl⟩ := (range_halfMark g b A).ge ((marks_surface_rowSite g b A).le hp)
  replace e : topPoint g (footDisc b top).centre = topPoint g (halfCentre !b) :=
    (pt_halfMark g b A top).symm.trans e
  refine (footDisc b top).map_ne_map g (D' := siteDisc g 3 !b) ?_ 0 0
    (((footDisc b top).map_zero g).trans (e.trans ((siteDisc g 3 !b).map_zero g).symm))
  have := sqrt_ten_mem.2
  cases b <;> cases top <;> norm_num [halfCentre, halfSign, outward] <;> linarith

/-- The disc `i` of the upper site: that of the site, and those of the marks of the other. -/
def upperDisc (b : Bool) : Fin 3 → TopDisc :=
  ![siteDisc g 3 !b, footDisc b false, footDisc b true]

/-- The marks with discs over the surface under a finger. -/
def upperMark (b : Bool) (A B : C) : Fin 3 → MarkedPoint C (Handlebody.surface g) :=
  ![siteSpot g (!b) B, halfMark g b A false, halfMark g b A true]

/-- The tubes of a site over the surface under a finger at the other. -/
def upperTubes (b : Bool) (A B : C) :
    MarkTubes (((rowSite g b A).surface).withMark (siteSpot g (!b) B) (siteSpot_notMem g b A B))
      3 where
  mark := upperMark g b A B
  mark_mem := by
    intro i
    fin_cases i
    · exact mem_insert _ _
    · exact mem_insert_of_mem _
        ((rowSite g b A).mem_marks_surface.2 (Or.inl ⟨false, (mark_rowSite g b A false).symm⟩))
    · exact mem_insert_of_mem _
        ((rowSite g b A).mem_marks_surface.2 (Or.inl ⟨true, (mark_rowSite g b A true).symm⟩))
  exists_mark p hp := by
    rcases hp with rfl | hp
    · exact ⟨0, rfl⟩
    · obtain ⟨top, rfl⟩ := (range_halfMark g b A).ge ((marks_surface_rowSite g b A).le hp)
      cases top
      exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
  disc i := (upperDisc g b i).map g
  injective_disc i := (upperDisc g b i).injective_map g
  contMDiff_disc i := (upperDisc g b i).contMDiff_map g
  preserves_disc i v := (upperDisc g b i).preservesAt_map g v
  disc_zero i := by
    rw [TopDisc.map_zero]
    fin_cases i
    · rfl
    · exact (pt_halfMark g b A false).symm
    · exact (pt_halfMark g b A true).symm
  eq_of_disc_eq i j x y h := by
    by_contra hij
    refine (upperDisc g b i).map_ne_map g ?_ x y h
    have := sqrt_ten_mem.2
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (cases b <;> norm_num [upperDisc, halfCentre, halfSign, outward] <;> linarith)
  frameVec i := ((if i = 0 then 1 else rowScale g) /
    ((upperDisc g b i).high * (upperDisc g b i).stretch)) • EuclideanSpace.single 0 1
  mfderiv_frameVec i := by
    show @Eq E2 _ _
    refine ((upperDisc g b i).mfderiv_map g 0 _).trans ?_
    rw [(upperDisc g b i).fderiv_place, TopDisc.place_zero, smul_zero,
      fderiv_squash_of_inner_eq_zero one_pos (inner_zero_left _)]
    have hh := (upperDisc g b i).high_pos.ne'
    have hs := (upperDisc g b i).stretch_pos.ne'
    fin_cases i
    · show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (halfCentre !b) _ : E2) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (halfCentre !b) (0, -1)
      congr 1
      simp [upperDisc] at hh hs ⊢
      field_simp
      rfl
    all_goals
      refine Eq.trans ?_ (congrArg (fun w => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) w
        ((0, -rowScale g) : ℝ × ℝ) : E2)) (rowSpot_half b _ A).symm)
      show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) _ _ : E2) = _
      congr 1
      simp [upperDisc] at hh hs ⊢
      field_simp
      rfl

/-- The site of the other half over the surface under a finger. -/
def upperSite (b : Bool) (A B : C) : Site (rowSite g b A).surface where
  spot := siteSpot g (!b) B
  notMem := siteSpot_notMem g b A B
  count := 3
  tubes := upperTubes g b A B
  index := 0
  mark_index := rfl

theorem plane_upperSite (b : Bool) (A B : C) (a : E2) :
    (upperSite g b A B).plane a = (rowSite g (!b) B).plane a := by
  show (siteDisc g 3 !b).map g (squash (tubeWidth 3) a) =
    (siteDisc g 1 !b).map g (squash (tubeWidth 1) a)
  simp [TopDisc.map, TopDisc.place, squash_site]
  rfl

/-- **The pair of sites on the standard surface**: the first site is the one of the right half,
so that in the row of four the finger at the second site comes first. -/
def rowSitePair : SitePair (baseSurface (C := C) g) where
  site b := rowSite g !b
  colour_site _ _ := rfl
  plane_site _ _ _ := rfl
  disjoint_plane A B a a' := by
    rw [plane_rowSite, plane_rowSite]
    refine (siteDisc g 1 true).map_ne_map g ?_ _ _
    have := sqrt_ten_mem.2
    norm_num [halfCentre, halfSign, outward]
    linarith
  mem_component A B := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  upper b := upperSite g !b
  colour_upper _ _ _ := rfl
  plane_upper b A B := plane_upperSite g (!b) A B

/-- The colour of the half `c` when the fingers have colours `L` and `R`. -/
def halfColour (L R : C) (c : Bool) : C :=
  bif c then R else L

/-- The position in the row of four of the mark `top` of the half `c`. -/
def fourIndex (L R : C) (c top : Bool) : Fin (fingerRow L ++ fingerRow R).length :=
  ⟨(bif c then 2 else 0) + (bif top then 1 else 0), by cases c <;> cases top <;> simp⟩

theorem rowMark_fourIndex (L R : C) (c top : Bool) :
    rowMark g Shrink.id (fingerRow L ++ fingerRow R) (fourIndex L R c top) =
      halfMark g c (halfColour L R c) top := by
  have hspot : rowSpot Shrink.id (fingerRow L ++ fingerRow R).length (fourIndex L R c top) =
      rowSpot (Shrink.half c) (fingerRow (halfColour L R c)).length (if top then 1 else 0) := by
    cases c <;> cases top <;>
      norm_num [rowSpot, fourIndex, Handlebody.rowPlace, DGGPR.Spanning.legPlace, halfSign,
        outward]
  refine MarkedPoint.ext_of (congrArg (topPoint g) hspot) ?_ ?_ ?_
  · cases c <;> cases top <;> rfl
  · exact congrArg (fun w => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) w
      ((0, -rowScale g) : ℝ × ℝ) : E2)) hspot
  · cases c <;> cases top <;> rfl

theorem marks_rowSurface_four (L R : C) :
    (rowSurface g Shrink.id (fingerRow L ++ fingerRow R)).marks =
      {p | ∃ c top, p = halfMark g c (halfColour L R c) top} := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨c, top, rfl⟩ : ∃ c top, fourIndex L R c top = i := by
      fin_cases i
      exacts [⟨false, false, rfl⟩, ⟨false, true, rfl⟩, ⟨true, false, rfl⟩, ⟨true, true, rfl⟩]
    exact ⟨c, top, rowMark_fourIndex g L R c top⟩
  · rintro ⟨c, top, rfl⟩
    exact ⟨fourIndex L R c top, rowMark_fourIndex g L R c top⟩

/-- **The surface under fingers at both halves is that with the row of four**, the finger at
the second site first. -/
theorem marks_double_rowSitePair (b : Bool) (A B : C) :
    ((rowSitePair (C := C) g).double b A B).marks =
      (rowSurface g Shrink.id
        (bif b then fingerRow A ++ fingerRow B else fingerRow B ++ fingerRow A)).marks := by
  refine Set.ext fun p => ((rowSitePair (C := C) g).mem_marks_double b A B).trans ?_
  have hm : ∀ c D top, ((rowSitePair (C := C) g).site c D).mark top = halfMark g (!c) D top :=
    fun c => mark_rowSite g !c
  simp only [hm]
  have h0 : p ∉ (baseSurface (C := C) g).marks := notMem_empty p
  refine Iff.trans ?_ (Set.ext_iff.1 (marks_rowSurface_four g (bif b then A else B)
    (bif b then B else A)).symm p |>.trans (by cases b <;> rfl))
  refine Iff.trans ?_ Set.mem_ofPred_eq.symm.to_iff
  cases b <;> simp [Bool.exists_bool, halfColour] <;> tauto

end FieldTheoryResults.DGGPR

end
