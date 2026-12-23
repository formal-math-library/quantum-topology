/-
The column round a coupon, sheared so that its legs are straight.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows

/-!
# The column round a coupon

In the expression of a coupon without source followed by straight ribbons the legs bend from the
top base of the coupon to the places of the row.  A shear of the column makes them straight, and
increasing functions for the row coordinate and the height put the column into space, so that the
straight ribbons go to given abscissae.

## Main definitions

* `FieldTheoryResults.DGGPR.columnShear`, `FieldTheoryResults.DGGPR.couponColumn`: the shear and the column in space.
* `FieldTheoryResults.DGGPR.straightPoints`: straight ribbons in the plane of the holes.

## Main results

* `FieldTheoryResults.DGGPR.exists_increasing_through`: an increasing function with given values.
* `FieldTheoryResults.DGGPR.map_couponColumn`: what the column shows of the coupon in space.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR.Spanning
open DefectTQFT.HandlebodyModel (layer layer_pos)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- **An increasing function with given values.** Strictly increasing values at finitely many
places are taken by a smooth function with positive derivative. -/
theorem exists_increasing_through (s : Finset ℝ) {f : ℝ → ℝ} (hf : StrictMonoOn f s) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ t, 0 < deriv v t) ∧ ∀ a ∈ s, v a = f a := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨id, contDiff_id, fun t => by simp, by simp⟩
  | insert a s hmax ih =>
    obtain ⟨v, hv, hv', hval⟩ := ih (hf.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun t => t + (f a - a), by fun_prop, fun t => by simp, fun b hb => ?_⟩
      obtain rfl := Finset.mem_singleton.1 hb
      ring
    have hl : s.max' hs < a := hmax _ (s.max'_mem hs)
    have hd : ∀ t, deriv (fun t : ℝ => t + (f a - a)) t = 1 := fun t => by simp
    obtain ⟨w, hw, hw', hwl, hwr⟩ := Real.exists_increasing_join (f := v)
      (g := fun t => t + (f a - a)) (p := s.min' hs - 1) (q := s.max' hs + 1) (p' := a - 1)
      (q' := a + 1) (a₀ := s.min' hs) (a := s.max' hs) (b := a) (b₀ := a) hv.contDiffOn
      (fun t _ => hv' t) (by fun_prop) (fun t _ => by rw [hd]; exact one_pos) (by linarith)
      (s.min'_le _ (s.max'_mem hs)) (by linarith) hl (by linarith) le_rfl (by linarith)
      (by
        rw [hval _ (s.max'_mem hs), show a + (f a - a) = f a by ring]
        exact hf (Finset.mem_insert_of_mem (s.max'_mem hs)) (Finset.mem_insert_self a s) hl)
    refine ⟨w, hw, hw', fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [hwr b ⟨le_rfl, le_rfl⟩]
      ring
    · rw [hwl b ⟨s.min'_le _ hb, s.le_max' _ hb⟩, hval b hb]

/-! ### The shear -/

/-- How far the legs are bent at a height of the column. -/
def legBend (t : ℝ) : ℝ :=
  1 - smoothStep (7 / 18) (4 / 9) t

theorem contDiff_legBend : ContDiff ℝ ∞ legBend :=
  contDiff_const.sub (contDiff_smoothStep _ _)

theorem legBend_mem (t : ℝ) : legBend t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [legBend.eq_1 t, smoothStep_le_one (7 / 18) (4 / 9) t],
    by linarith [legBend.eq_1 t, smoothStep_nonneg (7 / 18) (4 / 9) t]⟩

theorem legBend_of_le {t : ℝ} (h : t ≤ 7 / 18) : legBend t = 1 := by
  rw [legBend, smoothStep_of_le (by norm_num) h]
  ring

theorem legBend_of_ge {t : ℝ} (h : 4 / 9 ≤ t) : legBend t = 0 := by
  rw [legBend, smoothStep_of_ge (by norm_num) h]
  ring

/-- The row coordinate after the shear. -/
def shearPlace (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 - legBend p.2.2 / 4) / (1 - legBend p.2.2 / 2)

theorem shear_denom_pos (t : ℝ) : 0 < 1 - legBend t / 2 := by
  linarith [(legBend_mem t).2]

theorem contDiff_shearPlace : ContDiff ℝ ∞ shearPlace := by
  have h := contDiff_legBend.comp (contDiff_snd.comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ)))
  exact ((contDiff_fst.comp contDiff_snd).sub (h.div_const 4)).div
    (contDiff_const.sub (h.div_const 2)) fun p => (shear_denom_pos p.2.2).ne'

theorem shearPlace_of_ge {p : ℝ × ℝ × ℝ} (h : 4 / 9 ≤ p.2.2) : shearPlace p = p.2.1 := by
  simp [shearPlace, legBend_of_ge h]

theorem shearPlace_mem {p : ℝ × ℝ × ℝ} (h : p.2.1 ∈ Icc (0 : ℝ) 1) :
    shearPlace p ∈ Icc (-(1 / 2) : ℝ) (3 / 2) := by
  have hw := legBend_mem p.2.2
  rw [shearPlace, mem_Icc, le_div_iff₀ (shear_denom_pos _), div_le_iff₀ (shear_denom_pos _)]
  constructor <;> linarith [h.1, h.2, hw.1, hw.2]

/-! ### The column in space -/

variable (X h : ℝ → ℝ)

/-- The column in space: the framing direction across the plane of the holes, the sheared row
along the axis of the holes and the height along the ordinates. -/
def couponColumn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (X (shearPlace p), h p.2.2, 4 / 5 * layer * (p.1 - 1 / 2))

variable {X h}

theorem contDiff_couponColumn (hX : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (couponColumn X h) :=
  (hX.comp contDiff_shearPlace).prodMk ((hh.comp (contDiff_snd.comp contDiff_snd)).prodMk
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)))

theorem injective_couponColumn (hX : StrictMono X) (hh : StrictMono h) :
    Function.Injective (couponColumn X h) := fun p q e => by
  simp only [couponColumn, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3⟩ := e
  have ht : p.2.2 = q.2.2 := hh.injective h2
  have h1' := hX.injective h1
  simp only [shearPlace, ht, div_left_inj' (shear_denom_pos q.2.2).ne', sub_left_inj] at h1'
  have hl : (4 / 5 : ℝ) * layer ≠ 0 := mul_ne_zero (by norm_num) layer_pos.ne'
  exact Prod.ext (by linarith [mul_left_cancel₀ hl h3]) (Prod.ext h1' ht)

theorem fderiv_couponColumn (hX : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ h) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (couponColumn X h) p v =
      (deriv X (shearPlace p) * fderiv ℝ shearPlace p v, deriv h p.2.2 * v.2.2,
        4 / 5 * layer * v.1) := by
  have h1 := (hX.differentiable (by simp) (shearPlace p)).hasDerivAt.comp_hasFDerivAt p
    (contDiff_shearPlace.differentiable (by simp) p).hasFDerivAt
  have h2 := (hh.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2 : ℝ)).const_mul (4 / 5 * layer)
  rw [show fderiv ℝ (couponColumn X h) p = _ from (h1.prodMk (h2.prodMk h3)).fderiv]
  simp

/-- The shear keeps the first direction and moves the second one by a positive factor. -/
theorem fderiv_shearPlace (p : ℝ × ℝ × ℝ) :
    fderiv ℝ shearPlace p (1, 0, 0) = 0 ∧
      fderiv ℝ shearPlace p (0, 1, 0) = (1 - legBend p.2.2 / 2)⁻¹ := by
  have hd := (contDiff_shearPlace.differentiable (by simp) p).hasFDerivAt
  have h1 : HasDerivAt (fun a : ℝ => shearPlace (a, p.2)) 0 p.1 := by
    simpa [shearPlace] using hasDerivAt_const p.1 (shearPlace p)
  have h2 : HasDerivAt (fun b : ℝ => shearPlace (p.1, b, p.2.2)) (1 - legBend p.2.2 / 2)⁻¹ p.2.1 :=
    by simpa [shearPlace, div_eq_mul_inv] using
      ((hasDerivAt_id p.2.1).sub_const (legBend p.2.2 / 4)).div_const (1 - legBend p.2.2 / 2)
  exact ⟨(hd.comp_hasDerivAt (f := fun a : ℝ => (a, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique h1,
    (hd.comp_hasDerivAt (f := fun b : ℝ => (p.1, b, p.2.2)) p.2.1
      ((hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))).unique h2⟩

/-- The column keeps the orientation of space. -/
theorem preservesAt_couponColumn (hX : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ h)
    (hX' : ∀ t, 0 < deriv X t) (hh' : ∀ t, 0 < deriv h t) (p : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (couponColumn X h) p := by
  refine preservesAt_space_of_det3_pos ?_
  obtain ⟨e1, e2⟩ := fderiv_shearPlace p
  simp only [fderiv_couponColumn hX hh, e1, e2, det3]
  simp
  exact mul_pos (mul_pos (by norm_num) layer_pos)
    (mul_pos (mul_pos (hX' _) (inv_pos.2 (shear_denom_pos _))) (hh' _))

/-! ### What the column shows -/

variable {C : Type u}

/-- The points of straight ribbons over the abscissae of a list, at the ordinates in `T`, framed
across the plane of the holes. -/
def straightPoints (l : List (ℝ × C × Bool)) (T : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a ∈ l, ∃ o ∈ T, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((a.1, o, 0), (0, x * outward a.2.2, 0), (0, w, y), a.2.1)}

/-- The places of the entries of a row on the centre line, with the entries. -/
def rowSpots (Y : FreeMonoidalCategory (C × Bool)) : List (ℝ × C × Bool) :=
  ((RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y)).map
    fun z => ((z.1.app (1 / 2, 1 / 2)).2, z.2)

theorem mem_boundary_iff (Y : FreeMonoidalCategory (C × Bool))
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    a ∈ (RibbonDiagramB.boundary Y).pts ↔
      ∃ b ∈ rowSpots Y, a = ((1 / 2, b.1), (1, 0), b.2) := by
  have key : ∀ z ∈ (RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y),
      Boundary.movePt z.1 ((1 / 2, 1 / 2), (1, 0), z.2.1, z.2.2) =
        (((1 / 2 : ℝ), (z.1.app (1 / 2, 1 / 2)).2), ((1 : ℝ), (0 : ℝ)), z.2) := fun z hz => by
    have hm : Boundary.movePt z.1 ((1 / 2, 1 / 2), (1, 0), z.2.1, z.2.2) ∈
        (RibbonDiagramB.boundary Y).pts := by
      rw [RibbonDiagramB.boundary_pts_eq]
      exact mem_iUnion₂.2 ⟨z, hz, _, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := RibbonDiagramB.isCentred_boundary Y _ hm
    exact Prod.ext (Prod.ext h1 rfl) (Prod.ext h2 rfl)
  rw [RibbonDiagramB.boundary_pts_eq]
  simp only [mem_iUnion, exists_prop, rowSpots, List.mem_map]
  constructor
  · rintro ⟨z, hz, _, rfl, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, key z hz⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, _, rfl, key z hz⟩

theorem rowSpots_mem {Y : FreeMonoidalCategory (C × Bool)} {b : ℝ × C × Bool}
    (hb : b ∈ rowSpots Y) : b.1 ∈ Ioo (0 : ℝ) 1 :=
  ((RibbonDiagramB.boundary Y).mem_openSquare _ ((mem_boundary_iff Y _).2 ⟨b, hb, rfl⟩)).2

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The straight ribbons of the column in space, from heights `u` to heights `u'`. -/
theorem couponColumn_straight (hX : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ h) {y : ℝ} {γ : ℝ → ℝ}
    {c : ℝ → ℝ × ℝ × ℝ} {s : ℝ} {d : ℝ} (hγ : HasDerivAt γ d s)
    (hc : ∀ᶠ u in 𝓝 s, (c u).1 = 1 / 2 ∧ (c u).2.2 = γ u ∧ shearPlace (c u) = y)
    (hcd : DifferentiableAt ℝ c s) (x a w : ℝ) :
    couponColumn X h (c s) = (X y, h (γ s), 0) ∧
      fderiv ℝ (couponColumn X h) (c s) (x • deriv c s) = (0, x * (deriv h (γ s) * d), 0) ∧
      fderiv ℝ (couponColumn X h) (c s) (a • (1, 0, 0) + w • deriv c s) =
        (0, w * (deriv h (γ s) * d), a * (4 / 5 * layer)) := by
  obtain ⟨e1, e2, e3⟩ := hc.self_of_nhds
  have hd : fderiv ℝ (couponColumn X h) (c s) (deriv c s) = (0, deriv h (γ s) * d, 0) := by
    refine (((contDiff_couponColumn hX hh).differentiable (by simp) (c s)).hasFDerivAt
      |>.comp_hasDerivAt s hcd.hasDerivAt).unique ?_
    refine ((hasDerivAt_const s (X y)).prodMk (((hh.differentiable (by simp) (γ s)).hasDerivAt.comp
      s hγ).prodMk (hasDerivAt_const s (0 : ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [hc] with u hu
    simp [couponColumn, hu.1, hu.2.1, hu.2.2]
  refine ⟨by simp [couponColumn, e1, e2, e3], ?_, ?_⟩
  · rw [map_smul, hd]
    simp
  · rw [map_add, map_smul, map_smul, hd, fderiv_couponColumn hX hh,
      (fderiv_shearPlace (c s)).1]
    simp

/-- The leg of the coupon in the lower half of the cube is straight after the shear. -/
theorem shearPlace_leg {y : ℝ} (u : ℝ) :
    shearPlace (squeeze false (RibbonDiagramB.leg true y u)) = y := by
  have e : legBend ((level false + (2 / 3 + u / 3)) / 2) = 1 - smoothStep (1 / 3) (2 / 3) u := by
    rw [legBend]
    congr 1
    simp only [smoothStep, level, Bool.false_eq_true, if_false]
    congr 1
    ring
  have hd := shear_denom_pos ((level false + (2 / 3 + u / 3)) / 2)
  simp only [shearPlace, squeeze, RibbonDiagramB.leg, if_true, e] at hd ⊢
  rw [div_eq_iff hd.ne']
  ring

/-- The coupon followed by straight ribbons, in the column. -/
theorem map_couponColumn (hX : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ h) (hh' : ∀ t, 0 < deriv h t)
    (Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj Y) :
    ((columnFigure ((RibbonDiagramB.coupon _ Y f).comp (RibbonDiagramB.id Y))).map
        (couponColumn X h)).1 =
      straightPoints ((rowSpots Y).map fun b => (X b.1, b.2)) (Ico (h (1 / 3)) (h 2)) := by
  have hmono : StrictMono h := strictMono_of_deriv_pos hh'
  have hl : (4 / 5 : ℝ) * layer > 0 := mul_pos (by norm_num) layer_pos
  -- the vertical ribbons over the row at heights given by an affine function
  have vert : ∀ (a r : ℝ) (_ : 0 < r) (b : ℝ × C × Bool) (_ : 4 / 9 ≤ a) (u : ℝ)
      (_ : u ∈ Icc (0 : ℝ) 1) (x y w : ℝ),
      couponColumn X h (1 / 2, b.1, a + r * u) = (X b.1, h (a + r * u), 0) ∧
        fderiv ℝ (couponColumn X h) (1 / 2, b.1, a + r * u) (0, 0, x) =
          (0, x * deriv h (a + r * u), 0) ∧
        fderiv ℝ (couponColumn X h) (1 / 2, b.1, a + r * u) (y, 0, w) =
          (0, w * deriv h (a + r * u), y * (4 / 5 * layer)) := by
    intro a r hr b ha u hu x y w
    have hs : 4 / 9 ≤ a + r * u := le_add_of_le_of_nonneg ha (mul_nonneg hr.le hu.1)
    have h0 : fderiv ℝ shearPlace (1 / 2, b.1, a + r * u) (0, 0, 1) = 0 := by
      have hv : HasDerivAt (fun t : ℝ => shearPlace (1 / 2, b.1, t)) 0 (a + r * u) := by
        rcases eq_or_lt_of_le hs with hs' | hs'
        · have e : ∀ t, shearPlace (1 / 2, b.1, t) =
              (b.1 - legBend t / 4) / (1 - legBend t / 2) := fun t => rfl
          have hb : HasDerivAt legBend 0 (a + r * u) := by
            rw [← hs']
            exact (contDiff_legBend.differentiable (by simp) _).hasDerivAt.congr_deriv
              (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by
                rw [legBend_of_ge le_rfl]; exact (legBend_mem t).1))
          simp only [e]
          exact ((hb.div_const 4).const_sub b.1).div ((hb.div_const 2).const_sub 1)
            (shear_denom_pos _).ne' |>.congr_deriv (by simp)
        · refine (hasDerivAt_const _ b.1).congr_of_eventuallyEq ?_
          filter_upwards [eventually_gt_nhds hs'] with t ht
          exact shearPlace_of_ge (p := (1 / 2, b.1, t)) ht.le
      exact ((contDiff_shearPlace.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => ((1 / 2 : ℝ), b.1, t)) (a + r * u)
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))).unique hv
    have h1 := (fderiv_shearPlace (1 / 2, b.1, a + r * u)).1
    have hv : ∀ p q : ℝ, fderiv ℝ shearPlace (1 / 2, b.1, a + r * u) (p, 0, q) = 0 := fun p q => by
      rw [show ((p, 0, q) : ℝ × ℝ × ℝ) = p • (1, 0, 0) + q • (0, 0, 1) by simp, map_add, map_smul,
        map_smul, h0, h1]
      simp
    have hp : shearPlace (1 / 2, b.1, a + r * u) = b.1 := shearPlace_of_ge hs
    refine ⟨?_, ?_, ?_⟩
    · rw [couponColumn, hp]
      simp
    · rw [fderiv_couponColumn hX hh, hv]
      simp [mul_comm]
    · rw [fderiv_couponColumn hX hh, hv]
      simp [mul_comm]
  have hleg : ∀ (y u : ℝ), ContDiff ℝ ∞ fun v => squeeze false (RibbonDiagramB.leg true y v) := by
    intro y u
    have := contDiff_smoothStep (1 / 3) (2 / 3)
    simp only [squeeze, RibbonDiagramB.leg, if_true]
    fun_prop
  have hsq : ∀ (top : Bool) (p v : ℝ × ℝ × ℝ),
      fderiv ℝ (squeeze top) p v = (v.1, v.2.1, v.2.2 / 2) := fun top p v => by
    have hd : HasFDerivAt (squeeze top) _ p := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p))).prodMk
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).prodMk
        ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
          (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_add (level top)).mul_const (1 / 2 : ℝ)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [div_eq_mul_inv])))
    rw [hd.fderiv]
    simp [div_eq_inv_mul]
  have hshift : ∀ p v : ℝ × ℝ × ℝ, fderiv ℝ (shift 1) p v = v := fun p v => by
    rw [show shift 1 = fun q => q + (0, 0, (1 : ℝ)) from
      funext fun q => by simp [shift, Prod.ext_iff], fderiv_add_const, fderiv_fun_id]
    rfl
  ext z
  simp only [Figure.map, columnFigure, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union,
    mem_image, mem_ofPred_eq, mem_union, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, exists_prop,
    Boundary.cylinder, mem_boundary_iff, straightPoints, List.mem_map]
  constructor
  · rintro ⟨z₀, ⟨hz₀, hslab⟩, rfl⟩
    have hcyl : ∀ (top : Bool) (b : ℝ × C × Bool), b ∈ rowSpots Y → ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ x > (0 : ℝ), ∀ y > (0 : ℝ), ∀ w : ℝ,
        (if top then t + 1 else (1 + t) / 2) < 2 →
        ∃ a, (∃ c ∈ rowSpots Y, (X c.1, c.2) = a) ∧ ∃ o ∈ Ico (h (1 / 3)) (h 2), ∃ x' > (0 : ℝ),
          ∃ y' > (0 : ℝ), ∃ w' : ℝ,
          (couponColumn X h (1 / 2, b.1, if top then t + 1 else (1 + t) / 2),
            fderiv ℝ (couponColumn X h) (1 / 2, b.1, if top then t + 1 else (1 + t) / 2)
              (0, 0, x * outward b.2.2),
            fderiv ℝ (couponColumn X h) (1 / 2, b.1, if top then t + 1 else (1 + t) / 2)
              (y, 0, w), b.2.1) =
            ((a.1, o, 0), (0, x' * outward a.2.2, 0), (0, w', y'), a.2.1) := by
      intro top b hb t ht x hx y hy w hlt
      have e : (if top then t + 1 else (1 + t) / 2) =
          (if top then 1 else 1 / 2) + (if top then 1 else 1 / 2) * t := by
        cases top <;> simp <;> ring
      rw [e] at hlt ⊢
      obtain ⟨v1, v2, v3⟩ := vert (if top then 1 else 1 / 2) (if top then 1 else 1 / 2)
        (by cases top <;> norm_num) b (by cases top <;> norm_num) t ht (x * outward b.2.2) y w
      refine ⟨_, ⟨b, hb, rfl⟩, _, ⟨hmono.monotone ?_, hmono hlt⟩,
        x * deriv h ((if top then (1 : ℝ) else 1 / 2) + (if top then 1 else 1 / 2) * t),
        mul_pos hx (hh' _), y * (4 / 5 * layer), mul_pos hy hl, _, by
          rw [v1, v2, v3, mul_right_comm x]⟩
      cases top <;> simp <;> linarith [ht.1]
    rcases hz₀ with (hz₀ | ⟨z₁, (hz₁ | hz₁) | hz₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩) | ⟨z₁, hz₁, rfl⟩
    · obtain ⟨z₁, ⟨a, ⟨b, hb, -⟩, -⟩, rfl⟩ := hz₀
      simp [rowSpots, RibbonDiagramB.places] at hb
    · obtain ⟨b, hb, -⟩ := hz₁
      simp [RibbonDiagramB.places] at hb
    · obtain ⟨b, hb, u, hu, x, hx, y, hy, w, rfl⟩ := hz₁
      set yb := (b.1.app (1 / 2, 1 / 2)).2
      have hbm : (yb, b.2) ∈ rowSpots Y := List.mem_map.2 ⟨b, hb, rfl⟩
      have hd : deriv (fun v => squeeze false (RibbonDiagramB.leg true yb v)) u =
          fderiv ℝ (squeeze false) (RibbonDiagramB.leg true yb u)
            (deriv (RibbonDiagramB.leg true yb) u) := by
        have h0 : DifferentiableAt ℝ (RibbonDiagramB.leg true yb) u := by
          have := contDiff_smoothStep (1 / 3) (2 / 3)
          have : ContDiff ℝ ∞ (RibbonDiagramB.leg true yb) := by
            show ContDiff ℝ ∞ fun s => _
            simp only [RibbonDiagramB.leg, if_true]
            fun_prop
          exact this.differentiable (by simp) u
        refine fderiv_comp_deriv u (l := squeeze false) ?_ h0
        unfold squeeze
        fun_prop
      obtain ⟨c1, c2, c3⟩ := couponColumn_straight hX hh (y := yb)
        (γ := fun v => 1 / 3 + v / 6) (c := fun v => squeeze false (RibbonDiagramB.leg true yb v))
        (s := u) (d := 1 / 6) (((hasDerivAt_id u).div_const 6).const_add (1 / 3))
        (Eventually.of_forall fun v => ⟨by simp [squeeze, RibbonDiagramB.leg], by
          simp [squeeze, RibbonDiagramB.leg, level]; ring, shearPlace_leg v⟩)
        ((hleg yb u).differentiable (by simp) u) (x * outward b.2.2) y w
      rw [hd] at c2 c3
      refine ⟨_, ⟨_, hbm, rfl⟩, h (1 / 3 + u / 6), ⟨hmono.monotone (by linarith [hu.1]),
        hmono (by linarith [hu.2])⟩, x * (deriv h (1 / 3 + u / 6) * (1 / 6)),
        mul_pos hx (mul_pos (hh' _) (by norm_num)), y * (4 / 5 * layer), mul_pos hy hl,
        w * (deriv h (1 / 3 + u / 6) * (1 / 6)), ?_⟩
      have e1 : fderiv ℝ (squeeze false) (RibbonDiagramB.leg true yb u) (1, 0, 0) = (1, 0, 0) := by
        rw [hsq]; simp
      simp only [map_smul, map_add, e1] at c2 c3 ⊢
      rw [c1, c2, c3]
      simp [mul_right_comm]
    · simp at hz₁
    · obtain ⟨a, ⟨b, hb, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩ := hz₁
      obtain ⟨c, hc, o, ho, x', hx', y', hy', w', e⟩ := hcyl false b hb t ht (x / 2) (by linarith) y
        hy (w / 2) (by simp; linarith [ht.2])
      refine ⟨c, hc, o, ho, x', hx', y', hy', w', ?_⟩
      rw [← e]
      simp [squeeze, hsq, level, div_mul_eq_mul_div]
    · obtain ⟨a, ⟨b, hb, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩ := hz₁
      have hlt : t + 1 < 2 := by simpa [shift] using hslab.2.2
      obtain ⟨c, hc, o, ho, x', hx', y', hy', w', e⟩ := hcyl true b hb t ht x hx y hy w (by simpa)
      refine ⟨c, hc, o, ho, x', hx', y', hy', w', ?_⟩
      rw [← e]
      simp [shift, hshift]
  · rintro ⟨_, ⟨b, hb, rfl⟩, o, ho, x, hx, y, hy, w, rfl⟩
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := intermediate_value_Icc (show (1 / 3 : ℝ) ≤ 2 by norm_num)
      hh.continuous.continuousOn (Ico_subset_Icc_self ho)
    have ht2 : t < 2 := hmono.lt_iff_lt.1 ho.2
    have hpos := hh' t
    have hy0 := rowSpots_mem hb
    rcases le_or_gt t (1 / 2) with hA | hA
    · obtain ⟨m, hm, hbm⟩ := List.mem_map.1 hb
      have hm' : (m.1.app (1 / 2, 1 / 2)).2 = b.1 ∧ m.2 = b.2 :=
        ⟨congrArg Prod.fst hbm, congrArg Prod.snd hbm⟩
      set s := 6 * (t - 1 / 3) with hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hst : 1 / 3 + s / 6 = t := by rw [hs]; ring
      obtain ⟨c1, c2, c3⟩ := couponColumn_straight hX hh (y := b.1)
        (γ := fun v => 1 / 3 + v / 6) (c := fun v => squeeze false (RibbonDiagramB.leg true b.1 v))
        (s := s) (d := 1 / 6) (((hasDerivAt_id s).div_const 6).const_add (1 / 3))
        (Eventually.of_forall fun v => ⟨by simp [squeeze, RibbonDiagramB.leg], by
          simp [squeeze, RibbonDiagramB.leg, level]; ring, shearPlace_leg v⟩)
        ((hleg b.1 s).differentiable (by simp) s) (6 * x / deriv h t * outward b.2.2)
        (y / (4 / 5 * layer)) (6 * w / deriv h t)
      have hd : deriv (fun v => squeeze false (RibbonDiagramB.leg true b.1 v)) s =
          fderiv ℝ (squeeze false) (RibbonDiagramB.leg true b.1 s)
            (deriv (RibbonDiagramB.leg true b.1) s) := by
        have h0 : DifferentiableAt ℝ (RibbonDiagramB.leg true b.1) s := by
          have := contDiff_smoothStep (1 / 3) (2 / 3)
          have : ContDiff ℝ ∞ (RibbonDiagramB.leg true b.1) := by
            show ContDiff ℝ ∞ fun s => _
            simp only [RibbonDiagramB.leg, if_true]
            fun_prop
          exact this.differentiable (by simp) s
        refine fderiv_comp_deriv s (l := squeeze false) ?_ h0
        unfold squeeze
        fun_prop
      rw [hd] at c2 c3
      refine ⟨_, ⟨Or.inl (Or.inr (Or.inl ⟨_, Or.inl (Or.inr ⟨m, hm, s, hsI, 6 * x / deriv h t,
        by positivity, y / (4 / 5 * layer), div_pos hy hl, 6 * w / deriv h t, rfl⟩), rfl⟩)), ?_⟩,
        ?_⟩
      · simp only [hm'.1, squeeze, RibbonDiagramB.leg, columnSlab, unitSquare, mem_ofPred_eq,
          mem_prod, mem_Icc, mem_Ioo, level, if_true, Bool.false_eq_true, if_false]
        have k0 := smoothStep_nonneg (1 / 3) (2 / 3) s
        have k1 := smoothStep_le_one (1 / 3) (2 / 3) s
        refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
          nlinarith [hy0.1, hy0.2, hsI.1, hsI.2]
      · have e1 : fderiv ℝ (squeeze false) (RibbonDiagramB.leg true b.1 s) (1, 0, 0) =
            (1, 0, 0) := by rw [hsq]; simp
        simp only [hm'.1, hm'.2, map_smul, map_add, e1] at c2 c3 ⊢
        rw [c1, c2, c3, hst]
        refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl))
          (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl)) <;> simp <;> field_simp
        rw [div_self layer_pos.ne']
    rcases le_or_gt t 1 with hB | hB
    · obtain ⟨v1, v2, v3⟩ := vert (1 / 2) (1 / 2) (by norm_num) b (by norm_num) (2 * t - 1)
        ⟨by linarith, by linarith⟩ (x / deriv h t * outward b.2.2) (y / (4 / 5 * layer))
        (w / deriv h t)
      have et : 1 / 2 + 1 / 2 * (2 * t - 1) = t := by ring
      refine ⟨_, ⟨Or.inl (Or.inr (Or.inr ⟨_, ⟨_, ⟨b, hb, rfl⟩, 2 * t - 1,
        ⟨by linarith, by linarith⟩,
        2 * x / deriv h t, by positivity, y / (4 / 5 * layer), div_pos hy hl, 2 * w / deriv h t,
        rfl⟩, rfl⟩)), ?_⟩, ?_⟩
      · simp only [squeeze, columnSlab, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo,
          level, if_true]
        refine ⟨⟨⟨by norm_num, by norm_num⟩, hy0.1.le, hy0.2.le⟩, ?_, ?_⟩ <;> linarith
      · rw [et] at v1 v2 v3
        have ep : squeeze true (1 / 2, b.1, 2 * t - 1) = (1 / 2, b.1, t) := by
          simp [squeeze, level]
        have ea : ∀ r : ℝ, 2 * r / deriv h t / 2 = r / deriv h t := fun r => by ring
        simp only [hsq, ep]
        rw [mul_div_right_comm, ea, ea, v1, v2, mul_one, mul_zero, v3]
        refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl))
          (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl)) <;> simp <;> field_simp
        rw [div_self layer_pos.ne']
    · obtain ⟨v1, v2, v3⟩ := vert 1 1 one_pos b (by norm_num) (t - 1)
        ⟨by linarith, by linarith⟩ (x / deriv h t * outward b.2.2) (y / (4 / 5 * layer))
        (w / deriv h t)
      have et : 1 + 1 * (t - 1) = t := by ring
      refine ⟨_, ⟨Or.inr ⟨_, ⟨_, ⟨b, hb, rfl⟩, t - 1, ⟨by linarith, by linarith⟩, x / deriv h t,
        div_pos hx hpos, y / (4 / 5 * layer), div_pos hy hl, w / deriv h t, rfl⟩, rfl⟩, ?_⟩, ?_⟩
      · simp only [shift, columnSlab, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo]
        refine ⟨⟨⟨by norm_num, by norm_num⟩, hy0.1.le, hy0.2.le⟩, ?_, ?_⟩ <;> linarith
      · rw [et] at v1 v2 v3
        have ep : shift 1 (1 / 2, b.1, t - 1) = (1 / 2, b.1, t) := by simp [shift]
        simp only [hshift, ep]
        rw [v1, v2, mul_one, mul_zero, v3]
        refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl))
          (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl)) <;> simp <;> field_simp
        rw [div_self layer_pos.ne']

end FieldTheoryResults.DGGPR

end
