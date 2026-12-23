/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Sector
import Canon.Homfly.GraphBasis.Proofs.Spanning.Insertion

/-!
# Lines of the columns as tracks of the loops

The straight lines of a window and the bent lines of the column over the sector are pieces of the
framed circles of the loops.

## Main definitions

* `ShortProofs.SurgeryHQFT.loopTrack`: the decorated points of a loop over a set of angles.
* `ShortProofs.SurgeryHQFT.loopRow`, `ShortProofs.SurgeryHQFT.rowPort`: the row of the colours of
  the loops and its points.

## Main results

* `ShortProofs.SurgeryHQFT.loopTrack_shift`: whole turns change nothing.
* `ShortProofs.SurgeryHQFT.map_rowLines_window`, `ShortProofs.SurgeryHQFT.map_rowLines_sector`:
  the images of the lines.
* `ShortProofs.SurgeryHQFT.window_track`: what a straight window shows.
* `ShortProofs.SurgeryHQFT.columnFigure_coupon_fst_legPath`: the ribbons of a coupon in the
  column.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u}

/-- The decorated points of the loop `i` of the colour `c` over the angles in `S`. -/
def loopTrack (g i : ℕ) (c : C) (S : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ φ ∈ S, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ ε : ℝ,
    z = (loopPlace g (0, loopRadius i, φ),
      α • fderiv ℝ (loopPlace g) (0, loopRadius i, φ) (0, 0, 1),
      β • fderiv ℝ (loopPlace g) (0, loopRadius i, φ) (1, 0, 0) +
        ε • fderiv ℝ (loopPlace g) (0, loopRadius i, φ) (0, 0, 1), c)}

/-- The row of the colours of the loops, all upwards. -/
def loopRow {g : ℕ} (a : Fin g → C) : FreeMonoidalCategory (C × Bool) :=
  RibbonDiagramB.listRow (List.ofFn fun i => (a i, true))

/-- The row has one point for every loop. -/
theorem length_ends_loopRow {g : ℕ} (a : Fin g → C) :
    (RibbonDiagramB.ends (loopRow a)).length = g := by
  rw [loopRow, RibbonDiagramB.ends_listRow, List.length_ofFn]

/-- The point of the row for the loop `i`. -/
def rowPort {g : ℕ} (a : Fin g → C) (i : Fin g) : ℝ :=
  RibbonDiagramB.rowY (loopRow a) (i.cast (length_ends_loopRow a).symm)

/-- The bend of the lines over the points of a row in the column over the sector. -/
def legPath (y t : ℝ) : ℝ :=
  y + legBlend t * (1 / 4 - y / 2)

variable {g : ℕ}

/-- The arcs are tracks over their angles. -/
theorem loopArcs_eq_iUnion (a : Fin g → C) :
    loopArcs g a =
      ⋃ i : Fin g, loopTrack g i (a i) (Icc (-(3 * Real.pi / 4)) (3 * Real.pi / 4)) := by
  ext z
  simp only [loopArcs, loopTrack, mem_ofPred_eq, mem_iUnion]

/-- Whole turns change neither the point nor the differential. -/
theorem loopPlace_shift (g : ℕ) (m : ℤ) (p : ℝ × ℝ × ℝ) :
    loopPlace g (p + (0, 0, (m : ℝ) * (2 * Real.pi))) = loopPlace g p ∧
      fderiv ℝ (loopPlace g) (p + (0, 0, (m : ℝ) * (2 * Real.pi))) = fderiv ℝ (loopPlace g) p := by
  have e : (fun q : ℝ × ℝ × ℝ => loopPlace g (q + (0, 0, (m : ℝ) * (2 * Real.pi)))) = loopPlace g :=
    funext fun q => by simp [loopPlace, polarSpace, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  refine ⟨congrFun e p, ?_⟩
  conv_rhs => rw [← e, fderiv_comp_add_right]

/-- **Whole turns change nothing.** -/
theorem loopTrack_shift (g i : ℕ) (c : C) (S : Set ℝ) (m : ℤ) :
    loopTrack g i c ((fun φ => φ + (m : ℝ) * (2 * Real.pi)) '' S) = loopTrack g i c S := by
  have key : ∀ φ : ℝ, loopPlace g (0, loopRadius i, φ + (m : ℝ) * (2 * Real.pi)) =
      loopPlace g (0, loopRadius i, φ) ∧
      fderiv ℝ (loopPlace g) (0, loopRadius i, φ + (m : ℝ) * (2 * Real.pi)) =
        fderiv ℝ (loopPlace g) (0, loopRadius i, φ) := fun φ => by
    simpa using loopPlace_shift g m (0, loopRadius i, φ)
  ext z
  constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, α, hα, β, hβ, ε, rfl⟩
    exact ⟨φ, hφ, α, hα, β, hβ, ε, by rw [(key φ).1, (key φ).2]⟩
  · rintro ⟨φ, hφ, α, hα, β, hβ, ε, rfl⟩
    exact ⟨_, ⟨φ, hφ, rfl⟩, α, hα, β, hβ, ε, by rw [(key φ).1, (key φ).2]⟩

/-- The differential of a column in the cylindrical coordinates. -/
theorem fderiv_polarColumn {F : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p.2) (hφ : DifferentiableAt ℝ φ p.2.2) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (polarColumn g F φ) p v =
      fderiv ℝ (loopPlace g) (sheetHeight g / 2 * (2 * p.1 - 1), F p.2, φ p.2.2)
        (sheetHeight g * v.1, fderiv ℝ F p.2 v.2, deriv φ p.2.2 * v.2.2) := by
  have hQ : HasFDerivAt
      (fun q : ℝ × ℝ × ℝ => (sheetHeight g / 2 * (2 * q.1 - 1), F q.2, φ q.2.2)) _ p :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 2).sub_const 1 |>.const_mul
      (sheetHeight g / 2)).prodMk ((hF.hasFDerivAt.comp p hasFDerivAt_snd).prodMk
        (hφ.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd.snd))
  have hd : HasFDerivAt (polarColumn g F φ) _ p :=
    (((contDiff_loopPlace g).differentiable (by simp)) _).hasFDerivAt.comp p hQ
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  congr 1
  simp
  ring

/-- Along a curve of constant radius in a column, in its middle plane, the velocity is a multiple
of that of the angle, and across it the height grows. -/
theorem polarColumn_curve {F : ℝ × ℝ → ℝ} {φ γ : ℝ → ℝ} {r t : ℝ} (hF : ContDiff ℝ ∞ F)
    (hφ : ContDiff ℝ ∞ φ) (hγ : Differentiable ℝ γ) (hr : ∀ s, F (γ s, s) = r) :
    polarColumn g F φ (1 / 2, γ t, t) = loopPlace g (0, r, φ t) ∧
      fderiv ℝ (polarColumn g F φ) (1 / 2, γ t, t) (0, deriv γ t, 1) =
        deriv φ t • fderiv ℝ (loopPlace g) (0, r, φ t) (0, 0, 1) ∧
      fderiv ℝ (polarColumn g F φ) (1 / 2, γ t, t) (1, 0, 0) =
        sheetHeight g • fderiv ℝ (loopPlace g) (0, r, φ t) (1, 0, 0) := by
  have hd : HasDerivAt (fun s => F (γ s, s)) (fderiv ℝ F (γ t, t) (deriv γ t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (γ s, s)) t
      (hF.differentiable (by simp) (γ t, t)).hasFDerivAt
      ((hγ t).hasDerivAt.prodMk (hasDerivAt_id t))
  have h0 : fderiv ℝ F (γ t, t) (deriv γ t, 1) = 0 := by
    rw [← hd.deriv, funext hr, deriv_const]
  refine ⟨?_, ?_, ?_⟩
  · simp [polarColumn, hr]
  · rw [fderiv_polarColumn (hF.differentiable (by simp) _) (hφ.differentiable (by simp) _),
      ← map_smul]
    simp [h0, hr]
  · rw [fderiv_polarColumn (hF.differentiable (by simp) _) (hφ.differentiable (by simp) _),
      ← map_smul]
    simp [hr, Prod.mk_zero_zero]

/-- The decorations of a line pushed by such a column are those of a track, and all of them. -/
theorem map_line_track {F : ℝ × ℝ → ℝ} {φ γ : ℝ → ℝ} {i : ℕ} (hF : ContDiff ℝ ∞ F)
    (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (hγ : Differentiable ℝ γ)
    (hr : ∀ s, F (γ s, s) = loopRadius i) (c : C) (S : Set ℝ) :
    (fun z => (polarColumn g F φ z.1, fderiv ℝ (polarColumn g F φ) z.1 z.2.1,
        fderiv ℝ (polarColumn g F φ) z.1 z.2.2.1, z.2.2.2)) ''
      {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C | ∃ t ∈ S, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
        ∃ k : ℝ, z = ((1 / 2, γ t, t), x • ((0, deriv γ t, 1) : ℝ × ℝ × ℝ),
          y • ((1, 0, 0) : ℝ × ℝ × ℝ) + k • ((0, deriv γ t, 1) : ℝ × ℝ × ℝ), c)} =
      loopTrack g i c (φ '' S) := by
  have hH := sheetHeight_pos g
  ext w
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := polarColumn_curve (g := g) (t := t) hF hφ hγ hr
    exact ⟨φ t, mem_image_of_mem φ ht, x * deriv φ t, mul_pos hx (hφd t), y * sheetHeight g,
      mul_pos hy hH, k * deriv φ t, by simp only [map_add, map_smul, h₁, h₂, h₃, smul_smul]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, α, hα, β, hβ, ε, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := polarColumn_curve (g := g) (t := t) hF hφ hγ hr
    refine ⟨_, ⟨t, ht, α / deriv φ t, div_pos hα (hφd t), β / sheetHeight g, div_pos hβ hH,
      ε / deriv φ t, rfl⟩, ?_⟩
    simp only [map_add, map_smul, h₁, h₂, h₃, smul_smul, div_mul_cancel₀ _ (hφd t).ne',
      div_mul_cancel₀ _ hH.ne']

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the row of the loops. -/
theorem mem_boundary_loopRow {a : Fin g → C} {b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    b ∈ (RibbonDiagramB.boundary (loopRow a)).pts ↔
      ∃ i, b = ((1 / 2, rowPort a i), (1, 0), a i, true) := by
  have hend : ∀ i : Fin g,
      RibbonDiagramB.rowEnd (loopRow a) (i.cast (length_ends_loopRow a).symm) = (a i, true) :=
    fun i => (List.getElem_of_eq (RibbonDiagramB.ends_listRow _) _).trans (by simp)
  rw [RibbonDiagramB.mem_boundary_pts_iff]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin g, i.cast (length_ends_loopRow a).symm = j :=
      ⟨j.cast (length_ends_loopRow a), Fin.ext rfl⟩
    exact ⟨i, by rw [hend i]; rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.cast (length_ends_loopRow a).symm, by rw [hend i]; rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the row increase and lie in the open interval. -/
theorem rowPort_spec (a : Fin g → C) :
    StrictMono (rowPort a) ∧ ∀ i, rowPort a i ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun _ _ h => RibbonDiagramB.strictMono_rowY (loopRow a) h,
    fun _ => RibbonDiagramB.rowY_mem (loopRow a) _⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The straight strand of a window is a piece of its loop.** -/
theorem map_rowLines_window (g i : ℕ) (c : C) (S : Set ℝ) :
    (Figure.map (windowColumn g i) (rowLines (.of (c, true)) (fun a _ => a) S, ∅)).1 =
      loopTrack g i c (windowTurn '' S) := by
  refine Eq.trans ?_ (map_line_track (F := windowSpan i) (γ := fun _ => 1 / 2)
    (by unfold windowSpan; fun_prop) contDiff_windowTurn deriv_windowTurn_pos
    (differentiable_const _) (fun s => by simp [windowSpan]) c S)
  show _ '' _ = _ '' _
  congr 1
  ext z
  simp [rowLines, RibbonDiagramB.boundary, RibbonDiagramB.point, outward]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A window that is straight in its middle shows a piece of its loop there. -/
theorem window_track {i : ℕ} {c : C} {G : Figure C}
    (h : IsStraightOver (windowColumn g i) midHeights (some c) G) :
    {z ∈ G.1 | z.1 ∈ windowColumn g i '' overSquare midHeights} =
      loopTrack g i c (Icc (-(11 / 16 * Real.pi)) (11 / 16 * Real.pi)) := by
  obtain ⟨-, h₁, h₂, -⟩ := windowTurn_values
  rw [← h₁, ← h₂, ← contDiff_windowTurn.continuous.continuousOn.image_Icc_of_monotoneOn
    (by norm_num) (strictMono_windowTurn.monotone.monotoneOn _), ← map_rowLines_window]
  ext z
  constructor
  · rintro ⟨hz, hm⟩
    obtain ⟨_, ⟨⟩, t, ht, a, ha, b, hb, κ, rfl⟩ := (h.1 z hm).1 hz
    exact ⟨_, mem_rowLines_of.2 ⟨t, ht, a, ha, b, hb, κ, rfl⟩, rfl⟩
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨t, ht, a, ha, b, hb, κ, rfl⟩ := mem_rowLines_of.1 hz
    have hm : ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ overSquare midHeights :=
      ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩
    exact ⟨(h.1 _ (mem_image_of_mem _ hm)).2 ⟨c, rfl, t, ht, a, ha, b, hb, κ, rfl⟩,
      mem_image_of_mem _ hm⟩

/-- The bends are differentiable. -/
theorem differentiable_legPath (y : ℝ) : Differentiable ℝ (legPath y) := by
  have := contDiff_legBlend.differentiable (by simp)
  unfold legPath
  fun_prop

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The bent lines over the row are pieces of the loops.** -/
theorem map_rowLines_sector {a : Fin g → C} {τ : ℝ → ℝ} (hτ : IsPortMap g (rowPort a) τ)
    (S : Set ℝ) :
    (Figure.map (sectorColumn g τ) (rowLines (loopRow a) legPath S, ∅)).1 =
      ⋃ i : Fin g, loopTrack g i (a i) (sectorTurn '' S) := by
  have hF : ContDiff ℝ ∞ (sectorSpan g τ) :=
    (contDiff_loopScale g).comp (contDiff_const.mul (hτ.smooth.comp contDiff_straightened))
  have key := fun i : Fin g => map_line_track (g := g) (F := sectorSpan g τ)
    (γ := legPath (rowPort a i)) hF contDiff_sectorTurn deriv_sectorTurn_pos
    (differentiable_legPath _) (i := i) (fun s => by
      have : (1 : ℝ) ≤ g := by exact_mod_cast (show 0 < g from (Nat.zero_le _).trans_lt i.2)
      simp only [sectorSpan, legPath, straightened_leg, hτ.port]
      rw [mul_div_cancel₀ _ (show 4 * (g : ℝ) - 1 ≠ 0 by linarith), loopScale_middle i.2]) (a i) S
  simp only [← key, ← image_iUnion]
  show _ '' _ = _ '' _
  congr 1
  ext z
  simp only [rowLines, mem_ofPred_eq, mem_iUnion, mem_boundary_loopRow]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, t, ht, x, hx, y, hy, k, rfl⟩
    exact ⟨i, t, ht, x, hx, y, hy, k, by simp [outward]⟩
  · rintro ⟨i, t, ht, x, hx, y, hy, k, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, t, ht, x, hx, y, hy, k, by simp [outward]⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Where the legs have not started the bent lines are straight. -/
theorem rowLines_legPath_of_free (X : FreeMonoidalCategory (C × Bool)) {S : Set ℝ}
    (hS : ∀ t ∈ S, t < 1 / 9 ∨ 8 / 9 < t) :
    rowLines X legPath S = rowLines X (fun a _ => a) S := by
  have key : ∀ y, ∀ t ∈ S, legPath y t = y ∧ deriv (legPath y) t = 0 := by
    intro y t ht
    have he : legPath y =ᶠ[𝓝 t] fun _ => y := by
      rcases hS t ht with h | h
      · filter_upwards [Iio_mem_nhds h] with s hs
        simp [legPath, legBlend_eq_zero (Or.inl hs.le)]
      · filter_upwards [Ioi_mem_nhds h] with s hs
        simp [legPath, legBlend_eq_zero (Or.inr hs.le)]
    exact ⟨he.eq_of_nhds, by rw [he.deriv_eq, deriv_const]⟩
  ext z
  constructor <;> rintro ⟨b, hb, t, ht, x, hx, y, hy, k, rfl⟩ <;>
    exact ⟨b, hb, t, ht, x, hx, y, hy, k, by simp [key b.1.2 t ht]⟩

/-- The legs of a coupon follow the bend. -/
theorem leg_eq_legPath (top : Bool) (y : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    RibbonDiagramB.leg top y s =
        (1 / 2, legPath y ((if top then 2 / 3 else 0) + s / 3),
          (if top then 2 / 3 else 0) + s / 3) ∧
      deriv (RibbonDiagramB.leg top y) s = (1 / 3 : ℝ) •
        ((0, deriv (legPath y) ((if top then 2 / 3 else 0) + s / 3), 1) : ℝ × ℝ × ℝ) := by
  set o : ℝ := if top then 2 / 3 else 0 with ho
  have he : RibbonDiagramB.leg top y =ᶠ[𝓝 s]
      fun u => (1 / 2, legPath y (o + u / 3), o + u / 3) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < s by linarith [hs.1])
      (show s < 2 by linarith [hs.2])] with u hu
    rw [RibbonDiagramB.leg_apply, legPath, ho, legBlend_leg top ⟨hu.1.le, hu.2.le⟩]
  refine ⟨he.eq_of_nhds, ?_⟩
  have hu : HasDerivAt (fun u : ℝ => o + u / 3) (1 / 3) s :=
    ((hasDerivAt_id s).div_const 3).const_add o
  rw [he.deriv_eq]
  refine (((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    (((differentiable_legPath y _).hasDerivAt.comp s hu).prodMk hu)).deriv).trans ?_
  simp [mul_comm]

/-- **The ribbons of a coupon in the column** are the bent lines off the square. -/
theorem columnFigure_coupon_fst_legPath (X : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj X) :
    (columnFigure (RibbonDiagramB.coupon X X f)).1 =
      rowLines X legPath (Ioc (-1) (1 / 3) ∪ Ico (2 / 3) 2) := by
  have hE : ∀ z, z ∈ (RibbonDiagramB.coupon X X f).figure.1 ↔
      z ∈ rowLines X legPath (Icc 0 (1 / 3) ∪ Icc (2 / 3) 1) := by
    intro z
    show z ∈ ((⨆ w ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X),
        RibbonDiagramB.legFigure false w.1 w.2).1 ∪
      (⨆ w ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X),
        RibbonDiagramB.legFigure true w.1 w.2).1) ∪ ∅ ↔ _
    rw [union_empty, mem_union, RibbonDiagramB.mem_iSup_legFigure_iff,
      RibbonDiagramB.mem_iSup_legFigure_iff, rowLines, mem_ofPred_eq]
    have fwd : ∀ top : Bool, (∃ j, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (RibbonDiagramB.leg top (RibbonDiagramB.rowY X j) s,
          (a * outward (RibbonDiagramB.rowEnd X j).2) •
            deriv (RibbonDiagramB.leg top (RibbonDiagramB.rowY X j)) s,
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
            c • deriv (RibbonDiagramB.leg top (RibbonDiagramB.rowY X j)) s,
          (RibbonDiagramB.rowEnd X j).1)) ↔
        ∃ b ∈ (RibbonDiagramB.boundary X).pts,
          ∃ u ∈ Icc (if top then 2 / 3 else 0) ((if top then 2 / 3 else 0) + 1 / 3 : ℝ),
            ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ, z = ((1 / 2, legPath b.1.2 u, u),
              (x * outward b.2.2.2) • ((0, deriv (legPath b.1.2) u, 1) : ℝ × ℝ × ℝ),
              y • ((1, 0, 0) : ℝ × ℝ × ℝ) + k • ((0, deriv (legPath b.1.2) u, 1) : ℝ × ℝ × ℝ),
              b.2.2.1) := by
      intro top
      set o : ℝ := if top then 2 / 3 else 0 with ho
      constructor
      · rintro ⟨j, s, hs, a, ha, b, hb, c, rfl⟩
        obtain ⟨h₁, h₂⟩ := leg_eq_legPath top (RibbonDiagramB.rowY X j) hs
        refine ⟨_, (RibbonDiagramB.mem_boundary_pts_iff X).2 ⟨j, rfl⟩, o + s / 3,
          ⟨by linarith [hs.1], by linarith [hs.2]⟩, a / 3, by positivity, b, hb, c / 3, ?_⟩
        rw [h₁, h₂, smul_smul, smul_smul, ← ho]
        congr 3 <;> ring_nf
      · rintro ⟨_, hb', u, hu, x, hx, y, hy, k, rfl⟩
        obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff X).1 hb'
        have hs : 3 * (u - o) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        obtain ⟨h₁, h₂⟩ := leg_eq_legPath top (RibbonDiagramB.rowY X j) hs
        refine ⟨j, 3 * (u - o), hs, 3 * x, by positivity, y, hy, 3 * k, ?_⟩
        rw [h₁, h₂, smul_smul, smul_smul, ← ho, show o + 3 * (u - o) / 3 = u by ring]
        congr 3 <;> ring_nf
    rw [fwd false, fwd true]
    simp only [Bool.false_eq_true, if_false, if_true, zero_add,
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, mem_union]
    constructor
    · rintro (⟨b, hb, u, hu, r⟩ | ⟨b, hb, u, hu, r⟩)
      exacts [⟨b, hb, u, Or.inl hu, r⟩, ⟨b, hb, u, Or.inr hu, r⟩]
    · rintro ⟨b, hb, u, hu | hu, r⟩
      exacts [Or.inl ⟨b, hb, u, hu, r⟩, Or.inr ⟨b, hb, u, hu, r⟩]
  have hrows : ∀ c : ℝ, c + 1 ≤ 0 ∨ 1 ≤ c →
      ∀ z, z ∈ ((RibbonDiagramB.boundary X).cylinder.map (shift c)).1 ↔
        z ∈ rowLines X legPath (Icc c (c + 1)) := by
    intro c hc z
    rw [mem_shift_cylinder, rowLines_legPath_of_free X fun t ht => ?_]
    rcases hc with h | h
    · exact Or.inl (by linarith [ht.2])
    · exact Or.inr (by linarith [ht.1])
  have hmono : ∀ {S T : Set ℝ}, S ⊆ T → rowLines X legPath S ⊆ rowLines X legPath T :=
    fun h z ⟨b, hb, u, hu, r⟩ => ⟨b, hb, u, h hu, r⟩
  ext z
  show (z ∈ _ ∪ _ ∪ _ ∧ z.1 ∈ columnSlab) ↔ _
  rw [mem_union, mem_union, hE, hrows (-1) (Or.inl (by norm_num)), hrows 1 (Or.inr le_rfl)]
  constructor
  · rintro ⟨h, hz⟩
    obtain ⟨b, hb, u, hu, x, hx, y, hy, k, rfl⟩ :
        z ∈ rowLines X legPath (Icc (-1) (1 / 3) ∪ Icc (2 / 3) 2) := by
      rcases h with (h | h) | h
      · exact hmono (fun t ht => Or.inl ⟨ht.1, by linarith [ht.2]⟩) h
      · refine hmono (union_subset_union ?_ ?_) h <;>
          exact Icc_subset_Icc (by norm_num) (by norm_num)
      · exact hmono (fun t ht => Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩) h
    refine ⟨b, hb, u, ?_, x, hx, y, hy, k, rfl⟩
    exact hu.imp (fun h => ⟨hz.2.1, h.2⟩) fun h => ⟨h.1, hz.2.2⟩
  · rintro ⟨b, hb, u, hu, x, hx, y, hy, k, rfl⟩
    obtain ⟨-, -, hb₀, hb₁⟩ := RibbonDiagramB.boundary_point_shape hb
    obtain ⟨hl₀, hl₁⟩ := legBlend_mem u
    refine ⟨?_, ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_⟩
    · rcases hu with h | h
      · rcases le_or_gt u 0 with h' | h'
        · exact Or.inl (Or.inl ⟨b, hb, u, ⟨h.1.le, by linarith⟩, x, hx, y, hy, k, rfl⟩)
        · exact Or.inl (Or.inr ⟨b, hb, u, Or.inl ⟨h'.le, h.2⟩, x, hx, y, hy, k, rfl⟩)
      · rcases le_or_gt u 1 with h' | h'
        · exact Or.inl (Or.inr ⟨b, hb, u, Or.inr ⟨h.1, h'⟩, x, hx, y, hy, k, rfl⟩)
        · exact Or.inr ⟨b, hb, u, ⟨h'.le, by linarith [h.2]⟩, x, hx, y, hy, k, rfl⟩
    · show 0 ≤ legPath b.1.2 u
      simp only [legPath]
      nlinarith
    · show legPath b.1.2 u ≤ 1
      simp only [legPath]
      nlinarith
    · rcases hu with h | h
      · exact ⟨h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
      · exact ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩

end ShortProofs.SurgeryHQFT

end
