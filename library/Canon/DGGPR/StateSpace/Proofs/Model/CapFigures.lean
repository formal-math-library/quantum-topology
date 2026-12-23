/-
What the column with a cap shows in the cube of the bend.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Factor
import Canon.DGGPR.StateSpace.Proofs.Model.CapChart
import Canon.DGGPR.StateSpace.Proofs.Model.CapExpression

/-!
# The figures in the column with a cap

In the cube a coupon under straight ribbons is upright ribbons over the abscissae of its ends.
With the cap between them two of these stop at the depth `2` and are joined by the arch.

## Main results

* `FieldTheoryResults.DGGPR.IsCapColumn.fst_image_straightColumn`.
* `FieldTheoryResults.DGGPR.cubeBand_legs`: the arch along its legs.
* `FieldTheoryResults.DGGPR.IsCapColumn.fst_image_cappedColumn`.
* `FieldTheoryResults.DGGPR.IsCapColumn.isSameCoupon_capChart`: the coupon is that of a filling.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
  DGGPR.Finger
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (layer layer_pos)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {b : Bool} {C : Type u}

/-! ### The legs of the arch -/

theorem abs_sub_capCentre_of_mem_capLegs {D : C} {a : ℝ × C × Bool} (ha : a ∈ capLegs b D) :
    |a.1 - capCentre b| = 9 / 50 := by
  simp only [capLegs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> norm_num

/-- **Along its legs the band of the arch is upright ribbons.** -/
theorem cubeBand_legs (D : C) {J : Set ℝ} (hJ : J ⊆ Icc 1 2) :
    cubeBand (archWindow g b) D {t | arch t 2 ∈ J} =
      cubeLines g (capLegs b D) fun _ => rowTime g '' J := by
  have key : ∀ (t σ : ℝ), |σ| = 1 → 0 ≤ σ * t → t ^ 2 ∈ Icc (1 / 2 : ℝ) (19 / 25) →
      ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), archWindow g b (arch t) =
          (Handlebody.xinv g (capCentre b + 9 / 50 * σ), 1 / 2, rowTime g (arch t 2)) ∧
        fderiv ℝ (archWindow g b) (arch t) acrossDir = (0, -c, 0) ∧
        fderiv ℝ (archWindow g b) (arch t) (deriv arch t) = (0, 0, -(σ * d)) := by
    intro t σ hσ h0 ht
    obtain ⟨c, hc, hcross⟩ := exists_fderiv_archWindow g b t
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hne : t ≠ 0 := fun h => by norm_num [h] at ht
    have hpos : 0 < σ * t := lt_of_le_of_ne h0 (by
      rintro e
      rcases mul_eq_zero.1 e.symm with h | h
      · norm_num [h] at hσ2
      · exact hne h)
    have hev : (fun r => archWindow g b (arch r)) =ᶠ[𝓝 t] fun r =>
        (Handlebody.xinv g (capCentre b + 9 / 50 * σ), 1 / 2,
          rowTime g (rise ((1 + r ^ 2) / 2))) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const_mul σ)).mem_nhds hpos,
        ((continuous_pow 2).continuousAt (x := t)).preimage_mem_nhds
          (Icc_mem_nhds (show (2 / 5 : ℝ) < t ^ 2 by linarith [ht.1])
            (show t ^ 2 < 21 / 25 by linarith [ht.2]))] with r hr hr2
      rw [archWindow_arch, arch_apply_two, arch_eq_leg hσ (le_of_lt hr) hr2.1 hr2.2]
      simp [legOffset_of_sq_eq_one hσ2, capCentre]
    have e := hev.eq_of_nhds
    rw [← arch_apply_two] at e
    have hd : HasDerivAt (fun r => archWindow g b (arch r))
        (0, 0, deriv (rowTime g) (rise ((1 + t ^ 2) / 2)) * (deriv rise ((1 + t ^ 2) / 2) * t))
        t := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      refine (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk ?_)
      refine HasDerivAt.comp (h₂ := rowTime g) t
        ((contDiff_rowTime g).differentiable (by simp) _).hasDerivAt ?_
      have hr : HasDerivAt (fun r : ℝ => (1 + r ^ 2) / 2) t t := by
        simpa using (((hasDerivAt_id t).pow 2).const_add 1).div_const 2
      exact (rise.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt.comp t hr
    have hd' := ((contDiff_archWindow g b).differentiable (by simp) (arch t)).hasFDerivAt
      |>.comp_hasDerivAt t (contDiff_arch.differentiable (by simp) t).hasDerivAt
    refine ⟨c, hc, -(deriv (rowTime g) (rise ((1 + t ^ 2) / 2)) *
      (deriv rise ((1 + t ^ 2) / 2) * (σ * t))), ?_, e, hcross, (hd'.unique hd).trans ?_⟩
    · exact neg_pos.2 (mul_neg_of_neg_of_pos (deriv_rowTime_neg g _)
        (mul_pos (deriv_rise_pos _) hpos))
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      linear_combination (-(deriv (rowTime g) (rise ((1 + t ^ 2) / 2)) *
        deriv rise ((1 + t ^ 2) / 2) * t)) * hσ2
  have entry : ∀ top : Bool, ((capCentre b + 9 / 50 * outward top, D, !top) : ℝ × C × Bool) ∈
      capLegs b D := fun top => by cases top <;> simp [capLegs, outward, sub_eq_add_neg]
  ext z
  constructor
  · rintro ⟨t, ht, α, hα, β, hβ, γ, rfl⟩
    have ht' : arch t 2 ∈ J := ht
    obtain ⟨top, h0⟩ : ∃ top : Bool, 0 ≤ outward top * t := by
      rcases le_total 0 t with h | h
      exacts [⟨true, by simpa [outward] using h⟩, ⟨false, by simpa [outward] using h⟩]
    have h2 : t ^ 2 ∈ Icc (1 / 2 : ℝ) (19 / 25) := by
      constructor
      · by_contra h
        exact ((arch_height_lt_one_iff t).2 (not_le.1 h)).not_ge (hJ ht').1
      · obtain ⟨h, h'⟩ := arch_le_two_iff.1 (hJ ht').2
        nlinarith [capEnd_sq.2]
    obtain ⟨c, hc, d, hd, e, e1, e2⟩ := key t (outward top)
      (by cases top <;> simp [outward]) h0 h2
    refine ⟨_, entry top, _, mem_image_of_mem _ ht', α * d, mul_pos hα hd, β * c, mul_pos hβ hc,
      -(γ * (outward top * d)), ?_⟩
    rw [e, e1, e2]
    cases top <;> simp [outward]
  · rintro ⟨a, ha, _, ⟨u, hu, rfl⟩, x, hx, y, hy, w, rfl⟩
    obtain ⟨top, rfl⟩ : ∃ top : Bool,
        ((capCentre b + 9 / 50 * outward top, D, !top) : ℝ × C × Bool) = a := by
      simp only [capLegs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      exacts [⟨false, by simp [outward, sub_eq_add_neg]⟩, ⟨true, by simp [outward]⟩]
    obtain ⟨t, ht0, h1, h2, et⟩ := exists_arch_height_eq (σ := outward top)
      (by cases top <;> simp [outward]) (u := u) ⟨(hJ hu).1, (hJ hu).2.trans (by norm_num)⟩
    have eu : arch t 2 = u := by simp [et]
    obtain ⟨c, hc, d, hd, e, e1, e2⟩ := key t (outward top)
      (by cases top <;> simp [outward]) ht0.le ⟨h1, h2⟩
    refine ⟨t, show arch t 2 ∈ J by rwa [eu], x / d, div_pos hx hd, y / c, div_pos hy hc,
      -(w * outward top) / d, ?_⟩
    rw [e, e1, e2, eu]
    have hc0 := hc.ne'
    have hd0 := hd.ne'
    cases top <;> simp [outward] <;> field_simp <;> simp

/-! ### Straight ribbons -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight ribbons over a juxtaposition are those of the two rows in their halves. -/
theorem fst_cylinder_tensor (A B : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.boundary (A.tensor B)).cylinder.1 =
      ((RibbonDiagramB.boundary A).cylinder.map (Block.tube fun _ => Block.lHalf)).1 ∪
        ((RibbonDiagramB.boundary B).cylinder.map (Block.tube fun _ => Block.rHalf)).1 := by
  have hl : ∀ p v : ℝ × ℝ × ℝ, fderiv ℝ (Block.tube fun _ => Block.lHalf) p v =
      (v.1, v.2.1 / 2, v.2.2) := fun p v => by
    have e : (Block.tube fun _ => Block.lHalf) = fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 / 2, q.2.2) := by
      funext q
      simp [Block.tube, Block.lHalf, Block.rect, Block.app]
      ring
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).mul_const (1 / 2 : ℝ)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))))
    rw [e, (h.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [div_eq_mul_inv])
      ).fderiv]
    simp [div_eq_inv_mul]
  have hr : ∀ p v : ℝ × ℝ × ℝ, fderiv ℝ (Block.tube fun _ => Block.rHalf) p v =
      (v.1, v.2.1 / 2, v.2.2) := fun p v => by
    have e : (Block.tube fun _ => Block.rHalf) =
        fun q : ℝ × ℝ × ℝ => (q.1, 1 / 2 + q.2.1 / 2, q.2.2) := by
      funext q
      simp [Block.tube, Block.rHalf, Block.rect, Block.app]
      ring
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      (((((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).mul_const (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))))
    rw [e, (h.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [div_eq_mul_inv])
      ).fderiv]
    simp [div_eq_inv_mul]
  ext z
  simp only [Boundary.cylinder, Figure.map, mem_union, mem_image, mem_ofPred_eq, mem_boundary_iff,
    rowSpots_tensor, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩
    · refine Or.inl ⟨_, ⟨_, ⟨a, ha, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩, ?_⟩
      simp only [hl]
      simp [Block.tube, Block.lHalf, Block.rect, Block.app]
      ring
    · refine Or.inr ⟨_, ⟨_, ⟨a, ha, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩, ?_⟩
      simp only [hr]
      simp [Block.tube, Block.rHalf, Block.rect, Block.app]
      ring
  · rintro (⟨_, ⟨_, ⟨a, ha, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩, rfl⟩ |
      ⟨_, ⟨_, ⟨a, ha, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩, rfl⟩)
    · refine ⟨_, ⟨_, Or.inl ⟨a, ha, rfl⟩, rfl⟩, s, hs, x, hx, y, hy, w, ?_⟩
      simp only [hl]
      simp [Block.tube, Block.lHalf, Block.rect, Block.app]
      ring
    · refine ⟨_, ⟨_, Or.inr ⟨a, ha, rfl⟩, rfl⟩, s, hs, x, hx, y, hy, w, ?_⟩
      simp only [hr]
      simp [Block.tube, Block.rHalf, Block.rect, Block.app]
      ring

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem fst_cylinder_unit : ((RibbonDiagramB.boundary (FreeMonoidalCategory.unit :
    FreeMonoidalCategory (C × Bool))).cylinder).1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨p, hp, -⟩ := hz
  exact hp

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_block (F : Figure C) : ((F.map (Block.tube fun _ => Block.lHalf)).map
    (Block.tube fun _ => Block.rHalf)).map (squeeze true) = F.map turnBox := by
  have hl := (Block.contDiff_tube_const Block.lHalf).differentiable (by simp)
  have hr := (Block.contDiff_tube_const Block.rHalf).differentiable (by simp)
  have hsq : ContDiff ℝ ∞ (squeeze true) := by unfold squeeze; fun_prop
  rw [Figure.map_map hl hr, Figure.map_map (hr.comp hl) (hsq.differentiable (by simp)), turnBox_eq]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight ribbons over a row with a middle part are those beside it and those of it. -/
theorem fst_cylinder_middle (L R P : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.boundary (L.tensor (P.tensor R))).cylinder.1 =
      (RibbonDiagramB.boundary (L.tensor (FreeMonoidalCategory.unit.tensor R))).cylinder.1 ∪
        (((RibbonDiagramB.boundary P).cylinder.map (Block.tube fun _ => Block.lHalf)).map
          (Block.tube fun _ => Block.rHalf)).1 := by
  simp only [fst_cylinder_tensor, Figure.map, image_union, fst_cylinder_unit, image_empty,
    empty_union]
  tauto_set

/-- The ribbons of a column over a coupon. -/
theorem mem_straightColumn (Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj Y) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (columnFigure ((RibbonDiagramB.coupon _ Y f).comp (RibbonDiagramB.id Y))).1 ↔
      (z ∈ ((RibbonDiagramB.coupon _ Y f).figure.map (squeeze false)).1 ∨
      z ∈ ((RibbonDiagramB.boundary Y).cylinder.map (squeeze true)).1 ∨
      z ∈ ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1) ∧ z.1 ∈ columnSlab := by
  change z ∈ {z ∈ ((RibbonDiagramB.boundary (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).cylinder.map (shift (-1))).1 ∪
        (((RibbonDiagramB.coupon _ Y f).figure.map (squeeze false)).1 ∪
          ((RibbonDiagramB.boundary Y).cylinder.map (squeeze true)).1) ∪
        ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} ↔ _
  simp only [mem_ofPred_eq, mem_union, or_assoc]
  simp only [Figure.map, fst_cylinder_unit, image_empty, mem_empty_iff_false, false_or]

/-- The ribbons of a column with a cap. -/
theorem mem_cappedColumn (y z : ℝ → ℝ) (L R : FreeMonoidalCategory (C × Bool)) (D : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor ((capRow D).tensor R)))
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    w ∈ (cappedColumn y z L R D f).1 ↔
      (w ∈ ((RibbonDiagramB.coupon _ _ f).figure.map (squeeze false)).1 ∨
      w ∈ ((RibbonDiagramB.boundary (L.tensor (FreeMonoidalCategory.unit.tensor R))).cylinder.map
        (squeeze true)).1 ∨
      w ∈ ((capFigure y z D).map turnBox).1 ∨
      w ∈ ((RibbonDiagramB.boundary (L.tensor (FreeMonoidalCategory.unit.tensor R))).cylinder.map
        (shift 1)).1) ∧ w.1 ∈ columnSlab := by
  have hS : ((blockLayer L R (capFigure y z D)).map (squeeze true)).1 =
      ((RibbonDiagramB.boundary (L.tensor (FreeMonoidalCategory.unit.tensor R))).cylinder.map
        (squeeze true)).1 ∪ ((capFigure y z D).map turnBox).1 := by
    rw [← map_block]
    simp only [blockLayer, Figure.map, fst_cylinder_tensor, Prod.fst_sup, sup_eq_union,
      image_union, fst_cylinder_unit, image_empty, empty_union]
    tauto_set
  change w ∈ {w ∈ ((RibbonDiagramB.boundary (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).cylinder.map (shift (-1))).1 ∪
        (((RibbonDiagramB.coupon _ _ f).figure.map (squeeze false)).1 ∪
          ((blockLayer L R (capFigure y z D)).map (squeeze true)).1) ∪
        ((RibbonDiagramB.boundary (L.tensor (FreeMonoidalCategory.unit.tensor R))).cylinder.map
          (shift 1)).1 | w.1 ∈ columnSlab} ↔ _
  simp only [hS, mem_ofPred_eq, mem_union, or_assoc]
  simp only [Figure.map, fst_cylinder_unit, image_empty, mem_empty_iff_false, false_or]

/-- A straight ribbon not in the column with a cap is over the middle part, above the coupon. -/
theorem middle_of_notMem_cappedColumn {y z : ℝ → ℝ} {L R : FreeMonoidalCategory (C × Bool)}
    {D : C}
    {f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor ((capRow D).tensor R))}
    {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hw : w ∈ (columnFigure ((RibbonDiagramB.coupon _ _ f).comp (RibbonDiagramB.id _))).1)
    (hw' : w ∉ (cappedColumn y z L R D f).1) :
    1 / 2 ≤ w.1.2.2 ∧ w.1.2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
  obtain ⟨h, hslab⟩ := (mem_straightColumn _ f w).1 hw
  rw [mem_cappedColumn] at hw'
  rcases h with h | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact absurd ⟨Or.inl h, hslab⟩ hw'
  · rcases (fst_cylinder_middle L R (capRow D)).subset hv with hv' | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · exact absurd ⟨Or.inr (Or.inl ⟨v, hv', rfl⟩), hslab⟩ hw'
    · obtain ⟨-, hy, ht⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary _) hu
      simp [squeeze, level, Block.tube, Block.lHalf, Block.rHalf, Block.rect, Block.app]
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hy.1, hy.2, ht.1]
  · rcases (fst_cylinder_middle L R (capRow D)).subset hv with hv' | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · exact absurd ⟨Or.inr (Or.inr (Or.inr ⟨v, hv', rfl⟩)), hslab⟩ hw'
    · obtain ⟨-, hy, ht⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary _) hu
      simp [shift, Block.tube, Block.lHalf, Block.rHalf, Block.rect, Block.app]
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hy.1, hy.2, ht.1]

namespace IsCapColumn

variable {X h₀ h₁ : ℝ → ℝ} {κ : ℝ} (hc : IsCapColumn g b X h₀ h₁)
include hc

/-- **A coupon under straight ribbons is upright ribbons in the cube.** -/
theorem fst_image_straightColumn (hκ : 0 < κ) (Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj Y) :
    ((columnFigure ((RibbonDiagramB.coupon _ Y f).comp (RibbonDiagramB.id Y))).map
        (capChart g b X h₀ h₁ κ)).1 =
      cubeLines g ((rowSpots Y).map fun c => (X c.1, c.2))
        fun a => Ico (1 / 6) (capTime b h₀ h₁ a 2) := by
  have e : ∀ F : Figure C, F.map (capChart g b X h₀ h₁ κ) =
      (F.map (couponColumn X id)).map (capPlace g b h₀ h₁ κ) := fun F => by
    rw [Figure.map_map ((contDiff_couponColumn hc.contDiff_abscissa contDiff_id).differentiable
      (by simp)) (hc.contDiff_capPlace.differentiable (by simp))]
    rfl
  rw [e]
  show (fun z => _) '' _ = _
  rw [map_couponColumn hc.contDiff_abscissa contDiff_id (fun t => by simp),
    hc.image_straightPoints hκ]
  refine cubeLines_congr fun a _ => ?_
  rw [id, hc.capTime_low ⟨by norm_num, le_rfl⟩, hc.low_values.2.2.1]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The cap is the arch down to the depth `2`. -/
theorem image_capFigure (hκ : 0 < κ) (D : C) :
    ((capFigure capSide (capLevel g) D).map fun q => capChart g b X h₀ h₁ κ (turnBox q)).1 =
      cubeBand (archWindow g b) D {t | arch t 2 ≤ 2} := by
  set P := fun q : ℝ × ℝ × ℝ => capChart g b X h₀ h₁ κ (turnBox q) with hP
  have hPd : Differentiable ℝ P :=
    (hc.contDiff_capChart.differentiable (by simp)).comp (contDiff_turnBox.differentiable (by simp))
  have hp := isCapProfile_arch g
  have hR := capRange_pos g
  set γ₀ : ℝ → ℝ × ℝ × ℝ := fun s => ((1 / 2 : ℝ), capSide s, capLevel g s) with hγ₀
  have hside : ∀ s, capSide s ∈ Icc (23 / 100 : ℝ) (77 / 100) := fun s => by
    obtain ⟨f1, f2⟩ := abs_lt.1 (abs_legOffset_lt (arch (capParam s) 1))
    constructor <;> unfold capSide <;> linarith
  have htop : ∀ s, capLevel g s ≤ 1 := fun s => by
    rw [capLevel, div_le_one hR]
    exact sub_le_sub_right ((strictAnti_rowTime g).antitone
      ((by norm_num : (1 / 3 : ℝ) ≤ 2 / 3).trans (two_thirds_le_arch_height _))) _
  have hbot : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ capLevel g s := fun s hs => by
    refine div_nonneg (sub_nonneg.2 ((strictAnti_rowTime g).antitone
      (arch_le_two_iff.2 (capParam_mem hs)))) hR.le
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ),
      (fun r => P (γ₀ r)) =ᶠ[𝓝 s] (fun r => archWindow g b (arch (capParam r))) ∧
        fderiv ℝ P (γ₀ s) (1, 0, 0) =
          k • fderiv ℝ (archWindow g b) (arch (capParam s)) acrossDir := by
    intro s hs
    obtain ⟨c, hc0, hcross⟩ := exists_fderiv_archWindow g b (capParam s)
    refine ⟨κ * (4 / 5 * layer) / c, div_pos (mul_pos hκ (mul_pos (by norm_num) layer_pos)) hc0,
      ?_, ?_⟩
    · filter_upwards [(hp.contDiff_height.continuous.continuousAt (x := s)).eventually
        (eventually_ge_nhds (show (-(1 / 12) : ℝ) < capLevel g s by linarith [hbot s hs]))]
        with r hr
      simp only [hP]
      rw [(hc.capChart_turnBox (q := γ₀ r) rfl (hside r) ⟨hr, htop r⟩).1, archWindow_arch]
      refine Prod.ext (congrArg (Handlebody.xinv g) ?_) (Prod.ext rfl ?_)
      · simp only [hγ₀, capSide, capCentre]
        ring
      · simp only [hγ₀, capLevel, mul_div_cancel₀ _ hR.ne']
        ring
    · simp only [hP]
      rw [(hc.capChart_turnBox (κ := κ) (q := γ₀ s) rfl (hside s)
        ⟨by linarith [hbot s hs], htop s⟩).2, hcross]
      simp [hc0.ne']
  rw [map_capFigure capEnd_pos hp hPd ((contDiff_archWindow g b).differentiable (by simp)) key]
  exact congrArg _ (Set.ext fun t => arch_le_two_iff.symm)

/-- **The column with a cap in the cube**: upright ribbons over the other ends, the legs of the
cap up to the depth `2`, and the arch above it. -/
theorem fst_image_cappedColumn (hκ : 0 < κ) (L R : FreeMonoidalCategory (C × Bool)) (D : C)
    (lL lR : List (ℝ × C × Bool))
    (hP : (rowSpots (L.tensor ((capRow D).tensor R))).map (fun c => (X c.1, c.2)) =
      lL ++ capLegs b D ++ lR)
    (h0 : (rowSpots (L.tensor (FreeMonoidalCategory.unit.tensor R))).map
      (fun c => (X c.1, c.2)) = lL ++ lR)
    (hfar : ∀ a ∈ lL ++ lR, 3 / 10 ≤ |a.1 - capCentre b|)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor ((capRow D).tensor R))) :
    ((cappedColumn capSide (capLevel g) L R D f).map (capChart g b X h₀ h₁ κ)).1 =
      cubeLines g (lL ++ lR) (fun a => Ico (1 / 6) (capTime b h₀ h₁ a 2)) ∪
        cubeLines g (capLegs b D) (fun _ => Ico (1 / 6) (rowTime g 2)) ∪
        cubeBand (archWindow g b) D {t | arch t 2 ≤ 2} := by
  set P := capChart g b X h₀ h₁ κ with hPdef
  set φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C →
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
    fun z => (P z.1, fderiv ℝ P z.1 z.2.1, fderiv ℝ P z.1 z.2.2.1, z.2.2.2) with hφ
  set Y := L.tensor ((capRow D).tensor R)
  set Y₀ := L.tensor (FreeMonoidalCategory.unit.tensor R)
  set straight := (columnFigure ((RibbonDiagramB.coupon _ Y f).comp (RibbonDiagramB.id Y))).1
  have hline : φ '' straight = cubeLines g (lL ++ capLegs b D ++ lR)
      fun a => Ico (1 / 6) (capTime b h₀ h₁ a 2) := by
    have h := hc.fst_image_straightColumn hκ Y f
    rw [hP] at h
    exact h
  have hQimage : φ '' ((capFigure capSide (capLevel g) D).map turnBox).1 =
      cubeBand (archWindow g b) D {t | arch t 2 ≤ 2} := by
    rw [← hc.image_capFigure hκ D]
    show ((Figure.map turnBox _).map P).1 = _
    rw [Figure.map_map (contDiff_turnBox.differentiable (by simp))
      (hc.contDiff_capChart.differentiable (by simp))]
    rfl
  have hnear : ∀ a ∈ capLegs b D, ∀ o, capTime b h₀ h₁ a.1 o = h₁ o := fun a ha o =>
    capTime_near ((abs_sub_capCentre_of_mem_capLegs ha).trans_le (by norm_num)) o
  have hhalf : h₁ (1 / 2) = rowTime g 2 := by
    rw [hc.high_middle _ ⟨by norm_num, by norm_num⟩]
    ring
  have hspot : ∀ z ∈ (RibbonDiagramB.boundary Y₀).cylinder.1,
      ∃ a ∈ lL ++ lR, X z.1.2.1 = a.1 := by
    rintro _ ⟨p, hp, t, -, x, -, y, -, w, rfl⟩
    obtain ⟨c, hcm, rfl⟩ := (mem_boundary_iff Y₀ p).1 hp
    exact ⟨_, h0 ▸ List.mem_map.2 ⟨c, hcm, rfl⟩, rfl⟩
  have hshear : ∀ q : ℝ × ℝ × ℝ, 4 / 9 ≤ q.2.2 → ∀ a, (P q).1 = Handlebody.xinv g a →
      X q.2.1 = a := fun q hq a e => by
    have e' := congrArg (fun x => (3 * (g : ℝ) + 6) * x - 3 / 2) e
    simp only [hPdef, capChart, capPlace, couponColumn, xinv_left_inverse] at e'
    rwa [shearPlace_of_ge hq] at e'
  -- over the other ends a ribbon is shown in both columns, over the cap up to the depth `2`
  have hother : ∀ z ∈ straight, z ∉ (cappedColumn capSide (capLevel g) L R D f).1 →
      ∀ a ∈ lL ++ capLegs b D ++ lR, (P z.1).1 = Handlebody.xinv g a.1 →
        a ∈ capLegs b D ∧ rowTime g 2 ≤ (P z.1).2.2 := by
    intro z hz hz' a ha e
    have hpart := middle_of_notMem_cappedColumn hz hz'
    have ea := hshear z.1 (by linarith [hpart.1]) a.1 e
    have hcap : a ∈ capLegs b D := by
      by_contra hnot
      have ha0 : a ∈ lL ++ lR := by
        simp only [List.mem_append] at ha ⊢
        tauto
      rw [← h0] at ha0
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 ha0
      have ec := hc.strictMono_abscissa.injective ea
      rw [rowSpots_tensor, rowSpots_tensor, List.map_append, List.map_map] at hcm
      simp only [List.mem_append, List.mem_map] at hcm
      rcases hcm with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      · linarith [(rowSpots_mem hd).2, hpart.2.1, show z.1.2.1 = d.1 / 2 from ec]
      · simp [rowSpots, RibbonDiagramB.places] at hd
      · linarith [(rowSpots_mem hd).1, hpart.2.2,
          show z.1.2.1 = 1 / 2 + (1 / 2 + d.1 / 2) / 2 from ec]
    refine ⟨hcap, ?_⟩
    show rowTime g 2 ≤ capTime b h₀ h₁ (X (shearPlace z.1)) z.1.2.2
    rw [shearPlace_of_ge (by linarith [hpart.1]), ea, hnear a hcap, ← hhalf]
    exact (strictMono_of_deriv_pos hc.deriv_high_pos).monotone hpart.1
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, hslab⟩ := (mem_cappedColumn _ _ L R D f z).1 hz
    rcases (by tauto : z ∈ ((capFigure capSide (capLevel g) D).map turnBox).1 ∨
        (z ∈ ((RibbonDiagramB.coupon _ Y f).figure.map (squeeze false)).1 ∨
          z ∈ ((RibbonDiagramB.boundary Y₀).cylinder.map (squeeze true)).1 ∨
          z ∈ ((RibbonDiagramB.boundary Y₀).cylinder.map (shift 1)).1)) with hQ' | hz'
    · exact Or.inr (hQimage.subset ⟨z, hQ', rfl⟩)
    have hzs : z ∈ straight := (mem_straightColumn Y f z).2 ⟨by
      rcases hz' with h | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      exacts [Or.inl h, Or.inr (Or.inl ⟨v, (fst_cylinder_middle L R _).ge (Or.inl hv), rfl⟩),
        Or.inr (Or.inr ⟨v, (fst_cylinder_middle L R _).ge (Or.inl hv), rfl⟩)], hslab⟩
    obtain ⟨a, ha, t, ht, x, hx, y, hy, v, e⟩ := hline.subset ⟨z, hzs, rfl⟩
    show φ z ∈ _
    by_cases hcap : a ∈ capLegs b D
    swap
    · exact Or.inl (Or.inl ⟨a, by simp only [List.mem_append] at ha ⊢; tauto,
        t, ht, x, hx, y, hy, v, e⟩)
    have e1 : (P z.1).1 = Handlebody.xinv g a.1 := congrArg (fun r => r.1.1) e
    have e2 : (P z.1).2.2 = t := congrArg (fun r => r.1.2.2) e
    have hlow : z.1.2.2 ≤ 1 / 2 := by
      rcases hz' with ⟨v, hv, rfl⟩ | h
      · have := (fst_mem_coupon f).1 v hv
        simp only [squeeze, level, Bool.false_eq_true, if_false]
        linarith
      · exfalso
        have hge : 4 / 9 ≤ z.1.2.2 ∧ ∃ a' ∈ lL ++ lR, X z.1.2.1 = a'.1 := by
          rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
            obtain ⟨-, -, ht'⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary _) hv
          · exact ⟨by simp [squeeze, level]; linarith [ht'.1], hspot v hv⟩
          · exact ⟨by simp [shift]; linarith [ht'.1], hspot v hv⟩
        obtain ⟨a', ha', ea'⟩ := hge.2
        rw [hshear z.1 hge.1 a.1 e1] at ea'
        have := hfar a' ha'
        rw [← ea', abs_sub_capCentre_of_mem_capLegs hcap] at this
        norm_num at this
    have hle : t ≤ rowTime g 2 := by
      rw [← e2, ← hhalf, ← hnear a hcap]
      show capTime b h₀ h₁ (X (shearPlace z.1)) z.1.2.2 ≤ _
      have ea : X (shearPlace z.1) = a.1 := by
        have e' := congrArg (fun x => (3 * (g : ℝ) + 6) * x - 3 / 2) e1
        simpa [hPdef, capChart, capPlace, couponColumn, xinv_left_inverse] using e'
      rw [ea]
      exact (hc.strictMono_capTime _).monotone hlow
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl (Or.inr ⟨a, hcap, t, ⟨ht.1, hlt⟩, x, hx, y, hy, v, e⟩)
    · refine Or.inr ?_
      obtain ⟨r, hr, hr'⟩ := (cubeBand_legs (g := g) (b := b) D (J := {2}) (by norm_num)).ge
        (show φ z ∈ _ from ⟨a, hcap, t, by simp [heq], x, hx, y, hy, v, e⟩)
      exact ⟨r, show arch r 2 ≤ 2 from le_of_eq hr, hr'⟩
  · have back : ∀ a ∈ lL ++ capLegs b D ++ lR, ∀ t ∈ Ico (1 / 6) (capTime b h₀ h₁ a.1 2),
        ∀ x > (0 : ℝ), ∀ y > (0 : ℝ), ∀ v : ℝ, (a ∈ capLegs b D → t < rowTime g 2) →
        ((Handlebody.xinv g a.1, (1 / 2 : ℝ), t), ((0 : ℝ), (0 : ℝ), x * outward a.2.2),
          ((0 : ℝ), -y, v), a.2.1) ∈ φ '' (cappedColumn capSide (capLevel g) L R D f).1 := by
      intro a ha t ht x hx y hy v hlt
      obtain ⟨z, hz, e⟩ := hline.ge ⟨a, ha, t, ht, x, hx, y, hy, v, rfl⟩
      by_cases hz' : z ∈ (cappedColumn capSide (capLevel g) L R D f).1
      · exact ⟨z, hz', e⟩
      have e1 : (P z.1).1 = Handlebody.xinv g a.1 := congrArg (fun r => r.1.1) e
      have e2 : (P z.1).2.2 = t := congrArg (fun r => r.1.2.2) e
      obtain ⟨hcap, hge⟩ := hother z hz hz' a ha e1
      exact absurd (e2 ▸ hge) (hlt hcap).not_ge
    rintro ((⟨a, ha, t, ht, x, hx, y, hy, v, rfl⟩ | ⟨a, ha, t, ht, x, hx, y, hy, v, rfl⟩) | h)
    · refine back a (by simp only [List.mem_append] at ha ⊢; tauto) t ht x hx y hy v fun hcap => ?_
      have := hfar a ha
      rw [abs_sub_capCentre_of_mem_capLegs hcap] at this
      norm_num at this
    · refine back a (by simp only [List.mem_append]; tauto) t ⟨ht.1, ht.2.trans ?_⟩ x hx y hy v
        fun _ => ht.2
      rw [hnear a ha, ← hhalf]
      exact strictMono_of_deriv_pos hc.deriv_high_pos (by norm_num)
    · obtain ⟨z, hz, rfl⟩ := hQimage.ge h
      refine ⟨z, (mem_cappedColumn _ _ L R D f z).2 ⟨Or.inr (Or.inr (Or.inl hz)), ?_⟩, rfl⟩
      obtain ⟨_, ⟨s, hs, r₁, -, r₂, -, r₃, rfl⟩, rfl⟩ := hz
      obtain ⟨f1, f2⟩ := abs_lt.1 (abs_legOffset_lt (arch (capParam s) 1))
      have h1 : capLevel g s ≤ 1 := by
        rw [capLevel, div_le_one (capRange_pos g)]
        exact sub_le_sub_right ((strictAnti_rowTime g).antitone
          ((by norm_num : (1 / 3 : ℝ) ≤ 2 / 3).trans (two_thirds_le_arch_height _))) _
      have h0' : 0 ≤ capLevel g s := div_nonneg (sub_nonneg.2 ((strictAnti_rowTime g).antitone
        (arch_le_two_iff.2 (capParam_mem hs)))) (capRange_pos g).le
      simp only [turnBox, columnSlab, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo]
      refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
        first
          | linarith
          | (unfold capSide; linarith)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The coupon of the column is that of a filling.** -/
theorem isSameCoupon_capChart (s : Shrink) :
    IsSameCoupon (fun q : unitSquare =>
        capChart g b X h₀ h₁ κ (squeeze false (RibbonDiagramB.square q)))
      (fun q : unitSquare => cubeShrink g s (Handlebody.handleSquare g q)) := by
  obtain ⟨-, x0, x1, -⟩ := hc.abscissa_values
  obtain ⟨-, y0, y1, -⟩ := hc.low_values
  have e1 : (fun q : unitSquare =>
      capChart g b X h₀ h₁ κ (squeeze false (RibbonDiagramB.square q))) = fun q : unitSquare =>
        (fun a o => ((Handlebody.xinv g a, 1 / 2, o) : ℝ × ℝ × ℝ))
          (X (q : ℝ × ℝ).1) (h₀ (1 / 6 + (q : ℝ × ℝ).2 / 6)) := funext fun q => by
    have hq := q.2.2
    have hb : legBend ((level false + (1 / 3 + (q : ℝ × ℝ).2 / 3)) / 2) = 1 :=
      legBend_of_le (by simp [level]; linarith [hq.2])
    simp only [capChart, capPlace, couponColumn, shearPlace, squeeze, RibbonDiagramB.square, hb]
    rw [hc.capTime_low ⟨by simp [level]; linarith [hq.1], by simp [level]; linarith [hq.2]⟩]
    simp [level]
    refine ⟨congrArg (Handlebody.xinv g) (congrArg X (by ring)), congrArg h₀ (by ring)⟩
  have e2 : (fun q : unitSquare => cubeShrink g s (Handlebody.handleSquare g q)) =
      fun q : unitSquare => (fun a o => ((Handlebody.xinv g a, 1 / 2, o) : ℝ × ℝ × ℝ))
        (s.extend (-(6 / 5) + (q : ℝ × ℝ).1 * (3 * g + 567 / 100)))
        (3 / 20 + (q : ℝ × ℝ).2 / 60) := funext fun q => by
    simp only [Handlebody.handleSquare, cubeShrink_xinv]
  rw [e1, e2]
  refine isSameCoupon_of_increasing (fun a o => ((Handlebody.xinv g a, 1 / 2, o) : ℝ × ℝ × ℝ))
    (b := fun x => h₀ (1 / 6 + x / 6))
    (a' := fun x => s.extend (-(6 / 5) + x * (3 * g + 567 / 100)))
    (b' := fun x => 3 / 20 + x / 60) hc.strictMono_abscissa
    (fun x y hxy => s.strictMono_extend (by nlinarith [Nat.cast_nonneg (α := ℝ) g]))
    (fun x y hxy => strictMono_of_deriv_pos hc.deriv_low_pos (by linarith))
    (fun x y hxy => by simp only; linarith) hc.contDiff_abscissa.continuous
    (s.contDiff_extend.continuous.comp (by fun_prop))
    (hc.contDiff_low.continuous.comp (by fun_prop)) (by fun_prop) ⟨?_, ?_, ?_, ?_⟩
  · rw [zero_mul, add_zero, x0, s.extend_of_le_abs (by norm_num)]
  · rw [one_mul, x1, s.extend_of_le_abs
      (le_abs.2 (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) g])))]
    ring
  · norm_num [y0]
  · norm_num [y1]

end IsCapColumn

end FieldTheoryResults.DGGPR

end
