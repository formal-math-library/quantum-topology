/-
A straight ball shown in a box is the figure of a diagram in the column.
-/
import Canon.DGGPR.Proofs.Local.RowInsertion
import Canon.Homfly.GraphBasis.Proofs.Spanning.BoxPart
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily

/-!
# A straight ball is a diagram

The straight ends of a straight ball shown in a box are cut just outside the cube.  The part in
the cube, with its framings normalised near the faces, is then a diagram between the two rows, and
its figure continued to the column is the ball.

## Main results

* `SkeinStructure.GraphBasis.IsStraightBall.exists_diagram`.
-/

open CategoryTheory MonoidalCategory DGGPR.Spanning RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- A derivative at an end has the sign of the side from which the values come. -/
theorem mul_deriv_nonpos_of_left {g : ℝ → ℝ} {d σ : ℝ} (hd : HasDerivAt g d 0)
    (h : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ σ * (g t - g 0)) : σ * d ≤ 0 := by
  refine le_of_tendsto (((hd.tendsto_slope).mono_left (nhdsWithin_mono (0 : ℝ)
    (fun t (ht : t ∈ Iio (0 : ℝ)) => ne_of_lt ht))).const_mul σ) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field, sub_zero, mul_div_assoc']
  exact div_nonpos_of_nonneg_of_nonpos ht (le_of_lt ht0)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {X Y : FreeMonoidalCategory (C × Bool)} {δ : ℝ} {Γ rest : Figure C}
  {D : Diagram A B} {o : ℝ × ℝ × ℝ} {ε : ℝ}

/-- A base whose ribbon is vertical and comes from the side `side` has the direction that this
side prescribes. -/
theorem eq_upward_of_side (D : Diagram A B) (hε : 0 < ε) {r : Fin D.graph.ribbons} {e side u : Bool}
    {x : ℝ} (hx : 0 < x)
    (hd : outward (D.graph.dir r) • deriv (D.strand r) (level e) = (0, 0, x * outward u))
    (h : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ outward side *
      ((boxInv o ε (D.strand r (fromEnd e t))).2.2 - (boxInv o ε (D.strand r (level e))).2.2)) :
    u = D.graph.upward (r, e) (!side) := by
  set g : ℝ → ℝ := fun t => (boxInv o ε (D.strand r (fromEnd e t))).2.2 with hg
  have hgd : HasDerivAt g (ε⁻¹ * (outward e * (deriv (D.strand r) (level e)).2.2)) 0 := by
    have h1 := ((HasDerivAt.scomp (0 : ℝ) (((D.strand_contDiff r).differentiable (by simp)
      _).hasDerivAt) (hasDerivAt_fromEnd e 0)).sub_const o).const_smul ε⁻¹
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [fromEnd_zero, hg, boxInv, Function.comp_def] using h2
  have hside := mul_deriv_nonpos_of_left (σ := outward side) hgd
    (by simpa [hg, fromEnd_zero] using h)
  have hz := congrArg (fun v => v.2.2) hd
  simp only [Prod.smul_snd, smul_eq_mul] at hz
  show u = ((e == D.graph.dir r) == !side)
  generalize (deriv (D.strand r) (level e)).2.2 = v at hside hz
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hside' : outward side * (outward e * v) ≤ 0 := by nlinarith
  cases h1 : side <;> cases h2 : e <;> cases h3 : D.graph.dir r <;> cases h4 : u <;>
    simp [h1, h2, h3, h4, outward] at hz hside' ⊢ <;> linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The rows of the two faces. -/
theorem mem_face_pts {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (if top then RibbonDiagramB.boundary Y else RibbonDiagramB.boundary X).pts ↔
      a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts := by
  cases top <;> rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A number small against `δ` and the spacings of two rows. -/
theorem exists_small (X Y : FreeMonoidalCategory (C × Bool)) (hδ : 0 < δ) :
    ∃ h > (0 : ℝ), 2 * h < δ ∧
      ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
        (h / 2 < a.1.2 ∧ a.1.2 < 1 - h / 2) ∧
          ∀ b ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts, a ≠ b → h < |a.1.2 - b.1.2| := by
  obtain ⟨w, hw, hX⟩ := exists_squareWidth X
  obtain ⟨w', hw', hY⟩ := exists_squareWidth Y
  refine ⟨min (min w w') (δ / 3), lt_min (lt_min hw hw') (by positivity),
    by linarith [min_le_right (min w w') (δ / 3)], fun top a ha => ?_⟩
  have h1 : min (min w w') (δ / 3) ≤ w := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min w w') (δ / 3) ≤ w' := (min_le_left _ _).trans (min_le_right _ _)
  cases top
  · obtain ⟨⟨h3, h4⟩, h5⟩ := hX a ha
    exact ⟨⟨by linarith, by linarith⟩, fun b hb hab => lt_of_le_of_lt h1 (h5 b hb hab)⟩
  · obtain ⟨⟨h3, h4⟩, h5⟩ := hY a ha
    exact ⟨⟨by linarith, by linarith⟩, fun b hb hab => lt_of_le_of_lt h2 (h5 b hb hab)⟩

/-- The height at which the small box about a point of the face `top` starts, for boxes outside
the cube. -/
def outsideStart (h : ℝ) (top : Bool) : ℝ :=
  if top then 1 else -h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The segments cut outside the cube avoid it. -/
theorem notMem_cutSegment_outside (hε : ε ≠ 0) {h : ℝ} (h0 : 0 < h) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    boxMap o ε p ∉ cutSegment (cutOrigin o ε h (outsideStart h top) a) (ε * h) := by
  rintro ⟨t, ht, e⟩
  simp only [boxMap_cutOrigin] at e
  obtain rfl := boxMap_injective hε e
  have := mul_pos h0 ht.1
  have := mul_lt_mul_of_pos_left ht.2 h0
  cases top <;> simp [outsideStart] at hp <;> linarith [hp.1, hp.2]

/-- **A straight ball shown in a box is a diagram.** -/
theorem IsStraightBall.exists_diagram (hΓ : IsStraightBall X Y δ Γ) (hε : 0 < ε)
    (hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube)
    (hfig : innerFigure D.figure = rest ⊔ Γ.map (boxMap o ε))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ boxMap o ε '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ boxMap o ε '' column) :
    ∃ F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      diagramColumnFigure F = Γ := by
  classical
  have hε0 : ε ≠ 0 := hε.ne'
  have hδ := hΓ.pos
  have hδ' := hΓ.lt
  obtain ⟨h, h0, hh, hsmall⟩ := exists_small X Y hΓ.pos
  obtain ⟨D₁, f, hfig₁, hfig₂⟩ := hΓ.exists_cut hε hcube hfig hrest hrest' h0 hh hsmall
    (outsideStart h) ⟨le_rfl, neg_nonpos.2 h0.le⟩ ⟨by simp [outsideStart, h0.le], le_rfl⟩
  have hsub : D₁.figure.1 ⊆ D.figure.1 := hfig₁ ▸ fun z hz => hz.1
  have hsq : ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      ∃ c, ∃ q ∈ unitSquare, D₁.plaque c q = boxMap o ε (facePoint top a) := by
    intro top a ha
    obtain ⟨c, hc⟩ : (unitSquare.domRestrict
        (cutSquare (cutOrigin o ε h (outsideStart h top) a) (ε * h)), f top a) ∈ D₁.figure.2 :=
      hfig₂ ▸ Or.inr ⟨top, a, ha, rfl⟩
    have hq : ((1 / 2 : ℝ), level (!top)) ∈ unitSquare := ⟨by norm_num, level_mem_Icc _⟩
    refine ⟨c, _, hq, (congrFun (congrArg Prod.fst hc) ⟨_, hq⟩).trans ?_⟩
    show cutSquare _ _ _ = _
    rw [cutSquare, boxMap_cutOrigin]
    congr 1
    cases top <;> simp [facePoint, outsideStart, level] <;> refine ⟨?_, ?_⟩ <;> ring
  have hcut : HasCutFaces D₁ o ε := hΓ.hasCutFaces hε hcube hfig hrest hsub hsq
  have hK : ∀ c ∈ innerCoupons D₁ o ε, ∃ w ∈ Γ.2,
      (unitSquare.domRestrict (D₁.plaque c), Arrow.mk (D₁.colouring.coupon c)) =
        (boxMap o ε ∘ w.1, w.2) := by
    rintro c ⟨q, hq, p, hp, hpq⟩
    have hmem : (unitSquare.domRestrict (D₁.plaque c), Arrow.mk (D₁.colouring.coupon c)) ∈
        D₁.figure.2 := ⟨c, rfl⟩
    rw [hfig₂] at hmem
    rcases hmem with hmem | ⟨top, a, ha, e⟩
    · have hin : (unitSquare.domRestrict (D₁.plaque c), Arrow.mk (D₁.colouring.coupon c)) ∈
          (innerFigure D.figure).2 := hmem
      rw [hfig] at hin
      rcases hin with hin | ⟨w, hw, e⟩
      · exact absurd ⟨p, ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
          by linarith [hp.2.1], by linarith [hp.2.2]⟩, hpq⟩ (hrest' _ hin ⟨q, hq⟩)
      · exact ⟨w, hw, e.symm⟩
    · exfalso
      have e' : D₁.plaque c q =
          cutSquare (cutOrigin o ε h (outsideStart h top) a) (ε * h) q :=
        congrFun (congrArg Prod.fst e) ⟨q, hq⟩
      rw [cutSquare, boxMap_cutOrigin, ← hpq] at e'
      obtain rfl := boxMap_injective hε0 e'
      have h1 := mul_nonneg h0.le hq.2.1
      have h2 := mul_le_of_le_one_right h0.le hq.2.2
      cases top <;> simp [outsideStart, openCube] at hp <;> linarith [hp.2.1, hp.2.2]
  have hKopen : ∀ c ∈ innerCoupons D₁ o ε, ∀ q ∈ unitSquare,
      D₁.plaque c q ∈ boxMap o ε '' openCube := by
    intro c hc q hq
    obtain ⟨w, hw, e⟩ := hK c hc
    rw [show D₁.plaque c q = boxMap o ε (w.1 ⟨q, hq⟩) from congrFun (congrArg Prod.fst e) ⟨q, hq⟩]
    have hm := hΓ.coupons w hw ⟨q, hq⟩
    exact mem_image_of_mem _ ⟨hm.1, by linarith [hm.2.1], by linarith [hm.2.2]⟩
  -- the bases of the inner ribbons at the faces
  let S : Set (Fin D₁.graph.ribbons × Bool) :=
    {b | b.1 ∈ innerRibbons D₁ o ε ∧ D₁.graph.annular b.1 = false ∧
      ∀ c ∈ innerCoupons D₁ o ε, ∀ side, b ∉ D₁.graph.legs c side}
  have hS : ∀ b ∈ S, ¬D₁.graph.IsFree b ∧
      ∃ top, ∃ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
        D₁.strand b.1 (level b.2) = boxMap o ε (facePoint top a) := by
    rintro b ⟨hr, hann, hnl⟩
    have hc := hcut.mem_closedCube hε0 hr (level_mem_Icc b.2)
    obtain ⟨p, hp, hpe⟩ := hc
    have hnf : ¬D₁.graph.IsFree b := fun hfree => by
      obtain ⟨top, a, ha, -, -, hv, -⟩ := D₁.free_end b hfree
      have hcb := hcube p ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      rw [hpe, hv] at hcb
      cases top <;> simp [openCube, level] at hcb
    obtain ⟨c, side, hl⟩ : ∃ c side, b ∈ D₁.graph.legs c side := by
      by_contra hno
      push Not at hno
      exact hnf ⟨hann, hno⟩
    have hno : p ∉ openCube := fun hpo => by
      obtain ⟨xs, -, hxs, hall⟩ := D₁.legs_attached c side
      obtain ⟨i, hi⟩ := List.get_of_mem hl
      have hi' : i.1 < xs.length := hall.length_eq ▸ i.2
      have hb' := (hall.get i.2 hi').1
      rw [show (D₁.graph.legs c side).get ⟨i.1, i.2⟩ = b from hi] at hb'
      refine hnl c ⟨(xs.get ⟨i.1, hi'⟩, level side),
        ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc side⟩, ?_⟩ side hl
      rw [← hb', ← hpe]
      exact mem_image_of_mem _ hpo
    obtain ⟨top, a, ha, rfl⟩ := hΓ.exists_facePoint hε hcube hfig hrest hsub
      (level_mem_Icc b.2) ⟨hp, hno⟩ hpe.symm
    exact ⟨hnf, top, a, ha, hpe.symm⟩
  have hnear : ∀ b ∈ S, ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      D₁.strand b.1 (level b.2) = boxMap o ε (facePoint top a) →
      ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0,
        (boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).1 = 1 / 2 ∧
        (boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).2.1 = a.1.2 ∧
        (boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).2.2 ∈ Icc (0 : ℝ) 1 ∧
        D₁.colouring.ribbon b.1 = a.2.2.1 ∧
        (∃ x > (0 : ℝ), outward (D₁.graph.dir b.1) • deriv (D₁.strand b.1) (fromEnd b.2 t) =
          (0, 0, x * outward a.2.2.2)) ∧
        ∃ β > (0 : ℝ), ∃ κ : ℝ, D₁.framing b.1 (fromEnd b.2 t) =
          β • (ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) + κ • deriv (D₁.strand b.1) (fromEnd b.2 t) := by
    intro b hb top a ha hpt
    have hc : Continuous fun t => boxInv o ε (D₁.strand b.1 (fromEnd b.2 t)) :=
      (boxInv_eq_boxMap o ε ▸ contDiff_boxMap.continuous : Continuous (boxInv o ε)).comp
        ((D₁.strand_contDiff b.1).continuous.comp (continuous_fromEnd b.2))
    have htend : Tendsto (fun t => boxInv o ε (D₁.strand b.1 (fromEnd b.2 t)))
        (𝓝[Iic (0 : ℝ)] 0) (𝓝 (facePoint top a)) := by
      refine (hc.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
      rw [fromEnd_zero, hpt, boxInv_boxMap hε0]
    filter_upwards [htend.eventually (hΓ.line_of_near_face hε hcube hfig hrest hsub ha),
      self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))]
      with t ht ht0 ht1
    have hs : fromEnd b.2 t ∈ Icc (0 : ℝ) 1 := fromEnd_mem ⟨le_of_lt ht1, ht0⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht b.1 _ hs (boxMap_boxInv hε0 _).symm
    refine ⟨h1, h2, ?_, h3, h4, h5⟩
    obtain ⟨p, hp, hpe⟩ := hcut.mem_closedCube hε0 hb.1 hs
    rw [← hpe, boxInv_boxMap hε0]
    exact hp.2
  obtain ⟨R, hR⟩ := Diagram.exists_reframing_enter (D := D₁) (ε := ε) S
    (fun b hb => ⟨hb.2.1, (hS b hb).1⟩) fun b hb => by
      obtain ⟨-, top, a, ha, hpt⟩ := hS b hb
      exact (hnear b hb top a ha hpt).mono fun t ht => ht.2.2.2.2.2
  have hcut' : HasCutFaces R.diagram o ε := hcut
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := exists_boxPart R.diagram hε
    (X := RibbonDiagramB.boundary X) (Y := RibbonDiagramB.boundary Y) hcut' hKopen (by
    intro r hr e hann hnl
    -- a free base ends vertically
    obtain ⟨-, top, a, ha, hpt⟩ := hS (r, e) ⟨hr, hann, hnl⟩
    have hev := hnear (r, e) ⟨hr, hann, hnl⟩ top a ha hpt
    obtain ⟨-, -, -, hcol, ⟨x, hx, hd⟩, -⟩ := hev.self_of_nhdsWithin self_mem_Iic
    rw [fromEnd_zero] at hd
    obtain ⟨ha1, ha2, -⟩ := RibbonDiagramB.boundary_point_shape ha
    refine ⟨top, a, mem_face_pts.2 ha, hcol, ?_, ?_, ?_, ?_⟩
    · refine (eq_upward_of_side (o := o) D₁ hε (side := !top) hx hd ?_).trans
        (by rw [Bool.not_not]; rfl)
      rw [hpt, boxInv_boxMap hε0]
      filter_upwards [hev.filter_mono (nhdsWithin_mono 0 Iio_subset_Iic_self)] with t ht
      cases top <;> simp [outward, level, facePoint] <;> linarith [ht.2.2.1.1, ht.2.2.1.2]
    · show boxInv o ε (D₁.strand r (level e)) = _
      rw [hpt, boxInv_boxMap hε0, facePoint, ha1]
    · obtain ⟨η, hη, hη'⟩ := hR (r, e) ⟨hr, hann, hnl⟩
      show ε⁻¹ • R.framing r (level e) = _
      have := hη' 0 ⟨neg_nonpos.2 hη.le, le_rfl⟩
      rw [fromEnd_zero] at this
      rw [this, smul_smul, inv_mul_cancel₀ hε0, one_smul, ha2]
    · obtain ⟨η, hη, hη'⟩ := hR (r, e) ⟨hr, hann, hnl⟩
      have ht : Tendsto (toEnd e) (𝓝[Icc (0 : ℝ) 1] (level e)) (𝓝[Iic (0 : ℝ)] 0) := by
        have := (continuous_toEnd e).continuousWithinAt.tendsto_nhdsWithin
          (x := level e) (t := Iic (0 : ℝ))
          (fun s (hs : s ∈ Icc (0 : ℝ) 1) => (toEnd_mem hs).2)
        rwa [toEnd_level] at this
      filter_upwards [ht.eventually hev, ht.eventually (nhdsWithin_le_nhds
        (Ioi_mem_nhds (neg_lt_zero.2 hη))), self_mem_nhdsWithin] with s hs hsη hs01
      simp only [fromEnd_toEnd] at hs
      refine ⟨hs.1.trans ha1.symm, hs.2.1, ?_⟩
      show ε⁻¹ • R.framing r s = ε⁻¹ • R.framing r (level e)
      have h1 := hη' (toEnd e s) ⟨le_of_lt hsη, (toEnd_mem hs01).2⟩
      have h2 := hη' 0 ⟨neg_nonpos.2 hη.le, le_rfl⟩
      rw [fromEnd_toEnd] at h1
      rw [fromEnd_zero] at h2
      rw [h1, h2]
    ) (by
    intro top a ha
    -- every point of a face is met
    have ha' := mem_face_pts.1 ha
    obtain ⟨a1, a2, hy⟩ := RibbonDiagramB.boundary_point_shape ha'
    set L : Set (ℝ × ℝ × ℝ) := ⋃ r : innerRibbons D₁ o ε, D₁.strand r.1 '' Icc 0 1 with hL
    have hLc : IsClosed L := isClosed_iUnion_of_finite fun r =>
      (isCompact_Icc.image (D₁.strand_contDiff r.1).continuous).isClosed
    set T : Set ℝ := if top then Ioo (1 - δ) 1 else Ioo 0 δ with hT
    have hline : ∀ t ∈ T, boxMap o ε (1 / 2, a.1.2, t) ∈ L := by
      intro t ht
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := by
        cases top <;> simp only [hT, Bool.false_eq_true, if_false, if_true] at ht <;>
          constructor <;> linarith [ht.1, ht.2]
      have hzΓ : ((1 / 2, a.1.2, t), (1 * outward a.2.2.2) • ((0, 0, 1) : ℝ × ℝ × ℝ),
          (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (0 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ), a.2.2.1) ∈
          Γ.1 := by
        cases top <;> simp only [hT, Bool.false_eq_true, if_false, if_true] at ht
        · exact ((hΓ.bottom _).2 ⟨a, ha', t, ⟨by linarith [ht.1], ht.2.le⟩, 1, one_pos, 1,
            one_pos, 0, by simp⟩).1
        · exact ((hΓ.top _).2 ⟨a, ha', t, ⟨ht.1.le, by linarith [ht.2]⟩, 1, one_pos, 1,
            one_pos, 0, by simp⟩).1
      obtain ⟨z, hz, hz1⟩ : ∃ z ∈ D₁.figure.1, z.1 = boxMap o ε (1 / 2, a.1.2, t) := by
        obtain ⟨z, hin, hz1⟩ : ∃ z ∈ (innerFigure D.figure).1,
            z.1 = boxMap o ε (1 / 2, a.1.2, t) := by
          rw [hfig]
          exact ⟨_, Or.inr (mem_image_of_mem _ hzΓ), rfl⟩
        refine ⟨z, ?_, hz1⟩
        rw [hfig₁]
        refine ⟨hin.1, fun top' b _ => ?_⟩
        rw [hz1]
        exact notMem_cutSegment_outside hε0 h0 (Ioo_subset_Icc_self ht01) top' b
      obtain ⟨r, s, hs, _, _, _, _, _, hz⟩ := hz
      rw [hz] at hz1
      refine mem_iUnion.2 ⟨⟨r, s, hs, ?_⟩, s, hs, hz1⟩
      rw [show D₁.strand r s = _ from hz1]
      exact mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, ht01⟩
    have hmem : boxMap o ε (facePoint top a) ∈ L := by
      have hc : Continuous fun t : ℝ => boxMap o ε (1 / 2, a.1.2, t) :=
        contDiff_boxMap.continuous.comp (by fun_prop)
      refine hLc.closure_subset_iff.2 (image_subset_iff.2 hline)
        (image_closure_subset_closure_image hc ⟨level top, ?_, rfl⟩)
      cases top <;> simp only [hT, level, Bool.false_eq_true, if_false, if_true] <;>
        rw [closure_Ioo (by linarith)] <;> constructor <;> linarith
    obtain ⟨⟨r, hr⟩, s, hs, hrs⟩ := mem_iUnion.1 hmem
    refine ⟨r, hr, s, hs, ?_⟩
    show boxInv o ε (D₁.strand r s) = _
    rw [hrs, boxInv_boxMap hε0, facePoint, a1])
  rw [show R.diagram.figure = D₁.figure from R.figure_diagram] at hF₁ hF₂ hF₃
  refine ⟨F, Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) ?_⟩
  · -- the diagram and its lines are in the ball
    have hshift : ∀ (a : ℝ) (p : ℝ × ℝ × ℝ),
        fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun a p => by
      have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
      rw [e, fderiv_add_const, fderiv_fun_id]
    rintro ⟨(hz | hz) | hz, hslab⟩
    · obtain ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩ := hz
      simp only [hshift, ContinuousLinearMap.id_apply] at hslab ⊢
      exact ((hΓ.bottom _).2 (mem_rowLines_straight.2 ⟨a, ha, t + -1,
        ⟨hslab.2.1, by linarith [ht.2]⟩, x, hx, y, hy, k, rfl⟩)).1
    · have hm := hF₁ z hz
      obtain ⟨z', hz', hz'1, e⟩ := mem_map_of_mem_figure hε hcube hfig hrest (hsub hm) hslab rfl
      simp only [Prod.mk.injEq, true_and] at e
      have hzz : z = z' := Prod.ext hz'1.symm (Prod.ext (smul_right_injective _ hε0 e.1)
        (Prod.ext (smul_right_injective _ hε0 e.2.1) e.2.2))
      exact hzz ▸ hz'
    · obtain ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩ := hz
      simp only [hshift, ContinuousLinearMap.id_apply] at hslab ⊢
      exact ((hΓ.top _).2 (mem_rowLines_straight.2 ⟨a, ha, t + 1,
        ⟨by linarith [ht.1], hslab.2.2⟩, x, hx, y, hy, k, rfl⟩)).1
  · -- the ball is in the diagram and its lines
    obtain ⟨hsq', hslab⟩ := hΓ.mem_slab hz
    have hshift : ∀ (a : ℝ) (p : ℝ × ℝ × ℝ),
        fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun a p => by
      have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
      rw [e, fderiv_add_const, fderiv_fun_id]
    refine ⟨?_, hslab⟩
    rcases le_or_gt z.1.2.2 0 with ht | ht
    · obtain ⟨a, ha, t, htI, x, hx, y, hy, k, rfl⟩ :=
        mem_rowLines_straight.1 ((hΓ.bottom z).1 ⟨hz, ht.trans hΓ.pos.le⟩)
      exact .inl (.inl ⟨_, ⟨a, ha, t + 1, ⟨by linarith [htI.1], by simpa using ht⟩, x, hx, y, hy, k,
        rfl⟩, by simp [hshift, shift]⟩)
    rcases le_or_gt 1 z.1.2.2 with ht' | ht'
    · obtain ⟨a, ha, t, htI, x, hx, y, hy, k, rfl⟩ :=
        mem_rowLines_straight.1 ((hΓ.top z).1 ⟨hz, by linarith [hΓ.pos]⟩)
      exact .inr ⟨_, ⟨a, ha, t - 1, ⟨by simpa using ht', by linarith [htI.2]⟩, x, hx, y, hy, k,
        rfl⟩, by simp [hshift, shift]⟩
    · have hp : z.1 ∈ openCube := ⟨hsq', ht, ht'⟩
      have hin : (boxMap o ε z.1, fderiv ℝ (boxMap o ε) z.1 z.2.1,
          fderiv ℝ (boxMap o ε) z.1 z.2.2.1, z.2.2.2) ∈ (innerFigure D.figure).1 :=
        hfig ▸ Or.inr ⟨z, hz, rfl⟩
      have hin₁ : _ ∈ D₁.figure.1 := hfig₁.symm.subset ⟨hin.1, fun top b _ =>
        notMem_cutSegment_outside hε0 h0 ⟨ht.le, ht'.le⟩ top b⟩
      have h1 := hF₂ _ hin₁ (mem_image_of_mem _ hp)
      simp only [boxInv_boxMap hε0, fderiv_boxMap, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, inv_mul_cancel₀ hε0, one_smul] at h1
      exact .inl (.inr h1)
  · show F.figure.2 = Γ.2
    rw [hF₃]
    ext w
    refine ⟨fun ⟨hw, hwo⟩ => ?_, fun hw => ⟨?_, fun q => ?_⟩⟩
    · obtain ⟨c, hc⟩ := hw
      have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by norm_num [unitSquare]
      obtain ⟨w', hw', e⟩ := hK c ⟨_, hq, by
        rw [show D₁.plaque c (1 / 2, 1 / 2) = boxMap o ε (w.1 ⟨_, hq⟩) from
          congrFun (congrArg Prod.fst hc) ⟨_, hq⟩]
        exact mem_image_of_mem _ (hwo _)⟩
      have e' := hc.symm.trans e
      simp only [Prod.mk.injEq] at e'
      obtain rfl : w = w' := Prod.ext (funext fun q =>
        boxMap_injective hε0 (congrFun e'.1 q)) e'.2
      exact hw'
    · rw [hfig₂]
      exact Or.inl (show _ ∈ (innerFigure D.figure).2 from hfig ▸ Or.inr ⟨w, hw, rfl⟩)
    · have hm := hΓ.coupons w hw q
      exact ⟨hm.1, by linarith [hm.2.1], by linarith [hm.2.2]⟩

end SkeinStructure.GraphBasis

end
