/-
The piece of a bulk insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkChart
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkLift
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkPart
import Canon.Lemmas.DefectTQFT.FRS.Existence.InteriorPiece
import Canon.Lemmas.DefectTQFT.FRS.Existence.Piece

/-!
# Pieces at bulk insertions

Inside a decomposition which is a circle and sectors along the germ around a bulk insertion there
is the piece of that insertion, with its chart and the lifts of the ribbons of its objects.

## Main results

* `DefectTQFT.FRS.exists_piece_bulk`: the pieces at bulk insertions.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology RealInnerProductSpace Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar dir)
open BulkPiece

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- A vector which precedes, respectively follows, a positive multiple of the second of a positive
pair in a positive pair has a positive, respectively negative, first coefficient. -/
theorem coefficient_sign {x : X.carrier} {e₁ e₂ v : EuclideanSpace ℝ (Fin 2)} {α β c : ℝ}
    (h : IsPositivePair X.orientation x e₁ e₂) (hc : 0 < c) (hv : v = c • e₂) :
    (IsPositivePair X.orientation x (α • e₁ + β • e₂) v → 0 < α) ∧
      (IsPositivePair X.orientation x v (α • e₁ + β • e₂) → α < 0) := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation x
  have h' : 0 < σ * area e₁ e₂ := (hσ _ _).1 h
  subst hv
  constructor <;> intro hp <;> have hp' := (hσ _ _).1 hp
  · change 0 < σ * area (α • e₁ + β • e₂) (c • e₂) at hp'
    rw [show area (α • e₁ + β • e₂) (c • e₂) = α * c * area e₁ e₂ by simp [area]; ring] at hp'
    by_contra hα
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hα) (mul_pos hc h').le]
  · change 0 < σ * area (c • e₂) (α • e₁ + β • e₂) at hp'
    rw [show area (c • e₂) (α • e₁ + β • e₂) = -(α * c * area e₁ e₂) by simp [area]; ring] at hp'
    by_contra hα
    nlinarith [mul_nonneg (not_lt.1 hα) (mul_pos hc h').le]

/-- A pair of numbers as a point of the plane. -/
def BulkPiece.toPlane : ℝ × ℝ → Plane := affineSquare 0 !₂[1, 0] !₂[0, 1]

theorem BulkPiece.toPlane_apply (q : ℝ × ℝ) : toPlane q = !₂[q.1, q.2] := by
  ext i; fin_cases i <;> simp [toPlane, affineSquare]

theorem BulkPiece.toPlane_injective : Function.Injective toPlane :=
  affineSquare_injective (by simp [area])

theorem BulkPiece.Icc_subset_preimage :
    Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ⊆ toPlane ⁻¹' openBox := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx4⟩, hy0, hy2⟩
  rw [mem_preimage, toPlane_apply]
  exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩

theorem BulkPiece.image_preimage_toPlane {Y : Type*} (Ψ : Plane → Y) :
    (Ψ ∘ toPlane) '' (toPlane ⁻¹' openBox) = Ψ '' openBox := by
  rw [image_comp, image_preimage_eq]
  intro z
  exact ⟨(z 0, z 1), by rw [toPlane_apply]; ext i; fin_cases i <;> simp⟩

/-- The chart on pairs of numbers. -/
theorem pairMap_props {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    {Ψ : Plane → Y} (hD : IsDrawingMap Ψ box) :
    IsOpen (toPlane ⁻¹' openBox) ∧ (Ψ ∘ toPlane) '' (toPlane ⁻¹' openBox) = Ψ '' openBox ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (Ψ ∘ toPlane) (toPlane ⁻¹' openBox) ∧
      ∀ q ∈ toPlane ⁻¹' openBox, ∀ v : ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Ψ ∘ toPlane) q v : EuclideanSpace ℝ (Fin 2)) =
          drawDeriv Ψ box (toPlane q) (toPlane v) := by
  have hs : ContDiff ℝ ∞ toPlane := contDiff_affineSquare _ _ _
  refine ⟨isOpen_openBox.preimage hs.continuous, image_preimage_toPlane Ψ,
    hD.smooth.comp hs.contMDiff.contMDiffOn fun q hq => openBox_subset hq, fun q hq v => ?_⟩
  rw [(((hD.hasMFDerivWithinAt (openBox_subset hq)).hasMFDerivAt (box_mem_nhds hq)).comp q
    (hs.differentiable (by simp) q).hasFDerivAt.hasMFDerivAt).mfderiv]
  show drawDeriv Ψ box (toPlane q) (fderiv ℝ toPlane q v) = _
  congr 1
  unfold toPlane
  rw [fderiv_affineSquare]
  simp [affineSquare]

omit [RightRigidCategory C] in
/-- The squares of the fragment may be added to the set. -/
theorem fills_plaque {c : BoundaryCollar X.carrier} {G : Set X.carrier}
    {W₀ : Disc X.carrier} {r τ s : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r)
    (hr' : 3 * r < W₀.radius) (hoff : W₀.radius < W₀.centre 0)
    (hcircle : ∀ y ∈ W₀.carrier, dist (W₀.coord y) W₀.centre = r → y ∈ G)
    (haround : ∀ y ∈ W₀.carrier, y ∈ G → dist (W₀.coord y) W₀.centre = r ∨
      r ≤ dist (W₀.coord y) W₀.centre ∧
        |⟪W₀.coord y - W₀.centre, Net.dir (τ + π / 2)⟫| ≤ dist (W₀.coord y) W₀.centre / 4)
    (hrest : ∀ y ∈ W₀.carrier, c.push y = y) (hD : IsDrawingMap (chartMap W₀ r τ s) box)
    (d : Bool) :
    Net.Fills G (c.push ⁻¹'
      ((chartMap W₀ r τ s ∘ affineSquare (squareCorner d) (squareBase d) (squareHeight d)) ''
        unitSquare)) := by
  set g := chartMap W₀ r τ s ∘ affineSquare (squareCorner d) (squareBase d) (squareHeight d) with hg
  have hmaps : MapsTo (affineSquare (squareCorner d) (squareBase d) (squareHeight d))
      unitSquare box := fun q hq => openBox_subset (square_mem_openBox d hq)
  have hsub : g '' unitSquare ⊆ W₀.carrier := by
    rintro _ ⟨q, hq, rfl⟩
    exact (coord_symm_mem hs hr hr' hoff (hmaps hq)).1
  have hpre : c.push ⁻¹' (g '' unitSquare) = g '' unitSquare := by
    ext y
    constructor
    · intro hy
      exact c.injective_push (hrest _ (hsub hy)) ▸ hy
    · intro hy
      rwa [mem_preimage, hrest _ (hsub hy)]
  rw [hpre]
  have harea : area (squareBase d) (squareHeight d) ≠ 0 := by
    cases d <;> simp [area, squareBase, squareHeight]
  refine Net.fills_square
    (hD.smooth.continuousOn.comp (contDiff_affineSquare _ _ _).continuous.continuousOn hmaps)
    (fun q hq q' hq' e => affineSquare_injective harea (hD.injOn (hmaps hq) (hmaps hq') e))
    (isOpen_chart_image hs hr hr' hoff harea hmaps) ?_ ?_
  · refine ((((finite_singleton (2 : ℝ)).insert 1).insert (3 / 4)).insert (1 / 4)).image
      (fun y => chartMap W₀ r τ s !₂[parabola y, y]) |>.subset ?_
    rintro _ ⟨hG, q, hq, rfl⟩
    have hq' : q ∈ unitSquare := Net.closedBall_squareCentre ▸ sphere_subset_closedBall hq
    set z := affineSquare (squareCorner d) (squareBase d) (squareHeight d) q with hz
    have h0 : z 0 = parabola (z 1) :=
      (mem_iff_parabola hs hr hr' hoff hcircle haround (hmaps hq')).1 hG
    refine ⟨z 1, square_edge_parabola d hq' ?_ h0, ?_⟩
    · by_contra hne
      push Not at hne
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq'
      have hb : q ∈ ball Net.squareCentre (1 / 2) := Net.ball_squareCentre ▸
        ⟨⟨h1.lt_of_ne' hne.1, h2.lt_of_ne hne.2.1⟩, h3.lt_of_ne' hne.2.2.1,
          h4.lt_of_ne hne.2.2.2⟩
      exact (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hq)
    · show chartMap W₀ r τ s _ = chartMap W₀ r τ s z
      congr 1
      ext i; fin_cases i <;> simp [h0]
  · obtain ⟨q, hq, he⟩ : ∃ q ∈ sphere Net.squareCentre (1 / 2 : ℝ),
        affineSquare (squareCorner d) (squareBase d) (squareHeight d) q 0 =
          parabola (affineSquare (squareCorner d) (squareBase d) (squareHeight d) q 1) := by
      cases d
      · refine ⟨(5 / 6, 1), ?_, ?_⟩
        · norm_num [Prod.dist_eq, Real.dist_eq, Net.squareCentre]
        · rw [square_pair]; norm_num [parabola]
      · refine ⟨(13 / 32, 0), ?_, ?_⟩
        · norm_num [Prod.dist_eq, Real.dist_eq, Net.squareCentre]
        · rw [square_field]; norm_num [parabola]
    have hq' : q ∈ unitSquare := Net.closedBall_squareCentre ▸ sphere_subset_closedBall hq
    exact ⟨_, (mem_iff_parabola hs hr hr' hoff hcircle haround (hmaps hq')).2 he,
      mem_image_of_mem _ hq⟩

/-- **The piece of the fragment**, with the field square and the short ribbons in the chart. -/
theorem exists_plainPiece (c : BoundaryCollar X.carrier) (p : X.Bulk) {G : Set X.carrier}
    {W₀ : Disc X.carrier} {r τ s : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r)
    (hr' : 3 * r < W₀.radius) (hoff : W₀.radius < W₀.centre 0)
    (hcircle : ∀ y ∈ W₀.carrier, dist (W₀.coord y) W₀.centre = r → y ∈ G)
    (haround : ∀ y ∈ W₀.carrier, y ∈ G → dist (W₀.coord y) W₀.centre = r ∨
      r ≤ dist (W₀.coord y) W₀.centre ∧
        |⟪W₀.coord y - W₀.centre, Net.dir (τ + π / 2)⟫| ≤ dist (W₀.coord y) W₀.centre / 4)
    (hrest : ∀ y ∈ W₀.carrier, c.push y = y) (hD : IsDrawingMap (chartMap W₀ r τ s) box)
    (hpos : ∀ z ∈ box, ∀ u v : Plane, 0 < area u v →
      IsPositivePair X.orientation (chartMap W₀ r τ s z)
        (drawDeriv (chartMap W₀ r τ s) box z u) (drawDeriv (chartMap W₀ r τ s) box z v)) :
    ∃ P : Piece c G ((chartMap W₀ r τ s ∘ toPlane) '' (toPlane ⁻¹' openBox)) {p}
        (arcDisc (τ := τ) hs hr hr' hoff).centrePt (arcDisc (τ := τ) hs hr hr' hoff)
        (arcAngle r τ s),
      (∀ j, P.out j = true) ∧
      (∀ d, P.part.kind d = .bulkField p → ∀ q ∈ unitSquare,
        P.part.plaque d q = (chartMap W₀ r τ s ∘ toPlane) (4 * q.1, 1 + q.2)) ∧
      ∀ above r₀, P.part.IsVertical p above r₀ →
        P.part.core r₀ = chartMap W₀ r τ s ∘ stub (if above then 1 else 3) := by
  set Ψ := chartMap W₀ r τ s with hΨ
  set W := arcDisc (τ := τ) hs hr hr' hoff with hW
  set θ := arcAngle r τ s
  have hstar : Net.IsStar G W θ := isStar_arc hs hr hr' hoff hcircle haround
  have hin : ∀ z ∈ box, Ψ z ∈ W₀.carrier := fun z hz => (coord_symm_mem hs hr hr' hoff hz).1
  have hfix : ∀ z ∈ box, c.push (Ψ z) = Ψ z := fun z hz => hrest _ (hin z hz)
  have hdeep : ∀ z ∈ box, 1 < c.depth (Ψ z) := fun z hz =>
    hfix z hz ▸ c.one_lt_depth_push (W₀.not_isBoundaryPoint hoff (hin z hz))
  have hGbox : ∀ z ∈ box, Ψ z ∈ G ↔ z 0 = parabola (z 1) := fun z hz =>
    mem_iff_parabola hs hr hr' hoff hcircle haround hz
  have hray : ∀ j : Fin 2, ∀ ρ ∈ Icc 0 W.radius,
      W.rayCurve θ j ρ = Ψ !₂[parabola (rayHeight r j ρ), rayHeight r j ρ] := fun j ρ hρ => by
    have h : ρ ≤ r / 4 := hρ.2
    exact congrArg W₀.coord.symm
      (polar_arcAngle hs hr j (by rw [abs_of_nonneg hρ.1]; linarith))
  have haI : ∀ j, slotRadius r j ∈ Icc 0 W.radius := fun j =>
    Ioo_subset_Icc_self (slotRadius_mem hr j)
  have hslot : ∀ j, W.rayCurve θ j (slotRadius r j) = Ψ (slotPlace j) := fun j =>
    (hray j _ (haI j)).trans (congrArg Ψ (rayHeight_slotRadius hr j))
  have hnb : ∀ j, W.rayCurve θ j (slotRadius r j) ∉ (𝓡∂ 2).boundary X.carrier := fun j => by
    rw [hslot]
    exact W₀.not_isBoundaryPoint hoff (hin _ (openBox_subset (slotPlace_mem_openBox j)))
  have hnq : W.centrePt ∉ (𝓡∂ 2).boundary X.carrier :=
    W₀.not_isBoundaryPoint hoff
      (arcDisc_carrier_subset hs hr hr' hoff (W.openPart_subset_carrier W.centrePt_mem_openPart))
  set L₀ := plainPart (A := A) (X := X) p with hL₀
  have hint' : ∀ d, ∀ q ∈ unitSquare, Ψ (L₀.square d q) ∈ (𝓡∂ 2).interior X.carrier :=
    fun d q hq => by
      rw [← ModelWithCorners.compl_boundary]
      exact W₀.not_isBoundaryPoint hoff (hin _ (L₀.square_mem d hq))
  set part := L₀.toLocalPart hD (fun z hz u v huv => hpos z hz u v (by simpa using huv)) hint'
  have himage : part.image = Ψ '' L₀.image := L₀.image_toLocalPart hD _ hint'
  have hfills : ∀ d, Net.Fills G (c.push ⁻¹' (part.plaque d '' unitSquare)) := fun d =>
    fills_plaque hs hr hr' hoff hcircle haround hrest hD d
  have hvert : ∀ p' above r₀, part.IsVertical p' above r₀ →
      r₀ = (if above then (0 : Fin 3) else 2) ∧ p' = p := by
    rintro p' above r₀ ⟨d, hd, hl⟩
    cases d
    · simp [part, L₀, plainPart, PlanePart.toLocalPart] at hd
    · refine ⟨bottom_plainLegs hl, ?_⟩
      simp [part, L₀, plainPart, PlanePart.toLocalPart] at hd
      exact hd.symm
  have hnleg : ∀ b r₀, ¬ part.IsLeg b r₀ := by
    rintro b r₀ ⟨d, hd, -⟩
    cases d <;> simp [part, L₀, plainPart, PlanePart.toLocalPart] at hd
  let P : Piece c G ((Ψ ∘ toPlane) '' (toPlane ⁻¹' openBox)) {p} W.centrePt W θ :=
  { a := slotRadius r
    pt := fun j => Ψ (slotPlace j)
    vec := fun j => drawDeriv Ψ box (slotPlace j) (slotVec j)
    out := fun _ => true
    col := fun _ => A
    part := part
    a_mem := slotRadius_mem hr
    pt_eq := fun j => by rw [hslot, hfix _ (openBox_subset (slotPlace_mem_openBox j))]
    vec_eq := fun j => by
      obtain ⟨hγ, t, ht, hγ'⟩ := exists_derivWithin_rayPlace hr j
      refine ⟨t, ht, ?_⟩
      rw [← rayHeight_slotRadius hr j, ← map_smul, ← hγ']
      refine hD.mfderivWithin_eq_of_eventually (slotRadius_mem hr j) hγ (box_mem_nhds ?_) ?_
      · rw [rayHeight_slotRadius hr j]
        exact slotPlace_mem_openBox j
      · filter_upwards [Icc_mem_nhds (slotRadius_mem hr j).1 (slotRadius_mem hr j).2] with ρ hρ
        rw [Function.comp_apply, hrest _ (arcDisc_carrier_subset hs hr hr' hoff
          (hstar.rayCurve_mem hρ).2)]
        exact hray j ρ hρ
    col_interior := fun _ _ => rfl
    col_boundary := fun j y hy => absurd (hy ▸ y.2.1) (hnb j)
    out_boundary := fun j hb => absurd hb (hnb j)
    image_subset := by
      rw [himage]
      rintro _ ⟨z, hz, rfl⟩
      refine Or.inl ⟨Ψ z, ?_, hfix z (L₀.image_subset hz)⟩
      rw [image_preimage_toPlane]
      exact mem_image_of_mem _ (plainPart_image_subset p hz)
    meet := by
      intro y hy hyi
      rw [himage] at hyi
      obtain ⟨z, hz, e⟩ := hyi
      have hzb := L₀.image_subset hz
      obtain rfl : Ψ z = y := c.injective_push ((hfix z hzb).trans e)
      have h0 : z 0 = parabola (z 1) := (hGbox z hzb).1 hy
      have hzy : z = !₂[parabola (z 1), z 1] := by
        ext i; fin_cases i <;> simp [h0]
      rcases eq_or_ne (z 1) 1 with h1 | h1
      · left
        rw [hzy, h1]
        rfl
      obtain ⟨j, ρ, hρ, hh⟩ := exists_rayHeight_eq hr (height_mem_of_mem_image p hz h0) h1
      refine Or.inr ⟨j, ρ, hρ, ?_⟩
      rw [hray j ρ ⟨hρ.1.le, hρ.2.trans (haI j).2⟩, hh, ← hzy]
    covered := fun j ρ hρ => by
      have hρW : ρ ∈ Icc 0 W.radius := ⟨hρ.1, hρ.2.trans (haI j).2⟩
      rw [hrest _ (arcDisc_carrier_subset hs hr hr' hoff (hstar.rayCurve_mem hρW).2),
        hray j ρ hρW]
      rcases parabola_mem (A := A) (X := X) p (rayHeight_mem hr j hρ) with
        ⟨d, q, hq, e⟩ | ⟨t, ht, e⟩
      · exact Or.inl ⟨d, q, hq, congrArg Ψ e⟩
      · refine Or.inr ⟨(1 : Fin 3), fun p' above h => ?_, t, ht, congrArg Ψ e⟩
        have : (1 : Fin 3) = if above then 0 else 2 := (hvert p' above _ h).1
        revert this
        cases above <;> decide
    shapes := fun d => by
      cases d <;>
        simp [part, L₀, plainPart, plainLegs, PlanePart.toLocalPart, CouponKind.bottom,
          CouponKind.top]
    top_slot := fun d i j hi => by
      rcases slot_plainLegs hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨iff_of_true ?_ (hnb j), fun b => ?_⟩ <;>
        simp [part, L₀, plainPart, PlanePart.toLocalPart, CouponKind.RunsToEdge]
    top_inner := fun d i r₀ hi => by
      obtain ⟨rfl, rfl, rfl⟩ := inner_plainLegs hi
      exact ⟨p, rfl, rfl, true, rfl, rfl⟩
    bottom_slot := fun j hj => absurd hj (by simp)
    line_bottom := fun d hd => by
      cases d <;> simp [part, L₀, plainPart, PlanePart.toLocalPart, CouponKind.IsOnLine] at hd
    free := fun r₀ e => by
      refine (free_plainLegs r₀ e).trans (and_congr_right fun _ => ⟨fun h => Or.inl ?_, ?_⟩)
      · fin_cases r₀
        · exact ⟨p, true, true, rfl, rfl⟩
        · exact absurd rfl h
        · exact ⟨p, false, true, rfl, rfl⟩
      · rintro (⟨p', above, h⟩ | ⟨b, h⟩)
        · obtain ⟨rfl, -⟩ := hvert p' above r₀ h
          cases above <;> decide
        · exact absurd h (hnleg b r₀)
    inner := fun r₀ => by
      by_cases h : ∃ p' above, part.IsVertical p' above r₀
      · exact Or.inl ⟨h, fun t ht => hdeep _ (L₀.core_mem r₀ ht)⟩
      · refine Or.inr (Or.inr ⟨fun p' above hv => h ⟨p', above, hv⟩, fun b => hnleg b r₀,
          fun t ht => ⟨⟨Ψ (L₀.core r₀ t), ?_, hfix _ (L₀.core_mem r₀ ht)⟩,
            hdeep _ (L₀.core_mem r₀ ht)⟩⟩)
        have hr1 : r₀ = (1 : Fin 3) := by
          fin_cases r₀
          · exact absurd ⟨p, true, true, rfl, rfl⟩ h
          · rfl
          · exact absurd ⟨p, false, true, rfl, rfl⟩ h
        subst hr1
        refine (hGbox _ (L₀.core_mem _ ht)).2 ?_
        show link t 0 = parabola (link t 1)
        simp [link]
    crosses := fun d hd => by
      cases d <;> simp [part, L₀, plainPart, PlanePart.toLocalPart, CouponKind.IsOnLine] at hd
    deeper := fun d _ q hq => hdeep _ (L₀.square_mem d hq)
    collar := fun b hb => absurd (hb ▸ X.bdryPt_boundary b) hnq
    bulk_at := fun b d hd => by
      cases d <;> simp [part, L₀, plainPart, PlanePart.toLocalPart] at hd <;> simp [hd]
    bulkField := fun b hb => ⟨true, by rw [mem_singleton_iff.1 hb]; rfl, fun d hd => by
      cases d
      · simp [part, L₀, plainPart, PlanePart.toLocalPart] at hd
      · rfl⟩
    pair := fun b hb => ⟨false, by rw [mem_singleton_iff.1 hb]; rfl, fun d hd => by
      cases d
      · rfl
      · simp [part, L₀, plainPart, PlanePart.toLocalPart] at hd⟩
    boundaryField_at := fun b d hd => by
      cases d <;> simp [part, L₀, plainPart, PlanePart.toLocalPart] at hd
    boundaryField := fun b hb => absurd (hb ▸ X.bdryPt_boundary b) hnq
    fills := hfills }
  refine ⟨P, fun _ => rfl, fun d hd q hq => ?_, fun above r₀ hv => ?_⟩
  · cases d
    · simp [P, part, L₀, plainPart, PlanePart.toLocalPart] at hd
    · show Ψ (affineSquare (squareCorner true) (squareBase true) (squareHeight true) q) =
        Ψ (toPlane _)
      rw [square_field, toPlane_apply]
  · obtain ⟨rfl, -⟩ := hvert p above r₀ hv
    cases above <;> rfl

omit [RightRigidCategory C] in
/-- **The lifts of the short ribbons** to columns over a chart. -/
theorem exists_lift_stub (D : Double X) {Ψ : Plane → X.carrier} (hD : IsDrawingMap Ψ box)
    (hint : ∀ z ∈ box, Ψ z ∉ (𝓡∂ 2).boundary X.carrier) (p : X.Bulk)
    (hΦ0 : (Ψ ∘ toPlane) (0, 0) = X.bulkPt p) {a : ℝ} (ha : 0 < a)
    (hup : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Ψ ∘ toPlane) (0, 0) (0, 1) :
      EuclideanSpace ℝ (Fin 2)) = a • (X.bulkVec p : EuclideanSpace ℝ (Fin 2)))
    (hpos : ∀ z ∈ box, ∀ u v : Plane, 0 < area u v →
      IsPositivePair X.orientation (Ψ z) (drawDeriv Ψ box z u) (drawDeriv Ψ box z v))
    (above : Bool) :
    ∃ (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1) ∧
      Network.IsSmoothFraming f ν ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ (Ψ ∘ toPlane) '' (toPlane ⁻¹' openBox)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, 0 < (if above then (1 : ℝ) else -1) * (f s).2) ∧
      InjOn f (Icc 0 1) ∧ f 1 = ((Ψ ∘ stub (if above then 1 else 3)) 1, 0) ∧
      (∃ t > (0 : ℝ), curveVelocity f 1 =
        t • curveVelocity (fun s => ((Ψ ∘ stub (if above then 1 else 3)) s, 0)) 1) ∧
      ν 1 = (0, 1) ∧ IsColumn D.height (X.bulkPt p) (Ψ ∘ toPlane) above f ν ∧
      ∀ m ∈ D.surface.marks, D.incl m.pt = f 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        (f s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (ν s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨hO, -, hΦs, hdΦ⟩ := pairMap_props hD
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ toPlane ⁻¹' openBox :=
    Icc_subset_preimage ⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩
  have hinjd : ∀ q ∈ toPlane ⁻¹' openBox,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Ψ ∘ toPlane) q) := fun q hq v v' e =>
    toPlane_injective (hD.injective_drawDeriv (openBox_subset hq)
      ((hdΦ q hq v).symm.trans (e.trans (hdΦ q hq v'))))
  obtain ⟨m, hm, hmpt, -, -, hmvec⟩ := D.marks_bulk p above
  set u : EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec with hu
  set e₁ : EuclideanSpace ℝ (Fin 2) :=
    drawDeriv Ψ box (toPlane (0, 0)) (toPlane (1, 0)) with he₁
  set e₂ : EuclideanSpace ℝ (Fin 2) :=
    drawDeriv Ψ box (toPlane (0, 0)) (toPlane (0, 1)) with he₂
  obtain ⟨v, hv⟩ : ∃ v : Plane, drawDeriv Ψ box (toPlane (0, 0)) v = u :=
    (LinearMap.injective_iff_surjective
      (f := (drawDeriv Ψ box (toPlane (0, 0))).toLinearMap)).1
      (hD.injective_drawDeriv (openBox_subset h00)) u
  have hu' : v 0 • e₁ + v 1 • e₂ = u := by
    rw [he₁, he₂, ← map_smul, ← map_smul, ← map_add, ← hv]
    congr 1
    ext i; fin_cases i <;> simp [toPlane_apply]
  have hpair : IsPositivePair X.orientation (X.bulkPt p) e₁ e₂ := by
    rw [← hΦ0]
    exact hpos _ (openBox_subset h00) _ _ (by simp [area, toPlane_apply])
  have hvec : (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) = a⁻¹ • e₂ := by
    have h := (hdΦ _ h00 (0, 1)).symm.trans hup
    exact ((congrArg (fun e : EuclideanSpace ℝ (Fin 2) => a⁻¹ • e) h).trans
      (inv_smul_smul₀ ha.ne' _)).symm
  obtain ⟨hlt, hgt⟩ := coefficient_sign (α := v 0) (β := v 1) hpair (inv_pos.2 ha) hvec
  have hw : 0 < (if above then (1 : ℝ) else -1) * (v 0, v 1).1 := by
    cases above
    · have : v 0 < 0 := hgt (by rw [hu']; exact hmvec)
      simp; linarith
    · have : 0 < v 0 := hlt (by rw [hu']; exact hmvec)
      simp; linarith
  have hseg : ∀ g ∈ Icc (0 : ℝ) 1,
      ((if above then 1 else 3) * g, g) ∈ toPlane ⁻¹' openBox := fun g hg => by
    refine Icc_subset_preimage ⟨?_, hg.1, hg.2.trans one_le_two⟩
    cases above <;> constructor <;> simp <;> linarith [hg.1, hg.2]
  obtain ⟨f, ν, hfs, hν, hfU, hside, hfinj, hf1, hfv, hν1, hcol, hev⟩ :=
    exists_column hO hΦs hinjd D.isBoundaryDefining.contMDiff.continuous
      (fun q hq => (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h0 =>
        hint _ (openBox_subset hq) ((D.isBoundaryDefining.eq_zero_iff _).1 h0)) above hseg hw
  rw [hΦ0] at hcol
  have hstub : ∀ t ∈ Icc (0 : ℝ) 1, stub (if above then 1 else 3) t ∈ openBox := fun t ht => by
    cases above
    · exact innerCore_mem_openBox 2 ht
    · exact innerCore_mem_openBox 0 ht
  have hslot1 : stub (if above then 1 else 3) 1 = toPlane ((if above then 1 else 3), 1) := by
    rw [toPlane_apply]; ext i; fin_cases i <;> norm_num [stub]
  refine ⟨f, ν, hfs, hν, hfU, hside, hfinj, ?_, ⟨10, by norm_num, ?_⟩, hν1, hcol, ?_⟩
  · rw [hf1]
    exact Prod.ext (congrArg Ψ hslot1.symm) rfl
  · rw [hfv]
    show _ = (10 : ℝ) • curveVelocity
      (fun t => (Ψ (stub (if above then 1 else 3) t), (0 : ℝ))) 1
    rw [hD.curveVelocity_eq (contDiffOn_stub _)
      (fun t ht => openBox_subset (hstub t ht)) (right_mem_Icc.2 zero_le_one),
      Prod.smul_mk, smul_zero, ← map_smul, hslot1]
    refine Prod.ext ?_ rfl
    refine (hdΦ _ (by simpa using hseg 1 (right_mem_Icc.2 zero_le_one)) _).trans ?_
    rw [derivWithin_stub _ (right_mem_Icc.2 zero_le_one)]
    congr 1
    rw [toPlane_apply]
    ext i; fin_cases i <;> simp
    ring
  · intro m' hm' hm'0
    obtain ⟨g, -, hg0, -, hfx, hf0, -⟩ := id hcol
    have e : f 0 = D.incl m.pt := by
      rw [hmpt]
      refine Prod.ext ?_ hf0
      rw [hfx 0 (left_mem_Icc.2 zero_le_one), hg0, mul_zero]
      exact hΦ0
    obtain rfl : m' = m := D.surface.injOn_pt hm' hm (D.injective_incl (hm'0.trans e))
    filter_upwards [hev] with t ht
    refine ⟨ht.1.trans hΦ0, 1, one_pos, ?_⟩
    rw [ht.2, one_smul]
    refine (hdΦ _ h00 _).trans (?_ : _ = u)
    rw [← hv]
    congr 1
    rw [toPlane_apply]
    ext i; fin_cases i <;> simp

/-- **The piece of a bulk insertion**, with its chart and the lifts of its vertical ribbons. -/
theorem exists_piece_bulk (D : Double X) (c : BoundaryCollar X.carrier) {G J : Set X.carrier}
    (p : X.Bulk) (W₀ : Net.Disc X.carrier) {r τ : ℝ} (hr : 0 < r) (hr' : 3 * r < W₀.radius)
    (hchart : W₀.chart.extend (𝓡∂ 2) =ᶠ[𝓝 (X.bulkPt p)]
      (chartAt (EuclideanHalfSpace 2) (X.bulkPt p)).extend (𝓡∂ 2))
    (hcentre : W₀.centrePt = X.bulkPt p) (hoff : W₀.radius < W₀.centre 0)
    (hgerm : ∃ a > (0 : ℝ), (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) = a • Net.dir τ)
    (hcircle : ∀ y ∈ W₀.carrier, dist (W₀.coord y) W₀.centre = r → y ∈ G)
    (haround : ∀ y ∈ W₀.carrier, y ∈ G → dist (W₀.coord y) W₀.centre = r ∨
      r ≤ dist (W₀.coord y) W₀.centre ∧
        |⟪W₀.coord y - W₀.centre, Net.dir (τ + π / 2)⟫| ≤ dist (W₀.coord y) W₀.centre / 4)
    (hJ : ∀ y ∈ W₀.carrier, y ∈ J →
      |⟪W₀.coord y - W₀.centre, Net.dir (τ + π / 2)⟫| ≤ dist (W₀.coord y) W₀.centre / 4)
    (hJG : J ⊆ G) (hrest : ∀ y ∈ W₀.carrier, c.push y = y) :
    ∃ (Φ : ℝ × ℝ → X.carrier) (O : Set (ℝ × ℝ)) (K : Set X.carrier) (W : Net.Disc X.carrier)
      (θ : Fin 2 → ℝ → ℝ) (P : Piece c G (Φ '' O) {p} W.centrePt W θ),
      IsOpen O ∧ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ⊆ O ∧ InjOn Φ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O ∧
      MapsTo Φ O ((𝓡∂ 2).interior X.carrier) ∧
      (∀ q ∈ O, IsPositivePair X.orientation (Φ q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (0, 1))) ∧
      Φ (0, 0) = X.bulkPt p ∧
      (∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (0, 0) (0, 1) : EuclideanSpace ℝ (Fin 2)) =
        a • (X.bulkVec p : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ d, P.part.kind d = .bulkField p →
        ∀ q ∈ unitSquare, P.part.plaque d q = Φ (4 * q.1, 1 + q.2)) ∧
      IsCompact K ∧ Φ '' O ⊆ K ∧ K ⊆ W₀.openPart ∧ Disjoint K J ∧
      Net.IsStar G W θ ∧ W.carrier ⊆ Φ '' O ∧ (∀ j, P.out j = true) ∧
      ∀ above r₀, P.part.IsVertical p above r₀ → ∃ (f : ℝ → X.carrier × ℝ)
          (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
        ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1) ∧
        Network.IsSmoothFraming f ν ∧
        (∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ Φ '' O) ∧
        (∀ s ∈ Ico (0 : ℝ) 1, 0 < (if above then (1 : ℝ) else -1) * (f s).2) ∧
        InjOn f (Icc 0 1) ∧ f 1 = (P.part.core r₀ 1, 0) ∧
        (∃ t > (0 : ℝ), curveVelocity f 1 = t • curveVelocity (fun s => (P.part.core r₀ s, 0)) 1) ∧
        ν 1 = (0, 1) ∧ IsColumn D.height (X.bulkPt p) Φ above f ν ∧
        ∀ m ∈ D.surface.marks, D.incl m.pt = f 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
          (f s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (ν s).1 =
            β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
              EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨a₀, ha₀, hgerm⟩ := hgerm
  obtain ⟨s, hs, hD, hpos⟩ := exists_positive_coords (τ := τ) X.orientation hr hr' hoff
  have hin : ∀ z ∈ box, chartMap W₀ r τ s z ∈ W₀.carrier := fun z hz =>
    (coord_symm_mem hs hr hr' hoff hz).1
  obtain ⟨P, hout, hfield, hvert⟩ := exists_plainPiece c p hs hr hr' hoff hcircle haround hrest hD
    hpos
  obtain ⟨hO, himgO, hΦs, hdΦ⟩ := pairMap_props hD
  have hL0 : toPlane ((0, 0) : ℝ × ℝ) = 0 := by
    rw [toPlane_apply]; ext i; fin_cases i <;> simp
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ toPlane ⁻¹' openBox := by
    rw [mem_preimage, hL0]; norm_num [openBox]
  have hΦ0 : (chartMap W₀ r τ s ∘ toPlane) (0, 0) = X.bulkPt p := by
    rw [Function.comp_apply, hL0, chartMap, coordMap_origin]
    exact hcentre
  have hup : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (chartMap W₀ r τ s ∘ toPlane) (0, 0) (0, 1) :
      EuclideanSpace ℝ (Fin 2)) = (r / 4 / a₀) • (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) := by
    refine (hdΦ _ h00 _).trans ?_
    rw [hL0, toPlane_apply]
    refine (mfderiv_chart_up hs hr hr' hoff (by rw [hcentre]; exact hchart) hD).trans ?_
    have e : (r / 4 / a₀) • (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) = (r / 4) • dir τ :=
      (congrArg (fun e : EuclideanSpace ℝ (Fin 2) => (r / 4 / a₀) • e) hgerm).trans
        ((smul_smul (r / 4 / a₀) a₀ (dir τ)).trans (by rw [div_mul_cancel₀ _ ha₀.ne']))
    exact e.symm
  refine ⟨chartMap W₀ r τ s ∘ toPlane, toPlane ⁻¹' openBox, chartMap W₀ r τ s '' box, _, _, P,
    hO, Icc_subset_preimage, fun q hq q' hq' e => toPlane_injective
      (hD.injOn (openBox_subset hq) (openBox_subset hq') e), hΦs,
    fun q hq => ?_, fun q hq => ?_, hΦ0, ⟨_, by positivity, hup⟩, hfield,
    isCompact_box.image_of_continuousOn hD.smooth.continuousOn,
    himgO ▸ image_mono openBox_subset, ?_, ?_,
    isStar_arc hs hr hr' hoff hcircle haround, ?_, hout, ?_⟩
  · rw [← ModelWithCorners.compl_boundary]
    exact W₀.not_isBoundaryPoint hoff (hin _ (openBox_subset hq))
  · rw [hdΦ q hq (1, 0), hdΦ q hq (0, 1)]
    exact hpos _ (openBox_subset hq) _ _ (by simp [area, toPlane_apply])
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hin z hz).1, ?_⟩
    rw [mem_preimage, chartMap, (coord_symm_mem hs hr hr' hoff hz).2, mem_ball]
    exact (dist_coordMap_lt hr hs hz).trans hr'
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzJ
    have h0 := (mem_iff_parabola hs hr hr' hoff hcircle haround hz).1 (hJG hzJ)
    have h1 := hJ _ (hin z hz) hzJ
    rw [chartMap, (coord_symm_mem hs hr hr' hoff hz).2] at h1
    exact (parabola_not_sector hr hs hz h0.ge).not_ge h1
  · intro y hy
    obtain ⟨z, hz, e⟩ := arcDisc_subset_image hs hr hr' hoff hy
    exact himgO ▸ ⟨z, hz, e.symm⟩
  intro above r₀ hv
  rw [hvert above r₀ hv]
  exact exists_lift_stub D hD (fun q hq => W₀.not_isBoundaryPoint hoff (hin _ hq)) p hΦ0
    (by positivity : 0 < r / 4 / a₀) hup hpos above

end DefectTQFT.FRS

end
