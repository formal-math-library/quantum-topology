/-
The pieces at the vertices and the middles of the edges inside a surface.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Coordinates
import Canon.Lemmas.DefectTQFT.FRS.Existence.Piece
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoxSquare
import Canon.Lemmas.DefectTQFT.FRS.Net.Tail

/-!
# Pieces inside the surface

At a branch point with three rays and at a point with two rays there is one coupon, a square in
sheared coordinates which holds the point and is left by all rays across one base.

## Main results

* `DefectTQFT.FRS.exists_piece_square`: one coupon on a given rectangle at an apex.
* `DefectTQFT.FRS.exists_piece_interior`: the pieces at vertices and edges.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar shear unshear box)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- A smooth map with a smooth inverse is an immersion. -/
theorem injective_fderiv_of_leftInverse {g g' : Plane → Plane} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (hl : Function.LeftInverse g' g) (z : Plane) :
    Function.Injective (fderiv ℝ g z) := by
  have h := (hg'.differentiable (by simp) (g z)).hasFDerivAt.comp z
    (hg.differentiable (by simp) z).hasFDerivAt
  rw [show g' ∘ g = id from funext hl] at h
  intro a b hab
  have hc := h.unique (hasFDerivAt_id z)
  exact (congrArg (fun M : Plane →L[ℝ] Plane => M a) hc).symm.trans
    ((congrArg (fderiv ℝ g' (g z)) hab).trans (congrArg (fun M : Plane →L[ℝ] Plane => M b) hc))

omit [RightRigidCategory C] in
/-- **One square at an apex**: where in coordinates `g` a rectangle holds the apex and is left by
each ray once across its upper side, there is the piece of one coupon on it. -/
theorem exists_piece_square (c : BoundaryCollar X.carrier) {G : Set X.carrier}
    {W : Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ} (hstar : Net.IsStar G W θ)
    (hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) (edge : Bool)
    (hn : n = if edge then 2 else 3) {g g' : Plane → Plane} (hgs : ContDiff ℝ ∞ g)
    (hgs' : ContDiff ℝ ∞ g') (hl : Function.LeftInverse g' g) (hr : Function.RightInverse g' g)
    {L h L' h' : ℝ} (hL : 0 < L) (hh : 0 < h) (hLL : L < L') (hhh : h < h') {a x : Fin n → ℝ}
    (hball : MapsTo g (box L' h') (ball W.centre W.radius))
    (hrad : ∀ j, a j ∈ Ioo 0 W.radius) (hplace : ∀ j, |x j| < L)
    (hplace_inj : Function.Injective x)
    (hcross : ∀ j, g' (polar W.centre (a j) (θ j (a j))) = !₂[x j, h])
    (hinside : ∀ j, ∀ ρ ∈ Ico 0 (a j),
      |g' (polar W.centre ρ (θ j ρ)) 0| < L ∧ |g' (polar W.centre ρ (θ j ρ)) 1| < h)
    (houtside : ∀ j, ∀ ρ ∈ Ioc (a j) W.radius, g' (polar W.centre ρ (θ j ρ)) ∉ box L h)
    (htrans : ∀ j,
      0 < derivWithin (fun ρ => g' (polar W.centre ρ (θ j ρ))) (Icc 0 W.radius) (a j) 1) :
    ∃ P : Piece c G W.openPart ∅ W.centrePt W θ, P.a = a ∧ (∀ j, P.out j = !edge) ∧
      (∀ d, ∃ s : ℝ, |s| = 1 ∧ ∀ q ∈ unitSquare, P.part.plaque d q =
        c.push (W.coord.symm (g (boxSquare L h s (outward (!edge)) q)))) ∧
      IsEmpty P.part.Inner := by
  classical
  have hoff : W.radius < W.centre 0 := by
    refine W.centred.resolve_left fun h0 => ?_
    have hb : W.centrePt ∈ (𝓡∂ 2).boundary X.carrier := W.isBoundaryPoint_centrePt_iff.2 h0
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb (hint (W.openPart_subset_carrier W.centrePt_mem_openPart))
  have hnb : ∀ {y}, y ∈ W.carrier → y ∉ (𝓡∂ 2).boundary X.carrier := fun {y} hy hb => by
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb (hint hy)
  have hγ0 : g' W.centre ∈ {z : Plane | |z 0| < L ∧ |z 1| < h} := by
    have h0 := hinside ⟨0, hstar.pos⟩ 0 ⟨le_rfl, (hrad _).1⟩
    rwa [Net.polar_zero] at h0
  have hup : ∀ z ∈ box L' h',
      g z ∈ closedBall W.centre W.radius ∩ Net.upper := fun z hz => by
    refine ⟨ball_subset_closedBall (hball hz), ?_⟩
    have h1 := (PiLp.norm_apply_le (g z - W.centre) 0).trans
      (mem_ball_iff_norm.1 (hball hz)).le
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at h1
    show (0 : ℝ) ≤ g z 0
    linarith [h1.1]
  have hsub : box L h ⊆ box L' h' := fun z hz =>
    ⟨hz.1.trans hLL.le, hz.2.trans hhh.le⟩
  have hboxo : IsOpen {z : Plane | |z 0| < L' ∧ |z 1| < h'} :=
    (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)).abs continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)).abs continuous_const)
  have hne : (interior (box L' h')).Nonempty := by
    refine ⟨0, (hboxo.subset_interior_iff (t := box L' h')).2
      (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_⟩
    show |(0 : Plane) 0| < L' ∧ |(0 : Plane) 1| < h'
    simp [hL.trans hLL, hh.trans hhh]
  have hconv : Convex ℝ (box L' h') := by
    have key : ∀ i : Fin 2, ∀ M, Convex ℝ {z : Plane | |z i| ≤ M} := fun i M => by
      simp only [abs_le]
      exact (convex_Icc (-M) M).linear_preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).toLinearMap
    exact (key 0 _).inter (key 1 _)
  set Φ : Plane → X.carrier := c.push ∘ W.coord.symm ∘ g with hΦ
  have hD : IsDrawingMap Φ (box L' h') :=
    isDrawingMap_chart W.chart_mem hconv hne hgs hl.injective.injOn
      (fun z _ => injective_fderiv_of_leftInverse hgs hgs' hl z)
      (fun z hz => W.subset_target (hup z hz)) c.contMDiff_push c.injective_push
      fun z _ => c.injective_mfderiv_push _
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign X.orientation
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set top : Bool := !edge with htop
  set ζ : ℝ := outward top with hζ
  have hζ' : ζ = 1 ∨ ζ = -1 := by cases edge <;> simp [hζ, htop, outward]
  set s : ℝ := σ * ζ with hs
  have hζa : |ζ| = 1 := by rcases hζ' with e | e <;> rw [e] <;> norm_num
  have hsa : |s| = 1 := by rcases hσ with rfl | rfl <;> simp [hs, hζa]
  obtain ⟨hsqbox, -⟩ := image_boxSquare hsa hζa hL hh
  have hpos : 0 < σ * area !₂[2 * L * s, 0] !₂[0, 2 * h * ζ] := by
    have : σ * area !₂[2 * L * s, 0] !₂[0, 2 * h * ζ] = 4 * L * h * ((σ * σ) * (|ζ| * |ζ|)) := by
      rw [area_boxSquare, abs_mul_abs_self, hs]
      ring
    rw [this, hσ2, hζa]
    positivity
  have hU : MapsTo (boxSquare L h s ζ) unitSquare (box L' h') := fun q hq =>
    hsub (hsqbox ▸ mem_image_of_mem _ hq)
  -- the curves of the rays in the coordinates
  set γ : Fin n → ℝ → Plane := fun j ρ => g' (polar W.centre ρ (θ j ρ)) with hγ
  have hray : ∀ j, ∀ ρ, Φ (γ j ρ) = c.push (W.rayCurve θ j ρ) := fun j ρ => by
    simp [hΦ, hγ, hr _, Disc.rayCurve]
  have hγmem : ∀ j, ∀ ρ ∈ Icc 0 (a j), γ j ρ ∈ box L h := fun j ρ hρ => by
    rcases hρ.2.lt_or_eq with hlt | rfl
    · exact ⟨(hinside j ρ ⟨hρ.1, hlt⟩).1.le, (hinside j ρ ⟨hρ.1, hlt⟩).2.le⟩
    · rw [show γ j (a j) = !₂[x j, h] from hcross j]
      exact ⟨by simpa using (hplace j).le, by simp [abs_of_pos hh]⟩
  set xp : Fin n → ℝ := fun j => (1 + s * x j / L) / 2 with hxp
  have hxp' : ∀ j, xp j ∈ Ioo (0 : ℝ) 1 := fun j => by
    have : |s * x j / L| < 1 := by
      rw [abs_div, abs_mul, hsa, one_mul, abs_of_pos hL, div_lt_one hL]
      exact hplace j
    rw [abs_lt] at this
    simp only [hxp]
    constructor <;> linarith
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hsa
  have hxinj : Function.Injective xp := fun i j e => hplace_inj (by
    simp only [hxp, div_left_inj' (two_ne_zero : (2 : ℝ) ≠ 0), add_right_inj,
      div_left_inj' hL.ne'] at e
    exact mul_left_cancel₀ hs0 e)
  set vec' : Fin n → Plane := fun j => derivWithin (γ j) (Icc 0 W.radius) (a j) with hvec'
  have hlev : (1 + ζ * h / h) / 2 = level top := by
    rw [mul_div_cancel_right₀ _ hh.ne']
    cases edge <;> simp [hζ, htop, outward, level]
  set L₀ := PlanePart.single (X := X) (σ := σ) (pt := fun j => !₂[x j, h]) (vec := vec')
    (out := fun _ : Fin n => top) (col := fun _ => A) !₂[-(L * s), -(h * ζ)] !₂[2 * L * s, 0]
    !₂[0, 2 * h * ζ] hpos hU top
    (if edge then .edge else .vertex)
    (if edge then Arrow.mk (edgeMorphism A) else Arrow.mk (vertexMorphism A)) A (fun _ => rfl)
    (fun _ => rfl) xp hxp' hxinj
    (fun j => by
      refine (boxSquare_symm hsa hζa hL hh !₂[x j, h]).symm.trans ?_
      show boxSquare L h s ζ ((1 + s * x j / L) / 2, (1 + ζ * h / h) / 2) = _
      rw [hlev]
      rfl)
    (fun j => ⟨vec' j 0 / (2 * L * s), vec' j 1 / (2 * h),
      div_pos (htrans j) (by positivity), by
        ext i
        fin_cases i
        · simp [hL.ne', hs0]
        · simp [← hζ]
          field_simp
          rw [← sq_abs, hζa]
          ring⟩)
    (by cases edge <;> simp [htop, hn] <;> rfl)
    (by cases edge <;> simp [htop, hn] <;> rfl)
  have hintΦ : ∀ q ∈ unitSquare, 1 < c.depth (Φ (boxSquare L h s ζ q)) := fun q hq => by
    refine c.one_lt_depth_push (hnb ?_)
    rw [W.carrier_eq_image]
    exact mem_image_of_mem _ (hup _ (hU hq))
  set part := L₀.toLocalPart hD (fun z hz p q hpq => (hsign z hz p q).2 hpq) (fun _ q hq => by
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    exact (hintΦ q hq).not_ge (((c.isCollar.1.eq_zero_iff _).2 hb).trans_le zero_le_one))
  set K : Set X.carrier := W.coord.symm '' (g '' box L h) with hK
  have hplaque : ∀ d : part.Coupon, part.plaque d '' unitSquare = c.push '' K := fun _ => by
    show (Φ ∘ boxSquare L h s ζ) '' unitSquare = _
    rw [image_comp, hsqbox, hK, hΦ, image_comp, image_comp]
  have himage : part.image = c.push '' K := by
    have : IsEmpty part.Inner := inferInstanceAs (IsEmpty Empty)
    have : Nonempty part.Coupon := ⟨()⟩
    rw [LocalPart.image, iUnion_of_empty (fun r : part.Inner => part.core r '' Icc (0 : ℝ) 1),
      union_empty, iUnion_congr hplaque, iUnion_const]
  have hKsub : K ⊆ W.openPart := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨W.coord_source ▸ W.coord.map_target (W.subset_target (hup z (hsub hz))), ?_⟩
    rw [mem_preimage, show W.coord (W.coord.symm (g z)) = g z from
      W.coord.right_inv (W.subset_target (hup z (hsub hz)))]
    exact hball (hsub hz)
  -- the net in the box
  have hGK : ∀ y ∈ G, ∀ z ∈ box L h, W.coord.symm (g z) = y →
      y = W.centrePt ∨ ∃ j, ∃ ρ ∈ Ioc 0 (a j), y = W.rayCurve θ j ρ ∧ z = γ j ρ := by
    intro y hy z hz he
    by_cases hyc : y = W.centrePt
    · exact Or.inl hyc
    have hym : y ∈ W.carrier :=
      W.openPart_subset_carrier (he ▸ hKsub ⟨_, mem_image_of_mem g hz, rfl⟩)
    obtain ⟨j, ρ, hρ, hye⟩ := hstar.exists_rayCurve_eq ⟨hy, hym⟩ hyc
    have hzeq : z = γ j ρ := by
      have h2 := congrArg W.coord (he.trans hye.symm)
      rw [hstar.coord_rayCurve (Ioc_subset_Icc_self hρ),
        show W.coord (W.coord.symm (g z)) = g z from
          W.coord.right_inv (W.subset_target (hup z (hsub hz)))] at h2
      simp only [hγ, ← h2, hl z]
    refine Or.inr ⟨j, ρ, ⟨hρ.1, not_lt.1 fun hlt => ?_⟩, hye.symm, hzeq⟩
    exact houtside j ρ ⟨hlt, hρ.2⟩ (by simpa [hzeq, hγ] using hz)
  have hfill : Net.Fills G K := by
    have hzγ : ∀ j, !₂[x j, h] = γ j (a j) := fun j => (hcross j).symm
    have hzray : ∀ j, W.coord.symm (g (γ j (a j))) = W.rayCurve θ j (a j) := fun j => by
      simp [hγ, hr _, Disc.rayCurve]
    refine fills_box W hgs.continuous hl.injective ?_ hL hh
      (fun z hz => hup z (hsub hz)) ((finite_range fun j => γ j (a j)).subset ?_) ?_
    · have hVeq : g '' {z | |z 0| < L ∧ |z 1| < h} =
          g' ⁻¹' {z | |z 0| < L ∧ |z 1| < h} := by
        ext p
        exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [mem_preimage, hl z], fun hp => ⟨_, hp, hr p⟩⟩
      rw [hVeq]
      exact ((isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)).abs continuous_const).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)).abs continuous_const)).preimage
          hgs'.continuous
    · rintro z ⟨hz, hnot, hzG⟩
      rcases hGK _ hzG z hz rfl with he | ⟨j, ρ, hρ, -, hzρ⟩
      · refine absurd ?_ hnot
        have h3 : g' (g z) = g' W.centre := congrArg _
          (W.coord.symm.injOn (W.subset_target (hup z (hsub hz))) W.centre_mem_target he)
        rw [hl z] at h3
        rw [h3]
        exact hγ0
      · rcases hρ.2.lt_or_eq with hlt | rfl
        · exact absurd (hzρ ▸ hinside j ρ ⟨hρ.1.le, hlt⟩) hnot
        · exact ⟨j, hzρ.symm⟩
    · refine ⟨γ ⟨0, hstar.pos⟩ (a _), hγmem _ _ ⟨(hrad _).1.le, le_rfl⟩, fun hlt => ?_, ?_⟩
      · rw [← hzγ] at hlt
        simp [abs_of_pos hh] at hlt
      · rw [hzray]
        exact (hstar.rayCurve_mem (Ioo_subset_Icc_self (hrad _))).1
  have hbd : ∀ j, W.rayCurve θ j (a j) ∉ (𝓡∂ 2).boundary X.carrier := fun j =>
    hnb (hstar.rayCurve_mem (Ioo_subset_Icc_self (hrad j))).2
  refine ⟨{
    a := a
    pt := fun j => Φ !₂[x j, h]
    vec := fun j => drawDeriv Φ (box L' h') !₂[x j, h] (vec' j)
    out := fun _ => top
    col := fun _ => A
    part := part
    a_mem := hrad
    pt_eq := fun j => by rw [← hray, show γ j (a j) = !₂[x j, h] from hcross j]
    vec_eq := fun j => ⟨1, one_pos, ?_⟩
    col_interior := fun _ _ => rfl
    col_boundary := fun j y hy => absurd (hy ▸ y.2.1) (hbd j)
    out_boundary := fun j hb => absurd hb (hbd j)
    image_subset := himage ▸ (image_mono hKsub).trans subset_union_left
    meet := ?_
    covered := fun j ρ hρ => Or.inl ⟨(), by
      rw [← hray]
      refine (hplaque ()).ge ⟨_, ⟨_, mem_image_of_mem g (hγmem j ρ hρ), rfl⟩, rfl⟩⟩
    shapes := ?_
    top_slot := ?_
    top_inner := fun d i r => r.elim
    bottom_slot := ?_
    line_bottom := ?_
    free := fun r => r.elim
    inner := fun r => r.elim
    crosses := ?_
    deeper := fun _ _ q hq => hintΦ q hq
    collar := fun b hb => absurd (hb ▸ X.bdryPt_boundary b)
      (hnb (W.openPart_subset_carrier W.centrePt_mem_openPart))
    bulk_at := ?_
    bulkField := fun b hb => hb.elim
    pair := fun b hb => hb.elim
    boundaryField_at := ?_
    boundaryField := fun b hb => absurd (hb ▸ X.bdryPt_boundary b)
      (hnb (W.openPart_subset_carrier W.centrePt_mem_openPart))
    fills := fun d => by rwa [hplaque, preimage_image_eq _ c.injective_push] }, rfl, fun _ => rfl,
    fun _ => ⟨s, hsa, fun _ _ => rfl⟩, (inferInstanceAs (IsEmpty Empty) : IsEmpty part.Inner)⟩
  · -- the velocity
    rw [one_smul, ← show γ j (a j) = !₂[x j, h] from hcross j]
    refine hD.mfderivWithin_eq_of_eventually (hrad j)
      (hgs'.comp_contDiffOn (Net.contDiffOn_polar (hstar.smooth j) _))
      (mem_of_superset (hboxo.mem_nhds ?_) fun z hz => ⟨hz.1.le, hz.2.le⟩)
      (Eventually.of_forall fun ρ => (hray j ρ).symm)
    rw [show γ j (a j) = !₂[x j, h] from hcross j]
    refine ⟨(hplace j).trans hLL, ?_⟩
    show |h| < h'
    rw [abs_of_pos hh]
    exact hhh
  · intro y hy hyi
    rw [himage] at hyi
    obtain ⟨y', ⟨_, ⟨z, hz, rfl⟩, rfl⟩, e⟩ := hyi
    rcases hGK y hy z hz (c.injective_push e) with h' | ⟨j, ρ, hρ, he, -⟩
    exacts [Or.inl h', Or.inr ⟨j, ρ, hρ, he⟩]
  · intro d
    cases edge <;> subst hn <;>
      simp [part, L₀, htop, PlanePart.toLocalPart, PlanePart.single, CouponKind.bottom,
        CouponKind.top, CouponKind.morphism, List.ofFn_succ]
  · intro d i j hi
    refine ⟨⟨fun _ => hbd j, fun _ => ?_⟩, ?_⟩ <;>
      cases edge <;>
      simp [part, L₀, htop, PlanePart.toLocalPart, PlanePart.single, CouponKind.RunsToEdge]
  · intro j hj
    refine ⟨(), fun hb => absurd hb (hbd j), fun _ => ?_⟩
    cases edge
    · simp [htop] at hj
    · simp [part, L₀, htop, PlanePart.toLocalPart, PlanePart.single]
      exact List.mem_ofFn.2 ⟨(Tuple.sort xp).symm j, by simp⟩
  all_goals
    intros
    cases edge <;>
      simp_all [part, L₀, PlanePart.toLocalPart, PlanePart.single, CouponKind.IsOnLine]

omit [RightRigidCategory C] in
/-- **Pieces at vertices and edges inside.** -/
theorem exists_piece_interior (c : BoundaryCollar X.carrier) {G : Set X.carrier}
    {W : Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ} (hstar : Net.IsStar G W θ)
    (hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) (edge : Bool)
    (hn : n = if edge then 2 else 3) :
    ∃ P : Piece c G W.openPart ∅ W.centrePt W θ, ∀ j, P.out j = !edge := by
  obtain ⟨φ, κ, L, h, a, x, hB⟩ := Net.exists_band (c := W.centre) W.radius_pos W.radius_pos
    hstar.smooth hstar.continuous hstar.separated
  obtain ⟨P, -, hP, -⟩ := exists_piece_square c hstar hint edge hn
    (Net.contDiff_shear W.centre φ κ) (Net.contDiff_unshear _ _ _) (Net.unshear_shear _ _ _)
    (Net.shear_unshear _ _ _) hB.width_pos hB.height_pos
    (show L < 2 * L by linarith [hB.width_pos]) (show h < 2 * h by linarith [hB.height_pos])
    hB.subset_ball hB.radius_mem hB.place_mem hB.place_injective hB.crossing hB.inside hB.outside
    hB.transversal
  exact ⟨P, hP⟩

end DefectTQFT.FRS

end
