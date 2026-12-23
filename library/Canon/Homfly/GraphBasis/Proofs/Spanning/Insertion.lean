/-
Any diagram between the rows of a straight ball takes its place.
-/
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Homfly.GraphBasis.Proofs.Spanning.Extraction

/-!
# Diagrams inserted for a straight ball

The straight ends of a straight ball shown in a box are cut just inside the cube.  What is then in
the box is replaced by any diagram between the two rows, retracted into the box.

## Main results

* `SkeinStructure.GraphBasis.IsStraightBall.exists_insertion`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {X Y : FreeMonoidalCategory (C × Bool)} {δ : ℝ} {Γ rest : Figure C}
  {D : Diagram A B} {o : ℝ × ℝ × ℝ} {ε : ℝ}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The cylinder over a row, shifted, consists of straight lines. -/
theorem mem_shift_cylinder {c : ℝ} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ ((RibbonDiagramB.boundary X).cylinder.map (shift c)).1 ↔
      z ∈ rowLines X (fun a _ => a) (Icc c (c + 1)) := by
  have hshift : ∀ p : ℝ × ℝ × ℝ, fderiv ℝ (shift c) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    fun p => by
      have e : shift c = fun q => q + (0, 0, c) := funext fun q => by simp [shift, Prod.ext_iff]
      rw [e, fderiv_add_const, fderiv_fun_id]
  rw [mem_rowLines_straight]
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩
    exact ⟨a, ha, t + c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy, k,
      by simp [hshift, shift]⟩
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩
    exact ⟨_, ⟨a, ha, t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy, k, rfl⟩,
      by simp [hshift, shift]⟩

/-- **A diagram inserted for a straight ball.** -/
theorem IsStraightBall.exists_insertion (hΓ : IsStraightBall X Y δ Γ) (hε : 0 < ε)
    (hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube) {N : Set (ℝ × ℝ × ℝ)}
    (hD : D.support ∩ openCube ⊆ N) (hN : ∀ p ∈ column, boxMap o ε p ∈ N)
    (hfig : innerFigure D.figure = rest ⊔ Γ.map (boxMap o ε))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ boxMap o ε '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ boxMap o ε '' column)
    (F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) :
    ∃ D' : Diagram A B, D'.support ∩ openCube ⊆ N ∧
      innerFigure D'.figure = rest ⊔ (diagramColumnFigure F).map (boxMap o ε) := by
  classical
  have hε0 : ε ≠ 0 := hε.ne'
  have hδ := hΓ.pos
  have hδ' := hΓ.lt
  have hcol : closedCube ⊆ columnSlab := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨h, h0, hh, hsmall⟩ := exists_small X Y hΓ.pos
  set τ : Bool → ℝ := fun top => if top then 1 - h else 0 with hτ
  obtain ⟨D₁, f, hfig₁, hfig₂⟩ := hΓ.exists_cut hε hcube hfig hrest hrest' h0 hh hsmall
    τ ⟨by simp [hτ, h0.le], by simp [hτ]⟩ ⟨by simp [hτ], by simp [hτ, h0.le]⟩
  have hsub : D₁.figure.1 ⊆ D.figure.1 := hfig₁ ▸ fun z hz => hz.1
  set R₀ := innerRibbons D₁ o ε
  set K₀ := innerCoupons D₁ o ε
  -- the coupons
  have hsquare : ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      ∀ q ∈ unitSquare, cutSquare (cutOrigin o ε h (τ top) a) (ε * h) q ∈
        boxMap o ε '' closedCube := by
    intro top a ha q hq
    rw [cutSquare, boxMap_cutOrigin]
    obtain ⟨⟨h1, h2⟩, -⟩ := hsmall top a ha
    refine mem_image_of_mem _ ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      cases top <;> simp [hτ] <;>
      nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hsq : ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      ∃ c ∈ K₀, ∃ q ∈ unitSquare, D₁.plaque c q = boxMap o ε (facePoint top a) := by
    intro top a ha
    obtain ⟨c, hc⟩ : (unitSquare.domRestrict
        (cutSquare (cutOrigin o ε h (τ top) a) (ε * h)), f top a) ∈ D₁.figure.2 :=
      hfig₂ ▸ Or.inr ⟨top, a, ha, rfl⟩
    have hq : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), t) ∈ unitSquare := fun t ht =>
      ⟨by norm_num, ht⟩
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        D₁.plaque c (1 / 2, t) = boxMap o ε (1 / 2, a.1.2, τ top + h * t) := fun t ht => by
      refine (congrFun (congrArg Prod.fst hc) ⟨_, hq t ht⟩).trans ?_
      show cutSquare _ _ _ = _
      rw [cutSquare, boxMap_cutOrigin]
      congr 1
      simp only [Prod.mk.injEq]
      exact ⟨by ring, by ring, trivial⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨c, ⟨_, hq _ hhalf, ?_⟩, _, hq _ (level_mem_Icc top),
      (hpt _ (level_mem_Icc top)).trans (by cases top <;> simp [facePoint, hτ, level])⟩
    rw [hpt _ hhalf]
    refine mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩,
      (RibbonDiagramB.boundary_point_shape ha).2.2⟩, ?_, ?_⟩ <;>
      cases top <;> simp [hτ] <;> linarith
  have hcut : HasCutFaces D₁ o ε := hΓ.hasCutFaces hε hcube hfig hrest hsub fun top a ha => by
    obtain ⟨c, -, hc⟩ := hsq top a ha
    exact ⟨c, hc⟩
  have hcoupon : ∀ c, (c ∈ K₀ ∧ ∀ q ∈ unitSquare, D₁.plaque c q ∈ boxMap o ε '' closedCube) ∨
      ((unitSquare.domRestrict (D₁.plaque c), Arrow.mk (D₁.colouring.coupon c)) ∈ rest.2 ∧
        c ∉ K₀) := by
    intro c
    have hmem : (unitSquare.domRestrict (D₁.plaque c), Arrow.mk (D₁.colouring.coupon c)) ∈
        D₁.figure.2 := ⟨c, rfl⟩
    rw [hfig₂] at hmem
    have hmid : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by norm_num [unitSquare]
    rcases hmem with hmem | ⟨top, a, ha, e⟩
    · rw [show D.figure.2 = (innerFigure D.figure).2 from rfl, hfig] at hmem
      rcases hmem with hmem | ⟨w, hw, e⟩
      · refine Or.inr ⟨hmem, fun ⟨q, hq, p, hp, e⟩ => hrest' _ hmem ⟨q, hq⟩ ⟨p,
          columnSlab_subset_column (hcol (Replace.openCube_subset_closedCube hp)), e⟩⟩
      · have hop : ∀ q (hq : q ∈ unitSquare), D₁.plaque c q ∈ boxMap o ε '' openCube :=
          fun q hq => by
            rw [show D₁.plaque c q = boxMap o ε (w.1 ⟨q, hq⟩) from
              (congrFun (congrArg Prod.fst e) ⟨q, hq⟩).symm]
            have hm := hΓ.coupons w hw ⟨q, hq⟩
            exact mem_image_of_mem _ ⟨hm.1, by linarith [hm.2.1], by linarith [hm.2.2]⟩
        exact Or.inl ⟨⟨_, hmid, hop _ hmid⟩, fun q hq =>
          image_mono (fun p hp => Replace.openCube_subset_closedCube hp) (hop q hq)⟩
    · have hp : ∀ q (hq : q ∈ unitSquare), D₁.plaque c q =
          cutSquare (cutOrigin o ε h (τ top) a) (ε * h) q :=
        fun q hq => congrFun (congrArg Prod.fst e) ⟨q, hq⟩
      refine Or.inl ⟨?_, fun q hq => hp q hq ▸ hsquare top a ha q hq⟩
      refine ⟨_, hmid, ?_⟩
      rw [hp _ hmid, cutSquare, boxMap_cutOrigin]
      refine mem_image_of_mem _ ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
        cases top <;> simp [hτ] <;>
        linarith [(RibbonDiagramB.boundary_point_shape ha).2.2.1,
          (RibbonDiagramB.boundary_point_shape ha).2.2.2]
  -- the points on the faces
  have hface : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedCube \ openCube,
      D₁.strand r s = boxMap o ε p →
        ∃ top, ∃ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts, p = facePoint top a ∧
          ∃ e, s = level e ∧ ∃ c ∈ K₀, ∃ side, (r, e) ∈ D₁.graph.legs c side := by
    intro r s hs p hp hpe
    obtain ⟨top, a, ha, rfl⟩ := hΓ.exists_facePoint hε hcube hfig hrest hsub hs hp hpe
    obtain ⟨c, hc, q, hq, hcq⟩ := hsq top a ha
    obtain ⟨e, side, hleg, hse, -⟩ := D₁.strand_plaque r c s q hs hq (hpe.trans hcq.symm)
    exact ⟨top, a, ha, rfl, e, hse, c, hc, side, hleg⟩
  have hfmem : ∀ (top : Bool) a, a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts →
      facePoint top a ∈ closedCube \ openCube := fun top a ha =>
    ⟨⟨⟨show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num,
      Ioo_subset_Icc_self (RibbonDiagramB.boundary_point_shape ha).2.2⟩, level_mem_Icc top⟩,
      fun ho => by cases top <;> simp [facePoint, openCube, level] at ho⟩
  -- the outer ribbons cover the faces
  have hcov : ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      ∃ r e, r ∉ R₀ ∧ D₁.strand r (level e) = boxMap o ε (facePoint top a) ∧
        ∃ c ∈ K₀, ∃ side, (r, e) ∈ D₁.graph.legs c side := by
    intro top a ha
    obtain ⟨a1, a2, hy⟩ := RibbonDiagramB.boundary_point_shape ha
    set L : Set (ℝ × ℝ × ℝ) := ⋃ r : (R₀ᶜ : Set _), D₁.strand r.1 '' Icc 0 1
    have hLc : IsClosed L := isClosed_iUnion_of_finite fun r =>
      (isCompact_Icc.image (D₁.strand_contDiff r.1).continuous).isClosed
    set T : Set ℝ := if top then Ioo 1 (1 + δ) else Ioo (-δ) 0 with hT
    have hline : ∀ t ∈ T, boxMap o ε (1 / 2, a.1.2, t) ∈ L := by
      intro t ht
      have ht' : t ∈ Ioo (-1 : ℝ) 2 ∧ t ∉ Icc (0 : ℝ) 1 := by
        cases top <;> simp only [hT, Bool.false_eq_true, if_false, if_true] at ht <;>
          refine ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, fun ht0 => ?_⟩ <;>
          linarith [ht.1, ht.2, ht0.1, ht0.2]
      have hzΓ : ((1 / 2, a.1.2, t), (1 * outward a.2.2.2) • ((0, 0, 1) : ℝ × ℝ × ℝ),
          (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (0 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ), a.2.2.1) ∈
          Γ.1 := by
        cases top <;> simp only [hT, Bool.false_eq_true, if_false, if_true] at ht
        · exact ((hΓ.bottom _).2 ⟨a, ha, t, ⟨ht'.1.1, by linarith [ht.2]⟩, 1, one_pos, 1,
            one_pos, 0, by simp⟩).1
        · exact ((hΓ.top _).2 ⟨a, ha, t, ⟨by linarith [ht.1], ht'.1.2⟩, 1, one_pos, 1,
            one_pos, 0, by simp⟩).1
      obtain ⟨z, hin, hz1⟩ : ∃ z ∈ (innerFigure D.figure).1,
          z.1 = boxMap o ε (1 / 2, a.1.2, t) := by
        rw [hfig]
        exact ⟨_, Or.inr (mem_image_of_mem _ hzΓ), rfl⟩
      have hz₁ : z ∈ D₁.figure.1 := by
        rw [hfig₁]
        refine ⟨hin.1, fun top' b _ => ?_⟩
        rw [hz1]
        rintro ⟨t', ht'', e⟩
        simp only [boxMap_cutOrigin] at e
        have e' := boxMap_injective hε0 e
        simp only [Prod.mk.injEq] at e'
        refine ht'.2 ⟨?_, ?_⟩ <;> rw [← e'.2.2] <;> cases top' <;> simp [hτ] <;>
          nlinarith [ht''.1, ht''.2]
      obtain ⟨r, s, hs, _, _, _, _, _, hz⟩ := hz₁
      rw [hz] at hz1
      refine mem_iUnion.2 ⟨⟨r, fun hr => ?_⟩, s, hs, hz1⟩
      obtain ⟨p, hp, hpe⟩ := hcut.mem_closedCube hε0 hr hs
      obtain rfl := boxMap_injective hε0 (hpe.trans hz1)
      exact ht'.2 hp.2
    have hmem : boxMap o ε (facePoint top a) ∈ L := by
      have hc : Continuous fun t : ℝ => boxMap o ε (1 / 2, a.1.2, t) :=
        contDiff_boxMap.continuous.comp (by fun_prop)
      refine hLc.closure_subset_iff.2 (image_subset_iff.2 hline)
        (image_closure_subset_closure_image hc ⟨level top, ?_, rfl⟩)
      cases top <;> simp only [hT, level, Bool.false_eq_true, if_false, if_true] <;>
        rw [closure_Ioo (by linarith)] <;> constructor <;> linarith
    obtain ⟨⟨r, hr⟩, s, hs, hrs⟩ := mem_iUnion.1 hmem
    obtain ⟨top', a', -, -, e, rfl, hleg⟩ := hface r s hs _ (hfmem top a ha) hrs
    exact ⟨r, e, hr, hrs, hleg⟩
  have hopen : ∀ r ∈ R₀, ∀ s ∈ Icc (0 : ℝ) 1, D₁.strand r s ∈ boxMap o ε '' openCube := by
    intro r hr s hs
    obtain ⟨p, hp, hpe⟩ := hcut.mem_closedCube hε0 hr hs
    by_contra hno
    obtain ⟨top, a, ha, rfl, -⟩ := hface r s hs p
      ⟨hp, fun ho => hno (hpe ▸ mem_image_of_mem _ ho)⟩ hpe.symm
    obtain ⟨r', e', hr', hb, -⟩ := hcov top a ha
    obtain ⟨rfl, -⟩ := D₁.strand_injective r r' s _ hs (level_mem_Icc e')
      (hpe.symm.trans hb.symm)
    exact hr' hr
  have hrib : ∀ c ∈ K₀, ∀ side, ∀ b ∈ D₁.graph.legs c side, b.1 ∉ R₀ →
      ∃ top, ∃ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
        D₁.strand b.1 (level b.2) = boxMap o ε (facePoint top a) := by
    intro c hc side b hb hr
    obtain ⟨xs, -, hxs, hall⟩ := D₁.legs_attached c side
    obtain ⟨i, hi⟩ := List.get_of_mem hb
    have hi' : i.1 < xs.length := hall.length_eq ▸ i.2
    have hb' := (hall.get i.2 hi').1
    rw [show (D₁.graph.legs c side).get ⟨i.1, i.2⟩ = b from hi] at hb'
    have hq : (xs.get ⟨i.1, hi'⟩, level side) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc side⟩
    rcases hcoupon c with ⟨-, hcl⟩ | ⟨-, hcn⟩
    · obtain ⟨p, hp, hpe⟩ := hcl _ hq
      rw [← hb'] at hpe
      obtain ⟨top, a, ha, rfl, -⟩ := hface b.1 _ (level_mem_Icc b.2) p
        ⟨hp, fun ho => hr ⟨_, level_mem_Icc b.2, hpe ▸ mem_image_of_mem _ ho⟩⟩ hpe.symm
      exact ⟨top, a, ha, hpe.symm⟩
    · exact absurd hc hcn
  have hnotfree : ∀ r e, D₁.strand r (level e) ∈ boxMap o ε '' closedCube →
      ¬D₁.graph.IsFree (r, e) := by
    rintro r e ⟨p, hp, hpe⟩ hfree
    obtain ⟨top, a, ha, -, -, hv, -⟩ := D₁.free_end (r, e) hfree
    have hcb := hcube p (columnSlab_subset_column (hcol hp))
    rw [hpe, hv] at hcb
    cases top <;> simp [openCube, level] at hcb
  -- the outer bases at the faces
  let S : Set (Fin D₁.graph.ribbons × Bool) :=
    {b | b.1 ∉ R₀ ∧ D₁.graph.annular b.1 = false ∧ ∃ top,
      ∃ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
        D₁.strand b.1 (level b.2) = boxMap o ε (facePoint top a)}
  have hchoice : ∀ b, ∃ (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool), b ∈ S →
      a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts ∧
        D₁.strand b.1 (level b.2) = boxMap o ε (facePoint top a) := fun b => by
    by_cases hb : b ∈ S
    · obtain ⟨top, a, ha, he⟩ := hb.2.2
      exact ⟨top, a, fun _ => ⟨ha, he⟩⟩
    · exact ⟨false, ((0, 0), (0, 0), D₁.colouring.ribbon b.1, false), fun h => absurd h hb⟩
  choose top a ha using hchoice
  have hnear : ∀ b ∈ S, ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0,
      (boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).1 = 1 / 2 ∧
      (boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).2.1 = (a b).1.2 ∧
      (t < 0 → 0 < outward (top b) *
        ((boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).2.2 - level (top b))) ∧
      D₁.colouring.ribbon b.1 = (a b).2.2.1 ∧
      (∃ x > (0 : ℝ), outward (D₁.graph.dir b.1) • deriv (D₁.strand b.1) (fromEnd b.2 t) =
        (0, 0, x * outward (a b).2.2.2)) ∧
      ∃ β > (0 : ℝ), ∃ κ : ℝ, D₁.framing b.1 (fromEnd b.2 t) =
        β • (ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) + κ • deriv (D₁.strand b.1) (fromEnd b.2 t) := by
    intro b hb
    obtain ⟨ha', hpt⟩ := ha b hb
    have hc : Continuous fun t => boxInv o ε (D₁.strand b.1 (fromEnd b.2 t)) :=
      (boxInv_eq_boxMap o ε ▸ contDiff_boxMap.continuous : Continuous (boxInv o ε)).comp
        ((D₁.strand_contDiff b.1).continuous.comp (continuous_fromEnd b.2))
    have htend : Tendsto (fun t => boxInv o ε (D₁.strand b.1 (fromEnd b.2 t)))
        (𝓝[Iic (0 : ℝ)] 0) (𝓝 (facePoint (top b) (a b))) := by
      refine (hc.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
      rw [fromEnd_zero, hpt, boxInv_boxMap hε0]
    have hz : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (facePoint (top b) (a b)),
        p.2.2 ∈ Ioo (level (top b) - 1 / 2) (level (top b) + 1 / 2) :=
      continuous_snd.snd.continuousAt.eventually_mem
        (Ioo_mem_nhds (by simp [facePoint]) (by simp [facePoint]))
    filter_upwards [htend.eventually (hΓ.line_of_near_face hε hcube hfig hrest hsub ha'),
      htend.eventually hz, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))] with t ht htz ht0 ht1
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht b.1 _ (fromEnd_mem ⟨le_of_lt ht1, ht0⟩)
      (boxMap_boxInv hε0 _).symm
    refine ⟨h1, h2, fun htneg => ?_, h3, h4, h5⟩
    have hs : fromEnd b.2 t ∈ Icc (0 : ℝ) 1 := fromEnd_mem ⟨le_of_lt ht1, ht0⟩
    have hout : (boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).2.2 ∉ Icc (0 : ℝ) 1 := fun hz => by
      obtain ⟨e, he, -⟩ := hcut.notMem_closedCube hε0 hb.1 hs ⟨_, ⟨⟨by rw [h1]; norm_num,
        by rw [h2]; exact Ioo_subset_Icc_self (RibbonDiagramB.boundary_point_shape ha').2.2⟩, hz⟩,
        boxMap_boxInv hε0 _⟩
      have h01 : -1 < t := ht1
      cases hb2 : b.2 <;> cases e <;> simp [fromEnd, level, outward, hb2] at he <;> linarith
    rw [mem_Icc, not_and_or, not_le, not_le] at hout
    rcases hout with hout | hout <;> cases htop : top b <;>
      simp [htop, level, outward] at htz ⊢ <;> linarith [htz.1, htz.2]
  obtain ⟨R, Q₁, Q, hQfig, hQ⟩ := D₁.exists_enters (o := o) hε S top (fun b => (a b).1)
    (fun b hb => ⟨hb.2.1, hnotfree b.1 b.2 ((ha b hb).2 ▸
      mem_image_of_mem _ (hfmem _ _ (ha b hb).1).1)⟩)
    fun b hb => by
      obtain ⟨a1, -, -⟩ := RibbonDiagramB.boundary_point_shape (ha b hb).1
      refine ⟨by rw [(ha b hb).2, facePoint, a1], (hnear b hb).mono fun t ht => ?_⟩
      exact ⟨ht.1.trans a1.symm, ht.2.1, ht.2.2.1, ht.2.2.2.2.2⟩
  set D₂ := Q.diagram
  have hcomp : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      D₂.strand r s = D₁.strand r s' ∧ ∀ e, s' = level e → s = level e := fun r s hs => by
    have hs₁ := (Q.bijOn r).mapsTo hs
    refine ⟨Q₁.φ r (Q.φ r s), (Q₁.bijOn r).mapsTo hs₁, ?_, fun e he => ?_⟩
    · show Q.strand r s = _
      rw [Q.strand_eq r s hs]
      show Q₁.strand r _ = _
      rw [Q₁.strand_eq r _ hs₁]
      rfl
    · exact Q.eq_level_of_φ_eq hs (Q₁.eq_level_of_φ_eq hs₁ he)
  -- the chosen bases
  have henter : ∀ b ∈ S, D₂.EntersBox o ε b (top b) (a b) := by
    intro b hb
    obtain ⟨ha', hpt⟩ := ha b hb
    obtain ⟨-, a2, -⟩ := RibbonDiagramB.boundary_point_shape ha'
    have hev := hnear b hb
    obtain ⟨-, -, -, hcolour, ⟨x, hx, hd⟩, -⟩ := hev.self_of_nhdsWithin self_mem_Iic
    rw [fromEnd_zero] at hd
    refine hQ b hb (a b) rfl a2 hcolour.symm (eq_upward_of_side (o := o) D₁ hε hx hd ?_)
    rw [hpt, boxInv_boxMap hε0]
    filter_upwards [hev.filter_mono (nhdsWithin_mono 0 Iio_subset_Iic_self),
      self_mem_nhdsWithin] with t ht ht0
    exact (ht.2.2.1 ht0).le
  have hlegS : ∀ b : Fin D₁.graph.ribbons × Bool, b.1 ∉ R₀ →
      (∃ c ∈ K₀, ∃ side, b ∈ D₁.graph.legs c side) → b ∈ S := by
    rintro b hr ⟨c, hc, side, hb⟩
    refine ⟨hr, ?_, hrib c hc side b hb hr⟩
    by_contra hann
    exact D₁.graph.annular_not_leg b.1 b.2 c side (by simpa using hann) hb
  obtain ⟨F', hF', hFs⟩ := F.exists_isStraight
  let W : Replace.Data D₂ F' :=
    { o := o
      ε := ε
      R₀ := R₀
      K₀ := K₀
      ε_pos := hε
      straight := hFs
      mem_openCube := fun p hp => hcube p (columnSlab_subset_column (hcol hp))
      legs_kept := fun c hc side b hb hr => by
        obtain ⟨xs, -, hxs, hall⟩ := D₁.legs_attached c side
        obtain ⟨i, hi⟩ := List.get_of_mem hb
        have hi' : i.1 < xs.length := hall.length_eq ▸ i.2
        have hb' := (hall.get i.2 hi').1
        rw [show (D₁.graph.legs c side).get ⟨i.1, i.2⟩ = b from hi] at hb'
        refine hc ⟨(xs.get ⟨i.1, hi'⟩, level side),
          ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc side⟩, ?_⟩
        rw [← hb']
        exact hopen b.1 hr _ (level_mem_Icc b.2)
      not_free := fun r hr e => hnotfree r e (hcut.mem_closedCube hε0 hr (level_mem_Icc e))
      enters := fun b hr hb => by
        have hS := hlegS b hr hb
        exact ⟨top b, a b, mem_face_pts.2 (ha b hS).1, henter b hS⟩
      covered := fun t b hb => by
        obtain ⟨r, e, hr, hre, hleg⟩ := hcov t b (mem_face_pts.1 hb)
        have hS : (r, e) ∈ S := hlegS (r, e) hr hleg
        refine ⟨(r, e), hr, hleg, ?_⟩
        obtain ⟨ha', hpt⟩ := ha (r, e) hS
        have heq := boxMap_injective hε0 (hpt.symm.trans hre)
        simp only [facePoint, Prod.mk.injEq, true_and] at heq
        obtain ⟨h1, h2⟩ := heq
        have ht : top (r, e) = t := level_injective h2
        have hba : a (r, e) = b := by
          have hb' := mem_face_pts.1 hb
          rw [ht] at ha'
          exact (RibbonDiagramB.boundary (faceRow X Y t)).position_injective _ ha' _ hb'
            (Prod.ext ((RibbonDiagramB.boundary_point_shape ha').1.trans
              (RibbonDiagramB.boundary_point_shape hb').1.symm) h1)
        exact ht ▸ hba ▸ henter _ hS
      strand_meets := fun r hr s hs p hp he => by
        obtain ⟨s', hs', hss, hlev⟩ := hcomp r s hs
        rw [hss] at he
        obtain ⟨-, -, -, -, e, hse, hleg⟩ := hface r s' hs' p
          ⟨hp, fun ho => hr ⟨s', hs', he ▸ mem_image_of_mem _ ho⟩⟩ he
        exact ⟨e, hlev e hse, hleg⟩
      plaque_misses := fun c hc q hq p hp he => by
        rcases hcoupon c with ⟨hcK, -⟩ | ⟨hmem, -⟩
        · exact hc hcK
        · exact hrest' _ hmem ⟨q, hq⟩ ⟨p, columnSlab_subset_column (hcol hp), he.symm⟩ }
  obtain ⟨D', hD'⟩ := Diagram.exists_replace W
  have hF'₁ : ∀ z ∈ F.figure.1, z.1 ∈ closedCube := by
    rintro _ ⟨r, s, hs, _, _, _, _, _, rfl⟩
    exact F.strand_mem_closedCube r hs
  have hF'₂ : ∀ w ∈ F.figure.2, ∀ q, w.1 q ∈ openCube := by
    rintro _ ⟨c, rfl⟩ q
    exact F.plaque_mem_openCube c q q.2
  have hpart : (D₂.partFigure R₀ᶜ K₀ᶜ).1 = {z ∈ D₁.figure.1 | z.1 ∉ boxMap o ε '' openCube} := by
    ext z
    rw [← hQfig]
    constructor
    · rintro ⟨r, hr, s, hs, w⟩
      refine ⟨⟨r, s, hs, w⟩, fun hm => ?_⟩
      obtain ⟨_, _, _, _, _, rfl⟩ := w
      obtain ⟨s', hs', hss, -⟩ := hcomp r s hs
      exact hr ⟨s', hs', hss ▸ hm⟩
    · rintro ⟨⟨r, s, hs, x, hx, y, hy, c, rfl⟩, hm⟩
      refine ⟨r, fun hr => hm ?_, s, hs, x, hx, y, hy, c, rfl⟩
      obtain ⟨s', hs', hss, -⟩ := hcomp r s hs
      exact hss ▸ hopen r hr s' hs'
  have hpart₂ : (D₂.partFigure R₀ᶜ K₀ᶜ).2 = rest.2 := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases hcoupon c with ⟨hcK, -⟩ | ⟨hmem, -⟩
      exacts [absurd hcK hc, hmem]
    · intro hw
      obtain ⟨c, rfl⟩ : w ∈ D₁.figure.2 := by
        rw [hfig₂]
        exact Or.inl (show w ∈ (innerFigure D.figure).2 from hfig ▸ Or.inl hw)
      refine ⟨c, fun ⟨q, hq, p, hp, e⟩ => hrest' _ hw ⟨q, hq⟩ ⟨p,
        columnSlab_subset_column (hcol (Replace.openCube_subset_closedCube hp)), e⟩, rfl⟩
  have h1 : D'.figure.1 = {z ∈ D₁.figure.1 | z.1 ∉ boxMap o ε '' openCube} ∪
      (F.figure.map (boxMap o ε)).1 := by
    rw [hD', ← hF', ← hpart]
    rfl
  have h2 : D'.figure.2 = rest.2 ∪ (F.figure.map (boxMap o ε)).2 := by
    rw [hD', ← hF', ← hpart₂]
    rfl
  refine ⟨D', CobordismGraph.support_inter_subset D' (fun z hz hzc => ?_) (fun w hw q => ?_), ?_⟩
  · rw [h1] at hz
    rcases hz with hz | ⟨z', hz', rfl⟩
    · exact hD ⟨D.fst_mem_support_of_mem_figure (hsub hz.1), hzc⟩
    · exact hN _ (columnSlab_subset_column (hcol (hF'₁ z' hz')))
  · rw [h2] at hw
    rcases hw with hw | ⟨w', hw', rfl⟩
    · obtain ⟨c, rfl⟩ : w ∈ (innerFigure D.figure).2 := hfig ▸ Or.inl hw
      exact hD ⟨D.plaque_mem_support c q.2, D.plaque_mem_openCube c q q.2⟩
    · exact hN _ (columnSlab_subset_column
        (hcol (Replace.openCube_subset_closedCube (hF'₂ w' hw' q))))
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · show z ∈ D'.figure.1 ∧ z.1 ∈ openCube ↔
      z ∈ rest.1 ∪ ((diagramColumnFigure F).map (boxMap o ε)).1
    rw [h1]
    constructor
    · rintro ⟨⟨hz, hno⟩ | ⟨z', hz', rfl⟩, hzc⟩
      · have hin : z ∈ (innerFigure D.figure).1 := ⟨hsub hz, hzc⟩
        rw [hfig] at hin
        rcases hin with hin | ⟨z', hz', rfl⟩
        · exact Or.inl hin
        obtain ⟨hsq', hslab⟩ := hΓ.mem_slab hz'
        refine Or.inr ⟨z', ⟨?_, hslab⟩, rfl⟩
        have ht : z'.1.2.2 ≤ 0 ∨ 1 ≤ z'.1.2.2 := by
          by_contra hc
          push Not at hc
          exact hno (mem_image_of_mem _ ⟨hsq', hc.1, hc.2⟩)
        rcases ht with ht | ht
        · obtain ⟨b, hb, u, hu, rest'⟩ := (hΓ.bottom z').1 ⟨hz', by linarith⟩
          refine .inl (.inl (mem_shift_cylinder.2 ⟨b, hb, u, ⟨hu.1.le, ?_⟩, rest'⟩))
          obtain ⟨x, hx, y, hy, k, rfl⟩ := rest'
          simpa using ht
        · obtain ⟨b, hb, u, hu, rest'⟩ := (hΓ.top z').1 ⟨hz', by linarith⟩
          refine .inr (mem_shift_cylinder.2 ⟨b, hb, u, ⟨?_, by linarith [hu.2]⟩, rest'⟩)
          obtain ⟨x, hx, y, hy, k, rfl⟩ := rest'
          exact ht
      · exact Or.inr ⟨z', ⟨.inl (.inr hz'), hcol (hF'₁ z' hz')⟩, rfl⟩
    · have hout : ∀ {p : ℝ × ℝ × ℝ}, p.2.2 ∉ Ioo (0 : ℝ) 1 →
          boxMap o ε p ∉ boxMap o ε '' openCube := fun {p} hp ⟨p', hp', e⟩ =>
        hp (boxMap_injective hε0 e ▸ hp'.2)
      have hseg : ∀ {p : ℝ × ℝ × ℝ}, p.2.2 ∉ Ioo (0 : ℝ) 1 →
          ∀ (top : Bool) (b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool),
          boxMap o ε p ∉ cutSegment (cutOrigin o ε h (τ top) b) (ε * h) := by
        rintro p hp t b ⟨u, hu, e⟩
        simp only [boxMap_cutOrigin] at e
        obtain rfl := boxMap_injective hε0 e
        refine hp ?_
        cases t <;> simp [hτ] <;> constructor <;> nlinarith [hu.1, hu.2]
      have hlines : ∀ z' ∈ Γ.1, z'.1.2.2 ∉ Ioo (0 : ℝ) 1 →
          (fun z => (boxMap o ε z.1, fderiv ℝ (boxMap o ε) z.1 z.2.1,
            fderiv ℝ (boxMap o ε) z.1 z.2.2.1, z.2.2.2)) z' ∈
            {z ∈ D₁.figure.1 | z.1 ∉ boxMap o ε '' openCube} := by
        intro z' hz' ht
        have hin : _ ∈ (innerFigure D.figure).1 :=
          hfig.symm ▸ (show _ ∈ (rest ⊔ Γ.map (boxMap o ε)).1 from Or.inr ⟨z', hz', rfl⟩)
        refine ⟨?_, hout ht⟩
        rw [hfig₁]
        exact ⟨hin.1, fun t b _ => hseg ht t b⟩
      rintro (hz | ⟨z', ⟨(hz' | hz') | hz', hslab⟩, rfl⟩)
      · have hin : z ∈ (innerFigure D.figure).1 := hfig ▸ Or.inl hz
        refine ⟨Or.inl ⟨?_, fun ⟨p, hp, e⟩ => hrest z hz
          ⟨p, hcol (Replace.openCube_subset_closedCube hp), e⟩⟩, hin.2⟩
        rw [hfig₁]
        refine ⟨hin.1, fun t b hb => ?_⟩
        rintro ⟨u, hu, e⟩
        simp only [boxMap_cutOrigin] at e
        refine hrest z hz ⟨_, hcol ⟨⟨?_, ?_⟩, ?_⟩, e⟩
        · constructor <;> linarith
        · have hy := (RibbonDiagramB.boundary_point_shape hb).2.2
          constructor <;> linarith [hy.1, hy.2]
        · cases t <;> simp [hτ] <;> constructor <;> nlinarith [hu.1, hu.2]
      · refine ⟨Or.inl ?_, hcube _ (columnSlab_subset_column hslab)⟩
        obtain ⟨b, hb, u, hu, x, hx, y, hy, k, rfl⟩ := mem_shift_cylinder.1 hz'
        have hu' : u ≤ 0 := by linarith [hu.2]
        refine hlines _ ((hΓ.bottom _).2 ⟨b, hb, u, ⟨hslab.2.1, by linarith⟩, x, hx, y, hy, k,
          rfl⟩).1 fun ht => ?_
        simp at ht
        linarith [ht.1]
      · exact ⟨Or.inr ⟨z', hz', rfl⟩, hcube _ (columnSlab_subset_column hslab)⟩
      · refine ⟨Or.inl ?_, hcube _ (columnSlab_subset_column hslab)⟩
        obtain ⟨b, hb, u, hu, x, hx, y, hy, k, rfl⟩ := mem_shift_cylinder.1 hz'
        refine hlines _ ((hΓ.top _).2 ⟨b, hb, u, ⟨by linarith [hu.1], hslab.2.2⟩, x, hx, y, hy, k,
          rfl⟩).1 fun ht => ?_
        simp at ht
        linarith [ht.2, hu.1]
  · show D'.figure.2 = _
    rw [h2]
    rfl

end SkeinStructure.GraphBasis

end
