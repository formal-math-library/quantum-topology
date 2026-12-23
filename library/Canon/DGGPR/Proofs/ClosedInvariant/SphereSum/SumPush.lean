/-
The pieces of a separating cut pushed into the collar.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PushedFigure
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumBox
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFigureCut

/-!
# The pieces of a separating cut pushed into the collar

Changes of radius push the coupons of the two balls of a separating cut onto the squares of the
box round the first ball at the depths nine to seven tenths and, through the turn, sixteen to
fourteen fifths, and keep the legs on their rays.

## Main results

* `DGGPR.SphereSum.exists_sumPush`: the pushes exist, for all coupons at once.
* `DGGPR.SphereSum.IsSumFigureCut.strands_push₁`, `strands_push₂`: the legs that are left.
* `DGGPR.SphereSum.IsSumFigureCut.coupons_push₁`, `coupons_push₂`: the coupons in the box.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Function Filter RibbonGraphB DGGPR.Spanning
open Canon.Skein (flatCoupon)
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem exists_ballPush {N : BordismB.ClosedOrientedManifold 3} {φ : E3 → N.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hb : b < 7 / 2) :
    ∃ D : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, N.orientation.Preserves N.orientation D ∧
      (∀ y ∉ φ '' closedBall 0 (7 / 2), D =ᶠ[𝓝 y] id) ∧ IsBallPush φ D a b := by
  have hc : 0 < coneRadius (1 / 8) := coneRadius_pos ⟨by norm_num, by norm_num⟩
  have hcc : coneRadius (1 / 8) < coneRadius (1 / 4) :=
    strictMonoOn_coneRadius ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hc1 := coneRadius_quarter_lt_one
  obtain ⟨f, hf, hf', hfix, hv⟩ := exists_radiusProfile (a' := a) (b' := b) (r := 7 / 2)
    (show coneRadius (1 / 8) / 2 < coneRadius (1 / 8) by linarith) hcc (by linarith) (by linarith)
    hab hb
  obtain ⟨D, hD, hrest, hgerm⟩ := exists_radialPush_single (Y := N.toOther) hφ hi
    (show 0 < coneRadius (1 / 8) / 2 by linarith) hf hf' hfix
  refine ⟨D, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hD, hrest,
    f, hf, hf', ?_, ?_, hfix 4 fun h' => by linarith [h'.2], fun v _ => hgerm v⟩
  · rw [hv _ (left_mem_Icc.2 hcc.le)]; ring
  · rw [hv _ (right_mem_Icc.2 hcc.le), div_mul_cancel₀ _ (sub_pos.2 hcc).ne']; ring

/-- **The pushes exist**, independently of the coupons. -/
theorem exists_sumPush {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier}
    {φ₂ : E3 → N₂.carrier} {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
    (cut : IsJoinedSum M.toOther N₁.toOther N₂.toOther φ₁ φ₂ e₁ e₂)
    (hφ₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₁) (hφ₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₂) :
    (∃ D : N₁.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₁.carrier, N₁.orientation.Preserves N₁.orientation D ∧
      (∀ y ∉ φ₁ '' closedBall 0 (7 / 2), D =ᶠ[𝓝 y] id) ∧
      IsBallPush φ₁ D (77 / 50) (99 / 50)) ∧
    ∃ D : N₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₂.carrier, N₂.orientation.Preserves N₂.orientation D ∧
      (∀ y ∉ φ₂ '' closedBall 0 (7 / 2), D =ᶠ[𝓝 y] id) ∧
      IsBallPush φ₂ D (25 / 22) (100 / 77) :=
  ⟨exists_ballPush hφ₁ cut.injective₁ (by norm_num) (by norm_num) (by norm_num),
    exists_ballPush hφ₂ cut.injective₂ (by norm_num) (by norm_num) (by norm_num)⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {hrow : row ≠ []}

/-- The strands of one side. -/
private theorem strands_side {N : BordismB.ClosedOrientedManifold 3} {φ : E3 → N.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) {g : (ℝ × ℝ × ℝ) →L[ℝ] E3}
    (hg : ∀ x, ‖g (x, -1, 0)‖ = √(1 + x ^ 2)) (hperp : ∀ x, ⟪g (x, -1, 0), g (0, 0, 1)⟫ = 0)
    {out : Bool}
    {ψ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C)}
    {T : InManifold C N.orientation} {D : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier} {a b : ℝ}
    (hrest : ∀ y ∉ φ '' closedBall 0 (7 / 2), D =ᶠ[𝓝 y] id) (hD : IsBallPush φ D a b)
    (hb : 1 ≤ b) (hb4 : b ≤ 4) (hDo : N.orientation.Preserves N.orientation D)
    (hS : {z ∈ T.strands | z.1 ∈ φ '' closedBall 0 4} =
      (Figure.image (𝓡 3) (φ ∘ g) (legFigure row hrow out ψ)).1) :
    (T.mapDiffeomorph D hDo).strands = {z ∈ T.strands | z.1 ∉ φ '' ball 0 b} := by
  have hpush := hD.pushStrand_image_legs hg hperp hφ hi (D.mdifferentiable (by simp))
    (by linarith [coneRadius_quarter_lt_one]) row hrow out ψ hS
  have hstay : ∀ z : Σ x : N.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C,
      z.1 ∉ φ '' closedBall 0 4 → pushStrand D z = z := fun z hz =>
    pushStrand_of_eventuallyEq (hrest _ fun hm => hz
      (image_mono (closedBall_subset_closedBall (by norm_num)) hm))
  show pushStrand D '' T.strands = _
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hy₁ : y.1 ∈ φ '' closedBall 0 4
    · obtain ⟨hz, -, hzb⟩ := hpush.le (mem_image_of_mem _ ⟨hy, hy₁⟩)
      exact ⟨hz, hzb⟩
    · rw [hstay y hy₁]
      exact ⟨hy, fun hb' => hy₁ (image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hb4)) hb')⟩
  · rintro ⟨hz, hzb⟩
    by_cases hz₁ : z.1 ∈ φ '' closedBall 0 4
    · exact image_mono (fun _ h => h.1) (hpush.ge ⟨hz, hz₁, hzb⟩)
    · exact ⟨z, hz, hstay z hz₁⟩

/-- The coupons of one side. -/
private theorem coupons_side {N : BordismB.ClosedOrientedManifold 3} {φ : E3 → N.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) {T : InManifold C N.orientation}
    {D : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier}
    (hrest : ∀ y ∉ φ '' closedBall 0 (7 / 2), D =ᶠ[𝓝 y] id)
    (hcol : ∀ w ∈ T.coupons, ∀ q, w.1 q ∉ φ '' (closedBall 0 4 \ ball 0 1))
    (hDo : N.orientation.Preserves N.orientation D) {ψ : ℝ × ℝ × ℝ → N.carrier} {F : Figure C}
    {s : unitSquare → ℝ × ℝ × ℝ} {tgt : unitSquare → N.carrier} {c : Arrow C}
    (hball : {w ∈ T.coupons | ∀ q, w.1 q ∈ φ '' closedBall 0 4} = (Figure.image (𝓡 3) ψ F).2)
    (hF : F.2 = {(s, c)}) (htgt : IsSameCoupon tgt (⇑D ∘ (ψ ∘ s))) :
    (T.mapDiffeomorph D hDo).coupons =
      {w ∈ T.coupons | ∀ q, w.1 q ∉ φ '' closedBall 0 4} ∪
      {w | w.2 = c ∧ IsSameCoupon tgt w.1} := by
  have hfix : ∀ w : (unitSquare → N.carrier) × Arrow C,
      (∀ q, w.1 q ∉ φ '' closedBall 0 4) → (⇑D ∘ w.1, w.2) = w := fun w hw =>
    Prod.ext (funext fun q => (hrest _ fun hm => hw q
      (image_mono (closedBall_subset_closedBall (by norm_num)) hm)).self_of_nhds) rfl
  show (fun w => (D ∘ w.1, w.2)) '' T.coupons = _
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases range_subset_ball_or_disjoint hφ hy (hcol y hy) with h1 | h1
    · obtain ⟨w₀, hw₀, hc, hs⟩ := hball.subset ⟨hy, fun q => image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
        (h1 (mem_range_self q))⟩
      rw [hF, mem_singleton_iff] at hw₀
      subst hw₀
      exact .inr ⟨hc, htgt.trans (hs.comp_left D)⟩
    · show (⇑D ∘ y.1, y.2) ∈ _
      have hout : ∀ q, y.1 q ∉ φ '' closedBall 0 4 := fun q =>
        disjoint_left.1 h1 (mem_range_self q)
      rw [hfix y hout]
      exact .inl ⟨hy, hout⟩
  · rintro (⟨hw, hout⟩ | ⟨hc, hs⟩)
    · exact ⟨w, hw, hfix w hout⟩
    · have hback := (htgt.symm.trans hs).comp_left D.symm
      rw [← comp_assoc, show ⇑D.symm ∘ ⇑D = id from funext D.symm_apply_apply, id_comp] at hback
      exact ⟨(⇑D.symm ∘ w.1, w.2), (hball.superset (show (⇑D.symm ∘ w.1, w.2) ∈ _ from
        ⟨(s, c), hF ▸ mem_singleton _, hc, hback⟩)).1,
        Prod.ext (funext fun q => D.apply_symm_apply _) rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The square of the box at the depths from `y₀` to `y₀ + h`. -/
private theorem sumBox_square {w k : ℝ → ℝ} (hw : IsPlaceProfile row.length w)
    (hk : IsDepthProfile k) {y₀ h : ℝ} (hh : 0 ≤ h) (hy : y₀ + h ≤ -(1 / 2)) (q : unitSquare) :
    sumBox w k (flatCoupon !₂[-(1 / 2), y₀, 0] 1 h q) =
        (11 / 5 * -k (y₀ + h * q.1.2) / √(1 + w (-(1 / 2) + q.1.1) ^ 2)) •
          Skein.ofCoords3 (w (-(1 / 2) + q.1.1), -1, 0) ∧
      ‖sumBox w k (flatCoupon !₂[-(1 / 2), y₀, 0] 1 h q)‖ = 11 / 5 * -k (y₀ + h * q.1.2) := by
  have e : flatCoupon !₂[-(1 / 2), y₀, 0] 1 h q = !₂[-(1 / 2) + q.1.1, y₀ + h * q.1.2, 0] := by
    ext i; fin_cases i <;> simp [flatCoupon]
  have hx : |-(1 / 2) + q.1.1| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [q.2.1.1], by linarith [q.2.1.2]⟩
  have hy' : y₀ + h * q.1.2 ≤ -(1 / 2) := by nlinarith [q.2.2.2]
  rw [e, norm_sumBox_radial hw hk hx hy', sumBox_radial hw hk hx hy', Skein.ofCoords3_apply]
  exact ⟨rfl, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The parameters of the squares. -/
private theorem square_place_facts {w : ℝ → ℝ} (hw : IsPlaceProfile row.length w) :
    ContinuousOn (fun x => w (-(1 / 2) + x)) (Icc 0 1) ∧
      StrictMonoOn (fun x => w (-(1 / 2) + x)) (Icc 0 1) ∧
      w (-(1 / 2) + 0) = couponMargin row.length - 1 / 2 ∧
      w (-(1 / 2) + 1) = 1 / 2 - couponMargin row.length := by
  refine ⟨(hw.contDiff.continuous.comp (by fun_prop)).continuousOn,
    fun x _ y _ hxy => hw.strictMono (by linarith), ?_, ?_⟩
  · rw [add_zero, hw.left]
  · rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, hw.right]

variable {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier}
  {φ₂ : E3 → N₂.carrier} {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
  {TX : InManifold C M.orientation} {T₁ : InManifold C N₁.orientation}
  {T₂ : InManifold C N₂.orientation} {u : rowObj row ⟶ 𝟙_ C} {v : 𝟙_ C ⟶ rowObj row}
  {w k : ℝ → ℝ} {D₁ : N₁.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₁.carrier}
  {D₂ : N₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N₂.carrier}

/-- **The pushed strands of the first piece.** -/
theorem IsSumFigureCut.strands_push₁
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u) (cupFigure row hrow v))
    (hrest : ∀ y ∉ φ₁ '' closedBall 0 (7 / 2), D₁ =ᶠ[𝓝 y] id)
    (hD : IsBallPush φ₁ D₁ (77 / 50) (99 / 50))
    (hDo : N₁.orientation.Preserves N₁.orientation D₁) :
    (T₁.mapDiffeomorph D₁ hDo).strands = {z ∈ T₁.strands | z.1 ∉ φ₁ '' ball 0 (99 / 50)} :=
  strands_side (out := false) h.chart₁.1 h.cut.injective₁ (fun x => (norm_legPoint_ofCoords3 x).1)
    (fun x => (inner_legPoint_ofCoords3 x).1) hrest hD (by norm_num) (by norm_num) hDo
    (congrArg Prod.fst h.ball₁)

/-- **The pushed strands of the second piece.** -/
theorem IsSumFigureCut.strands_push₂
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u) (cupFigure row hrow v))
    (hrest : ∀ y ∉ φ₂ '' closedBall 0 (7 / 2), D₂ =ᶠ[𝓝 y] id)
    (hD : IsBallPush φ₂ D₂ (25 / 22) (100 / 77))
    (hDo : N₂.orientation.Preserves N₂.orientation D₂) :
    (T₂.mapDiffeomorph D₂ hDo).strands = {z ∈ T₂.strands | z.1 ∉ φ₂ '' ball 0 (100 / 77)} :=
  strands_side (out := true) h.chart₂.1 h.cut.injective₂ (fun x => (norm_legPoint_ofCoords3 x).2)
    (fun x => (inner_legPoint_ofCoords3 x).2) hrest hD (by norm_num) (by norm_num) hDo
    (congrArg Prod.fst h.ball₂)

/-- **The pushed coupons of the first piece**: those off the ball and the near square. -/
theorem IsSumFigureCut.coupons_push₁
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u) (cupFigure row hrow v))
    (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hrest : ∀ y ∉ φ₁ '' closedBall 0 (7 / 2), D₁ =ᶠ[𝓝 y] id)
    (hD : IsBallPush φ₁ D₁ (77 / 50) (99 / 50))
    (hDo : N₁.orientation.Preserves N₁.orientation D₁) :
    (T₁.mapDiffeomorph D₁ hDo).coupons =
      {z ∈ T₁.coupons | ∀ q, z.1 q ∉ φ₁ '' closedBall 0 4} ∪
      {z | z.2 = Arrow.mk u ∧ IsSameCoupon (fun q : unitSquare =>
        φ₁ (sumBox w k (flatCoupon !₂[-(1 / 2), -(9 / 10), 0] 1 (1 / 5) q))) z.1} := by
  obtain ⟨hc, hcm, hc0, hc1⟩ := square_place_facts hw
  have hsq := fun q => (sumBox_square (y₀ := -(9 / 10)) (h := 1 / 5) hw hk
    (by norm_num) (by norm_num) q).1
  simp only [hsq]
  refine coupons_side h.chart₁.1 hrest h.collar₁ hDo (congrArg Prod.snd h.ball₁)
    (capFigure_snd u) ?_
  exact hD.isSameCoupon_square (fun x => (norm_legPoint_ofCoords3 x).1) false
    (List.length_pos_iff.2 hrow) hc hcm hc0 hc1
    (r := fun y => 11 / 5 * -k (-(9 / 10) + 1 / 5 * y))
    (continuousOn_const.mul (hk.contDiff.continuous.comp (by fun_prop)).neg.continuousOn)
    (fun x _ y _ hxy => by
      have := hk.strictMono (show -(9 / 10) + 1 / 5 * x < -(9 / 10) + 1 / 5 * y by linarith)
      simp only [outward, Bool.false_eq_true, if_false]
      linarith)
    (by norm_num [hk.nearCoupon.1]) (by norm_num [hk.nearCoupon.2])

/-- **The pushed coupons of the second piece**: those off the ball and the far square, turned. -/
theorem IsSumFigureCut.coupons_push₂
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u) (cupFigure row hrow v))
    (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hrest : ∀ y ∉ φ₂ '' closedBall 0 (7 / 2), D₂ =ᶠ[𝓝 y] id)
    (hD : IsBallPush φ₂ D₂ (25 / 22) (100 / 77))
    (hDo : N₂.orientation.Preserves N₂.orientation D₂) :
    (T₂.mapDiffeomorph D₂ hDo).coupons =
      {z ∈ T₂.coupons | ∀ q, z.1 q ∉ φ₂ '' closedBall 0 4} ∪
      {z | z.2 = Arrow.mk v ∧ IsSameCoupon (fun q : unitSquare => φ₂ (Canon.sphereTurn
        (sumBox w k (flatCoupon !₂[-(1 / 2), -(16 / 5), 0] 1 (2 / 5) q)))) z.1} := by
  obtain ⟨hc, hcm, hc0, hc1⟩ := square_place_facts hw
  have hpos : ∀ y, y ∈ Icc (0 : ℝ) 1 → 0 < 11 / 5 * -k (-(16 / 5) + 2 / 5 * y) := fun y hy => by
    have := hk.middle ▸ hk.strictMono.monotone
      (show -(16 / 5) + 2 / 5 * y ≤ -(1 / 2) by linarith [hy.2])
    linarith
  have hsq : ∀ q : unitSquare, Canon.sphereTurn
      (sumBox w k (flatCoupon !₂[-(1 / 2), -(16 / 5), 0] 1 (2 / 5) q)) =
      (4 / (11 / 5 * -k (-(16 / 5) + 2 / 5 * q.1.2)) / √(1 + w (-(1 / 2) + q.1.1) ^ 2)) •
        turnedPointL (w (-(1 / 2) + q.1.1), -1, 0) := fun q => by
    obtain ⟨e, hn⟩ := sumBox_square (y₀ := -(16 / 5)) (h := 2 / 5) hw hk (by norm_num)
      (by norm_num) q
    rw [Canon.sphereTurn, hn, e, map_smul, smul_smul]
    have h0 := (hpos _ q.2.2).ne'
    congr 1
    · field_simp
    · simp [turnedPointL, Skein.ofCoords3_apply, Canon.ModifiedStrand.mirror_apply_o]
  simp only [hsq]
  refine coupons_side h.chart₂.1 hrest h.collar₂ hDo (congrArg Prod.snd h.ball₂)
    (cupFigure_snd v) ?_
  rw [turnedPoint_eq]
  exact hD.isSameCoupon_square (fun x => (norm_legPoint_ofCoords3 x).2) true
    (List.length_pos_iff.2 hrow) hc hcm hc0 hc1
    (r := fun y => 4 / (11 / 5 * -k (-(16 / 5) + 2 / 5 * y)))
    (continuousOn_const.div
      ((hk.contDiff.continuous.comp (by fun_prop)).neg.const_mul _).continuousOn
      fun y hy => (hpos y hy).ne')
    (fun x hx y hy hxy => by
      have := hk.strictMono (show -(16 / 5) + 2 / 5 * x < -(16 / 5) + 2 / 5 * y by linarith)
      simpa [outward] using div_lt_div_of_pos_left four_pos (hpos y hy) (show
        11 / 5 * -k (-(16 / 5) + 2 / 5 * y) < 11 / 5 * -k (-(16 / 5) + 2 / 5 * x) by linarith))
    (by norm_num [hk.farCoupon.1]) (by norm_num [hk.farCoupon.2])

end DGGPR.SphereSum

end
