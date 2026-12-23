/-
The coupons of a picture moved by the straightening.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Straightened
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StraightLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightCoupon

/-!
# Moved coupons

Where the straightening has made the screen affine and its time straight, the coupon of a
tetrahedron becomes an upright rectangle, tilted in depth.  So the moved figure is again that of a
diagram, of the same value.

## Main results

* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.box_eq`: the moved coupon.
* `FurtherProofs.Orbifold.LegPicture.IsStraightenable.exists_moved`: the moved diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open TangleB (spaceEquiv)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}

namespace LegPicture

/-- The square of a coupon, read upwards or downwards as the sign of its tetrahedron asks. -/
theorem square_mem {x : RegionIndex g} {c : Bool} {a : ℝ × ℝ} (ha : a ∈ unitSquare) :
    (a.1, if layerPositive x c then a.2 else 1 - a.2) ∈ unitSquare := by
  obtain ⟨h₁, h₂, h₃⟩ := ha
  refine ⟨h₁, ?_⟩
  split_ifs <;> constructor <;> linarith

variable {A B : Boundary C} {D : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ}
  {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}

/-- **A coupon over the turned coupon of a tetrahedron is that coupon.** -/
theorem plaque_eq (P : LegPicture D.figure T sl R N coupon) (x : RegionIndex g) (c : Bool)
    {d : Fin D.graph.coupons}
    (hd : range (unitSquare.domRestrict (D.plaque d)) = couponPlace x (P.time c) (P.twist x))
    {a : ℝ × ℝ} (ha : a ∈ unitSquare) :
    D.plaque d a = screenPoint x (P.time c) (layerScreen (regionAbove x)
      (P.twist x (DualModel.square (a.1, if layerPositive x c then a.2 else 1 - a.2)))) := by
  obtain ⟨_, ⟨d₀, rfl⟩, -, e₀⟩ := P.coupon_mem x c
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  obtain ⟨b, hb, eb⟩ : D.plaque d (0, 0) ∈ couponPlace x (P.time c) (P.twist x) :=
    hd ▸ mem_range_self (⟨(0, 0), h0⟩ : unitSquare)
  have e : D.plaque d₀ (b.1, if layerPositive x c then b.2 else 1 - b.2) = D.plaque d (0, 0) := by
    rw [← eb]
    refine (e₀ ⟨_, square_mem (x := x) (c := c) hb⟩).trans ?_
    simp only []
    cases layerPositive x c <;> simp
  obtain ⟨rfl, -⟩ := D.plaque_injective _ _ _ _ (square_mem hb) h0 e
  exact e₀ ⟨a, ha⟩

namespace IsStraightenable

variable {P : LegPicture D.figure T sl R N coupon} {m : ℝ} {Q : Set (ℝ × ℝ)}
  {G S M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ : ℝ → ℝ}
  (hP : IsStraightenable P m G Q)
  (H : IsStraightening g P.K P.room P.p P.q P.time Q G S M γ)
include hP H

omit hP H in
/-- The size of a coupon is positive. -/
theorem _root_.FurtherProofs.Orbifold.LegPicture.size_pos
    (P : LegPicture D.figure T sl R N coupon) (x : RegionIndex g) : 0 < P.lam x :=
  FurtherProofs.Orbifold.lam_pos (P.isTwist x).toIsCrossingTwist

omit H in
/-- **The coupon on the screen**, and how small it is. -/
theorem coupon_screen (x : RegionIndex g) (c : Bool) {a : ℝ × ℝ} (ha : a ∈ unitSquare) :
    layerScreen (regionAbove x)
        (P.twist x (DualModel.square (a.1, if layerPositive x c then a.2 else 1 - a.2))) =
      (0, |raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2) / raySlope x,
        P.lam x * (outward x.isLeft / 10) * (outward (layerPositive x c) * (a.2 - 1 / 2)) +
          outward x.isLeft * P.K *
            (|raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2) / raySlope x)) ∧
      |(|raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2))| ≤ P.room ∧
      |straightScale (g + 2) * (Model.slitDir.im / 20) *
        (|raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2) / raySlope x)| ≤ P.room ∧
      raySlope x ≠ 0 := by
  set i := x.isLeft
  set p := DualModel.square (a.1, if layerPositive x c then a.2 else 1 - a.2) with hp
  have hn : ‖spaceEquiv p‖ ≤ 17 / 40 := norm_spaceEquiv_square (square_mem ha)
  set z := layerScreen (regionAbove x) (P.twist x p) with hz
  set U := |raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2) with hU
  set V := P.lam x * (outward i / 10) * (outward (layerPositive x c) * (a.2 - 1 / 2)) with hV
  obtain ⟨hl, -⟩ := hP.fits x
  have hlam := P.size_pos x
  have hs : 0 < outward i * raySlope x := (raySlope_pos x).1
  have hne : raySlope x ≠ 0 := fun h => by simp [h] at hs
  have habs : |raySlope x| = outward i * raySlope x := by
    rw [← abs_of_pos hs, abs_mul, DualModel.abs_outward, one_mul]
  have hP1 : P.lam x * (outward i * (3 * Real.sqrt 2 / 5)) * (a.1 - 1 / 2) = U / raySlope x := by
    rw [hU, habs]
    field_simp
  have hzv : z = (0, U / raySlope x, V + outward i * P.K * (U / raySlope x)) := by
    rw [hz, layerScreen_of_coupon (P.isTwist x).toIsCrossingTwist hn, ← hP1, hV, hp]
    simp only [DualModel.square]
    refine Prod.ext (by simp) (Prod.ext (by ring) ?_)
    have o₁ : outward true = (1 : ℝ) := rfl
    have o₀ : outward false = (-1 : ℝ) := rfl
    cases layerPositive x c <;>
      simp only [o₁, o₀, Bool.false_eq_true, if_false, if_true] <;> ring
  have hk : |3 * Real.sqrt 2 / 5 * (a.1 - 1 / 2)| ≤ 1 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    obtain ⟨⟨a₁, a₂⟩, -⟩ := ha
    have := Real.sqrt_nonneg 2
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : |a.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (a.1 - 1 / 2)]
  have hUw : |U| ≤ P.room := by
    rw [hU, mul_assoc, abs_mul, abs_mul, abs_abs, abs_of_pos hlam]
    exact (mul_le_of_le_one_right (by positivity) hk).trans hl
  have hQw : |straightScale (g + 2) * (Model.slitDir.im / 20) * (U / raySlope x)| ≤ P.room := by
    refine le_trans ?_ (hP.fits x).2
    rw [abs_mul, ← hP1, mul_assoc (P.lam x), mul_assoc (outward i)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, abs_mul, DualModel.abs_outward, one_mul, abs_of_pos hlam]
    exact mul_le_of_le_one_right hlam.le hk
  exact ⟨hzv, hUw, hQw, hne⟩

/-- **The moved coupon is the upright rectangle.** -/
theorem box_eq (x : RegionIndex g) (c : Bool) {a : ℝ × ℝ} (ha : a ∈ unitSquare) :
    M (screenPoint x (P.time c) (layerScreen (regionAbove x)
      (P.twist x (DualModel.square (a.1, if layerPositive x c then a.2 else 1 - a.2))))) =
        straightBox x c (P.lam x) P.p P.q a := by
  set i := x.isLeft
  set p := DualModel.square (a.1, if layerPositive x c then a.2 else 1 - a.2) with hp
  have hn : ‖spaceEquiv p‖ ≤ 17 / 40 := norm_spaceEquiv_square (square_mem ha)
  have hcpn := ((hP.shape x).coupon p hn).self_of_nhds
  set z := layerScreen (regionAbove x) (P.twist x p) with hz
  set U := |raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2) with hU
  set V := P.lam x * (outward i / 10) * (outward (layerPositive x c) * (a.2 - 1 / 2)) with hV
  obtain ⟨hzv, hUw, hQw, hne⟩ := hP.coupon_screen x c ha
  rw [← hp, ← hz, ← hU, ← hV] at hzv
  rw [← hU] at hUw hQw
  -- the point of the screen and its image under the map near the centres
  set y := screenPoint x id z
  have hGy : G y = crossingCentre x + crossingLinear x z := hcpn
  have hsmall := hP.small x p hn
  rw [← hz] at hsmall
  have hW : |z.2.2| < 1 / 100 := ((norm_snd_le _).trans (norm_snd_le _)).trans_lt hsmall
  have hd := (norm_fst_le _).trans (H.germ_small y)
  have hu := ((norm_fst_le _).trans (norm_snd_le _)).trans (H.germ_small y)
  have e₁ : (G y).1 = 1 / 2 - outward (regionAbove x) / 16 -
      straightScale (g + 2) * (Model.slitDir.im / 20) * (U / raySlope x) := by
    rw [hGy, crossingLinear_apply, hzv]
    simp [crossingCentre]
    ring
  have e₂ : (G y).2.1 = rayPlace (.inl x) + U := by
    rw [hGy, crossingLinear_apply, hzv]
    simp [crossingCentre, mul_div_cancel₀ U hne]
  have e₃ : (G y).2.2 = z.2.2 := by
    rw [hGy, crossingLinear_apply]
    simp [crossingCentre]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hd hu
  rw [e₁] at hd
  rw [e₂] at hu
  obtain ⟨d₁, d₂⟩ := abs_le.1 hd
  obtain ⟨u₁, u₂⟩ := abs_le.1 hu
  obtain ⟨w₁, w₂⟩ := abs_le.1 hQw
  obtain ⟨w₃, w₄⟩ := abs_le.1 hUw
  obtain ⟨W₁, W₂⟩ := abs_lt.1 hW
  obtain ⟨c₁, c₂⟩ := abs_lt.1 (abs_rayPlace_sub_half_lt x)
  have hw := hP.width
  have hdep : |(G y).1 - 1 / 2| ≤ 1 / 4 := by
    rw [e₁, abs_le]
    cases regionAbove x <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  have hy : (y.1, y.2.1) ∈ interior Q := by
    refine hP.centre _ _ ?_ ?_
    · rw [abs_lt]
      cases hb : regionAbove x <;> rw [hb] at d₁ d₂ <;>
        simp only [outward, Bool.false_eq_true, if_false, if_true] at d₁ d₂ <;>
          constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have hpos : 0 < sheetTime c (P.time c z.2.2) := by
    have hanti : StrictAntiOn (straightLevel P.time γ c) (Icc (-(1 / 4)) (1 / 12)) :=
      straightLevel_anti H c
    have h := hanti.antitoneOn (show z.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) from
      ⟨by linarith, by linarith⟩) (show (1 / 24 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 12) by norm_num)
      (by linarith)
    rw [straightLevel_eq H c (show (1 / 24 : ℝ) ∈ Icc (-(1 / 24) : ℝ) (1 / 24) by norm_num)] at h
    simp only [straightLevel] at h
    have hp0 := P.lev_pos.trans P.lev_lt
    have hpq := P.p_lt
    by_contra h0
    have e : γ (1 / 2) = 1 / 2 := H.gamma_fixed fun h => by
      simp only [sub_self, abs_zero] at h
      linarith [h.1]
    have := (H.sheet_gamma_le (c := c) (T := P.time c z.2.2) (T' := 1 / 2)).2
      (by simpa [sheetTime] using not_lt.1 h0)
    rw [e, show sheetTime c (1 / 2) = 0 by simp [sheetTime]] at this
    linarith
  have hscr := (H.screen c y hy (show z.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) from
    ⟨by linarith, by linarith⟩) hpos).self_of_nhds
  change M (sheetPlace (P.time c) y) = _
  refine hscr.trans ?_
  simp only []
  rw [H.stagger_eq x (G y) hdep (by rw [e₂, add_sub_cancel_left]; linarith)
    (by rw [e₃]; linarith)]
  have hlevel : z.2.2 - staggerSlope x P.K * U = V := by
    have := staggerSlope_mul x P.K (U / raySlope x)
    rw [mul_div_cancel₀ U hne] at this
    rw [this, hzv]
    ring
  have hVs : |V| ≤ 1 / 24 := by
    have h3 : |z.2.2 - staggerSlope x P.K * U| ≤ |z.2.2| + |staggerSlope x P.K| * P.room := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hUw (abs_nonneg _)
    rw [hlevel] at h3
    nlinarith [hP.slope x, mul_nonneg (abs_nonneg (staggerSlope x P.K)) P.room_pos.le]
  simp only [sheetPlace, e₁, e₂, e₃, add_sub_cancel_left, hlevel]
  rw [H.gamma_band c V ⟨(abs_le.1 hVs).1, (abs_le.1 hVs).2⟩]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [straightBox, bandAffine, hV, outward_layerPositive, show i = x.isLeft from rfl]
  cases c <;> cases x.isLeft <;> simp [outward] <;> ring

section

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit hP H in
/-- **The moved figure is that of a diagram of the same value.** -/
theorem exists_moved (hθ : TensorCat.IsRibbon θ) {A : Boundary C} (hA : A.IsCentred)
    {E : Diagram A A} {P : LegPicture E.figure T sl R N coupon} (hP : IsStraightenable P m G Q)
    {M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hM : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) (hKc : IsCompact K)
    (hK : K ⊆ openCube) (h0 : ∀ y, M 0 y = y) (hid : ∀ t, ∀ y ∉ K, M t y = y)
    (hinj : ∀ t, Function.Injective (M t))
    (hdet : ∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
      (fderiv ℝ (M t) y (0, 0, 1)))
    (H : IsStraightening g P.K P.room P.p P.q P.time Q G S (M 1) γ) :
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      E'.figure = E.figure.map (M 1) := by
  obtain ⟨E', -, hfig, hval⟩ := exists_motionShape hθ hA hA E hM hKc hK h0 hid hinj hdet
    fun d q hq => by
    rcases P.coupons (unitSquare.domRestrict (E.plaque d), Arrow.mk (E.colouring.coupon d))
      ⟨d, rfl⟩ with h | ⟨x, c, -, hr⟩
    · have hrest : M 1 =ᶠ[𝓝 (E.plaque d q)] id := H.rest _ fun h' => by
        have h₁ : |(E.plaque d q).2.2 - 1 / 2| < P.lev := h ⟨q, hq⟩
        linarith [h'.1, P.lev_lt]
      rw [hrest.fderiv_eq, fderiv_id]
      exact E.plaque_upward d q hq
    have hline : HasDerivAt (fun s => straightBox x c (P.lam x) P.p P.q (q.1, s))
        (0, 0, (P.q - P.p) * (P.lam x / 10)) q.2 := by
      have h₃ : HasDerivAt (fun s => 1 / 2 + outward c * ((P.p + P.q) / 2) +
          (P.q - P.p) * (P.lam x / 10) * (s - 1 / 2)) ((P.q - P.p) * (P.lam x / 10)) q.2 := by
        simpa using (((hasDerivAt_id q.2).sub_const (1 / 2 : ℝ)).const_mul
          ((P.q - P.p) * (P.lam x / 10))).const_add (1 / 2 + outward c * ((P.p + P.q) / 2))
      simp only [straightBox]
      exact (hasDerivAt_const q.2 _).prodMk ((hasDerivAt_const q.2 _).prodMk h₃)
    have hplaque : HasDerivAt (fun s => M 1 (E.plaque d (q.1, s)))
        (fderiv ℝ (M 1) (E.plaque d q) (fderiv ℝ (E.plaque d) q (0, 1))) q.2 :=
      (H.smooth.differentiable (by simp) (E.plaque d q)).hasFDerivAt.comp_hasDerivAt_of_eq q.2
        (((E.plaque_contDiff d).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)) rfl) rfl
    have hbox : ∀ a ∈ unitSquare, M 1 (E.plaque d a) = straightBox x c (P.lam x) P.p P.q a :=
      fun a ha => (congrArg (M 1) (P.plaque_eq x c hr ha)).trans (hP.box_eq H x c ha)
    rw [(uniqueDiffOn_Icc zero_lt_one q.2 hq.2).eq_deriv (Icc (0 : ℝ) 1) hplaque.hasDerivWithinAt
      (hline.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun s hs => hbox _ ⟨hq.1, hs⟩) (hbox _ hq))]
    exact mul_pos (sub_pos.2 P.p_lt) (div_pos (P.size_pos x) (by norm_num))
  exact ⟨E', hval, hfig⟩

end

end IsStraightenable

end LegPicture

end FurtherProofs.Orbifold

end
