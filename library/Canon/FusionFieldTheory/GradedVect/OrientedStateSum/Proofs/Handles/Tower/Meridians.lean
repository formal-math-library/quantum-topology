/-
The classes that extend over the standard handlebody are those with trivial meridians.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.Pairing
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Colours
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FusionFieldTheory.Closed.DoubleBundle

/-!
# Classes extending over the standard handlebody

The standard surface is the double of the planar domain along its circles.  Fix for every hole an
abscissa over it; the vertical segment from the outer circle to the top of the hole doubles to a
meridian, which bounds in the handlebody.  A class of bundles on the surface with trivial
holonomy along these meridians has equal transports along the two sheets on the loops of the
domain, since the loops through the segments generate, and on a path to every boundary point; so
it extends over the handlebody.

## Main results

* `FusionFieldTheory.Handles.meridian`: the meridians.
* `FusionFieldTheory.Handles.mem_range_classPullback_carrierIncl_iff`: **the classes that
  extend.**
* `FusionFieldTheory.Handles.exists_not_homotopic_map_meridian`: the colours that do not.
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB Function Manifold3
open Surface.StandardModel

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ}

/-- The standard surface bounds the standard handlebody. -/
theorem carrier_subset_smoothHandlebody (g : ℕ) : carrier g ⊆ smoothHandlebody g := fun q hq =>
  (show q 2 ^ 2 = profile g (q 0) (q 1) from hq).le

/-- The standard surface in the standard handlebody. -/
def carrierIncl (g : ℕ) : C(carrier g, smoothHandlebody g) :=
  ⟨Set.inclusion (carrier_subset_smoothHandlebody g), continuous_inclusion _⟩

/-- The upper sheet of the standard surface. -/
def carrierUp (g : ℕ) : C(planarDomain g, carrier g) :=
  ⟨fun w => ⟨sheet g 1 w, sheet_mem_carrier (by norm_num) w.2⟩,
    ((continuous_sheet g 1).comp continuous_subtype_val).subtype_mk _⟩

/-- The lower sheet of the standard surface. -/
def carrierDown (g : ℕ) : C(planarDomain g, carrier g) :=
  ⟨fun w => ⟨sheet g (-1) w, sheet_mem_carrier (by norm_num) w.2⟩,
    ((continuous_sheet g (-1)).comp continuous_subtype_val).subtype_mk _⟩

/-- The projection of the standard surface to the domain. -/
def carrierShadow (g : ℕ) : C(carrier g, planarDomain g) :=
  (handleShadow g).comp (carrierIncl g)

/-- The projection undoes the upper sheet. -/
theorem carrierShadow_carrierUp (w : planarDomain g) : carrierShadow g (carrierUp g w) = w :=
  Subtype.ext (Complex.ext rfl rfl)

/-- The projection undoes the lower sheet. -/
theorem carrierShadow_carrierDown (w : planarDomain g) : carrierShadow g (carrierDown g w) = w :=
  Subtype.ext (Complex.ext rfl rfl)

/-- The sheets cover the standard surface. -/
theorem carrierUp_or_carrierDown (x : carrier g) :
    carrierUp g (carrierShadow g x) = x ∨ carrierDown g (carrierShadow g x) = x := by
  rcases (carrier_eq_union g).subset x.2 with ⟨w, hw, h⟩ | ⟨w, hw, h⟩
  · left
    rw [show x = carrierUp g ⟨w, hw⟩ from Subtype.ext h.symm, carrierShadow_carrierUp]
  · right
    rw [show x = carrierDown g ⟨w, hw⟩ from Subtype.ext h.symm, carrierShadow_carrierDown]

/-- The sheets meet over the zeros of the profile. -/
theorem carrierUp_eq_carrierDown_iff {w : planarDomain g} :
    carrierUp g w = carrierDown g w ↔ profile g (w : ℂ).re (w : ℂ).im = 0 := by
  refine ⟨fun h => (Real.sqrt_eq_zero w.2).1 ?_, fun h => Subtype.ext ?_⟩
  · have h' : (1 : ℝ) * √(profile g (w : ℂ).re (w : ℂ).im) =
        -1 * √(profile g (w : ℂ).re (w : ℂ).im) :=
      congrArg (fun q : carrier g => (q : EuclideanSpace ℝ (Fin 3)) 2) h
    linarith
  · change sheet g 1 (w : ℂ) = sheet g (-1) (w : ℂ)
    simp [sheet, h]

/-- The domain is path connected. -/
theorem pathConnectedSpace_planarDomain (g : ℕ) : PathConnectedSpace (planarDomain g) :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_region g)

/-- The standard surface is locally path connected. -/
theorem locallyPathConnectedSpace_carrier (g : ℕ) : LocallyPathConnectedSpace (carrier g) := by
  choose e he using exists_chart g
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (carrier g) :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := Set.mem_range_self }
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (carrier g)

/-- The domain is locally path connected, as a retract of the standard surface. -/
theorem locallyPathConnectedSpace_planarDomain (g : ℕ) :
    LocallyPathConnectedSpace (planarDomain g) :=
  have := locallyPathConnectedSpace_carrier g
  (Topology.IsQuotientMap.of_inverse (carrierUp g).continuous (carrierShadow g).continuous
    carrierShadow_carrierUp).locallyPathConnectedSpace

/-! ### Paths in the domain -/

/-- A path along a graph. -/
def graphPath (f : ℝ → ℝ) (hf : Continuous f) {w w' : planarDomain g}
    (hw : (w : ℂ).im = f (w : ℂ).re) (hw' : (w' : ℂ).im = f (w' : ℂ).re)
    (h : ∀ t : unitInterval,
      (⟨(1 - (t : ℝ)) * (w : ℂ).re + (t : ℝ) * (w' : ℂ).re,
        f ((1 - (t : ℝ)) * (w : ℂ).re + (t : ℝ) * (w' : ℂ).re)⟩ : ℂ) ∈ planarDomain g) :
    Path w w' where
  toFun t := ⟨_, h t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hx : Continuous fun t : unitInterval =>
        (1 - (t : ℝ)) * (w : ℂ).re + (t : ℝ) * (w' : ℂ).re := by fun_prop
    exact ((Complex.continuous_ofReal.comp hx).add
      ((Complex.continuous_ofReal.comp (hf.comp hx)).mul
        (continuous_const (y := Complex.I)))).congr fun t => Complex.ext (by simp) (by simp)
  source' := Subtype.ext (Complex.ext (by simp) (by simp [hw]))
  target' := Subtype.ext (Complex.ext (by simp) (by simp [hw']))

/-- A circle of the domain, of given centre on the axis and radius: a circle in the zeros of the
profile. -/
def IsZeroCircle (g : ℕ) (c R : ℝ) : Prop :=
  ∀ x y : ℝ, (x - c) ^ 2 + y ^ 2 = R ^ 2 → profile g x y = 0

/-- The unit circle is a circle of the domain. -/
theorem isZeroCircle_outer (g : ℕ) : IsZeroCircle g 0 1 := fun x y h =>
  profile_eq_zero_iff.2 (Or.inl (by rw [sub_zero] at h; linarith))

/-- The boundary of a hole is a circle of the domain. -/
theorem isZeroCircle_hole (i : Fin g) : IsZeroCircle g (centre g i) (radius g) := fun x y h =>
  profile_eq_zero_iff.2 (Or.inr ⟨i, by rw [Surface.StandardModel.hole_eq]; linarith⟩)

/-- The height of a half of a circle. -/
def arcHeight (c R σ : ℝ) (x : ℝ) : ℝ :=
  σ * √(R ^ 2 - (x - c) ^ 2)

/-- Half circles are continuous. -/
theorem continuous_arcHeight (c R σ : ℝ) : Continuous (arcHeight c R σ) := by
  unfold arcHeight
  fun_prop

/-- A point of a half of a circle of the domain. -/
theorem profile_arcHeight {c R σ x : ℝ} (hC : IsZeroCircle g c R) (hσ : σ ^ 2 = 1)
    (hx : |x - c| ≤ R) : profile g x (arcHeight c R σ x) = 0 := by
  refine hC _ _ ?_
  rw [arcHeight, mul_pow, hσ, one_mul, Real.sq_sqrt]
  · ring
  · nlinarith [sq_abs (x - c), abs_nonneg (x - c)]

/-- The point of a half of a circle over an abscissa. -/
def arcPoint {c R σ x : ℝ} (hC : IsZeroCircle g c R) (hσ : σ ^ 2 = 1) (hx : |x - c| ≤ R) :
    planarDomain g :=
  ⟨⟨x, arcHeight c R σ x⟩, (profile_arcHeight hC hσ hx).ge⟩

/-- The abscissae along an arc stay over the circle. -/
theorem abs_arc_sub_le {c R x x' : ℝ} (hx : |x - c| ≤ R) (hx' : |x' - c| ≤ R)
    (t : unitInterval) : |(1 - (t : ℝ)) * x + (t : ℝ) * x' - c| ≤ R := by
  convert abs_combination_le hx hx' t using 2
  ring

/-- The path along a half of a circle of the domain. -/
def arcPath {c R σ : ℝ} (hC : IsZeroCircle g c R) (hσ : σ ^ 2 = 1) {w w' : planarDomain g}
    (hw : (w : ℂ).im = arcHeight c R σ (w : ℂ).re)
    (hw' : (w' : ℂ).im = arcHeight c R σ (w' : ℂ).re)
    (hx : |(w : ℂ).re - c| ≤ R) (hx' : |(w' : ℂ).re - c| ≤ R) : Path w w' :=
  graphPath (arcHeight c R σ) (continuous_arcHeight c R σ) hw hw'
    fun t => (profile_arcHeight hC hσ (abs_arc_sub_le hx hx' t)).ge

/-- An arc is in the zeros of the profile. -/
theorem profile_arcPath {c R σ : ℝ} (hC : IsZeroCircle g c R) (hσ : σ ^ 2 = 1)
    {w w' : planarDomain g} (hw : (w : ℂ).im = arcHeight c R σ (w : ℂ).re)
    (hw' : (w' : ℂ).im = arcHeight c R σ (w' : ℂ).re)
    (hx : |(w : ℂ).re - c| ≤ R) (hx' : |(w' : ℂ).re - c| ≤ R) (t : unitInterval) :
    profile g (arcPath hC hσ hw hw' hx hx' t : ℂ).re (arcPath hC hσ hw hw' hx hx' t : ℂ).im = 0 :=
  profile_arcHeight hC hσ (abs_arc_sub_le hx hx' t)

/-- The lower half of an arc is below the axis, the upper one above. -/
theorem mul_arcHeight_nonneg (c R x : ℝ) {σ : ℝ} : 0 ≤ σ * arcHeight c R σ x := by
  rw [arcHeight, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg σ) (Real.sqrt_nonneg _)

variable (g) in
/-- The top of the outer circle. -/
def northPole : planarDomain g :=
  arcPoint (σ := 1) (x := 0) (isZeroCircle_outer g) (one_pow 2) (by simp)

/-- An abscissa over a hole is over the disc. -/
theorem abs_centre_add_le_one (i : Fin g) {s : ℝ} (hs : |s| ≤ radius g) :
    |centre g i + s - 0| ≤ 1 := by
  have h₁ : -1 < centre g i - radius g := neg_one_lt_centre_sub_radius i
  have h₂ : centre g i + radius g < 1 := centre_add_radius_lt_one i
  rw [abs_le] at hs ⊢
  constructor <;> linarith

variable {s : ℝ}

/-- The point of the outer circle over an abscissa over a hole. -/
def outerTop (i : Fin g) (hs : |s| ≤ radius g) : planarDomain g :=
  arcPoint (σ := 1) (isZeroCircle_outer g) (one_pow 2) (abs_centre_add_le_one i hs)

/-- The point on the top of a hole over an abscissa over it. -/
def holeTop (i : Fin g) (hs : |s| ≤ radius g) : planarDomain g :=
  arcPoint (σ := 1) (x := centre g i + s) (isZeroCircle_hole i) (one_pow 2)
    (by rwa [add_sub_cancel_left])

/-- The left end of a hole. -/
def holeLeft (i : Fin g) : planarDomain g :=
  ⟨⟨centre g i - radius g, 0⟩, (isZeroCircle_hole i _ _ (by ring)).ge⟩

/-- The right end of a hole. -/
def holeRight (i : Fin g) : planarDomain g :=
  ⟨⟨centre g i + radius g, 0⟩, (isZeroCircle_hole i _ _ (by ring)).ge⟩

/-- The outer circle is above the top of a hole. -/
theorem segment_top_mem (i : Fin g) (hs : |s| ≤ radius g) (t : unitInterval) :
    Path.segment (outerTop i hs : ℂ) (holeTop i hs : ℂ) t ∈ planarDomain g := by
  obtain ⟨hre, him⟩ := segment_apply_re_im (outerTop i hs : ℂ) (holeTop i hs : ℂ) t
  set w := Path.segment (outerTop i hs : ℂ) (holeTop i hs : ℂ) t
  set A := √(1 ^ 2 - (centre g i + s - 0) ^ 2)
  set H := √(radius g ^ 2 - s ^ 2)
  have hx : w.re = centre g i + s := by
    rw [hre]
    change (1 - (t : ℝ)) * (centre g i + s) + (t : ℝ) * (centre g i + s) = _
    ring
  have hy : w.im = (1 - (t : ℝ)) * A + (t : ℝ) * H := by
    rw [him]
    simp [outerTop, holeTop, arcPoint, arcHeight, A, H]
  have hs' : s ^ 2 ≤ radius g ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hx1 : (centre g i + s - 0) ^ 2 ≤ 1 ^ 2 := by
    rw [← sq_abs (centre g i + s - 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_centre_add_le_one i hs) 2
  have hA2 : A ^ 2 = 1 ^ 2 - (centre g i + s - 0) ^ 2 := Real.sq_sqrt (sub_nonneg.2 hx1)
  have hH2 : H ^ 2 = radius g ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.2 hs')
  have hHA : H ≤ A := by
    refine Real.sqrt_le_sqrt ?_
    have h₁ : -1 < centre g i - radius g := neg_one_lt_centre_sub_radius i
    have h₂ : centre g i + radius g < 1 := centre_add_radius_lt_one i
    rw [abs_le] at hs
    rcases le_total 0 (centre g i) with h | h <;> nlinarith
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  have hlo : H ≤ w.im := by rw [hy]; nlinarith [t.2.1, t.2.2]
  have hhi : w.im ≤ A := by rw [hy]; nlinarith [t.2.1, t.2.2]
  refine profile_nonneg_iff.2 ⟨?_, fun j => ?_⟩
  · rw [hx]
    nlinarith [pow_le_pow_left₀ (hH0.trans hlo) hhi 2]
  · rw [Surface.StandardModel.hole_eq, hx]
    rcases eq_or_ne i j with rfl | hij
    · nlinarith [pow_le_pow_left₀ hH0 hlo 2]
    · have h3 := three_radius_lt_abs_sub_centre hij
      have h' : |centre g i - centre g j| ≤ |centre g i + s - centre g j| + |s| := by
        refine le_trans (le_of_eq (congrArg _ ?_)) (abs_sub _ s)
        ring
      nlinarith [sq_abs (centre g i + s - centre g j), sq_nonneg w.im, abs_nonneg s]

/-- The segment from the outer circle down to the top of a hole. -/
def topSegment (i : Fin g) (hs : |s| ≤ radius g) : Path (outerTop i hs) (holeTop i hs) :=
  (Path.segment (outerTop i hs : ℂ) (holeTop i hs : ℂ)).subtypeMk (segment_top_mem i hs)

/-- **The meridian**: the double of the segment above a hole. -/
def meridian (i : Fin g) (hs : |s| ≤ radius g) :
    Path (carrierUp g (outerTop i hs)) (carrierUp g (outerTop i hs)) :=
  ((topSegment i hs).map (carrierUp g).continuous).trans
    (((topSegment i hs).symm.map (carrierDown g).continuous).cast
      (carrierUp_eq_carrierDown_iff.2
        (profile_arcHeight (isZeroCircle_hole i) (one_pow 2) (x := centre g i + s)
          (by rwa [add_sub_cancel_left])))
      (carrierUp_eq_carrierDown_iff.2
        (profile_arcHeight (isZeroCircle_outer g) (one_pow 2) (abs_centre_add_le_one i hs))))

/-- The path from the north pole to the top of a hole. -/
def topPath (i : Fin g) (hs : |s| ≤ radius g) : Path (northPole g) (holeTop i hs) :=
  (arcPath (σ := 1) (isZeroCircle_outer g) (one_pow 2) rfl rfl
    (by simp [northPole, arcPoint]) (abs_centre_add_le_one i hs)).trans (topSegment i hs)

/-- The loop from the top of a hole once round it, first to the left. -/
def roundLoop (i : Fin g) (hs : |s| ≤ radius g) : Path (holeTop i hs) (holeTop i hs) :=
  have hl : |(centre g i - radius g) - centre g i| ≤ radius g := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (abs_nonneg s |>.trans hs)]
  have hr : |(centre g i + radius g) - centre g i| ≤ radius g := by
    rw [add_sub_cancel_left, abs_of_nonneg (abs_nonneg s |>.trans hs)]
  have hC := isZeroCircle_hole i
  ((arcPath (σ := 1) (w' := holeLeft i) hC (one_pow 2) rfl (by simp [holeLeft, arcHeight])
      (show |centre g i + s - centre g i| ≤ _ by rwa [add_sub_cancel_left]) hl).trans
    (arcPath (σ := -1) (w' := holeRight i) hC neg_one_sq (by simp [holeLeft, arcHeight])
      (by simp [holeRight, arcHeight]) hl hr)).trans
    (arcPath (σ := 1) hC (one_pow 2) (by simp [holeRight, arcHeight]) rfl hr
      (show |centre g i + s - centre g i| ≤ _ by rwa [add_sub_cancel_left]))

/-- The loop at the north pole round a hole. -/
def poleLoop (i : Fin g) (hs : |s| ≤ radius g) : Path (northPole g) (northPole g) :=
  ((topPath i hs).trans (roundLoop i hs)).trans (topPath i hs).symm

/-! ### The loops generate -/

/-- The reflection of the domain in the axis. -/
def domainReflect (g : ℕ) : C(planarDomain g, planarDomain g) :=
  ⟨fun w => ⟨(starRingEnd ℂ) w, by
      change 0 ≤ profile g ((starRingEnd ℂ) (w : ℂ)).re ((starRingEnd ℂ) (w : ℂ)).im
      rw [Complex.conj_re, Complex.conj_im, profile, neg_sq]
      exact w.2⟩,
    (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _⟩

/-- A colour of the reflected domain takes the loops round the holes at the north pole to the
loops of the holes. -/
theorem homotopic_map_poleLoop {a : ℝ} (ha : 0 < a) (har : a < radius g) {B : Type}
    [TopologicalSpace B] {b : B} (ℓ : Fin g → Path b b) (i : Fin g) (hs : |s| ≤ radius g)
    (h : planarColour a ℓ (domainReflect g (northPole g)) = b) :
    (((poleLoop i hs).map ((continuous_planarColour ha har ℓ).comp
      (domainReflect g).continuous)).cast h.symm h.symm).Homotopic (ℓ i) := by
  have hb₀ : (ℓ i) 0 = b := (ℓ i).source
  have hb₁ : (ℓ i) 1 = b := (ℓ i).target
  let F : planarDomain g → B := fun w => planarColour a ℓ (domainReflect g w)
  have hlow : ∀ w : planarDomain g, 0 ≤ (w : ℂ).im → F w = b := fun w hw =>
    planarColour_of_forall ℓ fun _ => Or.inr (by simpa [domainReflect] using hw)
  have htop : ∀ t, F (topPath i hs t) = b := by
    intro t
    rw [topPath, Path.trans_apply]
    split_ifs
    · exact hlow _ (le_of_le_of_eq (mul_arcHeight_nonneg 0 1 _ (σ := 1)) (one_mul _))
    · refine hlow _ (le_of_le_of_eq ?_ (segment_apply_re_im _ _ _).2.symm)
      exact add_nonneg (mul_nonneg (sub_nonneg.2 (unitInterval.le_one _))
        (by simpa [outerTop, arcPoint] using mul_arcHeight_nonneg 0 1 _ (σ := 1)))
        (mul_nonneg (unitInterval.nonneg _)
          (by simpa [holeTop, arcPoint] using mul_arcHeight_nonneg _ _ _ (σ := 1)))
  let ψ : Path (0 : unitInterval) 1 :=
    ((Path.refl 0).trans (((Path.refl 0).trans (upperProgress ha har.le)).trans
      (Path.refl 1))).trans (Path.refl 1)
  have hR : |radius g| ≤ handleReach g := by
    rw [abs_of_pos (ha.trans har), radius, handleReach]
    have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hbottom : ∀ (t : unitInterval) (w : planarDomain g),
      (w : ℂ).re - centre g i = (1 - (t : ℝ)) * -radius g + (t : ℝ) * radius g →
      (w : ℂ).im ≤ 0 → F w = ℓ i (upperProgress ha har.le t) := by
    intro t w hre him
    have hre' : (domainReflect g w : ℂ).re = (w : ℂ).re := rfl
    refine (planarColour_of_abs_le ha har ℓ (i := i) ?_ ?_).trans ?_
    · rw [hre', hre]
      exact abs_combination_le (by rwa [abs_neg]) hR t
    · simpa [domainReflect] using him
    · rw [hre', hre]
      rfl
  have key : ∀ t, F (poleLoop i hs t) = ℓ i (ψ t) := by
    intro t
    refine map_trans_congr (f := F) (f' := ℓ i)
      (map_trans_congr ?_ (map_trans_congr (map_trans_congr ?_ ?_) ?_)) ?_ t
    · intro t
      rw [Path.refl_apply, hb₀, htop]
    · intro t
      rw [Path.refl_apply, hb₀]
      exact hlow _ (le_of_le_of_eq (mul_arcHeight_nonneg (centre g i) (radius g) _ (σ := 1))
        (one_mul _))
    · intro t
      refine hbottom t _ ?_ (neg_nonneg.1 (le_of_le_of_eq
        (mul_arcHeight_nonneg (centre g i) (radius g) _ (σ := -1)) (neg_one_mul _)))
      change (1 - (t : ℝ)) * (centre g i - radius g) + (t : ℝ) * (centre g i + radius g) - _ = _
      ring
    · intro t
      rw [Path.refl_apply, hb₁]
      exact hlow _ (le_of_le_of_eq (mul_arcHeight_nonneg (centre g i) (radius g) _ (σ := 1))
        (one_mul _))
    · intro t
      rw [Path.refl_apply, hb₁]
      exact htop _
  refine ⟨(Path.Homotopy.cast
    (Path.Homotopy.reparam (ℓ i) ψ ψ.continuous ψ.source ψ.target) rfl ?_).symm⟩
  exact Path.ext (funext fun t => (key t).symm)

/-- Two homomorphisms from the loops of the domain to a finite group which agree on the loops at
the north pole round the holes are equal. -/
theorem monoidHom_ext_poleLoop {G : Type} [Group G] [Finite G] (s : Fin g → ℝ)
    (hs : ∀ i, |s i| ≤ radius g)
    {β β' : FundamentalGroup (planarDomain g) (northPole g) →* G}
    (h : ∀ i, β (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (poleLoop i (hs i)))) =
      β' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (poleLoop i (hs i))))) :
    β = β' := by
  let ev := fun (γ : FundamentalGroup (planarDomain g) (northPole g) →* G) (i : Fin g) =>
    γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (poleLoop i (hs i))))
  have hev : Surjective ev := by
    intro x
    rcases Nat.eq_zero_or_pos g with hg | hg
    · exact ⟨1, funext fun i => absurd i.pos (by omega)⟩
    let a : ℝ := radius g / 2
    have hr : 0 < radius g := by unfold radius; positivity
    have ha : 0 < a := by simp only [a]; linarith
    have har : a < radius g := by simp only [a]; linarith
    obtain ⟨Θ⟩ := nonempty_freeGroup_mulEquiv (upperSheet g (northPole g))
    let E := (Θ.monoidHomCongrLeftEquiv (N := G)).symm.trans FreeGroup.lift.symm
    choose ℓ hℓ using fun i : Fin g =>
      Quotient.exists_rep (FundamentalGroup.toPath (Θ (FreeGroup.of i)))
    let F : C(planarDomain g, smoothHandlebody g) :=
      ⟨fun w => planarColour a ℓ (domainReflect g w),
        (continuous_planarColour ha har ℓ).comp (domainReflect g).continuous⟩
    have hF : F (northPole g) = upperSheet g (northPole g) :=
      planarColour_of_forall ℓ fun _ => Or.inr (by
        simp [domainReflect, northPole, arcPoint, arcHeight])
    refine ⟨(E.symm x).comp (FundamentalGroup.mapOfEq F hF), funext fun i =>
      (congrArg (E.symm x) ?_).trans (congrFun (E.apply_symm_apply x) i)⟩
    rw [FundamentalGroup.mapOfEq_apply]
    refine (congrArg FundamentalGroup.fromPath (Quotient.sound ?_)).trans
      (congrArg FundamentalGroup.fromPath (hℓ i))
    exact homotopic_map_poleLoop ha har ℓ i (hs i) hF
  exact (bijective_loopValues _ _ hev).1 (funext h)

/-! ### The classes that extend -/

/-- Paths through the same points have the same transport. -/
theorem toFun_eq_of_apply_eq {G X : Type} [Group G] [TopologicalSpace X] (τ : PathTransport X G)
    {x y x' y' : X} (p : Path x y) (q : Path x' y') (h : ∀ t, p t = q t) :
    τ.toFun p = τ.toFun q := by
  obtain rfl : x = x' := by rw [← p.source, h, q.source]
  obtain rfl : y = y' := by rw [← p.target, h, q.target]
  rw [show p = q from Path.ext (funext h)]

/-- The two doubled halves of a vertical segment are homotopic in the handlebody. -/
theorem homotopic_map_topSegment (i : Fin g) (hs : |s| ≤ radius g)
    (h₀ : carrierIncl g (carrierUp g (outerTop i hs)) =
      carrierIncl g (carrierDown g (outerTop i hs)))
    (h₁ : carrierIncl g (carrierUp g (holeTop i hs)) =
      carrierIncl g (carrierDown g (holeTop i hs))) :
    ((topSegment i hs).map ((carrierIncl g).comp (carrierUp g)).continuous).Homotopic
      (((topSegment i hs).map ((carrierIncl g).comp (carrierDown g)).continuous).cast h₀ h₁) := by
  let T := topSegment i hs
  let P : unitInterval → ℝ := fun t => profile g (T t : ℂ).re (T t : ℂ).im
  have hP : Continuous P := by
    simp only [P, profile]
    fun_prop
  have hends : ∀ (u t : unitInterval), t ∈ ({0, 1} : Set unitInterval) →
      !₂[(T t : ℂ).re, (T t : ℂ).im, (1 - 2 * (u : ℝ)) * √(P t)] = sheet g 1 (T t : ℂ) := by
    intro u t ht
    have h0 : profile g (T t : ℂ).re (T t : ℂ).im = 0 := by
      rcases ht with rfl | rfl
      · rw [T.source]
        exact profile_arcHeight (isZeroCircle_outer g) (one_pow 2) (abs_centre_add_le_one i hs)
      · rw [T.target]
        exact profile_arcHeight (isZeroCircle_hole i) (one_pow 2) (x := centre g i + s)
          (by rwa [add_sub_cancel_left])
    simp [P, sheet, h0]
  let H : C(unitInterval × unitInterval, smoothHandlebody g) :=
    ⟨fun q => ⟨!₂[(T q.2 : ℂ).re, (T q.2 : ℂ).im, (1 - 2 * (q.1 : ℝ)) * √(P q.2)], by
      change ((1 - 2 * (q.1 : ℝ)) * √(P q.2)) ^ 2 ≤ P q.2
      rw [mul_pow, Real.sq_sqrt (T q.2).2]
      refine mul_le_of_le_one_left (T q.2).2 ?_
      nlinarith [q.1.2.1, q.1.2.2]⟩, by
        refine Continuous.subtype_mk ?_ _
        fun_prop⟩
  refine ⟨{
    toContinuousMap := H
    map_zero_left := fun t => Subtype.ext ?_
    map_one_left := fun t => Subtype.ext ?_
    prop' := fun u t ht => Subtype.ext (hends u t ht) }⟩
  · change _ = sheet g 1 (T t : ℂ)
    simp [H, P, sheet]
  · change _ = sheet g (-1) (T t : ℂ)
    norm_num [H, P, sheet]

variable {G : Type} [Group G]

/-- A path moved to equal end points has the same transport. -/
theorem toFun_cast {X : Type} [TopologicalSpace X] (τ : PathTransport X G) {x y x' y' : X}
    (p : Path x y) (h : x' = x) (h' : y' = y) : τ.toFun (p.cast h h') = τ.toFun p :=
  toFun_eq_of_apply_eq τ _ _ fun _ => rfl

/-- A transport is trivial on a meridian exactly when it takes one value on the two copies of
its segment. -/
theorem toFun_meridian_eq_one_iff (τ : PathTransport (carrier g) G) (i : Fin g)
    (hs : |s| ≤ radius g) :
    τ.toFun (meridian i hs) = 1 ↔ (τ.comap (carrierUp g)).toFun (topSegment i hs) =
      (τ.comap (carrierDown g)).toFun (topSegment i hs) := by
  rw [meridian, τ.map_trans, toFun_cast]
  change (τ.comap (carrierUp g)).toFun (topSegment i hs) *
    (τ.comap (carrierDown g)).toFun (topSegment i hs).symm = 1 ↔ _
  rw [PathTransport.toFun_symm, mul_inv_eq_one]

/-- A transport takes one value on the two copies of a path in the zeros of the profile. -/
theorem comap_up_eq_down (τ : PathTransport (carrier g) G) {w w' : planarDomain g}
    (γ : Path w w') (h : ∀ t, profile g (γ t : ℂ).re (γ t : ℂ).im = 0) :
    (τ.comap (carrierUp g)).toFun γ = (τ.comap (carrierDown g)).toFun γ :=
  toFun_eq_of_apply_eq τ _ _ fun t => carrierUp_eq_carrierDown_iff.2 (h t)

/-- Transports agreeing along two paths agree along their composite. -/
theorem toFun_trans_congr {X : Type} [TopologicalSpace X] {τ τ' : PathTransport X G} {x y z : X}
    {γ : Path x y} {δ : Path y z} (h : τ.toFun γ = τ'.toFun γ) (h' : τ.toFun δ = τ'.toFun δ) :
    τ.toFun (γ.trans δ) = τ'.toFun (γ.trans δ) := by
  rw [τ.map_trans, τ'.map_trans, h, h']

/-- **The classes that extend.** A class of bundles on the standard surface extends over the
standard handlebody exactly when its transport is trivial along every meridian. -/
theorem mem_range_classPullback_carrierIncl_iff [Finite G] (s : Fin g → ℝ)
    (hs : ∀ i, |s i| ≤ radius g) (P : PrincipalBundleB G (carrier g))
    (S : ∀ x, P.proj ⁻¹' {x}) :
    (Quotient.mk _ P : BundleClass G (carrier g)) ∈ Set.range (classPullback (carrierIncl g)) ↔
      ∀ i, P.transport S (meridian i (hs i)) = 1 := by
  have hcirc : ∀ i : Fin g, |centre g i + s i - centre g i| ≤ radius g := fun i => by
    rw [add_sub_cancel_left]
    exact hs i
  constructor
  · rintro ⟨d, hd⟩ i
    induction d using Quotient.inductionOn with
    | _ Q =>
      obtain ⟨SQ⟩ := Q.nonempty_points
      obtain ⟨k, hk⟩ := exists_eq_gauge_of_isIsomorphic (Quotient.exact hd)
        (Q.pullbackPoints (carrierIncl g) SQ) S
      have hk' : P.toPathTransport S = ((Q.pullback (carrierIncl g)).toPathTransport
          (Q.pullbackPoints (carrierIncl g) SQ)).gauge k := hk
      rw [← toPathTransport_toFun, hk', PathTransport.gauge_toFun,
        toPathTransport_pullbackPoints]
      have h1 : ((Q.toPathTransport SQ).comap (carrierIncl g)).toFun (meridian i (hs i)) = 1 := by
        rw [toFun_meridian_eq_one_iff]
        refine ((Q.toPathTransport SQ).map_homotopic (homotopic_map_topSegment i
              (hs i) ?_ ?_)).trans
          (toFun_eq_of_apply_eq _ _ _ fun _ => rfl)
        · exact congrArg _ (carrierUp_eq_carrierDown_iff.2
            (profile_arcHeight (isZeroCircle_outer g) (one_pow 2) (abs_centre_add_le_one i (hs i))))
        · exact congrArg _ (carrierUp_eq_carrierDown_iff.2
            (profile_arcHeight (isZeroCircle_hole i) (one_pow 2) (hcirc i)))
      rw [h1, mul_one, inv_mul_cancel]
  · intro hm
    have := pathConnectedSpace_planarDomain g
    have := locallyPathConnectedSpace_planarDomain g
    let τ := P.toPathTransport S
    have htop : ∀ i, (τ.comap (carrierUp g)).toFun (topPath i (hs i)) =
        (τ.comap (carrierDown g)).toFun (topPath i (hs i)) := fun i =>
      toFun_trans_congr (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _))
        ((toFun_meridian_eq_one_iff τ i (hs i)).1 (hm i))
    have hloops : ∀ γ : Path (northPole g) (northPole g),
        (τ.comap (carrierUp g)).toFun γ = (τ.comap (carrierDown g)).toFun γ := by
      intro γ
      have hhom : (τ.comap (carrierUp g)).holonomyHom (northPole g) =
          (τ.comap (carrierDown g)).holonomyHom (northPole g) := by
        refine monoidHom_ext_poleLoop s hs fun i => congrArg (·⁻¹) ?_
        refine toFun_trans_congr (toFun_trans_congr (htop i) ?_) ?_
        · exact toFun_trans_congr (toFun_trans_congr
            (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _))
            (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _)))
            (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _))
        · rw [PathTransport.toFun_symm, PathTransport.toFun_symm, htop i]
      exact inv_injective (DFunLike.congr_fun hhom
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    have hagree : ∀ w, carrierUp g w = carrierDown g w → ∃ γ : Path (northPole g) w,
        (τ.comap (carrierUp g)).toFun γ = (τ.comap (carrierDown g)).toFun γ := by
      intro w hw
      -- join the left end of the circle of `w` to `w`
      have key : ∀ {c R : ℝ} (hC : IsZeroCircle g c R) (hR : 0 ≤ R) (l : planarDomain g)
          (hl : (l : ℂ).re = c - R) (hl' : (l : ℂ).im = 0) (δ : Path (northPole g) l),
          (τ.comap (carrierUp g)).toFun δ = (τ.comap (carrierDown g)).toFun δ →
          ((w : ℂ).re - c) ^ 2 + (w : ℂ).im ^ 2 = R ^ 2 → ∃ γ : Path (northPole g) w,
            (τ.comap (carrierUp g)).toFun γ = (τ.comap (carrierDown g)).toFun γ := by
        intro c R hC hR l hl hl' δ hδ hc
        have hlR : |(l : ℂ).re - c| ≤ R := by
          rw [hl, sub_sub_cancel_left, abs_neg, abs_of_nonneg hR]
        have hwR : |(w : ℂ).re - c| ≤ R :=
          abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w : ℂ).im]) hR
        have hsq : √(R ^ 2 - ((w : ℂ).re - c) ^ 2) = |(w : ℂ).im| := by
          rw [show R ^ 2 - ((w : ℂ).re - c) ^ 2 = (w : ℂ).im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
        have hl'' : ∀ σ, (l : ℂ).im = arcHeight c R σ (l : ℂ).re := fun σ => by
          simp [hl, hl', arcHeight]
        rcases le_total 0 (w : ℂ).im with h0 | h0
        · exact ⟨δ.trans (arcPath (σ := 1) hC (one_pow 2) (hl'' 1)
              (by rw [arcHeight, hsq, abs_of_nonneg h0, one_mul]) hlR hwR),
            toFun_trans_congr hδ (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _))⟩
        · exact ⟨δ.trans (arcPath (σ := -1) hC neg_one_sq (hl'' (-1))
              (by rw [arcHeight, hsq, abs_of_nonpos h0]; ring) hlR hwR),
            toFun_trans_congr hδ (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _))⟩
      rcases profile_eq_zero_iff.1 (carrierUp_eq_carrierDown_iff.1 hw) with h | ⟨i, h⟩
      · let l : planarDomain g := ⟨⟨-1, 0⟩, (isZeroCircle_outer g _ _ (by norm_num)).ge⟩
        exact key (isZeroCircle_outer g) zero_le_one l (by simp [l]) rfl
          (arcPath (σ := 1) (isZeroCircle_outer g) (one_pow 2) rfl (by simp [l, arcHeight])
            (by simp [northPole, arcPoint]) (by simp [l]))
          (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _)) (by linarith)
      · rw [Surface.StandardModel.hole_eq] at h
        refine key (isZeroCircle_hole i) ((abs_nonneg _).trans (hs i)) (holeLeft i) rfl rfl
          ((topPath i (hs i)).trans (arcPath (σ := 1) (isZeroCircle_hole i) (one_pow 2) rfl
            (by simp [holeLeft, arcHeight]) (hcirc i)
            (by simp [holeLeft, abs_of_nonneg ((abs_nonneg _).trans (hs i))]))) ?_ (by linarith)
        exact toFun_trans_congr (htop i) (comap_up_eq_down τ _ (profile_arcPath _ _ _ _ _ _))
    refine ⟨classPullback (handleShadow g) (classPullback (carrierUp g) (Quotient.mk _ P)), ?_⟩
    rw [classPullback_comp]
    exact (Quotient.sound (isIsomorphic_pullback_of_sections P S (carrierUp g) (carrierDown g)
      (carrierShadow g) carrierShadow_carrierUp carrierShadow_carrierDown
      carrierUp_or_carrierDown (northPole g) hloops hagree)).symm

/-- **A colour that does not extend.** When the class pulled back along a colour of the standard
surface does not extend over the standard handlebody, the colour does not contract some
meridian. -/
theorem exists_not_homotopic_map_meridian [Finite G] {B : Type} [TopologicalSpace B]
    (E : PrincipalBundleB G B) (f : C(carrier g, B)) (s : Fin g → ℝ)
    (hs : ∀ i, |s i| ≤ radius g)
    (hf : classPullback f (Quotient.mk _ E) ∉ Set.range (classPullback (carrierIncl g))) :
    ∃ i, ¬((meridian i (hs i)).map f.continuous).Homotopic (Path.refl _) := by
  by_contra h
  push Not at h
  obtain ⟨S⟩ := E.nonempty_points
  refine hf ((mem_range_classPullback_carrierIncl_iff s hs (E.pullback f)
    (E.pullbackPoints f S)).2 fun i => ?_)
  rw [← toPathTransport_toFun, toPathTransport_pullbackPoints]
  exact ((E.toPathTransport S).map_homotopic (h i)).trans ((E.toPathTransport S).map_refl _)

end FusionFieldTheory.Handles
