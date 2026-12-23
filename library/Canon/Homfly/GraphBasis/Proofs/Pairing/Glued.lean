/-
The standard filling and closing glued to the picture of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Closing
import Canon.Homfly.GraphBasis.Proofs.Pairing.Filling
import Canon.Homfly.GraphBasis.Proofs.Pairing.GluedCurves
import Canon.Homfly.GraphBasis.Proofs.Pairing.Picture

/-!
# The filling and the closing glued to the picture

In space the two halves of a leg meet in one point of the surface, at its mark, and are elsewhere
off the surface, as are the loops and the hooks.  So the standard filling and closing glue on the
three-sphere to the picture, with a weight that does not depend on the colours.

## Main results

* `SkeinStructure.GraphBasis.Pairing.curveFigure_picture`: the curves of the picture.
* `SkeinStructure.GraphBasis.Pairing.exists_weight_isGluing_picture`: the gluing.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR
open DGGPR.Spanning (rowObj)
open DGGPR.StateSpace.SphereGluing (near)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {G n : ℕ}

/-- Two points with vectors of space are equal when their parts are. -/
theorem sigma_eq {C : Type*} {x y : ℝ × ℝ × ℝ} {v w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (h : x = y) (h' : v = w) :
    (⟨x, v⟩ : Σ x : ℝ × ℝ × ℝ,
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) = ⟨y, w⟩ :=
  Sigma.ext h (heq_of_eq h')

/-! ### The surface in space -/

/-- A point of the surface is in the handlebody and not inside. -/
theorem surface_mem {p : ℝ × ℝ × ℝ}
    (hp : p ∈ range (Model.toSpace G ∘ (Model.bordism G).outEnd)) :
    p ∈ Model.solid G ∧ p ∉ Model.openSolid G := by
  obtain ⟨x, rfl⟩ := hp
  refine ⟨(Model.range_toSpace G).le (mem_range_self _), ?_⟩
  have e : Model.toSpace G ((Model.bordism G).outEnd x) = Model.bicollar G (0, x) := by
    refine (Model.toSpace_outCollar G _ x).trans ?_
    rw [Model.bicollar, show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) by simp [Manifold.halfLineMk]]
    simp
  show Model.toSpace G _ ∉ _
  rw [e]
  exact Model.bicollar_zero_notMem G x

/-- The two halves of a leg meet on the surface. -/
theorem lowerLeg_one_mem_surface (i : Fin n) :
    lowerLeg G n i 1 ∈ range (Model.toSpace G ∘ (Model.bordism G).outEnd) := by
  refine ⟨Model.sheetPoint G (markSite G n i).1, ?_⟩
  refine (Model.toSpace_outCollar_sheetPoint G (markSite G n i).2 le_rfl).trans ?_
  rw [lowerLeg_of_ge i (by norm_num : (3 / 4 : ℝ) ≤ 1)]
  simp [markSite, sheetHeight, Canon.DoubleModel.collarLevel_zero]

/-- A leg of the filling ends off the open handlebody. -/
theorem lowerCurve_notMem_openSolid (i : Fin n) :
    lowerCurve G n (Fin.castAdd G i) 1 ∉ Model.openSolid G := by
  simp only [lowerCurve, Fin.addCases_left]
  exact (surface_mem (lowerLeg_one_mem_surface i)).2

/-- Apart from the ends of its legs the filling is off the surface. -/
theorem lowerCurve_notMem_surface (r : Fin (n + G)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ i, r = Fin.castAdd G i → s ≠ 1) :
    lowerCurve G n r s ∉ range (Model.toSpace G ∘ (Model.bordism G).outEnd) := by
  obtain ⟨hf, -, -, hz | ⟨i, hr, hs'⟩⟩ := lowerCurve_mem G n r hs
  · exact fun hp => (surface_mem hp).2 (Model.mem_openSolid_of_abs_lt G hf
      (show |(lowerCurve G n r s).2.2| < _ from (abs_of_nonneg hz.1).trans_lt hz.2))
  · exact absurd hs' (h i hr)

/-- Apart from the starts of its legs the closing is off the surface. -/
theorem upperCurve_notMem_surface (r : Fin (n + G)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ i, r = Fin.castAdd G i → s ≠ 0) :
    upperCurve G n r s ∉ range (Model.toSpace G ∘ (Model.bordism G).outEnd) := by
  refine fun hp => ?_
  have hsolid := (surface_mem hp).1
  induction r using Fin.addCases with
  | left i =>
    simp only [upperCurve, Fin.addCases_left] at hsolid
    exact upperLeg_notMem_solid G n i ⟨lt_of_le_of_ne hs.1 (h i rfl).symm, hs.2⟩ hsolid
  | right j =>
    simp only [upperCurve, Fin.addCases_right] at hsolid
    exact hook_notMem_solid G n j hs hsolid

/-! ### The curves -/

variable (G n) in
/-- The parameters of the lower half that are off the surface. -/
def lowerTimes : Fin (n + G) → Set ℝ := Fin.addCases (fun _ => Ico 0 1) fun _ => Icc 0 1

variable (G n) in
/-- The parameters of the upper half that are off the surface. -/
def upperTimes : Fin (n + G) → Set ℝ := Fin.addCases (fun _ => Ioc 0 1) fun _ => Icc 0 1

variable (G n) in
/-- The parameters of the picture that are off the surface. -/
def pictureTimes : Fin (n + (G + G)) → Set ℝ :=
  pictureCases n G (fun _ => Icc 0 1 \ {1 / 2}) (fun _ => Icc 0 1) (fun _ => Icc 0 1)

variable {C : Type u}

/-- **The curves of the picture** off the surface are those of the two halves. -/
theorem curveFigure_picture (dir : Fin n → Bool) (col : Fin n → C) (l m : Fin G → C) :
    curveFigure (pictureCurve G n) (pictureNormal G n)
        (pictureCases n G dir (fun _ => false) (fun _ => false))
        (pictureCases n G col l m) (pictureTimes G n) =
      curveFigure (lowerCurve G n) (lowerCurveNormal G n) (Fin.addCases dir fun _ => false)
          (Fin.addCases col l) (lowerTimes G n) ∪
        curveFigure (upperCurve G n) (upperNormal G n) (Fin.addCases dir fun _ => false)
          (Fin.addCases col m) (upperTimes G n) := by
  have hH := sheetHeight_pos G
  have hlow : ∀ (i : Fin n) {u : ℝ}, u < 9 / 16 → ∀ a b c : ℝ, ∀ e : Bool, ∀ x : C,
      (⟨joinedLeg G n i u, ((a * outward e) • deriv (joinedLeg G n i) u : ℝ × ℝ × ℝ),
        (b • joinedLegNormal G u + c • deriv (joinedLeg G n i) u : ℝ × ℝ × ℝ), x⟩ :
        Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) =
      ⟨lowerLeg G n i (2 * u),
        ((a * 2 * outward e) • deriv (lowerLeg G n i) (2 * u) : ℝ × ℝ × ℝ),
        (b • lowerLegNormal G (2 * u) + (c * 2) • deriv (lowerLeg G n i) (2 * u) : ℝ × ℝ × ℝ),
        x⟩ := fun i u hu a b c e x => sigma_eq (joinedLeg_of_lt i hu).1 (by
      rw [deriv_joinedLeg_lower i hu, (joinedLeg_of_lt (G := G) i hu).2, smul_smul, smul_smul,
        mul_right_comm a 2]
      rfl)
  have hup : ∀ (i : Fin n) {u : ℝ}, 3 / 8 < u → ∀ a b c : ℝ, ∀ e : Bool, ∀ x : C,
      (⟨joinedLeg G n i u, ((a * outward e) • deriv (joinedLeg G n i) u : ℝ × ℝ × ℝ),
        (b • joinedLegNormal G u + c • deriv (joinedLeg G n i) u : ℝ × ℝ × ℝ), x⟩ :
        Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) =
      ⟨upperLeg G n i (2 * u - 1),
        ((a * 2 * outward e) • deriv (upperLeg G n i) (2 * u - 1) : ℝ × ℝ × ℝ),
        ((b * sheetHeight G) • ((sheetHeight G)⁻¹ • upperLegNormal G (2 * u - 1)) +
          (c * 2) • deriv (upperLeg G n i) (2 * u - 1) : ℝ × ℝ × ℝ),
        x⟩ := fun i u hu a b c e x => sigma_eq (joinedLeg_of_gt i hu).1 (by
      rw [deriv_joinedLeg_upper i hu, (joinedLeg_of_gt (G := G) i hu).2, smul_smul, smul_smul,
        smul_smul, mul_right_comm a 2, mul_assoc b, mul_inv_cancel₀ hH.ne', mul_one]
      rfl)
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    induction r using pictureRibbon_cases with
    | hleg i =>
      simp only [pictureTimes, pictureCases_leg] at hs
      obtain ⟨hs, hne⟩ := hs
      rcases lt_or_gt_of_ne (show s ≠ 1 / 2 from hne) with h | h
      · refine Or.inl ⟨Fin.castAdd G i, 2 * s, ?_, a * 2, by positivity, b, hb, c * 2, ?_⟩
        · simp only [lowerTimes, Fin.addCases_left]
          exact ⟨by linarith [hs.1], by linarith⟩
        simp only [pictureCurve_leg, pictureNormal_leg, pictureCases_leg, lowerCurve,
          lowerCurveNormal, Fin.addCases_left]
        exact (sigma_eq (by rw [pictureCurve_leg]) rfl).trans
          ((hlow i (by linarith) a b c (dir i) (col i)).trans (sigma_eq (by simp) rfl))
      · refine Or.inr ⟨Fin.castAdd G i, 2 * s - 1, ?_, a * 2, by positivity,
          b * sheetHeight G, mul_pos hb hH, c * 2, ?_⟩
        · simp only [upperTimes, Fin.addCases_left]
          exact ⟨by linarith, by linarith [hs.2]⟩
        simp only [pictureCurve_leg, pictureNormal_leg, pictureCases_leg, upperCurve,
          upperNormal, Fin.addCases_left]
        exact (sigma_eq (by rw [pictureCurve_leg]) rfl).trans
          ((hup i (by linarith) a b c (dir i) (col i)).trans (sigma_eq (by simp) rfl))
    | hloop j =>
      simp only [pictureTimes, pictureCases_loop] at hs
      refine Or.inl ⟨Fin.natAdd n j, s, ?_, a, ha, b, hb, c, ?_⟩
      · simpa only [lowerTimes, Fin.addCases_right] using hs
      simp only [pictureCurve_loop, pictureNormal_loop, pictureCases_loop, lowerCurve,
        lowerCurveNormal, Fin.addCases_right]
      exact sigma_eq (by simp [pictureCurve_loop]) rfl
    | hhook j =>
      simp only [pictureTimes, pictureCases_hook] at hs
      refine Or.inr ⟨Fin.natAdd n j, s, ?_, a, ha, b, hb, c, ?_⟩
      · simpa only [upperTimes, Fin.addCases_right] using hs
      simp only [pictureCurve_hook, pictureNormal_hook, pictureCases_hook, upperCurve,
        upperNormal, Fin.addCases_right]
      exact sigma_eq (by simp [pictureCurve_hook]) rfl
  · rintro (⟨r, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨r, s, hs, a, ha, b, hb, c, rfl⟩)
    · induction r using Fin.addCases with
      | left i =>
        simp only [lowerTimes, Fin.addCases_left] at hs
        have h : s / 2 < 9 / 16 := by linarith [hs.2]
        refine ⟨pictureLeg n G i, s / 2, ?_, a / 2, by positivity, b, hb, c / 2, ?_⟩
        · simp only [pictureTimes, pictureCases_leg]
          exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
            fun e => by simp only [mem_singleton_iff] at e; linarith [hs.2]⟩
        simp only [pictureCurve_leg, pictureNormal_leg, pictureCases_leg, lowerCurve,
          lowerCurveNormal, Fin.addCases_left]
        have e := hlow i h (a / 2) b (c / 2) (dir i) (col i)
        rw [div_mul_cancel₀ _ (two_ne_zero (α := ℝ)),
          div_mul_cancel₀ _ (two_ne_zero (α := ℝ)), mul_div_cancel₀ s (two_ne_zero (α := ℝ))] at e
        exact (sigma_eq (by simp) rfl).trans
          (e.symm.trans (sigma_eq (by rw [pictureCurve_leg]) rfl))
      | right j =>
        simp only [lowerTimes, Fin.addCases_right] at hs
        refine ⟨pictureLoop n G j, s, ?_, a, ha, b, hb, c, ?_⟩
        · simpa only [pictureTimes, pictureCases_loop] using hs
        simp only [pictureCurve_loop, pictureNormal_loop, pictureCases_loop, lowerCurve,
          lowerCurveNormal, Fin.addCases_right]
        exact sigma_eq (by simp [pictureCurve_loop]) rfl
    · induction r using Fin.addCases with
      | left i =>
        simp only [upperTimes, Fin.addCases_left] at hs
        have h : 3 / 8 < (s + 1) / 2 := by linarith [hs.1]
        refine ⟨pictureLeg n G i, (s + 1) / 2, ?_, a / 2, by positivity,
          b / sheetHeight G, div_pos hb hH, c / 2, ?_⟩
        · simp only [pictureTimes, pictureCases_leg]
          exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
            fun e => by simp only [mem_singleton_iff] at e; linarith [hs.1]⟩
        simp only [pictureCurve_leg, pictureNormal_leg, pictureCases_leg, upperCurve,
          upperNormal, Fin.addCases_left]
        have e := hup i h (a / 2) (b / sheetHeight G) (c / 2) (dir i) (col i)
        rw [div_mul_cancel₀ _ (two_ne_zero (α := ℝ)),
          div_mul_cancel₀ _ (two_ne_zero (α := ℝ)), div_mul_cancel₀ _ hH.ne',
          mul_div_cancel₀ (s + 1) (two_ne_zero (α := ℝ)), add_sub_cancel_right] at e
        exact (sigma_eq (by simp) rfl).trans
          (e.symm.trans (sigma_eq (by rw [pictureCurve_leg]) rfl))
      | right j =>
        simp only [upperTimes, Fin.addCases_right] at hs
        refine ⟨pictureHook n G j, s, ?_, a, ha, b, hb, c, ?_⟩
        · simpa only [pictureTimes, pictureCases_hook] using hs
        simp only [pictureCurve_hook, pictureNormal_hook, pictureCases_hook, upperCurve,
          upperNormal, Fin.addCases_right]
        exact sigma_eq (by simp [pictureCurve_hook]) rfl

/-! ### Supports and coupons -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a drawing read through a chart. -/
theorem image_support_eq {A B : Boundary C} (D : Diagram A B) {α : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {γ : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r s, α (D.strand r s) = γ r s)
    (hκ : ∀ b, ∀ q ∈ unitSquare, α (D.plaque b q) = κ b q) :
    α '' D.support = (⋃ r, γ r '' Icc 0 1) ∪ ⋃ b, κ b '' unitSquare := by
  rw [Diagram.support, image_union, image_iUnion, image_iUnion]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun r => ?_) (iUnion_congr fun b => ?_)
  · rw [image_image]; exact image_congr fun s _ => hγ r s
  · rw [image_image]; exact image_congr fun q hq => hκ b q hq

/-- The coupons of a drawing read through a chart. -/
theorem image_coupons_eq {A B : Boundary C} (D : Diagram A B) {α : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ b, ∀ q ∈ unitSquare, α (D.plaque b q) = κ b q)
    (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) α (S, D.figure.2)).2 = {w | ∃ b,
      w.2 = Arrow.mk (D.colouring.coupon b) ∧
        IsSameCoupon (unitSquare.domRestrict (κ b)) w.1} := by
  have e : ∀ b, α ∘ unitSquare.domRestrict (D.plaque b) = unitSquare.domRestrict (κ b) :=
    fun b => funext fun q => hκ b q.1 q.2
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨b, rfl⟩, hw, hs⟩
    exact ⟨b, hw, e b ▸ hs⟩
  · rintro ⟨b, hw, hs⟩
    exact ⟨_, ⟨b, rfl⟩, hw, (e b).symm ▸ hs⟩

variable {row : List (C × Bool)} {l m : Fin G → C}
  (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the curves of the picture are those of the two halves. -/
theorem iUnion_pictureCurve :
    ⋃ r, pictureCurve G n r '' Icc 0 1 =
      (⋃ r, lowerCurve G n r '' Icc 0 1) ∪ ⋃ r, upperCurve G n r '' Icc 0 1 := by
  refine Set.ext fun p => ?_
  simp only [mem_union, mem_iUnion, mem_image]
  constructor
  · rintro ⟨r, s, hs, rfl⟩
    induction r using pictureRibbon_cases with
    | hleg i =>
      rw [pictureCurve_leg]
      rcases le_or_gt s (1 / 2) with h | h
      · exact Or.inl ⟨Fin.castAdd G i, 2 * s, ⟨by linarith [hs.1], by linarith⟩, by
          simp [lowerCurve, (joinedLeg_of_lt (G := G) i (show s < 9 / 16 by linarith)).1]⟩
      · exact Or.inr ⟨Fin.castAdd G i, 2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by
          simp [upperCurve, (joinedLeg_of_gt (G := G) i (show 3 / 8 < s by linarith)).1]⟩
    | hloop j => exact Or.inl ⟨Fin.natAdd n j, s, hs, by simp [lowerCurve, pictureCurve_loop]⟩
    | hhook j => exact Or.inr ⟨Fin.natAdd n j, s, hs, by simp [upperCurve, pictureCurve_hook]⟩
  · rintro (⟨r, s, hs, rfl⟩ | ⟨r, s, hs, rfl⟩) <;> induction r using Fin.addCases with
    | left i => ?_
    | right j => ?_
    · refine ⟨pictureLeg n G i, s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [pictureCurve_leg, (joinedLeg_of_lt i (show s / 2 < 9 / 16 by linarith [hs.2])).1]
      simp [lowerCurve, mul_div_cancel₀]
    · exact ⟨pictureLoop n G j, s, hs, by simp [lowerCurve, pictureCurve_loop]⟩
    · refine ⟨pictureLeg n G i, (s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [pictureCurve_leg, (joinedLeg_of_gt i (show 3 / 8 < (s + 1) / 2 by linarith [hs.1])).1]
      simp [upperCurve, mul_div_cancel₀]
    · exact ⟨pictureHook n G j, s, hs, by simp [upperCurve, pictureCurve_hook]⟩

/-- The strands of the filling read in space, off the surface. -/
theorem strands_lowerDiagram :
    (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (lowerChart G)
        ({z ∈ (lowerDiagram φ).figure.1 | z.1 ∈ openCube}, (lowerDiagram φ).figure.2)).1 =
      curveFigure (lowerCurve G row.length) (lowerCurveNormal G row.length)
        (Fin.addCases (fun i => (row.get i).2) fun _ => false) (lowerColour row l)
        (lowerTimes G row.length) := by
  have hd : Differentiable ℝ (lowerChart G) :=
    (Model.contDiff_shearMap G _ _ _ (contDiff_lowerLift G)).differentiable (by simp)
  refine image_strands_eq_curveFigure (lowerDiagram φ) hd
    (lowerChart_lowerStrand G row.length) (fun r s => ?_) openCube (fun r s => ?_) _
  · obtain ⟨k, hk, h⟩ := fderiv_lowerChart_framing G row.length r
    exact ⟨k, hk, h s⟩
  constructor
  · rintro ⟨hs, hc⟩
    induction r using Fin.addCases with
    | left i =>
      simp only [lowerTimes, Fin.addCases_left]
      refine ⟨hs.1, lt_of_le_of_ne hs.2 fun h => ?_⟩
      subst h
      have hp : lowerStrand G row.length (Fin.castAdd G i) 1 ∈ (lowerDiagram φ).support :=
        Or.inl (mem_iUnion.2 ⟨Fin.castAdd G i, 1, hs, rfl⟩)
      have hm : lowerChart G (lowerStrand G row.length (Fin.castAdd G i) 1) ∈ Model.openSolid G :=
        (isFillingShear_lowerDiagram φ).mem_openSolid _ ⟨hp, hc⟩
      rw [lowerChart_lowerStrand] at hm
      exact lowerCurve_notMem_openSolid i hm
    | right j => simpa only [lowerTimes, Fin.addCases_right] using hs
  · intro hs
    induction r using Fin.addCases with
    | left i =>
      simp only [lowerTimes, Fin.addCases_left] at hs
      refine ⟨Ico_subset_Icc_self hs, (lowerDiagram φ).strand_mem_openCube _ s
        (Ico_subset_Icc_self hs) fun e he => ?_⟩
      obtain ⟨i', hi⟩ := (isFree_lowerGraph_iff _).1 he
      obtain ⟨-, rfl⟩ := Prod.mk.inj hi
      simpa [level] using hs.2.ne
    | right j =>
      simp only [lowerTimes, Fin.addCases_right] at hs
      refine ⟨hs, (lowerDiagram φ).strand_mem_openCube _ s hs fun e he => ?_⟩
      obtain ⟨i', hi⟩ := (isFree_lowerGraph_iff _).1 he
      exact absurd (Prod.mk.inj hi).1.symm
        (DGGPR.StateSpace.Handlebody.castAdd_ne_natAdd i' j)

/-- The strands of the closing read in space, off the surface. -/
theorem strands_upperDiagram :
    (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ)
        (closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G))
        ({z ∈ (upperDiagram G row m ψ).figure.1 | z.1 ∈ openCube},
          (upperDiagram G row m ψ).figure.2)).1 =
      curveFigure (upperCurve G row.length) (upperNormal G row.length)
        (Fin.addCases (fun i => (row.get i).2) fun _ => false)
        (Fin.addCases (fun i => (row.get i).1) m) (upperTimes G row.length) := by
  have hd : Differentiable ℝ
      (closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G)) :=
    (contDiff_closingShear (isClosingShear_upperDiagram G row m ψ).contDiff).differentiable
      (by simp)
  refine image_strands_eq_curveFigure (upperDiagram G row m ψ) hd
    (fun r s => (closingShear_upperDiagram G row m ψ r s).1)
    (fun r s => ⟨1, one_pos, by rw [(closingShear_upperDiagram G row m ψ r s).2.2, one_smul]⟩)
    openCube (fun r s => ?_) _
  constructor
  · rintro ⟨hs, hc⟩
    induction r using Fin.addCases with
    | left i =>
      simp only [upperTimes, Fin.addCases_left]
      refine ⟨lt_of_le_of_ne hs.1 fun h => ?_, hs.2⟩
      subst h
      have := hc.2.1
      simp [upperDiagram, upperCurve, closingRead_upperLeg_zero] at this
    | right j => simpa only [upperTimes, Fin.addCases_right] using hs
  · intro hs
    induction r using Fin.addCases with
    | left i =>
      simp only [upperTimes, Fin.addCases_left] at hs
      refine ⟨Ioc_subset_Icc_self hs, (upperDiagram G row m ψ).strand_mem_openCube _ s
        (Ioc_subset_Icc_self hs) fun e he => ?_⟩
      obtain ⟨i', hi⟩ := (isFree_upperGraph_iff G row _).1 he
      obtain ⟨-, rfl⟩ := Prod.mk.inj hi
      simpa [level] using hs.1.ne'
    | right j =>
      simp only [upperTimes, Fin.addCases_right] at hs
      refine ⟨hs, (upperDiagram G row m ψ).strand_mem_openCube _ s hs fun e he => ?_⟩
      obtain ⟨i', hi⟩ := (isFree_upperGraph_iff G row _).1 he
      exact absurd (Prod.mk.inj hi).1.symm
        (DGGPR.StateSpace.Handlebody.castAdd_ne_natAdd i' j)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The parameters of the picture off the surface. -/
theorem pictureTimes_iff (r : Fin (n + (G + G))) (s : ℝ) :
    s ∈ Icc (0 : ℝ) 1 ∧ pictureCurve G n r s ∉
        range (Model.toSpace G ∘ (Model.bordism G).outEnd) ↔
      s ∈ pictureTimes G n r := by
  induction r using pictureRibbon_cases with
  | hleg i =>
    simp only [pictureTimes, pictureCases_leg, pictureCurve_leg]
    refine and_congr_right fun hs => ?_
    rw [mem_singleton_iff]
    rcases lt_trichotomy s (1 / 2) with h | h | h
    · refine iff_of_true ?_ h.ne
      rw [(joinedLeg_of_lt i (show s < 9 / 16 by linarith)).1]
      have := lowerCurve_notMem_surface (G := G) (Fin.castAdd G i)
        (s := 2 * s) ⟨by linarith [hs.1], by linarith⟩ fun _ _ => by linarith
      simp only [lowerCurve, Fin.addCases_left] at this
      exact this
    · subst h
      refine iff_of_false (not_not_intro ?_) (not_not_intro rfl)
      rw [(joinedLeg_of_lt i (show (1 / 2 : ℝ) < 9 / 16 by norm_num)).1,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact lowerLeg_one_mem_surface i
    · refine iff_of_true ?_ h.ne'
      rw [(joinedLeg_of_gt i (show 3 / 8 < s by linarith)).1]
      have := upperCurve_notMem_surface (G := G) (Fin.castAdd G i)
        (s := 2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ fun _ _ => by linarith
      simp only [upperCurve, Fin.addCases_left] at this
      exact this
  | hloop j =>
    simp only [pictureTimes, pictureCases_loop, pictureCurve_loop]
    refine ⟨And.left, fun hs => ⟨hs, ?_⟩⟩
    have := lowerCurve_notMem_surface (G := G) (Fin.natAdd n j) hs
      fun i h => absurd h.symm (DGGPR.StateSpace.Handlebody.castAdd_ne_natAdd i j)
    simp only [lowerCurve, Fin.addCases_right] at this
    exact this
  | hhook j =>
    simp only [pictureTimes, pictureCases_hook, pictureCurve_hook]
    refine ⟨And.left, fun hs => ⟨hs, ?_⟩⟩
    have := upperCurve_notMem_surface (G := G) (Fin.natAdd n j) hs
      fun i h => absurd h.symm (DGGPR.StateSpace.Handlebody.castAdd_ne_natAdd i j)
    simp only [upperCurve, Fin.addCases_right] at this
    exact this

/-- **The standard filling and closing glue to the picture**, with one weight for all colours. -/
theorem exists_weight_isGluing_picture (L : Model.Lagrangian G) (row : List (C × Bool)) :
    ∃ w : ℤ, ∀ (l m : Fin G → C) (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l))
      (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
      ∃ X : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
          (S' := (DecoratedSurface.empty : DecoratedSurface C)) (BordismB.sphere 2),
        (lowerFilling L row l φ).IsGluing (upperClosing G row m ψ L)
            ⟨BordismB.sphere 2, X, w⟩ ∧
          X.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near
            (pictureDrawing G row l m φ ψ c hc).graph.figure := by
  obtain ⟨w, hw⟩ := exists_weight_isGluing (v := markVector) (row := row.get) L
    (injective_markSite G row.length)
  refine ⟨w, fun l m φ ψ c hc => ?_⟩
  have hne : ∀ {A B : Boundary C} (D : Diagram A B) (b : Fin D.graph.coupons),
      (D.support ∩ openCube).Nonempty := fun D b =>
    ⟨D.plaque b 0, Or.inr (mem_iUnion.2 ⟨b, mem_image_of_mem _
      (show (0 : ℝ × ℝ) ∈ unitSquare from ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)⟩),
      D.plaque_mem_openCube b 0 ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
  let D := pictureDiagram G row l m φ ψ c hc
  have hplaque : ∀ b q, q ∈ unitSquare → tiltSpace G c (D.plaque b q) = pictureSquare G b q :=
    fun b q _ => tiltSpace_pictureDiagram_plaque row l m φ ψ hc b q
  refine hw (isFillingShear_lowerDiagram φ) (isClosingShear_upperDiagram G row m ψ)
    (hne _ (0 : Fin 1)) (hne _ (0 : Fin 1)) (pictureDrawing G row l m φ ψ c hc).graph ?_ ?_ ?_
  · rw [InManifold.Drawing.support_graph]
    refine (image_support_eq D (fun r s => (tiltSpace_pictureDiagram row l m φ ψ hc r s).1)
      hplaque).trans ?_
    rw [image_support_eq (lowerDiagram φ) (lowerChart_lowerStrand G row.length)
        (κ := fun _ => lowerSquare G) fun _ q hq => lowerChart_lowerPlaque G hq,
      image_support_eq (upperDiagram G row m ψ)
        (fun r s => (closingShear_upperDiagram G row m ψ r s).1) (κ := fun _ => upperSquare G)
        fun _ q _ => closingShear_closingRead G _]
    show (⋃ r, pictureCurve G row.length r '' _) ∪ (⋃ b : Fin 2, pictureSquare G b '' _) = _
    rw [iUnion_pictureCurve, show (⋃ b : Fin 2, pictureSquare G b '' unitSquare) =
        lowerSquare G '' unitSquare ∪ upperSquare G '' unitSquare from Set.ext fun p => by
      simp [Fin.exists_fin_two, pictureSquare_zero, pictureSquare_one]]
    show _ = ((⋃ r, lowerCurve G row.length r '' Icc 0 1) ∪
        ⋃ _ : Fin 1, lowerSquare G '' unitSquare) ∪
      ((⋃ r, upperCurve G row.length r '' Icc 0 1) ∪ ⋃ _ : Fin 1, upperSquare G '' unitSquare)
    rw [iUnion_const, iUnion_const]
    exact union_union_union_comm _ _ _ _
  · rw [strands_lowerDiagram, strands_upperDiagram]
    unfold lowerColour
    rw [← curveFigure_picture]
    have h := image_strands_eq_curveFigure D
      ((contDiff_tiltSpace G c).differentiable (by simp))
      (fun r s => (tiltSpace_pictureDiagram row l m φ ψ hc r s).1)
      (fun r s => ⟨1, one_pos, by
        rw [(tiltSpace_pictureDiagram row l m φ ψ hc r s).2.2, one_smul]⟩)
      (tiltSpace G c ⁻¹' (range (Model.toSpace G ∘ (Model.bordism G).outEnd))ᶜ)
      (ν := pictureNormal G row.length) (S := pictureTimes G row.length) (fun r s => ?_) D.figure.2
    · refine Eq.trans ?_ h
      show {z | z ∈ (fun z => _) '' D.figure.1 ∧ _} = (fun z => _) '' {z | _}
      refine Set.ext fun z => ⟨?_, ?_⟩
      · rintro ⟨⟨y, hy, rfl⟩, hn⟩
        exact ⟨y, ⟨hy, hn⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hn⟩
    · show _ ∧ tiltSpace G c (tiltCube G c (pictureCurve G row.length r s)) ∉ _ ↔ _
      rw [tiltSpace_tiltCube]
      exact pictureTimes_iff r s
  · show (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tiltSpace G c) (D.figure.1, D.figure.2)).2 = _
    rw [image_coupons_eq D hplaque,
      image_coupons_eq (lowerDiagram φ) (κ := fun _ => lowerSquare G)
        fun _ q hq => lowerChart_lowerPlaque G hq,
      image_coupons_eq (upperDiagram G row m ψ) (κ := fun _ => upperSquare G)
        fun _ q _ => closingShear_closingRead G _]
    refine Set.ext fun w => ?_
    have h0 : Arrow.mk (D.colouring.coupon (0 : Fin 2)) = Arrow.mk φ :=
      arrow_pictureColouring_lower row l m φ ψ
    have h1 : Arrow.mk (D.colouring.coupon (1 : Fin 2)) = Arrow.mk ψ :=
      arrow_pictureColouring_upper row l m φ ψ
    constructor
    · rintro ⟨b, hb, hs⟩
      obtain rfl | rfl : b = (0 : Fin 2) ∨ b = (1 : Fin 2) :=
        (Fin.forall_fin_two (p := fun b : Fin 2 => b = 0 ∨ b = 1)).2 ⟨Or.inl rfl, Or.inr rfl⟩ b
      · rw [pictureSquare_zero] at hs
        exact Or.inl ⟨(0 : Fin 1), (hb.trans h0).trans (arrow_lowerColouring φ _).symm, hs⟩
      · rw [pictureSquare_one] at hs
        exact Or.inr ⟨(0 : Fin 1),
          (hb.trans h1).trans (arrow_upperColouring G row m ψ _).symm, hs⟩
    · rintro (⟨b, hb, hs⟩ | ⟨b, hb, hs⟩)
      · exact ⟨(0 : Fin 2), (hb.trans (arrow_lowerColouring φ b)).trans h0.symm,
          pictureSquare_zero (G := G) ▸ hs⟩
      · exact ⟨(1 : Fin 2), (hb.trans (arrow_upperColouring G row m ψ b)).trans h1.symm,
          pictureSquare_one (G := G) ▸ hs⟩

end SkeinStructure.GraphBasis.Pairing

end
