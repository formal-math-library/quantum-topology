/-
A fold, with the parameter of the segment changed to that of a folded product.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Model.Build

/-!
# Folds in the parameter of a folded product

A fold takes the quarters of the unit segment over the near end to side, end and side.  A folded
product takes the segments `[-1, 0]`, `[0, 1]` and `[1, 2]` there.  A piecewise affine change of
the parameter carries the one to the other.  The statements are written out on points, so that
they speak of any notion of a folded product with these clauses.

## Main results

* `BordismPresentation.Model.exists_foldedProduct_of_fold`: a fold gives the map of a folded
  product from the cylinder.
* `BordismPresentation.Model.exists_foldedProduct_timeReverse`: read backwards in time it gives
  that of a folded product towards the cylinder.
* `BordismPresentation.Model.isFoldMap_timeReverse`: a cofold read backwards is a fold of the
  reversed surface.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism CategoryTheory
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Model

/-- The origin of the half-line is the only point with coordinate zero. -/
theorem eq_zero_of_coord_eq_zero {t : EuclideanHalfSpace 1} (h : t.1 0 = 0) :
    t = halfLineMk 0 :=
  Manifold.halfLine_ext (h.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)

/-- The coordinate of the origin of the half-line. -/
theorem coord_halfLineMk_zero : (halfLineMk 0).1 0 = 0 :=
  Manifold.halfLineCoord_mk_of_nonneg le_rfl

/-- The origin of the half-line. -/
theorem halfLineMk_zero_eq : halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
  (eq_zero_of_coord_eq_zero rfl).symm

/-- The piecewise affine change of parameter from `[-1, 2]` to the segment, sending `[-1, 0]`,
`[0, 1]` and `[1, 2]` to the first quarter, the middle half and the last quarter. -/
def foldParam (t : ℝ) : Icc (0 : ℝ) 1 :=
  projIcc (0 : ℝ) 1 zero_le_one ((1 + t + max 0 (min t 1)) / 4)

/-- The change of parameter is continuous. -/
theorem continuous_foldParam : Continuous foldParam :=
  continuous_projIcc.comp (by fun_prop)

/-- The value of the change of parameter on `[-1, 2]`. -/
theorem coe_foldParam {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) :
    (foldParam t : ℝ) = (1 + t + max 0 (min t 1)) / 4 := by
  rw [foldParam, projIcc_of_mem]
  rcases le_total t 0 with h | h
  · rw [max_eq_left ((min_le_left _ _).trans h)]
    constructor <;> linarith [ht.1, ht.2]
  rcases le_total t 1 with h' | h'
  · rw [min_eq_left h', max_eq_right h]
    constructor <;> linarith
  · rw [min_eq_right h', max_eq_right zero_le_one]
    constructor <;> linarith [ht.2]

/-- The first segment goes to the first quarter, backwards from `0`. -/
theorem foldParam_neg (v : Icc (0 : ℝ) 1) : foldParam (-(v : ℝ)) = Fold.downArm v := by
  refine Subtype.ext ((coe_foldParam ⟨by linarith [v.2.2], by linarith [v.2.1]⟩).trans ?_)
  rw [min_eq_left (by linarith [v.2.1]), max_eq_left (by linarith [v.2.1])]
  change _ = (1 - (v : ℝ)) / 4
  ring

/-- The middle segment goes to the middle half. -/
theorem foldParam_coe (v : Icc (0 : ℝ) 1) : foldParam v = Fold.bottomArm v := by
  refine Subtype.ext ((coe_foldParam ⟨by linarith [v.2.1], by linarith [v.2.2]⟩).trans ?_)
  rw [min_eq_left v.2.2, max_eq_right v.2.1]
  change _ = 1 / 4 + (v : ℝ) / 2
  ring

/-- The last segment goes to the last quarter. -/
theorem foldParam_one_add (v : Icc (0 : ℝ) 1) : foldParam (1 + v) = Fold.upArm v := by
  refine Subtype.ext ((coe_foldParam ⟨by linarith [v.2.1], by linarith [v.2.2]⟩).trans ?_)
  rw [min_eq_right (by linarith [v.2.1]), max_eq_right zero_le_one]
  change _ = (3 + (v : ℝ)) / 4
  ring

/-- The start of the parameter. -/
theorem foldParam_left : foldParam (-1) = Fold.left := by
  simpa [Fold.downArm, Fold.left] using foldParam_neg ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- The end of the parameter. -/
theorem foldParam_right : foldParam 2 = Fold.right := by
  refine Subtype.ext ((coe_foldParam ⟨by norm_num, le_rfl⟩).trans ?_)
  norm_num [Fold.right]

/-- The change of parameter is a bijection from the open interval to the open segment. -/
theorem bijOn_foldParam :
    BijOn foldParam (Ioo (-1) 2) {u | u ≠ Fold.left ∧ u ≠ Fold.right} := by
  have hmono : StrictMonoOn (fun t => (foldParam t : ℝ)) (Icc (-1) 2) := fun a ha b hb hab => by
    simp only [coe_foldParam ha, coe_foldParam hb]
    have := max_le_max (le_refl (0 : ℝ)) (min_le_min hab.le (le_refl (1 : ℝ)))
    linarith
  refine ⟨fun t ht => ?_, fun a ha b hb hab => hmono.injOn (Ioo_subset_Icc_self ha)
    (Ioo_subset_Icc_self hb) (congrArg Subtype.val hab), fun u hu => ?_⟩
  · have h1 := hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self ht) ht.1
    have h2 := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by norm_num)) ht.2
    exact ⟨fun e => h1.ne (congrArg Subtype.val (foldParam_left.trans e.symm)),
      fun e => h2.ne (congrArg Subtype.val (e.trans foldParam_right.symm))⟩
  · have hsub := intermediate_value_Icc (show (-1 : ℝ) ≤ 2 by norm_num)
      (continuous_subtype_val.comp continuous_foldParam).continuousOn
    obtain ⟨t, ht, htu⟩ := hsub (show (u : ℝ) ∈ Icc _ _ by
      simp only [comp_apply, foldParam_left, foldParam_right]; exact u.2)
    have e : foldParam t = u := Subtype.ext htu
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, e⟩
    · rintro rfl
      exact hu.1 (e.symm.trans foldParam_left)
    · rintro rfl
      exact hu.2 (e.symm.trans foldParam_right)

variable {X Y : ClosedOrientedManifold 1} {S : BordismB X Y} {S' : BordismB Y X}
  {r : S.carrier → S'.carrier}

/-- Every point of the segment lies on one of the three arms. -/
theorem exists_arm (u : Icc (0 : ℝ) 1) :
    ∃ v, u = Fold.downArm v ∨ u = Fold.bottomArm v ∨ u = Fold.upArm v := by
  obtain ⟨h0, h1⟩ := u.2
  rcases le_total (u : ℝ) (1 / 4) with h | h
  · exact ⟨⟨1 - 4 * u, by linarith, by linarith⟩, Or.inl (Subtype.ext (by simp [Fold.downArm]))⟩
  rcases le_total (u : ℝ) (3 / 4) with h' | h'
  · exact ⟨⟨2 * u - 1 / 2, by linarith, by linarith⟩,
      Or.inr (Or.inl (Subtype.ext (by simp [Fold.bottomArm]; ring)))⟩
  · exact ⟨⟨4 * u - 3, by linarith, by linarith⟩,
      Or.inr (Or.inr (Subtype.ext (by simp [Fold.upArm])))⟩

/-- A fold carries the boundary of the product onto the boundary. -/
theorem boundary_eq_image_fold {W : TwoBordism (BordismB.cylinder X) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (hr : Surjective r) :
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier =
      q '' {a | a.1 = Fold.left ∨ a.1 = Fold.right ∨ a.2 ∈ (𝓡∂ (1 + 1)).boundary S.carrier} := by
  have hin : ∀ x, S.inCollar (halfLineMk 0, x) ∈ (𝓡∂ (1 + 1)).boundary S.carrier := fun x => by
    rw [S.boundary_eq]; exact Or.inl ⟨_, coord_halfLineMk_zero, rfl⟩
  have hcyl : ∀ c : (BordismB.cylinder X).carrier, ∃ v x,
      (cylinderDiffeomorph X).symm (v, x) = c := fun c =>
    ⟨(cylinderDiffeomorph X c).1, (cylinderDiffeomorph X c).2,
      (cylinderDiffeomorph X).symm_apply_apply c⟩
  rw [W.boundary_eq]
  refine Subset.antisymm ?_ ?_
  · refine union_subset (union_subset ?_ ?_) (union_subset ?_ ?_)
    · rintro _ ⟨⟨t, c⟩, ht, rfl⟩
      obtain rfl := eq_zero_of_coord_eq_zero ht
      obtain ⟨v, x, rfl⟩ := hcyl c
      exact ⟨(Fold.bottomArm v, S.inCollar (halfLineMk 0, x)), Or.inr (Or.inr (hin x)),
        hq.source v x⟩
    · rintro _ ⟨⟨t, p⟩, ht, rfl⟩
      obtain rfl := eq_zero_of_coord_eq_zero ht
      rcases BordismB.glue_cases S S' p with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨(Fold.left, a), Or.inl rfl, hq.target_left a⟩
      · obtain ⟨a, rfl⟩ := hr b
        exact ⟨(Fold.right, a), Or.inr (Or.inl rfl), hq.target_right a⟩
    · rintro _ ⟨⟨t, c⟩, ht, rfl⟩
      obtain rfl := eq_zero_of_coord_eq_zero ht
      obtain ⟨v, x, rfl⟩ := hcyl c
      exact ⟨(Fold.downArm v, S.inCollar (halfLineMk 0, x)), Or.inr (Or.inr (hin x)),
        hq.inSide v x⟩
    · rintro _ ⟨⟨t, c⟩, ht, rfl⟩
      obtain rfl := eq_zero_of_coord_eq_zero ht
      obtain ⟨v, x, rfl⟩ := hcyl c
      exact ⟨(Fold.upArm v, S.inCollar (halfLineMk 0, x)), Or.inr (Or.inr (hin x)),
        hq.outSide v x⟩
  · rintro _ ⟨⟨u, p⟩, hp | hp | hp, rfl⟩
    · obtain rfl : u = Fold.left := hp
      exact Or.inl (Or.inr ⟨_, coord_halfLineMk_zero, (hq.target_left p).symm⟩)
    · obtain rfl : u = Fold.right := hp
      exact Or.inl (Or.inr ⟨_, coord_halfLineMk_zero, (hq.target_right p).symm⟩)
    · rw [S.boundary_eq] at hp
      rcases hp with ⟨⟨t, x⟩, ht, hx⟩ | ⟨⟨t, y⟩, ht, hy⟩
      · obtain rfl := eq_zero_of_coord_eq_zero ht
        obtain rfl : S.inCollar (halfLineMk 0, x) = p := hx
        rcases exists_arm u with ⟨v, rfl | rfl | rfl⟩
        · exact Or.inr (Or.inl ⟨_, coord_halfLineMk_zero, (hq.inSide v x).symm⟩)
        · exact Or.inl (Or.inl ⟨_, coord_halfLineMk_zero, (hq.source v x).symm⟩)
        · exact Or.inr (Or.inr ⟨_, coord_halfLineMk_zero, (hq.outSide v x).symm⟩)
      · obtain rfl := eq_zero_of_coord_eq_zero ht
        obtain rfl : S.outCollar (halfLineMk 0, y) = p := hy
        rw [(hq.eq_iff (u, _) (Fold.left, _)).2 (Or.inr ⟨y, rfl, rfl⟩)]
        exact Or.inl (Or.inr ⟨_, coord_halfLineMk_zero, (hq.target_left _).symm⟩)

/-- A fold is a bijection from the interior of the product to the interior. -/
theorem bijOn_interior_fold {W : TwoBordism (BordismB.cylinder X) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (hr : Surjective r) :
    BijOn q ({u | u ≠ Fold.left ∧ u ≠ Fold.right} ×ˢ (𝓡∂ (1 + 1)).interior S.carrier)
      (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior W.carrier) := by
  have hb := boundary_eq_image_fold hq hr
  have hout : ∀ y, S.outCollar (halfLineMk 0, y) ∉ (𝓡∂ (1 + 1)).interior S.carrier := fun y => by
    rw [← ModelWithCorners.compl_boundary, Set.notMem_compl_iff, S.boundary_eq]
    exact Or.inr ⟨_, coord_halfLineMk_zero, rfl⟩
  refine ⟨fun a ha => ?_, fun a ha b _ hab => ?_, fun w hw => ?_⟩
  · rw [← ModelWithCorners.compl_boundary, hb]
    rintro ⟨b, hb', hba⟩
    rcases (hq.eq_iff b a).1 hba with rfl | ⟨y, -, hy⟩
    · rcases hb' with h | h | h
      · exact ha.1.1 h
      · exact ha.1.2 h
      · exact ((ModelWithCorners.compl_boundary (M := S.carrier) (I := 𝓡∂ (1 + 1))).symm ▸ ha.2) h
    · exact hout y (hy ▸ ha.2)
  · rcases (hq.eq_iff a b).1 hab with h | ⟨y, hy, -⟩
    · exact h
    · exact absurd (hy ▸ ha.2) (hout y)
  · obtain ⟨a, rfl⟩ := hq.surjective w
    rw [← ModelWithCorners.compl_boundary, hb] at hw
    refine ⟨a, ⟨⟨fun h => hw ⟨a, Or.inl h, rfl⟩, fun h => hw ⟨a, Or.inr (Or.inl h), rfl⟩⟩, ?_⟩,
      rfl⟩
    rw [← ModelWithCorners.compl_boundary]
    exact fun h => hw ⟨a, Or.inr (Or.inr h), rfl⟩

variable {R : S'.carrier → S.carrier}

/-- **A fold gives a folded product from the cylinder**: after the change of parameter it is
continuous, bijective inside, takes the two ends of the segment to the two halves of the target,
collapses the segments over the far end and takes the three segments over the near end to side,
source and side. -/
theorem exists_foldedProduct_of_fold {W : TwoBordism (BordismB.cylinder X) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (hrR : ∀ p, r (R p) = p) :
    ∃ (V : TwoBordism (BordismB.cylinder X) (glue S S')) (k : ℝ × S.carrier → V.carrier),
      Class.mk V = Class.mk W ∧
        (ContinuousOn k (Set.Icc (-1) 2 ×ˢ Set.univ) ∧
          Set.BijOn k (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior S.carrier)
            (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior V.carrier) ∧
          (∀ p, k (-1, p) = V.targetCollar (0, glueInl S S' p)) ∧
          (∀ p, k (2, R p) = V.targetCollar (0, glueInr S S' p)) ∧
          ∀ u ∈ Set.Icc (-1 : ℝ) 2, ∀ y : Y.carrier,
            k (u, S.outCollar (0, y)) = V.targetCollar (0, glueInl S S' (S.outCollar (0, y)))) ∧
        ∀ (v : Set.Icc (0 : ℝ) 1) (x : X.carrier),
          k (-v, S.inCollar (0, x)) = V.inCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (v, S.inCollar (0, x)) = V.sourceCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (1 + v, S.inCollar (0, x)) =
            V.outCollar (0, (cylinderDiffeomorph X).symm (v, x)) := by
  refine ⟨W, fun a => q (foldParam a.1, a.2), rfl,
    ⟨(hq.continuous.comp ((continuous_foldParam.comp continuous_fst).prodMk
      continuous_snd)).continuousOn, ?_, fun p => ?_, fun p => ?_, fun u _ y => ?_⟩, fun v x => ?_⟩
  · refine (bijOn_interior_fold hq fun p => ⟨R p, hrR p⟩).comp (g := q)
      (f := fun a : ℝ × S.carrier => (foldParam a.1, a.2)) ?_
    exact bijOn_foldParam.prodMap (bijOn_id _)
  · show q (foldParam (-1), p) = _
    rw [foldParam_left, hq.target_left, halfLineMk_zero_eq]
    rfl
  · show q (foldParam 2, R p) = _
    rw [foldParam_right, hq.target_right, hrR, halfLineMk_zero_eq]
    rfl
  · show q (foldParam u, S.outCollar (0, y)) = _
    rw [← halfLineMk_zero_eq, (hq.eq_iff (foldParam u, _) (Fold.left, _)).2 (Or.inr ⟨y, rfl, rfl⟩),
      hq.target_left]
    rfl
  · simp only [foldParam_neg, foldParam_coe, foldParam_one_add, ← halfLineMk_zero_eq]
    exact ⟨hq.inSide v x, hq.source v x, hq.outSide v x⟩

/-- **A fold read backwards in time gives a folded product towards the cylinder.** -/
theorem exists_foldedProduct_timeReverse {W : TwoBordism (BordismB.cylinder X) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (hrR : ∀ p, r (R p) = p) :
    ∃ (V : TwoBordism (glue S S') (BordismB.cylinder X)) (k : ℝ × S.carrier → V.carrier),
      Class.mk V = Class.mk (timeReverse W) ∧
        (ContinuousOn k (Set.Icc (-1) 2 ×ˢ Set.univ) ∧
          Set.BijOn k (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior S.carrier)
            (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior V.carrier) ∧
          (∀ p, k (-1, p) = V.sourceCollar (0, glueInl S S' p)) ∧
          (∀ p, k (2, R p) = V.sourceCollar (0, glueInr S S' p)) ∧
          ∀ u ∈ Set.Icc (-1 : ℝ) 2, ∀ y : Y.carrier,
            k (u, S.outCollar (0, y)) = V.sourceCollar (0, glueInl S S' (S.outCollar (0, y)))) ∧
        ∀ (v : Set.Icc (0 : ℝ) 1) (x : X.carrier),
          k (v - 1, S.inCollar (0, x)) = V.inCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (v, S.inCollar (0, x)) = V.targetCollar (0, (cylinderDiffeomorph X).symm (v, x)) ∧
          k (2 - v, S.inCollar (0, x)) =
            V.outCollar (0, (cylinderDiffeomorph X).symm (v, x)) := by
  obtain ⟨V, k, hV, hk, hs⟩ := exists_foldedProduct_of_fold hq hrR
  refine ⟨timeReverse V, k, congrArg classTimeReverse hV, hk, fun v x => ?_⟩
  have h₁ : (v : ℝ) - 1 = -(segmentFlip v : ℝ) := by rw [coe_segmentFlip]; ring
  have h₂ : 2 - (v : ℝ) = 1 + (segmentFlip v : ℝ) := by rw [coe_segmentFlip]; ring
  rw [h₁, h₂]
  exact ⟨(hs (segmentFlip v) x).1, (hs v x).2.1, (hs (segmentFlip v) x).2.2⟩

/-- A cofold of a surface, read backwards in time, is a fold of the reversed surface. -/
theorem isFoldMap_timeReverse {T : BordismB X Y}
    {W : TwoBordism (glue (BordismB.reverse T) T) (BordismB.cylinder Y)}
    {q : Icc (0 : ℝ) 1 × T.carrier → W.carrier}
    (hq : Fold.IsCofoldMap (BuildInput.reversePoint T) W q) :
    Fold.IsFoldMap (S := BordismB.reverse T) (S' := T) (fun p => p) (timeReverse W) q := by
  refine ⟨hq.continuous, hq.surjective, hq.eq_iff, hq.source_left, hq.source_right,
    fun u y => ?_, hq.target, fun u y => ?_⟩
  · have h : Fold.downArm u = Fold.lowArm (segmentFlip u) :=
      Subtype.ext (by simp [Fold.downArm, Fold.lowArm])
    rw [h]
    exact hq.inSide (segmentFlip u) y
  · have h : Fold.upArm u = Fold.highArm (segmentFlip u) :=
      Subtype.ext (by simp [Fold.upArm, Fold.highArm]; ring)
    rw [h]
    exact hq.outSide (segmentFlip u) y

end BordismPresentation.Model
