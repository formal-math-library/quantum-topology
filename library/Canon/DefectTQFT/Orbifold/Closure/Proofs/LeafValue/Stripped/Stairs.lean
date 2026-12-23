/-
The middle of a picture of the stairs stripped and its layers nested.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.CoreBand
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.Pushed

/-!
# Stairs with nested layers and a stripped middle

The contraction of the core brings all that lies between the middle levels, but the sides, nearer
the middle across than the sides are; two pushes then carry the sides of the upper layer beyond all
lines of the lower one, the first over the times about the middle, resting near the middle across,
the second over the other times.

## Main results

* `FurtherProofs.Orbifold.exists_strippedStairs`: the diagram, with the same value.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {T : C} {sl : Fin g → C}
  {coupon : RegionIndex g → Bool → Arrow C} {F : Figure C}

namespace StairPicture

/-- An interval holds the widths about all strands and has ends among them. -/
theorem exists_placeRange (P : StairPicture F T sl coupon) :
    ∃ L' L : ℝ, L' ≤ L ∧ (∀ s, L' ≤ P.place s - P.gap ∧ P.place s + P.gap ≤ L) ∧
      ∀ i, ∀ z, z ∈ sideSpan P.step g i true → L < (P.side i true z).2.1 ∧
        (z ∈ sideSpan P.step g i false → (P.side i false z).2.1 < L') := by
  have : Nonempty (RegionStrand g) := ⟨.inl (.inr (0, false))⟩
  obtain ⟨s₀, hs₀⟩ := Finite.exists_min P.place
  obtain ⟨s₁, hs₁⟩ := Finite.exists_max P.place
  refine ⟨P.place s₀ - P.gap, P.place s₁ + P.gap, by linarith [hs₀ s₁, P.gap_pos],
    fun s => ⟨by linarith [hs₀ s], by linarith [hs₁ s]⟩, fun i z hz => ⟨?_, fun hz' => ?_⟩⟩
  · have := P.side_beyond i true z hz s₁
    simp only [outward, if_true] at this
    linarith
  · have := P.side_beyond i false z hz' s₀
    simp only [outward, Bool.false_eq_true, if_false] at this
    linarith

variable (P : StairPicture F T sl coupon)

/-- A picture of the stairs with what the pushes need: between the middle levels all but the sides
is within `ρ` of the middle across, and the sides are not. -/
def IsCentredMiddle (ρ : ℝ) : Prop :=
  (∀ i right, ∀ z ∈ Icc (P.cut 1) (P.cut 2),
      ρ < outward right * ((P.side i right z).2.1 - 1 / 2)) ∧
    ∀ y, ((∃ z ∈ F.1, z.1 = y) ∨ ∃ w ∈ F.2, ∃ a, w.1 a = y) →
      y.2.2 ∈ Icc (P.cut 1) (P.cut 2) →
        (∃ i right, y = P.side i right y.2.2) ∨ |y.2.1 - 1 / 2| < ρ

end StairPicture

/-- The points of an image. -/
theorem exists_of_mem_map {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {y : ℝ × ℝ × ℝ}
    (hy : (∃ z ∈ (F.map G).1, z.1 = y) ∨ ∃ w ∈ (F.map G).2, ∃ a, w.1 a = y) :
    ∃ x, ((∃ z ∈ F.1, z.1 = x) ∨ ∃ w ∈ F.2, ∃ a, w.1 a = x) ∧ G x = y := by
  rcases hy with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, a, rfl⟩
  · exact ⟨z.1, .inl ⟨z, hz, rfl⟩, rfl⟩
  · exact ⟨w.1 a, .inr ⟨w, hw, a, rfl⟩, rfl⟩

/-- A strict separation of the sides over the middle persists over a longer band of times. -/
private theorem exists_middleWindow (P : StairPicture F T sl coupon) {M M' : ℝ}
    (hcont : ∀ r, ContinuousOn (fun z => (P.side 1 r z).2.1) (Icc (P.cut 0) (P.cut 3)))
    (hwide : ∀ z ∈ Icc (P.cut 1) (P.cut 2),
      M < (P.side 1 true z).2.1 ∧ (P.side 1 false z).2.1 < M') :
    ∃ ε > 0, ∀ z ∈ Icc (P.cut 1 - 2 * ε) (P.cut 2 + 2 * ε), z ∈ Ioo (P.cut 0) (P.cut 3) ∧
      M < (P.side 1 true z).2.1 ∧ (P.side 1 false z).2.1 < M' := by
  have c01 : P.cut 0 < P.cut 1 := P.cut_mono (by decide)
  have c12 : P.cut 1 < P.cut 2 := P.cut_mono (by decide)
  have c23 : P.cut 2 < P.cut 3 := P.cut_mono (by decide)
  set U := {z ∈ Ioo (P.cut 0) (P.cut 3) | M < (P.side 1 true z).2.1 ∧ (P.side 1 false z).2.1 < M'}
  have hU : IsOpen U := by
    have h₁ := ((hcont true).mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo
      (isOpen_Ioi (a := M))
    have h₂ := ((hcont false).mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo
      (isOpen_Iio (a := M'))
    convert h₁.inter h₂ using 1
    ext z
    simp only [U, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  have hUm : Icc (P.cut 1) (P.cut 2) ⊆ U := fun z hz =>
    ⟨⟨c01.trans_le hz.1, hz.2.trans_lt c23⟩, hwide z hz⟩
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hU _ (hUm ⟨le_rfl, c12.le⟩)
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hU _ (hUm ⟨c12.le, le_rfl⟩)
  set ε := min ε₁ ε₂ / 3
  have hε : 0 < ε := div_pos (lt_min hε₁ hε₂) (by norm_num)
  refine ⟨ε, hε, fun z hz => ?_⟩
  suffices z ∈ U from this
  have hW₁U : Icc (P.cut 1 - 2 * ε) (P.cut 2 + 2 * ε) ⊆ U := fun z hz => by
    have e₀ : 3 * ε = min ε₁ ε₂ := by simp only [ε]; ring
    have e₁ : 2 * ε < ε₁ := by linarith [min_le_left ε₁ ε₂]
    have e₂ : 2 * ε < ε₂ := by linarith [min_le_right ε₁ ε₂]
    rcases lt_or_ge z (P.cut 1) with h | h
    · exact hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1])
    rcases le_or_gt z (P.cut 2) with h' | h'
    · exact hUm ⟨h, h'⟩
    · exact hb₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.2])
  exact hW₁U hz

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : Boundary C}

/-- The contraction centres the middle. -/
theorem exists_centredStairs (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (E : Diagram A A)
    {N : ℕ} {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R)
    (hR1 : ∀ z ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) z) =
      ((pagePlace (g + 2) z).1, fanHeight (g + 2) (fanRay (g + 2) z)))
    (S : StairPicture E.figure T sl coupon) {η : ℝ} (hS : S.IsDeep (R 1) N η) :
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      ∃ (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Fn : Fin 2 → ℝ → ℝ → ℝ) (L' L : ℝ)
        (hG : S.IsKeptBy G Fn L' L) (ρ : ℝ),
        E'.figure = E.figure.map G ∧ 0 < ρ ∧ (S.moved hG).IsCentredMiddle ρ := by
  obtain ⟨hη, a, b, ρ, ha, -, hb, hρ, hside, hdeep⟩ := hS
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGinj, hGdet, hGh, hband, hrim, hcore⟩ :=
    exists_bandContraction (N := N) hR hR1 hη (S.cut_mem 1).1 ha hb (S.cut_mem 2).2
  have hs : ContDiff ℝ ∞ (G 1) := hG.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨E', -, hfig, hval⟩ := exists_motionShape hθ hA hA E hG hKc hK hG0 hGid hGinj hGdet
    fun c q hq => by
      rw [fderiv_height hs (hGh 1)]
      exact E.plaque_upward c q hq
  obtain ⟨L', L, hLL, hrange, -⟩ := S.exists_placeRange
  have hmark : ∀ i, ∀ y ∈ S.layerMarks i, G 1 =ᶠ[𝓝 y] id := fun i y hy => by
    by_cases hz : y.2.2 ∈ Ioo (S.cut 1) (S.cut 2)
    · obtain ⟨r, e⟩ := S.mark_middle hy hz
      exact hrim y (e ▸ (hside i r _ (Ioo_subset_Icc_self hz)).2)
    · exact hband y hz
  have hkept : S.IsKeptBy (G 1) (fun _ _ w => w) L' L :=
    { smooth := hs
      height := hGh 1
      mark := fun i y hy => by
        rw [(hmark i y hy).eq_of_nhds, (hmark i y hy).fderiv_eq, fderiv_id]
        exact ⟨rfl, rfl, keepsViewer_id⟩
      mono := fun _ _ => fun _ _ h => h
      rests := fun _ _ _ _ => rfl
      range := hrange
      fixed := fun y hy _ => hband y hy
      apex := fun h i t ht => by
        rw [(hmark i _ (StairPicture.apex_mem_layerMarks ht)).fderiv_eq, fderiv_id]
        exact ((S.apex_shape h i).2.2.1 t ht).1 }
  have hfix : ∀ i right, ∀ z ∈ Icc (S.cut 1) (S.cut 2), G 1 (S.side i right z) = S.side i right z :=
    fun i r z hz => (hrim _ (hside i r z hz).2).eq_of_nhds
  refine ⟨E', hval, G 1, _, L', L, hkept, ρ, hfig,
    lt_trans (div_pos (Coordinates.straightScale_pos (g + 2)) (by norm_num)) hρ, fun i r z hz => ?_,
    fun y hy hT => ?_⟩
  · show ρ < outward r * ((G 1 (S.side i r z)).2.1 - 1 / 2)
    rw [hfix i r z hz]
    exact (hside i r z hz).1
  · obtain ⟨x, hx, rfl⟩ := exists_of_mem_map hy
    rw [show (G 1 x).2.2 = x.2.2 from hGh 1 x] at hT ⊢
    rcases hdeep x hx hT with ⟨i, r, e⟩ | ⟨he, hw⟩
    · exact .inl ⟨i, r, congrArg (G 1) e⟩
    · obtain ⟨h₁, h₂⟩ := hcore x he
      refine .inr ?_
      rcases hw with hw | hw
      · exact (h₂ hw).trans hρ
      · exact h₁.trans_le hw

/-- **Nested layers and a stripped middle**, at the same value. -/
theorem exists_strippedStairs (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (E : Diagram A A)
    {N : ℕ} {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R)
    (hR1 : ∀ z ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) z) =
      ((pagePlace (g + 2) z).1, fanHeight (g + 2) (fanRay (g + 2) z)))
    (S : StairPicture E.figure T sl coupon) {η : ℝ} (hS : S.IsDeep (R 1) N η) :
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      ∃ S' : StairPicture E'.figure T sl coupon, S'.IsNested ∧ S'.IsStripped := by
  obtain ⟨E₁, hv₁, G₁, Fn₁, _, _, hG₁, ρ, hf₁, hρ, hside, hmid⟩ :=
    exists_centredStairs hθ hA E hR hR1 S hS
  set P := S.moved hG₁
  obtain ⟨L', L, hLL, hrange, hout⟩ := P.exists_placeRange
  set M' := min L' (1 / 2 - ρ)
  set M := max L (1 / 2 + ρ)
  have hMM : M' ≤ M := (min_le_left _ _).trans (hLL.trans (le_max_left _ _))
  have c01 : P.cut 0 < P.cut 1 := P.cut_mono (by decide)
  have c12 : P.cut 1 < P.cut 2 := P.cut_mono (by decide)
  have c23 : P.cut 2 < P.cut 3 := P.cut_mono (by decide)
  have hspan : ∀ r, Icc (P.cut 0) (P.cut 3) ⊆ sideSpan P.step g 1 r := fun r => by
    have l₁ := P.step_mono false 1 (Nat.zero_le (regionOrder g).length) le_rfl
    have l₂ := P.step_mono true 1 (Nat.zero_le (regionOrder g).length) le_rfl
    intro z hz
    simp only [sideSpan, outward, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul,
      neg_le_neg_iff, P.step_zero, cond_false, cond_true, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mem_Icc] at l₁ l₂ hz ⊢
    cases r <;> simp only [cond_false, cond_true, P.step_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> constructor <;> linarith
  -- the extreme places of the lines of the lower layer
  have hne : (P.layerMarks 0).Nonempty :=
    ⟨_, StairPicture.side_mem_layerMarks (right := true)
      (P.middle_subset_sideSpan 0 true ⟨le_rfl, c12.le⟩)⟩
  obtain ⟨yu, hyu, hmax⟩ := (P.isCompact_layerMarks 0).exists_isMaxOn hne
    continuous_snd.fst.continuousOn
  obtain ⟨yv, hyv, hmin⟩ := (P.isCompact_layerMarks 0).exists_isMinOn hne
    continuous_snd.fst.continuousOn
  set u₁ := yu.2.1
  set v₁ := yv.2.1
  have hu1 : u₁ < 1 := (StairPicture.layerMarks_subset hf₁ 0 hyu).1.2.2
  have hv1 : 0 < v₁ := (StairPicture.layerMarks_subset hf₁ 0 hyv).1.2.1
  have hwide : ∀ i, ∀ z ∈ Icc (P.cut 1) (P.cut 2),
      M < (P.side i true z).2.1 ∧ (P.side i false z).2.1 < M' := fun i z hz => by
    have h₁ := hside i true z hz
    have h₂ := hside i false z hz
    obtain ⟨h₃, h₄⟩ := hout i z (P.middle_subset_sideSpan i true hz)
    simp only [outward, Bool.false_eq_true, if_false, if_true] at h₁ h₂
    exact ⟨max_lt h₃ (by linarith), lt_min (h₄ (P.middle_subset_sideSpan i false hz))
      (by linarith)⟩
  have hu₁M : M < u₁ := (hwide 0 _ ⟨le_rfl, c12.le⟩).1.trans_le
    (hmax (StairPicture.side_mem_layerMarks (P.middle_subset_sideSpan 0 true ⟨le_rfl, c12.le⟩)))
  have hv₁M : v₁ < M' := (hmin (StairPicture.side_mem_layerMarks
    (P.middle_subset_sideSpan 0 false ⟨le_rfl, c12.le⟩))).trans_lt (hwide 0 _ ⟨le_rfl, c12.le⟩).2
  -- the times about the middle
  have hcont : ∀ r, ContinuousOn (fun z => (P.side 1 r z).2.1) (Icc (P.cut 0) (P.cut 3)) :=
    fun r z hz => (((P.side_shows 1 r).1 z (hspan r hz)).1.continuousAt.snd.fst).continuousWithinAt
  obtain ⟨ε, hε, hwin⟩ := exists_middleWindow P hcont (hwide 1)
  set W₁ := Icc (P.cut 1 - 2 * ε) (P.cut 2 + 2 * ε)
  have hW₁U : ∀ {z}, z ∈ W₁ → z ∈ Ioo (P.cut 0) (P.cut 3) ∧
      M < (P.side 1 true z).2.1 ∧ (P.side 1 false z).2.1 < M' := fun hz => hwin _ hz
  have hW₁ne : W₁.Nonempty := ⟨P.cut 1, by linarith, by linarith⟩
  have hW₁c : ∀ r, ContinuousOn (fun z => (P.side 1 r z).2.1) W₁ := fun r =>
    (hcont r).mono fun z hz => Ioo_subset_Icc_self (hW₁U hz).1
  obtain ⟨zu, hzu, humin⟩ := isCompact_Icc.exists_isMinOn hW₁ne (hW₁c true)
  obtain ⟨zv, hzv, hvmax⟩ := isCompact_Icc.exists_isMaxOn hW₁ne (hW₁c false)
  set Z₁ := Icc (P.cut 1 - ε) (P.cut 2 + ε)
  -- the push about the middle
  obtain ⟨E₂, hv₂, G₂, Fn₂, hG₂, hf₂, hoff₂, hin₂, hlow₂, hup₂⟩ :=
    exists_pushedStairs hθ hA E₁ hf₁ P (L' := M') (L := M)
      (u₀ := min u₁ (P.side 1 true zu).2.1) (v₀ := max v₁ (P.side 1 false zv).2.1) (u₁ := u₁)
      (v₁ := v₁)
      (fun s => ⟨(min_le_left _ _).trans (hrange s).1, (hrange s).2.trans (le_max_left _ _)⟩)
      hv1 (le_max_left _ _) (max_lt hv₁M (hW₁U hzv).2.2) hMM (lt_min hu₁M (hW₁U hzu).2.1)
      (min_le_left _ _) hu1 (W := W₁) (Z := Z₁) isCompact_Icc
      (fun z hz => ⟨(P.cut_mem 0).1.trans (hW₁U hz).1.1,
        (hW₁U hz).1.2.trans (P.cut_mem 3).2⟩) isClosed_Icc
      (by rw [interior_Icc]; exact fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      fun h t ht => .inr fun hw => (P.apex_time h 1 ht).2.2 rfl (hW₁U hw).1
  set P₂ := P.moved hG₂
  obtain ⟨L₂', L₂, hLL₂, hrange₂, hout₂⟩ := P₂.exists_placeRange
  -- the other times
  have hne₂ : (P₂.layerMarks 1).Nonempty :=
    ⟨_, StairPicture.side_mem_layerMarks (right := true) (hspan true ⟨le_rfl, by linarith⟩)⟩
  obtain ⟨ylo, hylo, hlomin⟩ := (P₂.isCompact_layerMarks 1).exists_isMinOn hne₂
    continuous_snd.snd.continuousOn
  obtain ⟨yhi, hyhi, hhimax⟩ := (P₂.isCompact_layerMarks 1).exists_isMaxOn hne₂
    continuous_snd.snd.continuousOn
  set lo := ylo.2.2
  set hi := yhi.2.2
  have hlo : 0 < lo := (StairPicture.mark_shown hylo).2.1
  have hhi : hi < 1 := (StairPicture.mark_shown hyhi).2.2
  have htimes : ∀ y ∈ P₂.layerMarks 1, y.2.2 ∈ Icc lo hi := fun y hy => ⟨hlomin hy, hhimax hy⟩
  have hspanT : ∀ r, ∀ z ∈ sideSpan P.step g 1 r, z ∈ Icc lo hi := fun r z hz => by
    have h := htimes _ (StairPicture.side_mem_layerMarks (P := P₂) hz)
    rwa [show (P₂.side 1 r z).2.2 = z from (P₂.side_shows 1 r).2 z hz] at h
  have hlo1 : lo ≤ P.cut 0 := (hspanT true _ (hspan true ⟨le_rfl, by linarith⟩)).1
  have hhi1 : P.cut 3 ≤ hi := (hspanT true _ (hspan true ⟨by linarith, le_rfl⟩)).2
  have hε0 : P.cut 0 < P.cut 1 - 2 * ε := (hW₁U ⟨le_rfl, by linarith⟩).1.1
  have hε3 : P.cut 2 + 2 * ε < P.cut 3 := (hW₁U ⟨by linarith, le_rfl⟩).1.2
  set Z₂ := Icc lo (P.cut 1 - ε / 2) ∪ Icc (P.cut 2 + ε / 2) hi
  set W₂ := Icc (lo / 2) (P.cut 1 - ε / 4) ∪ Icc (P.cut 2 + ε / 4) ((1 + hi) / 2)
  have hsne : ∀ r, (sideSpan P.step g 1 r).Nonempty := fun r =>
    ⟨P.cut 0, hspan r ⟨le_rfl, by linarith⟩⟩
  have hP₂c : ∀ r, ContinuousOn (fun z => (P₂.side 1 r z).2.1) (sideSpan P.step g 1 r) :=
    fun r z hz => ((P₂.side_shows 1 r).1 z hz).1.continuousAt.snd.fst.continuousWithinAt
  obtain ⟨zu₂, hzu₂, humin₂⟩ := isCompact_Icc.exists_isMinOn (hsne true) (hP₂c true)
  obtain ⟨zv₂, hzv₂, hvmax₂⟩ := isCompact_Icc.exists_isMaxOn (hsne false) (hP₂c false)
  have hL₂u : L₂ < u₁ := by
    have h := (hout₂ 0 _ (P.middle_subset_sideSpan 0 true ⟨le_rfl, c12.le⟩)).1
    have hm := StairPicture.side_mem_layerMarks (P := P) (right := true)
      (P.middle_subset_sideSpan 0 true ⟨le_rfl, c12.le⟩)
    rw [show P₂.side 0 true (P.cut 1) = _ from hlow₂ _ hm] at h
    exact h.trans_le (hmax hm)
  have hL₂v : v₁ < L₂' := by
    have hz := P.middle_subset_sideSpan 0 false ⟨le_rfl, c12.le⟩
    have h := (hout₂ 0 _ (P.middle_subset_sideSpan 0 true ⟨le_rfl, c12.le⟩)).2 hz
    have hm := StairPicture.side_mem_layerMarks (P := P) hz
    rw [show P₂.side 0 false (P.cut 1) = _ from hlow₂ _ hm] at h
    exact (hmin hm).trans_lt h
  have hzv₂' : zv₂ ∈ sideSpan P₂.step g 1 true := (P.sideSpan_subset 1 false).1 hzv₂
  obtain ⟨E₃, hv₃, G₃, Fn₃, hG₃, hf₃, hoff₃, -, hlow₃, hup₃⟩ :=
    exists_pushedStairs hθ hA E₂ hf₂ P₂ (L' := L₂') (L := L₂)
      (u₀ := min u₁ (P₂.side 1 true zu₂).2.1) (v₀ := max v₁ (P₂.side 1 false zv₂).2.1) (u₁ := u₁)
      (v₁ := v₁) hrange₂ hv1 (le_max_left _ _) (max_lt hL₂v ((hout₂ 1 zv₂ hzv₂').2 hzv₂)) hLL₂
      (lt_min hL₂u (hout₂ 1 zu₂ hzu₂).1) (min_le_left _ _) hu1 (W := W₂) (Z := Z₂)
      (isCompact_Icc.union isCompact_Icc)
      (union_subset (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2, (P.cut_mem 1).2]⟩)
        fun z hz => ⟨by linarith [hz.1, (P.cut_mem 2).1], by linarith [hz.2]⟩)
      (isClosed_Icc.union isClosed_Icc)
      (by
        refine union_subset (fun z hz => ?_) fun z hz => ?_
        · exact interior_mono subset_union_left (by
            rw [interior_Icc]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        · exact interior_mono subset_union_right (by
            rw [interior_Icc]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))
      fun h t ht => by
        have h₁ := (P₂.apex_time h 1 ht).2.2 rfl
        have h₂ := htimes _ (StairPicture.apex_mem_layerMarks (P := P₂) (h := h) ht)
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at h₁
        change _ ≤ P.cut 0 ∨ P.cut 3 ≤ _ at h₁
        exact .inl (h₁.imp (fun h₁ => ⟨h₂.1, by linarith⟩) fun h₁ => ⟨by linarith, h₂.2⟩)
  refine ⟨E₃, hv₃.trans (hv₂.trans hv₁), ?_⟩
  rw [hf₃]
  set P₃ := P₂.moved hG₃
  -- the lines of the lower layer rest
  have hzero : ∀ y ∈ P.layerMarks 0, G₂ y ∈ P₂.layerMarks 0 → G₃ (G₂ y) = y := fun y hy hy₂ => by
    rw [hlow₃ _ hy₂, hlow₂ y hy]
  have hbound : ∀ y ∈ P.layerMarks 0, v₁ ≤ y.2.1 ∧ y.2.1 ≤ u₁ := fun y hy => ⟨hmin hy, hmax hy⟩
  have hout₃ : ∀ right, ∀ z ∈ sideSpan P.step g 1 right,
      bif right then u₁ < (P₃.side 1 right z).2.1 else (P₃.side 1 right z).2.1 < v₁ := by
    intro r z hz
    have hm₂ := StairPicture.side_mem_layerMarks (P := P₂) hz
    have hT : (P₂.side 1 r z).2.2 = z := (P₂.side_shows 1 r).2 z hz
    have hT₁ : (P.side 1 r z).2.2 = z := (P.side_shows 1 r).2 z hz
    have hcase : z ∈ Z₁ ∨ z ∈ Z₂ := by
      obtain ⟨h₁, h₂⟩ := hspanT r z hz
      rcases le_or_gt z (P.cut 1 - ε / 2) with h | h
      · exact .inr (.inl ⟨h₁, h⟩)
      rcases le_or_gt (P.cut 2 + ε / 2) z with h' | h'
      · exact .inr (.inr ⟨h', h₂⟩)
      · exact .inl ⟨by linarith, by linarith⟩
    cases r
    · refine (hup₃ _ hm₂).2 ?_
      rcases hcase with h | h
      · refine .inl ((hup₂ _ (StairPicture.side_mem_layerMarks hz)).2
          (.inr ⟨hT₁.symm ▸ h, le_trans (hvmax ?_) (le_max_right _ _)⟩))
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact .inr ⟨hT.symm ▸ h, le_trans (hvmax₂ hz) (le_max_right _ _)⟩
    · refine (hup₃ _ hm₂).1 ?_
      rcases hcase with h | h
      · refine .inl ((hup₂ _ (StairPicture.side_mem_layerMarks hz)).1
          (.inr ⟨hT₁.symm ▸ h, le_trans (min_le_right _ _) (humin ?_)⟩))
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact .inr ⟨hT.symm ▸ h, le_trans (min_le_right _ _) (humin₂ hz)⟩
  have hnest : ∀ right, ∀ y ∈ P.layerMarks 0, G₂ y ∈ P₂.layerMarks 0 → ∀ z,
      z ∈ sideSpan P.step g 1 right →
      0 < outward right * ((P₃.side 1 right z).2.1 - (G₃ (G₂ y)).2.1) := fun r y hy hy₂ z hz => by
    have h := hout₃ r z hz
    rw [hzero y hy hy₂]
    cases r <;> simp only [cond_false, cond_true] at h <;>
      simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
      linarith [hbound y hy]
  refine ⟨P₃, ⟨fun r z hz hz' => ?_, fun h m r hm z hz hzs => ?_, fun h x k r hx t ht hzs => ?_,
    fun h t ht hzs => ?_⟩, fun y hy hT => ?_⟩
  · exact hnest r _ (StairPicture.side_mem_layerMarks (P := P) hz')
      (StairPicture.side_mem_layerMarks (P := P₂) hz') z hz
  · exact hnest r _ (StairPicture.runner_mem_layerMarks (P := P) hm hz)
      (StairPicture.runner_mem_layerMarks (P := P₂) hm hz) z hzs
  · exact hnest r _ (hx ▸ StairPicture.corner_mem_layerMarks (P := P) ht)
      (hx ▸ StairPicture.corner_mem_layerMarks (P := P₂) ht) _ hzs
  · have := hnest true _ (StairPicture.apex_mem_layerMarks (P := P) (h := h) ht)
      (StairPicture.apex_mem_layerMarks (P := P₂) (h := h) ht) _ hzs
    simp only [outward, if_true, one_mul, sub_pos] at this
    exact this
  · obtain ⟨x₂, hx₂, rfl⟩ := exists_of_mem_map hy
    obtain ⟨x, hx, rfl⟩ := exists_of_mem_map hx₂
    have eT : (G₃ (G₂ x)).2.2 = x.2.2 := (hG₃.height _).trans (hG₂.height _)
    rw [eT] at hT ⊢
    rcases hmid x hx hT with ⟨i, r, e⟩ | hu
    · exact .inl ⟨i, r, congrArg (fun y => G₃ (G₂ y)) e⟩
    obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
    have hfix : G₃ (G₂ x) = x := by
      rw [hin₂ x ⟨le_trans (min_le_right _ _) (by linarith),
        le_trans (by linarith) (le_max_right _ _)⟩]
      refine hoff₃ x ?_
      have h₁ : P.cut 1 ≤ x.2.2 := hT.1
      have h₂ : x.2.2 ≤ P.cut 2 := hT.2
      rintro (h | h)
      · linarith [h.2]
      · linarith [h.1]
    have hz : ∀ r, (P₃.side 0 r x.2.2).2.1 = (P.side 0 r x.2.2).2.1 := fun r =>
      congrArg (fun y => y.2.1) (hzero _
        (StairPicture.side_mem_layerMarks (P := P) (P.middle_subset_sideSpan 0 r hT))
        (StairPicture.side_mem_layerMarks (P := P₂) (P.middle_subset_sideSpan 0 r hT)))
    refine .inr ?_
    have s₁ := hside 0 true x.2.2 hT
    have s₂ := hside 0 false x.2.2 hT
    simp only [outward, Bool.false_eq_true, if_false, if_true] at s₁ s₂
    rw [hz, hz, hfix]
    exact ⟨by linarith, by linarith⟩

end FurtherProofs.Orbifold

end
