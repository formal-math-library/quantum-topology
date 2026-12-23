/-
The long handle shrunk onto the handle, along levelled handle maps.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.TowerPieces
import Canon.Lemmas.DiscEmbedding.HandleModel.GlueHandles
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkChild

/-!
# Shrinking long handles

A levelled handle map is over `1 / 2 ≤ ‖b‖ ≤ 1` the product of its back with the levels. For
`0 < R ≤ T` the long handle up to `T` shrinks radially onto the handle, `‖b‖ ≤ R / 2` onto the
inner half, so that long maps become the levelled maps. So a map of the model of child handles in
the handle, pulled back by the shrink, is a map of the model of their long handles.

## Main definitions

* `DiscEmbedding.IsLevelled`: levelled handle maps.
* `DiscEmbedding.handleShrink`: the shrink.

## Main results

* `DiscEmbedding.handleShrink_longMap`: long maps become the maps.
* `DiscEmbedding.mapsTo_handleShrink_blockDom`: models go to models.
* `DiscEmbedding.StageHandle.isLevelled_child`: the children of the stage models are levelled.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus)

noncomputable section

/-- A handle map which is a product with the levels near the back. -/
structure IsLevelled (F : ℂ × ℂ → ℂ × ℂ) (g : C(SolidTorus ℂ, SolidTorus ℂ)) : Prop where
  isHandleMap : IsHandleMap F g
  norm_le_half : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖z.2‖ ≤ 1 / 2 → ‖(F z).2‖ ≤ 1 / 2
  radial : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ p, F (atRadius r p) = atRadius r (g p)

/-- Levelled maps compose. -/
theorem IsLevelled.comp {F F' : ℂ × ℂ → ℂ × ℂ} {g g' : C(SolidTorus ℂ, SolidTorus ℂ)}
    (h : IsLevelled F g) (h' : IsLevelled F' g') : IsLevelled (F ∘ F') (g.comp g') where
  isHandleMap := h.isHandleMap.comp h'.isHandleMap
  norm_le_half z hz hb :=
    h.norm_le_half _ (h'.isHandleMap.mapsTo hz) (h'.norm_le_half z hz hb)
  radial r hr p := by rw [comp_apply, h'.radial r hr, h.radial r hr]; rfl

theorem isLevelled_id : IsLevelled id (ContinuousMap.id (SolidTorus ℂ)) where
  isHandleMap := isHandleMap_id
  norm_le_half _ _ h := h
  radial _ _ _ := rfl

theorem isLevelled_halfHandle : IsLevelled halfHandle StageHandle.halfTorus where
  isHandleMap := isHandleMap_halfHandle
  norm_le_half _ _ h := h
  radial _ _ _ := rfl

variable {R T : ℝ}

/-- The factor of the shrink at a fibre radius. -/
def handleShrinkFactor (R T s : ℝ) : ℝ := (1 + (T - R) / max (R / 2) s) / (2 * T - R)

/-- The long handle up to `T` shrunk onto the handle. -/
def handleShrink (R T : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := (z.1, handleShrinkFactor R T ‖z.2‖ • z.2)

theorem handleShrinkFactor_of_le (hR : 0 < R) (hT : R ≤ T) {s : ℝ} (h : s ≤ R / 2) :
    handleShrinkFactor R T s = R⁻¹ := by
  have hd : 2 * T - R ≠ 0 := by linarith
  rw [handleShrinkFactor, max_eq_left h]
  field_simp
  rw [div_eq_iff (by linarith)]
  ring

theorem handleShrinkFactor_pos (hR : 0 < R) (hT : R ≤ T) (s : ℝ) : 0 < handleShrinkFactor R T s :=
  div_pos (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (sub_nonneg.2 hT) (le_max_of_le_left (by linarith)))) (by linarith)

theorem norm_handleShrink_snd (hR : 0 < R) (hT : R ≤ T) (z : ℂ × ℂ) :
    ‖(handleShrink R T z).2‖ = handleShrinkFactor R T ‖z.2‖ * ‖z.2‖ := by
  rw [handleShrink, norm_smul, Real.norm_of_nonneg (handleShrinkFactor_pos hR hT _).le]

/-- The radius after shrinking. -/
theorem handleShrinkFactor_mul_of_ge (hR : 0 < R) {s : ℝ} (h : R / 2 ≤ s) :
    handleShrinkFactor R T s * s = (s + (T - R)) / (2 * T - R) := by
  have hs : s ≠ 0 := by linarith
  rw [handleShrinkFactor, max_eq_right h, div_mul_eq_mul_div, add_mul, one_mul,
    div_mul_cancel₀ _ hs]

theorem continuous_handleShrink (hR : 0 < R) : Continuous (handleShrink R T) :=
  continuous_fst.prodMk ((((continuous_const.div (continuous_const.max continuous_snd.norm)
    fun _ => (lt_max_of_lt_left (half_pos hR)).ne').const_add _).div_const _).smul continuous_snd)

/-- Radial points are shrunk radially. -/
theorem handleShrink_atRadius (hR : 0 < R) {r : ℝ} (hr : R / 2 ≤ r)
    (p : SolidTorus ℂ) :
    handleShrink R T (atRadius r p) = atRadius ((r + (T - R)) / (2 * T - R)) p := by
  refine Prod.ext rfl ?_
  show handleShrinkFactor R T ‖(atRadius r p).2‖ • r • (AddCircle.toCircle p.2 : ℂ) = _
  rw [norm_atRadius_snd (by linarith), smul_smul, handleShrinkFactor_mul_of_ge hR hr]
  rfl

theorem injective_handleShrink (hR : 0 < R) (hT : R ≤ T) : Injective (handleShrink R T) := by
  intro z w h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hn : handleShrinkFactor R T ‖z.2‖ * ‖z.2‖ = handleShrinkFactor R T ‖w.2‖ * ‖w.2‖ := by
    rw [← norm_handleShrink_snd hR hT, h, norm_handleShrink_snd hR hT]
  have hd : (0 : ℝ) < 2 * T - R := by linarith
  have key : ∀ {s}, R / 2 ≤ s → 1 / 2 ≤ handleShrinkFactor R T s * s := fun {s} hs => by
    rw [handleShrinkFactor_mul_of_ge hR hs, le_div_iff₀ hd]
    linarith
  have key' : ∀ {s}, s < R / 2 → handleShrinkFactor R T s * s < 1 / 2 := fun {s} hs => by
    rw [handleShrinkFactor_of_le hR hT hs.le, inv_mul_lt_iff₀ hR]
    linarith
  have hs : ‖z.2‖ = ‖w.2‖ := by
    rcases lt_or_ge ‖z.2‖ (R / 2) with hz | hz <;> rcases lt_or_ge ‖w.2‖ (R / 2) with hw | hw
    · rw [handleShrinkFactor_of_le hR hT hz.le, handleShrinkFactor_of_le hR hT hw.le] at hn
      exact mul_left_cancel₀ (inv_ne_zero hR.ne') hn
    · linarith [key' hz, key hw]
    · linarith [key hz, key' hw]
    · rw [handleShrinkFactor_mul_of_ge hR hz, handleShrinkFactor_mul_of_ge hR hw,
        div_left_inj' hd.ne'] at hn
      linarith
  simp only [handleShrink, hs] at h2
  exact Prod.ext h1 (smul_right_injective ℂ (handleShrinkFactor_pos hR hT _).ne' h2)

theorem mapsTo_handleShrink (hR : 0 < R) (hT : R ≤ T) {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1)
    (h2 : ‖z.2‖ ≤ T) : handleShrink R T z ∈ closedBall (0 : ℂ × ℂ) 1 := by
  refine mem_handle h1 ((norm_handleShrink_snd hR hT z).trans_le ?_)
  rcases le_total ‖z.2‖ (R / 2) with h | h
  · rw [handleShrinkFactor_of_le hR hT h, inv_mul_le_one₀ hR]
    linarith
  · rw [handleShrinkFactor_mul_of_ge hR h, div_le_one (by linarith)]
    linarith

/-- Every point of the handle is a shrunk point of the long handle. -/
theorem exists_handleShrink_eq (hR : 0 < R) (hT : R ≤ T) {u : ℂ × ℂ}
    (hu : u ∈ closedBall (0 : ℂ × ℂ) 1) :
    ∃ z : ℂ × ℂ, z.1 = u.1 ∧ ‖z.2‖ ≤ T ∧ handleShrink R T z = u := by
  obtain ⟨hu1, hu2⟩ := handle_bound hu
  rcases le_total ‖u.2‖ (1 / 2) with h | h
  · have hn : ‖R • u.2‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    refine ⟨(u.1, R • u.2), rfl, hn.trans (by linarith), ?_⟩
    rw [handleShrink, handleShrinkFactor_of_le hR hT hn, inv_smul_smul₀ hR.ne']
  · have hne : u.2 ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h
    set r := (2 * T - R) * ‖u.2‖ - (T - R)
    have hr : R / 2 ≤ r := by
      simp only [r]
      nlinarith
    have hrT : r ≤ T := by
      simp only [r]
      nlinarith
    refine ⟨atRadius r (intoDisc u.1, angleOf u.2),
      show (intoDisc u.1 : ℂ) = u.1 by rw [intoDisc, dif_pos hu1],
      (norm_atRadius_snd (by linarith) _).trans_le hrT, ?_⟩
    rw [handleShrink_atRadius hR hr,
      show (r + (T - R)) / (2 * T - R) = ‖u.2‖ by
        rw [div_eq_iff (by linarith)]
        simp only [r]
        ring]
    exact atRadius_intoDisc hu1 hne

/-- **Long maps become the maps.** -/
theorem handleShrink_longMap (hR : 0 < R) (hT : R ≤ T) {F : ℂ × ℂ → ℂ × ℂ}
    {g : C(SolidTorus ℂ, SolidTorus ℂ)} (hF : IsLevelled F g) {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1)
    (h2 : ‖z.2‖ ≤ T) : handleShrink R T (longMap R F z) = F (handleShrink R T z) := by
  have hd : (0 : ℝ) < 2 * T - R := by linarith
  rcases le_total ‖z.2‖ (R / 2) with h | h
  · have hm : max R ‖z.2‖ = R := max_eq_left (by linarith)
    have hz : intoHandle R z = handleShrink R T z := by
      rw [intoHandle, hm, handleShrink, handleShrinkFactor_of_le hR hT h]
    have hn : ‖(F (intoHandle R z)).2‖ ≤ 1 / 2 := by
      refine hF.norm_le_half _ (intoHandle_mem hR h1) ?_
      rw [norm_intoHandle_snd hR, hm, div_le_iff₀ hR]
      linarith
    have hn' : ‖R • (F (intoHandle R z)).2‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    rw [longMap, hm, handleShrink, handleShrinkFactor_of_le hR hT hn', inv_smul_smul₀ hR.ne', ← hz]
  · have hne : z.2 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hp := atRadius_intoDisc h1 hne
    have hlong : longMap R F z = atRadius ‖z.2‖ (g (intoDisc z.1, angleOf z.2)) := by
      rcases le_total R ‖z.2‖ with h' | h'
      · conv_lhs => rw [← hp, (hF.isHandleMap.isLong hR).radial _ h']
      · have hi : intoHandle R z = atRadius (‖z.2‖ / R) (intoDisc z.1, angleOf z.2) := by
          conv_lhs => rw [← hp]
          rw [intoHandle, norm_atRadius_snd (norm_nonneg _), max_eq_left h', atRadius, atRadius,
            smul_smul, inv_mul_eq_div]
        rw [longMap, hi, hF.radial _ ⟨by rw [le_div_iff₀ hR]; linarith,
          (div_le_one hR).2 h'⟩, max_eq_left h']
        refine Prod.ext rfl ?_
        show R • (‖z.2‖ / R) • _ = ‖z.2‖ • _
        rw [smul_smul, mul_div_cancel₀ _ hR.ne']
    rw [hlong, handleShrink_atRadius hR h]
    conv_rhs => rw [← hp, handleShrink_atRadius hR h]
    refine (hF.radial _ ⟨?_, ?_⟩ _).symm
    · rw [le_div_iff₀ hd]
      linarith
    · rw [div_le_one hd]
      linarith

/-- **The model of long child handles shrinks into the model of the child handles.** -/
theorem mapsTo_handleShrink_blockDom (hR : 0 < R) (hT : R ≤ T) {C : Type*}
    {F : C → ℂ × ℂ → ℂ × ℂ} {g : C → C(SolidTorus ℂ, SolidTorus ℂ)}
    (hF : ∀ c, IsLevelled (F c) (g c)) :
    MapsTo (handleShrink R T) (blockDom R T F) (handleModel F) := by
  rintro y ⟨⟨hy1, hy2⟩, hn⟩
  refine ⟨mapsTo_handleShrink hR hT hy1 hy2, fun h => hn ?_⟩
  obtain ⟨c, u, ⟨hu, hu1⟩, he⟩ := mem_iUnion.1 h
  obtain ⟨z, hz1, hz2, rfl⟩ := exists_handleShrink_eq hR hT hu
  rw [← handleShrink_longMap (z := z) hR hT (hF c) (le_of_lt (α := ℝ) hu1) hz2] at he
  exact mem_iUnion.2 ⟨c, z, hu1, injective_handleShrink hR hT he⟩

namespace StageHandle

variable {n : ℕ}

/-- A child of the stage model is levelled. -/
theorem isLevelled_child (i : Fin n × Bool) : IsLevelled (child n i) (pattern n i) where
  isHandleMap := isHandleMap_child i
  norm_le_half z hz hb := by
    have h := levelRadius_child i (handle_bound hz).1 (handle_bound hz).2
    rw [show levelRadius z.2 = 1 / 2 from max_eq_left hb] at h
    exact (le_max_right _ _).trans h.le
  radial r hr p := child_level i p hr.1

end StageHandle

end

end DiscEmbedding
