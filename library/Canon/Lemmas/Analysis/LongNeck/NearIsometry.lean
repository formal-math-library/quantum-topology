/-
Paths of operators on varying spaces near one path of operators with a gap.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedEssential
import Canon.Lemmas.Analysis.LongNeck.PersistentWindows

/-!
# The flow under near isometries

Let paths of self-adjoint operators on varying spaces be intertwined, up to errors tending to zero
uniformly along the path, with one path with a gap by equivalences which are isometries up to
errors tending to zero.  They are the case of one piece and no neck of a glued family: they
eventually have a common gap, and the flow of the limit if this is invertible at the ends.

## Main results

* `LongNeck.eventually_gapResolvent_of_equiv`: the common gap.
* `LongNeck.eventually_segmentFlow_eq_of_equiv`: the flow.
-/

open Module Set Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace LongNeck

open SpectralFlow (GapResolvent HasWindow)

/-- An error small against a margin, for all radii up to a bound. -/
private theorem exists_error {η : ℝ} (hη : 0 < η) (R : ℝ) :
    ∃ ε > 0, ε < 1 ∧
      ∀ r, η ≤ r → r ≤ R → ε * (2 * r + η + 1) < η ∧ ε * (2 * r ^ 2 + 1) < η * r := by
  set A := 2 * |R| + η + 1
  set B := 2 * R ^ 2 + 1
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨min (min (η / (2 * A)) (η * η / (2 * B))) (1 / 2), by positivity,
    (min_le_right _ _).trans_lt one_half_lt_one, fun r hr hrR => ?_⟩
  set ε := min (min (η / (2 * A)) (η * η / (2 * B))) (1 / 2)
  have hε : 0 < ε := by positivity
  have h1 : ε * (2 * A) ≤ η :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ε * (2 * B) ≤ η * η :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : 2 * r + η + 1 ≤ A := by linarith [le_abs_self R]
  have h4 : 2 * r ^ 2 + 1 ≤ B := by linarith [pow_le_pow_left₀ (hη.le.trans hr) hrR 2]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h3 hε.le],
    by nlinarith [mul_le_mul_of_nonneg_left h4 hε.le, mul_le_mul_of_nonneg_left hr hη.le]⟩

section Window

variable {X 𝓗 X' 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗']
  [InnerProductSpace ℝ 𝓗'] {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'}

/-- The images of a vector less a midpoint are as large as it up to the errors. -/
private theorem norm_sub_smul_near {V : X ≃L[ℝ] X'} {U : 𝓗 ≃L[ℝ] 𝓗'} {θ C c μ : ℝ}
    (hjV : ∀ a, j' (V a) = U (j a))
    (hU : ∀ f, (1 - θ) * ‖f‖ ≤ ‖U f‖ ∧ ‖U f‖ ≤ (1 + θ) * ‖f‖) (hθ : 0 ≤ θ)
    (hC : ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖j a‖)) (hC0 : 0 ≤ C)
    (hnear : ∀ a, ‖T' (V a) - U (T a)‖ ≤ θ * ‖a‖) (hμ : θ * (C + 2) * (|c| + 2) ≤ μ) (b : X) :
    ‖T' (V b) - c • j' (V b)‖ ≤ ‖T b - c • j b‖ + μ * (‖T b - c • j b‖ + ‖j b‖) ∧
      ‖T b - c • j b‖ ≤ ‖T' (V b) - c • j' (V b)‖ + μ * (‖T b - c • j b‖ + ‖j b‖) := by
  set A := ‖T b - c • j b‖
  set z := ‖j b‖
  have hz : 0 ≤ z := norm_nonneg _
  have hA : 0 ≤ A := norm_nonneg _
  have h1 : ‖T b‖ ≤ A + |c| * z := by
    have := norm_le_norm_sub_add (T b) (c • j b)
    rwa [norm_smul, Real.norm_eq_abs] at this
  have he : ‖T' (V b) - U (T b)‖ ≤ θ * (C * (A + (|c| + 1) * z)) :=
    (hnear b).trans (mul_le_mul_of_nonneg_left ((hC b).trans
      (mul_le_mul_of_nonneg_left (by linarith) hC0)) hθ)
  have hsplit : T' (V b) - c • j' (V b) = U (T b - c • j b) + (T' (V b) - U (T b)) := by
    rw [hjV, map_sub, map_smul]
    abel
  obtain ⟨hlo, hup⟩ := hU (T b - c • j b)
  have hB := norm_add_le (U (T b - c • j b)) (T' (V b) - U (T b))
  have hB' : ‖U (T b - c • j b)‖ ≤ ‖T' (V b) - c • j' (V b)‖ + ‖T' (V b) - U (T b)‖ := by
    rw [hsplit]
    exact norm_le_add_norm_add _ _
  rw [← hsplit] at hB
  have hc : θ * (A + C * (A + (|c| + 1) * z)) ≤ μ * (A + z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hμ (add_nonneg hA hz))
    rw [mul_assoc θ, mul_assoc θ]
    refine mul_le_mul_of_nonneg_left ?_ hθ
    nlinarith [abs_nonneg c, mul_nonneg hC0 hA, mul_nonneg hC0 hz,
      mul_nonneg (abs_nonneg c) hA, mul_nonneg (abs_nonneg c) hz,
      mul_nonneg (mul_nonneg hC0 (abs_nonneg c)) hA]
  constructor <;> linarith

variable {V : X ≃L[ℝ] X'} {U : 𝓗 ≃L[ℝ] 𝓗'} {θ C c r R η ε : ℝ} {W : Submodule ℝ X}

/-- The cut-off map of one piece: nearly the inverse, not increasing the norm. -/
private def cutMap (V : X ≃L[ℝ] X') (θ : ℝ) : X' →ₗ[ℝ] X :=
  (1 - θ) • (V.symm : X' →L[ℝ] X).toLinearMap

/-- Cutting off does not increase the norm. -/
private theorem norm_cutMap_le (hjV : ∀ a, j' (V a) = U (j a))
    (hU : ∀ f, (1 - θ) * ‖f‖ ≤ ‖U f‖ ∧ ‖U f‖ ≤ (1 + θ) * ‖f‖) (hθ : θ ≤ 1) (a : X') :
    ‖j (cutMap V θ a)‖ = (1 - θ) * ‖j (V.symm a)‖ ∧ ‖j (cutMap V θ a)‖ ≤ ‖j' a‖ := by
  have h : ‖j (cutMap V θ a)‖ = (1 - θ) * ‖j (V.symm a)‖ := by
    simp [cutMap, norm_smul, abs_of_nonneg (sub_nonneg.2 hθ)]
  exact ⟨h, h ▸ (hU _).1.trans (le_of_eq (by rw [← hjV, V.apply_symm_apply]))⟩

/-- **A near intertwiner carries windows** to glued windows of one piece. -/
private theorem isGluedWindow_of_equiv (hjV : ∀ a, j' (V a) = U (j a))
    (hU : ∀ f, (1 - θ) * ‖f‖ ≤ ‖U f‖ ∧ ‖U f‖ ≤ (1 + θ) * ‖f‖) (hθ : 0 ≤ θ)
    (hC : ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖j a‖)) (hC0 : 0 ≤ C)
    (hnear : ∀ a, ‖T' (V a) - U (T a)‖ ≤ θ * ‖a‖)
    (hW : HasWindow (j : X →ₗ[ℝ] 𝓗) (T : X →ₗ[ℝ] 𝓗) c r η W) (hη : 0 ≤ η) (hηr : η ≤ r)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hεr : ε * (2 * r + η + 1) < η ∧ ε * (2 * r ^ 2 + 1) < η * r)
    (hc : |c| ≤ R) (hr : r ≤ R) (hsmall : θ * (C + 2) * (R + 2) * (4 * (R + 1) ^ 2) ≤ ε) :
    IsGluedWindow j' T' (fun _ : Unit => (j : X →ₗ[ℝ] 𝓗)) (fun _ => (T : X →ₗ[ℝ] 𝓗))
      (fun _ => (V : X →L[ℝ] X').toLinearMap) (fun _ => cutMap V θ) 0 c r η ε fun _ => W := by
  set μ := θ * (C + 2) * (|c| + 2)
  have hr0 : 0 ≤ r := hη.trans hηr
  have hμ0 : 0 ≤ μ := by positivity
  have hμR : μ * (4 * (r + 1) ^ 2) ≤ ε := by
    refine le_trans ?_ hsmall
    refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_ (by positivity)
      (by have := (abs_nonneg c).trans hc; positivity)
    gcongr
  have h4μ : 4 * μ ≤ ε := le_trans (by nlinarith [mul_nonneg hμ0 hr0, sq_nonneg r]) hμR
  have hθμ : 4 * θ ≤ μ := by
    calc 4 * θ = θ * 2 * 2 := by ring
      _ ≤ θ * (C + 2) * (|c| + 2) := by
        gcongr <;> linarith [abs_nonneg c]
  have hnc := norm_cutMap_le hjV hU (by linarith)
  refine ⟨fun _ => hW, hη, hηr, hε0, hε, hεr.1, hεr.2, fun w => ?_, fun w => ?_, fun a => ?_,
    fun a => ?_, fun a => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) ?_ 2
    set b : X := (w default).1
    show (1 - ε) * ‖j b‖ ≤ ‖j' (V b)‖
    rw [hjV]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (hU _).1
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    set b : X := (w default).1
    show ‖T' (V b) - c • j' (V b)‖ ^ 2 ≤ ‖T b - c • j b‖ ^ 2 + ε * ‖j b‖ ^ 2
    have h1 := (norm_sub_smul_near hjV hU hθ hC hC0 hnear le_rfl b (μ := μ)).1
    set A := ‖T b - c • j b‖
    set z := ‖j b‖
    have hA : A ≤ r * z := (hW.inner_le b (w default).2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hz : 0 ≤ z := norm_nonneg _
    have hA0 : 0 ≤ A := norm_nonneg _
    have h2 : ‖T' (V b) - c • j' (V b)‖ ≤ A + μ * (r + 1) * z :=
      h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hA hμ0])
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    have hμ1 : μ ≤ 1 := by linarith
    have h5 : 2 * A * (μ * (r + 1) * z) + (μ * (r + 1) * z) ^ 2 ≤
        μ * (4 * (r + 1) ^ 2) * z ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ μ * (r + 1) * z),
        mul_le_mul_of_nonneg_right hμ1 (by positivity : 0 ≤ μ * (r + 1) ^ 2 * z ^ 2),
        mul_nonneg (mul_nonneg hμ0 (by linarith : 0 ≤ r + 1)) (sq_nonneg z)]
    nlinarith [mul_le_mul_of_nonneg_right hμR (sq_nonneg z)]
  · simp
  · simp only [Finset.univ_unique, Finset.sum_singleton, LinearMap.zero_apply, map_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      ContinuousLinearMap.coe_coe]
    refine pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) ?_ 2
    rw [(hnc a).1]
    have h := (hU (j (V.symm a))).2
    rw [← hjV, V.apply_symm_apply] at h
    have hz := norm_nonneg (j (V.symm a))
    refine (mul_le_mul_of_nonneg_left h (by linarith)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hz
  · simp only [Finset.univ_unique, Finset.sum_singleton, LinearMap.zero_apply, map_zero, sub_zero,
      smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      ContinuousLinearMap.coe_coe]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    set b : X := V.symm a
    have hb : V b = a := V.apply_symm_apply a
    rw [show T (cutMap V θ a) - c • j (cutMap V θ a) = (1 - θ) • (T b - c • j b) by
      simp [cutMap, b, smul_sub, smul_comm c], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
    have h1 := (norm_sub_smul_near hjV hU hθ hC hC0 hnear le_rfl b (μ := μ)).2
    rw [hb] at h1
    have h2 := (hU (j b)).1
    rw [← hjV, hb] at h2
    set A := ‖T b - c • j b‖
    set B := ‖T' a - c • j' a‖
    set z := ‖j b‖
    have hA : 0 ≤ A := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have hz : 0 ≤ z := norm_nonneg _
    have hθ4 : θ ≤ 1 / 4 := by linarith
    have hμ4 : μ ≤ 1 / 4 := by linarith
    have hw : z ≤ 2 * ‖j' a‖ := by
      have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - θ by linarith) hz
      linarith only [this, h2]
    have h3 : A ≤ (1 + 2 * μ) * ((1 - μ) * A) := by
      rw [← mul_assoc]
      refine le_mul_of_one_le_left hA ?_
      nlinarith only [hμ0, hμ4]
    have h6 : (1 - μ) * A ≤ B + 2 * μ * ‖j' a‖ := by
      have := mul_le_mul_of_nonneg_left hw hμ0
      linarith only [this, h1]
    refine (mul_le_of_le_one_left hA (by linarith)).trans
      ((h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity))).trans ?_)
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) hB) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hμ0, hμ4, h4μ]) (norm_nonneg _)

end Window

variable {α : Type*} {l : Filter α} {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  {X' 𝓗' : α → Type*} [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
  [∀ n, CompleteSpace (X' n)] [∀ n, NormedAddCommGroup (𝓗' n)]
  [∀ n, InnerProductSpace ℝ (𝓗' n)] [∀ n, CompleteSpace (𝓗' n)]
  {j : X →L[ℝ] 𝓗} {T : ℝ → X →L[ℝ] 𝓗} {g : ℝ}
  {j' : ∀ n, X' n →L[ℝ] 𝓗' n} {T' : ∀ n, ℝ → X' n →L[ℝ] 𝓗' n}
  {V : ∀ n, X ≃L[ℝ] X' n} {U : ∀ n, 𝓗 ≃L[ℝ] 𝓗' n}
  (hg : 0 < g) (hT : ContinuousOn T (Icc 0 1))
  (hgr : ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent j (T s) g)
  (hgr' : ∀ᶠ n in l, ∃ g' > 0, ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent (j' n) (T' n s) g')
  (hjV : ∀ n a, j' n (V n a) = U n (j a))
  (hlim : ∀ θ > 0, ∀ᶠ n in l, (∀ f, (1 - θ) * ‖f‖ ≤ ‖U n f‖ ∧ ‖U n f‖ ≤ (1 + θ) * ‖f‖) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, ‖T' n s (V n a) - U n (T s a)‖ ≤ θ * ‖a‖)

include hg hT hgr hjV hlim in
omit [∀ n, CompleteSpace (X' n)] [∀ n, CompleteSpace (𝓗' n)] in
/-- Windows of the path are eventually glued windows of the nearby paths, with one error. -/
private theorem eventually_isGluedWindow {η R ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1)
    (hεr : ∀ r, η ≤ r → r ≤ R → ε * (2 * r + η + 1) < η ∧ ε * (2 * r ^ 2 + 1) < η * r)
    (hR : 0 ≤ R) (hη : 0 ≤ η) :
    ∀ᶠ n in l, ∃ θ, θ ≤ 1 ∧ (∀ f, (1 - θ) * ‖f‖ ≤ ‖U n f‖ ∧ ‖U n f‖ ≤ (1 + θ) * ‖f‖) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ c r, |c| ≤ R → η ≤ r → r ≤ R → ∀ W : Submodule ℝ X,
        HasWindow (j : X →ₗ[ℝ] 𝓗) (T s : X →ₗ[ℝ] 𝓗) c r η W →
          IsGluedWindow (j' n) (T' n s) (fun _ : Unit => (j : X →ₗ[ℝ] 𝓗))
            (fun _ => (T s : X →ₗ[ℝ] 𝓗)) (fun _ => (V n : X →L[ℝ] X' n).toLinearMap)
            (fun _ => cutMap (V n) θ) 0 c r η ε fun _ => W := by
  obtain ⟨C, hC0, hC⟩ := LongNeck.exists_forall_norm_le isCompact_Icc hT (j := j) fun s hs => by
    obtain ⟨C, -, hC⟩ := (hgr s hs).exists_norm_le hg
    exact ⟨C, hC⟩
  set θ := min 1 (ε / ((C + 2) * (R + 2) * (4 * (R + 1) ^ 2)))
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  filter_upwards [hlim θ hθ] with n ⟨hU, hnear⟩
  refine ⟨θ, min_le_left _ _, hU, fun s hs c r hc hr hrR W hW => ?_⟩
  refine isGluedWindow_of_equiv (hjV n) hU hθ.le (hC s hs) hC0 (hnear s hs) hW hη hr hε0.le hε
    (hεr r hr hrR) hc hrR ?_
  have h := (le_div_iff₀ (by positivity)).1
    (min_le_right 1 (ε / ((C + 2) * (R + 2) * (4 * (R + 1) ^ 2))))
  linarith

include hg hT hgr hgr' hjV hlim in
/-- **The nearby paths eventually have one gap**, a quarter of that of the limit. -/
theorem eventually_gapResolvent_of_equiv :
    ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent (j' n) (T' n s) (g / 4) := by
  refine isCompact_Icc.induction_on
    (p := fun K => ∀ᶠ n in l, ∀ s ∈ K ∩ Icc (0 : ℝ) 1, GapResolvent (j' n) (T' n s) (g / 4))
    (Eventually.of_forall fun n s hs => hs.1.elim)
    (fun K K' hK h => h.mono fun n hn s hs => hn s ⟨hK hs.1, hs.2⟩)
    (fun K K' h h' => (h.and h').mono fun n hn s hs =>
      hs.1.elim (fun h1 => hn.1 s ⟨h1, hs.2⟩) fun h1 => hn.2 s ⟨h1, hs.2⟩)
    (fun s₀ hs₀ => ?_) |>.mono fun n hn s hs => hn s ⟨hs, hs⟩
  obtain ⟨O, a, η, W, hO, hsO, hη, ha, ⟨hga, -⟩, hgood⟩ := GapResolvent.exists_common_window
    (ι := Unit) (j := fun _ => j) (F := fun s _ => T s) hg (fun _ => hT)
    (fun s hs _ => hgr s hs) hs₀
  refine ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hsO), ?_⟩
  obtain ⟨ε, hε0, hε, hεr⟩ := exists_error (lt_min hη ha) a
  filter_upwards [eventually_isGluedWindow hg hT hgr hjV hlim hε0 hε hεr ha.le (lt_min hη ha).le,
    hgr'] with n ⟨θ, hθ, hU, hwin⟩ ⟨g', hg', hcr'⟩ s hs
  have hG := hwin s hs.2 0 a (by rw [abs_zero]; exact ha.le) (min_le_right _ _) le_rfl (W ())
    ((hgood s hs ()).2.mono (min_le_left η a))
  exact (hG.gapResolvent (hcr' s hs.2) hg' fun _ b => (norm_cutMap_le (hjV n) hU hθ b).2).mono hga

include hg hT hgr hgr' hjV hlim in
/-- **The nearby paths eventually have the flow of the limit**, if it is invertible at the ends. -/
theorem eventually_segmentFlow_eq_of_equiv (hT' : ∀ n, ContinuousOn (T' n) (Icc 0 1))
    (h0 : Function.Injective (T 0)) (h1 : Function.Injective (T 1)) :
    ∀ᶠ n in l, SpectralFlow.segmentFlow (j' n) (T' n) 0 1 =
      SpectralFlow.segmentFlow j T 0 1 := by
  obtain ⟨N, u, a, δ, η, W, W₀, W₁, hδg, hag, hu0, huN, hmono, hη, hηδ, hηa, hpiece, hleft,
    hright, hends, hflow⟩ := GapResolvent.exists_path_windows (ι := Unit) (g := g / 4)
    (j := fun _ => j) (F := fun s _ => T s) (by linarith) (fun _ => hT)
    (fun s hs _ => (hgr s hs).mono (by linarith)) (fun _ => h0) fun _ => h1
  have hδ : 0 < δ := hη.trans_le hηδ
  obtain ⟨ε, hε0, hε, hεr⟩ := exists_error hη (g / 4)
  have hR : δ ≤ g / 4 := by linarith
  filter_upwards [eventually_gapResolvent_of_equiv hg hT hgr hgr' hjV hlim,
    eventually_isGluedWindow hg hT hgr hjV hlim hε0 hε hεr (by linarith) hη.le]
    with n hgap ⟨θ, _, _, hwin⟩
  have hl : ∀ s : ℝ, lineMap (0 : ℝ) 1 s = s := fun s => by simp [lineMap_apply_module]
  have hu : ∀ m ≤ N, u m ∈ Icc (0 : ℝ) 1 := fun m hm => by
    have hle : ∀ k ≤ N, ∀ i ≤ k, u i ≤ u k := by
      intro k
      induction k with
      | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
      | succ k ih =>
        intro hk i hi
        rcases Nat.lt_or_eq_of_le hi with h | h
        · exact (ih (Nat.le_of_succ_le hk) i (Nat.le_of_lt_succ h)).trans (hmono k hk)
        · rw [h]
    exact ⟨hu0 ▸ hle m hm 0 m.zero_le, huN ▸ hle N le_rfl m hm⟩
  have h00 : |(0 : ℝ)| ≤ g / 4 := by rw [abs_zero]; linarith
  have hcm : ∀ m < N, |(a m - δ) / 2| ≤ g / 4 ∧ η ≤ (a m + δ) / 2 ∧ (a m + δ) / 2 ≤ g / 4 :=
    fun m hm => ⟨abs_le.2 ⟨by linarith [hηa m hm], by linarith [hag m hm]⟩,
      by linarith [hηa m hm], by linarith [hag m hm]⟩
  rw [segmentFlow_glued (k := fun _ : Unit => (j : X →ₗ[ℝ] 𝓗))
    (t := fun s _ => (T s : X →ₗ[ℝ] 𝓗)) (glue := fun _ => (V n : X →L[ℝ] X' n).toLinearMap)
    (cut := fun _ => cutMap (V n) θ) (neck := 0) (ε := ε) (η := η) (u := u) (a := a)
    (W₀ := W₀) (W₁ := W₁) (convex_Icc 0 1) (hT' n) hgap (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hδ (by linarith) (fun m hm => by linarith [hag m hm]) hu0 huN
    hmono (fun m hm => hη.trans_le (hηa m hm)) (fun m hm s hs => ⟨fun _ => W m (), ?_⟩)
    (fun m hm => ?_) (fun m hm => ?_) ?_ ?_, Fintype.sum_unique]
  · exact (hflow ()).symm
  · exact hwin 0 (left_mem_Icc.2 zero_le_one) 0 δ h00 hηδ hR _ (hends ()).1
  · exact hwin 1 (right_mem_Icc.2 zero_le_one) 0 δ h00 hηδ hR _ (hends ()).2
  · rw [hl]
    exact hwin s ⟨(hu m hm.le).1.trans hs.1, hs.2.trans (hu (m + 1) hm).2⟩ 0 (a m) h00
      (hηa m hm) (by linarith [hag m hm]) _ (hpiece m hm s hs ())
  · rw [hl]
    exact hwin _ (hu m hm.le) _ _ (hcm m hm).1 (hcm m hm).2.1 (hcm m hm).2.2 _ (hleft m hm ())
  · rw [hl]
    exact hwin _ (hu (m + 1) hm) _ _ (hcm m hm).1 (hcm m hm).2.1 (hcm m hm).2.2 _
      (hright m hm ())

end LongNeck

end
