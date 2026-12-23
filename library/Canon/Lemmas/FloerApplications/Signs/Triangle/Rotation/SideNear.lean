/-
A gluing at the last corner after one turn is close to a gluing at the first corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear

/-!
# The last corner turned once, for long necks

One turn carries the last corner to the first one, up to the half turn of the strip and an error
that tends to zero deep in the end.  So a potential glued at the last corner becomes, up to an
error that tends to zero with the length of the neck, the half turned strip glued at the first
corner to a static potential near the turned one, for the same time.

## Main results

* `FarFloer.Signs.exists_cornerCoord_near_turn`: the coordinates deep in the two outer ends.
* `FarFloer.Signs.exists_norm_rotate_outgoingField_sub_le`: the closeness.
-/

open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv)
open FloerAnalysis.StripTurn (turn turn_apply turn_turn turn_mem_strip_iff)
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint scaleBy)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c c' : Fin d → ℝ} {R R₁ : ℝ}
  {S S' S₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Deep in the two outer ends** the automorphism, applied once at the first and twice at the
last, is the half turn up to a small error. -/
theorem exists_cornerCoord_near_turn {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧
      (∀ p ∈ strip, p.2 ≤ -T → p ∈ triangleStrip ∧ cornerCoord p ∈ strip ∧
        ‖cornerCoord p - turn p‖ ≤ ε) ∧
      ∀ p ∈ strip, T ≤ p.2 → p ∈ triangleStrip ∧ cornerCoord (cornerCoord p) ∈ strip ∧
        ‖cornerCoord (cornerCoord p) - turn p‖ ≤ ε := by
  obtain ⟨e₁, T₁, he₁, h₁⟩ := exists_cornerCoord_left
  obtain ⟨e₂, T₂, he₂, h₂⟩ := exists_cornerCoord_right
  obtain ⟨e₃, T₃, he₃, h₃⟩ := exists_cornerCoord_corner
  obtain ⟨U₁, hU₁⟩ := exists_forall_norm_le_of_endLimit he₁ hε
  obtain ⟨U₂, hU₂⟩ := exists_forall_norm_le_of_endLimit he₂ (lt_min (half_pos hε) one_pos)
  obtain ⟨U₃, hU₃⟩ := exists_forall_norm_le_of_endLimit he₃ (half_pos hε)
  set T := max (max (max T₁ U₁) (max T₂ U₂)) (max (max T₃ U₃ + 1) 1)
  refine ⟨T, (le_max_right _ _).trans (le_max_right _ _), fun p hp ht => ?_, fun p hp ht => ?_⟩
  · simp only [T, le_neg, max_le_iff] at ht
    obtain ⟨hpt, e⟩ := h₁ p hp (by linarith [ht.1.1.1])
    refine ⟨hpt, (mapsTo_cornerCoord hpt).1, ?_⟩
    rw [show cornerCoord p - turn p = e₁ p by
      rw [e, turn_apply]; ext <;> simp; ring]
    exact hU₁ p hp (by simp; linarith [ht.1.1.2])
  · simp only [T, max_le_iff] at ht
    obtain ⟨hpt, hq, -, e⟩ := h₂ p hp (by linarith [ht.1.2.1])
    have n₂ := hU₂ p hp (by simpa using ht.1.2.2)
    refine ⟨hpt, (mapsTo_cornerCoord (mapsTo_cornerCoord hpt)).1, ?_⟩
    set q := -p + ((1 : ℝ), -(Real.log 2 / π)) + e₂ p with hqdef
    have hqT : q.2 ≤ -max T₃ U₃ := by
      have l := ((norm_snd_le (e₂ p)).trans n₂).trans (min_le_right _ _)
      rw [Real.norm_eq_abs, abs_le] at l
      simp [q]
      linarith [l.2, ht.2.1, show 0 < Real.log 2 / π by positivity]
    rw [e]
    have he := (h₃ q hq (by linarith [le_max_left T₃ U₃])).2
    rw [he, show q + (0, Real.log 2 / π) + e₃ q - turn p = e₂ p + e₃ q by
      rw [hqdef, turn_apply]; ext <;> simp <;> ring]
    exact (norm_add_le _ _).trans (by
      linarith [n₂.trans (min_le_left _ _),
        hU₃ q hq (by simp; linarith [le_max_right T₃ U₃])])

/-- An endomorphism times a number near minus one is near its opposite. -/
theorem norm_scaleBy_conj_comp_add_le (z : ℂ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ‖(scaleBy (conj z) (FloerAnalysis.Gauge.mulI d)).comp L + L‖ ≤ ‖z + 1‖ * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [add_apply, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply,
      show conj z • L v + L v = conj (z + 1) • L v by rw [map_add, map_one, add_smul, one_smul],
      norm_smul, RCLike.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)

/-- **The closeness.**  For static potentials and long necks the potential glued at the last
corner becomes after one turn that of the half turned strip glued at the first corner to a static
potential near the turned one, up to twice that error. -/
theorem exists_norm_rotate_outgoingField_sub_le (hS : IsTrianglePotential a b c S)
    (hS' : IsPotential c c' S') (hR : IsStatic c c' R S')
    (hR₁ : IsTriangleStaticPotential (-c) a (-b) R₁ S₁) {ε : ℝ} (hε : 0 < ε)
    (hnear : ∀ p ∈ triangleStrip, ‖triangleWeight p • (S₁ p - rotatePotential S p)‖ ≤ ε) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ p ∈ triangleStrip,
      ‖triangleWeight p • (rotatePotential (outgoingField S S' T) p -
        incomingField (flipField S') S₁ T p)‖ ≤ 2 * ε := by
  obtain ⟨C, hC⟩ := hS'.exists_bound
  obtain ⟨w₀, hw, hmod⟩ := exists_modulus_of_isStatic hS' hR hε
  set η := ε / (|C| + ‖diagI c‖ + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨L, hL1, hleft, hright⟩ := exists_cornerCoord_near_turn
    (show 0 < min (w₀ / 2) 1 by positivity)
  obtain ⟨K, hK⟩ := exists_forall_norm_le_of_endLimit
    ((endLimit_cornerDeriv_left.prodMk (EndLimit.const (1 : ℂ) (-1))).comp_contDiff
      (Φ := fun z : ℂ × ℂ => z.1 + z.2) (contDiff_fst.add contDiff_snd) |>.congr_limit
        (m := fun _ => 0) fun _ _ => by simp) hη0
  have hend : EndLimit (fun p => rotatePotential S p - diagI (-c)) (fun _ => 0) (-1) := by
    have he := endLimit_of_convergesAtEnd (hS.rotate.contDiffOn.mono
      (endRegion_one_subset_triangleStrip _)) contDiffOn_const hS.rotate.left
    exact ((he.prodMk (EndLimit.const (diagI (-c)) (-1))).comp_contDiff
      (Φ := fun z : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        z.1 - z.2) (contDiff_fst.sub contDiff_snd)).congr_limit fun _ _ => by simp
  obtain ⟨M, hM⟩ := exists_forall_norm_le_of_endLimit hend hε
  refine ⟨|R| + |R₁| + L + |K| + |M| + 2, fun T hT p hp => ?_⟩
  rw [ge_iff_le] at hT
  have hb := abs_nonneg R
  have hb₁ := abs_nonneg R₁
  have hK' := abs_nonneg K
  have hM' := abs_nonneg M
  have hρ : ∀ {D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ‖D‖ ≤ 2 * ε →
      ‖triangleWeight p • D‖ ≤ 2 * ε := fun hD => by
    rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
    exact (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans hD
  set x := cornerCoord p with hx
  have hxt : x ∈ triangleStrip := mapsTo_cornerCoord hp
  have hdeep : T ≤ x.2 → p.2 ≤ -T + 1 := fun h => by
    obtain ⟨-, -, hd⟩ := hright x hxt.1 (by linarith)
    rw [hx, cornerCoord_iterate_three hp, ← hx] at hd
    have h2 := ((norm_snd_le _).trans hd).trans (min_le_right _ _)
    rw [Real.norm_eq_abs, abs_le, Prod.snd_sub, turn_apply] at h2
    linarith [h2.1]
  have hsmall : p.2 ≤ -L → ‖x - turn p‖ ≤ w₀ / 2 ∧ |x.2 + p.2| ≤ 1 := fun h => by
    obtain ⟨-, -, hd⟩ := hleft p hp.1 h
    rw [← hx] at hd
    refine ⟨hd.trans (min_le_left _ _), ?_⟩
    have h2 := ((norm_snd_le _).trans hd).trans (min_le_right _ _)
    rwa [Real.norm_eq_abs, Prod.snd_sub, turn_apply, sub_neg_eq_add] at h2
  have hk : p.2 ≤ -|K| → ∀ (D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ‖D‖ ≤ |C| + ‖diagI c‖ →
      ‖(scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p)))
        (FloerAnalysis.Gauge.mulI d)).comp D + D‖ ≤ ε := fun h D hD => by
    refine (norm_scaleBy_conj_comp_add_le _ _).trans ?_
    refine (mul_le_mul (hK p hp.1 (by simp; linarith [le_abs_self K])) hD (norm_nonneg _)
      hη0.le).trans ?_
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (diagI c), abs_nonneg C]
  simp only [rotatePotential, ← hx, outgoingField, incomingField, flipField]
  split_ifs with hA hB hB
  · -- both glued
    obtain ⟨hd, h2⟩ := hsmall (by linarith)
    rw [abs_le] at h2
    refine hρ ?_
    set q₁ : ℝ × ℝ := (x.1, x.2 - 2 * T)
    set q₂ : ℝ × ℝ := turn (p.1, p.2 + 2 * T)
    have hq₁ : q₁ ∈ strip := ⟨hxt.1.1, mem_univ _⟩
    have hq₂ : q₂ ∈ strip := turn_mem_strip_iff.2 ⟨hp.1.1, mem_univ _⟩
    have hq : ‖S' q₁ - S' q₂‖ ≤ ε := hmod q₁ hq₁ q₂ hq₂ (lt_of_le_of_lt
      (le_of_eq_of_le (congrArg norm (by
        ext <;> simp [q₁, q₂, turn_apply]; ring)) hd) (by linarith))
    rw [sub_neg_eq_add]
    have h1 := hk (by linarith) (S' q₁)
      (by linarith [(hC q₁ hq₁).trans (le_abs_self C), norm_nonneg (diagI c)])
    refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add h1 (le_of_eq_of_le ?_ hq)).trans_eq
      (two_mul ε).symm)
    rw [add_sub_add_left_eq_sub, norm_sub_rev]
  · -- glued at the last corner only
    rw [not_le] at hB
    have hp1 := hdeep hA
    have h2 := abs_le.1 (hsmall (by linarith)).2
    refine hρ ?_
    rw [(hR x.1 _).1 (show x.2 - 2 * T ≤ -R by linarith [le_abs_self R]),
      (hR₁.2 p.1 p.2).1 (by linarith [le_abs_self R₁]), diagI_neg, sub_neg_eq_add]
    exact (hk (by linarith) _ (le_add_of_nonneg_left (abs_nonneg C))).trans (by linarith)
  · -- glued at the first corner only
    rw [not_le] at hA
    have h2 := abs_le.1 (hsmall (by linarith)).2
    refine hρ ?_
    rw [turn_apply, (hR _ _).1 (show -(p.2 + 2 * T) ≤ -R by linarith [le_abs_self R]), ← diagI_neg]
    exact (hM p hp.1 (by simp; linarith [le_abs_self M])).trans (by linarith)
  · refine (le_of_eq_of_le ?_ (hnear p hp)).trans (by linarith)
    rw [norm_smul, norm_smul, norm_sub_rev]
    rfl

end FarFloer.Signs
