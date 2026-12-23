/-
The tubes of the handles of the standard surface, as parametrised annuli.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface

/-!
# The standard surface as a square with tubes

`F_g` is covered by its part at height zero and the tubes of its handles, each parametrised by
the parameter along the handle and the angle around it, as `handleTubePoint` does.  A map on the
two parts which agrees at the feet is a map of `F_g`, and moving an embedded compact piece by a
homeomorphism which fixes the rest gives a homeomorphism.

## Main results

* `FiniteTypeFoundations.handleTube`: the tubes.
* `FiniteTypeFoundations.exists_map_standardSurface`: maps given on the two parts.
* `FiniteTypeFoundations.exists_homeomorph_of_moved`: moving an embedded piece.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations

/-- A map given on two closed sets which cover, through a parametrisation of the first. -/
theorem exists_map_of_cover {P X Y : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {b : P → X} (hb : Continuous b)
    (hbi : Function.Injective b) {Z : Set X} (hZ : IsClosed Z) (hcov : range b ∪ Z = univ)
    {u : P → Y} (hu : Continuous u) {v : X → Y} (hv : ContinuousOn v Z)
    (huv : ∀ p, b p ∈ Z → u p = v (b p)) :
    ∃ F : C(X, Y), (∀ p, F (b p) = u p) ∧ ∀ x ∈ Z, F x = v x := by
  have he : IsClosedEmbedding b := hb.isClosedEmbedding hbi
  let F : X → Y := Function.extend b u v
  have hFb : ∀ p, F (b p) = u p := hbi.extend_apply u v
  have hFZ : ∀ x ∈ Z, F x = v x := fun x hx => by
    by_cases h : x ∈ range b
    · obtain ⟨p, rfl⟩ := h
      rw [hFb, huv p hx]
    · exact Function.extend_apply' u v x (fun ⟨p, hp⟩ => h ⟨p, hp⟩)
  refine ⟨⟨F, ?_⟩, hFb, hFZ⟩
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ (hv.congr hFZ) he.isClosed_range hZ
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hu.comp he.isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
  obtain ⟨_, p, rfl⟩ := x
  exact (congrArg u (he.isEmbedding.toHomeomorph.symm_apply_apply p)).trans (hFb p).symm

/-- An embedded compact piece moved by a homeomorphism fixing its points outside the piece. -/
theorem exists_homeomorph_of_moved {P X : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X] {b : P → X} (hb : Continuous b) (hbi : Function.Injective b)
    {Z : Set X} (hZ : IsClosed Z) (hcov : range b ∪ Z = univ) (e : P ≃ₜ P)
    (he : ∀ p, b p ∈ Z → e p = p) :
    ∃ F : X ≃ₜ X, (∀ p, F (b p) = b (e p)) ∧ ∀ x ∈ Z, F x = x := by
  obtain ⟨F, hF, hFZ⟩ := exists_map_of_cover hb hbi hZ hcov (hb.comp e.continuous) continuousOn_id
    fun p hp => congrArg b (he p hp)
  obtain ⟨G, hG, hGZ⟩ := exists_map_of_cover hb hbi hZ hcov (hb.comp e.symm.continuous)
    continuousOn_id fun p hp => congrArg b ((e.symm_apply_eq).2 (he p hp).symm)
  have hc : ∀ x, x ∈ range b ∨ x ∈ Z := fun x => hcov.symm.subset (mem_univ x)
  exact ⟨{ toFun := F
           invFun := G
           left_inv := fun x => by
            rcases hc x with ⟨p, rfl⟩ | hx
            · simp only [hF, hG, Function.comp_apply, e.symm_apply_apply]
            · simp only [hFZ x hx, id, hGZ x hx]
           right_inv := fun x => by
            rcases hc x with ⟨p, rfl⟩ | hx
            · simp only [hF, hG, Function.comp_apply, e.apply_symm_apply]
            · simp only [hGZ x hx, id, hFZ x hx]
           continuous_toFun := F.continuous
           continuous_invFun := G.continuous }, hF, hFZ⟩

variable {g : ℕ}

/-- The part of `F_g` at height zero. -/
def flatPart (g : ℕ) : Set (standardSurface g) :=
  {x | (x : Space) 2 = 0}

theorem isClosed_flatPart (g : ℕ) : IsClosed (flatPart g) :=
  isClosed_eq ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
    continuous_const

theorem handleCoord_handleTubePoint (i : Fin g) (t θ : ℝ) :
    handleCoord g i (handleTubePoint i t θ) = (1 / 4 + Real.sin θ / 12) * Real.cos (π * t) := by
  rw [handleTubePoint, handleCoord_handlePoint, sub_self, add_zero]

theorem handleTubePoint_apply_one (i : Fin g) (t θ : ℝ) :
    handleTubePoint i t θ 1 = -(Real.cos θ / 12) := rfl

theorem handleTubePoint_apply_two (i : Fin g) (t θ : ℝ) :
    handleTubePoint i t θ 2 = (1 / 4 + Real.sin θ / 12) * Real.sin (π * t) := rfl

/-- The strip over the tube of handle `i`: the point at parameter `t`, clamped, and angle `θ`. -/
def tubeStrip (i : Fin g) : C(ℝ × ℝ, standardSurface g) where
  toFun q := ⟨handleTubePoint i (projIcc (0 : ℝ) 1 zero_le_one q.1) q.2, handleTubePoint_mem i _ _⟩
  continuous_toFun := ((continuous_handleTubePoint i).comp
    ((continuous_subtype_val.comp ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
      continuous_fst)).prodMk continuous_snd)).subtype_mk _

theorem coe_tubeStrip (i : Fin g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    (tubeStrip i (t, θ) : Space) = handleTubePoint i t θ := by
  show handleTubePoint i (projIcc (0 : ℝ) 1 zero_le_one t) θ = _
  rw [projIcc_of_mem zero_le_one ht]

/-- The point of handle `i` with the parameter `t` and the disc coordinate `ζ` on its circle. -/
def tubePoint (i : Fin g) (t : ℝ) (ζ : Circle) : Space :=
  handlePoint i ((1 / 4 + (ζ : ℂ).im / 12) * Real.cos (π * t)) (-((ζ : ℂ).re / 12))
    ((1 / 4 + (ζ : ℂ).im / 12) * Real.sin (π * t))

theorem tubePoint_exp (i : Fin g) (t θ : ℝ) :
    tubePoint i t (Circle.exp θ) = handleTubePoint i t θ := by
  simp [tubePoint, handleTubePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re]

theorem continuous_tubePoint (i : Fin g) :
    Continuous fun p : I × Circle => tubePoint i p.1 p.2 := by
  unfold tubePoint handlePoint; fun_prop

theorem tubePoint_mem (i : Fin g) (t : I) (ζ : Circle) : tubePoint i t ζ ∈ standardSurface g := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
  rw [tubePoint_exp]
  exact handleTubePoint_mem i t θ

/-- The tubes of all the handles. -/
def handleTube (g : ℕ) : C(Fin g × I × Circle, standardSurface g) where
  toFun p := ⟨tubePoint p.1 p.2.1 p.2.2, tubePoint_mem _ _ _⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_prod_of_discrete_left.2 fun i => continuous_tubePoint i) _

theorem handleTube_exp (i : Fin g) (t : I) (θ : ℝ) :
    handleTube g (i, t, Circle.exp θ) = tubeStrip i ((t : ℝ), θ) :=
  Subtype.ext ((tubePoint_exp i t θ).trans (coe_tubeStrip i t.2 θ).symm)

theorem coreDistSq_handleTubePoint (i : Fin g) (t θ : ℝ) :
    √(handleCoord g i (handleTubePoint i t θ) ^ 2 + handleTubePoint i t θ 2 ^ 2) =
        1 / 4 + Real.sin θ / 12 ∧
      coreDistSq g i (handleTubePoint i t θ) = (1 / 12) ^ 2 := by
  have h : √(handleCoord g i (handleTubePoint i t θ) ^ 2 + handleTubePoint i t θ 2 ^ 2) =
      1 / 4 + Real.sin θ / 12 := by
    rw [handleCoord_handleTubePoint, handleTubePoint_apply_two, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (by linarith [Real.neg_one_le_sin θ])]
  refine ⟨h, ?_⟩
  rw [coreDistSq, h, handleTubePoint_apply_one]
  linear_combination (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq θ

theorem abs_handleCoord_handleTubePoint (i : Fin g) (t θ : ℝ) :
    |handleCoord g i (handleTubePoint i t θ)| ≤ 1 / 3 :=
  abs_handleCoord_le_of_coreDistSq_le (coreDistSq_handleTubePoint i t θ).2.le

theorem handleTube_injective (g : ℕ) : Function.Injective (handleTube g) := by
  rintro ⟨i, t, ζ⟩ ⟨j, s, η⟩ e
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective η
  rw [handleTube_exp, handleTube_exp] at e
  have e' := congrArg Subtype.val e
  rw [coe_tubeStrip i t.2, coe_tubeStrip j s.2] at e'
  obtain ⟨hr, hd⟩ := coreDistSq_handleTubePoint i t θ
  obtain ⟨hr', -⟩ := coreDistSq_handleTubePoint j s φ
  have hij : i = j := by
    by_contra hne
    have := lt_coreDistSq_of_ne hne (lt_of_le_of_lt
      (abs_handleCoord_handleTubePoint j s φ) (by norm_num))
    rw [← e', hd] at this
    exact lt_irrefl _ this
  subst hij
  have hsin : Real.sin θ = Real.sin φ := by rw [e', hr'] at hr; linarith
  have hcos : Real.cos θ = Real.cos φ := by
    have := congrArg (fun q : Space => q 1) e'
    simp only [handleTubePoint_apply_one] at this
    linarith
  have ht : (t : ℝ) = (s : ℝ) := by
    have := congrArg (handleCoord g i) e'
    rw [handleCoord_handleTubePoint, handleCoord_handleTubePoint, hsin] at this
    have h2 := mul_left_cancel₀ (by linarith [Real.neg_one_le_sin φ]) this
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩
      ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩ h2)
  refine Prod.ext rfl (Prod.ext (Subtype.ext ht) (Circle.ext ?_))
  apply Complex.ext <;>
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, hsin, hcos]

theorem range_handleTube_union_flatPart (g : ℕ) : range (handleTube g) ∪ flatPart g = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨i, hi⟩
  · exact Or.inr h
  refine Or.inl ?_
  set q : Space := (x : Space)
  set r := √(handleCoord g i q ^ 2 + q 2 ^ 2) with hr
  have hb := bounds_of_coreDistSq_le hi.le
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hb.1
  have hsq : r ^ 2 = handleCoord g i q ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hu : ‖(⟨-(12 * q 1), 12 * (r - 1 / 4)⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    have : (r - 1 / 4) ^ 2 + q 1 ^ 2 = (1 / 12) ^ 2 := hi
    linear_combination 144 * this
  have hc : |handleCoord g i q / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr0, div_le_one hr0]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨(i, ⟨Real.arccos (handleCoord g i q / r) / π, ?_, ?_⟩,
    ⟨⟨-(12 * q 1), 12 * (r - 1 / 4)⟩, by simpa [Submonoid.unitSphere] using hu⟩), Subtype.ext ?_⟩
  · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  · exact (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
  · show tubePoint i (Real.arccos (handleCoord g i q / r) / π)
      ⟨⟨-(12 * q 1), 12 * (r - 1 / 4)⟩, _⟩ = q
    simp only [tubePoint]
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2,
      Real.sin_arccos]
    conv_rhs => rw [← handlePoint_handleCoord i q]
    congr 1
    · field_simp; ring
    · ring
    · rw [show 1 - (handleCoord g i q / r) ^ 2 = (q 2 / r) ^ 2 by
        field_simp; linarith, Real.sqrt_sq (div_nonneg x.2.2.2.1 hr0.le)]
      field_simp; ring

/-- **A map of `F_g`** given on the flat part and on the tubes. -/
theorem exists_map_standardSurface {Y : Type*} [TopologicalSpace Y]
    {v : standardSurface g → Y} (hv : ContinuousOn v (flatPart g))
    {u : Fin g × I × Circle → Y} (hu : Continuous u)
    (huv : ∀ p, handleTube g p ∈ flatPart g → u p = v (handleTube g p)) :
    ∃ F : C(standardSurface g, Y), (∀ p, F (handleTube g p) = u p) ∧ ∀ x ∈ flatPart g, F x = v x :=
  exists_map_of_cover (handleTube g).continuous (handleTube_injective g) (isClosed_flatPart g)
    (range_handleTube_union_flatPart g) hu hv huv

/-- A point of a tube is at height zero exactly at the two ends. -/
theorem handleTube_mem_flatPart_iff (i : Fin g) (t : I) (ζ : Circle) :
    handleTube g (i, t, ζ) ∈ flatPart g ↔ t = 0 ∨ t = 1 := by
  show (1 / 4 + (ζ : ℂ).im / 12) * Real.sin (π * t) = 0 ↔ _
  have hζ : 0 < 1 / 4 + (ζ : ℂ).im / 12 := by
    linarith [(abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans_eq (Circle.norm_coe ζ))).1]
  rw [mul_eq_zero, or_iff_right hζ.ne']
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => hc.1 (Subtype.ext e.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => hc.2 (Subtype.ext e)
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (mul_lt_of_lt_one_right Real.pi_pos h1)).ne' h
  · rintro (rfl | rfl) <;> simp

end FiniteTypeFoundations
