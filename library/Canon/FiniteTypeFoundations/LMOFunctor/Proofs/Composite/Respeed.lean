/-
Changing the height and the end speeds of a straight presentation.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Height and end speeds of straight presentations

Moving the heights of the cube by an increasing map which is linear near the two faces changes
the end speeds of a straight presentation by one factor on each face, and its box to any height.
The tangle presented is the same: the filling is composed with a map of the cube which is inverse
to the move on the tubes and fixes the boundary.

## Main results

* `FiniteTypeFoundations.IsStraightPresentation.exists_respeed`.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- An increasing change of height with given slopes at the two faces. -/
theorem exists_heightChange {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (φ : ℝ → ℝ) (η : ℝ), 0 < η ∧ TangleB.IsIncrDiffeo φ ∧
      (∀ z, |z + 1| ≤ η → φ z = -1 + β * (z + 1)) ∧ ∀ z, |z - 1| ≤ η → φ z = 1 + α * (z - 1) := by
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (α + β) * η < 2 :=
    ⟨min (1 / 2) (1 / (α + β)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num),
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_lt (by
        rw [mul_one_div_cancel (by positivity)]; norm_num)⟩
  have hd : ∀ c d t : ℝ, deriv (fun x : ℝ => c * x + d) t = c := fun c d t => by
    rw [deriv_add_const, deriv_const_mul_field, deriv_id'', mul_one]
  obtain ⟨φ, hφ, hφ', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun x => β * x + (β - 1)) (g := fun x => α * x + (1 - α)) (by fun_prop) (by fun_prop)
    (fun t => by rw [hd]; exact hβ) (fun t => by rw [hd]; exact hα)
    (a := -1 + η) (b := 1 - η) (by linarith) (by nlinarith)
  refine ⟨φ, η, hη, ⟨hφ, hφ', fun y => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · let L := min (-1 + η) ((y - (β - 1)) / β)
    let U := max (1 - η) ((y - (1 - α)) / α)
    have hLU : L ≤ U := (min_le_left _ _).trans ((by linarith : -1 + η ≤ 1 - η).trans
      (le_max_left _ _))
    have hL : φ L ≤ y := by
      rw [hl L (min_le_left _ _)]
      have h : L ≤ (y - (β - 1)) / β := min_le_right _ _
      rw [le_div_iff₀ hβ] at h
      linarith
    have hU : y ≤ φ U := by
      rw [hr U (le_max_left _ _)]
      have h : (y - (1 - α)) / α ≤ U := le_max_right _ _
      rw [div_le_iff₀ hα] at h
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hLU hφ.continuous.continuousOn ⟨hL, hU⟩
    exact ⟨x, hx⟩
  · rw [hl z (by linarith [(abs_le.1 hz).2])]; ring
  · rw [hr z (by linarith [(abs_le.1 hz).1])]; ring

/-- The heights of the cube moved by `φ`. -/
def cubeHeightMap (φ : ℝ → ℝ) (q : Space) : Space :=
  !₂[q 0, q 1, φ (q 2)]

theorem contDiff_cubeHeightMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (cubeHeightMap φ) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_euclidean.1 contDiff_id 0
  · exact contDiff_euclidean.1 contDiff_id 1
  · exact hφ.comp (contDiff_euclidean.1 contDiff_id 2)

/-- The differential of a change of height stretches the last coordinate. -/
theorem fderiv_cubeHeightMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q v : Space) :
    fderiv ℝ (cubeHeightMap φ) q v = !₂[v 0, v 1, deriv φ (q 2) * v 2] := by
  have hΦ : HasFDerivAt (cubeHeightMap φ) (fderiv ℝ (cubeHeightMap φ) q) q :=
    ((contDiff_cubeHeightMap hφ).differentiable (by norm_num) q).hasFDerivAt
  let p : Fin 3 → Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i, HasFDerivAt (fun x => cubeHeightMap φ x i)
      ((p i).comp (fderiv ℝ (cubeHeightMap φ) q)) q := fun i => (p i).hasFDerivAt.comp q hΦ
  refine space_ext (DFunLike.congr_fun ((hp 0).unique (p 0).hasFDerivAt) v)
    (DFunLike.congr_fun ((hp 1).unique (p 1).hasFDerivAt) v) ?_
  have hd : HasDerivAt φ (deriv φ (q 2)) (q 2) :=
    (hφ.differentiable (by norm_num) _).hasDerivAt
  exact DFunLike.congr_fun ((hp 2).unique (hd.comp_hasFDerivAt q (p 2).hasFDerivAt)) v

/-- A change of height carries a tube along a framed curve to one along its image. -/
theorem IsTubeAlong.comp_cubeHeightMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {γ v : ℝ → Space}
    (hγ : ContDiff ℝ ∞ γ) {s : Set ℝ} {K : ℝ × ℂ → Space} (hK : IsTubeAlong γ v s K) :
    IsTubeAlong (cubeHeightMap φ ∘ γ) (fun t => fderiv ℝ (cubeHeightMap φ) (γ t) (v t)) s
      (cubeHeightMap φ ∘ K) := by
  have hΦ := contDiff_cubeHeightMap hφ
  refine ⟨hΦ.comp hK.1, fun t ht => ?_⟩
  obtain ⟨h0, c, d, hc, e⟩ := hK.2 t ht
  refine ⟨congrArg (cubeHeightMap φ) h0, c, d, hc, ?_⟩
  rw [fderiv_comp (t, (0 : ℂ)) (hΦ.differentiable (by norm_num) _)
      (hK.1.differentiable (by norm_num) _), ContinuousLinearMap.comp_apply, e, h0,
    map_add, map_smul, map_smul,
    fderiv_comp_deriv t (hΦ.differentiable (by norm_num) _) (hγ.differentiable (by norm_num) _)]

/-- A map of the cube which moves the heights as `φ` over a compact set inside the square and is
the identity on the boundary. -/
theorem exists_innerHeightChange {φ : ℝ → ℝ} (hφ : TangleB.IsIncrDiffeo φ) (h0 : φ (-1) = -1)
    (h1 : φ 1 = 1) {A : Set Space} (hA : IsCompact A)
    (hAin : ∀ q ∈ A, |q 0| < 1 ∧ |q 1| < 1) :
    ∃ P : standardCube ≃ₜ standardCube,
      (∀ q : standardCube, (q : Space) ∈ A → (P q : Space) = cubeHeightMap φ q) ∧
      ∀ q : standardCube, (q : Space) ∈ modelSurface 0 0 → P q = q := by
  obtain ⟨r, hr, hAr⟩ : ∃ r < (1 : ℝ), ∀ q ∈ A, max |q 0| |q 1| ≤ r := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, fun q hq => hq.elim⟩
    obtain ⟨q₀, hq₀, hmax⟩ := hA.exists_isMaxOn hne (f := fun q : Space => max |q 0| |q 1|)
      (by fun_prop)
    exact ⟨_, max_lt (hAin q₀ hq₀).1 (hAin q₀ hq₀).2, hmax⟩
  let χ : Space → ℝ := fun q => max 0 (min 1 ((1 - max |q 0| |q 1|) / (1 - r)))
  have hχ01 : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1 := fun q =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmaps : ∀ z ∈ Icc (-1 : ℝ) 1, φ z ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨h0 ▸ hφ.strictMono.monotone hz.1, h1 ▸ hφ.strictMono.monotone hz.2⟩
  let mv : Space → Space := fun q => !₂[q 0, q 1, q 2 + χ q * (φ (q 2) - q 2)]
  have hmem : ∀ q ∈ standardCube, mv q ∈ standardCube := fun q hq => by
    refine ⟨hq.1, hq.2.1, ?_⟩
    obtain ⟨c0, c1⟩ := hχ01 q
    have hm := hmaps (q 2) (abs_le.1 hq.2.2)
    obtain ⟨z0, z1⟩ := abs_le.1 hq.2.2
    show |q 2 + χ q * (φ (q 2) - q 2)| ≤ 1
    rw [abs_le]
    constructor <;> nlinarith [hm.1, hm.2]
  have hχc : Continuous χ := by
    have : (1 : ℝ) - r ≠ 0 := by linarith
    fun_prop
  have hmvc : Continuous mv := by
    have := hφ.contDiff.continuous
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hinj : ∀ q q' : Space, mv q = mv q' → q = q' := fun q q' e => by
    have e0 : q 0 = q' 0 := (congrArg (fun v : Space => v 0) e :)
    have e1 : q 1 = q' 1 := (congrArg (fun v : Space => v 1) e :)
    have e2 : q 2 + χ q * (φ (q 2) - q 2) = q' 2 + χ q' * (φ (q' 2) - q' 2) :=
      congrArg (fun v : Space => v 2) e
    have hχ : χ q' = χ q := by simp only [χ, e0, e1]
    rw [hχ] at e2
    obtain ⟨c0, c1⟩ := hχ01 q
    have mono : StrictMono fun z => z + χ q * (φ z - z) := fun a b hab => by
      have := hφ.strictMono hab
      show a + χ q * (φ a - a) < b + χ q * (φ b - b)
      rcases eq_or_lt_of_le c0 with h | h
      · rw [← h]; linarith
      · nlinarith
    exact space_ext e0 e1 (mono.injective e2)
  have hsurj : ∀ q ∈ standardCube, ∃ p ∈ standardCube, mv p = q := fun q hq => by
    obtain ⟨z, hz, hzq⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (f := fun z => z + χ q * (φ z - z))
      (by have := hφ.contDiff.continuous; fun_prop)
      (show q 2 ∈ Icc _ _ by
        simp only [h0, h1, sub_self, mul_zero, add_zero]; exact abs_le.1 hq.2.2)
    refine ⟨!₂[q 0, q 1, z], ⟨hq.1, hq.2.1, abs_le.2 hz⟩, space_ext rfl rfl ?_⟩
    exact hzq
  have : CompactSpace standardCube := isCompact_iff_compactSpace.1
    (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_standardCube, isBounded_standardCube⟩)
  let E : standardCube ≃ standardCube := Equiv.ofBijective (fun q => ⟨mv q, hmem q q.2⟩)
    ⟨fun q q' e => Subtype.ext (hinj _ _ (congrArg Subtype.val e :)), fun q => by
      obtain ⟨p, hp, e⟩ := hsurj q q.2
      exact ⟨⟨p, hp⟩, Subtype.ext e⟩⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := E)
    ((hmvc.comp continuous_subtype_val).subtype_mk _), fun q hq => ?_, fun q hq => ?_⟩
  · have hχ1 : χ q = 1 := by
      simp only [χ]
      rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith [hAr _ hq])),
        max_eq_right zero_le_one]
    refine space_ext rfl rfl ?_
    show (q : Space) 2 + χ q * (φ ((q : Space) 2) - (q : Space) 2) = φ ((q : Space) 2)
    rw [hχ1]; ring
  · refine Subtype.ext (space_ext rfl rfl ?_)
    show (q : Space) 2 + χ q * (φ ((q : Space) 2) - (q : Space) 2) = (q : Space) 2
    obtain ⟨hc, hn⟩ := mem_modelSurface_zero.1 hq
    by_cases hside : max |(q : Space) 0| |(q : Space) 1| = 1
    · simp only [χ, hside, sub_self, zero_div, min_eq_right zero_le_one, max_self, zero_mul,
        add_zero]
    · have hlt := lt_of_le_of_ne (max_le hc.1 hc.2.1) hside
      have h2 : |(q : Space) 2| = 1 := le_antisymm hc.2.2 (not_lt.1 fun h =>
        hn ⟨(max_lt_iff.1 hlt).1, (max_lt_iff.1 hlt).2, h⟩)
      rcases (abs_eq zero_le_one).1 h2 with h | h <;> rw [h]
      · rw [h1, sub_self, mul_zero, add_zero]
      · rw [h0, sub_self, mul_zero, add_zero]

/-- **Any height and any end speeds, one factor for each face.** -/
theorem IsStraightPresentation.exists_respeed {S : FramedTangleB (g + f) k}
    {T : BottomTopTangle g f} {c : ArcIndex g f → ℝ} (hS : IsStraightPresentation S T c)
    {H α β : ℝ} (hH : 0 < H) (hα : 0 < α) (hβ : 0 < β) :
    ∃ S' : FramedTangleB (g + f) k, S'.FreeEndIsotopic S ∧ S'.height = H ∧
      IsStraightPresentation S' T fun a => (if ArcIndex.isTop a then α else β) * c a := by
  obtain ⟨hw, hc, K, J, δ, hδ, hT, hK, hfr, hF⟩ := hS
  obtain ⟨φ, η, hη, hφ, hlo, hhi⟩ := exists_heightChange hα hβ
  have h0 : φ (-1) = -1 := by rw [hlo _ (by simpa using hη.le)]; ring
  have h1 : φ 1 = 1 := by rw [hhi _ (by simpa using hη.le)]; ring
  have hh := S.height_pos
  let ζ : ℝ → ℝ := fun z => H / 2 * (φ (2 / S.height * z - 1) + 1)
  have hζd : ∀ z, HasDerivAt ζ (H / S.height * deriv φ (2 / S.height * z - 1)) z := fun z => by
    have hl : HasDerivAt (fun z => 2 / S.height * z - 1) (2 / S.height) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 / S.height)).sub_const 1
    have := (((hφ.hasDerivAt _).comp z hl).add_const (1 : ℝ)).const_mul (H / 2)
    exact this.congr_deriv (by ring)
  have hζ : TangleB.IsIncrDiffeo ζ := by
    refine ⟨contDiff_const.mul ((hφ.contDiff.comp (by fun_prop)).add contDiff_const),
      fun z => by rw [(hζd z).deriv]; exact mul_pos (div_pos hH hh) (hφ.deriv_pos _), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hφ.surjective (2 / H * y - 1)
    refine ⟨S.height / 2 * (x + 1), ?_⟩
    show H / 2 * (φ (2 / S.height * (S.height / 2 * (x + 1)) - 1) + 1) = y
    rw [show 2 / S.height * (S.height / 2 * (x + 1)) - 1 = x by field_simp; ring, hx]
    field_simp
    ring
  have hζ0 : ζ 0 = 0 := by simp [ζ, h0]
  have hζh : ζ S.height = H := by
    show H / 2 * (φ (2 / S.height * S.height - 1) + 1) = H
    rw [div_mul_cancel₀ _ hh.ne', show (2 : ℝ) - 1 = 1 by norm_num, h1]; ring
  let S' := S.rescale (fun t => t) ζ TangleB.isIncrDiffeo_id hζ rfl hζ0
  have hbox : ∀ p : ℝ × ℝ × ℝ, boxToCube S'.toTangleB (p.1, p.2.1, ζ p.2.2) =
      cubeHeightMap φ (boxToCube S.toTangleB p) := fun p => by
    refine space_ext rfl rfl ?_
    show 2 * ζ p.2.2 / ζ S.height - 1 = φ (2 * p.2.2 / S.height - 1)
    rw [hζh, show 2 * p.2.2 / S.height = 2 / S.height * p.2.2 by ring]
    simp only [ζ]
    field_simp
    ring
  have hlin : ∀ p v : ℝ × ℝ × ℝ,
      boxToCubeLinear S'.toTangleB (deriv (fun t : ℝ => t) p.1 * v.1, v.2.1,
        deriv ζ p.2.2 * v.2.2) =
      fderiv ℝ (cubeHeightMap φ) (boxToCube S.toTangleB p) (boxToCubeLinear S.toTangleB v) :=
    fun p v => by
    rw [fderiv_cubeHeightMap hφ.contDiff, (hζd _).deriv]
    refine space_ext ?_ rfl ?_
    · show 2 * (deriv (fun t : ℝ => t) p.1 * v.1) / S.width = 2 * v.1 / S.width
      simp
    · show 2 * (H / S.height * deriv φ (2 / S.height * p.2.2 - 1) * v.2.2) / ζ S.height =
        deriv φ (2 * p.2.2 / S.height - 1) * (2 * v.2.2 / S.height)
      rw [hζh, show 2 * p.2.2 / S.height = 2 / S.height * p.2.2 by ring]
      field_simp
  have tube : ∀ (γ v : ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ γ → ∀ (s : Set ℝ) (L : ℝ × ℂ → Space),
      IsTubeAlong (fun t => boxToCube S.toTangleB (γ t))
        (fun t => boxToCubeLinear S.toTangleB (v t)) s L →
      IsTubeAlong (fun t => boxToCube S'.toTangleB ((γ t).1, (γ t).2.1, ζ (γ t).2.2))
        (fun t => boxToCubeLinear S'.toTangleB (deriv (fun t : ℝ => t) (γ t).1 * (v t).1,
          (v t).2.1, deriv ζ (γ t).2.2 * (v t).2.2)) s (cubeHeightMap φ ∘ L) := by
    intro γ v hγ s L hL
    simp only [hbox, hlin]
    exact hL.comp_cubeHeightMap hφ.contDiff (contDiff_boxToCube_comp _ hγ)
  have hWi : Function.Injective (cubeHeightMap φ) := fun q q' e =>
    space_ext (congrArg (fun v : Space => v 0) e :) (congrArg (fun v : Space => v 1) e :)
      (hφ.strictMono.injective (congrArg (fun v : Space => v 2) e :))
  have hWopen : ∀ q ∈ openCube, cubeHeightMap φ q ∈ openCube := fun q hq => by
    refine ⟨hq.1, hq.2.1, abs_lt.2 ⟨?_, ?_⟩⟩
    · show -1 < φ (q 2)
      rw [← h0]; exact hφ.strictMono (abs_lt.1 hq.2.2).1
    · show φ (q 2) < 1
      rw [← h1]; exact hφ.strictMono (abs_lt.1 hq.2.2).2
  have hWend : ∀ (a : ArcIndex g f) (b : Bool) (w : ℂ),
      cubeHeightMap φ (endPoint a b w : Space) = endPoint a b w := fun a b w => by
    refine space_ext rfl rfl ?_
    show φ ((endPoint a b w : Space) 2) = _
    rw [endPoint, facePoint_apply_two]
    cases ArcIndex.isTop a
    · exact h0
    · exact h1
  let K' : ArcIndex g f → ℝ × ℂ → Space := fun a => cubeHeightMap φ ∘ K a
  let J' : Fin k → ℝ × ℂ → Space := fun j => cubeHeightMap φ ∘ J j
  have hT' : AreTubesOf S' K' J' := by
    obtain ⟨hKt, hJt, hend, hin, hJ, hKinj, hJinj, hdis⟩ := hT
    refine ⟨fun a => tube _ _ (S.arc_contDiff _) _ _ (hKt a),
      fun j => tube _ _ (S.circle_contDiff _) _ _ (hJt j), fun a w hw => ?_,
      fun a t ht w hw => hWopen _ (hin a t ht w hw),
      fun j t w hw => ⟨hWopen _ (hJ j t w hw).1, congrArg (cubeHeightMap φ) (hJ j t w hw).2⟩,
      fun p hp q hq e => hKinj hp hq (hWi e), fun p hp q hq e => hJinj hp hq (hWi e),
      fun a j t w t' w' h1 h2 h3 e => hdis a j t w t' w' h1 h2 h3 (hWi e)⟩
    obtain ⟨e0, e1⟩ := hend a w hw
    exact ⟨(congrArg (cubeHeightMap φ) e0).trans (hWend a false w),
      (congrArg (cubeHeightMap φ) e1).trans (hWend a true w)⟩
  refine ⟨S', (FramedTangleB.IsRescaling.isotopic (FramedTangleB.isRescaling_rescale S
    TangleB.isIncrDiffeo_id hζ rfl hζ0)).freeEndIsotopic.symm, hζh, hw, fun a => ?_, ?_⟩
  · show 0 < (if ArcIndex.isTop a then α else β) * c a
    split_ifs
    · exact mul_pos hα (hc a)
    · exact mul_pos hβ (hc a)
  obtain ⟨δ', hδ', hδle, hδη⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ a, c a * δ' ≤ η := by
    have hs : ∀ a, c a ≤ ∑ b, c b := fun a =>
      Finset.single_le_sum (fun b _ => (hc b).le) (Finset.mem_univ a)
    have hpos : (0 : ℝ) < 1 + ∑ b, c b :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun b _ => (hc b).le)
    refine ⟨min δ (η / (1 + ∑ b, c b)), lt_min hδ (div_pos hη hpos), min_le_left _ _,
      fun a => ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (hc a).le).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [hs a]
  refine ⟨K', J', δ', hδ', hT', fun a w t ht => ?_, fun i t ht h => ?_, ?_⟩
  · obtain ⟨e0, e1⟩ := hK a w t (ht.trans_le hδle)
    have hb : |c a * t| ≤ η := by
      rw [abs_mul, abs_of_pos (hc a)]
      exact (mul_le_mul_of_nonneg_left ht.le (hc a).le).trans (hδη a)
    have key : ∀ (b : Bool) (s : ℝ), |s| ≤ η →
        cubeHeightMap φ (flatEnd a b w + s • inward a) =
          flatEnd a b w + ((if ArcIndex.isTop a then α else β) * s) • inward a := fun b s hs => by
      refine space_ext ?_ ?_ ?_ <;> simp only [cubeHeightMap, flatEnd, inward]
      · cases ArcIndex.isTop a <;> simp
      · cases ArcIndex.isTop a <;> simp
      cases ArcIndex.isTop a
      · simp [faceHeight]
        rw [hlo _ (by simpa using hs)]
        ring
      · simp [faceHeight]
        rw [hhi _ (by rw [show 1 + -s - 1 = -s by ring, abs_neg]; exact hs)]
        ring
    refine ⟨(congrArg (cubeHeightMap φ) e0).trans
        ((key false _ hb).trans (by simp only [mul_assoc])),
      (congrArg (cubeHeightMap φ) e1).trans ?_⟩
    rw [sub_eq_add_neg, ← neg_smul, key true _ (by rwa [abs_neg]), sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  · show (deriv (fun t : ℝ => t) (S.arc i t).1 * (S.arcFrame i t).1, (S.arcFrame i t).2.1,
      deriv ζ (S.arc i t).2.2 * (S.arcFrame i t).2.2) = _
    rw [hfr i t ht (h.imp (fun h => h.trans_le hδle) fun h => lt_of_le_of_lt (by linarith) h)]
    simp
  -- the filling
  obtain ⟨hm, ν, hmi, hνi, hcov, hmeet, hparam, htube, hglue⟩ := hF
  obtain ⟨P, hPA, hPQ⟩ := exists_innerHeightChange hφ h0 h1 hT.isCompact_tubeSet
    fun q hq => ⟨(hT.tubeSet_stretched hq).1, (hT.tubeSet_stretched hq).2.1⟩
  have hJc : ∀ j t (w : ℂ), ‖w‖ ≤ 2 → J j (t, w) ∈ standardCube := fun j t w hw =>
    openCube_subset_standardCube (hT.2.2.2.2.1 j t w hw).1
  have hPJ : ∀ j t (w : ℂ) (hw : ‖w‖ ≤ 2), (P ⟨_, hJc j t w hw⟩ : Space) = J' j (t, w) :=
    fun j t w hw => hPA _ (hT.mem_tubeSet_circle j t hw)
  have hmem : ∀ q : cubeExterior J', (P.symm ⟨q, q.2.1⟩ : Space) ∈ cubeExterior J := fun q => by
    refine ⟨(P.symm ⟨q, q.2.1⟩).2, fun hq => q.2.2 ?_⟩
    obtain ⟨j, ⟨t, w⟩, hw1, e⟩ := mem_iUnion.1 hq
    refine mem_iUnion.2 ⟨j, (t, w), hw1, ?_⟩
    have hw2 := (show ‖w‖ < 1 from hw1).le.trans one_le_two
    rw [← hPJ j t w hw2, show (⟨_, hJc j t w hw2⟩ : standardCube) = P.symm ⟨q, q.2.1⟩ from
      Subtype.ext e, P.apply_symm_apply]
  have hback : ∀ (q : cubeExterior J') (x : standardCube), (P x : Space) = q →
      (P.symm ⟨q, q.2.1⟩ : Space) = x := fun q x e => by
    rw [show (⟨q, q.2.1⟩ : standardCube) = P x from Subtype.ext e.symm, P.symm_apply_apply]
  let h' : C(cubeExterior J', T.carrier) := hm.comp
    ⟨fun q => ⟨_, hmem q⟩, (continuous_subtype_val.comp (P.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun q : cubeExterior J' => q.2.1))).subtype_mk _⟩
  refine ⟨h', ν, fun q q' e => ?_, hνi, ?_, fun q j p e => hmeet _ j p e,
    fun q q' e => ?_, fun q a p e => ?_, fun q j t θ e => ?_⟩
  · have e' : (P.symm ⟨q, q.2.1⟩ : standardCube) = P.symm ⟨q', q'.2.1⟩ :=
      Subtype.ext (congrArg Subtype.val (hmi e) :)
    exact Subtype.ext (congrArg Subtype.val (P.symm.injective e') :)
  · refine eq_univ_of_forall fun x => (hcov.symm.subset (mem_univ x)).imp ?_ id
    rintro ⟨y, rfl⟩
    have hyJ : (P ⟨y, y.2.1⟩ : Space) ∈ cubeExterior J' := by
      refine ⟨(P ⟨y, y.2.1⟩).2, fun hq => y.2.2 ?_⟩
      obtain ⟨j, ⟨t, w⟩, hw1, e⟩ := mem_iUnion.1 hq
      refine mem_iUnion.2 ⟨j, (t, w), hw1, ?_⟩
      have hw2 := (show ‖w‖ < 1 from hw1).le.trans one_le_two
      exact congrArg Subtype.val (P.injective (Subtype.ext ((hPJ j t w hw2).trans e)) :
        (⟨_, hJc j t w hw2⟩ : standardCube) = ⟨y, y.2.1⟩)
    exact ⟨⟨_, hyJ⟩, congrArg hm (Subtype.ext (hback ⟨_, hyJ⟩ ⟨y, y.2.1⟩ rfl))⟩
  · refine hparam _ q' (hback q ⟨q', (mem_modelSurface_zero.1 q'.2).1⟩ ?_)
    rw [hPQ _ q'.2]
    exact e.symm
  · have hA := hT.mem_tubeSet_arc a p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
    obtain ⟨c0, c1, c2, -⟩ := hT.tubeSet_stretched hA
    refine htube _ a p (hback q ⟨_, c0.le, c1.le, c2⟩ ?_)
    rw [hPA _ hA]
    exact e.symm
  · refine hglue _ j t θ (hback q ⟨_, hJc j t _ ((Circle.norm_coe _).trans_le one_le_two)⟩ ?_)
    rw [hPJ _ _ _ ((Circle.norm_coe _).trans_le one_le_two)]
    exact e.symm

end FiniteTypeFoundations

end
