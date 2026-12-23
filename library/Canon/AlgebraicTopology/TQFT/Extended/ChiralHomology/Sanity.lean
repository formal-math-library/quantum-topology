/-
Tests of the definitions on rectilinear embeddings of the open unit disk.
-/
import Canon.AlgebraicTopology.TQFT.Extended.ChiralHomology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Algebra.Module.Basic

noncomputable section

namespace EuclideanSpace.RectilinearSanity

open Metric Topology

/-- The Euclidean space of dimension `n`, the ambient space of the open unit disk. -/
abbrev E (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ### Maps of the disk to itself used in the tests -/

/-- The restriction to the open unit disk of the affine map `x ↦ c • x + v`, for `|c| + ‖v‖ < 1`.
The scalar `c` may be zero or negative here. -/
def affineDisk (c : ℝ) (v : E n) (h : |c| + ‖v‖ < 1) : unitDisk n → unitDisk n := fun x =>
  ⟨c • (x : E n) + v, by
    have hx : ‖(x : E n)‖ < 1 := mem_ball_zero_iff.1 x.2
    rw [mem_ball_zero_iff]
    calc ‖c • (x : E n) + v‖ ≤ ‖c • (x : E n)‖ + ‖v‖ := norm_add_le _ _
      _ = |c| * ‖(x : E n)‖ + ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |c| + ‖v‖ := by nlinarith [abs_nonneg c, norm_nonneg (x : E n)]
      _ < 1 := h⟩

theorem affineDisk_coe (c : ℝ) (v : E n) (h : |c| + ‖v‖ < 1) (x : unitDisk n) :
    (affineDisk c v h x : E n) = c • (x : E n) + v :=
  rfl

/-- The origin of the open unit disk. -/
def origin (n : ℕ) : unitDisk n :=
  ⟨0, mem_ball_self one_pos⟩

/-- The point `(1/2) e₀` of the open unit disk of dimension `n + 1`. -/
def halfPoint (n : ℕ) : unitDisk (n + 1) :=
  ⟨(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
    rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single]
    norm_num⟩

theorem halfPoint_coe (n : ℕ) :
    (halfPoint n : E (n + 1)) = (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :=
  rfl

theorem halfPoint_coe_ne_zero (n : ℕ) : (halfPoint n : E (n + 1)) ≠ 0 := by
  rw [halfPoint_coe]
  intro h
  have := congrArg (fun x : E (n + 1) => x 0) h
  simp at this

/-! ### Examples -/

/-- The identity of the disk is rectilinear, with scaling `1` and translation `0`. -/
theorem isRectilinearEmbedding_id (n : ℕ) : IsRectilinearEmbedding (id : unitDisk n → unitDisk n) :=
  ⟨1, one_pos, 0, fun x => by simp⟩

/-- The identity of the one-dimensional disk, the open interval `(-1, 1)`, is rectilinear. -/
theorem isRectilinearEmbedding_id_one :
    IsRectilinearEmbedding (id : unitDisk 1 → unitDisk 1) :=
  isRectilinearEmbedding_id 1

/-- Scaling by `c > 0` and translating by `v`, for `c + ‖v‖ < 1`, is rectilinear. -/
theorem isRectilinearEmbedding_affineDisk {c : ℝ} (hc : 0 < c) (v : E n) (h : |c| + ‖v‖ < 1) :
    IsRectilinearEmbedding (affineDisk c v h) :=
  ⟨c, hc, v, fun _ => rfl⟩

/-- The map `x ↦ x / 2 + e₀ / 4` of the plane disk, which shrinks the disk onto the disk of
radius `1 / 2` centred at `(1 / 4, 0)`. -/
theorem isRectilinearEmbedding_half_add_quarter :
    IsRectilinearEmbedding
      (affineDisk (1 / 2) ((1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (by rw [norm_smul, PiLp.norm_single]; norm_num [abs_of_pos])) :=
  isRectilinearEmbedding_affineDisk (by norm_num) _ _

/-- In dimension zero the disk is a point and its only self-map is rectilinear. -/
theorem isRectilinearEmbedding_of_dim_zero (f : unitDisk 0 → unitDisk 0) :
    IsRectilinearEmbedding f :=
  ⟨1, one_pos, 0, fun _ => PiLp.ext fun i => i.elim0⟩

/-! ### First properties -/

/-- A rectilinear embedding multiplies differences by its scaling factor, so it turns no
direction. -/
theorem exists_sub_eq_smul_sub {f : unitDisk n → unitDisk n} (hf : IsRectilinearEmbedding f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : unitDisk n,
      (f x : E n) - f y = c • ((x : E n) - y) := by
  obtain ⟨c, hc, v, hv⟩ := hf
  refine ⟨c, hc, fun x y => ?_⟩
  rw [hv x, hv y, smul_sub]
  abel

/-- A rectilinear embedding is injective. -/
theorem injective {f : unitDisk n → unitDisk n} (hf : IsRectilinearEmbedding f) :
    Function.Injective f := by
  obtain ⟨c, hc, v, hv⟩ := hf
  intro x y hxy
  have h := congrArg (Subtype.val : unitDisk n → E n) hxy
  rw [hv x, hv y, add_left_inj] at h
  exact Subtype.ext (smul_right_injective _ hc.ne' h)

/-- A rectilinear embedding is an open embedding of the disk into itself. -/
theorem isOpenEmbedding {f : unitDisk n → unitDisk n} (hf : IsRectilinearEmbedding f) :
    IsOpenEmbedding f := by
  obtain ⟨c, hc, v, hv⟩ := hf
  have hval : IsOpenEmbedding (Subtype.val : unitDisk n → E n) :=
    isOpen_ball.isOpenEmbedding_subtypeVal
  let φ : (E n) ≃ₜ (E n) :=
    (Homeomorph.smulOfNeZero c hc.ne').trans (Homeomorph.addRight v)
  have hcomp : (Subtype.val : unitDisk n → E n) ∘ f = φ ∘ Subtype.val := by
    funext x
    exact hv x
  refine IsOpenEmbedding.of_comp _ hval ?_
  rw [hcomp]
  exact φ.isOpenEmbedding.comp hval

/-- The composite of two rectilinear embeddings is rectilinear. -/
theorem comp {f g : unitDisk n → unitDisk n} (hf : IsRectilinearEmbedding f)
    (hg : IsRectilinearEmbedding g) : IsRectilinearEmbedding (g ∘ f) := by
  obtain ⟨c₁, hc₁, v₁, h₁⟩ := hf
  obtain ⟨c₂, hc₂, v₂, h₂⟩ := hg
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, c₂ • v₁ + v₂, fun x => ?_⟩
  simp only [Function.comp_apply, h₂, h₁, smul_add, smul_smul, add_assoc]

/-- The translation vector of a rectilinear embedding is its value at the origin. -/
theorem translation_eq {f : unitDisk n → unitDisk n} {c : ℝ} {v : E n}
    (hv : ∀ x, (f x : E n) = c • (x : E n) + v) : v = f (origin n) := by
  rw [hv (origin n)]
  simp [origin]

/-- In positive dimension the scaling factor and the translation vector of a rectilinear
embedding are determined by the map. -/
theorem scale_translation_unique {f : unitDisk (n + 1) → unitDisk (n + 1)} {c c' : ℝ}
    {v v' : E (n + 1)} (hv : ∀ x, (f x : E (n + 1)) = c • (x : E (n + 1)) + v)
    (hv' : ∀ x, (f x : E (n + 1)) = c' • (x : E (n + 1)) + v') : c = c' ∧ v = v' := by
  have hvv : v = v' := (translation_eq hv).trans (translation_eq hv').symm
  subst hvv
  refine ⟨?_, rfl⟩
  have h := (hv (halfPoint n)).symm.trans (hv' (halfPoint n))
  rw [add_left_inj] at h
  exact smul_left_injective ℝ (halfPoint_coe_ne_zero n) h

/-- The image of a rectilinear embedding lies in the disk, so its translation vector has norm
less than `1`. -/
theorem norm_translation_lt {f : unitDisk n → unitDisk n} {c : ℝ} {v : E n}
    (hv : ∀ x, (f x : E n) = c • (x : E n) + v) : ‖v‖ < 1 := by
  rw [translation_eq hv]
  exact mem_ball_zero_iff.1 (f (origin n)).2

/-- The restriction to the open unit disk of `x ↦ c • x + v`, for `0 < c` and `c + ‖v‖ ≤ 1`; its
image is the open disk of radius `c` about `v`, which may touch the unit sphere. -/
def scaleTranslate (c : ℝ) (v : E n) (hc : 0 < c) (h : c + ‖v‖ ≤ 1) : unitDisk n → unitDisk n :=
  fun x => ⟨c • (x : E n) + v, by
    have hx : ‖(x : E n)‖ < 1 := mem_ball_zero_iff.1 x.2
    rw [mem_ball_zero_iff]
    calc ‖c • (x : E n) + v‖ ≤ ‖c • (x : E n)‖ + ‖v‖ := norm_add_le _ _
      _ = c * ‖(x : E n)‖ + ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
      _ < c + ‖v‖ := by nlinarith
      _ ≤ 1 := h⟩

/-- In positive dimension the scaling factor `c` and the translation vector `v` of a rectilinear
embedding satisfy `c + ‖v‖ ≤ 1`: the disk of radius `c` about `v` lies in the closed unit disk. -/
theorem scale_add_norm_le {f : unitDisk (n + 1) → unitDisk (n + 1)} {c : ℝ} {v : E (n + 1)}
    (hc : 0 < c) (hv : ∀ x, (f x : E (n + 1)) = c • (x : E (n + 1)) + v) : c + ‖v‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hv1 : ‖v‖ < 1 := norm_translation_lt hv
  obtain ⟨u, hu, hvu⟩ : ∃ u : E (n + 1), ‖u‖ = 1 ∧ ‖v‖ • u = v := by
    by_cases h0 : v = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h0]⟩
    · have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
      · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have ht0 : 0 ≤ (1 - ‖v‖) / c := div_nonneg (by linarith) hc.le
  have ht1 : (1 - ‖v‖) / c < 1 := by
    rw [div_lt_one hc]
    linarith
  have hx : ((1 - ‖v‖) / c) • u ∈ unitDisk (n + 1) := by
    rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg ht0]
    exact ht1
  have h := mem_ball_zero_iff.1 (f ⟨((1 - ‖v‖) / c) • u, hx⟩).2
  have e : c • (((1 - ‖v‖) / c) • u) + v = u := by
    calc c • (((1 - ‖v‖) / c) • u) + v = (c * ((1 - ‖v‖) / c)) • u + ‖v‖ • u := by
          rw [smul_smul, hvu]
      _ = (c * ((1 - ‖v‖) / c) + ‖v‖) • u := (add_smul _ _ _).symm
      _ = u := by rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel, one_smul]
  rw [hv, Subtype.coe_mk, e, hu] at h
  exact lt_irrefl _ h

/-- In positive dimension the rectilinear embeddings of the disk are exactly the maps
`x ↦ c • x + v` with `0 < c` and `c + ‖v‖ ≤ 1`. -/
theorem isRectilinearEmbedding_iff_exists_scaleTranslate (f : unitDisk (n + 1) → unitDisk (n + 1)) :
    IsRectilinearEmbedding f ↔
      ∃ (c : ℝ) (v : E (n + 1)) (hc : 0 < c) (h : c + ‖v‖ ≤ 1), f = scaleTranslate c v hc h := by
  constructor
  · rintro ⟨c, hc, v, hv⟩
    exact ⟨c, v, hc, scale_add_norm_le hc hv, funext fun x => Subtype.ext (hv x)⟩
  · rintro ⟨c, v, hc, h, rfl⟩
    exact ⟨c, hc, v, fun _ => rfl⟩

/-- The map `x ↦ x / 2 + e₀ / 2` of the interval `(-1, 1)` onto `(0, 1)` is rectilinear; its image
touches the boundary of the disk. -/
theorem isRectilinearEmbedding_half_add_half :
    IsRectilinearEmbedding
      (scaleTranslate (n := 1) (1 / 2) ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (by norm_num) (by rw [norm_smul, PiLp.norm_single]; norm_num)) :=
  ⟨1 / 2, by norm_num, _, fun _ => rfl⟩

/-! ### Maps that are not rectilinear -/

/-- The constant map at the origin of the interval `(-1, 1)` is not rectilinear: the scaling
factor must be positive. -/
theorem not_isRectilinearEmbedding_const :
    ¬ IsRectilinearEmbedding (affineDisk (n := 1) 0 0 (by norm_num)) := by
  intro h
  have hinj := injective h
  have h01 : origin 1 = halfPoint 0 :=
    hinj (Subtype.ext (by simp [affineDisk_coe]))
  have := congrArg (Subtype.val : unitDisk 1 → E 1) h01
  exact halfPoint_coe_ne_zero 0 this.symm

/-- The reflection `x ↦ -x / 2` of the interval `(-1, 1)` is not rectilinear: it reverses the
orientation, and the scaling factor of a rectilinear embedding is positive. -/
theorem not_isRectilinearEmbedding_neg_half :
    ¬ IsRectilinearEmbedding (affineDisk (n := 1) (-1 / 2) 0 (by norm_num [abs_of_neg])) := by
  rintro ⟨c, hc, v, hv⟩
  have h := scale_translation_unique hv (fun x => affineDisk_coe (-1 / 2) 0 _ x)
  linarith [h.1]

/-- The quarter turn followed by the scaling by `1 / 2`, as a map of the plane disk to itself. -/
def halfQuarterTurn : unitDisk 2 → unitDisk 2 := fun x =>
  ⟨!₂[-(x : E 2) 1 / 2, (x : E 2) 0 / 2], by
    have hx : ‖(x : E 2)‖ < 1 := mem_ball_zero_iff.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos] at hx
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg ((x : E 2) 0), sq_nonneg ((x : E 2) 1)]⟩

/-- The quarter turn scaled by `1 / 2` is injective and fixes the origin, but it is not
rectilinear: it turns the direction `e₀` into `e₁`. -/
theorem not_isRectilinearEmbedding_halfQuarterTurn :
    ¬ IsRectilinearEmbedding halfQuarterTurn := by
  rintro ⟨c, hc, v, hv⟩
  have h0 := congrArg (fun y : E 2 => y 1) (hv (origin 2))
  have h1 := congrArg (fun y : E 2 => y 1) (hv (halfPoint 1))
  simp [halfQuarterTurn, origin] at h0
  simp [halfQuarterTurn, halfPoint_coe, ← h0] at h1

end EuclideanSpace.RectilinearSanity

end
