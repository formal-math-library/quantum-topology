import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

/-!
# Rectilinear embeddings of the open cube

The open cube `(-1, 1)^n` and its rectilinear embeddings in itself, the maps
`x ↦ (a₁ x₁ + b₁, …, aₙ xₙ + bₙ)` with all `aᵢ > 0`.

## Main definitions

* `FactorizationHomology.Cube n`: the open cube.
* `FactorizationHomology.RectMap n`: the space of rectilinear embeddings of the cube in
  itself, with `RectMap.one` and `RectMap.comp`.
* `FactorizationHomology.RectMap.twist`: the path of diagonal matrices from the identity to
  the differential of a rectilinear embedding.
* `FactorizationHomology.RectMap.rel`: the rectilinear embedding that describes a box inside a
  box that contains it.
-/

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

/-- The open cube `(-1, 1)^n` in `ℝ^n`. -/
def Cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, |x i| < 1}

/-- A rectilinear embedding of the open cube `(-1, 1)^n` in itself: the map
`x ↦ (a₁ x₁ + b₁, …, aₙ xₙ + bₙ)` with all `aᵢ > 0`, stored as the pair `(a, b)`; its image
`∏ (bᵢ - aᵢ, bᵢ + aᵢ)` lies in the cube, which is the condition `|bᵢ| + aᵢ ≤ 1`. -/
def RectMap (n : ℕ) : Type :=
  {p : (Fin n → ℝ) × (Fin n → ℝ) // ∀ i, 0 < p.1 i ∧ |p.2 i| + p.1 i ≤ 1}

namespace RectMap

variable {n : ℕ}

instance : TopologicalSpace (RectMap n) := instTopologicalSpaceSubtype

/-- The scaling factors `a` of a rectilinear embedding. -/
def scale (r : RectMap n) : Fin n → ℝ := r.1.1

/-- The translation vector `b` of a rectilinear embedding. -/
def shift (r : RectMap n) : Fin n → ℝ := r.1.2

theorem scale_pos (r : RectMap n) (i : Fin n) : 0 < r.scale i := (r.2 i).1

/-- The affine map of `ℝ^n` underlying a rectilinear embedding. -/
def affine (r : RectMap n) (x : Fin n → ℝ) : Fin n → ℝ := fun i => r.scale i * x i + r.shift i

theorem affine_mem_cube (r : RectMap n) {x : Fin n → ℝ} (hx : x ∈ Cube n) :
    r.affine x ∈ Cube n := by
  intro i
  have h1 := (r.2 i).1
  have h2 := (r.2 i).2
  have h3 := hx i
  have h4 : |r.scale i * x i + r.shift i| ≤ r.scale i * |x i| + |r.shift i| := by
    calc |r.scale i * x i + r.shift i| ≤ |r.scale i * x i| + |r.shift i| := abs_add_le _ _
      _ = r.scale i * |x i| + |r.shift i| := by rw [abs_mul, abs_of_pos (r.scale_pos i)]
  have h5 : r.scale i * |x i| < r.scale i := by
    have := mul_lt_mul_of_pos_left h3 (r.scale_pos i)
    simpa using this
  change |r.scale i * x i + r.shift i| < 1
  have h6 : |r.shift i| + r.scale i ≤ 1 := h2
  linarith

/-- A rectilinear embedding as a map of the cube to itself. -/
def apply (r : RectMap n) (x : Cube n) : Cube n := ⟨r.affine x.1, r.affine_mem_cube x.2⟩

/-- The identity of the cube as a rectilinear embedding. -/
def one : RectMap n := ⟨(1, 0), fun _ => by simp⟩

/-- The composite `r ∘ s` of two rectilinear embeddings: first `s`, then `r`. -/
def comp (r s : RectMap n) : RectMap n :=
  ⟨(fun i => r.scale i * s.scale i, fun i => r.scale i * s.shift i + r.shift i), fun i => by
    refine ⟨mul_pos (r.scale_pos i) (s.scale_pos i), ?_⟩
    have h1 := (r.2 i).2
    have h2 := (s.2 i).2
    have h3 := r.scale_pos i
    have h4 : |r.scale i * s.shift i + r.shift i| ≤ r.scale i * |s.shift i| + |r.shift i| := by
      calc |r.scale i * s.shift i + r.shift i| ≤ |r.scale i * s.shift i| + |r.shift i| :=
            abs_add_le _ _
        _ = r.scale i * |s.shift i| + |r.shift i| := by rw [abs_mul, abs_of_pos h3]
    have h5 : r.scale i * (|s.shift i| + s.scale i) ≤ r.scale i * 1 :=
      mul_le_mul_of_nonneg_left h2 h3.le
    change |r.scale i * s.shift i + r.shift i| + r.scale i * s.scale i ≤ 1
    have h6 : |r.shift i| + r.scale i ≤ 1 := h1
    nlinarith⟩

theorem ext {r s : RectMap n} (h1 : r.scale = s.scale) (h2 : r.shift = s.shift) : r = s :=
  Subtype.ext (Prod.ext h1 h2)

@[simp] theorem scale_one : (one : RectMap n).scale = 1 := rfl
@[simp] theorem shift_one : (one : RectMap n).shift = 0 := rfl
@[simp] theorem scale_comp (r s : RectMap n) (i : Fin n) :
    (r.comp s).scale i = r.scale i * s.scale i := rfl
@[simp] theorem shift_comp (r s : RectMap n) (i : Fin n) :
    (r.comp s).shift i = r.scale i * s.shift i + r.shift i := rfl

theorem comp_one (r : RectMap n) : r.comp one = r :=
  ext (funext fun i => by simp) (funext fun i => by simp)

theorem one_comp (r : RectMap n) : one.comp r = r :=
  ext (funext fun i => by simp) (funext fun i => by simp)

theorem comp_assoc (r s t : RectMap n) : (r.comp s).comp t = r.comp (s.comp t) :=
  ext (funext fun i => by simp [mul_assoc]) (funext fun i => by simp; ring)

theorem affine_comp (r s : RectMap n) (x : Fin n → ℝ) :
    (r.comp s).affine x = r.affine (s.affine x) := by
  funext i
  simp only [affine, scale_comp, shift_comp]
  ring

theorem affine_one (x : Fin n → ℝ) : (one : RectMap n).affine x = x := by
  funext i
  simp [affine]

theorem apply_comp (r s : RectMap n) (x : Cube n) : (r.comp s).apply x = r.apply (s.apply x) :=
  Subtype.ext (affine_comp r s x.1)

theorem apply_one (x : Cube n) : (one : RectMap n).apply x = x :=
  Subtype.ext (affine_one x.1)

theorem affine_injective (r : RectMap n) : Function.Injective r.affine := by
  intro x y h
  funext i
  have h1 := congrFun h i
  simp only [affine] at h1
  have h2 := r.scale_pos i
  have h3 : r.scale i * (x i - y i) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 h2.ne'
  · linarith

theorem apply_injective (r : RectMap n) : Function.Injective r.apply := fun _ _ h =>
  Subtype.ext (r.affine_injective (congrArg Subtype.val h))

theorem continuous_scale : Continuous (scale : RectMap n → Fin n → ℝ) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_shift : Continuous (shift : RectMap n → Fin n → ℝ) :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_comp : Continuous fun p : RectMap n × RectMap n => p.1.comp p.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_pi fun i =>
      ((continuous_apply i).comp (continuous_scale.comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_scale.comp continuous_snd))
  · exact continuous_pi fun i =>
      (((continuous_apply i).comp (continuous_scale.comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_shift.comp continuous_snd))).add
        ((continuous_apply i).comp (continuous_shift.comp continuous_fst))

theorem continuous_apply_uncurry : Continuous fun p : RectMap n × Cube n => p.1.apply p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (((continuous_apply i).comp (continuous_scale.comp continuous_fst)).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).add
    ((continuous_apply i).comp (continuous_shift.comp continuous_fst))

theorem isOpen_cube (n : ℕ) : IsOpen (Cube n) := by
  have : Cube n = ⋂ i, (fun x : Fin n → ℝ => |x i|) ⁻¹' Set.Iio 1 := by
    ext x
    simp [Cube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_abs.comp (continuous_apply i))

/-- The diagonal linear map of `ℝ^n` with the entries `c`. -/
def diagCLM (c : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

@[simp] theorem diagCLM_apply (c x : Fin n → ℝ) (i : Fin n) : diagCLM c x i = c i * x i := rfl

theorem diagCLM_comp (c d : Fin n → ℝ) : (diagCLM c).comp (diagCLM d) = diagCLM (c * d) := by
  ext x i
  simp [mul_assoc]

theorem diagCLM_one : diagCLM (1 : Fin n → ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext x i
  simp

theorem diagCLM_eq_one {c : Fin n → ℝ} (h : ∀ i, c i = 1) :
    diagCLM c = (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
  ext x i
  simp [h i]

theorem diagCLM_mul (c d : Fin n → ℝ) : diagCLM c * diagCLM d = diagCLM (c * d) :=
  diagCLM_comp c d

/-- The invertible diagonal linear map of `ℝ^n` whose entries are the powers `aᵢ^t` of the
scaling factors of a rectilinear embedding.  For `t = 0` it is the identity and for `t = 1` the
differential of the embedding. -/
def twist (r : RectMap n) (t : ℝ) : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ where
  val := diagCLM fun i => r.scale i ^ t
  inv := diagCLM fun i => r.scale i ^ (-t)
  val_inv := by
    rw [diagCLM_mul]
    refine diagCLM_eq_one fun i => ?_
    simp only [Pi.mul_apply]
    rw [← Real.rpow_add (r.scale_pos i)]
    simp
  inv_val := by
    rw [diagCLM_mul]
    refine diagCLM_eq_one fun i => ?_
    simp only [Pi.mul_apply]
    rw [← Real.rpow_add (r.scale_pos i)]
    simp

@[simp] theorem twist_val (r : RectMap n) (t : ℝ) :
    ((r.twist t : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
      diagCLM fun i => r.scale i ^ t := rfl

theorem twist_zero (r : RectMap n) : r.twist 0 = 1 :=
  Units.ext (diagCLM_eq_one fun i => by simp)

theorem twist_comp (r s : RectMap n) (t : ℝ) : (r.comp s).twist t = r.twist t * s.twist t := by
  refine Units.ext ?_
  change diagCLM (fun i => (r.scale i * s.scale i) ^ t) =
    (diagCLM fun i => r.scale i ^ t) * diagCLM fun i => s.scale i ^ t
  rw [diagCLM_mul]
  congr 1
  funext i
  simp only [Pi.mul_apply]
  rw [Real.mul_rpow (r.scale_pos i).le (s.scale_pos i).le]

theorem twist_one (t : ℝ) : (one : RectMap n).twist t = 1 :=
  Units.ext (diagCLM_eq_one fun i => by simp)

theorem twist_apply_one (r : RectMap n) (v : Fin n → ℝ) (i : Fin n) :
    (r.twist 1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v i = r.scale i * v i := by
  simp

/-- The diagonal linear map as a linear function of its entries. -/
def diagLM : (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) where
  toFun := diagCLM
  map_add' c d := by ext x i; simp [add_mul]
  map_smul' a c := by ext x i; simp [mul_assoc]

theorem continuous_diagCLM :
    Continuous (diagCLM : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :=
  (diagLM (n := n)).continuous_of_finiteDimensional

theorem continuous_twist : Continuous fun p : RectMap n × ℝ => p.1.twist p.2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_diagCLM.comp (continuous_pi fun i => ?_)
    exact (((continuous_apply i).comp (continuous_scale.comp continuous_fst)).rpow continuous_snd
      fun p => Or.inl (p.1.scale_pos i).ne')
  · refine continuous_diagCLM.comp (continuous_pi fun i => ?_)
    exact (((continuous_apply i).comp (continuous_scale.comp continuous_fst)).rpow
      continuous_snd.neg fun p => Or.inl (p.1.scale_pos i).ne')

/-- The affine map of a rectilinear embedding as a homeomorphism of `ℝ^n`. -/
def affineHomeomorph (r : RectMap n) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun := r.affine
  invFun x i := (x i - r.shift i) / r.scale i
  left_inv x := by
    funext i
    have := (r.scale_pos i).ne'
    simp only [affine]
    field_simp
    ring
  right_inv x := by
    funext i
    have := (r.scale_pos i).ne'
    simp only [affine]
    field_simp
    ring
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).const_mul _).add continuous_const
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).sub continuous_const).div_const _

theorem continuous_apply' (r : RectMap n) : Continuous r.apply :=
  continuous_apply_uncurry.comp (Continuous.prodMk continuous_const continuous_id)

theorem isOpenEmbedding_apply (r : RectMap n) : IsOpenEmbedding r.apply := by
  refine IsOpenEmbedding.of_comp (g := (Subtype.val : Cube n → Fin n → ℝ)) _
    (isOpen_cube n).isOpenEmbedding_subtypeVal ?_
  exact r.affineHomeomorph.isOpenEmbedding.comp (isOpen_cube n).isOpenEmbedding_subtypeVal

/-- The derivative of the affine map of a rectilinear embedding is the diagonal map of its
scaling factors. -/
theorem hasFDerivAt_affine (r : RectMap n) (x : Fin n → ℝ) :
    HasFDerivAt r.affine (diagCLM r.scale) x := by
  have h : r.affine = fun y => diagCLM r.scale y + r.shift := by
    funext y i
    simp [affine]
  rw [h]
  exact (diagCLM r.scale).hasFDerivAt.add_const _

/-- The rectilinear embedding that describes a box `∏ (lo d, hi d)` inside a box
`∏ (lo' d, hi' d)` that contains it, when both boxes are identified with the standard cube by
the increasing affine maps. -/
def relOf (lo hi lo' hi' : Fin n → ℝ) (h : ∀ d, lo' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi' d) :
    RectMap n :=
  ⟨(fun d => (hi d - lo d) / (hi' d - lo' d),
    fun d => (lo d + hi d - lo' d - hi' d) / (hi' d - lo' d)), fun d => by
    obtain ⟨h1, h2, h3⟩ := h d
    have hpos : 0 < hi' d - lo' d := by linarith
    refine ⟨div_pos (by linarith) hpos, ?_⟩
    change |(lo d + hi d - lo' d - hi' d) / (hi' d - lo' d)| +
      (hi d - lo d) / (hi' d - lo' d) ≤ 1
    rw [abs_div, abs_of_pos hpos, ← add_div, div_le_one hpos]
    have : |lo d + hi d - lo' d - hi' d| ≤ (hi' d - lo' d) - (hi d - lo d) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    linarith⟩

open Classical in
/-- The rectilinear embedding that describes the box `∏ (lo d, hi d)` inside the box
`∏ (lo' d, hi' d)` when both boxes are identified with the standard cube by the increasing
affine maps: it is defined when the first box lies in the second, and is the identity
otherwise. -/
def rel (lo hi lo' hi' : Fin n → ℝ) : RectMap n :=
  if h : ∀ d, lo' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi' d then relOf lo hi lo' hi' h else one

theorem rel_eq {lo hi lo' hi' : Fin n → ℝ} (h : ∀ d, lo' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi' d) :
    rel lo hi lo' hi' = relOf lo hi lo' hi' h :=
  dif_pos h

theorem rel_scale {lo hi lo' hi' : Fin n → ℝ} (h : ∀ d, lo' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi' d)
    (d : Fin n) : (rel lo hi lo' hi').scale d = (hi d - lo d) / (hi' d - lo' d) := by
  rw [rel_eq h]
  rfl

theorem rel_shift {lo hi lo' hi' : Fin n → ℝ} (h : ∀ d, lo' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi' d)
    (d : Fin n) :
    (rel lo hi lo' hi').shift d = (lo d + hi d - lo' d - hi' d) / (hi' d - lo' d) := by
  rw [rel_eq h]
  rfl

theorem rel_self {lo hi : Fin n → ℝ} (h : ∀ d, lo d < hi d) : rel lo hi lo hi = one := by
  have h' : ∀ d, lo d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi d := fun d => ⟨le_rfl, h d, le_rfl⟩
  refine ext (funext fun d => ?_) (funext fun d => ?_)
  · rw [rel_scale h']
    have := h d
    exact div_self (by linarith)
  · rw [rel_shift h']
    have : lo d + hi d - lo d - hi d = 0 := by ring
    rw [this, zero_div]
    rfl

theorem rel_comp {lo hi lo' hi' lo'' hi'' : Fin n → ℝ}
    (h : ∀ d, lo' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi' d)
    (h' : ∀ d, lo'' d ≤ lo' d ∧ lo' d < hi' d ∧ hi' d ≤ hi'' d) :
    rel lo hi lo'' hi'' = (rel lo' hi' lo'' hi'').comp (rel lo hi lo' hi') := by
  have h'' : ∀ d, lo'' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi'' d := fun d =>
    ⟨(h' d).1.trans (h d).1, (h d).2.1, (h d).2.2.trans (h' d).2.2⟩
  refine ext (funext fun d => ?_) (funext fun d => ?_)
  · rw [scale_comp, rel_scale h'', rel_scale h', rel_scale h]
    have h1 : hi' d - lo' d ≠ 0 := by have := (h' d).2.1; intro h0; linarith
    have h2 : hi'' d - lo'' d ≠ 0 := by
      have := (h' d).2.1; have := (h' d).1; have := (h' d).2.2; intro h0; linarith
    field_simp
  · rw [shift_comp, rel_scale h', rel_shift h'', rel_shift h', rel_shift h]
    have h1 : hi' d - lo' d ≠ 0 := by have := (h' d).2.1; intro h0; linarith
    have h2 : hi'' d - lo'' d ≠ 0 := by
      have := (h' d).2.1; have := (h' d).1; have := (h' d).2.2; intro h0; linarith
    field_simp
    ring

/-- The increasing affine map from the standard cube onto the box `∏ (lo d, hi d)`. -/
def boxChart (lo hi : Fin n → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun d => (lo d + hi d) / 2 + (hi d - lo d) / 2 * y d

theorem boxChart_mem {lo hi : Fin n → ℝ} (h : ∀ d, lo d < hi d) {y : Fin n → ℝ}
    (hy : y ∈ Cube n) (d : Fin n) : lo d < boxChart lo hi y d ∧ boxChart lo hi y d < hi d := by
  have h1 := abs_lt.1 (hy d)
  have h2 := h d
  simp only [boxChart]
  constructor <;> nlinarith [h1.1, h1.2]

theorem boxChart_rel {lo hi lo' hi' : Fin n → ℝ}
    (h : ∀ d, lo' d ≤ lo d ∧ lo d < hi d ∧ hi d ≤ hi' d) (y : Fin n → ℝ) :
    boxChart lo' hi' ((rel lo hi lo' hi').affine y) = boxChart lo hi y := by
  funext d
  have h1 : hi' d - lo' d ≠ 0 := by
    have := (h d).1; have := (h d).2.1; have := (h d).2.2; intro h0; linarith
  simp only [boxChart, affine, rel_scale h, rel_shift h]
  field_simp
  ring

end RectMap

instance (n : ℕ) : LocallyCompactSpace (Cube n) := (RectMap.isOpen_cube n).locallyCompactSpace

end FactorizationHomology
