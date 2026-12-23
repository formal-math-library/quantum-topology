/-
The zero set of the model of surgery along a band.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Model
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The surface of the model

The zeros of the surgered level within distance one of the axis form a disc: it is parametrised
by a length that runs down the first half annulus, along the half tube and up the second half
annulus, and by the width over the distance from the axis.

## Main results

* `Canon.BandModel.exists_surface_homeomorph`
* `Canon.BandModel.exists_radius`
* `Canon.BandModel.nonempty_sheet_homeomorph`
-/

noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace Canon.BandModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ε x r s : ℝ} {p q : EuclideanSpace ℝ (Fin 3)}

/-- The point of a length at a squared distance from the axis with a width ratio. -/
def point (x r s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√r * √(1 - s ^ 2), x, √r * s]

@[simp] theorem point_apply_one (x r s : ℝ) : point x r s 1 = x := by simp [point]

theorem point_apply_zero_nonneg (x r s : ℝ) : 0 ≤ point x r s 0 := by
  simp [point, mul_nonneg, Real.sqrt_nonneg]

theorem radiusSq_point (hr : 0 ≤ r) (hs : s ∈ Icc (-1 : ℝ) 1) : radiusSq (point x r s) = r := by
  have h : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  simp [radiusSq, point, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt h]
  ring

theorem width_point (x : ℝ) (hr : 0 < r) (s : ℝ) : point x r s 2 / √r = s := by
  simp [point, mul_comm, (Real.sqrt_pos.2 hr).ne']

theorem width_mem (p : E3) : p 2 / √(radiusSq p) ∈ Icc (-1 : ℝ) 1 := by
  rcases (Real.sqrt_nonneg (radiusSq p)).eq_or_lt' with h | h
  · simp [h]
  have hle : |p 2| ≤ √(radiusSq p) :=
    Real.abs_le_sqrt (by simp [radiusSq, sq_nonneg])
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos h, div_le_one h]
  exact hle

theorem point_eq_self (hp : 0 ≤ p 0) (hr : 0 < radiusSq p) :
    point (p 1) (radiusSq p) (p 2 / √(radiusSq p)) = p := by
  have hs := Real.sqrt_pos.2 hr
  have h0 : √(radiusSq p) * √(1 - (p 2 / √(radiusSq p)) ^ 2) = p 0 := by
    rw [← Real.sqrt_mul hr.le, div_pow, Real.sq_sqrt hr.le, mul_sub, mul_one,
      mul_div_cancel₀ _ hr.ne', show radiusSq p - p 2 ^ 2 = p 0 ^ 2 by simp [radiusSq],
      Real.sqrt_sq hp]
  ext i
  fin_cases i <;> simp [point, h0, mul_div_cancel₀ _ hs.ne']

/-- The length along the surface. -/
def length (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 1 - 1 / 2 + (2 * p 1 - 1) * max 0 (radiusSq p - 1 / 2) / 2

/-- The length and the width ratio. -/
def param (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (length p, p 2 / √(radiusSq p))

/-- The zeros up to distance one. -/
def closedSurface (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 ≤ p 0 ∧ radiusSq p ≤ 1 ∧ fn ε p = 0}

theorem isCompact_box {a b : ℝ} :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 0 ∧ p 1 ∈ Icc a b ∧ radiusSq p ≤ 1} := by
  have hc : IsCompact ((EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
      Icc (fun i => if i = 1 then a else -1) (fun i => if i = 1 then b else 1)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2 isCompact_Icc
  refine hc.of_isClosed_subset ?_ fun p hp => ?_
  · exact (isClosed_Ici.preimage (by fun_prop : Continuous fun p : E3 => p 0)).inter
      ((isClosed_Icc.preimage (by fun_prop : Continuous fun p : E3 => p 1)).inter
        (isClosed_Iic.preimage contDiff_radiusSq.continuous))
  obtain ⟨-, hb, hr⟩ := hp
  simp only [radiusSq] at hr
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 2), hb.1, hb.2]

theorem isCompact_closedSurface (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    IsCompact (closedSurface ε) := by
  refine (isCompact_box (a := 0) (b := 1)).of_isClosed_subset ?_
    fun p hp => ⟨hp.1, mem_Icc_of_fn_eq_zero hε0 hε hp.2.2, hp.2.1⟩
  exact (isClosed_Ici.preimage (by fun_prop : Continuous fun p : E3 => p 0)).inter
    ((isClosed_Iic.preimage contDiff_radiusSq.continuous).inter
      (isClosed_singleton.preimage contDiff_fn.continuous))

/-- On a plane the length grows from one half in absolute value. -/
theorem length_cases (hε0 : 0 < ε) (hε : ε < 1 / 2) (h : fn ε p = 0) :
    p 1 = 0 ∧ 1 / 2 ≤ radiusSq p ∧ length p = -(1 / 4) - radiusSq p / 2 ∨
      p 1 = 1 ∧ 1 / 2 ≤ radiusSq p ∧ length p = 1 / 4 + radiusSq p / 2 ∨
      length p ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ radiusSq p < 1 / 2 ∧ p 1 = length p + 1 / 2 := by
  rcases (fn_eq_zero_iff hε0 hε).1 h with ⟨hx, hr⟩ | ⟨hm, hr, -⟩
  · have hmax : max 0 (radiusSq p - 1 / 2) = radiusSq p - 1 / 2 := max_eq_right (by linarith)
    rcases hx with hx | hx
    · exact .inl ⟨hx, hr, by rw [length, hmax, hx]; ring⟩
    · exact .inr (.inl ⟨hx, hr, by rw [length, hmax, hx]; ring⟩)
  · have hmax : max 0 (radiusSq p - 1 / 2) = 0 := max_eq_left (by linarith)
    have : length p = p 1 - 1 / 2 := by rw [length, hmax]; ring
    exact .inr (.inr ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, hr, by linarith⟩)

theorem abs_length_lt_iff (hε0 : 0 < ε) (hε : ε < 1 / 2) (h : fn ε p = 0) :
    |length p| < 3 / 4 ↔ radiusSq p < 1 := by
  rw [abs_lt]
  rcases length_cases hε0 hε h with ⟨-, hr, e⟩ | ⟨-, hr, e⟩ | ⟨⟨e1, e2⟩, hr, -⟩
  · exact ⟨fun h' => by linarith [h'.1], fun h' => ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun h' => by linarith [h'.2], fun h' => ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun _ => by linarith, fun _ => ⟨by linarith, by linarith⟩⟩

theorem param_mem (hε0 : 0 < ε) (hε : ε < 1 / 2) (hp : p ∈ closedSurface ε) :
    param p ∈ Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, width_mem p⟩
  rcases length_cases hε0 hε hp.2.2 with ⟨-, hr, e⟩ | ⟨-, hr, e⟩ | ⟨⟨e1, e2⟩, -, -⟩ <;>
    constructor <;> simp only [param] <;> linarith [hp.2.1]

theorem injOn_param (hε0 : 0 < ε) (hε : ε < 1 / 2) : InjOn param (closedSurface ε) := by
  intro p hp q hq h
  obtain ⟨hl, hw⟩ := Prod.ext_iff.1 h
  simp only [param] at hl hw
  suffices p 1 = q 1 ∧ radiusSq p = radiusSq q by
    rw [← point_eq_self hp.1 (radiusSq_pos_of_fn_eq_zero hε0 hε hp.2.2),
      ← point_eq_self hq.1 (radiusSq_pos_of_fn_eq_zero hε0 hε hq.2.2), hw, this.1, this.2]
  rcases length_cases hε0 hε hp.2.2 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨⟨c1, c2⟩, b, a⟩ <;>
    rcases length_cases hε0 hε hq.2.2 with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨⟨c1', c2'⟩, b', a'⟩
  · exact ⟨a.trans a'.symm, by linarith⟩
  · linarith
  · linarith
  · linarith
  · exact ⟨a.trans a'.symm, by linarith⟩
  · linarith
  · linarith
  · linarith
  · have hx : p 1 = q 1 := by rw [a, a', hl]
    have hm : p 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨hx, strictAntiOn_profile.injOn b.le b'.le ?_⟩
    have e1 := hp.2.2
    have e2 := hq.2.2
    rw [fn_of_mem hε0 hm] at e1
    rw [fn_of_mem hε0 (hx ▸ hm), ← hx] at e2
    linarith

theorem surjOn_param (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    SurjOn param (closedSurface ε) (Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨u, s⟩ ⟨hu, hs⟩
  have mk : ∀ x r, 0 < r → r ≤ 1 → fn ε (point x r s) = 0 →
      x - 1 / 2 + (2 * x - 1) * max 0 (r - 1 / 2) / 2 = u →
      ∃ p ∈ closedSurface ε, param p = (u, s) := fun x r hr hr1 hf he => by
    refine ⟨point x r s, ⟨point_apply_zero_nonneg x r s, ?_, hf⟩, ?_⟩
    · rwa [radiusSq_point hr.le hs]
    · simp only [param, length, radiusSq_point hr.le hs, point_apply_one, he, width_point x hr s]
  have plane : ∀ x r, x = 0 ∨ x = 1 → 1 / 2 ≤ r → fn ε (point x r s) = 0 := fun x r hx hr =>
    (fn_eq_zero_iff hε0 hε).2 (.inl ⟨by simpa using hx, by
      rwa [radiusSq_point (by linarith) hs]⟩)
  rcases le_or_gt u (-(1 / 2)) with h | h
  · refine mk 0 (-(2 * u) - 1 / 2) (by linarith) (by linarith [hu.1]) (plane _ _ (.inl rfl)
      (by linarith)) ?_
    rw [max_eq_right (by linarith)]
    ring
  rcases le_or_gt (1 / 2) u with h' | h'
  · refine mk 1 (2 * u - 1 / 2) (by linarith) (by linarith [hu.2]) (plane _ _ (.inr rfl)
      (by linarith)) ?_
    rw [max_eq_right (by linarith)]
    ring
  have hm : u + 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq := crossLevel_pos (ε := ε) hm
  have hq1 := crossLevel_le_one (ε := ε) (Ioo_subset_Icc_self hm)
  obtain ⟨r, hr, hrq⟩ := intermediate_value_Ioo' (a := (0 : ℝ)) (b := 1 / 2) (by norm_num)
    contDiff_profile.continuous.continuousOn
    (show crossLevel ε (u + 1 / 2) ∈ Ioo (profile (1 / 2)) (profile 0) by
      rw [profile_of_le le_rfl, profile_zero]
      exact ⟨hq, by linarith⟩)
  refine mk (u + 1 / 2) r hr.1 (by linarith [hr.2]) ?_ ?_
  · exact (fn_eq_zero_iff hε0 hε).2 (.inr ⟨by simpa using hm, by
      rw [radiusSq_point hr.1.le hs]; exact hr.2, by
      rw [radiusSq_point hr.1.le hs, point_apply_one]; exact hrq⟩)
  · rw [max_eq_left (by linarith [hr.2])]
    ring

theorem exists_closedSurface_homeomorph (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ φ : closedSurface ε ≃ₜ ↥(Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1),
      ∀ p, (φ p : ℝ × ℝ) = param p := by
  have : CompactSpace (closedSurface ε) :=
    isCompact_iff_compactSpace.1 (isCompact_closedSurface hε0 hε)
  have hcont : Continuous fun p : closedSurface ε => param p := by
    have h2 : Continuous fun p : E3 => p 2 := by fun_prop
    refine Continuous.prodMk (Continuous.comp (g := length) ?_ continuous_subtype_val)
      ((h2.comp continuous_subtype_val).div
        (Real.continuous_sqrt.comp (contDiff_radiusSq.continuous.comp continuous_subtype_val))
        fun p => (Real.sqrt_pos.2 (radiusSq_pos_of_fn_eq_zero hε0 hε p.2.2.2)).ne')
    unfold length
    have := contDiff_radiusSq.continuous
    fun_prop
  let f : closedSurface ε → ↥(Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1) :=
    fun p => ⟨param p, param_mem hε0 hε p.2⟩
  have hf : Function.Bijective f :=
    ⟨fun p q h => Subtype.ext (injOn_param hε0 hε p.2 q.2 (congrArg Subtype.val h)), fun t => by
      obtain ⟨p, hp, h⟩ := surjOn_param hε0 hε t.2
      exact ⟨⟨p, hp⟩, Subtype.ext h⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) (hcont.subtype_mk _),
    fun p => rfl⟩

/-- The zeros in the chart. -/
def surface (ε : ℝ) : Set (EuclideanHalfSpace 3) :=
  {p | p.1 1 ∈ Ioo (-ε) (1 + ε) ∧ radiusSq p.1 < 1 ∧ fn ε p.1 = 0}

/-- The zeros in the chart form a disc. -/
theorem exists_surface_homeomorph (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ φ : surface ε ≃ₜ Ioo (-(3 / 4) : ℝ) (3 / 4) × Icc (-1 : ℝ) 1,
      ∀ p, ((φ p).1 : ℝ) = length p.1.1 ∧ ((φ p).2 : ℝ) = p.1.1 2 / √(radiusSq p.1.1) := by
  obtain ⟨φ, hφ⟩ := exists_closedSurface_homeomorph hε0 hε
  let P : Set (closedSurface ε) := {p | radiusSq p.1 < 1}
  let Q : Set ↥(Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1) := {t | |t.1.1| < 3 / 4}
  have hPQ : P = φ ⁻¹' Q := by
    ext p
    show _ ↔ |(φ p : ℝ × ℝ).1| < _
    rw [hφ]
    exact (abs_length_lt_iff hε0 hε p.2.2.2).symm
  let e₁ : surface ε ≃ₜ P :=
    { toFun := fun p => ⟨⟨p.1.1, p.1.2, p.2.2.1.le, p.2.2.2⟩, p.2.2.1⟩
      invFun := fun p => ⟨⟨p.1.1, p.1.2.1⟩,
        Icc_subset_Ioo (by linarith) (by linarith) (mem_Icc_of_fn_eq_zero hε0 hε p.1.2.2.2),
        p.2, p.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₂ : Q ≃ₜ Ioo (-(3 / 4) : ℝ) (3 / 4) × Icc (-1 : ℝ) 1 :=
    { toFun := fun t => (⟨t.1.1.1, abs_lt.1 t.2⟩, ⟨t.1.1.2, t.1.2.2⟩)
      invFun := fun t => ⟨⟨(t.1, t.2), Ioo_subset_Icc_self t.1.2, t.2.2⟩, abs_lt.2 t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(e₁.trans (φ.sets hPQ)).trans e₂, fun p => ?_⟩
  constructor
  · show (φ ⟨p.1.1, _⟩ : ℝ × ℝ).1 = _
    rw [hφ]
    rfl
  · show (φ ⟨p.1.1, _⟩ : ℝ × ℝ).2 = _
    rw [hφ]
    rfl

theorem contractibleSpace_surface (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ContractibleSpace (surface ε) := by
  obtain ⟨φ, -⟩ := exists_surface_homeomorph hε0 hε
  have h1 : ContractibleSpace (Ioo (-(3 / 4) : ℝ) (3 / 4)) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by norm_num))
  have h2 : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (by norm_num))
  exact φ.contractibleSpace

/-- The squared distance of the half tube from the axis. -/
theorem exists_radius (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, R x ∈ Ioc 0 (1 / 2) ∧ profile (R x) = crossLevel ε x) ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), p 1 ∈ Icc (0 : ℝ) 1 →
        (0 ≤ fn ε p ↔ R (p 1) ≤ radiusSq p) := by
  obtain ⟨φ, hφ⟩ := exists_closedSurface_homeomorph hε0 hε
  have hmid : ∀ x ∈ Icc (0 : ℝ) 1,
      ((x - 1 / 2, 0) : ℝ × ℝ) ∈ Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1 := fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num⟩
  let R : ℝ → ℝ := IccExtend zero_le_one
    fun x : Icc (0 : ℝ) 1 => radiusSq (φ.symm ⟨_, hmid x x.2⟩).1
  have hRc : Continuous R := by
    have := contDiff_radiusSq.continuous
    refine (Continuous.Icc_extend' ?_)
    fun_prop
  have hR : ∀ x ∈ Icc (0 : ℝ) 1, R x ∈ Ioc 0 (1 / 2) ∧ profile (R x) = crossLevel ε x := by
    intro x hx
    set p := φ.symm ⟨_, hmid x hx⟩
    have hRx : R x = radiusSq p.1 := IccExtend_of_mem _ _ hx
    have hl : length p.1 = x - 1 / 2 := by
      have := congrArg (fun t => t.1.1) (φ.apply_symm_apply ⟨_, hmid x hx⟩)
      rwa [hφ] at this
    have h0 := p.2.2.2
    have hpos := radiusSq_pos_of_fn_eq_zero hε0 hε h0
    rw [hRx]
    rcases length_cases hε0 hε h0 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨-, b, a⟩
    · obtain rfl : x = 0 := by linarith [hx.1]
      refine ⟨⟨hpos, by linarith⟩, ?_⟩
      rw [profile_of_le b, crossLevel_zero hε0 hε]
    · obtain rfl : x = 1 := by linarith [hx.2]
      refine ⟨⟨hpos, by linarith⟩, ?_⟩
      rw [profile_of_le b, crossLevel_one hε0 hε]
    · refine ⟨⟨hpos, b.le⟩, ?_⟩
      have hx' : p.1 1 = x := by linarith
      rw [fn_of_mem hε0 (hx' ▸ hx), hx', sub_eq_zero] at h0
      exact h0.symm
  refine ⟨R, hRc.continuousOn, hR, fun p hp => ?_⟩
  rw [fn_of_mem hε0 hp, sub_nonneg, ← (hR _ hp).2]
  rcases le_or_gt (1 / 2) (radiusSq p) with h | h
  · exact iff_of_true ((profile_of_le h).trans_le (profile_nonneg _)) ((hR _ hp).1.2.trans h)
  · exact strictAntiOn_profile.le_iff_ge h.le (hR _ hp).1.2

/-- A part of a half disc between two distances is a product. -/
theorem nonempty_sheet_homeomorph (c : ℝ) {J : Set ℝ} (hJ : ∀ r ∈ J, 0 < r) :
    Nonempty (↥{p : EuclideanHalfSpace 3 | p.1 1 = c ∧ radiusSq p.1 ∈ J} ≃ₜ
      J × Icc (-1 : ℝ) 1) := by
  have hrc := contDiff_radiusSq.continuous
  refine ⟨
    { toFun := fun p => (⟨radiusSq p.1.1, p.2.2⟩, ⟨_, width_mem p.1.1⟩)
      invFun := fun t => ⟨⟨point c t.1 t.2, point_apply_zero_nonneg _ _ _⟩,
        point_apply_one _ _ _, by
          show radiusSq (point c t.1 t.2) ∈ J
          rw [radiusSq_point (hJ _ t.1.2).le t.2.2]
          exact t.1.2⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (by
        show point c (radiusSq p.1.1) (p.1.1 2 / √(radiusSq p.1.1)) = p.1.1
        have h := point_eq_self p.1.2 (hJ _ p.2.2)
        rwa [show p.1.1 1 = c from p.2.1] at h))
      right_inv := fun t => by
        refine Prod.ext (Subtype.ext (radiusSq_point (hJ _ t.1.2).le t.2.2)) (Subtype.ext ?_)
        show point c t.1 t.2 2 / √(radiusSq (point c t.1 t.2)) = t.2
        rw [radiusSq_point (hJ _ t.1.2).le t.2.2]
        exact width_point c (hJ _ t.1.2) _
      continuous_toFun := by
        have h2 : Continuous fun p : E3 => p 2 := by fun_prop
        refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
          (Continuous.subtype_mk (Continuous.div (h2.comp (by fun_prop))
            (by fun_prop) fun p => (Real.sqrt_pos.2 (hJ _ p.2.2)).ne') _)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        unfold point
        fun_prop }⟩

end Canon.BandModel

end
