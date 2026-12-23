/-
The regions beside a line of cusps that crosses a fold plane.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspPlane
import Canon.Lemmas.ComplementaryLemmas.GenericMap.SmoothLocus
import Mathlib.Analysis.Convex.Mul

/-!
# The regions beside a line of cusps that crosses a fold plane

The surface with the line of cusps and the fold plane of `ComplementaryLemmas.CuspPlane.graphic` cut the
slab into four regions: inside and outside the cusps, above and below the plane.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspPlane

open GenericMap

/-- The slab over the half plane. -/
abbrev slab : Set (Fin 3 → ℝ) := prism half (Icc 0 1)

/-- A function that is positive inside the surface with the cusps and negative outside. -/
def depth (y : Fin 3 → ℝ) : ℝ := -(27 * y 0 ^ 2 + 4 * y 1 ^ 3)

/-- The height over the plane. -/
def over (y : Fin 3 → ℝ) : ℝ := y 0 - (y 1 + (y 2 - 1 / 2))

/-- `r` is positive for `c = true` and negative for `c = false`. -/
def HasSign (c : Bool) (r : ℝ) : Prop := if c then 0 < r else r < 0

theorem hasSign_iff {c : Bool} {r : ℝ} : HasSign c r ↔ r ≠ 0 ∧ decide (0 < r) = c := by
  cases c
  · simp only [HasSign, Bool.false_eq_true, if_false, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => ⟨h.ne, h.le⟩, fun h => h.2.lt_of_ne h.1⟩
  · simp only [HasSign, if_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.ne', h⟩, fun h => h.2⟩

theorem isOpen_hasSign (c : Bool) : IsOpen {r | HasSign c r} := by
  cases c
  exacts [isOpen_Iio, isOpen_Ioi]

theorem HasSign.convexComb {c : Bool} {r r' a b : ℝ} (h : HasSign c r) (h' : HasSign c r')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : HasSign c (a * r + b * r') := by
  cases c
  exacts [convex_Iio (0 : ℝ) h h' ha hb hab, convex_Ioi (0 : ℝ) h h' ha hb hab]

/-- The part of the slab above the plane (`true`) or below. -/
def above (c : Bool) : Set (Fin 3 → ℝ) := {y ∈ slab | HasSign c (over y)}

/-- The region inside the cusps (`b.1 = true`) or outside, and above the plane (`b.2 0 = true`) or
below. -/
def region (b : Bool × (Fin 1 → Bool)) : Set (Fin 3 → ℝ) :=
  {y ∈ above (b.2 0) | HasSign b.1 (depth y)}

theorem convex_slab : Convex ℝ slab := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a c ha hc hac
  refine ⟨?_, (convex_Icc (0 : ℝ) 1) hx' hy' ha hc hac⟩
  exact (convex_Ioi (-(1 / 2) : ℝ)) hx hy ha hc hac

theorem convex_above (c : Bool) : Convex ℝ (above c) := by
  refine convex_slab.inter fun x hx y hy a b ha hb hab => ?_
  have h : over (a • x + b • y) = a * over x + b * over y := by
    simp only [over, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(1 / 2)) * hab
  show HasSign c (over (a • x + b • y))
  rw [h]
  exact HasSign.convexComb hx hy ha hb hab

/-- A point of each region. -/
def base (b : Bool × (Fin 1 → Bool)) : Fin 3 → ℝ :=
  ![0, if b.1 then -(1 / 4) else 1 / 4, if b.2 0 then 0 else 1]

theorem base_mem (b : Bool × (Fin 1 → Bool)) : base b ∈ region b := by
  have h1 : (base b) 1 = if b.1 then -(1 / 4) else 1 / 4 := rfl
  have h2 : (base b) 2 = if b.2 0 then 0 else 1 := rfl
  have h0 : (base b) 0 = 0 := rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · show -(1 / 2) < (base b) 1
    rw [h1]
    split_ifs <;> norm_num
  · rw [h2]
    split_ifs <;> simp
  · rw [HasSign, over, h0, h1, h2]
    split_ifs <;> norm_num
  · rw [HasSign, depth, h0, h1]
    split_ifs <;> norm_num

theorem joinedIn {b : Bool × (Fin 1 → Bool)} {x y : Fin 3 → ℝ} (hx : x ∈ above (b.2 0))
    (hy : y ∈ above (b.2 0)) (h : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a + c = 1 →
      HasSign b.1 (depth (a • x + c • y))) : JoinedIn (region b) x y := by
  refine JoinedIn.of_segment_subset fun z hz => ⟨(convex_above _).segment_subset hx hy hz, ?_⟩
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := hz
  exact h a c ha hc hac

/-- The outside of the cusps is star-shaped about the point `(0, 1/4)`. -/
theorem outside_pos {x u a c : ℝ} (h : 0 < 27 * x ^ 2 + 4 * u ^ 3) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : a + c = 1) : 0 < 27 * (a * x + c * 0) ^ 2 + 4 * (a * u + c * (1 / 4)) ^ 3 := by
  rcases lt_or_ge 0 (a * u + c * (1 / 4)) with hw | hw
  · positivity
  · have ha' : 0 < a := ha.lt_of_ne fun h0 => by
      subst h0
      linarith
    have hu : u ≤ 0 := by
      by_contra hu
      nlinarith [mul_pos ha' (not_le.1 hu)]
    have h1 : (a * u) ^ 3 ≤ (a * u + c * (1 / 4)) ^ 3 :=
      (show Odd 3 by decide).pow_le_pow.2 (by linarith)
    have h2 : u ^ 3 ≤ 0 := (show Odd 3 by decide).pow_nonpos hu
    have h3 : 0 < a ^ 2 * (27 * x ^ 2 + 4 * u ^ 3) := by positivity
    have h4 : 0 ≤ a ^ 2 * c * -u ^ 3 := mul_nonneg (by positivity) (neg_nonneg.2 h2)
    have h5 : c = 1 - a := by linarith
    subst h5
    nlinarith

/-- Every point of a region is joined to the chosen one. -/
theorem joinedIn_region {b : Bool × (Fin 1 → Bool)} {y : Fin 3 → ℝ} (hy : y ∈ region b) :
    JoinedIn (region b) y (base b) := by
  obtain ⟨hy, hc⟩ := hy
  have hy1 : -(1 / 2) < y 1 := hy.1.1
  have hb := (base_mem b).1
  have hy' : ![y 0, y 1, base b 2] ∈ above (b.2 0) := by
    refine ⟨⟨hy1, hb.1.2⟩, ?_⟩
    have h := hy.2
    have h0 : 0 ≤ y 2 := hy.1.2.1
    have h1 : y 2 ≤ 1 := hy.1.2.2
    show if b.2 0 then 0 < y 0 - (y 1 + ((if b.2 0 then 0 else 1) - 1 / 2)) else
      y 0 - (y 1 + ((if b.2 0 then 0 else 1) - 1 / 2)) < 0
    unfold HasSign over at h
    split_ifs at h ⊢ <;> linarith
  refine (joinedIn hy hy' fun a c _ _ hac => ?_).trans ?_
  · have e : depth (a • y + c • ![y 0, y 1, base b 2]) = depth y := by
      have h0 : a * y 0 + c * y 0 = y 0 := by rw [← add_mul, hac, one_mul]
      have h1 : a * y 1 + c * y 1 = y 1 := by rw [← add_mul, hac, one_mul]
      show -(27 * (a * y 0 + c * y 0) ^ 2 + 4 * (a * y 1 + c * y 1) ^ 3) = _
      rw [h0, h1, depth]
    rwa [e]
  cases hb1 : b.1
  · refine joinedIn hy' hb fun a c ha hc' hac => ?_
    rw [hb1] at hc ⊢
    show -(27 * (a * y 0 + c * 0) ^ 2 + 4 * (a * y 1 + c * base b 1) ^ 3) < 0
    rw [show base b 1 = 1 / 4 by simp [base, hb1]]
    exact neg_neg_iff_pos.2 (outside_pos (neg_neg_iff_pos.1 hc) ha hc' hac)
  · rw [hb1] at hc
    have hc : 27 * y 0 ^ 2 + 4 * y 1 ^ 3 < 0 := neg_pos.1 hc
    have hu : y 1 < 0 := by
      by_contra hu
      have := pow_nonneg (not_lt.1 hu) 3
      nlinarith [sq_nonneg (y 0)]
    have hy0 : ![0, y 1, base b 2] ∈ above (b.2 0) := by
      refine ⟨⟨hy1, hb.1.2⟩, ?_⟩
      show if b.2 0 then 0 < 0 - (y 1 + ((if b.2 0 then 0 else 1) - 1 / 2)) else
        0 - (y 1 + ((if b.2 0 then 0 else 1) - 1 / 2)) < 0
      split_ifs <;> linarith
    refine (joinedIn hy' hy0 fun a c ha hc' hac => ?_).trans
      (joinedIn hy0 hb fun a c ha hc' hac => ?_)
    · rw [hb1]
      refine neg_pos.2 (show 27 * (a * y 0 + c * 0) ^ 2 + 4 * (a * y 1 + c * y 1) ^ 3 < 0 from ?_)
      have h : a ^ 2 ≤ 1 := pow_le_one₀ ha (by linarith)
      rw [← add_mul, hac, one_mul, mul_zero, add_zero, mul_pow]
      linarith [mul_le_of_le_one_left (sq_nonneg (y 0)) h]
    · rw [hb1]
      refine neg_pos.2
        (show 27 * (a * 0 + c * 0) ^ 2 + 4 * (a * y 1 + c * base b 1) ^ 3 < 0 from ?_)
      rw [show base b 1 = -(1 / 4) by simp [base, hb1]]
      have h : a * y 1 + c * -(1 / 4) < 0 :=
        (convex_Iio (0 : ℝ)) hu (show -(1 / 4 : ℝ) < 0 by norm_num) ha hc' hac
      have := (show Odd 3 by decide).pow_neg h
      linarith

theorem isPreconnected_region (b : Bool × (Fin 1 → Bool)) : IsPreconnected (region b) :=
  (IsPathConnected.isConnected
    ⟨base b, base_mem b, fun {_} hy => (joinedIn_region hy).symm⟩).isPreconnected

/-- The graphic of the cusp map is the surface of depth zero. -/
theorem mem_graphic_iff {y : Fin 3 → ℝ} : y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ)
    𝓘(ℝ, Fin 3 → ℝ) (SingularityType.cusp.normalForm 1) ↔ depth y = 0 := by
  have h : depth y = 0 ↔ (y 0 / 2) ^ 2 = (-(y 1) / 3) ^ 3 := by
    rw [depth]
    constructor <;> intro h
    · linear_combination (-(1 / 108)) * h
    · linear_combination (-108) * h
  rw [h, ← CuspForm.exists_cube_iff, CuspForm.normalForm_cusp,
    CuspForm.graphic_cuspF _ (CuspForm.units_sq 1)]
  simp only [Units.val_one, Int.cast_one, mul_one, mem_ofPred_eq]
  exact exists_congr fun s => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem mem_locus {y : Fin 3 → ℝ} (hy : y ∈ slab) : y ∈ locus ↔ depth y = 0 ∨ over y = 0 := by
  have h0 : (0 : Fin 3 → ℝ) ∈ cusps := ⟨rfl, rfl, by simp⟩
  have h := mem_locus_iff h0 hy
  rw [sub_zero] at h
  rw [h, mem_graphic_iff, over, sub_eq_zero]
  rfl

theorem depth_eq_zero {ε : ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet (some ε)) : depth p = 0 :=
  mem_graphic_iff.1 ((mem_graphic (p 2) (lt_of_mem_dom hp.1)).2 (Or.inl ⟨ε, hp.1, hp.2.1⟩))

/-- On which side of the surface with the cusps and of the plane a point lies. -/
def side (y : Fin 3 → ℝ) : Bool × (Fin 1 → Bool) :=
  (decide (0 < depth y), fun _ => decide (0 < over y))

theorem mem_region_iff {b : Bool × (Fin 1 → Bool)} {y : Fin 3 → ℝ} :
    y ∈ region b ↔ y ∈ slab \ locus ∧ side y = b := by
  have h : side y = b ↔ decide (0 < depth y) = b.1 ∧ decide (0 < over y) = b.2 0 := by
    rw [Prod.ext_iff, funext_iff, Fin.forall_fin_one]
    rfl
  rw [h]
  constructor
  · rintro ⟨⟨hy, ho⟩, hd⟩
    rw [hasSign_iff] at ho hd
    exact ⟨⟨hy, fun h => ((mem_locus hy).1 h).elim hd.1 ho.1⟩, hd.2, ho.2⟩
  · rintro ⟨⟨hy, hl⟩, hd, ho⟩
    rw [mem_locus hy, not_or] at hl
    exact ⟨⟨hy, hasSign_iff.2 ⟨hl.2, ho⟩⟩, hasSign_iff.2 ⟨hl.1, hd⟩⟩

/-- The sign of a continuous function without zeros is continuous. -/
theorem continuous_sign {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => decide (0 < f x) := by
  refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
  · have e : (fun x => decide (0 < f x)) ⁻¹' {true} = {x | 0 ≤ f x} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun hx => hx.lt_of_ne (h x).symm⟩
    exact e ▸ isClosed_le continuous_const hf
  · have e : (fun x => decide (0 < f x)) ⁻¹' {true} = {x | 0 < f x} := by
      ext x
      simp
    exact e ▸ isOpen_lt continuous_const hf

theorem continuous_depth : Continuous depth := by
  unfold depth
  fun_prop

theorem continuous_over : Continuous over := by
  unfold over
  fun_prop

theorem continuous_side : Continuous fun y : ↥(slab \ locus) => side y := by
  have h (y : ↥(slab \ locus)) := (mem_locus y.2.1).not.1 y.2.2
  exact (continuous_sign (continuous_depth.comp continuous_subtype_val) fun y hy =>
    h y (Or.inl hy)).prodMk (continuous_pi fun _ =>
      continuous_sign (continuous_over.comp continuous_subtype_val) fun y hy => h y (Or.inr hy))

/-- The regions of the slab without the graphic are named by their sides. -/
def sideEquiv : ConnectedComponents ↥(slab \ locus) ≃ Bool × (Fin 1 → Bool) where
  toFun := continuous_side.connectedComponentsLift
  invFun := fun b => .mk ⟨base b, (mem_region_iff.1 (base_mem b)).1⟩
  left_inv := fun C => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    exact SelfCrossing.mk_eq_mk_of_mem (isPreconnected_region (side y))
      (fun _ h => (mem_region_iff.1 h).1) (base_mem _) (mem_region_iff.2 ⟨y.2, rfl⟩)
  right_inv := fun b => (mem_region_iff.1 (base_mem b)).2

/-- The region beside a point on the side `σ`, read off from the points nearby. -/
theorem sideEquiv_eq {C : ConnectedComponents ↥(slab \ locus)} {p : Fin 3 → ℝ} {σ : ℤˣ}
    {b : Bool × (Fin 1 → Bool)} (hC : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ h : p + (((σ : ℤ) : ℝ) * s) •
      Pi.single 0 1 ∈ slab \ locus, ConnectedComponents.mk ⟨_, h⟩ = C)
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), side (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1) = b) :
    sideEquiv C = b := by
  obtain ⟨s, ⟨h, rfl⟩, hs⟩ := (hC.and hb).exists
  exact hs

/-- Away from its zeros a continuous function keeps its sign. -/
theorem eventually_sign {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) {p : Fin 3 → ℝ} (hp : f p ≠ 0)
    (c : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      decide (0 < f (p + (c * s) • Pi.single 0 1)) = decide (0 < f p) := by
  have ht : Tendsto (fun s : ℝ => f (p + (c * s) • Pi.single 0 1)) (𝓝[>] 0) (𝓝 (f p)) := by
    refine ((hf.comp (by fun_prop : Continuous fun s : ℝ => p + (c * s) •
      (Pi.single 0 1 : Fin 3 → ℝ))).tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp
  rcases hp.lt_or_gt with h | h
  · filter_upwards [ht.eventually (eventually_lt_nhds h)] with s hs
    rw [decide_eq_false hs.not_gt, decide_eq_false h.not_gt]
  · filter_upwards [ht.eventually (eventually_gt_nhds h)] with s hs
    rw [decide_eq_true hs, decide_eq_true h]

/-- The region beside a point of a surface that ends at the cusps: the inside is on the side into
which the fold opens. -/
theorem side_some {ε σ : ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet (some ε)) (ho : over p ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), side (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1) =
      (decide (σ = ε), fun _ => decide (0 < over p)) := by
  have hr : 0 < 4 * √(-p 1 / 3) ^ 3 := by
    have := hp.1.2
    have := Real.sqrt_pos.2 (show 0 < -p 1 / 3 by linarith)
    positivity
  have h0 : p 0 = -((ε : ℤ) : ℝ) * (2 * √(-p 1 / 3) ^ 3) := hp.2.1
  have hd : depth p = 0 := depth_eq_zero hp
  filter_upwards [eventually_sign continuous_over ho ((σ : ℤ) : ℝ), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds hr)] with s hs (hs0 : 0 < s) hs1
  refine Prod.ext ?_ (funext fun _ => hs)
  show decide (0 < depth _) = _
  rw [decide_eq_decide]
  have e : depth (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1) =
      27 * s * (((σ : ℤ) : ℝ) * ((ε : ℤ) : ℝ) * (4 * √(-p 1 / 3) ^ 3) - s) := by
    have hσ := CuspForm.units_sq σ
    unfold depth at hd ⊢
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ne_eq,
      one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero]
    linear_combination hd - 27 * s ^ 2 * hσ - 54 * ((σ : ℤ) : ℝ) * s * h0
  rw [e, mul_pos_iff_of_pos_left (by positivity), sub_pos]
  generalize 4 * √(-p 1 / 3) ^ 3 = r at hr hs1 ⊢
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
    push_cast <;> simp <;> linarith

/-- The region beside a point of the plane. -/
theorem side_none {σ : ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet none) (hd : depth p ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), side (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1) =
      (decide (0 < depth p), fun _ => decide (σ = 1)) := by
  filter_upwards [eventually_sign continuous_depth hd ((σ : ℤ) : ℝ), self_mem_nhdsWithin]
    with s hs (hs0 : 0 < s)
  refine Prod.ext hs (funext fun _ => ?_)
  show decide (0 < over _) = _
  rw [decide_eq_decide]
  have h : p 0 = p 1 + (p 2 - 1 / 2) := hp.2.1
  have e : over (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1) = ((σ : ℤ) : ℝ) * s := by
    simp [over, h]
  rw [e]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using hs0
  · simpa using hs0.le

/-- The part above or below the plane of a surface that ends at the cusps. -/
def piece (ε : ℤˣ) (c : Bool) : Set (Fin 3 → ℝ) := {p ∈ sheet (some ε) | HasSign c (over p)}

/-- The parameters of a piece: the point of the fold line, and the time. -/
def params (ε : ℤˣ) (c : Bool) : Set (ℝ × ℝ) :=
  {u | 0 < ((ε : ℤ) : ℝ) * u.1 ∧ u.1 ^ 2 < 1 / 6 ∧ u.2 ∈ Icc (0 : ℝ) 1 ∧
    HasSign c (3 * u.1 ^ 2 - 2 * u.1 ^ 3 - (u.2 - 1 / 2))}

theorem piece_eq (ε : ℤˣ) (c : Bool) :
    piece ε c = (fun u : ℝ × ℝ => ![-2 * u.1 ^ 3, -3 * u.1 ^ 2, u.2]) '' params ε c := by
  have hover (s t : ℝ) :
      over ![-2 * s ^ 3, -3 * s ^ 2, t] = 3 * s ^ 2 - 2 * s ^ 3 - (t - 1 / 2) := by
    show -2 * s ^ 3 - (-3 * s ^ 2 + (t - 1 / 2)) = _
    ring
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    have h := (mem_foldGraphic (p 2) (lt_of_mem_dom hp.1)).2 ⟨hp.1, hp.2.1⟩
    rw [CuspForm.normalForm_cusp, CuspForm.foldGraphic_cuspF _ (CuspForm.units_sq 1)] at h
    obtain ⟨s, hs, h0, h1⟩ := h
    simp only [Units.val_one, Int.cast_one, mul_one] at h1
    have e : ![-2 * s ^ 3, -3 * s ^ 2, p 2] = p := by
      rw [← h0, ← h1]
      ext i
      fin_cases i <;> rfl
    refine ⟨(s, p 2), ⟨hs, ?_, hp.2.2, ?_⟩, e⟩
    · have := hp.1.1
      show s ^ 2 < 1 / 6
      linarith
    · rw [← e, hover] at hc
      exact hc
  · rintro ⟨⟨s, t⟩, ⟨hs, h6, ht, hc⟩, rfl⟩
    have h6 : s ^ 2 < 1 / 6 := h6
    have h1 : -(1 / 2) < -3 * s ^ 2 := by linarith
    have h : ![-2 * s ^ 3, -3 * s ^ 2, t] ∈ foldGraphic (SingularityType.cusp.normalForm 1) ε := by
      rw [CuspForm.normalForm_cusp, CuspForm.foldGraphic_cuspF _ (CuspForm.units_sq 1)]
      exact ⟨s, hs, rfl, by simp⟩
    obtain ⟨hd, h0⟩ := (mem_foldGraphic t h1).1 h
    refine ⟨⟨hd, h0, ht⟩, ?_⟩
    show HasSign c (over ![-2 * s ^ 3, -3 * s ^ 2, t])
    rw [hover]
    exact hc

/-- At the time `0` above the plane, and at the time `1` below it, the parameters form an interval
about `ε / 4`. -/
theorem mem_params {ε : ℤˣ} {c : Bool} {s t a b : ℝ} (hs : (s, t) ∈ params ε c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * s + b * (((ε : ℤ) : ℝ) / 4), if c then 0 else 1) ∈ params ε c := by
  obtain ⟨h0, h6, ht, hc⟩ := hs
  have h0 : 0 < ((ε : ℤ) : ℝ) * s := h0
  have h6 : s ^ 2 < 1 / 6 := h6
  have ht : t ≤ 1 := ht.2
  have hε := CuspForm.units_sq ε
  have hb' : b = 1 - a := by linarith
  have hm0 : 0 < ((ε : ℤ) : ℝ) * (a * s + b * (((ε : ℤ) : ℝ) / 4)) := by
    have h : ((ε : ℤ) : ℝ) * (a * s + b * (((ε : ℤ) : ℝ) / 4)) =
        a * (((ε : ℤ) : ℝ) * s) + b * (1 / 4) := by
      linear_combination b / 4 * hε
    rw [h]
    exact convex_Ioi (0 : ℝ) h0 (show (0 : ℝ) < 1 / 4 by norm_num) ha hb hab
  have hsq : (a * s + b * (((ε : ℤ) : ℝ) / 4)) ^ 2 ≤ a * s ^ 2 + b * (1 / 16) := by
    have : a * s ^ 2 + b * (1 / 16) - (a * s + b * (((ε : ℤ) : ℝ) / 4)) ^ 2 =
        a * b * (s - ((ε : ℤ) : ℝ) / 4) ^ 2 := by
      subst hb'
      linear_combination (-(1 - a) / 16) * hε
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s - ((ε : ℤ) : ℝ) / 4))]
  have hm6 : (a * s + b * (((ε : ℤ) : ℝ) / 4)) ^ 2 < 1 / 6 := hsq.trans_lt
    (convex_Iio (1 / 6 : ℝ) h6 (show (1 / 16 : ℝ) < 1 / 6 by norm_num) ha hb hab)
  refine ⟨hm0, hm6, by cases c <;> simp, ?_⟩
  cases c
  · have hc : 3 * s ^ 2 - 2 * s ^ 3 - (t - 1 / 2) < 0 := hc
    show 3 * (a * s + b * (((ε : ℤ) : ℝ) / 4)) ^ 2 - 2 * (a * s + b * (((ε : ℤ) : ℝ) / 4)) ^ 3 -
      (1 - 1 / 2) < 0
    rcases Int.units_eq_one_or ε with rfl | rfl
    · push_cast at hm0 hm6 ⊢
      rw [one_mul] at hm0
      linarith [pow_pos hm0 3]
    · have h := (convexOn_pow 3).2 (show (0 : ℝ) ≤ -s by simpa using h0.le)
        (show (0 : ℝ) ≤ 1 / 4 by norm_num) ha hb hab
      simp only [smul_eq_mul] at h
      push_cast at hsq ⊢
      have h' : a * (3 * s ^ 2 - 2 * s ^ 3) + b * (7 / 32) < 1 / 2 :=
        convex_Iio (1 / 2 : ℝ) (show _ < (1 / 2 : ℝ) by linarith)
          (show (7 / 32 : ℝ) < 1 / 2 by norm_num) ha hb hab
      have e : (a * s + b * (-1 / 4)) ^ 3 = -(a * -s + b * (1 / 4)) ^ 3 := by ring
      rw [e]
      linarith
  · show 0 < 3 * (a * s + b * (((ε : ℤ) : ℝ) / 4)) ^ 2 - 2 * (a * s + b * (((ε : ℤ) : ℝ) / 4)) ^ 3 -
      (0 - 1 / 2)
    generalize a * s + b * (((ε : ℤ) : ℝ) / 4) = m at hm6
    have h1 : 0 ≤ 3 - 2 * m := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg m) h1]

theorem joinedIn_params {ε : ℤˣ} {c : Bool} {u : ℝ × ℝ} (hu : u ∈ params ε c) :
    JoinedIn (params ε c) u (((ε : ℤ) : ℝ) / 4, if c then 0 else 1) := by
  obtain ⟨s, t⟩ := u
  have h1 : (s, if c then 0 else 1) ∈ params ε c := by
    simpa using mem_params hu zero_le_one le_rfl (add_zero 1)
  refine (JoinedIn.of_segment_subset (y := (s, if c then 0 else 1)) ?_).trans
    (JoinedIn.of_segment_subset ?_)
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have e : a • (s, t) + b • (s, if c then (0 : ℝ) else 1) =
        (s, a * t + b * if c then 0 else 1) :=
      Prod.ext (by simp [← add_mul, hab]) (by simp)
    rw [e]
    refine ⟨h1.1, h1.2.1, convex_Icc (0 : ℝ) 1 hu.2.2.1 h1.2.2.1 ha hb hab, ?_⟩
    convert hu.2.2.2.convexComb h1.2.2.2 ha hb hab using 1
    linear_combination (-(3 * s ^ 2 - 2 * s ^ 3 + 1 / 2)) * hab
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have e : a • (s, if c then (0 : ℝ) else 1) + b • (((ε : ℤ) : ℝ) / 4, if c then 0 else 1) =
        (a * s + b * (((ε : ℤ) : ℝ) / 4), if c then 0 else 1) :=
      Prod.ext (by simp) (by cases c <;> simp [hab])
    rw [e]
    exact mem_params hu ha hb hab

theorem isPreconnected_piece (ε : ℤˣ) (c : Bool) : IsPreconnected (piece ε c) := by
  rw [piece_eq]
  refine IsPreconnected.image ?_ _ (Continuous.continuousOn (continuous_pi fun i => ?_))
  · rcases (params ε c).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h]
      exact isPreconnected_empty
    · exact (IsPathConnected.isConnected ⟨_, (joinedIn_params hu).target_mem,
        fun {_} hv => (joinedIn_params hv).symm⟩).isPreconnected
  · fin_cases i
    · show Continuous fun u : ℝ × ℝ => -2 * u.1 ^ 3
      fun_prop
    · show Continuous fun u : ℝ × ℝ => -3 * u.1 ^ 2
      fun_prop
    · exact continuous_snd


/-- The points where two fold surfaces cross. -/
theorem crossing_two :
    {p | ∃ g : Fin 2 → ℝ × ℝ → ℝ, (∀ i, IsLocalBranchAt sheet p (g i)) ∧
      Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)} =
        {p ∈ sheet none | ∃ ε, p ∈ sheet (some ε)} := by
  ext p
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨s, hs, e, -⟩ := exists_of_isLocalBranchAt (hg 0)
    obtain ⟨s', hs', e', -⟩ := exists_of_isLocalBranchAt (hg 1)
    have hne : s ≠ s' := fun hss => h (show (0 : Fin 2) ≠ 1 by decide) (by rw [e, e', hss])
    have hss : s.isSome ≠ s'.isSome := fun hss => hne <|
      isSome_injOn (t := p 2) (u := p 1) (h := p 0) ⟨hs.1, hs.2.1⟩ ⟨hs'.1, hs'.2.1⟩ hss
    rcases s with _ | ε <;> rcases s' with _ | ε'
    · exact (hss rfl).elim
    · exact ⟨hs, ε', hs'⟩
    · exact ⟨hs', ε, hs⟩
    · exact (hss rfl).elim
  · rintro ⟨h, ε, hε⟩
    have hne : fderiv ℝ (fun u : ℝ × ℝ => height u.2 none u.1) (p 1, p 2) ≠
        fderiv ℝ (fun u : ℝ × ℝ => height u.2 (some ε) u.1) (p 1, p 2) := by
      rw [(hasFDerivAt_height (u := (p 1, p 2)) h.1).fderiv,
        (hasFDerivAt_height (u := (p 1, p 2)) hε.1).fderiv]
      intro e
      have e := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) e
      simp only [diff_apply, mul_one, mul_zero, add_zero] at e
      exact Option.some_ne_none ε (eq_of_slope_eq h hε e).symm
    refine ⟨![fun u => height u.2 none u.1, fun u => height u.2 (some ε) u.1], fun i => ?_,
      fun i j hij => ?_⟩
    · fin_cases i
      exacts [isLocalBranchAt h, isLocalBranchAt hε]
    · fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, hne, hne.symm, (hij rfl).elim]

/-- The function whose sign tells the pieces of a fold surface apart. -/
def other : Option ℤˣ → (Fin 3 → ℝ) → ℝ
  | none => depth
  | some _ => over

theorem continuous_other (s : Option ℤˣ) : Continuous (other s) := by
  cases s
  exacts [continuous_depth, continuous_over]

/-- The region on the side `σ` of a fold surface, for the piece of it named by `b`. -/
def beside (σ : ℤˣ) (b : Bool) : Option ℤˣ → Bool × (Fin 1 → Bool)
  | none => (b, fun _ => decide (σ = 1))
  | some ε => (decide (σ = ε), fun _ => b)

/-- The region beside a point of a fold surface. -/
theorem sideEquiv_eq_beside {C : ConnectedComponents ↥(slab \ locus)} {s : Option ℤˣ}
    {p : Fin 3 → ℝ} {σ : ℤˣ} (hp : p ∈ sheet s) (h0 : other s p ≠ 0)
    (hC : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ h : p + (((σ : ℤ) : ℝ) * r) • Pi.single 0 1 ∈ slab \ locus,
      ConnectedComponents.mk ⟨_, h⟩ = C) : sideEquiv C = beside σ (decide (0 < other s p)) s := by
  cases s
  exacts [sideEquiv_eq hC (side_none hp h0), sideEquiv_eq hC (side_some hp h0)]

/-- The smooth part of a fold surface is the part off the crossings. -/
theorem smooth_eq (s : Option ℤˣ) : sheet s \ (closure {p ∈ sheet none | ∃ ε, p ∈ sheet (some ε)} ∪
    (⋃ _ : Unit, cusps) ∪ ((∅ : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) =
      {p ∈ sheet s | other s p ≠ 0} := by
  have hcl : closure {p ∈ sheet none | ∃ ε, p ∈ sheet (some ε)} ⊆ {p | depth p = 0 ∧ over p = 0} :=
    closure_minimal (fun p ⟨h, ε, hε⟩ => ⟨depth_eq_zero hε, sub_eq_zero.2 h.2.1⟩)
      ((isClosed_eq continuous_depth continuous_const).inter
        (isClosed_eq continuous_over continuous_const))
  rw [Finset.coe_empty, union_empty, iUnion_const]
  ext p
  refine and_congr_right fun hp => not_congr ⟨?_, fun h => ?_⟩
  · rintro (h | h)
    · cases s
      exacts [(hcl h).1, (hcl h).2]
    · obtain ⟨rfl, -⟩ := eq_of_mem_sheet_of_mem_cusps hp h
      exact mem_graphic_iff.1 ((mem_graphic (p 2) (lt_of_mem_dom hp.1)).2 (Or.inr ⟨h.1, h.2.1⟩))
  · cases s with
    | none =>
      rcases (mem_graphic (p 2) (lt_of_mem_dom hp.1)).1 (mem_graphic_iff.2 h) with ⟨ε, h⟩ | h
      · exact Or.inl (subset_closure ⟨hp, ε, h.1, h.2, hp.2.2⟩)
      · exact Or.inr ⟨h.1, h.2, hp.2.2⟩
    | some ε =>
      exact Or.inl (subset_closure ⟨⟨lt_of_mem_dom hp.1, sub_eq_zero.1 h, hp.2.2⟩, ε, hp⟩)

/-- Both pieces of a surface that ends at the cusps come up to the points where it crosses the
plane. -/
theorem mem_closure_piece {ε : ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet (some ε)) (ho : over p = 0)
    (h : p 2 ∈ Ioo (0 : ℝ) 1) (c : Bool) : p ∈ closure (piece ε c) := by
  have ht : Tendsto (fun t : ℝ => ![p 0, p 1, t]) (𝓝 (p 2)) (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    exacts [tendsto_const_nhds, tendsto_const_nhds, tendsto_id]
  have hmem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : HasSign c (p 2 - t)) :
      ![p 0, p 1, t] ∈ piece ε c := by
    refine ⟨⟨hp.1, hp.2.1, Ioo_subset_Icc_self ht⟩, ?_⟩
    have e : over ![p 0, p 1, t] = p 2 - t := by
      show p 0 - (p 1 + (t - 1 / 2)) = p 2 - t
      unfold over at ho
      linarith
    rwa [e]
  have hI := Ioo_mem_nhds h.1 h.2
  cases c
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (p 2)))) ?_
    filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with t h1 h2
    exact hmem h1 (sub_neg.2 h2)
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (p 2)))) ?_
    filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with t h1 h2
    exact hmem h1 (sub_pos.2 h2)

/-- A piece that comes up to a cusp contains paths to it, which differ in time by the order `r²`. -/
theorem exists_path {ε : ℤˣ} {b : Bool} {p : Fin 3 → ℝ} (hp : p ∈ cusps)
    (hc : p ∈ closure (piece ε b)) : ∃ m : ℝ, ∀ c ∈ Icc m (m + 1), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      p + (r ^ 3 • ![-2 * ((ε : ℤ) : ℝ), 0, 0] + r ^ 2 • ![0, -3, c]) ∈ piece ε b := by
  have hε := CuspForm.units_sq ε
  have ho : over p = 1 / 2 - p 2 := by
    rw [over, hp.1, hp.2.1]
    ring
  have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 4 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  have key {r c : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) (ht : p 2 + c * r ^ 2 ∈ Icc (0 : ℝ) 1)
      (h : HasSign b (3 * r ^ 2 - 2 * ((ε : ℤ) : ℝ) * r ^ 3 - (p 2 + c * r ^ 2 - 1 / 2))) :
      p + (r ^ 3 • ![-2 * ((ε : ℤ) : ℝ), 0, 0] + r ^ 2 • ![0, -3, c]) ∈ piece ε b := by
    rw [piece_eq]
    refine ⟨(((ε : ℤ) : ℝ) * r, p 2 + c * r ^ 2), ⟨?_, ?_, ht, ?_⟩, ?_⟩
    · show 0 < ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * r)
      rwa [← mul_assoc, ← sq, hε, one_mul]
    · show (((ε : ℤ) : ℝ) * r) ^ 2 < 1 / 6
      rw [mul_pow, hε, one_mul]
      nlinarith
    · convert h using 1
      show 3 * (((ε : ℤ) : ℝ) * r) ^ 2 - 2 * (((ε : ℤ) : ℝ) * r) ^ 3 - (p 2 + c * r ^ 2 - 1 / 2) = _
      linear_combination (3 * r ^ 2 - 2 * r ^ 3 * ((ε : ℤ) : ℝ)) * hε
    · ext i
      fin_cases i
      · show -2 * (((ε : ℤ) : ℝ) * r) ^ 3 = p 0 + (r ^ 3 * (-2 * ((ε : ℤ) : ℝ)) + r ^ 2 * 0)
        rw [hp.1]
        linear_combination (-2 * r ^ 3 * ((ε : ℤ) : ℝ)) * hε
      · show -3 * (((ε : ℤ) : ℝ) * r) ^ 2 = p 1 + (r ^ 3 * 0 + r ^ 2 * -3)
        rw [hp.2.1]
        linear_combination (-3 * r ^ 2) * hε
      · show p 2 + c * r ^ 2 = p 2 + (r ^ 3 * 0 + r ^ 2 * c)
        ring
  have hcube {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) : |2 * ((ε : ℤ) : ℝ) * r ^ 3| ≤ r ^ 2 := by
    have h1 : |((ε : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [abs_mul, abs_mul, h1, abs_of_pos (pow_pos hr 3), abs_two]
    nlinarith [sq_nonneg r]
  cases b
  · have h : 1 / 2 ≤ p 2 := by
      have h := closure_minimal (t := {p | over p ≤ 0})
        (fun p (hp : p ∈ piece ε false) => le_of_lt hp.2)
        (isClosed_le continuous_over continuous_const) hc
      have h : over p ≤ 0 := h
      linarith
    rcases hp.2.2.2.lt_or_eq with h1 | h1
    · refine ⟨6, fun c hc => ?_⟩
      have ht : Tendsto (fun r : ℝ => p 2 + c * r ^ 2) (𝓝 0) (𝓝 (p 2)) :=
        (by fun_prop : Continuous fun r : ℝ => p 2 + c * r ^ 2).tendsto' _ _ (by simp)
      have ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), p 2 + c * r ^ 2 < 1 :=
        nhdsWithin_le_nhds (ht.eventually (eventually_lt_nhds h1))
      filter_upwards [h4, ht, self_mem_nhdsWithin] with r hr4 ht (hr : 0 < r)
      have hc := mul_le_mul_of_nonneg_right hc.1 (sq_nonneg r)
      refine key hr hr4 ⟨by nlinarith, ht.le⟩ ?_
      have := abs_le.1 (hcube hr hr4)
      show _ < (0 : ℝ)
      nlinarith [pow_pos hr 2]
    · refine ⟨-1, fun c hc => ?_⟩
      filter_upwards [h4, self_mem_nhdsWithin] with r hr4 (hr : 0 < r)
      have h0 := mul_le_mul_of_nonneg_right hc.1 (sq_nonneg r)
      have h2 := mul_le_mul_of_nonneg_right hc.2 (sq_nonneg r)
      have h3 : r ^ 2 < 1 / 16 := by nlinarith
      refine key hr hr4 ⟨by linarith, by linarith⟩ ?_
      have := abs_le.1 (hcube hr hr4)
      show _ < (0 : ℝ)
      linarith
  · have h : p 2 ≤ 1 / 2 := by
      have h := closure_minimal (t := {p | 0 ≤ over p})
        (fun p (hp : p ∈ piece ε true) => le_of_lt hp.2)
        (isClosed_le continuous_const continuous_over) hc
      have h : 0 ≤ over p := h
      linarith
    refine ⟨0, fun c hc => ?_⟩
    filter_upwards [h4, self_mem_nhdsWithin] with r hr4 (hr : 0 < r)
    have h0 := mul_le_mul_of_nonneg_right hc.1 (sq_nonneg r)
    have h2 := mul_le_mul_of_nonneg_right hc.2 (sq_nonneg r)
    have h3 : r ^ 2 < 1 / 16 := by nlinarith
    refine key hr hr4 ⟨by linarith [hp.2.2.1], by linarith⟩ ?_
    have := abs_le.1 (hcube hr hr4)
    show (0 : ℝ) < _
    nlinarith [pow_pos hr 2]

/-- No smooth surface `h = 0` with `dh ≠ 0` contains a piece near a cusp. -/
theorem fderiv_eq_zero {ε : ℤˣ} {b : Bool} {p : Fin 3 → ℝ} (hp : p ∈ cusps)
    (hc : p ∈ closure (piece ε b)) {h : (Fin 3 → ℝ) → ℝ} (hh : ContDiffAt ℝ ∞ h p)
    (hg : ∀ᶠ q in 𝓝 p, q ∈ piece ε b → h q = 0) : fderiv ℝ h p = 0 := by
  have hε := CuspForm.units_sq ε
  obtain ⟨m, hm⟩ := exists_path hp hc
  have key {c : ℝ} (hc : c ∈ Icc m (m + 1)) :
      fderiv ℝ h p ![0, -3, c] = 0 ∧ fderiv ℝ h p ![-2 * ((ε : ℤ) : ℝ), 0, 0] = 0 := by
    let γ : ℝ → Fin 3 → ℝ := fun r =>
      p + (r ^ 3 • ![-2 * ((ε : ℤ) : ℝ), 0, 0] + r ^ 2 • ![0, -3, c])
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
      refine ((by fun_prop : Continuous γ).tendsto' 0 p ?_).mono_left nhdsWithin_le_nhds
      simp only [γ, zero_pow three_ne_zero, zero_pow two_ne_zero, zero_smul, add_zero]
    have hz : ∀ᶠ r in 𝓝[>] (0 : ℝ), h (γ r) = 0 :=
      ((hγ.eventually hg).and (hm c hc)).mono fun r hr => hr.1 hr.2
    have h0 : h p = 0 := tendsto_nhds_unique (hh.continuousAt.tendsto.comp hγ)
      (tendsto_const_nhds.congr' (hz.mono fun r hr => hr.symm))
    exact fderiv_eq_zero_of_cusp (hh.of_le (by norm_cast)) (hz.mono fun r hr => hr.trans h0.symm)
  obtain ⟨e1, e0⟩ := key (left_mem_Icc.2 (by linarith))
  have e2 := (key (right_mem_Icc.2 (by linarith))).1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = (-((ε : ℤ) : ℝ) * v 0 / 2) • ![-2 * ((ε : ℤ) : ℝ), 0, 0] +
      ((-v 1 / 3) • ![0, -3, m] + (v 2 + m * v 1 / 3) • (![0, -3, m + 1] - ![0, -3, m])) := by
    ext i
    fin_cases i
    · show v 0 = -((ε : ℤ) : ℝ) * v 0 / 2 * (-2 * ((ε : ℤ) : ℝ)) +
        (-v 1 / 3 * 0 + (v 2 + m * v 1 / 3) * (0 - 0))
      linear_combination (-v 0) * hε
    · show v 1 = -((ε : ℤ) : ℝ) * v 0 / 2 * 0 +
        (-v 1 / 3 * -3 + (v 2 + m * v 1 / 3) * (-3 - -3))
      ring
    · show v 2 = -((ε : ℤ) : ℝ) * v 0 / 2 * 0 +
        (-v 1 / 3 * m + (v 2 + m * v 1 / 3) * (m + 1 - m))
      ring
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_sub, e0, e1, e2]
  simp

/-- A surface that ends at the cusps is smooth, also where it crosses the plane. -/
theorem exists_regular {ε : ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet (some ε)) :
    ∃ h : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ ∞ h p ∧ fderiv ℝ h p ≠ 0 ∧
      ∀ q ∈ sheet (some ε), h q = 0 := by
  refine ⟨fun q => q 0 - height (q 2) (some ε) (q 1), ?_, ?_, fun q hq => sub_eq_zero.2 hq.2.1⟩
  · exact (contDiff_apply ℝ ℝ (0 : Fin 3)).contDiffAt.sub
      (ContDiffAt.comp (g := fun u : ℝ × ℝ => height u.2 (some ε) u.1)
        (f := fun q : Fin 3 → ℝ => (q 1, q 2)) p (contDiffAt_height (u := (p 1, p 2)) hp.1)
          (ContDiff.contDiffAt (by fun_prop)))
  · have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) p).sub
      (HasFDerivAt.comp (g := fun u : ℝ × ℝ => height u.2 (some ε) u.1)
        (f := fun q : Fin 3 → ℝ => (q 1, q 2)) p (hasFDerivAt_height (u := (p 1, p 2)) hp.1)
          ((hasFDerivAt_apply (1 : Fin 3) p).prodMk (hasFDerivAt_apply (2 : Fin 3) p)))
    intro e
    have e := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) (h.fderiv.symm.trans e)
    simp [diff_apply] at e

/-- A point at which the surface `some ε` crosses the plane. -/
def crossingPoint (ε : ℤˣ) : Fin 3 → ℝ :=
  ![-(((ε : ℤ) : ℝ) / 32), -(3 / 16), 11 / 16 - ((ε : ℤ) : ℝ) / 32]

theorem crossingPoint_time (ε : ℤˣ) : crossingPoint ε 2 ∈ Ioo (0 : ℝ) 1 := by
  show 11 / 16 - ((ε : ℤ) : ℝ) / 32 ∈ Ioo (0 : ℝ) 1
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

theorem crossingPoint_mem (ε : ℤˣ) : crossingPoint ε ∈ sheet (some ε) := by
  refine ⟨⟨?_, ?_⟩, ?_, Ioo_subset_Icc_self (crossingPoint_time ε)⟩
  · show -(1 / 2) < (-(3 / 16) : ℝ)
    norm_num
  · show (-(3 / 16) : ℝ) < 0
    norm_num
  · show -(((ε : ℤ) : ℝ) / 32) = -((ε : ℤ) : ℝ) * (2 * √(-(-(3 / 16)) / 3) ^ 3)
    rw [show (-(-(3 / 16)) / 3 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring

theorem over_crossingPoint (ε : ℤˣ) : over (crossingPoint ε) = 0 := by
  show -(((ε : ℤ) : ℝ) / 32) - (-(3 / 16) + (11 / 16 - ((ε : ℤ) : ℝ) / 32 - 1 / 2)) = 0
  ring

end ComplementaryLemmas.CuspPlane
