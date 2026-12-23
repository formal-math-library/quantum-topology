/-
The halves of a manifold over a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The halves of a manifold over a torus

A manifold `W` that is flat away from a plane is homotopy equivalent to the part of it above a
collar of its lower side, and the collar is contractible.  The same holds with the upper side.

## Main definitions

* `KirbySiebenmann.halfPart s W`: the part of `W` over a cube and above a lower collar, for `s = 1`,
  or below an upper one, for `s = -1`.
* `KirbySiebenmann.slab s W`: the lowest part of it, or the highest one.

## Main results

* `KirbySiebenmann.IsFlatOutside.nonempty_homotopyEquiv_halfPart`
* `KirbySiebenmann.IsFlatOutside.contractibleSpace_slab`
-/

open Set Topology unitInterval
open scoped ContinuousMap

noncomputable section

namespace KirbySiebenmann

/-- A deformation of the set `B` into the subset `A` that preserves `A` is a homotopy
equivalence. -/
theorem nonempty_homotopyEquiv_of_deformation {E : Type*} [TopologicalSpace E] {A B : Set E}
    (hAB : A ⊆ B) {H : I × E → E} (hH : Continuous H) (h0 : ∀ x ∈ B, H (0, x) = x)
    (h1 : ∀ x ∈ B, H (1, x) ∈ A) (hA : ∀ t, ∀ x ∈ A, H (t, x) ∈ A)
    (hB : ∀ t, ∀ x ∈ B, H (t, x) ∈ B) : Nonempty (B ≃ₕ A) := by
  refine ⟨⟨⟨fun x => ⟨H (1, x), h1 x x.2⟩, by fun_prop⟩, ⟨_, continuous_inclusion hAB⟩,
    ⟨.symm ⟨⟨fun z => ⟨H (z.1, z.2), hB _ _ z.2.2⟩, by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩,
    ⟨.symm ⟨⟨fun z => ⟨H (z.1, z.2), hA _ _ z.2.2⟩, by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩⟩⟩
  · exact Subtype.ext (h0 x x.2)
  · rfl
  · exact Subtype.ext (h0 x (hAB x.2))
  · rfl

/-- If all maps of `S` to a space are null-homotopic, then so are those to a homotopy equivalent
space. -/
theorem nullhomotopic_of_homotopyEquiv {A B S : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace S] (e : B ≃ₕ A) (h : ∀ f : C(S, B), f.Nullhomotopic) (f : C(S, A)) :
    f.Nullhomotopic := by
  obtain ⟨y, hy⟩ := (h (e.invFun.comp f)).comp_right e.toFun
  exact ⟨y, .trans (.comp e.right_inv.symm (.refl f)) hy⟩

variable {V : Type*} [NormedAddCommGroup V] {W : Set ((Fin 5 → ℝ) × V)}

/-- The distance from the axis in the first two coordinates. -/
def radius (p : (Fin 5 → ℝ) × V) : ℝ := max |p.1 0| |p.1 1|

/-- What lies over the cube and above the lower collar, for `s = 1`, or below the upper one, for
`s = -1`. -/
def halfPart (s : ℝ) (W : Set ((Fin 5 → ℝ) × V)) : Set ((Fin 5 → ℝ) × V) :=
  {p | p ∈ W ∧ ¬ IsFar 5 p.1 ∧ radius p - 9 / 2 < s * p.1 4}

/-- The lowest part of what lies above the lower collar, or the highest part of what lies below the
upper one. -/
def slab (s : ℝ) (W : Set ((Fin 5 → ℝ) × V)) : Set ((Fin 5 → ℝ) × V) :=
  {p | p ∈ halfPart s W ∧ s * p.1 4 < radius p - 4}

/-- The slab is flat and star-shaped. -/
theorem IsFlatOutside.contractibleSpace_slab [NormedSpace ℝ V] (hW : IsFlatOutside W) {s : ℝ}
    (hs : |s| = 1) : ContractibleSpace (slab s W) := by
  have hs' : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have habs (a : ℝ) : |s * a| = |a| := by rw [abs_mul, hs, one_mul]
  have hfar {x : Fin 5 → ℝ} (h : s * x 4 < max |x 0| |x 1| - 4) : IsFar 1 x := by
    by_contra! h'
    simp only [IsFar, not_or, not_le] at h'
    have h1 : max |x 0| |x 1| < 1 := max_lt h'.1 h'.2.1
    have h2 := neg_abs_le (s * x 4)
    rw [habs] at h2
    linarith [h'.2.2]
  let c : (Fin 5 → ℝ) × V := (Pi.single 4 (s * -(17 / 4)), 0)
  have hc : StarConvex ℝ c (slab s W) := by
    rintro ⟨x, v⟩ ⟨⟨hx, h5, h1⟩, h2⟩ a b ha hb hab
    simp only [radius] at h1 h2
    obtain rfl := (hW.mem_iff x v (hfar h2)).1 hx
    simp only [IsFar, not_or, not_le] at h5
    have e (i : Fin 5) (hi : i ≠ 4) : |(a • c + b • (x, (0 : V))).1 i| = b * |x i| := by
      simp [c, hi, abs_mul, abs_of_nonneg hb]
    have e4 : s * (a • c + b • (x, (0 : V))).1 4 = b * (s * x 4) - 17 / 4 * a := by
      simp [c]
      linear_combination -(17 / 4 * a) * hs'
    have er : radius (a • c + b • (x, (0 : V))) = b * max |x 0| |x 1| := by
      rw [radius, e 0 (by decide), e 1 (by decide), mul_max_of_nonneg _ _ hb]
    have ev : a • c + b • (x, (0 : V)) = ((a • c + b • (x, (0 : V))).1, 0) := by simp [c]
    have hlt {u v w : ℝ} (hu : u < w) (hv : v < w) : a * u + b * v < w :=
      convex_Iio (𝕜 := ℝ) w hu hv ha hb hab
    have h4 : s * (a • c + b • (x, (0 : V))).1 4 < radius (a • c + b • (x, (0 : V))) - 4 := by
      rw [e4, er]
      linarith [hlt (u := -(17 / 4)) (v := s * x 4 - max |x 0| |x 1|) (w := -4) (by norm_num)
        (by linarith)]
    refine ⟨⟨ev ▸ (hW.mem_iff _ 0 (hfar h4)).2 rfl, ?_, ?_⟩, h4⟩
    · simp only [IsFar, not_or, not_le]
      refine ⟨?_, ?_, ?_⟩
      · rw [e 0 (by decide)]
        linarith [hlt (u := 0) (by norm_num) h5.1]
      · rw [e 1 (by decide)]
        linarith [hlt (u := 0) (by norm_num) h5.2.1]
      · rw [← habs, e4]
        have h6 := abs_lt.1 ((habs _).trans_lt h5.2.2)
        refine abs_lt.2 ⟨?_, ?_⟩
        · linarith [hlt (u := 17 / 4) (v := -(s * x 4)) (w := 5) (by norm_num) (by linarith)]
        · linarith [hlt (u := -(17 / 4)) (by norm_num) h6.2]
    · rw [e4, er]
      linarith [hlt (u := 17 / 4) (v := max |x 0| |x 1| - s * x 4) (w := 9 / 2) (by norm_num)
        (by linarith)]
  have hc4 : s * c.1 4 = -(17 / 4) := by simp [c, ← mul_assoc, hs']
  have hcr : radius c = 0 := by simp [radius, c]
  have h4 : s * c.1 4 < radius c - 4 := by rw [hc4, hcr]; norm_num
  refine hc.contractibleSpace ⟨c, ⟨(hW.mem_iff _ 0 (hfar h4)).2 rfl, ?_, ?_⟩, h4⟩
  · simp [IsFar, c, abs_mul, hs]
    norm_num
  · rw [hc4, hcr]
    norm_num

/-- **Squeezing** `W` into the half. -/
theorem IsFlatOutside.nonempty_homotopyEquiv_halfPart (hW : IsFlatOutside W) {s : ℝ}
    (hs : |s| = 1) : Nonempty (W ≃ₕ halfPart s W) := by
  have habs (a : ℝ) : |s * a| = |a| := by rw [abs_mul, hs, one_mul]
  let M (x : Fin 5 → ℝ) : ℝ := max (max |x 0| |x 1|) |x 4|
  have hM (r : ℝ) (x : Fin 5 → ℝ) : IsFar r x ↔ r ≤ M x := by simp [IsFar, M, or_assoc]
  let k (t : I) (x : Fin 5 → ℝ) : ℝ := 1 - t + t / max 1 (M x)
  have hN (x) : 0 < max 1 (M x) := zero_lt_one.trans_le (le_max_left _ _)
  have hk0 (t x) : (max 1 (M x))⁻¹ ≤ k t x := by
    have h1 := inv_le_one_of_one_le₀ (le_max_left 1 (M x))
    have h2 := mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 h1)
    simp only [k, div_eq_mul_inv]
    linarith
  have hk1 (t x) : k t x ≤ 1 := by
    have := div_le_self t.2.1 (le_max_left 1 (M x))
    simp only [k]
    linarith
  have hk (t x) : 0 < k t x := (inv_pos.2 (hN x)).trans_le (hk0 t x)
  let H (z : I × ((Fin 5 → ℝ) × V)) : (Fin 5 → ℝ) × V :=
    (fun i => if i = 2 ∨ i = 3 then z.2.1 i else k z.1 z.2.1 * z.2.1 i, z.2.2)
  have hH : Continuous H := by
    have hc : Continuous fun z : I × ((Fin 5 → ℝ) × V) => k z.1 z.2.1 := by
      refine (by fun_prop : Continuous fun z : I × ((Fin 5 → ℝ) × V) => 1 - (z.1 : ℝ)).add
        (Continuous.div (by fun_prop) (by fun_prop) fun z => (hN _).ne')
    refine (continuous_pi fun i => ?_).prodMk (by fun_prop)
    by_cases hi : i = 2 ∨ i = 3
    · simp only [hi, if_true]
      fun_prop
    · simp only [hi, if_false]
      exact hc.mul (by fun_prop)
  have hH0 (t p) : (H (t, p)).1 0 = k t p.1 * p.1 0 := by simp [H]
  have hH1 (t p) : (H (t, p)).1 1 = k t p.1 * p.1 1 := by simp [H]
  have hH4 (t p) : (H (t, p)).1 4 = k t p.1 * p.1 4 := by simp [H]
  have hHr (t p) : radius (H (t, p)) = k t p.1 * radius p := by
    simp only [radius, hH0, hH1, abs_mul, abs_of_pos (hk t p.1),
      mul_max_of_nonneg _ _ (hk t p.1).le]
  have hHM (t p) : M (H (t, p)).1 = k t p.1 * M p.1 := by
    simp only [M, hH0, hH1, hH4, abs_mul, abs_of_pos (hk t p.1),
      mul_max_of_nonneg _ _ (hk t p.1).le]
  have hid {t : I} {p : (Fin 5 → ℝ) × V} (h : k t p.1 = 1) : H (t, p) = p := by simp [H, h]
  have hB (t : I) (p : (Fin 5 → ℝ) × V) (hp : p ∈ W) : H (t, p) ∈ W := by
    rcases le_or_gt 1 (M p.1) with h | h
    · refine (hW.mem_iff _ _ ((hM _ _).2 ?_)).2 ((hW.mem_iff p.1 p.2 ((hM _ _).2 h)).1 hp)
      have h1 := mul_le_mul_of_nonneg_right (hk0 t p.1) (zero_le_one.trans h)
      rwa [max_eq_right h, inv_mul_cancel₀ (zero_lt_one.trans_le h).ne', ← hHM] at h1
    · have h1 : k t p.1 = 1 := by simp [k, max_eq_left h.le]
      exact (hid h1).symm ▸ hp
  have h1 (p : (Fin 5 → ℝ) × V) : M (H (1, p)).1 ≤ 1 := by
    rw [hHM, show k 1 p.1 = (max 1 (M p.1))⁻¹ by simp [k], inv_mul_le_one₀ (hN _)]
    exact le_max_right _ _
  refine nonempty_homotopyEquiv_of_deformation (fun p hp => hp.1) hH (fun p hp => hid (by simp [k]))
    (fun p hp => ⟨hB 1 p hp, fun h => ?_, ?_⟩) (fun t p hp => ⟨hB t p hp.1, fun h => ?_, ?_⟩) hB
  · linarith [(hM _ _).1 h, h1 p]
  · have h2 : radius (H (1, p)) ≤ 1 := (le_max_left _ _).trans (h1 p)
    have h3 := neg_le_of_abs_le ((habs _).trans_le ((le_max_right _ _).trans (h1 p)))
    linarith
  · have h2 := mul_le_of_le_one_left ((abs_nonneg _).trans (le_max_right _ _)) (hk1 t p.1)
      (b := M p.1)
    exact hp.2.1 ((hM _ _).2 (((hM _ _).1 h).trans ((hHM t p).trans_le h2)))
  · rw [hHr, hH4]
    nlinarith [mul_lt_mul_of_pos_left hp.2.2 (hk t p.1), hk1 t p.1]

end KirbySiebenmann

end
