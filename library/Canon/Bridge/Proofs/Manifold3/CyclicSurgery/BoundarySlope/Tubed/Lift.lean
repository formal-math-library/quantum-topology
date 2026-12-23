/-
Paths in the chart of a tubed position read in angles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Position
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Paths in the chart of a tubed position

A path in the chart has coordinates made of two real angles and a height.  Two paths with
coordinates in one contractible set and the same ends are homotopic in any set that holds that
set, and an angle on which the height test keeps its sign moves by less than a period of it.

## Main results

* `CyclicSurgery.TubedPosition.exists_lift`: the coordinates of a path.
* `CyclicSurgery.TubedPosition.homotopic_of_lifts`: the comparison of two paths.
* `CyclicSurgery.abs_sub_lt_of_sin_sign`, `CyclicSurgery.eq_of_sin_sign`: the two intervals.
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

/-- The values of a real path between two of them are taken. -/
theorem uIcc_subset_range (L : C(I, ℝ)) (s t : I) : uIcc (L s) (L t) ⊆ range L :=
  (isPreconnected_range L.continuous).ordConnected.uIcc_subset ⟨s, rfl⟩ ⟨t, rfl⟩

/-- An angle moves by less than a period while the height test keeps its sign. -/
theorem abs_sub_lt_of_sin_sign {m : ℕ} (hm : 0 < m) (L : C(I, ℝ))
    (h : (∀ t, 0 ≤ sin (m * L t)) ∨ ∀ t, sin (m * L t) ≤ 0) :
    |m * (L 1 - L 0)| < 2 * π := by
  by_contra hc
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨ε, hε, hL⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * (2 * π) ∈ uIcc 0 (m * (L 1 - L 0)) := by
    rcases le_abs.1 (not_lt.1 hc) with h | h
    · exact ⟨1, .inl rfl, mem_uIcc.2 (.inl ⟨by positivity, by linarith⟩)⟩
    · exact ⟨-1, .inr rfl, mem_uIcc.2 (.inr ⟨by linarith, by linarith [pi_pos]⟩)⟩
  have hval : ∀ u ∈ Icc (0 : ℝ) 2, ∃ t, m * L t = m * L 0 + ε * (u * π) := by
    intro u hu
    let G : C(I, ℝ) := ⟨fun t => m * (L t - L 0), by fun_prop⟩
    have hG : ε * (u * π) ∈ uIcc (G 0) (G 1) := by
      have h0 : G 0 = 0 := by simp [G]
      rw [h0, mem_uIcc]
      have := mul_nonneg hu.1 pi_pos.le
      have := mul_le_mul_of_nonneg_right hu.2 pi_pos.le
      change _ ∧ ε * (u * π) ≤ m * (L 1 - L 0) ∨ m * (L 1 - L 0) ≤ ε * (u * π) ∧ _
      rw [mem_uIcc] at hL
      rcases hε with rfl | rfl <;> rcases hL with ⟨_, _⟩ | ⟨_, _⟩
      · exact .inl ⟨by linarith, by linarith⟩
      · exfalso; linarith [pi_pos]
      · exfalso; linarith [pi_pos]
      · exact .inr ⟨by linarith, by linarith⟩
    obtain ⟨t, ht⟩ := uIcc_subset_range G 0 1 hG
    exact ⟨t, by change m * (L t - L 0) = _ at ht; linarith⟩
  obtain ⟨t₁, e₁⟩ := hval (1 / 2) (by norm_num)
  obtain ⟨t₂, e₂⟩ := hval 1 (by norm_num)
  obtain ⟨t₃, e₃⟩ := hval (3 / 2) (by norm_num)
  have := sin_sq_add_cos_sq (m * L 0)
  rw [show (1 / 2 : ℝ) * π = π / 2 by ring] at e₁
  rw [show (3 / 2 : ℝ) * π = π / 2 + π by ring] at e₃
  have s₁ : sin (m * L t₁) = ε * cos (m * L 0) := by
    rcases hε with rfl | rfl <;> rw [e₁] <;> simp [sin_add, ← sub_eq_add_neg, sin_sub]
  have s₂ : sin (m * L t₂) = -sin (m * L 0) := by
    rcases hε with rfl | rfl <;> rw [e₂] <;> simp [sin_add]
  have s₃ : sin (m * L t₃) = -(ε * cos (m * L 0)) := by
    rcases hε with rfl | rfl <;> rw [e₃] <;> simp [sin_add, cos_add]
  rcases hε with rfl | rfl <;> rcases h with h | h <;>
    nlinarith [h 0, h t₁, h t₂, h t₃]

/-- Two angles from a zero of the height test, one with the test negative and one with it
positive, end apart or stay. -/
theorem eq_of_sin_sign {m : ℕ} (hm : 0 < m) (L L' : C(I, ℝ))
    (h : ∀ t, sin (m * L t) ≤ 0) (h' : ∀ t, 0 ≤ sin (m * L' t)) (h0 : L 0 = L' 0)
    (h1 : L 1 = L' 1) : L 1 = L 0 := by
  by_contra hne
  set y := (L 0 + L 1) / 2 with hy
  have hmem : y ∈ uIcc (L 0) (L 1) := by
    rcases le_total (L 0) (L 1) with hh | hh
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht⟩ := uIcc_subset_range L 0 1 hmem
  obtain ⟨t', ht'⟩ := uIcc_subset_range L' 0 1 (h0 ▸ h1 ▸ hmem)
  have hzero : sin (m * L 0) = 0 := le_antisymm (h 0) (h0 ▸ h' 0)
  have hy0 : sin (m * y) = 0 := le_antisymm (ht ▸ h t) (ht' ▸ h' t')
  set x : ℝ := m * (L 1 - L 0) / 2 with hx
  have hsin : cos (m * L 0) * sin x = 0 := by
    rw [← hy0, show (m : ℝ) * y = m * L 0 + x by rw [hy, hx]; ring, sin_add, hzero, zero_mul,
      zero_add]
  have hlt := abs_lt.1 (abs_sub_lt_of_sin_sign hm L (.inr h))
  have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (sub_ne_zero.2 hne))
    two_ne_zero
  rcases mul_eq_zero.1 hsin with hc | hs
  · have := sin_sq_add_cos_sq (m * L 0)
    simp [hzero, hc] at this
  · exact hx0 ((sin_eq_zero_iff_of_lt_of_lt (by linarith [hlt.1]) (by linarith [hlt.2])).1 hs)

namespace TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

/-- Angles with the same point differ by periods. -/
theorem angleChart_eq_iff {p q : ℝ × ℝ × ℝ} :
    P.angleChart p = P.angleChart q ↔
      (∃ n : ℤ, p.1 = q.1 + n * (2 * π)) ∧ (∃ k : ℤ, p.2.1 = q.2.1 + k * (2 * π)) ∧
        p.2.2 = q.2.2 := by
  rw [angleChart, angleChart, P.isOpenEmbedding_chart.injective.eq_iff]
  simp [Circle.exp_eq_exp, and_assoc]

/-- The angles and height of a path in the chart. -/
theorem exists_lift (γ : C(I, W)) (hγ : ∀ t, γ t ∈ range P.chart) {p : ℝ × ℝ × ℝ}
    (hp : P.angleChart p = γ 0) :
    ∃ L : C(I, ℝ × ℝ × ℝ), L 0 = p ∧ ∀ t, P.angleChart (L t) = γ t := by
  let e := P.isOpenEmbedding_chart.isEmbedding.toHomeomorph
  let c : C(I, (Circle × Circle) × ℝ) :=
    ⟨fun t => e.symm ⟨γ t, hγ t⟩, e.symm.continuous.comp (γ.continuous.subtype_mk hγ)⟩
  have hc : ∀ t, P.chart (c t) = γ t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
  have hc0 : c 0 = ((Circle.exp p.1, Circle.exp p.2.1), p.2.2) :=
    P.isOpenEmbedding_chart.injective (by rw [hc, ← hp, angleChart])
  have cov := Circle.isCoveringMap_exp
  let u : C(I, Circle) := ⟨fun t => (c t).1.1, by fun_prop⟩
  let v : C(I, Circle) := ⟨fun t => (c t).1.2, by fun_prop⟩
  have hu : u 0 = Circle.exp p.1 := congrArg (fun q => q.1.1) hc0
  have hv : v 0 = Circle.exp p.2.1 := congrArg (fun q => q.1.2) hc0
  let A := cov.liftPath u p.1 hu
  let B := cov.liftPath v p.2.1 hv
  refine ⟨⟨fun t => (A t, B t, (c t).2), by fun_prop⟩, ?_, fun t => ?_⟩
  · show (A 0, B 0, (c 0).2) = p
    rw [cov.liftPath_zero _ _ hu, cov.liftPath_zero _ _ hv, hc0]
  · rw [← hc t, angleChart]
    exact congrArg P.chart (Prod.ext (Prod.ext (congrFun (cov.liftPath_lifts u p.1 hu) t)
      (congrFun (cov.liftPath_lifts v p.2.1 hv) t)) rfl)

/-- Two paths with the same ends whose coordinates lie in a contractible set of coordinates that
goes into the set are homotopic there. -/
theorem homotopic_of_lifts {Z : Set W} {S : Set (ℝ × ℝ × ℝ)} [ContractibleSpace S]
    (hS : ∀ p ∈ S, P.angleChart p ∈ Z) {a b : Z} (η ζ : Path a b) (L L' : C(I, ℝ × ℝ × ℝ))
    (hL : ∀ t, P.angleChart (L t) = η t) (hL' : ∀ t, P.angleChart (L' t) = ζ t)
    (hLS : ∀ t, L t ∈ S) (hL'S : ∀ t, L' t ∈ S) (h0 : L 0 = L' 0) (h1 : L 1 = L' 1) :
    η.Homotopic ζ := by
  let p : Path (⟨L 0, hLS 0⟩ : S) ⟨L 1, hLS 1⟩ :=
    ⟨⟨fun t => ⟨L t, hLS t⟩, L.continuous.subtype_mk hLS⟩, rfl, rfl⟩
  let q : Path (⟨L 0, hLS 0⟩ : S) ⟨L 1, hLS 1⟩ :=
    ⟨⟨fun t => ⟨L' t, hL'S t⟩, L'.continuous.subtype_mk hL'S⟩, Subtype.ext h0.symm,
      Subtype.ext h1.symm⟩
  let g : C(S, Z) :=
    ⟨fun x => ⟨P.angleChart x, hS x x.2⟩,
      (P.continuous_angleChart.comp continuous_subtype_val).subtype_mk _⟩
  have ha : a = g ⟨L 0, hLS 0⟩ := Subtype.ext ((congrArg Subtype.val η.source).symm.trans (hL 0).symm)
  have hb : b = g ⟨L 1, hLS 1⟩ := Subtype.ext ((congrArg Subtype.val η.target).symm.trans (hL 1).symm)
  subst ha hb
  have h := (SimplyConnectedSpace.paths_homotopic p q).map g
  have e1 : p.map g.continuous = η := Path.ext (funext fun t => Subtype.ext (hL t))
  have e2 : q.map g.continuous = ζ := Path.ext (funext fun t => Subtype.ext (hL' t))
  rwa [e1, e2] at h

end TubedPosition

end CyclicSurgery
