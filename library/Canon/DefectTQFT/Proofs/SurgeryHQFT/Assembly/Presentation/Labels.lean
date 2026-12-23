/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Rows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation

/-!
# The labels of an open book

Degrees of paths of the manifold of an open book give labels of the slots and of the components:
the degrees of the legs and of the circles of the holes in the first page.  As the binding
collapses, these labels return to themselves along the word, and they are read on the meridian
loops.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.pageStart`: the first page.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.legLabel` and
  `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.holeLabel`: the labels.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.wordRow_labels`: they return along the word.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.deg_slotPath_eq`: they are read on the loops.
-/

open scoped Manifold ContDiff
open Complex (I)
open Set Braid

universe w' w'' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ}

/-! ### Paths in the page -/

theorem mem_page_of_below {p : ℂ} (h₁ : p.re ≤ n - 1 / 2) (h₂ : -1 ≤ p.re) (h₃ : -1 ≤ p.im)
    (h₄ : p.im ≤ -1 / 20) : p ∈ page n :=
  ⟨(norm_add_nine_lt_of_safe h₁ h₂ (abs_le.2 ⟨h₃, by linarith⟩)).le, fun k => le_trans (by
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
    exact le_trans (by linarith) (neg_le_abs p.im)) (Complex.abs_im_le_norm _)⟩

theorem neg_I_mem_page (k : Fin n) : -I ∈ page n := by
  have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  refine mem_page_of_below ?_ ?_ ?_ ?_ <;>
    simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] <;>
    linarith [(k.val.cast_nonneg : (0 : ℝ) ≤ k.val)]

theorem leg_apply (k : Fin n) (t : unitInterval) :
    (leg k t : ℂ) = (1 - (t : ℝ) : ℂ) * -I + (t : ℂ) * (k.val + (-1 / 20 : ℝ) * I) :=
  rfl

theorem leg_mem_page (k : Fin n) (t : unitInterval) : (leg k t : ℂ) ∈ page n := by
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk₀ : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
  rw [leg_apply]
  refine mem_page_of_below ?_ ?_ ?_ ?_ <;>
    simp <;> nlinarith [t.2.1, t.2.2]

theorem slot_add_notMem_pageInterior (k : Fin n) {o : ℂ} (ho : ‖o‖ = 1 / 20) :
    (k.val : ℂ) + o ∉ pageInterior n := fun h => by
  have := h.2 k
  rw [add_sub_cancel_left, ho] at this
  exact lt_irrefl _ this

theorem norm_overSlot_sub (k : Fin n) {y : ℝ} (hy : y ≠ 0) (h : |y| = 1 / 20) :
    ‖(overSlot k y hy : ℂ) - k.val‖ = 1 / 20 := by
  rw [coe_overSlot, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, h]

/-- The outer point below the base point. -/
def rimPt (n : ℕ) : punctured n :=
  ⟨-9 - ((n : ℝ) + 9 : ℝ) * I, mem_punctured_of_im_ne (by simp; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩

/-- The straight path from the base point to the outer circle. -/
def rim (n : ℕ) : Path (basePt n) (rimPt n) :=
  straightBelow _ _ (by simp [basePt]) (by simp [rimPt]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

theorem rim_apply (t : unitInterval) :
    (rim n t : ℂ) = (1 - (t : ℝ) : ℂ) * -I + (t : ℂ) * (rimPt n : ℂ) :=
  rfl

theorem im_rim_le (t : unitInterval) : (rim n t : ℂ).im ≤ -1 := by
  rw [rim_apply]
  simp [rimPt]
  nlinarith [t.2.1, t.2.2, (n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem rim_mem_page (k : Fin n) (t : unitInterval) : (rim n t : ℂ) ∈ page n := by
  refine ⟨?_, fun j => le_trans ?_ (Complex.abs_im_le_norm _)⟩
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos k
    have h₁ : ‖-I + (9 : ℂ)‖ ≤ n + 9 := by
      rw [Complex.norm_def, Real.sqrt_le_iff]
      simp [Complex.normSq_apply]
      constructor <;> nlinarith
    have h₂ : ‖(rimPt n : ℂ) + 9‖ ≤ n + 9 := by
      simp [rimPt, Complex.norm_def, Complex.normSq_apply]
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    rw [rim_apply, show
      (1 - (t : ℝ) : ℂ) * -I + (t : ℂ) * (rimPt n : ℂ) + 9 =
        ((1 - t : ℝ) : ℂ) * (-I + 9) + ((t : ℝ) : ℂ) * ((rimPt n : ℂ) + 9) by
      push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1]
    nlinarith [t.2.1, t.2.2]
  · have := im_rim_le (n := n) t
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
    linarith [neg_le_abs (rim n t : ℂ).im]

theorem rimPt_notMem_pageInterior : (rimPt n : ℂ) ∉ pageInterior n := fun h => by
  refine lt_irrefl _ (lt_of_le_of_lt ?_ h.1)
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp [rimPt]
  exact le_trans (by linarith) (neg_le_abs _)

theorem slotLoopAt_mem_punctured (a : Fin n) {r : ℝ} (hr : 1 / 20 ≤ r) (hr' : r ≤ 1 / 4)
    (s : unitInterval) : slotLoopAt r a s ∈ punctured n :=
  page_subset_punctured (slotLoopAt_mem_page a hr hr' s.2)

/-- The meridian loop of a slot. -/
def slotPath (a : Fin n) (r : ℝ) (hr : 1 / 20 ≤ r) (hr' : r ≤ 1 / 4) :
    Path (basePt n) (basePt n) where
  toFun s := ⟨slotLoopAt r a s, slotLoopAt_mem_punctured a hr hr' s⟩
  continuous_toFun := ((continuous_slotLoopAt a).comp (f := fun s : unitInterval => (r, (s : ℝ)))
    (by fun_prop)).subtype_mk _
  source' := Subtype.ext (slotLoopAt_zero _ _)
  target' := Subtype.ext (slotLoopAt_one _ _)

/-- The degree of a meridian loop does not depend on its radius. -/
theorem deg_slotPath_radius {G : Type w'} [Group G] (ρ : PathDegree (punctured n) G) (a : Fin n) :
    ρ.deg (slotPath a (1 / 4) (by norm_num) le_rfl) =
      ρ.deg (slotPath a (1 / 20) le_rfl (by norm_num)) := by
  set q := slotPath a (1 / 20) le_rfl (by norm_num) with hq
  have hrad : ∀ t : unitInterval, 1 / 20 ≤ 1 / 4 - (t : ℝ) / 5 ∧ 1 / 4 - (t : ℝ) / 5 ≤ 1 / 4 :=
    fun t => ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hsq := ρ.deg_square
    ⟨fun y => ⟨slotLoopAt (1 / 4 - (y.2 : ℝ) / 5) a y.1,
      slotLoopAt_mem_punctured a (hrad y.2).1 (hrad y.2).2 y.1⟩,
      ((continuous_slotLoopAt a).comp (f := fun y : unitInterval × unitInterval =>
        (1 / 4 - (y.2 : ℝ) / 5, (y.1 : ℝ))) (by fun_prop)).subtype_mk _⟩
    (slotPath a (1 / 4) (by norm_num) le_rfl) (Path.refl _) (Path.refl _) q
    (fun t => Subtype.ext (by simp [slotPath]))
    (fun t => Subtype.ext (slotLoopAt_one _ _).symm)
    (fun t => Subtype.ext (slotLoopAt_zero _ _).symm)
    (fun t => Subtype.ext (by simp [hq, slotPath]; norm_num))
  rwa [ρ.deg_refl, mul_one, one_mul] at hsq

/-- The degree of a meridian loop: the leg, the circle, and back. -/
theorem deg_slotPath {G : Type w'} [Group G] (ρ : PathDegree (punctured n) G) (a : Fin n) :
    ρ.deg (slotPath a (1 / 4) (by norm_num) le_rfl) =
      ρ.deg (leg a) * (ρ.deg (arcLeft a) * ρ.deg (arcRight a)) * (ρ.deg (leg a))⁻¹ := by
  set q := slotPath a (1 / 20) le_rfl (by norm_num) with hq
  rw [deg_slotPath_radius, ← hq, ← ρ.deg_subpath_zero_one q]
  let u : Fin 3 → unitInterval := ![⟨1 / 3, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨2 / 3, by norm_num⟩]
  rw [ρ.deg_subpath q 0 (u 0) 1, ρ.deg_subpath q (u 0) (u 2) 1,
    ρ.deg_subpath q (u 0) (u 1) (u 2), ← ρ.deg_symm]
  have hexp : ∀ θ : ℝ, Complex.exp (-((θ : ℝ) * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I :=
    fun θ => by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
  simp only [mul_assoc]
  have hsub : ∀ (t₀ t₁ t : unitInterval) (a₀ a₁ : ℝ), (t₀ : ℝ) = a₀ → (t₁ : ℝ) = a₁ →
      (q.subpath t₀ t₁ t : ℂ) = slotLoopAt (1 / 20) a ((1 - (t : ℝ)) * a₀ + (t : ℝ) * a₁) := by
    rintro _ _ _ _ _ rfl rfl
    rfl
  congr 1
  · refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext ?_
    rw [hsub _ _ t 0 (1 / 3) rfl rfl, leg_apply, slotLoopAt, if_pos (by linarith [t.2.2])]
    push_cast
    ring
  congr 1
  · refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext ?_
    rw [hsub _ _ t (1 / 3) (1 / 2) rfl rfl]
    show _ = (a.val : ℂ) + arcOffset t
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h, slotLoopAt, if_pos (by norm_num)]
      simp [arcOffset]
      ring
    rw [slotLoopAt, if_neg (by linarith), if_pos (by linarith [t.2.2]),
      show 2 * Real.pi * (3 * ((1 - (t : ℝ)) * (1 / 3) + t * (1 / 2)) - 1) = Real.pi * t by ring,
      hexp, arcOffset]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  congr 1
  · refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext ?_
    rw [hsub _ _ t (1 / 2) (2 / 3) rfl rfl]
    show _ = (a.val : ℂ) + arcOffset ((t : ℝ) + 1)
    rw [slotLoopAt, if_neg (by linarith [t.2.1]), if_pos (by linarith [t.2.2]),
      show 2 * Real.pi * (3 * ((1 - (t : ℝ)) * (1 / 2) + t * (2 / 3)) - 1) =
        Real.pi * (t + 1) by ring, hexp, arcOffset]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  · refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext ?_
    rw [hsub _ _ t (2 / 3) 1 rfl rfl]
    show _ = (leg a (unitInterval.symm t) : ℂ)
    rw [leg_apply, unitInterval.coe_symm_eq, slotLoopAt]
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h, if_neg (by norm_num), if_pos (by norm_num),
        show 2 * Real.pi * (3 * ((1 - (0 : ℝ)) * (2 / 3) + 0 * 1) - 1) = 2 * Real.pi by ring, hexp,
        Real.cos_two_pi, Real.sin_two_pi]
      push_cast
      ring
    rw [if_neg (by linarith), if_neg (by linarith)]
    push_cast
    ring

/-! ### The open book -/

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G₀ : Type w''} [Group G₀]
  {φ : FundamentalGroup.Concat X x ≃* G₀} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G₀} {d₀ : ReshetikhinTuraev.Component w → G₀}
  {o : Manifold.Orientation J M} {g₀ : C(M, X)} (P : Presentation φ w t₀ d₀ o g₀)

/-- The first page, continued to the plane without the slots. -/
def pageStart : C(punctured n, M) :=
  P.quot.comp ⟨fun p => (toPage n p, ⟨0, le_rfl, zero_le_one⟩), by fun_prop⟩

theorem pageStart_of_mem {p : punctured n} (hp : (p : ℂ) ∈ page n) :
    P.pageStart p = P.quot (⟨p, hp⟩, ⟨0, le_rfl, zero_le_one⟩) :=
  congrArg (fun z => P.quot (z, ⟨0, le_rfl, zero_le_one⟩))
    (Subtype.ext (toPage_of_mem hp) : toPage n p = ⟨p, hp⟩)

theorem pageStart_monodromyMap {p : punctured n} (hp : (p : ℂ) ∈ page n) :
    P.pageStart (monodromyMap w p) = P.quot (⟨p, hp⟩, ⟨1, zero_le_one, le_rfl⟩) := by
  rw [P.pageStart_of_mem (monodromy_mem_page_iff.2 hp : (monodromyMap w p : ℂ) ∈ page n)]
  exact ((P.quot_eq_iff _ _).2 (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl, rfl⟩))).symm

/-- The interval over a point of the page. -/
def column (z : page n) :
    Path (P.quot (z, ⟨0, le_rfl, zero_le_one⟩)) (P.quot (z, ⟨1, zero_le_one, le_rfl⟩)) where
  toFun t := P.quot (z, t)
  source' := rfl
  target' := rfl

variable {G : Type w'} [Group G] (ρ : PathDegree M G)

theorem deg_column_of_notMem {z : page n} (h : (z : ℂ) ∉ pageInterior n) :
    ρ.deg (P.column z) = 1 :=
  ρ.deg_eq_one_of_const _ fun _ =>
    (P.quot_eq_iff _ _).2 (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, h⟩))

/-- A path in the page and its image under the monodromy differ by the intervals of its ends. -/
theorem mul_deg_comap_monodromyMap {a b : punctured n} (p : Path a b)
    (hp : ∀ s, (p s : ℂ) ∈ page n) :
    ρ.deg (P.column ⟨a, by simpa using hp 0⟩) *
        ((ρ.comap P.pageStart).comap (monodromyMap w)).deg p =
      (ρ.comap P.pageStart).deg p * ρ.deg (P.column ⟨b, by simpa using hp 1⟩) := by
  let K : C(unitInterval × unitInterval, M) :=
    P.quot.comp ⟨fun y => (⟨p y.1, hp y.1⟩, y.2), by fun_prop⟩
  have ha : (a : ℂ) ∈ page n := by simpa using hp 0
  have hb : (b : ℂ) ∈ page n := by simpa using hp 1
  have key := ρ.deg_square K
    ((p.map P.pageStart.continuous).cast (P.pageStart_of_mem ha).symm
      (P.pageStart_of_mem hb).symm)
    (P.column ⟨b, hb⟩) (P.column ⟨a, ha⟩)
    (((p.map (monodromyMap w).continuous).map P.pageStart.continuous).cast
      (P.pageStart_monodromyMap ha).symm (P.pageStart_monodromyMap hb).symm)
    (fun t => P.pageStart_of_mem (hp t))
    (fun t => congrArg (fun z => P.quot (z, t)) (Subtype.ext (by simp)))
    (fun t => congrArg (fun z => P.quot (z, t)) (Subtype.ext (by simp)))
    (fun t => P.pageStart_monodromyMap (hp t))
  have hc : ∀ {u v u' v' : M} (q : Path u v) (hu : u' = u) (hv : v' = v),
      ρ.deg (q.cast hu hv) = ρ.deg q := fun q _ _ => ρ.deg_eq_of_apply_eq _ _ fun _ => rfl
  rw [hc, hc] at key
  exact key.symm

theorem deg_column_neg_I (k : Fin n) : ρ.deg (P.column ⟨-I, neg_I_mem_page k⟩) = 1 := by
  have h := P.mul_deg_comap_monodromyMap ρ (rim n) (rim_mem_page k)
  rw [P.deg_column_of_notMem ρ (z := ⟨rimPt n, _⟩) rimPt_notMem_pageInterior, mul_one] at h
  have e : ((ρ.comap P.pageStart).comap (monodromyMap w)).deg (rim n) =
      (ρ.comap P.pageStart).deg (rim n) := by
    refine (ρ.comap P.pageStart).deg_eq_of_apply_eq _ _ fun t => Subtype.ext ?_
    show turn w w.length (rim n t : ℂ) = _
    exact turn_of_notMem_box w _ fun hb => by
      linarith [(abs_lt.1 hb.2.2).1, im_rim_le (n := n) t]
  rw [e, mul_eq_right] at h
  exact h

theorem deg_column_overSlot (k : Fin n) {y : ℝ} (hy : y ≠ 0) (h : |y| = 1 / 20)
    (hp : (overSlot k y hy : ℂ) ∈ page n) :
    ρ.deg (P.column ⟨overSlot k y hy, hp⟩) = 1 :=
  P.deg_column_of_notMem ρ fun h' => by
    have := h'.2 k
    rw [norm_overSlot_sub k hy h] at this
    exact lt_irrefl _ this

/-- The monodromy keeps the degrees of the legs. -/
theorem deg_leg_monodromy (k : Fin n) :
    ((ρ.comap P.pageStart).comap (monodromyMap w)).deg (leg k) =
      (ρ.comap P.pageStart).deg (leg k) := by
  have h := P.mul_deg_comap_monodromyMap ρ (leg k) (leg_mem_page k)
  rw [P.deg_column_overSlot ρ k (y := -1 / 20) (by norm_num) (by norm_num), mul_one] at h
  rwa [show (⟨(basePt n : ℂ), _⟩ : page n) = ⟨-I, neg_I_mem_page k⟩ from rfl,
    P.deg_column_neg_I ρ k, one_mul] at h

theorem deg_arcLeft_monodromy (k : Fin n) :
    ((ρ.comap P.pageStart).comap (monodromyMap w)).deg (arcLeft k) =
      (ρ.comap P.pageStart).deg (arcLeft k) := by
  have h := P.mul_deg_comap_monodromyMap ρ (arcLeft k)
    fun t => slot_add_mem_page k (norm_arcOffset t).ge (by rw [norm_arcOffset]; norm_num)
  rwa [P.deg_column_overSlot ρ k (y := -1 / 20) (by norm_num) (by norm_num),
    P.deg_column_overSlot ρ k (y := 1 / 20) (by norm_num) (by norm_num), one_mul, mul_one] at h

theorem deg_arcRight_monodromy (k : Fin n) :
    ((ρ.comap P.pageStart).comap (monodromyMap w)).deg (arcRight k) =
      (ρ.comap P.pageStart).deg (arcRight k) := by
  have h := P.mul_deg_comap_monodromyMap ρ (arcRight k)
    fun t => slot_add_mem_page k (norm_arcOffset _).ge (by rw [norm_arcOffset]; norm_num)
  rwa [P.deg_column_overSlot ρ k (y := -1 / 20) (by norm_num) (by norm_num),
    P.deg_column_overSlot ρ k (y := 1 / 20) (by norm_num) (by norm_num), one_mul, mul_one] at h

/-- The label of a slot: the degree of its leg. -/
def legLabel (a : Fin n) : G :=
  (ρ.comap P.pageStart).deg (leg a)

/-- The degree of the circle of a hole. -/
def circleDeg (a : Fin n) : G :=
  (ρ.comap P.pageStart).deg (arcLeft a) * (ρ.comap P.pageStart).deg (arcRight a)

theorem circleDeg_strandPerm (a : Fin n) :
    P.circleDeg ρ (strandPerm w a) = P.circleDeg ρ a := by
  rw [circleDeg, circleDeg, ← deg_arcLeft_comap, ← deg_arcRight_comap, P.deg_arcLeft_monodromy,
    P.deg_arcRight_monodromy]

/-- The label of a component: the degree of the circles of its holes. -/
def holeLabel : ReshetikhinTuraev.Component w → G :=
  Quotient.lift (P.circleDeg ρ) fun a b h => by
    obtain ⟨i, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, P.circleDeg_strandPerm, ← ih]

theorem holeLabel_mk (a : Fin n) :
    P.holeLabel ρ (ReshetikhinTuraev.Component.mk w a) = P.circleDeg ρ a :=
  rfl

/-- **The labels of an open book return to themselves along the word.** -/
theorem wordRow_labels :
    wordRow (P.holeLabel ρ) w (slotRow w (P.legLabel ρ)) = slotRow w (P.legLabel ρ) := by
  refine (wordRow_legRow (ρ.comap P.pageStart) (P.holeLabel ρ)
    (ReshetikhinTuraev.Component.mk w) w fun k => rfl).trans ?_
  refine congrArg List.ofFn (funext fun k => Prod.ext (P.deg_leg_monodromy ρ k) ?_)
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- **The labels of an open book are read on the meridian loops.** -/
theorem deg_slotPath_eq (a : Fin n) :
    (ρ.comap P.pageStart).deg (slotPath a (1 / 4) (by norm_num) le_rfl) =
      strandDegree (P.holeLabel ρ) (P.legLabel ρ a, ReshetikhinTuraev.Component.mk w a) :=
  deg_slotPath _ a

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
