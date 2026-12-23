/-
Positive fans over triangulated surfaces and how often their cones cover.
-/
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.OrientedSphere
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Cones over positively realised triangles

Vectors at the vertices of an oriented closed surface are a positive fan when each positive
triangle spans space positively.  Off the rays through the vertices the cones cover every point
equally often, as across each common side the two cones lie on opposite sides.  If one point is
covered once, every point is covered and the coordinates are unique.

## Main definitions

* `Canon.TriangleSurface.tripleProduct`: the determinant of three vectors of space.
* `Canon.TriangleSurface.IsPositiveFan`: positive fans.
* `Canon.TriangleSurface.coneCoord`: the coordinates with respect to one triangle.
* `Canon.TriangleSurface.coverWeight`: twice a cone inside, once on a side.

## Main results

* `Canon.TriangleSurface.IsPositiveFan.exists_nonneg_combination`: the cones cover.
* `Canon.TriangleSurface.IsPositiveFan.combination_unique`: the coordinates are unique.
-/

noncomputable section

open Finset Filter
open scoped Matrix Topology

namespace Canon.TriangleSurface

/-- The determinant of three vectors of space. -/
def tripleProduct (x y z : Fin 3 → ℝ) : ℝ := x ⬝ᵥ y ⨯₃ z

theorem tripleProduct_eq (x y z : Fin 3 → ℝ) : tripleProduct x y z =
    x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) +
      x 2 * (y 0 * z 1 - y 1 * z 0) := by
  simp [tripleProduct, crossProduct, dotProduct, Fin.sum_univ_three]

theorem tripleProduct_rotate (x y z : Fin 3 → ℝ) :
    tripleProduct y z x = tripleProduct x y z := by
  simp only [tripleProduct_eq]; ring

theorem tripleProduct_swap (x y z : Fin 3 → ℝ) :
    tripleProduct y x z = -tripleProduct x y z := by
  simp only [tripleProduct_eq]; ring

theorem tripleProduct_self (x z : Fin 3 → ℝ) : tripleProduct x x z = 0 := by
  simp only [tripleProduct_eq]; ring

theorem tripleProduct_combination (r s t : ℝ) (x y z a b : Fin 3 → ℝ) :
    tripleProduct (r • x + s • y + t • z) a b =
      r * tripleProduct x a b + s * tripleProduct y a b + t * tripleProduct z a b := by
  simp only [tripleProduct_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- A vector in the coordinates of three others. -/
theorem tripleProduct_expansion (x y z w : Fin 3 → ℝ) :
    tripleProduct x y z • w = tripleProduct w y z • x + tripleProduct w z x • y +
      tripleProduct w x y • z := by
  funext i
  simp only [tripleProduct_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring

theorem continuous_tripleProduct {X : Type*} [TopologicalSpace X] {f g k : X → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun p => tripleProduct (f p) (g p) (k p) := by
  simp only [tripleProduct_eq]; fun_prop

/-- Two vectors do not span space. -/
theorem span_pair_ne_top (x y : Fin 3 → ℝ) : Submodule.span ℝ ({x, y} : Set (Fin 3 → ℝ)) ≠ ⊤ := by
  intro htop
  have h := finrank_range_le_card (R := ℝ) ![x, y]
  rw [Set.finrank, Matrix.range_cons_cons_empty, htop, finrank_top, Module.finrank_fin_fun,
    Fintype.card_fin] at h
  omega

variable {α : Type*} [DecidableEq α]

/-- Positive triangles span space positively. -/
def IsPositiveFan (T : Finset (Finset α)) (pos : α → α → α → Prop) (P : α → Fin 3 → ℝ) : Prop :=
  ∀ a b c, ({a, b, c} : Finset α) ∈ T → pos a b c → 0 < tripleProduct (P a) (P b) (P c)

open scoped Classical in
/-- The coefficients of `y` over the vectors at the vertices of `t`, if it has any. -/
def coneCoord (P : α → Fin 3 → ℝ) (t : Finset α) (y : Fin 3 → ℝ) : α → ℝ :=
  if h : ∃ w : α → ℝ, (∀ u, u ∉ t → w u = 0) ∧ ∑ u ∈ t, w u • P u = y then h.choose else 0

open scoped Classical in
/-- Two for an interior point of the cone over `t`, one for a point on its sides. -/
def coverWeight (P : α → Fin 3 → ℝ) (t : Finset α) (y : Fin 3 → ℝ) : ℕ :=
  (if ∀ u ∈ t, 0 ≤ coneCoord P t y u then 1 else 0) +
    if ∀ u ∈ t, 0 < coneCoord P t y u then 1 else 0

/-- A point off the origin and off the rays through the vertices. -/
def IsOffRays (T : Finset (Finset α)) (P : α → Fin 3 → ℝ) (y : Fin 3 → ℝ) : Prop :=
  y ≠ 0 ∧ ∀ a ∈ vertices T, ∀ r : ℝ, 0 ≤ r → y ≠ r • P a

omit [DecidableEq α] in
theorem coverWeight_le_two (P : α → Fin 3 → ℝ) (t : Finset α) (y : Fin 3 → ℝ) :
    coverWeight P t y ≤ 2 := by
  unfold coverWeight
  split_ifs <;> simp

omit [DecidableEq α] in
theorem coverWeight_eq_two {P : α → Fin 3 → ℝ} {t : Finset α} {y : Fin 3 → ℝ} :
    coverWeight P t y = 2 ↔ ∀ u ∈ t, 0 < coneCoord P t y u := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    rw [coverWeight, if_neg hn] at h
    split_ifs at h <;> omega
  · rw [coverWeight, if_pos h, if_pos fun u hu => (h u hu).le]

omit [DecidableEq α] in
theorem coverWeight_ne_zero {P : α → Fin 3 → ℝ} {t : Finset α} {y : Fin 3 → ℝ} :
    coverWeight P t y ≠ 0 ↔ ∀ u ∈ t, 0 ≤ coneCoord P t y u := by
  refine ⟨fun h => ?_, fun h => by rw [coverWeight, if_pos h]; omega⟩
  by_contra hn
  exact h (by rw [coverWeight, if_neg hn, if_neg fun h' => hn fun u hu => (h' u hu).le])

/-- Points off the rays are dense. -/
theorem exists_isOffRays_mem (T : Finset (Finset α)) (P : α → Fin 3 → ℝ) {U : Set (Fin 3 → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ y ∈ U, IsOffRays T P y := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨d, hd⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun o : Option (vertices T) => Submodule.span ℝ {y, o.elim 0 fun a => P a})
    fun o => span_pair_ne_top _ _
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, y + s • d ∈ U :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) y (by simp)
      |>.mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds hy)
  obtain ⟨s, hsU, hs⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have hs0 : s ≠ 0 := (Set.mem_Ioi.1 hs).ne'
  have key : ∀ (o : Option (vertices T)) (r : ℝ), y + s • d ≠ r • o.elim 0 fun a => P a := by
    intro o r he
    refine hd o (Submodule.mem_span_pair.2 ⟨-s⁻¹, s⁻¹ * r, ?_⟩)
    rw [mul_smul, ← he, smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul, neg_smul]
    abel
  exact ⟨_, hsU, by simpa using key none 0, fun a ha r _ => key (some ⟨a, ha⟩) r⟩

namespace IsPositiveFan

variable {T : Finset (Finset α)} {pos : α → α → α → Prop} {P : α → Fin 3 → ℝ}
  (hT : IsOrientedSphere T pos) (hP : IsPositiveFan T pos P)
include hT hP

omit hP in
/-- A triangle has a positive listing from each of its vertices. -/
theorem exists_listing {t : Finset α} (ht : t ∈ T) {a : α} (ha : a ∈ t) :
    ∃ b c, t = {a, b, c} ∧ pos a b c := by
  obtain ⟨b, c, hbc, he⟩ := card_eq_two.1
    (show (t.erase a).card = 2 by rw [card_erase_of_mem ha, hT.card_eq t ht])
  have ht' : t = {a, b, c} := by rw [← insert_erase ha, he]
  by_cases hp : pos a b c
  · exact ⟨b, c, ht', hp⟩
  have e1 : ({c, a, b} : Finset α) = {a, b, c} := by
    rw [Finset.insert_comm, Finset.pair_comm]
  have e2 : ({b, a, c} : Finset α) = {a, b, c} := Finset.insert_comm _ _ _
  exact ⟨c, b, by rw [ht', Finset.pair_comm],
    hT.coherent.rotate b a c (e2 ▸ ht' ▸ ht) ((hT.coherent.swap a b c (ht' ▸ ht)).2 hp)⟩

/-- The coordinates represent. -/
theorem coneCoord_spec {t : Finset α} (ht : t ∈ T) (y : Fin 3 → ℝ) :
    (∀ u, u ∉ t → coneCoord P t y u = 0) ∧ ∑ u ∈ t, coneCoord P t y u • P u = y := by
  have hex : ∃ w : α → ℝ, (∀ u, u ∉ t → w u = 0) ∧ ∑ u ∈ t, w u • P u = y := by
    obtain ⟨a, ha⟩ : t.Nonempty := card_pos.1 (by rw [hT.card_eq t ht]; norm_num)
    obtain ⟨b, c, rfl, hp⟩ := exists_listing hT ht ha
    obtain ⟨hab, hbc, hac⟩ := hT.ne ht
    have hD := (hP a b c ht hp).ne'
    set D := tripleProduct (P a) (P b) (P c)
    refine ⟨fun u => if u = a then tripleProduct y (P b) (P c) / D
      else if u = b then tripleProduct y (P c) (P a) / D
      else if u = c then tripleProduct y (P a) (P b) / D else 0, fun u hu => ?_, ?_⟩
    · simp only [mem_insert, mem_singleton, not_or] at hu
      simp [hu.1, hu.2.1, hu.2.2]
    · rw [sum_insert (by simp [hab, hac]), sum_pair hbc]
      simp only [if_true, hab.symm, hac.symm, hbc.symm, if_false]
      rw [← smul_right_injective (Fin 3 → ℝ) hD |>.eq_iff, smul_add, smul_add, smul_smul,
        smul_smul, smul_smul, mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD,
        ← add_assoc]
      exact (tripleProduct_expansion _ _ _ _).symm
  rw [coneCoord, dif_pos hex]
  exact hex.choose_spec

/-- The formula for a coordinate. -/
theorem eq_div_of_combination {a b c : α} (ht : ({a, b, c} : Finset α) ∈ T) (hp : pos a b c)
    (w : α → ℝ) :
    w a = tripleProduct (∑ u ∈ ({a, b, c} : Finset α), w u • P u) (P b) (P c) /
      tripleProduct (P a) (P b) (P c) := by
  obtain ⟨hab, hbc, hac⟩ := hT.ne ht
  rw [eq_div_iff (hP a b c ht hp).ne', sum_insert (by simp [hab, hac]), sum_pair hbc, ← add_assoc,
    tripleProduct_combination, tripleProduct_self, ← tripleProduct_rotate (P c) (P b) (P c),
    ← tripleProduct_rotate (P b) (P c) (P c), tripleProduct_self, mul_zero, mul_zero, add_zero,
    add_zero]

/-- The coefficients over a triangle are unique. -/
theorem eq_coneCoord {t : Finset α} (ht : t ∈ T) {w : α → ℝ} (hw : ∀ u, u ∉ t → w u = 0)
    {y : Fin 3 → ℝ} (hy : ∑ u ∈ t, w u • P u = y) : w = coneCoord P t y := by
  obtain ⟨h1, h2⟩ := coneCoord_spec hT hP ht y
  funext a
  by_cases ha : a ∈ t
  swap
  · rw [hw a ha, h1 a ha]
  obtain ⟨b, c, rfl, hp⟩ := exists_listing hT ht ha
  rw [eq_div_of_combination hT hP ht hp w, hy, eq_div_of_combination hT hP ht hp (coneCoord P _ y),
    h2]

/-- A coordinate as a ratio of determinants. -/
theorem coneCoord_eq {a b c : α} (ht : ({a, b, c} : Finset α) ∈ T) (hp : pos a b c)
    (y : Fin 3 → ℝ) : coneCoord P {a, b, c} y a =
      tripleProduct y (P b) (P c) / tripleProduct (P a) (P b) (P c) := by
  rw [eq_div_of_combination hT hP ht hp (coneCoord P _ y), (coneCoord_spec hT hP ht y).2]

theorem continuous_coneCoord {t : Finset α} (ht : t ∈ T) (a : α) :
    Continuous fun y => coneCoord P t y a := by
  by_cases ha : a ∈ t
  · obtain ⟨b, c, rfl, hp⟩ := exists_listing hT ht ha
    simp only [coneCoord_eq hT hP ht hp]
    exact (continuous_tripleProduct continuous_id continuous_const continuous_const).div_const _
  · simp only [(coneCoord_spec hT hP ht _).1 a ha]
    exact continuous_const

theorem coneCoord_add_smul {t : Finset α} (ht : t ∈ T) (r s : ℝ) (x y : Fin 3 → ℝ) (a : α) :
    coneCoord P t (r • x + s • y) a = r * coneCoord P t x a + s * coneCoord P t y a := by
  have h := eq_coneCoord hT hP ht
    (w := fun u => r * coneCoord P t x u + s * coneCoord P t y u)
    (fun u hu => by rw [(coneCoord_spec hT hP ht x).1 u hu, (coneCoord_spec hT hP ht y).1 u hu,
      mul_zero, mul_zero, add_zero]) (y := r • x + s • y) (by
      simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum]
      rw [(coneCoord_spec hT hP ht x).2, (coneCoord_spec hT hP ht y).2])
  exact (congrFun h a).symm

/-- On one side, off the rays, the coordinates at the other two vertices are positive and the
triangle beyond has the same. -/
theorem exists_side {t : Finset α} (ht : t ∈ T) {y : Fin 3 → ℝ} (hy : IsOffRays T P y)
    (hw : coverWeight P t y = 1) :
    ∃ a b c t', t = {a, b, c} ∧ t' ∈ T ∧ t' ≠ t ∧ ({a, b} : Finset α) ⊆ t' ∧
      coneCoord P t y c = 0 ∧ coneCoord P t' y = coneCoord P t y ∧
      coverWeight P t' y = 1 ∧ t.filter (0 < coneCoord P t y ·) = {a, b} ∧
      t'.filter (0 < coneCoord P t' y ·) = {a, b} ∧
      ∀ᶠ z in 𝓝 y, coverWeight P t z + coverWeight P t' z = 2 := by
  classical
  have hnn : ∀ u ∈ t, 0 ≤ coneCoord P t y u :=
    coverWeight_ne_zero.1 (by rw [hw]; exact one_ne_zero)
  have hne2 : ¬ ∀ u ∈ t, 0 < coneCoord P t y u := fun hh => by
    rw [← coverWeight_eq_two] at hh; omega
  push Not at hne2
  obtain ⟨c, hct, hc⟩ := hne2
  have hc0 : coneCoord P t y c = 0 := le_antisymm hc (hnn c hct)
  obtain ⟨a, b, rfl, hp⟩ := exists_listing hT ht hct
  have eperm : ({c, a, b} : Finset α) = {a, b, c} := by
    rw [Finset.insert_comm, Finset.pair_comm]
  rw [eperm] at ht hc0 hnn hw ⊢
  have hp : pos a b c := hT.coherent.rotate c a b (by rw [eperm]; exact ht) hp
  obtain ⟨hab, hbc, hac⟩ := hT.ne ht
  obtain ⟨hsupp, hrep⟩ := coneCoord_spec hT hP ht y
  have hrep' := hrep
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc, hc0, zero_smul, add_zero] at hrep'
  have hapos : 0 < coneCoord P {a, b, c} y a := (hnn a (by simp)).lt_of_ne fun h0 =>
    hy.2 b (mem_vertices.2 ⟨_, ht, by simp⟩) _ (hnn b (by simp))
      (by rw [← h0, zero_smul, zero_add] at hrep'; exact hrep'.symm)
  have hbpos : 0 < coneCoord P {a, b, c} y b := (hnn b (by simp)).lt_of_ne fun h0 =>
    hy.2 a (mem_vertices.2 ⟨_, ht, by simp⟩) _ (hnn a (by simp))
      (by rw [← h0, zero_smul, add_zero] at hrep'; exact hrep'.symm)
  obtain ⟨t', ht', htne, hsub⟩ := hT.exists_other (card_pair hab) ht
    (show ({a, b} : Finset α) ⊆ {a, b, c} by simp [insert_subset_iff])
  obtain ⟨d, hd, rfl⟩ := exists_eq_insert hsub (by rw [hT.card_eq _ ht', card_pair hab])
  have hins : insert d ({a, b} : Finset α) = {a, b, d} := by
    rw [Finset.insert_comm, Finset.pair_comm]
  rw [hins] at ht' htne hsub
  obtain ⟨-, hbd, had⟩ := hT.ne ht'
  have hcd : c ≠ d := fun e => htne (by rw [e])
  have hsame : coneCoord P {a, b, c} y = coneCoord P {a, b, d} y := by
    refine eq_coneCoord hT hP ht' (fun u hu => ?_) ?_
    · simp only [mem_insert, mem_singleton, not_or] at hu
      rcases eq_or_ne u c with rfl | huc
      · exact hc0
      · exact hsupp u (by simp [hu.1, hu.2.1, huc])
    · rw [sum_insert (by simp [hab, had]), sum_pair hbd,
        hsupp d (by simp [had.symm, hbd.symm, hcd.symm]), zero_smul, add_zero]
      exact hrep'
  have hfil : ∀ e, coneCoord P {a, b, c} y e = 0 → e ≠ a → e ≠ b →
      ({a, b, e} : Finset α).filter (0 < coneCoord P {a, b, c} y ·) = {a, b} := by
    intro e he hea heb
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h | h, hx⟩
      exacts [.inl h, .inr h, absurd (h ▸ he) hx.ne']
    · rintro (h | h)
      exacts [⟨.inl h, h ▸ hapos⟩, ⟨.inr (.inl h), h ▸ hbpos⟩]
  have hd0 : coneCoord P {a, b, c} y d = 0 := hsupp d (by simp [had.symm, hbd.symm, hcd.symm])
  refine ⟨a, b, c, _, rfl, ht', htne, hsub, hc0, hsame.symm, ?_, hfil c hc0 hac.symm hbc.symm,
    by rw [← hsame]; exact hfil d hd0 had.symm hbd.symm, ?_⟩
  · have h1 : ∀ u ∈ ({a, b, d} : Finset α), 0 ≤ coneCoord P {a, b, d} y u := by
      rw [← hsame]; simp [hapos.le, hbpos.le, hd0]
    have h2 : ¬ ∀ u ∈ ({a, b, d} : Finset α), 0 < coneCoord P {a, b, d} y u := fun hh =>
      (hh d (by simp)).ne' (by rw [← hsame]; exact hd0)
    have := coverWeight_ne_zero.2 h1
    have := mt coverWeight_eq_two.1 h2
    have := coverWeight_le_two P ({a, b, d} : Finset α) y
    omega
  -- nearby the two cones share the sides of their common plane
  have ecab : ({c, a, b} : Finset α) = {a, b, c} := eperm
  have edba : ({d, b, a} : Finset α) = {a, b, d} := by
    rw [Finset.insert_comm, Finset.pair_comm d a, Finset.insert_comm]
  have hpd : pos d b a := by
    have h1 : pos b a d := (hT.coherent.swap a b d ht').2
      ((hT.coherent.opposite a b c d ht ht' hcd).1 hp)
    have e1 : ({b, a, d} : Finset α) = {a, b, d} := Finset.insert_comm _ _ _
    have e2 : ({a, d, b} : Finset α) = {a, b, d} := by rw [Finset.pair_comm]
    exact hT.coherent.rotate a d b (by rw [e2]; exact ht')
      (hT.coherent.rotate b a d (by rw [e1]; exact ht') h1)
  have hpc : pos c a b := by
    have e2 : ({b, c, a} : Finset α) = {a, b, c} := by
      rw [Finset.pair_comm, Finset.insert_comm]
    exact hT.coherent.rotate b c a (by rw [e2]; exact ht) (hT.coherent.rotate a b c ht hp)
  have ht₁ : ({c, a, b} : Finset α) ∈ T := by rw [ecab]; exact ht
  have ht₂ : ({d, b, a} : Finset α) ∈ T := by rw [edba]; exact ht'
  have hcf : ∀ z, coneCoord P {a, b, c} z c =
      tripleProduct z (P a) (P b) / tripleProduct (P c) (P a) (P b) := fun z => by
    rw [← ecab]; exact coneCoord_eq hT hP ht₁ hpc z
  have hdf : ∀ z, coneCoord P {a, b, d} z d =
      tripleProduct z (P b) (P a) / tripleProduct (P d) (P b) (P a) := fun z => by
    rw [← edba]; exact coneCoord_eq hT hP ht₂ hpd z
  have hVc := hP c a b ht₁ hpc
  have hVd := hP d b a ht₂ hpd
  have hpos : ∀ {t : Finset α}, t ∈ T → ∀ u, 0 < coneCoord P t y u →
      ∀ᶠ z in 𝓝 y, 0 < coneCoord P t z u := fun ht u hu =>
    ((continuous_coneCoord hT hP ht u).tendsto y).eventually (eventually_gt_nhds hu)
  filter_upwards [hpos ht a hapos, hpos ht b hbpos, hpos ht' a (by rw [← hsame]; exact hapos),
    hpos ht' b (by rw [← hsame]; exact hbpos)] with z h1 h2 h3 h4
  have hneg : tripleProduct z (P b) (P a) = -tripleProduct z (P a) (P b) := by
    simp only [tripleProduct_eq]; ring
  rcases lt_trichotomy (tripleProduct z (P a) (P b)) 0 with hs | hs | hs
  · have hc' : coneCoord P {a, b, c} z c < 0 := by
      rw [hcf z]; exact div_neg_of_neg_of_pos hs hVc
    have hd' : 0 < coneCoord P {a, b, d} z d :=
      by rw [hdf z]; exact div_pos (by rw [hneg]; exact neg_pos.2 hs) hVd
    simp [coverWeight, hc'.not_ge, hc'.not_gt, hd', hd'.le, h3, h4, h3.le, h4.le]
  · have hc' : coneCoord P {a, b, c} z c = 0 := by rw [hcf z, hs, zero_div]
    have hd' : coneCoord P {a, b, d} z d = 0 := by rw [hdf z, hneg, hs, neg_zero, zero_div]
    simp [coverWeight, hc', hd', h1, h2, h3, h4, h1.le, h2.le, h3.le, h4.le]
  · have hc' : 0 < coneCoord P {a, b, c} z c := by
      rw [hcf z]; exact div_pos hs hVc
    have hd' : coneCoord P {a, b, d} z d < 0 :=
      by rw [hdf z]; exact div_neg_of_neg_of_pos (by rw [hneg]; exact neg_neg_iff_pos.2 hs) hVd
    simp [coverWeight, hd'.not_ge, hd'.not_gt, hc', hc'.le, h1, h2, h1.le, h2.le]

/-- Off the rays the cover by triangles that include their neighbours at a point is constant
near the point. -/
theorem eventually_cover_eq {S : Finset (Finset α)} (hS : S ⊆ T) {y : Fin 3 → ℝ}
    (hy : IsOffRays T P y)
    (hclosed : ∀ t ∈ S, ∀ c ∈ t, coneCoord P t y c = 0 → ∀ t' ∈ T, t.erase c ⊆ t' → t' ∈ S) :
    ∀ᶠ z in 𝓝 y, ∑ t ∈ S, coverWeight P t z = ∑ t ∈ S, coverWeight P t y := by
  classical
  set S₁ := S.filter fun t => coverWeight P t y = 1
  let key := fun t : Finset α => t.filter (0 < coneCoord P t y ·)
  have hother : ∀ t ∈ S \ S₁, ∀ᶠ z in 𝓝 y, coverWeight P t z = coverWeight P t y := by
    intro t ht
    obtain ⟨htS, htn⟩ := mem_sdiff.1 ht
    have h1 : coverWeight P t y ≠ 1 := fun h => htn (mem_filter.2 ⟨htS, h⟩)
    have hle := coverWeight_le_two P t y
    by_cases h0 : coverWeight P t y = 0
    · rw [h0]
      have : ¬ ∀ u ∈ t, 0 ≤ coneCoord P t y u := fun hh => coverWeight_ne_zero.2 hh h0
      push Not at this
      obtain ⟨u, hu, hneg⟩ := this
      filter_upwards [((continuous_coneCoord hT hP (hS htS) u).tendsto y).eventually
        (eventually_lt_nhds hneg)] with z hz
      by_contra hne
      exact hz.not_ge (coverWeight_ne_zero.1 hne u hu)
    · have h2 : coverWeight P t y = 2 := by omega
      rw [h2]
      filter_upwards [(eventually_all_finset t).2 fun u hu =>
        ((continuous_coneCoord hT hP (hS htS) u).tendsto y).eventually
          (eventually_gt_nhds (coverWeight_eq_two.1 h2 u hu))] with z hz
      exact coverWeight_eq_two.2 hz
  have hfibre : ∀ e ∈ S₁.image key, ∀ᶠ z in 𝓝 y, ∑ t ∈ S₁ with key t = e, coverWeight P t z = 2 := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    obtain ⟨htS, hw⟩ := mem_filter.1 ht
    obtain ⟨a, b, c, t', rfl, ht', hne, hsub, hc0, -, hw', hkey, hkey', hev⟩ :=
      exists_side hT hP (hS htS) hy hw
    obtain ⟨hab, hbc, hac⟩ := hT.ne (hS htS)
    have herase : ({a, b, c} : Finset α).erase c ⊆ ({a, b} : Finset α) := fun x hx => by
      simp only [mem_erase, mem_insert, mem_singleton] at hx ⊢; tauto
    have ht'S : t' ∈ S := hclosed _ htS c (by simp) hc0 t' ht' (herase.trans hsub)
    have hfib : S₁.filter (key · = key {a, b, c}) = {{a, b, c}, t'} := by
      ext s
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hs, hks⟩
        have hsubs : ({a, b} : Finset α) ⊆ s := by
          rw [← hkey]
          change key {a, b, c} ⊆ s
          rw [← hks]; exact filter_subset _ _
        exact hT.eq_or_eq (card_pair hab) (hS htS) ht' hne.symm (by simp [insert_subset_iff]) hsub
          (hS (mem_filter.1 hs).1) hsubs
      · rintro (rfl | rfl)
        · exact ⟨ht, rfl⟩
        · exact ⟨mem_filter.2 ⟨ht'S, hw'⟩, hkey'.trans hkey.symm⟩
    rw [hfib]
    simpa [sum_pair hne.symm] using hev
  have hy2 : ∀ e ∈ S₁.image key, ∑ t ∈ S₁ with key t = e, coverWeight P t y = 2 :=
    fun e he => (hfibre e he).self_of_nhds
  filter_upwards [(eventually_all_finset _).2 hfibre, (eventually_all_finset _).2 hother]
    with z hz hz'
  rw [← sum_sdiff (filter_subset _ S : S₁ ⊆ S), ← sum_sdiff (filter_subset _ S : S₁ ⊆ S),
    sum_congr rfl hz',
    ← sum_fiberwise_of_maps_to (s := S₁) (t := S₁.image key) (g := key)
      (fun t ht => mem_image_of_mem _ ht),
    ← sum_fiberwise_of_maps_to (s := S₁) (t := S₁.image key) (g := key)
      (fun t ht => mem_image_of_mem _ ht) (f := fun t => coverWeight P t y),
    sum_congr rfl hz, sum_congr rfl hy2]

/-- On a convex open set where the triangles include their neighbours the cover is constant off
the rays. -/
theorem cover_eq {S : Finset (Finset α)} (hS : S ⊆ T) {B : Set (Fin 3 → ℝ)} (hBo : IsOpen B)
    (hBc : Convex ℝ B)
    (hclosed : ∀ z ∈ B, ∀ t ∈ S, ∀ c ∈ t, coneCoord P t z c = 0 →
      ∀ t' ∈ T, t.erase c ⊆ t' → t' ∈ S)
    {y z : Fin 3 → ℝ} (hy : y ∈ B) (hy' : IsOffRays T P y) (hz : z ∈ B) (hz' : IsOffRays T P z) :
    ∑ t ∈ S, coverWeight P t y = ∑ t ∈ S, coverWeight P t z := by
  obtain ⟨d, hd⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun o : Option (vertices T) × Bool =>
      Submodule.span ℝ {cond o.2 y z, o.1.elim 0 fun a => P a}) fun o => span_pair_ne_top _ _
  have hnot : ∀ o : Option (vertices T) × Bool, ∀ᶠ s : ℝ in 𝓝[>] 0,
      y + s • d ∉ Submodule.span ℝ {cond o.2 y z, o.1.elim 0 fun a => P a} := by
    intro o
    by_cases hyo : y ∈ Submodule.span ℝ {cond o.2 y z, o.1.elim 0 fun a => P a}
    · filter_upwards [eventually_mem_nhdsWithin] with s hs hmem
      refine hd o ?_
      have := Submodule.smul_mem _ s⁻¹ (Submodule.sub_mem _ hmem hyo)
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (Set.mem_Ioi.1 hs).ne', one_smul]
        at this
    · exact (((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) y
        (by simp)).mono_left nhdsWithin_le_nhds).eventually
        ((Submodule.closed_of_finiteDimensional _).isOpen_compl.mem_nhds hyo)
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, y + s • d ∈ B :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) y (by simp)
      |>.mono_left nhdsWithin_le_nhds).eventually (hBo.mem_nhds hy)
  obtain ⟨s, hsB, hs⟩ := (hev.and (eventually_all.2 hnot)).exists
  set w := y + s • d with hw
  -- along a segment to the intermediate point
  have seg : ∀ (i : Bool), cond i y z ∈ B → IsOffRays T P (cond i y z) →
      ∑ t ∈ S, coverWeight P t (cond i y z) = ∑ t ∈ S, coverWeight P t w := by
    intro i hxB hx
    set x := cond i y z
    let γ : ℝ → Fin 3 → ℝ := fun r => (1 - r) • x + r • w
    have hγ : Continuous γ := by fun_prop
    have hoff : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsOffRays T P (γ r) ∧ γ r ∈ B := by
      intro r hr
      refine ⟨?_, hBc hxB hsB (sub_nonneg.2 hr.2) hr.1 (by simp)⟩
      rcases hr.1.lt_or_eq with hr0 | hr0
      swap
      · simp only [γ, ← hr0, sub_zero, one_smul, zero_smul, add_zero]
        exact hx
      have key : ∀ (o : Option (vertices T)) (c : ℝ), γ r ≠ c • o.elim 0 fun a => P a := by
        intro o c he
        refine hs (o, i) (Submodule.mem_span_pair.2 ⟨-(r⁻¹ * (1 - r)), r⁻¹ * c, ?_⟩)
        rw [mul_smul r⁻¹ c, ← he, smul_add, smul_smul r⁻¹ r, inv_mul_cancel₀ hr0.ne', one_smul,
          smul_smul, neg_smul, neg_add_cancel_left]
      exact ⟨by simpa using key none 0, fun a ha c _ => key (some ⟨a, ha⟩) c⟩
    have hcont : ContinuousOn (fun r => ∑ t ∈ S, coverWeight P t (γ r)) (Set.Icc 0 1) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := hoff r hr
      exact (continuousAt_const.congr (hγ.continuousAt.eventually
        (eventually_cover_eq hT hP hS hr1 (hclosed _ hr2)) |>.mono fun _ h => h.symm)
        ).continuousWithinAt
    have := isPreconnected_Icc.constant hcont (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one)
    simpa [γ] using this
  exact (seg true hy hy').trans (seg false hz hz').symm

variable (hone : ∃ y, IsOffRays T P y ∧ ∑ t ∈ T, coverWeight P t y = 2)
include hone

/-- With one point covered once all are. -/
theorem cover_eq_two {y : Fin 3 → ℝ} (hy : IsOffRays T P y) :
    ∑ t ∈ T, coverWeight P t y = 2 := by
  obtain ⟨z, hz, hz2⟩ := hone
  rw [← hz2]
  exact cover_eq hT hP subset_rfl isOpen_univ convex_univ
    (fun _ _ _ _ _ _ _ t' ht' _ => ht') (Set.mem_univ y) hy (Set.mem_univ z) hz

/-- Every vector is a nonnegative combination over some triangle. -/
theorem exists_nonneg_combination (y : Fin 3 → ℝ) :
    ∃ t ∈ T, ∀ u ∈ t, 0 ≤ coneCoord P t y u := by
  have hcl : IsClosed (⋃ t ∈ T, ⋂ u ∈ t, {z | 0 ≤ coneCoord P t z u}) :=
    isClosed_biUnion_finset fun t ht => isClosed_biInter fun u _ =>
      isClosed_le continuous_const (continuous_coneCoord hT hP ht u)
  by_contra! hcon
  obtain ⟨z, hz, hz'⟩ := exists_isOffRays_mem T P hcl.isOpen_compl ⟨y, fun hy => by
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hy
    obtain ⟨t, ht, h⟩ := hy
    obtain ⟨u, hu, hneg⟩ := hcon t ht
    exact hneg.not_ge (h u hu)⟩
  refine two_ne_zero ((cover_eq_two hT hP hone hz').symm.trans (sum_eq_zero fun t ht => ?_))
  by_contra hne
  exact hz (Set.mem_biUnion ht (Set.mem_iInter₂.2 (coverWeight_ne_zero.1 hne)))

/-- A point on the ray of a vertex lies only in cones at that vertex. -/
theorem mem_of_eq_smul {a : α} (ha : a ∈ vertices T) {r : ℝ} (hr : 0 < r) {t : Finset α}
    (ht : t ∈ T) (hnn : ∀ u ∈ t, 0 ≤ coneCoord P t (r • P a) u) : a ∈ t := by
  classical
  by_contra hat
  set S := T.filter (a ∈ ·)
  obtain ⟨s₀, hs₀T, has₀⟩ := mem_vertices.1 ha
  set B := {z : Fin 3 → ℝ | ∀ s ∈ S, 0 < coneCoord P s z a}
  have hrB : r • P a ∈ B := fun s hs => by
    obtain ⟨hsT, has⟩ := mem_filter.1 hs
    have := eq_coneCoord hT hP hsT (w := Pi.single a r)
      (fun u hu => Pi.single_eq_of_ne (fun e => hu (by rw [e]; exact has)) _) (y := r • P a)
      (by rw [sum_eq_single_of_mem a has fun u _ hu => by rw [Pi.single_eq_of_ne hu, zero_smul],
        Pi.single_eq_same])
    rw [← congrFun this a, Pi.single_eq_same]
    exact hr
  have hBo : IsOpen B := by
    simp only [B, Set.ofPred_forall]
    exact isOpen_biInter_finset fun s hs =>
      isOpen_lt continuous_const (continuous_coneCoord hT hP (mem_filter.1 hs).1 a)
  have hBc : Convex ℝ B := fun x hx z hz p q hp hq hpq s hs => by
    rw [coneCoord_add_smul hT hP (mem_filter.1 hs).1]
    rcases hp.lt_or_eq with hp' | hp'
    · exact add_pos_of_pos_of_nonneg (mul_pos hp' (hx s hs)) (mul_nonneg hq (hz s hs).le)
    · rw [← hp', zero_add] at hpq
      rw [← hp', zero_mul, zero_add, hpq, one_mul]
      exact hz s hs
  have hclosed : ∀ z ∈ B, ∀ s ∈ S, ∀ c ∈ s, coneCoord P s z c = 0 →
      ∀ s' ∈ T, s.erase c ⊆ s' → s' ∈ S := fun z hz s hs c _ hc0 s' hs' hsub =>
    mem_filter.2 ⟨hs', hsub (mem_erase.2 ⟨fun e => (hz s hs).ne' (by rw [e]; exact hc0),
      (mem_filter.1 hs).2⟩)⟩
  -- inner points of a cone next to the ray
  have inner : ∀ s ∈ T, (∀ u ∈ s, 0 ≤ coneCoord P s (r • P a) u) →
      ∃ z ∈ B, IsOffRays T P z ∧ coverWeight P s z = 2 := by
    intro s hs hsnn
    set m := ∑ u ∈ s, P u
    have hm : ∀ u ∈ s, coneCoord P s m u = 1 := fun u hu => by
      have := eq_coneCoord hT hP hs (w := fun v => if v ∈ s then 1 else 0)
        (fun v hv => if_neg hv) (y := m)
        (sum_congr rfl fun v hv => by rw [if_pos hv, one_smul])
      rw [← congrFun this u, if_pos hu]
    have hline : Continuous fun ε : ℝ => r • P a + ε • m := by fun_prop
    obtain ⟨ε, hεB, hε⟩ := (((hline.tendsto'
      (0 : ℝ) (r • P a) (by simp)).mono_left nhdsWithin_le_nhds).eventually
        (hBo.mem_nhds hrB) |>.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have hUo : IsOpen (B ∩ {z | ∀ u ∈ s, 0 < coneCoord P s z u}) := by
      refine hBo.inter ?_
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun u _ =>
        isOpen_lt continuous_const (continuous_coneCoord hT hP hs u)
    obtain ⟨z, ⟨hzB, hz⟩, hz'⟩ := exists_isOffRays_mem T P hUo ⟨r • P a + ε • m, hεB, fun u hu => by
      rw [← one_smul ℝ (r • P a), coneCoord_add_smul hT hP hs, hm u hu, one_mul, mul_one]
      linarith [hsnn u hu, Set.mem_Ioi.1 hε]⟩
    exact ⟨z, hzB, hz', coverWeight_eq_two.2 hz⟩
  obtain ⟨z, hzB, hz, hwz⟩ := inner t ht hnn
  obtain ⟨z₀, hz₀B, hz₀, hwz₀⟩ := inner s₀ hs₀T fun u hu => by
    have hs₀ : s₀ ∈ S := mem_filter.2 ⟨hs₀T, has₀⟩
    have := eq_coneCoord hT hP hs₀T (w := Pi.single a r)
      (fun v hv => Pi.single_eq_of_ne (fun e => hv (by rw [e]; exact has₀)) _) (y := r • P a)
      (by rw [sum_eq_single_of_mem a has₀ fun v _ hv => by rw [Pi.single_eq_of_ne hv, zero_smul],
        Pi.single_eq_same])
    rw [← congrFun this u]
    rcases eq_or_ne u a with rfl | hne
    · rw [Pi.single_eq_same]; exact hr.le
    · rw [Pi.single_eq_of_ne hne]
  have h1 : 2 ≤ ∑ s ∈ S, coverWeight P s z := by
    rw [cover_eq hT hP (filter_subset _ _) hBo hBc hclosed hzB hz hz₀B hz₀]
    exact hwz₀ ▸ single_le_sum (fun s _ => Nat.zero_le (coverWeight P s z₀))
      (mem_filter.2 ⟨hs₀T, has₀⟩)
  have h2 := cover_eq_two hT hP hone hz
  rw [← sum_sdiff (filter_subset (a ∈ ·) T)] at h2
  have h3 : coverWeight P t z ≤ ∑ s ∈ T \ S, coverWeight P s z :=
    single_le_sum (fun s _ => Nat.zero_le (coverWeight P s z))
      (mem_sdiff.2 ⟨ht, fun hh => hat (mem_filter.1 hh).2⟩)
  simp only [S] at h1 h3
  omega

/-- Nonnegative coefficients over triangles are determined by the vector. -/
theorem combination_unique {t t' : Finset α} (ht : t ∈ T) (ht' : t' ∈ T) {w w' : α → ℝ}
    (hw : ∀ u, u ∉ t → w u = 0) (hw' : ∀ u, u ∉ t' → w' u = 0) (hw0 : ∀ u ∈ t, 0 ≤ w u)
    (hw0' : ∀ u ∈ t', 0 ≤ w' u) (he : ∑ u ∈ t, w u • P u = ∑ u ∈ t', w' u • P u) : w = w' := by
  classical
  have h1 := eq_coneCoord hT hP ht hw (y := ∑ u ∈ t, w u • P u) rfl
  have h2 := eq_coneCoord hT hP ht' hw' (y := ∑ u ∈ t, w u • P u) he.symm
  clear he
  generalize ∑ u ∈ t, w u • P u = y at h1 h2
  subst h1 h2
  by_cases hy : IsOffRays T P y
  · by_cases htt : t = t'
    · rw [htt]
    have h1 := coverWeight_ne_zero.2 hw0
    have h2 := coverWeight_ne_zero.2 hw0'
    have hsum := cover_eq_two hT hP hone hy
    have hpair : coverWeight P t y + coverWeight P t' y ≤ 2 := by
      rw [← hsum, ← sum_pair htt (f := fun s => coverWeight P s y)]
      exact sum_le_sum_of_subset (by simp [insert_subset_iff, ht, ht'])
    obtain ⟨a, b, c, t'', -, ht'', hne, -, -, hsame, hw'', -, -, -⟩ :=
      exists_side hT hP ht hy (show coverWeight P t y = 1 by omega)
    by_cases htt' : t'' = t'
    · rw [← hsame, htt']
    have htriple : coverWeight P t y + (coverWeight P t' y + coverWeight P t'' y) ≤ 2 := by
      rw [← hsum, ← sum_pair (Ne.symm htt') (f := fun s => coverWeight P s y),
        ← sum_insert (a := t) (s := {t', t''}) (f := fun s => coverWeight P s y)
          (by simp [htt, hne.symm])]
      exact sum_le_sum_of_subset (by simp [insert_subset_iff, ht, ht', ht''])
    omega
  obtain ⟨a, r, hr, hy'⟩ : ∃ a, ∃ r : ℝ, 0 ≤ r ∧ (y = 0 ∨ (a ∈ vertices T ∧ y = r • P a)) := by
    simp only [IsOffRays, not_and_or, not_not, not_forall] at hy
    rcases hy with h0 | ⟨a, ha, r, hr, h⟩
    · obtain ⟨a, -⟩ : t.Nonempty := card_pos.1 (by rw [hT.card_eq t ht]; norm_num)
      exact ⟨a, 0, le_rfl, .inl h0⟩
    · exact ⟨a, r, hr, .inr ⟨ha, h⟩⟩
  have hzero : ∀ {s : Finset α}, s ∈ T → y = 0 → coneCoord P s y = 0 := fun hs h0 =>
    (eq_coneCoord hT hP hs (w := 0) (fun _ _ => rfl) (by simp [h0])).symm
  rcases hy' with h0 | ⟨ha, hya⟩
  · rw [hzero ht h0, hzero ht' h0]
  rcases hr.lt_or_eq with hr | hr
  swap
  · rw [hzero ht (by rw [hya, ← hr, zero_smul]), hzero ht' (by rw [hya, ← hr, zero_smul])]
  have key : ∀ {s : Finset α}, s ∈ T → (∀ u ∈ s, 0 ≤ coneCoord P s y u) →
      coneCoord P s y = Pi.single a r := fun {s} hs hnn => by
    have has := mem_of_eq_smul hT hP hone ha hr hs (hya ▸ hnn)
    exact (eq_coneCoord hT hP hs (fun u hu => Pi.single_eq_of_ne (fun e => hu (by rw [e]; exact has)) _) (by
      rw [sum_eq_single_of_mem a has fun u _ hu => by rw [Pi.single_eq_of_ne hu, zero_smul],
        Pi.single_eq_same, hya])).symm
  rw [key ht hw0, key ht' hw0']

end IsPositiveFan

end Canon.TriangleSurface
