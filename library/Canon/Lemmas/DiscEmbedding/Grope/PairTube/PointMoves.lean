import Canon.Lemmas.DiscEmbedding.TranslationFlow
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving finitely many points of the plane by translations of their neighbourhoods

A diffeomorphism of the plane with compact support in a connected open set carries any point of it
to any other, being a translation near the point.  So finitely many points of an open disc are
carried to any others by a diffeomorphism which is fixed outside the disc and is a translation
near each of them.

## Main results

* `DiscEmbedding.exists_translating_moves`: the diffeomorphism.
-/

open Set Metric Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace DiscEmbedding

/-- A diffeomorphism of the plane with compact support in `U` carries `a` to `b` and is a
translation near `a`. -/
def IsMovedTo (U : Set ℂ) (a b : ℂ) : Prop :=
  ∃ φ ψ : ℂ → ℂ, ∃ C : Set ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (φ x) = x) ∧
    (∀ x, φ (ψ x) = x) ∧ IsCompact C ∧ C ⊆ U ∧ (∀ x ∉ C, φ x = x) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), φ (a + z) = b + z

theorem IsMovedTo.symm {U : Set ℂ} {a b : ℂ} (h : IsMovedTo U a b) : IsMovedTo U b a := by
  obtain ⟨φ, ψ, C, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨ψ, φ, C, h2, h1, h4, h3, h5, h6, fun x hx => ?_, h8.mono fun z hz => ?_⟩
  · conv_lhs => rw [← h7 x hx, h3]
  · rw [← hz, h3]

theorem IsMovedTo.trans {U : Set ℂ} {a b c : ℂ} (h : IsMovedTo U a b) (h' : IsMovedTo U b c) :
    IsMovedTo U a c := by
  obtain ⟨φ, ψ, C, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨φ', ψ', C', g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  refine ⟨φ' ∘ φ, ψ ∘ ψ', C ∪ C', g1.comp h1, h2.comp g2, fun x => by simp [g3, h3],
    fun x => by simp [g4, h4], h5.union g5, union_subset h6 g6, fun x hx => ?_, ?_⟩
  · rw [mem_union, not_or] at hx
    simp [h7 x hx.1, g7 x hx.2]
  · filter_upwards [h8, g8] with z hz hz'
    simp [hz, hz']

/-- A point is moved to all points near it. -/
theorem eventually_isMovedTo {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) :
    ∀ᶠ b in 𝓝 a, IsMovedTo U a b ∧ IsMovedTo U b a := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU a ha
  filter_upwards [ball_mem_nhds a (show 0 < δ / 3 by positivity)] with b hb
  suffices h : IsMovedTo U a b from ⟨h, h.symm⟩
  obtain ⟨C, Θ, hC, hCU, hΘ, h0, hadd, hid, hmove, -⟩ := exists_translationFlow (w := fun _ => b - a)
    contDiff_const (isCompact_closedBall a (δ / 3)) isOpen_ball (U := ball a δ) (fun z hz r hr => by
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_eq_norm] at hb
      rw [mem_ball, dist_eq_norm, add_sub_right_comm]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      nlinarith [norm_nonneg (b - a), hr.2]) fun _ _ _ _ => rfl
  refine ⟨Θ 1, Θ (-1), C, hΘ.comp (contDiff_const.prodMk contDiff_id),
    hΘ.comp (contDiff_const.prodMk contDiff_id), fun x => by rw [← hadd, neg_add_cancel, h0],
    fun x => by rw [← hadd, add_neg_cancel, h0], hC, hCU.trans hsub, hid 1, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : ℂ) (show 0 < δ / 3 by positivity)] with z hz
  rw [hmove (a + z) (by simpa [mem_closedBall, dist_eq_norm] using hz) 1 ⟨zero_le_one, le_rfl⟩,
    one_smul]
  ring

/-- Any point of a connected open set is moved to any other. -/
theorem isMovedTo_of_isPreconnected {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {a b : ℂ}
    (ha : a ∈ U) (hb : b ∈ U) : IsMovedTo U a b :=
  hc.induction₂' (IsMovedTo U) (fun _ hx => nhdsWithin_le_nhds (eventually_isMovedTo hU hx))
    (fun _ _ _ _ _ _ h h' => h.trans h') ha hb

/-- Finitely many points are carried to others off them by translating moves. -/
theorem exists_translating_moves_aux {κ : Type*} [Finite κ] {a b : κ → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ s t, a s ≠ b t) {r : ℝ}
    (har : ∀ s, ‖a s‖ < r) (hbr : ∀ s, ‖b s‖ < r) :
    ∃ φ ψ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) ∧
      (∀ x, r ≤ ‖x‖ → φ x = x) ∧ ∀ s, ∀ᶠ z in 𝓝 (0 : ℂ), φ (a s + z) = b s + z := by
  classical
  cases nonempty_fintype κ
  suffices key : ∀ t : Finset κ, ∃ φ ψ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) ∧ (∀ x, r ≤ ‖x‖ → φ x = x) ∧
      ∀ s, ∀ᶠ z in 𝓝 (0 : ℂ), φ (a s + z) = (if s ∈ t then b s else a s) + z by
    obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := key Finset.univ
    exact ⟨φ, ψ, h1, h2, h3, h4, h5, fun s => by simpa using h6 s⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨id, id, contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun s => by simp⟩
  | insert j t hj ih =>
    obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := ih
    set F : Finset ℂ := (Finset.univ.erase j).image fun s => if s ∈ t then b s else a s
    have hmem : ∀ {x : ℂ}, x ∈ F ↔ ∃ s, s ≠ j ∧ (if s ∈ t then b s else a s) = x := fun {x} => by
      simp [F]
    have hmoved : IsMovedTo (ball (0 : ℂ) r \ F) (a j) (b j) := by
      refine isMovedTo_of_isPreconnected (isOpen_ball.sdiff F.finite_toSet.isClosed) ?_
        ⟨mem_ball_zero_iff.2 (har j), ?_⟩ ⟨mem_ball_zero_iff.2 (hbr j), ?_⟩
      · exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
          (Module.one_lt_rank_of_one_lt_finrank (by simp [Complex.finrank_real_complex])) isOpen_ball
          (convex_ball _ _).isPreconnected
          (fun _ _ => BoundarylessManifold.isInteriorPoint) F.finite_toSet
      · rw [Finset.mem_coe, hmem]
        rintro ⟨s, hs, he⟩
        split_ifs at he
        exacts [hab j s he.symm, hs (ha he)]
      · rw [Finset.mem_coe, hmem]
        rintro ⟨s, hs, he⟩
        split_ifs at he
        exacts [hs (hb he), hab s j he]
    obtain ⟨φ', ψ', C, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hmoved
    refine ⟨φ' ∘ φ, ψ ∘ ψ', g1.comp h1, h2.comp g2, fun x => by simp [g3, h3],
      fun x => by simp [g4, h4], fun x hx => ?_, fun s => ?_⟩
    · rw [Function.comp_apply, h5 x hx]
      exact g7 x fun hxC => (mem_ball_zero_iff.1 (g6 hxC).1).not_ge hx
    · by_cases hs : s = j
      · subst hs
        filter_upwards [h6 s, g8] with z hz hz'
        rw [Function.comp_apply, hz, if_neg hj, hz', if_pos (Finset.mem_insert_self _ _)]
      · have hT : Tendsto (fun z : ℂ => (if s ∈ t then b s else a s) + z) (𝓝 0)
            (𝓝 (if s ∈ t then b s else a s)) :=
          (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
        filter_upwards [h6 s, hT.eventually (g5.isClosed.isOpen_compl.mem_nhds
          fun hC => (g6 hC).2 (Finset.mem_coe.2 (hmem.2 ⟨s, hs, rfl⟩)))] with z hz hzC
        rw [Function.comp_apply, hz, g7 _ hzC]
        simp [Finset.mem_insert, hs]

/-- **Translating moves.** Finitely many points of an open disc about `0` are carried to any others
by a diffeomorphism of the plane, fixed outside the disc and a translation near each of them. -/
theorem exists_translating_moves {κ : Type*} [Finite κ] {a b : κ → ℂ} (ha : Function.Injective a)
    (hb : Function.Injective b) {r : ℝ} (hr : 0 < r) (har : ∀ s, ‖a s‖ < r)
    (hbr : ∀ s, ‖b s‖ < r) :
    ∃ φ ψ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) ∧
      (∀ x, r ≤ ‖x‖ → φ x = x) ∧ ∀ s, ∀ᶠ z in 𝓝 (0 : ℂ), φ (a s + z) = b s + z := by
  cases nonempty_fintype κ
  have hinf : (ball (0 : ℂ) r \ (range a ∪ range b)).Infinite :=
    (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds _ hr)).sdiff
      ((finite_range a).union (finite_range b))
  set c : κ → ℂ := fun s => hinf.natEmbedding _ (Fintype.equivFin κ s)
  have hc : ∀ s, c s ∈ ball (0 : ℂ) r \ (range a ∪ range b) := fun s =>
    (hinf.natEmbedding _ (Fintype.equivFin κ s)).2
  have hci : Function.Injective c := fun s t h =>
    (Fintype.equivFin κ).injective (Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h)))
  have hcr : ∀ s, ‖c s‖ < r := fun s => mem_ball_zero_iff.1 (hc s).1
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := exists_translating_moves_aux ha hci
    (fun s t h => (hc t).2 (Or.inl ⟨s, h⟩)) har hcr
  obtain ⟨φ', ψ', g1, g2, g3, g4, g5, g6⟩ := exists_translating_moves_aux hci hb
    (fun s t h => (hc s).2 (Or.inr ⟨t, h.symm⟩)) hcr hbr
  refine ⟨φ' ∘ φ, ψ ∘ ψ', g1.comp h1, h2.comp g2, fun x => by simp [g3, h3],
    fun x => by simp [g4, h4], fun x hx => by simp [h5 x hx, g5 x hx], fun s => ?_⟩
  filter_upwards [h6 s, g6 s] with z hz hz'
  simp [hz, hz']

end DiscEmbedding
