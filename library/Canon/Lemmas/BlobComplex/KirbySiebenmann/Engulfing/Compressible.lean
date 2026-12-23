/-
Sets whose points, paths and discs can be moved into a subset.
-/
import Canon.Lemmas.Topology.SimplexLift
import Mathlib.Topology.Homotopy.Path

/-!
# Compressible pairs

Let `O` and `U` be subsets of a space.  The pair is compressible when the points, the paths and the
discs of `O` can be moved into `U`, relative to the boundary.  Then a homotopy of the boundary of a
simplex into `U` extends to the simplex.

## Main definitions

* `KirbySiebenmann.IsPathCompressible O U`: paths of `O` can be moved into `U`.
* `KirbySiebenmann.IsCompressible O U`: points, paths and discs of `O` can be moved into `U`.

## Main results

* `KirbySiebenmann.IsCompressible.exists_extension`: the extension to a simplex.
-/

open Set Topology unitInterval

namespace KirbySiebenmann

variable {Y : Type*} [TopologicalSpace Y] {O U : Set Y}

/-- A path in `O` with ends in `U` is homotopic in `O`, relative to its ends, to a path in `U`. -/
def IsPathCompressible (O U : Set Y) : Prop :=
  ∀ (x y : O) (γ : Path x y), x.1 ∈ U → y.1 ∈ U →
    ∃ γ' : Path x y, γ.Homotopic γ' ∧ ∀ t, (γ' t).1 ∈ U

/-- Points, paths and discs of `O` can be moved into `U`, relative to the boundary. -/
structure IsCompressible (O U : Set Y) : Prop where
  exists_joined : ∀ x : O, ∃ y : O, y.1 ∈ U ∧ Joined x y
  isPathCompressible : IsPathCompressible O U
  exists_homotopicRel : ∀ g : C(Icc (0 : Fin 2 → ℝ) 1, O),
    (∀ x, x.1 ∈ frontier (Icc (0 : Fin 2 → ℝ) 1) → (g x).1 ∈ U) →
      ∃ g' : C(Icc (0 : Fin 2 → ℝ) 1, O),
        g.HomotopicRel g' {x | x.1 ∈ frontier (Icc (0 : Fin 2 → ℝ) 1)} ∧ ∀ x, (g' x).1 ∈ U

theorem mem_frontier_Icc_iff (y : Fin 2 → I) :
    (fun i => (y i : ℝ)) ∈ frontier (Icc (0 : Fin 2 → ℝ) 1) ↔ y ∈ Cube.boundary (Fin 2) := by
  rw [isClosed_Icc.frontier_eq, ← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [Pi.zero_apply, Pi.one_apply, interior_Icc, mem_sdiff, mem_univ_pi, Subtype.coe_prop,
    implies_true, true_and, Cube.boundary, mem_ofPred_eq, not_forall, mem_Ioo, not_and_or, not_lt]
  exact exists_congr fun i => or_congr
    ⟨fun h => Subtype.ext (h.antisymm (y i).2.1), fun h => (congrArg Subtype.val h).le⟩
    ⟨fun h => Subtype.ext ((y i).2.2.antisymm h), fun h => (congrArg Subtype.val h).ge⟩

/-- A cube of dimension at most two in `O` with boundary in `U` can be moved into `U`. -/
theorem IsCompressible.exists_homotopy (h : IsCompressible O U) {k : ℕ} (hk : k ≤ 2)
    (g : C(Fin k → I, Y)) (hg : ∀ y, g y ∈ O) (hb : ∀ y ∈ Cube.boundary (Fin k), g y ∈ U) :
    ∃ G : C(I × (Fin k → I), Y), (∀ y, G (0, y) = g y) ∧ (∀ p, G p ∈ O) ∧
      (∀ t, ∀ y ∈ Cube.boundary (Fin k), G (t, y) = g y) ∧ ∀ y, G (1, y) ∈ U := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · obtain ⟨x, hx, ⟨γ⟩⟩ := h.exists_joined ⟨g default, hg _⟩
    refine ⟨⟨fun p => (γ p.1).1, by fun_prop⟩, fun y => ?_, fun p => (γ p.1).2, ?_, fun y => ?_⟩
    · simp [Subsingleton.elim y default]
    · rintro t y ⟨i, -⟩
      exact i.elim0
    · simpa using hx
  · have hy (y : Fin 1 → I) : (fun _ => y 0) = y := funext fun i => by rw [Subsingleton.elim i 0]
    obtain ⟨γ, ⟨F⟩, hγ⟩ := h.isPathCompressible ⟨g fun _ => 0, hg _⟩ ⟨g fun _ => 1, hg _⟩
      ⟨⟨fun t => ⟨g fun _ => t, hg _⟩, by fun_prop⟩, rfl, rfl⟩ (hb _ ⟨0, .inl rfl⟩)
      (hb _ ⟨0, .inr rfl⟩)
    refine ⟨⟨fun p => (F (p.1, p.2 0)).1, by fun_prop⟩, fun y => ?_, fun p => (F _).2, ?_,
      fun y => ?_⟩
    · simp [hy]
    · rintro t y ⟨i, hi⟩
      rw [Subsingleton.elim i 0] at hi
      have hgy : g y = g fun _ => y 0 := congrArg g (hy y).symm
      rcases hi with hi | hi <;> simp [hgy, hi]
    · simpa using hγ (y 0)
  · let d : C(Icc (0 : Fin 2 → ℝ) 1, Fin 2 → I) := ⟨fun x i => ⟨x.1 i, x.2.1 i, x.2.2 i⟩,
      continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨g', ⟨F⟩, hg'⟩ := h.exists_homotopicRel ⟨fun x => ⟨g (d x), hg _⟩, by fun_prop⟩
      fun x hx => hb _ ((mem_frontier_Icc_iff _).1 hx)
    let e (y : Fin 2 → I) : Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨fun i => y i, fun i => (y i).2.1, fun i => (y i).2.2⟩
    have he : Continuous e := by fun_prop
    refine ⟨⟨fun p => (F (p.1, e p.2)).1, by fun_prop⟩, fun y => ?_, fun p => (F _).2,
      fun t y hy => ?_, fun y => ?_⟩
    · exact congrArg Subtype.val (F.apply_zero (e y))
    · exact congrArg Subtype.val (F.eq_fst t ((mem_frontier_Icc_iff y).2 hy))
    · simpa using hg' (e y)

/-- A homotopy of the boundary of a simplex, which has reached `U` at the time `a` and stops there,
extends to a homotopy of the simplex that has reached `U` at the time `b` and stops there. -/
theorem IsCompressible.exists_extension (h : IsCompressible O U) {k : ℕ} (hk : k ≤ 2)
    (g : C(stdSimplex ℝ (Fin (k + 1)), Y)) (hg : ∀ x, g x ∈ O)
    (H : C({x : stdSimplex ℝ (Fin (k + 1)) | ∃ i, x.1 i = 0} × I, Y)) (hH : ∀ p, H p ∈ O)
    (h0 : ∀ x, H (x, 0) = g x.1) {a b : I} (hab : a < b)
    (ha : ∀ x t, a ≤ t → H (x, t) ∈ U ∧ H (x, t) = H (x, a)) :
    ∃ G : C(stdSimplex ℝ (Fin (k + 1)) × I, Y), (∀ p, G p ∈ O) ∧ (∀ x, G (x, 0) = g x) ∧
      (∀ x t, G (x.1, t) = H (x, t)) ∧ ∀ x t, b ≤ t → G (x, t) ∈ U ∧ G (x, t) = G (x, b) := by
  obtain ⟨F, hF0, hF⟩ := stdSimplex.exists_homotopy_extend
    (⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩ : C(_, O))
    ⟨fun p => ⟨H p, hH p⟩, H.continuous.subtype_mk _⟩ fun x => Subtype.ext (h0 x)
  let e := stdSimplex.cubeHomeomorph k
  obtain ⟨Q, hQ0, hQO, hQb, hQ1⟩ := h.exists_homotopy hk
    ⟨fun y => (F (e y, a) : Y), by fun_prop⟩ (fun y => (F (e y, a)).2) fun y hy => by
      have := hF ⟨e y, (stdSimplex.exists_cubeHomeomorph_eq_zero_iff k y).2 hy⟩ a
      change ((F (e y, a) : O) : Y) ∈ U
      rw [this]
      exact (ha _ a le_rfl).1
  have hab' : (0 : ℝ) < b - a := sub_pos.2 hab
  let r (t : I) : I := projIcc 0 1 zero_le_one ((t - a) / (b - a))
  have hr : Continuous r := by fun_prop
  have hra : r a = 0 := by simp [r]
  have hrb {t : I} (ht : b ≤ t) : r t = 1 := projIcc_of_right_le _ <| by
    rw [one_le_div hab']
    exact sub_le_sub_right (Subtype.coe_le_coe.2 ht) _
  refine ⟨⟨fun p => if p.2 ≤ a then (F p : Y) else Q (r p.2, e.symm p.1), ?_⟩, fun p => ?_,
    fun x => ?_, fun x t => ?_, fun x t ht => ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd continuous_const ?_
    rintro ⟨x, t⟩ rfl
    simp only
    rw [hra, hQ0]
    simp
  · simp only [ContinuousMap.coe_mk]
    split_ifs
    exacts [(F p).2, hQO _]
  · simp [hF0]
  · simp only [ContinuousMap.coe_mk]
    split_ifs with hta
    · simp [hF]
    · have hb := (stdSimplex.exists_cubeHomeomorph_eq_zero_iff k (e.symm x.1)).1
        (by change ∃ i, (e (e.symm x.1)).1 i = 0; rw [e.apply_symm_apply]; exact x.2)
      rw [hQb _ _ hb]
      simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply, hF]
      exact (ha x t (not_le.1 hta).le).2.symm
  · have hb : ¬ b ≤ a := not_le.2 hab
    have ht' : ¬ t ≤ a := not_le.2 (hab.trans_le ht)
    simp only [ContinuousMap.coe_mk, if_neg hb, if_neg ht', hrb ht, hrb le_rfl]
    exact ⟨hQ1 _, trivial⟩

end KirbySiebenmann
