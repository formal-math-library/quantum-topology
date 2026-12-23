/-
The plane diagram of the parallels of a knot diagram is the projection of the push-off cable.
-/
import Canon.Lemmas.Diagram.Parallel
import Canon.Lemmas.Diagram.BlackboardLift

/-!
# The diagram of the parallels

Let `D` be the projection of a knot `L` in `ℝ³`.  The push-offs of `L` along the horizontal
normals at small levels `ε, 2ε, …, kε` form a link whose projection is the plane diagram of the
parallels of `D` at these levels.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.exists_parallelDiagram`: the parallels at the levels
  `ε, …, kε` inside a parallel grid are the curves of a plane diagram, the projection of the
  push-off cable.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- Two plane vectors with nonzero determinant are linearly independent. -/
private theorem linearIndependent_pair_of_planeDet_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet u v ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a * u 0 + b * v 0 = 0 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hab
  have h1 : a * u 1 + b * v 1 = 0 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hab
  simp only [planeDet] at h
  have ha : a * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
  have hb : b * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right h, (mul_eq_zero.1 hb).resolve_right h⟩

/-- The levels `ε, 2ε, …, kε` are at most `kε` in absolute value. -/
private theorem abs_level_le {k : ℕ} {ε ε₀ : ℝ} (hε : 0 < ε) (hεk : ε * k ≤ ε₀) (j : Fin k) :
    |ε * ((j : ℝ) + 1)| ≤ ε₀ := by
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
  have h2 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg (mul_nonneg hε.le (by linarith))]
  exact (mul_le_mul_of_nonneg_left h1 hε.le).trans hεk

/-- The levels `ε, 2ε, …, kε` are different. -/
private theorem level_injective {k : ℕ} {ε : ℝ} (hε : 0 < ε) {i j : Fin k}
    (h : ε * ((i : ℝ) + 1) = ε * ((j : ℝ) + 1)) : i = j := by
  have h1 : ((i : ℕ) : ℝ) + 1 = ((j : ℕ) : ℝ) + 1 := mul_left_cancel₀ hε.ne' h
  exact Fin.ext (by exact_mod_cast add_right_cancel h1)

section Grid

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ → ℝ} {ε₀ δ ε : ℝ} {k : ℕ}

/-- Two different parameter points of the parallels at the levels `ε, …, kε` with the same image
lie in the windows of the two parameters of a double point of the curve. -/
private theorem IsParallelGrid.exists_window (hgrid : IsParallelGrid γ z ε₀ δ) (hε : 0 < ε)
    (hεk : ε * k ≤ ε₀) {i j : Fin k} {s t : ℝ}
    (h : parallel γ (ε * ((i : ℝ) + 1)) s = parallel γ (ε * ((j : ℝ) + 1)) t)
    (hne : ¬ SameParam i j s t) : ∃ a b, IsDoubleParam γ a b ∧ |s - a| < δ ∧ |t - b| < δ := by
  rcases hgrid.complete _ _ s t (abs_level_le hε hεk i) (abs_level_le hε hεk j) h with
    ⟨hl, m, hm⟩ | h'
  · exact absurd ⟨level_injective hε hl, m, hm⟩ hne
  · exact h'

/-- The parallels at the levels `ε, …, kε` meet transversally. -/
private theorem IsParallelGrid.transversal_parallel (hgrid : IsParallelGrid γ z ε₀ δ)
    (hε : 0 < ε) (hεk : ε * k ≤ ε₀) {i j : Fin k} {s t : ℝ}
    (h : parallel γ (ε * ((i : ℝ) + 1)) s = parallel γ (ε * ((j : ℝ) + 1)) t)
    (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ ![deriv (parallel γ (ε * ((i : ℝ) + 1))) s,
      deriv (parallel γ (ε * ((j : ℝ) + 1))) t] := by
  obtain ⟨a, b, hab, hs, ht⟩ := hgrid.exists_window hε hεk h hne
  have hpos := hgrid.planeDet_pos a b hab _ _ s t (abs_level_le hε hεk i)
    (abs_level_le hε hεk j) hs ht
  exact linearIndependent_pair_of_planeDet_ne_zero (left_ne_zero_of_mul hpos.ne')

/-- Two parameters of double points of the curve that lie within `δ` of one parameter are
equal. -/
private theorem IsParallelGrid.eq_of_abs_sub_lt (hgrid : IsParallelGrid γ z ε₀ δ)
    {a b a' b' t : ℝ} (hab : IsDoubleParam γ a b) (hab' : IsDoubleParam γ a' b')
    (h : |t - a| < δ) (h' : |t - a'| < δ) : a = a' := by
  by_contra hne
  have h1 := hgrid.separated a b a' b' hab hab' hne
  have h2 : |a - a'| ≤ |t - a'| + |t - a| := by
    have h3 : a - a' = (t - a') - (t - a) := by ring
    rw [h3]
    exact abs_sub _ _
  have h4 := hgrid.δ_pos
  linarith

end Grid

section Knot

variable {D : PlaneDiagram 1}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {z : ℝ → ℝ}
  {ε₀ δ ε : ℝ} {k : ℕ}

/-- The parallels of a knot diagram at the levels `ε, …, kε` have no triple points. -/
private theorem IsParallelGrid.no_triple_parallel (hgrid : IsParallelGrid (D 0) z ε₀ δ)
    (hε : 0 < ε) (hεk : ε * k ≤ ε₀) {i j l : Fin k} {s t u : ℝ}
    (h : parallel (D 0) (ε * ((i : ℝ) + 1)) s = parallel (D 0) (ε * ((j : ℝ) + 1)) t)
    (h' : parallel (D 0) (ε * ((j : ℝ) + 1)) t = parallel (D 0) (ε * ((l : ℝ) + 1)) u) :
    SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u := by
  by_contra hc
  rw [not_or, not_or] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨a, b, hab, hs, ht⟩ := hgrid.exists_window hε hεk h h1
  obtain ⟨a', b', hab', ht', hu'⟩ := hgrid.exists_window hε hεk h' h2
  obtain ⟨a'', b'', hab'', hs'', hu''⟩ := hgrid.exists_window hε hεk (h.trans h') h3
  have e1 : b = a' := hgrid.eq_of_abs_sub_lt hab.symm hab' ht ht'
  have e2 : a = a'' := hgrid.eq_of_abs_sub_lt hab hab'' hs hs''
  have e3 : b' = b'' := hgrid.eq_of_abs_sub_lt hab'.symm hab''.symm hu' hu''
  subst e1 e2 e3
  rcases D.no_triple (i := 0) (j := 0) (k := 0) hab.1 hab'.1 with h6 | h6 | h6
  · exact ((isDoubleParam_iff D _ _).1 hab).2 h6
  · exact ((isDoubleParam_iff D _ _).1 hab').2 h6
  · exact ((isDoubleParam_iff D _ _).1 hab'').2 h6

/-- At a common point of two parallels of the projection of a knot, at the levels `ε, …, kε`,
the two points of the knot have different heights. -/
private theorem IsParallelGrid.height_ne (hD : D.IsProjectionOf L)
    (hgrid : IsParallelGrid (D 0) (fun t => L 0 t 2) ε₀ δ) (hε : 0 < ε) (hεk : ε * k ≤ ε₀)
    {i j : Fin k} {s t : ℝ}
    (h : parallel (D 0) (ε * ((i : ℝ) + 1)) s = parallel (D 0) (ε * ((j : ℝ) + 1)) t)
    (hne : ¬ SameParam i j s t) : L 0 s 2 ≠ L 0 t 2 := by
  obtain ⟨a, b, hab, hs, ht⟩ := hgrid.exists_window hε hεk h hne
  have h1 : L 0 s 2 < L 0 t 2 ↔ L 0 a 2 < L 0 b 2 := hgrid.height a b hab s t hs ht
  have h2 : L 0 t 2 < L 0 s 2 ↔ L 0 b 2 < L 0 a 2 := hgrid.height b a hab.symm t s ht hs
  intro heq
  rcases hD.height_lt_or (i := 0) (j := 0) hab.1 ((isDoubleParam_iff D a b).1 hab).2 with
    ⟨-, h3⟩ | ⟨-, h3⟩
  · exact absurd (h2.2 h3) (by rw [heq]; exact lt_irrefl _)
  · exact absurd (h1.2 h3) (by rw [heq]; exact lt_irrefl _)

/-- At a common point of two parallels of the projection of a knot, at the levels `ε, …, kε`,
the first branch is higher than some branch that meets it there exactly if it is higher than
the second branch. -/
private theorem IsParallelGrid.exists_lt_iff (hgrid : IsParallelGrid (D 0) z ε₀ δ)
    (hε : 0 < ε) (hεk : ε * k ≤ ε₀) {i j : Fin k} {s t : ℝ}
    (h : parallel (D 0) (ε * ((i : ℝ) + 1)) s = parallel (D 0) (ε * ((j : ℝ) + 1)) t)
    (hne : ¬ SameParam i j s t) :
    (∃ (j' : Fin k) (t' : ℝ),
      parallel (D 0) (ε * ((i : ℝ) + 1)) s = parallel (D 0) (ε * ((j' : ℝ) + 1)) t' ∧
        ¬ SameParam i j' s t' ∧ L 0 t' 2 < L 0 s 2) ↔ L 0 t 2 < L 0 s 2 := by
  constructor
  · rintro ⟨j', t', h', hne', hlt⟩
    have hne₂ : ¬ SameParam j i t s := by
      rintro ⟨rfl, m, hm⟩
      exact hne ⟨rfl, -m, by push_cast; linarith⟩
    rcases hgrid.no_triple_parallel hε hεk h.symm h' with h1 | h1 | h1
    · exact absurd h1 hne₂
    · exact absurd h1 hne'
    · obtain ⟨-, m, hm⟩ := h1
      have e : L 0 t = L 0 t' := by
        have h2 : t = t' + m • (2 * Real.pi) := by
          rw [zsmul_eq_mul]
          linarith
        rw [h2, (L.periodic 0).zsmul m t']
      rw [e]
      exact hlt
  · intro hlt
    exact ⟨j, t, h, hne, hlt⟩

end Knot

/-- **The diagram of the parallels.**  Let the knot diagram `D` be the projection of the knot `L`
and let the parallels of `D` form a grid for the height function of `L` and levels up to `ε₀`.
If `k ε ≤ ε₀`, the `k` parallels of `D` at the levels `ε, 2ε, …, kε` are the curves of a plane
diagram with `k` components, which is the projection of the link of the `k` push-offs of `L` along
its horizontal normals at these levels. -/
theorem PlaneDiagram.IsProjectionOf.exists_parallelDiagram {D : PlaneDiagram 1}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsProjectionOf L) {ε₀ δ : ℝ} (hgrid : IsParallelGrid (D 0) (fun t => L 0 t 2) ε₀ δ)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε) (hεk : ε * k ≤ ε₀)
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hC : (horizontalFramed L hD.deriv_horizontal).IsPushoffCable ε C) :
    ∃ Dk : PlaneDiagram k, (∀ j t, Dk j t = parallel (D 0) (ε * ((j : ℝ) + 1)) t) ∧
      Dk.IsProjectionOf C := by
  have hz : ∀ (j : Fin k) (t : ℝ), C j t 2 = L 0 t 2 := by
    intro j t
    rw [hC j t]
    show (L 0 t + (ε * ((j : ℝ) + 1)) • leftNormal (deriv (L 0) t)) 2 = L 0 t 2
    simp
  have hshift : ∀ (i j : Fin k) (s t : ℝ),
      SameParam i j (s + 2 * Real.pi) t ↔ SameParam i j s t := by
    intro i j s t
    constructor
    · rintro ⟨rfl, m, hm⟩
      exact ⟨rfl, m - 1, by push_cast; linarith⟩
    · rintro ⟨rfl, m, hm⟩
      exact ⟨rfl, m + 1, by push_cast; linarith⟩
  refine ⟨{
    toFun := fun j => parallel (D 0) (ε * ((j : ℝ) + 1))
    contDiff' := fun j => contDiff_parallel_right (D.contDiff 0) _
    periodic' := fun j => parallel_periodic (D.periodic 0) _
    deriv_ne_zero' := fun j t => hgrid.deriv_ne_zero _ t (abs_level_le hε hεk j)
    transversal' := fun i j s t h hne => hgrid.transversal_parallel hε hεk h hne
    no_triple' := fun i j l s t u h h' => hgrid.no_triple_parallel hε hεk h h'
    IsOver := fun i s => ∃ (j : Fin k) (t : ℝ),
      parallel (D 0) (ε * ((i : ℝ) + 1)) s = parallel (D 0) (ε * ((j : ℝ) + 1)) t ∧
        ¬ SameParam i j s t ∧ L 0 t 2 < L 0 s 2
    isOver_periodic' := fun i t => by
      refine exists_congr fun j => exists_congr fun u => ?_
      rw [parallel_periodic (D.periodic 0) _ t, L.periodic 0 t, hshift]
    isOver_crossing' := fun i s ⟨j, t, h, hne, _⟩ => ⟨j, t, h, hne⟩
    isOver_xor' := fun i j s t h hne => by
      have hne' : ¬ SameParam j i t s := by
        rintro ⟨rfl, m, hm⟩
        exact hne ⟨rfl, -m, by push_cast; linarith⟩
      have hh := hgrid.height_ne hD hε hεk h hne
      rw [hgrid.exists_lt_iff hε hεk h hne, hgrid.exists_lt_iff hε hεk h.symm hne']
      constructor
      · exact fun h1 => lt_asymm h1
      · exact fun h1 => lt_of_le_of_ne (not_lt.1 h1) hh.symm }, fun j t => rfl, ?_, ?_⟩
  · intro i t
    rw [hC i t]
    show parallel (D 0) (ε * ((i : ℝ) + 1)) t =
      vertProj (L 0 t + (ε * ((i : ℝ) + 1)) • leftNormal (deriv (L 0) t))
    have h1 := hD.1 0 t
    obtain ⟨h2, h3⟩ := hD.deriv_apply 0 t
    ext m
    fin_cases m
    · simp [parallel, vertProj, h1, h2, h3]
    · simp [parallel, vertProj, h1, h2, h3]
  · intro i j s t h hne
    rw [hz, hz]
    exact hgrid.exists_lt_iff hε hεk h hne

end Diagram
