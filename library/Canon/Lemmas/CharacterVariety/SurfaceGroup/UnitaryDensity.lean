/-
Unitary representations of a closed surface group of genus at least two are dense.
-/
import Canon.Lemmas.CharacterVariety.UnitaryHandle
import Canon.Lemmas.CharacterVariety.SurfaceGroup.GenericVanishing
import Canon.Lemmas.CharacterVariety.SurfaceGroup.TraceWords
import Canon.Lemmas.CharacterVariety.SurfaceGroup.UnitaryDensityLowGenus

/-!
# Unitary representations of a closed surface group are dense

For the fundamental group `Γ_g = ⟨a_i, b_i | ∏ [a_i, b_i]⟩` of the closed oriented surface of
genus `g ≥ 2`, a trace function on the representations in `SL₂(ℂ)` which vanishes at the
representations in `SU(2)` is zero: restriction to the unitary representations is injective on
the algebra of trace functions.

A trace function is a linear combination of traces of words, the value at the representations
of a polynomial `p` in the entries of the matrices of the generators.  At a representation with
a handle `(a_i, b_i)` that does not commute, `p` vanishes by the chart of the handle
(`CharacterVariety.sum_trace_listMatrix_eq_zero_of_not_commute`); such representations meet
every component of the variety of representations
(`CharacterVariety.eval_eq_zero_of_forall_not_commute`), so `p` vanishes at all representations.
-/

open Matrix

namespace CharacterVariety

open Surface (surfaceRelator)

/-- The value at a point of the trace of the matrix of a word in the generic matrices. -/
theorem eval_trace_relatorMatrix {α : Type*} [DecidableEq α] (x : α × Fin 2 × Fin 2 → ℂ)
    (w : FreeGroup α) :
    MvPolynomial.eval x (relatorMatrix ℂ w).trace =
      (listMatrix (pointMatrix x) w.toWord).trace := by
  rw [← map_eval_relatorMatrix, trace_fin_two, trace_fin_two, map_add]
  rfl

/-- **Unitary representations of a closed surface group are dense.**  For `g ≥ 2`, a trace
function on the representations of the surface group of genus `g` in `SL₂(ℂ)` which vanishes
at the representations in `SU(2)` is zero. -/
theorem eq_zero_of_forall_unitary_eq_zero_surfaceRelator (g : ℕ) (hg : 2 ≤ g)
    {f : (PresentedGroup {surfaceRelator g} →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
      (PresentedGroup {surfaceRelator g}))
    (h : ∀ u : PresentedGroup {surfaceRelator g} →* specialUnitaryGroup (Fin 2) ℂ,
      f (specialUnitaryGroup.toSpecialLinearGroup.comp u) = 0) : f = 0 := by
  obtain ⟨n, c, w, hfw⟩ := exists_sum_trace_listMatrix_of_mem_traceAlgebra _ hf
  set p : MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) ℂ :=
    ∑ k, MvPolynomial.C (c k) * (relatorMatrix ℂ (w k)).trace with hp
  have hev : ∀ x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ, MvPolynomial.eval x p =
      ∑ k, c k * (listMatrix (pointMatrix x) (w k).toWord).trace := by
    intro x
    rw [hp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, MvPolynomial.eval_C, eval_trace_relatorMatrix]
  have hgen : ∀ x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ,
      (∀ i, MvPolynomial.eval x (surfaceEquations ℂ g i) = 0) →
      (∃ i : Fin g, pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) ≠
        pointMatrix x (Sum.inr i) * pointMatrix x (Sum.inl i)) →
      MvPolynomial.eval x p = 0 := by
    rintro x hx ⟨i, hi⟩
    obtain ⟨hdet, hrel⟩ := (forall_eval_surfaceEquations_iff x).1 hx
    obtain ⟨R₁, R₂, hR₁, hR₂, hsplit⟩ := exists_listMatrix_surfaceRelator_split i
    rw [hev]
    refine sum_trace_listMatrix_eq_zero_of_not_commute (a₀ := Sum.inl i) (b₀ := Sum.inr i)
      Sum.inl_ne_inr R₁ R₂ hR₁ hR₂ c (fun k => (w k).toWord) (fun U hU => ?_)
      (fun a => ⟨pointMatrix x a, hdet a⟩) ?_ hi
    · rw [← hsplit fun a => (U a).1] at hU
      obtain ⟨u, hu⟩ := exists_unitaryRep_of_listMatrix_surfaceRelator U hU
      have h1 := h u
      rw [hfw] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 3
      funext a
      rw [← hu a]
      rfl
    · rw [← hsplit fun a => pointMatrix x a]
      exact hrel
  funext ρ
  set x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ :=
    fun q => (ρ (PresentedGroup.of q.1)).1 q.2.1 q.2.2 with hx
  have hpt : pointMatrix x = fun a => (ρ (PresentedGroup.of a)).1 := by
    funext a
    ext i j
    rfl
  have hzero : ∀ i, MvPolynomial.eval x (surfaceEquations ℂ g i) = 0 := by
    rw [forall_eval_surfaceEquations_iff, hpt]
    refine ⟨fun a => (ρ (PresentedGroup.of a)).2, ?_⟩
    rw [← coe_apply_mk_eq_listMatrix, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
    rfl
  have key := eval_eq_zero_of_forall_not_commute g hg p hgen x hzero
  rw [hev, hpt, ← hfw] at key
  exact key

/-- Unitary representations of the surface group of genus `g ≥ 2` are dense: restriction to the
unitary representations is injective on the trace functions. -/
theorem injOn_unitaryRestriction_traceAlgebra_surfaceRelator_of_two_le (g : ℕ) (hg : 2 ≤ g) :
    Set.InjOn (unitaryRestriction (PresentedGroup {surfaceRelator g}))
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (PresentedGroup {surfaceRelator g})) :=
  injOn_unitaryRestriction_traceAlgebra_of_forall_eq_zero fun _ hf h =>
    eq_zero_of_forall_unitary_eq_zero_surfaceRelator g hg hf h

end CharacterVariety
