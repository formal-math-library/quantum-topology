/-
The two resolutions of the crossed arcs are different classes of curve diagrams.
-/
import Canon.Lemmas.CurveDiagram.HomotopicTrans
import Canon.Lemmas.CurveDiagram.ResolvedArcs

/-!
# The two resolutions of the crossed arcs are not ambient isotopic

An ambient isotopy of a marked surface fixes the marked points, and a change of the parameter of
an arc maps the two ends of the unit interval to its two ends.  So ambient isotopic curve
diagrams have the same set of unordered pairs of ends of their arcs.

* `CurveDiagram.endPairs` : the set of the unordered pairs of the two ends of the arcs of a
  curve diagram.
* `CurveDiagram.AmbientIsotopic.endPairs_eq`, `CurveDiagram.endPairs_eq_of_eqvGen` : it is the
  same for ambient isotopic diagrams, and for diagrams joined by a chain of ambient isotopies.
* `CurveDiagram.endPairs_resolvedArcs` : the resolution of the crossed arcs in the direction `u`
  joins `1` to `u` and `-1` to `-u`.
* `CurveDiagram.quot_mk_resolvedArcs_ne` : the resolutions in the directions `i` and `-i` are
  different classes up to ambient isotopy.
* `CurveDiagram.exists_isotopy_resolvedArcs` : an isotopy of the plane which moves the marked
  points, ending with a quarter turn, carries the first of these resolutions to the second.
-/

open Set
open scoped Manifold

namespace CurveDiagram

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- The set of the unordered pairs of the two ends of the arcs of a curve diagram. -/
def endPairs (D : CurveDiagram I S P) : Set (Sym2 S) :=
  range fun i : Fin D.nA ↦ s(D.path (.inl i) 0, D.path (.inl i) 1)

/-- Ambient isotopic diagrams have the same pairs of ends of arcs: the isotopy fixes the marked
points, where the arcs end, and the change of the parameter of an arc keeps or swaps the two
ends of the unit interval. -/
theorem AmbientIsotopic.endPairs_eq (h : D.AmbientIsotopic D') : D.endPairs = D'.endPairs := by
  obtain ⟨φ, -, -, hfix, σA, σL, hρ⟩ := h
  have key : ∀ i : Fin D.nA, s(D.path (.inl i) 0, D.path (.inl i) 1) =
      s(D'.path (.inl (σA i)) 0, D'.path (.inl (σA i)) 1) := fun i ↦ by
    obtain ⟨ρ, hdom, -, hpath⟩ := hρ (.inl i)
    have hdom' : ρ '' Icc (0 : ℝ) 1 = Icc 0 1 := hdom
    have e0 : φ 1 (D.path (.inl i) 0) = D'.path (.inl (σA i)) (ρ 0) :=
      hpath 0 (left_mem_Icc.2 zero_le_one)
    have e1 : φ 1 (D.path (.inl i) 1) = D'.path (.inl (σA i)) (ρ 1) :=
      hpath 1 (right_mem_Icc.2 zero_le_one)
    rw [hfix 1 _ (D.end_mem i).1] at e0
    rw [hfix 1 _ (D.end_mem i).2] at e1
    have hne : ρ 0 ≠ ρ 1 := fun h01 ↦ zero_ne_one (ρ.injective h01)
    rcases eq_zero_or_one_of_image_Icc ρ hdom' (Or.inl rfl) with h0 | h0 <;>
      rcases eq_zero_or_one_of_image_Icc ρ hdom' (Or.inr rfl) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [e0, e1, h0, h1]
    · rw [e0, e1, h0, h1, Sym2.eq_swap]
    · exact absurd (h0.trans h1.symm) hne
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σA i, (key i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σA.symm i, (key (σA.symm i)).trans (by rw [Equiv.apply_symm_apply])⟩

/-- Diagrams joined by a chain of ambient isotopies, in either direction, have the same pairs
of ends of arcs. -/
theorem endPairs_eq_of_eqvGen (h : Relation.EqvGen AmbientIsotopic D D') :
    D.endPairs = D'.endPairs := by
  induction h with
  | rel _ _ h => exact h.endPairs_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end Invariant

open Complex

/-- A quarter turn carries a point of the turn from `1` to `i` to the opposite of a point of
the turn from `1` to `-i`, run backwards. -/
theorem I_mul_resolvedPoint (t : ℝ) : I * resolvedPoint I t = -resolvedPoint (-I) (-t) := by
  simp only [resolvedPoint, neg_neg, mul_add, mul_neg]
  linear_combination (turnProfile t : ℂ) * I_mul_I

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- The resolution of the crossed arcs in the direction `u` joins the marked point `1` to `u`
and the marked point `-1` to `-u`. -/
theorem endPairs_resolvedArcs (u : ℂ) (hu : u = I ∨ u = -I) :
    (resolvedArcs u hu).endPairs = {s(1, u), s(-1, -u)} := by
  have key : ∀ j : Fin 2,
      s((resolvedArcs u hu).path (.inl j) 0, (resolvedArcs u hu).path (.inl j) 1) =
        s((-1) ^ (j : ℕ), (-1) ^ (j : ℕ) * u) := fun j ↦ by
    have e0 : (resolvedArcs u hu).path (.inl j) 0 = (-1) ^ (j : ℕ) := by
      change resolvedPath u (.inl j) 0 = _
      rw [resolvedPath_inl, mul_zero, zero_sub, resolvedPoint_neg_two, mul_one]
    have e1 : (resolvedArcs u hu).path (.inl j) 1 = (-1) ^ (j : ℕ) * u := by
      change resolvedPath u (.inl j) 1 = _
      rw [resolvedPath_inl, mul_one, show (4 : ℝ) - 2 = 2 by norm_num, resolvedPoint_two]
    rw [e0, e1]
  calc (resolvedArcs u hu).endPairs
      = range fun j : Fin 2 ↦ s((-1 : ℂ) ^ (j : ℕ), (-1) ^ (j : ℕ) * u) :=
        congrArg range (funext key)
    _ = {s(1, u), s(-1, -u)} := by
        ext p
        simp [Fin.exists_fin_two, eq_comm]

/-- The two resolutions are not ambient isotopic: one joins the mark `1` to the mark `i`, the
other to the mark `-i`, and an ambient isotopy fixes the marks. -/
theorem quot_mk_resolvedArcs_ne :
    (Quot.mk _ (resolvedArcs I (Or.inl rfl)) :
        AmbientClass 𝓘(ℝ, ℂ) ℂ ({1, -1, I, -I} : Finset ℂ)) ≠
      Quot.mk _ (resolvedArcs (-I) (Or.inr rfl)) := by
  intro h
  have h1 := endPairs_eq_of_eqvGen (Quot.eqvGen_exact h)
  rw [endPairs_resolvedArcs, endPairs_resolvedArcs] at h1
  have h2 : s((1 : ℂ), I) ∈ ({s(1, -I), s(-1, - -I)} : Set (Sym2 ℂ)) := h1 ▸ mem_insert _ _
  norm_num [Complex.ext_iff] at h2

/-- Without the condition on the marked points the two resolutions would be ambient isotopic:
the multiplications by the numbers `(1 - t) + t i`, for `t` in the unit interval, form an
isotopy of the plane from the identity to the quarter turn, and the quarter turn carries the
resolution in the direction `i` to the resolution in the direction `-i`, with its two arcs
exchanged and run backwards. This isotopy moves the four marked points. -/
theorem exists_isotopy_resolvedArcs :
    ∃ h : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ ↦ h p.1 p.2) ∧
      h 0 = Homeomorph.refl ℂ ∧
        (resolvedArcs I (Or.inl rfl)).IsReparam
          (fun c s ↦ h 1 ((resolvedArcs I (Or.inl rfl)).path c s))
          (resolvedArcs (-I) (Or.inr rfl)) := by
  have hc : ∀ t : unitInterval, ((1 - (t : ℝ) : ℝ) : ℂ) + (t : ℝ) * I ≠ 0 := fun t h0 ↦ by
    have h1 := congrArg re h0
    have h2 := congrArg im h0
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, zero_re] at h1
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add,
      zero_im] at h2
    linarith
  have hsw : ∀ j : Fin 2,
      (-1 : ℂ) ^ ((Equiv.swap (0 : Fin 2) 1 j : Fin 2) : ℕ) = -(-1 : ℂ) ^ (j : ℕ) := by
    rw [Fin.forall_fin_two]
    simp
  refine ⟨fun t ↦ Homeomorph.mulLeft₀ _ (hc t), ?_, ?_,
    (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Fin 2 ≃ Fin 2), Equiv.refl _, ?_⟩
  · change Continuous fun p : unitInterval × ℂ ↦ (((1 - (p.1 : ℝ) : ℝ) : ℂ) + (p.1 : ℝ) * I) * p.2
    fun_prop
  · ext z
    change (((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) + ((0 : unitInterval) : ℝ) * I) * z = z
    simp
  · rintro (j | j)
    swap
    · exact j.elim0
    refine ⟨Homeomorph.subLeft (1 : ℝ), ?_, fun _ ↦ Or.inr fun s ↦ ?_, fun s _ ↦ ?_⟩
    · ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
      · intro hx
        exact ⟨1 - x, ⟨sub_nonneg.2 hx.2, sub_le_self 1 hx.1⟩, sub_sub_cancel 1 x⟩
    · change 1 - (s + 1) = 1 - s - 1
      ring
    · change (((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) + ((1 : unitInterval) : ℝ) * I) *
          ((-1 : ℂ) ^ (j : ℕ) * resolvedPoint I (4 * s - 2)) =
        (-1 : ℂ) ^ ((Equiv.swap (0 : Fin 2) 1 j : Fin 2) : ℕ) *
          resolvedPoint (-I) (4 * (1 - s) - 2)
      have hs : 4 * (1 - s) - 2 = -(4 * s - 2) := by ring
      rw [Set.Icc.coe_one, sub_self, ofReal_zero, zero_add, ofReal_one, one_mul, mul_left_comm,
        I_mul_resolvedPoint, hs, hsw j]
      ring

end CurveDiagram
