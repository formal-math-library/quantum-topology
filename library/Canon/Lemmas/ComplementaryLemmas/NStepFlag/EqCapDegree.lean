import Canon.Lemmas.ComplementaryLemmas.NStepFlag.CapDegree
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.EqCap
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.EqCrossingDegree

/-!
# The degrees of the equivariant caps
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag

variable {r : ℕ}

/-- A map of equivariant right modules to the equivariant ring of a flag that takes the monomials in
the lines to homogeneous classes has a degree. -/
theorem map_mem_eqCohomDeg {k : DimSeq r} {s s' : ℤˣ × Fin r}
    {f : (eqIterated k [s, s']).1 →+ EqCohomology k}
    (hf : ∀ b x, f ((eqIterated k [s, s']).2.2 b * x) = b * f x) {δ : ℤ}
    (hv : (signedAction [s, s'] k).isSome → ∀ a b : ℕ,
      f (eqStrandDiagram k [s, s'] [(a, 1), (b, 1)]) ∈ eqCohomDeg k (2 * a + 2 * b + δ))
    {d : ℤ} {x : (eqIterated k [s, s']).1} (hx : x ∈ eqIteratedDeg k [s, s'] d) :
    f x ∈ eqCohomDeg k (d + δ) := by
  by_cases hs : IsValid k ∧ (signedAction [s, s'] k).isSome
  · refine (AddSubgroup.closure_le (K := (eqCohomDeg k (d + δ)).comap f)).2 ?_
      (mem_closure_of_mem_eqIteratedDeg hs.1 hs.2 hx)
    rintro _ ⟨a, c, b, hb, rfl⟩
    have := SetLike.mul_mem_graded (A := deg (eqRelations k)) hb (hv hs.2 a c)
    rw [← hf, show d - 2 * a - 2 * c + (2 * a + 2 * c + δ) = d + δ by ring] at this
    exact this
  · have := subsingleton_eqIterated (not_and_or.1 hs)
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

/-- The values of an equivariant cap are homogeneous. -/
theorem eqCapValue_mem {k : DimSeq r} (hk : IsValid k) (i : Fin r) (cw : Bool) (a : ℕ) :
    eqCapValue k i cw a ∈ eqCohomDeg k (2 * a + (2 - 2 * blockSize k (cupBlock i !cw))) := by
  rw [eqCapValue_eq hk]
  exact segre_mem (A := deg (eqRelations k)) ((isHomogeneous_series _).of_mul_eq_one
    ((isFlagRing_eqCohomology k hk).const _) (series_mul_eqDualGen k _)) _ _

/-- **The equivariant cap has a degree**: it lowers degrees by twice the dimension of the projective
bundle of lines over which it integrates. -/
theorem eqCapImage_mem {k : DimSeq r} {i : Fin r} {cw : Bool} (c : EqCapImage k i cw) {d : ℤ}
    {x : (eqIterated k (cupWord i cw)).1} (hx : x ∈ eqIteratedDeg k (cupWord i cw) d) :
    c.toHom x ∈ eqCohomDeg k (d + (2 - 2 * blockSize k (cupBlock i !cw))) := by
  by_cases hk : IsValid k
  · have hv (a b : ℕ) : c.toHom (eqStrandDiagram k (cupWord i cw) [(a, 1), (b, 1)]) ∈
        eqCohomDeg k (2 * a + 2 * b + (2 - 2 * blockSize k (cupBlock i !cw))) := by
      rw [c.apply_xi, ← mul_add, ← Nat.cast_add]
      exact eqCapValue_mem hk i cw (a + b)
    cases cw <;> exact map_mem_eqCohomDeg c.isBimod.2 (fun _ => hv) hx
  · have := subsingleton_eqCohomology hk
    rw [Subsingleton.elim (α := EqCohomology k) (c.toHom x) 0]
    exact zero_mem _

/-- **The equivariant cap is unique**: it is determined by its values on the monomials in the
lines. -/
theorem subsingleton_eqCapImage (k : DimSeq r) (i : Fin r) (cw : Bool) :
    Subsingleton (EqCapImage k i cw) := by
  refine ⟨fun c c' => ?_⟩
  have h : c.toHom = c'.toHom := by
    cases cw <;> exact ext_eqStrandDiagram (T := EqCohomology k) (ρ := RingHom.id _) c.isBimod.2
      c'.isBimod.2 fun _ a b => (c.apply_xi a b).trans (c'.apply_xi a b).symm
  cases c
  cases c'
  congr

end ComplementaryLemmas.NStepFlag
