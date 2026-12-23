import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Cap
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.CrossingDegree

/-!
# The degrees of the caps
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag

section Ring

variable {S : Type*} [CommRing S] {A : ℤ → AddSubgroup S} [SetLike.GradedMonoid A]

/-- The inverse of a homogeneous series is homogeneous. -/
theorem IsHomogeneous.of_mul_eq_one {c w : PowerSeries S} (hc : IsHomogeneous A c)
    (h₀ : PowerSeries.constantCoeff c = 1) (hw : c * w = 1) : IsHomogeneous A w := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have h := isHomogeneous_one (A := A) a
    rw [← hw, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j => PowerSeries.coeff i c * PowerSeries.coeff j w, Finset.sum_range_succ',
      Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, h₀, one_mul] at h
    refine (add_mem_cancel_left (sum_mem fun i hi => ?_)).1 h
    rw [Finset.mem_range] at hi
    have := SetLike.mul_mem_graded (hc (i + 1)) (ih (a - (i + 1)) (by omega))
    rwa [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)] at this

/-- The integral of a power of a line is homogeneous. -/
theorem segre_mem {w : PowerSeries S} (hw : IsHomogeneous A w) (n a : ℕ) :
    segre n w a ∈ A (2 * a + (2 - 2 * n)) := by
  rw [segre]
  split_ifs with h
  · exact zero_mem _
  · have h₁ : (-1 : S) ^ (a + 1 - n) ∈ A 0 := by
      have := SetLike.pow_mem_graded (a + 1 - n) (neg_mem (SetLike.one_mem_graded A))
      rwa [smul_zero] at this
    have := SetLike.mul_mem_graded h₁ (hw (a + 1 - n))
    rwa [zero_add, show (2 * ((a + 1 - n : ℕ) : ℤ)) = 2 * a + (2 - 2 * n) by omega] at this

end Ring

variable {r : ℕ}

/-- A map of right modules to the ring of a flag that takes the monomials in the lines to
homogeneous classes has a degree. -/
theorem map_mem_cohomDeg {k : DimSeq r} {s s' : ℤˣ × Fin r}
    {f : (iterated k [s, s']).1 →+ Cohomology k}
    (hf : ∀ b x, f ((iterated k [s, s']).2.2 b * x) = b * f x) {δ : ℤ}
    (hv : (signedAction [s, s'] k).isSome → ∀ a b : ℕ,
      f (strandDiagram k [s, s'] [(a, 1), (b, 1)]) ∈ cohomDeg k (2 * a + 2 * b + δ))
    {d : ℤ} {x : (iterated k [s, s']).1} (hx : x ∈ iteratedDeg k [s, s'] d) :
    f x ∈ cohomDeg k (d + δ) := by
  by_cases hs : IsValid k ∧ (signedAction [s, s'] k).isSome
  · refine (AddSubgroup.closure_le (K := (cohomDeg k (d + δ)).comap f)).2 ?_
      (mem_closure_of_mem_iteratedDeg hs.1 hs.2 hx)
    rintro _ ⟨a, c, b, hb, rfl⟩
    have := SetLike.mul_mem_graded (A := deg (relations k)) hb (hv hs.2 a c)
    rw [← hf, show d - 2 * a - 2 * c + (2 * a + 2 * c + δ) = d + δ by ring] at this
    exact this
  · have := subsingleton_iterated (not_and_or.1 hs)
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

/-- The values of a cap are homogeneous. -/
theorem capValue_mem {k : DimSeq r} (hk : IsValid k) (i : Fin r) (cw : Bool) (a : ℕ) :
    capValue k i cw a ∈ cohomDeg k (2 * a + (2 - 2 * blockSize k (cupBlock i !cw))) := by
  rw [capValue_eq hk]
  exact segre_mem (A := deg (relations k)) ((isHomogeneous_series _).of_mul_eq_one
    ((isFlagRing_cohomology k hk).const _) (series_mul_dualGen hk _)) _ _

/-- **The cap has a degree**: it lowers degrees by twice the dimension of the projective bundle of
lines over which it integrates. -/
theorem capImage_mem {k : DimSeq r} {i : Fin r} {cw : Bool} (c : CapImage k i cw) {d : ℤ}
    {x : (iterated k (cupWord i cw)).1} (hx : x ∈ iteratedDeg k (cupWord i cw) d) :
    c.toHom x ∈ cohomDeg k (d + (2 - 2 * blockSize k (cupBlock i !cw))) := by
  by_cases hk : IsValid k
  · have hv (a b : ℕ) : c.toHom (strandDiagram k (cupWord i cw) [(a, 1), (b, 1)]) ∈
        cohomDeg k (2 * a + 2 * b + (2 - 2 * blockSize k (cupBlock i !cw))) := by
      rw [c.apply_xi, ← mul_add, ← Nat.cast_add]
      exact capValue_mem hk i cw (a + b)
    cases cw <;> exact map_mem_cohomDeg c.isBimod.2 (fun _ => hv) hx
  · have := subsingleton_cohomology hk
    rw [Subsingleton.elim (α := Cohomology k) (c.toHom x) 0]
    exact zero_mem _

/-- **The cap is unique**: a cap is determined by its values on the monomials in the lines. -/
theorem subsingleton_capImage (k : DimSeq r) (i : Fin r) (cw : Bool) :
    Subsingleton (CapImage k i cw) := by
  refine ⟨fun c c' => ?_⟩
  have h : c.toHom = c'.toHom := by
    cases cw <;> exact ext_strandDiagram (T := Cohomology k) (ρ := RingHom.id _) c.isBimod.2
      c'.isBimod.2 fun _ a b => (c.apply_xi a b).trans (c'.apply_xi a b).symm
  cases c
  cases c'
  congr

end ComplementaryLemmas.NStepFlag
