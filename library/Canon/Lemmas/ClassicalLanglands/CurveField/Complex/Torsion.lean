import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.ClassTorsion
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Division

/-!
# The torsion of the divisor classes of a complex curve field

The classes of degree zero are those of the Riemann surface of places, so `n ^ (2 g)` classes are
killed by `n`.

## Main results

* `natCard_torsion_divisorClass`.
-/

open AlgebraicSet Module

noncomputable section

namespace CurveField.Complex

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- **Torsion.** There are `n ^ (2g)` divisor classes killed by `n`. -/
theorem natCard_torsion_divisorClass {n : ℕ} (hn : n ≠ 0) :
    Nat.card {c : DivisorClass ℂ K // n • c = 0} = n ^ (2 * genus ℂ K) := by
  rw [← finrank_holomorphicOneForms_surface, ← natCard_torsion (X := Surface K) hn]
  let Q := degreeZero (Surface K) ⧸
    (principalDivisors (Surface K)).addSubgroupOf (degreeZero (Surface K))
  let ι : Q →+ DivisorClass ℂ K :=
    QuotientAddGroup.map _ (CurveField.principalDivisors ℂ K) (degreeZero (Surface K)).subtype
      fun D hD => (mem_principalDivisors_iff _).1 hD
  have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun c hc => by
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
    replace hc := (QuotientAddGroup.eq_zero_iff (N := CurveField.principalDivisors ℂ K)
      (D.1 : Place ℂ K →₀ ℤ)).1 hc
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact (mem_principalDivisors_iff _).2 hc
  let T : {c : Q // n • c = 0} → {c : DivisorClass ℂ K // n • c = 0} :=
    fun c => ⟨ι c, by rw [← map_nsmul, c.2, map_zero]⟩
  refine (Nat.card_congr (Equiv.ofBijective T
    ⟨fun a b h => Subtype.ext (hι (congrArg Subtype.val h)), fun c => ?_⟩)).symm
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective c.1
  have hDn : n • D ∈ CurveField.principalDivisors ℂ K := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hD]
    exact c.2
  obtain ⟨f, -, hf⟩ := hDn
  have hdeg : degree D = 0 := by
    have h := degree_principal (k := ℂ) f
    rw [hf, degree_nsmul] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hn)
  have hι' : ι (QuotientAddGroup.mk (⟨D, hdeg⟩ : degreeZero (Surface K))) = c.1 := hD
  refine ⟨⟨QuotientAddGroup.mk (⟨D, hdeg⟩ : degreeZero (Surface K)), hι ?_⟩, Subtype.ext hι'⟩
  rw [map_nsmul, hι', c.2, map_zero]

end CurveField.Complex
