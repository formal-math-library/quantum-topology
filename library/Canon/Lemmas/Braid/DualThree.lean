import Canon.Lemmas.Garside.LeftCanonicalForm
import Canon.Lemmas.Braid.DualSummit
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.Generators

/-!
# Left-canonical forms on three strands for the band generators

In the braid group on three strands the element `δ` is `σ 1 * σ 0`, of length two, so every
canonical factor other than `1` and `δ` is a band generator, and a pair of band generators is
left-weighted exactly when its product is not `δ`. A list of band generators without two
neighbours of product `δ` is therefore a left-canonical form, and two such lists, or two
different powers of `δ` in front of them, give different braids.

## Main results

* `Braid.DualThree.dualGarside_three`, `band_two_zero`, `dualGarside_conj_σ_zero`: the values
  of `δ`, of the band generator of the strands `2` and `0`, and of the conjugate of `σ 0` by
  `δ`.
* `Braid.DualThree.isLeftWeighted_of_ne`: band generators whose product is not `δ` form a
  left-weighted pair.
* `Braid.DualThree.isLeftCanonicalForm_of_chain`: the left-canonical form of a power of `δ`
  times a list of band generators without two neighbours of product `δ`.
* `Braid.DualThree.eq_of_eq`: such a form is determined by the braid.
-/

namespace Braid.DualThree

open Garside Garside.Summit Braid.BraidGroup

/-- For three strands `δ` is `σ 1 * σ 0`. -/
theorem dualGarside_three : dualGarside 3 = (σ 1 : BraidGroup 3) * σ 0 := by
  rw [dualGarside_eq_prod]
  simp [List.finRange]

/-- The band generator of the strands `2` and `0` is the conjugate of `σ 0` by `σ 1`. -/
theorem band_two_zero : band (2 : Fin 3) 0 = (σ 1 : BraidGroup 3) * σ 0 * (σ 1)⁻¹ := by
  simp [band, descendingSegment, List.finRange]

/-- The conjugate of `σ 0` by `δ` is the band generator of the strands `2` and `0`. -/
theorem dualGarside_conj_σ_zero :
    dualGarside 3 * (σ 0 : BraidGroup 3) * (dualGarside 3)⁻¹ = band (2 : Fin 3) 0 := by
  rw [dualGarside_three, band_two_zero]
  group

/-- The conjugate of `σ 0` by the inverse of `δ` is `σ 1`. -/
theorem dualGarside_inv_conj_σ_zero :
    (dualGarside 3)⁻¹ * (σ 0 : BraidGroup 3) * dualGarside 3 = σ 1 := by
  have hb : (σ 0 : BraidGroup 3) * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 :=
    σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl
  rw [dualGarside_three, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (σ 0) (σ 1) (σ 0), hb]
  group

theorem toAdd_exponentSum_dualGarside_three :
    Multiplicative.toAdd (exponentSum 3 (dualGarside 3)) = 2 := by
  rw [DualGarside.toAdd_exponentSum_dualGarside]
  norm_num

theorem σ_zero_ne_σ_one : (σ 0 : BraidGroup 3) ≠ σ 1 := fun h =>
  absurd (σ_injective 3 h) (by decide)

/-- The generators `σ 0` and `σ 1` of the braid group on three strands do not commute. -/
theorem σ_zero_mul_σ_one_ne : (σ 0 : BraidGroup 3) * σ 1 ≠ σ 1 * σ 0 := by
  intro h
  have := congrArg (toPerm 3) h
  simp only [map_mul, toPerm_σ] at this
  exact absurd this (by decide)

/-- A band generator on three strands is a canonical factor other than `1` and `δ`. -/
theorem mem_simples_of_mem {x : BraidGroup 3} (hx : x ∈ bandGenerators 3) :
    x ∈ simples (bandGenerators 3) (dualGarside 3) ∧ x ≠ 1 ∧ x ≠ dualGarside 3 := by
  have h := dualSummitHyp 3 (by norm_num)
  have e : Multiplicative.toAdd (exponentSum 3 x) = 1 := h.len_gen x hx
  refine ⟨⟨Submonoid.subset_closure hx, h.simple x hx⟩, ?_, ?_⟩
  · rintro rfl
    simp at e
  · rintro rfl
    rw [toAdd_exponentSum_dualGarside_three] at e
    norm_num at e

/-- On three strands a pair of band generators is left-weighted as soon as its product is not
`δ`: the only canonical factor of length two is `δ`. -/
theorem isLeftWeighted_of_ne {x y : BraidGroup 3} (hx : x ∈ bandGenerators 3)
    (hy : y ∈ bandGenerators 3) (hxy : x * y ≠ dualGarside 3) :
    IsLeftWeighted (bandGenerators 3) (dualGarside 3) x y := by
  have h := dualSummitHyp 3 (by norm_num)
  refine (h.isLeftWeighted_iff_forall_positiveLength_le (mem_simples_of_mem hx).1
    (mem_simples_of_mem hy).1).2 ?_
  intro A' B' hA' hB' heq
  have hlx : (positiveLength (bandGenerators 3) x : ℤ) = 1 := by
    rw [h.natCast_positiveLength (Submonoid.subset_closure hx)]
    exact h.len_gen x hx
  have hlA : (positiveLength (bandGenerators 3) A' : ℤ) =
      Multiplicative.toAdd (exponentSum 3 A') := h.natCast_positiveLength hA'.1
  have h0 : (0 : ℤ) ≤ Multiplicative.toAdd (exponentSum 3 (A'⁻¹ * dualGarside 3)) :=
    (h.len_nonneg hA'.2).1
  have h1 : Multiplicative.toAdd (exponentSum 3 (A'⁻¹ * dualGarside 3)) =
      Multiplicative.toAdd (exponentSum 3 A'⁻¹) +
        Multiplicative.toAdd (exponentSum 3 (dualGarside 3)) := h.len_mul A'⁻¹ (dualGarside 3)
  have h2 : Multiplicative.toAdd (exponentSum 3 A'⁻¹) =
      -Multiplicative.toAdd (exponentSum 3 A') := h.len_inv A'
  have hδ := toAdd_exponentSum_dualGarside_three
  by_contra hlt
  have hA2 : (2 : ℤ) ≤ Multiplicative.toAdd (exponentSum 3 A') := by
    have : (1 : ℤ) < positiveLength (bandGenerators 3) A' := by
      rw [← hlx]
      exact_mod_cast Nat.not_le.mp hlt
    linarith
  have hAδ : A'⁻¹ * dualGarside 3 = 1 :=
    DualGarside.eq_one_of_exponentSum_eq_zero hA'.2 (by linarith)
  have hA : A' = dualGarside 3 := by
    rw [inv_mul_eq_one] at hAδ
    exact hAδ
  have hB : B' = 1 := by
    apply DualGarside.eq_one_of_exponentSum_eq_zero hB'.1
    have e1 : Multiplicative.toAdd (exponentSum 3 (A' * B')) =
        Multiplicative.toAdd (exponentSum 3 A') + Multiplicative.toAdd (exponentSum 3 B') :=
      h.len_mul A' B'
    have e2 : Multiplicative.toAdd (exponentSum 3 (x * y)) =
        Multiplicative.toAdd (exponentSum 3 x) + Multiplicative.toAdd (exponentSum 3 y) :=
      h.len_mul x y
    have e3 : Multiplicative.toAdd (exponentSum 3 x) = 1 := h.len_gen x hx
    have e4 : Multiplicative.toAdd (exponentSum 3 y) = 1 := h.len_gen y hy
    rw [heq] at e1
    rw [hA] at e1
    linarith
  apply hxy
  rw [← heq, hA, hB, mul_one]

/-- A power of `δ` times a list of band generators on three strands in which no two neighbours
have product `δ` is a left-canonical form. -/
theorem isLeftCanonicalForm_of_chain (u : ℤ) {l : List (BraidGroup 3)}
    (hl : ∀ x ∈ l, x ∈ bandGenerators 3)
    (hc : l.IsChain fun x y => x * y ≠ dualGarside 3) :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3) (dualGarside 3 ^ u * l.prod) u l :=
  ⟨fun A hA => mem_simples_of_mem (hl A hA),
    (List.IsChain.iff_of_mem_imp fun a b ha hb =>
      ⟨fun hab => isLeftWeighted_of_ne (hl a ha) (hl b hb) hab, fun hw hab => by
        have h := dualSummitHyp 3 (by norm_num)
        have hδ : dualGarside 3 ∈ simples (bandGenerators 3) (dualGarside 3) :=
          ⟨h.delta_mem, by simp⟩
        have h1 : (1 : BraidGroup 3) ∈ simples (bandGenerators 3) (dualGarside 3) :=
          ⟨one_mem _, by simpa using h.delta_mem⟩
        have hle := (h.isLeftWeighted_iff_forall_positiveLength_le hw.1 hw.2.1).1 hw
          (dualGarside 3) 1 hδ h1 (by rw [mul_one, hab])
        have e1 : (positiveLength (bandGenerators 3) (dualGarside 3) : ℤ) = 2 := by
          rw [h.natCast_positiveLength h.delta_mem]
          exact toAdd_exponentSum_dualGarside_three
        have e2 : (positiveLength (bandGenerators 3) a : ℤ) = 1 := by
          rw [h.natCast_positiveLength (Submonoid.subset_closure (hl a ha))]
          exact h.len_gen a (hl a ha)
        have : (positiveLength (bandGenerators 3) (dualGarside 3) : ℤ) ≤
            positiveLength (bandGenerators 3) a := by exact_mod_cast hle
        linarith⟩).1 hc,
    rfl⟩

/-- Two left-canonical forms of one braid on three strands agree. -/
theorem eq_of_eq {u v : ℤ} {l m : List (BraidGroup 3)}
    (hl : ∀ x ∈ l, x ∈ bandGenerators 3) (hlc : l.IsChain fun x y => x * y ≠ dualGarside 3)
    (hm : ∀ x ∈ m, x ∈ bandGenerators 3) (hmc : m.IsChain fun x y => x * y ≠ dualGarside 3)
    (h : dualGarside 3 ^ u * l.prod = dualGarside 3 ^ v * m.prod) : u = v ∧ l = m := by
  have hyp := dualSummitHyp 3 (by norm_num)
  have h1 := isLeftCanonicalForm_of_chain u hl hlc
  have h2 := isLeftCanonicalForm_of_chain v hm hmc
  rw [← h] at h2
  have := (hyp.existsUnique_isLeftCanonicalForm (dualGarside 3 ^ u * l.prod)).unique
    (y₁ := (u, l)) (y₂ := (v, m)) h1 h2
  exact Prod.mk.inj this

end Braid.DualThree
