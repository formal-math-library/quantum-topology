/-
The quantum group of a simple Lie algebra has relatively prime symmetrizers.
-/
import Canon.Bridge.Proofs.Lie.DefiningForm
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.RootSystem.Normalization

/-!
# The relatively prime symmetrizers of a simple Lie algebra

The quantum group of a simple Lie algebra `𝔤` with the Cartan matrix `a` is written with the
relatively prime positive integers `d i` for which `d i * a i j = d j * a j i`.  This file proves
that there is exactly one such family, and that the Cartan datum of a defining form,
`QuantumGroup.IsDefiningForm`, is the one with these symmetrizers: every simple Lie algebra with
Chevalley generators has exactly one such datum and exactly one such form.

## Main results

* `Checks.DefiningForm.existsUnique_symmetrizer`: the relatively prime symmetrizers.
* `Checks.DefiningForm.isDefiningForm_iff`: a defining form belongs to relatively prime
  symmetrizers and has the values `(α_i, α_j) = d i * a i j` on the simple roots.
* `Checks.DefiningForm.existsUnique_isDefiningForm`: there is one datum with one defining form.
-/

open LieAlgebra QuantumGroup

namespace Checks.DefiningForm

variable {ι K g : Type*} [Fintype ι] [Field K] [IsAlgClosed K] [CharZero K] [LieRing g]
  [LieAlgebra K g] [FiniteDimensional K g] [IsSimple K g] {H : LieSubalgebra K g}

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K g] in
/-- A simple Lie algebra has a Chevalley generator. -/
theorem nonempty (b : LieAlgebra.Basis ι H) : Nonempty ι := by
  by_contra hc
  have : IsEmpty ι := not_nonempty_iff.1 hc
  have hle : LieSubalgebra.lieSpan K g (Set.range b.e ∪ Set.range b.f) ≤ ⊥ :=
    LieSubalgebra.lieSpan_le.2 (by simp [Set.range_eq_empty])
  rw [b.span_ef] at hle
  exact IsSimple.non_abelian (R := K) (L := g) ⟨fun x y => by
    rw [(LieSubalgebra.mem_bot x).1 (hle (LieSubalgebra.mem_top x)), zero_lie]⟩

variable {b : LieAlgebra.Basis ι H} {C : CartanDatum ι} {B : LinearMap.BilinForm K g}

/-- For a datum with the Cartan matrix of a simple Lie algebra the symmetrizers are relatively
prime exactly when one of them is `1`. -/
theorem gcd_eq_one_iff (hC : ∀ i j, C.cartan i j = b.A j i) :
    Finset.univ.gcd C.d = 1 ↔ ∃ i, C.d i = 1 := by
  have := nonempty b
  constructor
  · intro h
    obtain ⟨C', m, hm, -, -, i, hi⟩ := CartanDatum.exists_isMultiple_isSimple
      (Bridge.SimpleLie.isFiniteType b hC) (Bridge.SimpleLie.isIndecomposable b hC)
    have h1 : m ∣ Finset.univ.gcd C.d := Finset.dvd_gcd fun j _ => ⟨C'.d j, hm.d_eq j⟩
    exact ⟨i, by rw [hm.d_eq, hi, mul_one, ← Nat.dvd_one, ← h]; exact h1⟩
  · rintro ⟨i, hi⟩
    exact Nat.dvd_one.1 (hi ▸ Finset.gcd_dvd (f := C.d) (Finset.mem_univ i))

/-- **Relatively prime symmetrizers.** For the Cartan matrix `a i j = α_j(h_i)` of a simple Lie
algebra exactly one family of relatively prime positive integers satisfies
`d i * a i j = d j * a j i`. -/
theorem existsUnique_symmetrizer (b : LieAlgebra.Basis ι H) :
    ∃! d : ι → ℕ, (∀ i, 0 < d i) ∧ Finset.univ.gcd d = 1 ∧
      ∀ i j, (d i : ℤ) * b.A j i = d j * b.A i j := by
  have := nonempty b
  obtain ⟨C, B, hC, -, -, -, -, -, i₀, hi₀⟩ := Bridge.SimpleLie.exists_isDefiningForm_of_basis b
  have hsymmC : ∀ i j, (C.d i : ℤ) * b.A j i = C.d j * b.A i j := fun i j => by
    rw [← hC, ← hC]
    exact C.symm i j
  refine ⟨C.d, ⟨C.d_pos, (gcd_eq_one_iff hC).2 ⟨i₀, hi₀⟩, hsymmC⟩, ?_⟩
  rintro d ⟨hd, hgcd, hsymm⟩
  have hall : ∀ i, d i = d i₀ * C.d i := fun i =>
    Bridge.SimpleLie.forall_of_A_ne_zero b (fun i => d i = d i₀ * C.d i) (i := i₀)
      (by rw [hi₀, mul_one]) fun i j hi hne => by
        have h1 := hsymmC i j
        have h2 := hsymm i j
        have h3 : (C.d i : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (C.d_pos i).ne'
        have h4 : b.A i j ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at h1
          exact (mul_ne_zero h3 hne) h1
        have h5 : (d i : ℤ) = d i₀ * C.d i := by exact_mod_cast hi
        have h6 : (d j : ℤ) = d i₀ * C.d j := by
          refine mul_right_cancel₀ h4 ?_
          rw [← h2, h5]
          linear_combination (d i₀ : ℤ) * h1
        exact_mod_cast h6
  have h1 : d i₀ = 1 := Nat.dvd_one.1 (hgcd ▸ Finset.dvd_gcd fun i _ => ⟨C.d i, hall i⟩)
  exact funext fun i => by rw [hall, h1, one_mul]

/-- **The defining form and the relatively prime symmetrizers.** `B` is a defining form of the
Cartan datum `C` exactly when `C` has the Cartan matrix `a` of the Chevalley generators and
relatively prime symmetrizers `d i`, and `B` is a symmetric invariant form for which the simple
roots have the inner products `(α_i, α_j) = d i * a i j`. -/
theorem isDefiningForm_iff :
    IsDefiningForm b C B ↔
      (∀ i j, C.cartan i j = b.A j i) ∧ Finset.univ.gcd C.d = 1 ∧ B.IsSymm ∧ B.lieInvariant g ∧
        ∀ i j, H.dualForm B (b.baseSupp i) (b.baseSupp j) = C.d i * C.cartan i j := by
  constructor
  · intro h
    exact ⟨h.1, (gcd_eq_one_iff h.1).2 h.2.2.2.2.2.2, h.2.2.1, h.2.2.2.1,
      Bridge.SimpleLie.dualForm_baseSupp b h⟩
  · rintro ⟨hC, hgcd, hsymm, hinv, hform⟩
    obtain ⟨i, hi⟩ := (gcd_eq_one_iff hC).1 hgcd
    have hd : ∀ i, (C.d i : K) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
    have hself : ∀ i, H.dualForm B (b.baseSupp i) (b.baseSupp i) = 2 * C.d i := fun i => by
      rw [hform, C.cartan_diag, mul_comm]
      norm_num
    refine ⟨hC, b.isRootBase, hsymm, hinv, ?_, fun i j => ⟨hself i, ?_⟩, i, hi⟩
    · let I : LieIdeal K g :=
        { LinearMap.ker B with
          lie_mem := fun {x m} hm => LinearMap.mem_ker.2 (LinearMap.ext fun y => by
            have hm' : B m = 0 := hm
            rw [hinv x m y, hm', LinearMap.zero_apply, neg_zero]
            rfl) }
      have hbij := H.bijective_of_dualForm_ne_zero (B := B) fun e => by
        have h1 := hself i
        rw [e, hi] at h1
        norm_num at h1
      rcases IsSimple.eq_bot_or_eq_top I with e | e
      · refine hsymm.isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_
        have hx' : x ∈ I := LinearMap.mem_ker.2 (LinearMap.ext hx)
        exact (LieSubmodule.mem_bot x).1 (e ▸ hx')
      · have hx : b.f i ∈ I := e ▸ LieSubmodule.mem_top _
        exact absurd (LinearMap.congr_fun (LinearMap.mem_ker.1 hx) (b.e i))
          (b.apply_f_e_ne_zero_of_bijective hinv hbij i)
    · rw [hself, hform]
      have := hd i
      field_simp

/-- **One datum and one form.** Chevalley generators of a simple Lie algebra have exactly one Cartan
datum with a defining form, and the form is unique as well. -/
theorem existsUnique_isDefiningForm (b : LieAlgebra.Basis ι H) :
    ∃! p : CartanDatum ι × LinearMap.BilinForm K g, IsDefiningForm b p.1 p.2 := by
  have := nonempty b
  have : H.IsCartanSubalgebra := b.isCartanSubalgebra
  obtain ⟨C, B, h⟩ := Bridge.SimpleLie.exists_isDefiningForm_of_basis b
  refine ⟨(C, B), h, ?_⟩
  rintro ⟨C', B'⟩ h'
  have hdata {C : CartanDatum ι} {B : LinearMap.BilinForm K g} (h : IsDefiningForm b C B) :
      (∀ i, 0 < C.d i) ∧ Finset.univ.gcd C.d = 1 ∧
        ∀ i j, (C.d i : ℤ) * b.A j i = C.d j * b.A i j :=
    ⟨C.d_pos, (gcd_eq_one_iff h.1).2 h.2.2.2.2.2.2, fun i j => by
      rw [← h.1, ← h.1]
      exact C.symm i j⟩
  have hd : C'.d = C.d := (existsUnique_symmetrizer b).unique (hdata h') (hdata h)
  have hcart : C'.cartan = C.cartan := Matrix.ext fun i j => (h'.1 i j).trans (h.1 i j).symm
  have hCC : C' = C := by
    cases C
    cases C'
    subst hd hcart
    rfl
  subst hCC
  obtain ⟨i, hi⟩ := h.2.2.2.2.2.2
  have hval {B : LinearMap.BilinForm K g} (h : IsDefiningForm b C' B) :
      B (b.f i) (b.e i) = 1 := by
    have h1 := Bridge.SimpleLie.dualForm_baseSupp b h i i
    have hc := b.apply_f_e_ne_zero_of_bijective h.2.2.2.1 (H.bijective_of_dualForm_ne_zero
      fun e => by rw [e, hi, C'.cartan_diag] at h1; norm_num at h1)
    rw [b.dualForm_baseSupp_of_lieInvariant h.2.2.2.1 hc, ← h.1, C'.cartan_diag, hi,
      div_eq_iff (hc i)] at h1
    push_cast at h1
    linear_combination -h1 / 2
  obtain ⟨c, -, hcB⟩ := IsSimple.exists_eq_mul_killingForm h.2.2.2.2.1 h.2.2.2.1
  obtain ⟨c', -, hcB'⟩ := IsSimple.exists_eq_mul_killingForm h'.2.2.2.2.1 h'.2.2.2.1
  have h1 := (hcB' _ _).symm.trans (hval h')
  have h2 := (hcB _ _).symm.trans (hval h)
  have hcc : c' = c := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)
  exact Prod.ext rfl (LinearMap.ext₂ fun x y => by rw [hcB, hcB', hcc])

end Checks.DefiningForm
