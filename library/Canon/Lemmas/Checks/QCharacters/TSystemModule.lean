import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystem
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Translation

/-!
# The module of the T-system as printed

Hernandez defines the module `S` of the T-system at the node `i` by cases on the symmetriser `d i`
and on the type, and uses its q-character only.  For a simple Lie algebra the module
`tSystemFactors` has that q-character in every case.

## Main statements

* `Checks.TSystemModule.qCharacter_of_two_le`: a long root `α_i`.
* `Checks.TSystemModule.qCharacter_of_eq_one`: a short root `α_i`, not in type `G₂`.
* `Checks.TSystemModule.qCharacter_of_three`: the short root in type `G₂`.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Checks.TSystemModule

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Two Kirillov–Reshetikhin modules with the same parameters have one q-character. -/
theorem qCharacter_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {j : I} {m : ℕ} {b : ℂˣ}
    {V W : TypeOneModule C q} (hV : IsKirillovReshetikhin C q V j m b)
    (hW : IsKirillovReshetikhin C q W j m b) : qCharacter C q V = qCharacter C q W := by
  have h := isStringCharacter_qCharacter hC hq hV
  have h₁ : IsStringCharacter C q j m (b * 1) (qCharacter C q V) := by rwa [mul_one]
  have h₂ : IsStringCharacter C q j m (b * 1) (qCharacter C q W) := by
    rw [mul_one]
    exact isStringCharacter_qCharacter hC hq hW
  rw [h.translate_eq hC hq h₂, ← h.translate_eq hC hq h₁]

/-- The q-character of `S` is the product over the neighbours of `i` of the q-characters of the
modules with the parameters `tSystemParameters`. -/
theorem qCharacter_eq_prod (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q)
    {W : I → ℕ → ℂˣ → TypeOneModule C q}
    (hW : ∀ j m b, IsKirillovReshetikhin C q (W j m b) j m b) {i : I} {k : ℕ} {a : ℂˣ}
    {S : TypeOneModule C q} (hS : tSystemFactors C q i k a S) :
    qCharacter C q S = ∏ j with j ≠ i ∧ C.cartan j i ≠ 0,
      ((tSystemParameters C q i j k a).map fun p => qCharacter C q (W j p.1 p.2)).prod := by
  obtain ⟨L, M, hnd, hL, hM, hS⟩ := hS
  have hfil : (Finset.univ.filter fun j => j ≠ i ∧ C.cartan j i ≠ 0) = L.toFinset := by
    ext j
    simp [hL]
  rw [qCharacter_of_isTensorProductList hC.1 hC.2.1 hq _ S hS, hfil, List.prod_toFinset _ hnd,
    List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  rw [Function.comp_apply, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p hp =>
    qCharacter_eq hC.1 hq (hM j hj p hp) (hW j p.1 p.2))

omit [DecidableEq I] in
/-- The symmetrisers of a simple Lie algebra are at most three. -/
theorem d_le_three (hC : C.IsSimple) (j : I) : C.d j ≤ 3 := by
  obtain ⟨i₀, hmax, h⟩ := hC.exists_lacingNumber_eq_d
  have := hmax j
  rcases hC.lacingNumber_eq_one_or_two_or_three with h' | h' | h' <;> omega

omit [DecidableEq I] in
/-- The entries of the Cartan matrix at an edge of the Dynkin diagram. -/
theorem cartan_of_ne (hC : C.IsSimple) {i j : I} (hij : j ≠ i) (h : C.cartan j i ≠ 0) :
    C.cartan i j < 0 ∧ C.cartan j i < 0 ∧ C.cartan i j * C.cartan j i < 4 ∧
      (C.d i : ℤ) * C.cartan i j = C.d j * C.cartan j i := by
  have h' : C.cartan i j ≠ 0 := fun e => h ((C.cartan_eq_zero_iff i j).1 e)
  exact ⟨lt_of_le_of_ne (C.cartan_nonpos i j hij.symm) h',
    lt_of_le_of_ne (C.cartan_nonpos j i hij) h, hC.1.cartan_mul_cartan_lt_four hij.symm,
    C.symm i j⟩

variable {W : I → ℕ → ℂˣ → TypeOneModule C q}

/-- **The module `S` at a long root**: for `d i ≥ 2` its factors are `W_{k, a q_i}` at the nodes
with `C_{ji} = -1` and `W_{d_i k, a q}` at those with `C_{ji} ≤ -2`. -/
theorem qCharacter_of_two_le (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q)
    (hW : ∀ j m b, IsKirillovReshetikhin C q (W j m b) j m b) {i : I} (hi : 2 ≤ C.d i) {k : ℕ}
    {a : ℂˣ} {S : TypeOneModule C q} (hS : tSystemFactors C q i k a S) :
    qCharacter C q S = (∏ j with C.cartan j i = -1, qCharacter C q (W j k (a * qPow C q i))) *
      ∏ j with C.cartan j i ≤ -2, qCharacter C q (W j (C.d i * k) (a * q)) := by
  rw [qCharacter_eq_prod hC hq hW hS, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [C.cartan_diag]
  by_cases h0 : C.cartan j i = 0
  · simp [h0]
  obtain ⟨hx, hy, hxy, hs⟩ := cartan_of_ne hC hji h0
  have hdi := d_le_three hC i
  have hdj := d_le_three hC j
  have hj0 := C.d_pos j
  rw [if_pos ⟨hji, h0⟩]
  by_cases h1 : C.cartan j i = -1
  · simp [tSystemParameters, h1, show C.d j ≠ 3 * C.d i by omega,
      show C.d j ≠ 2 * C.d i by omega]
  · have hx1 : C.cartan i j = -1 := by
      by_contra hne
      nlinarith [show C.cartan i j ≤ -2 by omega, show C.cartan j i ≤ -2 by omega]
    rw [hx1] at hs
    have hj1 : C.d j = 1 := by
      by_contra hne
      have : (2 : ℤ) ≤ C.d j := by omega
      nlinarith [show C.cartan j i ≤ -2 by omega]
    rw [hj1] at hs
    rw [if_neg h1, if_pos (by omega), one_mul, tSystemParameters, if_neg h1,
      show (-C.cartan j i).toNat = C.d i by omega, qPow, hj1, pow_one]
    simp

/-- A product over the neighbours of a short root, by the Cartan integer. -/
theorem prod_of_eq_one {M : Type*} [CommMonoid M] (hC : C.IsSimple) {i : I} (hi : C.d i = 1)
    (hG : ∀ j, C.d j ≠ 3) (f g h : I → M)
    (h₁ : ∀ j, C.cartan j i = -1 → C.d j = 1 → f j = g j)
    (h₂ : ∀ j, C.cartan j i = -1 → C.d j = 2 → f j = h j) :
    ∏ j with j ≠ i ∧ C.cartan j i ≠ 0, f j =
      (∏ j with C.cartan i j = -1, g j) * ∏ j with C.cartan i j = -2, h j := by
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [C.cartan_diag]
  by_cases h0 : C.cartan j i = 0
  · simp [h0, (C.cartan_eq_zero_iff i j).2 h0]
  obtain ⟨hx, hy, hxy, hs⟩ := cartan_of_ne hC hji h0
  have hdj := d_le_three hC j
  have hj0 := C.d_pos j
  have hj3 := hG j
  rw [if_pos ⟨hji, h0⟩]
  rw [hi] at hs
  rcases (show C.d j = 1 ∨ C.d j = 2 by omega) with hj | hj
  · rw [hj] at hs
    have hxy' : C.cartan i j = C.cartan j i := by omega
    have h1 : C.cartan j i = -1 := by
      by_contra hne
      rw [hxy'] at hxy
      nlinarith [show C.cartan j i ≤ -2 by omega]
    rw [hxy', h1, if_pos rfl, if_neg (by decide), mul_one, h₁ j h1 hj]
  · rw [hj] at hs
    have h1 : C.cartan j i = -1 := by
      by_contra hne
      nlinarith [show C.cartan j i ≤ -2 by omega, show C.cartan i j ≤ -4 by omega]
    have h2 : C.cartan i j = -2 := by omega
    rw [h2, if_neg (by decide), if_pos rfl, one_mul, h₂ j h1 hj]

/-- **The module `S` at a short root**, for a simple Lie algebra that is not of type `G₂`: its
factors are `W_{k, a q}` at the nodes with `C_{ij} = -1`, and two modules with the points `a q` and
`a q³` at those with `C_{ij} = -2`, whose lengths are the halves of `k`. -/
theorem qCharacter_of_eq_one (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q)
    (hW : ∀ j m b, IsKirillovReshetikhin C q (W j m b) j m b) {i : I} (hi : C.d i = 1)
    (hG : ∀ j, C.d j ≠ 3) (r : ℕ) {a : ℂˣ} {S : TypeOneModule C q} :
    (tSystemFactors C q i (2 * r) a S → qCharacter C q S =
      (∏ j with C.cartan i j = -1, qCharacter C q (W j (2 * r) (a * q))) *
        ∏ j with C.cartan i j = -2,
          qCharacter C q (W j r (a * q)) * qCharacter C q (W j r (a * q ^ 3))) ∧
    (tSystemFactors C q i (2 * r + 1) a S → qCharacter C q S =
      (∏ j with C.cartan i j = -1, qCharacter C q (W j (2 * r + 1) (a * q))) *
        ∏ j with C.cartan i j = -2,
          qCharacter C q (W j (r + 1) (a * q)) * qCharacter C q (W j r (a * q ^ 3))) := by
  constructor <;> intro hS <;> rw [qCharacter_eq_prod hC hq hW hS] <;>
    refine prod_of_eq_one hC hi hG _ _ _ (fun j hj hd => ?_) fun j hj hd => ?_
  · simp [tSystemParameters, hj, hd, hi, qPow]
  · simp [tSystemParameters, hj, hd, hi, qPow, show (2 * r + 1) / 2 = r by omega]
  · simp [tSystemParameters, hj, hd, hi, qPow]
  · simp [tSystemParameters, hj, hd, hi, qPow, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
      show (2 * r + 1) / 2 = r by omega]

/-- A root with the symmetriser three is the only neighbour of one with the symmetriser one. -/
theorem filter_of_three (hC : C.IsSimple) {i j : I} (hi : C.d i = 1) (hj : C.d j = 3) :
    (Finset.univ.filter fun l => l ≠ i ∧ C.cartan l i ≠ 0) = {j} ∧ C.cartan j i = -1 := by
  obtain ⟨i₀, hmax, h⟩ := hC.exists_lacingNumber_eq_d
  have h3 : C.lacingNumber = 3 := by
    have := hmax j
    rcases hC.lacingNumber_eq_one_or_two_or_three with h' | h' | h' <;> omega
  obtain ⟨s, l, hsl, hls, hk⟩ := hC.hasFactorG2_of_lacingNumber_eq_three h3
  have hu : ({s, l} : Finset I) = Finset.univ := hC.2.1.2 {s, l} ⟨s, by simp⟩ fun x hx y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
    have h' := hk y hy.1 hy.2
    rcases hx with rfl | rfl
    · exact le_antisymm (C.cartan_nonpos _ _ (Ne.symm hy.1)) (not_lt.1 h'.1)
    · exact le_antisymm (C.cartan_nonpos _ _ (Ne.symm hy.2)) (not_lt.1 h'.2)
  have hs := C.symm s l
  rw [hsl, hls] at hs
  have hmem : ∀ x : I, x = s ∨ x = l := fun x => by simpa [← hu] using Finset.mem_univ x
  have hne : s ≠ l := by
    rintro rfl
    omega
  have his : i = s := (hmem i).resolve_right fun e => by
    rw [← e] at hs
    omega
  have hjl : j = l := (hmem j).resolve_left fun e => by
    rw [← his] at e
    rw [e] at hj
    omega
  subst his hjl
  refine ⟨?_, hls⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => (hmem x).resolve_left h.1, by rintro rfl; exact ⟨hne.symm, by omega⟩⟩

/-- **The module `S` at the short root in type `G₂`**: three modules at the long root, with the
points `a q`, `a q³`, `a q⁵` and the thirds of `k` as lengths. -/
theorem qCharacter_of_three (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q)
    (hW : ∀ j m b, IsKirillovReshetikhin C q (W j m b) j m b) {i j : I} (hi : C.d i = 1)
    (hj : C.d j = 3) (r : ℕ) {a : ℂˣ} {S : TypeOneModule C q} :
    (tSystemFactors C q i (3 * r) a S → qCharacter C q S = qCharacter C q (W j r (a * q)) *
      qCharacter C q (W j r (a * q ^ 3)) * qCharacter C q (W j r (a * q ^ 5))) ∧
    (tSystemFactors C q i (3 * r + 1) a S → qCharacter C q S =
      qCharacter C q (W j (r + 1) (a * q)) * qCharacter C q (W j r (a * q ^ 3)) *
        qCharacter C q (W j r (a * q ^ 5))) ∧
    (tSystemFactors C q i (3 * r + 2) a S → qCharacter C q S =
      qCharacter C q (W j (r + 1) (a * q)) * qCharacter C q (W j (r + 1) (a * q ^ 3)) *
        qCharacter C q (W j r (a * q ^ 5))) := by
  obtain ⟨hf, hji⟩ := filter_of_three hC hi hj
  refine ⟨fun hS => ?_, fun hS => ?_, fun hS => ?_⟩ <;>
    rw [qCharacter_eq_prod hC hq hW hS, hf, Finset.prod_singleton]
  · simp [tSystemParameters, hji, hj, hi, qPow, mul_assoc, show (3 * r + 2) / 3 = r by omega,
      show (3 * r + 1) / 3 = r by omega]
  · simp [tSystemParameters, hji, hj, hi, qPow, mul_assoc, show (3 * r + 1) / 3 = r by omega,
      show (3 * r + 1 + 1) / 3 = r by omega, show (3 * r + 1 + 2) / 3 = r + 1 by omega]
  · simp [tSystemParameters, hji, hj, hi, qPow, mul_assoc, show (3 * r + 2) / 3 = r by omega,
      show (3 * r + 2 + 1) / 3 = r + 1 by omega, show (3 * r + 2 + 2) / 3 = r + 1 by omega]

end Checks.TSystemModule
