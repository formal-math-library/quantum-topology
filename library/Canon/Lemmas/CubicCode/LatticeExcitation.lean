import Canon.Lemmas.CubicCode.Strings
import Canon.Quantum.CubicCode.Lattice
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Excitations on the infinite cubic lattice as syndromes

The anticommutation of a finitely supported Pauli operator with the generators of the cubic code
is the syndrome of its patterns of bit flips, and, after inversion of the lattice, of its phase
flips. So the splitting of syndromes in distant boxes gives local creators of the excitations in
each of two distant boxes.

## Main results

* `Quantum.CubicCode.exists_creator`: the excitations in the first of two distant boxes are
  created inside that box.
* `Quantum.CubicCode.pauliForm_generator_generator`: the generators commute.
* `Quantum.CubicCode.finite_excitation`: excitation sets are finite.
-/

namespace Quantum

namespace CubicCode

open _root_.CubicCode

/-- A weighted sum over an operator against a pattern is the same sum over the pattern. -/
theorem sum_mul_eq_sum_mul (f : ZMod 2 × ZMod 2 →+ ZMod 2) (P : Qubit ℤ →₀ ZMod 2 × ZMod 2)
    (Q : Qubit ℤ →₀ ZMod 2) :
    (P.sum fun i a => f a * Q i) = Q.sum fun i b => f (P i) * b := by
  classical
  rw [Finsupp.sum_of_support_subset P (s := P.support ∪ Q.support) Finset.subset_union_left _
      (fun i _ => by simp),
    Finsupp.sum_of_support_subset Q (s := P.support ∪ Q.support) Finset.subset_union_right _
      (fun i _ => by simp)]

/-- The anticommutation with an `X`-generator. -/
theorem pauliForm_generator_inl (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) (v : Fin 3 → ℤ) :
    pauliForm P (generator (Sum.inl v)) =
      syndrome (fun u => (P (-u, 1)).2) (fun u => (P (-u, 0)).2) (-v) := by
  classical
  have h1 : pauliForm P (generator (Sum.inl v)) =
      P.sum fun i a => AddMonoidHom.snd _ _ a * xPattern v i := by
    simp [pauliForm, generator, Finsupp.mapRange_apply]
  rw [h1, sum_mul_eq_sum_mul]
  simp [xPattern, xOffsets, syndrome, Fin.sum_univ_two, Finsupp.sum_add_index',
    Finsupp.sum_single_index, mul_add, sub_eq_add_neg]
  ring_nf

/-- The anticommutation with a `Z`-generator. -/
theorem pauliForm_generator_inr (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) (v : Fin 3 → ℤ) :
    pauliForm P (generator (Sum.inr v)) =
      syndrome (fun u => (P (u, 0)).1) (fun u => (P (u, 1)).1) v := by
  classical
  have h1 : pauliForm P (generator (Sum.inr v)) =
      P.sum fun i a => AddMonoidHom.fst _ _ a * zPattern v i := by
    simp [pauliForm, generator, Finsupp.mapRange_apply]
  rw [h1, sum_mul_eq_sum_mul]
  simp [zPattern, zOffsets, syndrome, Fin.sum_univ_two, Finsupp.sum_add_index',
    Finsupp.sum_single_index, mul_add, sub_eq_add_neg]
  ring_nf

/-- A pattern of bits read off a finitely supported operator is finitely supported. -/
theorem finite_support_bits (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) (f : (Fin 3 → ℤ) → Qubit ℤ)
    (hf : Function.Injective f) (g : ZMod 2 × ZMod 2 → ZMod 2) (hg : g 0 = 0) :
    (fun u => g (P (f u))).support.Finite :=
  (P.support.finite_toSet.preimage hf.injOn).subset fun u hu =>
    Finsupp.mem_support_iff.2 fun h0 => hu (by simp [h0, hg])

/-- Creation of the part of the excitation in the first of two distant boxes, inside that box. -/
theorem exists_creator (w : ℕ) (hw : 1 ≤ w) (a b : Fin 3 → ℤ) {i : Fin 3}
    (hfar : 3 * (w - 1) < (a i - b i).natAbs) (P : Qubit ℤ →₀ ZMod 2 × ZMod 2)
    (hP : ∀ t ∈ excitation P, Sum.elim id id t ∈ box a w ∪ box b w) :
    ∃ Q : Qubit ℤ →₀ ZMod 2 × ZMod 2,
      excitation Q = {t ∈ excitation P | Sum.elim id id t ∈ box a w} ∧
      ∀ q ∈ Q.support, q.1 ∈ box a w := by
  classical
  have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hfin := finite_support_bits P
  have hpos : ∀ j : Fin 2, Function.Injective fun u : Fin 3 → ℤ => ((u, j) : Qubit ℤ) :=
    fun j u v h => congrArg Prod.fst h
  have hneg : ∀ j : Fin 2, Function.Injective fun u : Fin 3 → ℤ => ((-u, j) : Qubit ℤ) :=
    fun j u v h => neg_injective (congrArg Prod.fst h)
  obtain ⟨p₁, q₁, hp₁, hq₁, hs₁⟩ := exists_creator_in_box
    (hfin _ (hpos 0) Prod.fst rfl) (hfin _ (hpos 1) Prod.fst rfl) w a b (i := i) (fun v hv => by
      have := hP (Sum.inr v) ((pauliForm_generator_inr P v).trans (key _ hv))
      exact this) hfar
  set a' : Fin 3 → ℤ := fun j => -a j - ((w - 1 : ℕ) : ℤ) with ha'
  set b' : Fin 3 → ℤ := fun j => -b j - ((w - 1 : ℕ) : ℤ) with hb'
  have hrefl : ∀ (c v : Fin 3 → ℤ), v ∈ box c w ↔
      ∀ j, -c j - ((w - 1 : ℕ) : ℤ) ≤ (-v) j ∧ (-v) j < -c j - ((w - 1 : ℕ) : ℤ) + w :=
    fun c v => forall_congr' fun j => by
      have : ((w - 1 : ℕ) : ℤ) = w - 1 := by omega
      rw [this, Pi.neg_apply]
      omega
  obtain ⟨p₂, q₂, hp₂, hq₂, hs₂⟩ := exists_creator_in_box
    (hfin _ (hneg 1) Prod.snd rfl) (hfin _ (hneg 0) Prod.snd rfl) w a' b' (i := i) (fun v hv => by
      have := hP (Sum.inl (-v))
        ((pauliForm_generator_inl P (-v)).trans (by rw [neg_neg]; exact key _ hv))
      rcases this with h | h
      · exact Or.inl fun j => by simpa only [ha', neg_neg] using (hrefl a (-v)).1 h j
      · exact Or.inr fun j => by simpa only [hb', neg_neg] using (hrefl b (-v)).1 h j)
    (by simp only [ha', hb']; omega)
  set F : Qubit ℤ → ZMod 2 × ZMod 2 := fun q =>
    (![p₁ q.1, q₁ q.1] q.2, ![q₂ (-q.1), p₂ (-q.1)] q.2) with hF
  have hbox : ∀ q : Qubit ℤ, F q ≠ 0 → q.1 ∈ box a w := by
    rintro ⟨u, j⟩ h
    by_contra hu
    have e1 : p₁ u = 0 := by_contra fun h1 => hu (hp₁ u h1)
    have e2 : q₁ u = 0 := by_contra fun h1 => hu (hq₁ u h1)
    have e3 : p₂ (-u) = 0 := by_contra fun h1 => hu ((hrefl a u).2 (hp₂ _ h1))
    have e4 : q₂ (-u) = 0 := by_contra fun h1 => hu ((hrefl a u).2 (hq₂ _ h1))
    exact h (by fin_cases j <;> simp [hF, e1, e2, e3, e4])
  set S : Finset (Qubit ℤ) :=
    (Fintype.piFinset fun j => Finset.Ico (a j) (a j + w)) ×ˢ Finset.univ
  refine ⟨Finsupp.onFinset S F fun q hq => Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j =>
    Finset.mem_Ico.2 (hbox q hq j), Finset.mem_univ _⟩, ?_, fun q hq => hbox q
      (by simpa using hq)⟩
  ext t
  rcases t with v | v
  · simp only [excitation, Set.mem_ofPred_eq, pauliForm_generator_inl, Sum.elim_inl, id_eq,
      Finsupp.onFinset_apply, hF, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    rw [hs₂]
    by_cases h : v ∈ box a w
    · rw [if_pos (show ∀ j, a' j ≤ (-v) j ∧ (-v) j < a' j + w from (hrefl a v).1 h)]
      simp [h]
    · rw [if_neg fun h' : ∀ j, a' j ≤ (-v) j ∧ (-v) j < a' j + w => h ((hrefl a v).2 h')]
      simp [h]
  · simp only [excitation, Set.mem_ofPred_eq, pauliForm_generator_inr, Sum.elim_inr, id_eq,
      Finsupp.onFinset_apply, hF, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hs₁]
    by_cases h : v ∈ box a w
    · rw [if_pos (show ∀ j, a j ≤ v j ∧ v j < a j + w from h)]
      simp [h]
    · rw [if_neg (show ¬∀ j, a j ≤ v j ∧ v j < a j + w from h)]
      simp [h]

/-- A distance above `3 w` between two boxes separates a coordinate of the corners by as much. -/
theorem exists_far_coordinate {w : ℕ} (hw : 1 ≤ w) {a b : Fin 3 → ℤ}
    (hd : ∀ u ∈ box a w, ∀ v ∈ box b w, (3 : ℝ) * w < dist u v) :
    ∃ i, 3 * (w - 1) < (a i - b i).natAbs ∧ 3 * (w - 1) < (b i - a i).natAbs := by
  have h := hd a (fun i => ⟨le_rfl, by omega⟩) b (fun i => ⟨le_rfl, by omega⟩)
  obtain ⟨i, hi⟩ : ∃ i, (3 : ℝ) * w < dist (a i) (b i) := by
    by_contra hc
    push Not at hc
    exact absurd ((dist_pi_le_iff (by positivity)).2 hc) (not_le.2 h)
  have h3 : (3 * w : ℤ) < |a i - b i| := by
    have h2 : ((3 * w : ℤ) : ℝ) < ((|a i - b i| : ℤ) : ℝ) := by
      rw [Int.dist_eq] at hi
      push_cast
      exact hi
    exact_mod_cast h2
  rw [← Int.natCast_natAbs] at h3
  exact ⟨i, by omega, by omega⟩

/-- The syndrome of two finitely supported patterns is finitely supported. -/
theorem finite_support_syndrome {p q : (Fin 3 → ℤ) → ZMod 2} (hp : p.support.Finite)
    (hq : q.support.Finite) : (syndrome p q).support.Finite := by
  have hshift : ∀ (g : (Fin 3 → ℤ) → ZMod 2) (o : Fin 3 → ℤ), g.support.Finite →
      (fun v => g (v - o)).support.Finite := fun g o hg =>
    (hg.preimage sub_left_injective.injOn).subset fun v hv => hv
  have hadd : ∀ g h : (Fin 3 → ℤ) → ZMod 2, g.support.Finite → h.support.Finite →
      (fun v => g v + h v).support.Finite := fun g h hg hh =>
    (hg.union hh).subset (Function.support_add g h)
  exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ hp (hshift _ _ hp)) (hshift _ _ hp))
    (hshift _ _ hp)) (hadd _ _ (hadd _ _ (hadd _ _ hq (hshift _ _ hq)) (hshift _ _ hq))
    (hshift _ _ hq))

/-- Every excitation set is finite. -/
theorem finite_excitation (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) : (excitation P).Finite := by
  have h1 := finite_support_syndrome
    (finite_support_bits P _ (fun u v h => congrArg Prod.fst h : Function.Injective
      fun u : Fin 3 → ℤ => ((u, 0) : Qubit ℤ)) Prod.fst rfl)
    (finite_support_bits P _ (fun u v h => congrArg Prod.fst h : Function.Injective
      fun u : Fin 3 → ℤ => ((u, 1) : Qubit ℤ)) Prod.fst rfl)
  have h2 := finite_support_syndrome
    (finite_support_bits P _ (fun u v h => neg_injective (congrArg Prod.fst h) :
      Function.Injective fun u : Fin 3 → ℤ => ((-u, 1) : Qubit ℤ)) Prod.snd rfl)
    (finite_support_bits P _ (fun u v h => neg_injective (congrArg Prod.fst h) :
      Function.Injective fun u : Fin 3 → ℤ => ((-u, 0) : Qubit ℤ)) Prod.snd rfl)
  refine ((h1.image Sum.inr).union (h2.image fun v => Sum.inl (-v))).subset ?_
  rintro (v | v) ht
  · refine Or.inr ⟨-v, ?_, congrArg Sum.inl (neg_neg v)⟩
    rw [Function.mem_support, ← pauliForm_generator_inl P v, ht.out]
    exact one_ne_zero
  · refine Or.inl ⟨v, ?_, rfl⟩
    rw [Function.mem_support, ← pauliForm_generator_inr P v, ht.out]
    exact one_ne_zero

/-- The generators commute with one another. -/
theorem pauliForm_generator_generator (s t : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)) :
    pauliForm (generator s) (generator t) = 0 := by
  classical
  have hone : ∀ c v : Fin 3 → ℤ, latticeCoeff c 1 v = if c = v then 1 else 0 := by
    intro c v
    have h1 : (1 : MvPolynomial (Fin 3) (ZMod 2)) = cubePoly c 1 1 := by
      ext s
      rw [coeff_cubePoly, MvPolynomial.coeff_one]
      simp [Finsupp.ext_iff, eq_comm]
    rw [h1, latticeCoeff_cubePoly]
    refine if_congr ?_ rfl rfl
    rw [funext_iff]
    exact forall_congr' fun i => by push_cast; omega
  have hX : ∀ (c v : Fin 3 → ℤ) i, latticeCoeff c (MvPolynomial.X i) v =
      latticeCoeff c 1 (v - Pi.single i 1) := fun c v i => by
    rw [← one_mul (MvPolynomial.X i), latticeCoeff_mul_X]
  have hsymm : ∀ P Q : Qubit ℤ →₀ ZMod 2 × ZMod 2, pauliForm P Q = pauliForm Q P := by
    intro P Q
    rw [pauliForm, pauliForm,
      Finsupp.sum_of_support_subset P (s := P.support ∪ Q.support) Finset.subset_union_left _
        (fun i _ => by simp),
      Finsupp.sum_of_support_subset Q (s := P.support ∪ Q.support) Finset.subset_union_right _
        (fun i _ => by simp)]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hXZ : ∀ u v, pauliForm (generator (Sum.inl u)) (generator (Sum.inr v)) = 0 := by
    intro u v
    have h0 : (fun a => ((generator (Sum.inl u)) (a, (0 : Fin 2))).1) =
        latticeCoeff u syndromePoly₂ := by
      funext a
      simp [generator, xPattern, xOffsets, Fin.sum_univ_two, syndromePoly₂,
        Finsupp.single_apply, latticeCoeff_add_poly, latticeCoeff_mul_X, hX, hone,
        eq_sub_iff_add_eq, add_assoc]
    have h1 : (fun a => ((generator (Sum.inl u)) (a, (1 : Fin 2))).1) =
        latticeCoeff u syndromePoly₁ := by
      funext a
      simp [generator, xPattern, xOffsets, Fin.sum_univ_two, syndromePoly₁,
        Finsupp.single_apply, latticeCoeff_add_poly, hX, hone, eq_sub_iff_add_eq, add_assoc]
    rw [pauliForm_generator_inr, h0, h1, syndrome_latticeCoeff, mul_comm, ← two_mul,
      show (2 : MvPolynomial (Fin 3) (ZMod 2)) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
      (by decide : (2 : ZMod 2) = 0), map_zero, zero_mul, latticeCoeff]
    simp
  rcases s with u | u <;> rcases t with v | v
  · simp [pauliForm, generator, Finsupp.sum, Finsupp.mapRange_apply]
  · exact hXZ u v
  · rw [hsymm]
    exact hXZ v u
  · simp [pauliForm, generator, Finsupp.sum, Finsupp.mapRange_apply]

end CubicCode

end Quantum
