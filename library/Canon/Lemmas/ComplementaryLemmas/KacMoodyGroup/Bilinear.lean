import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.TitsSystem

/-!
# Bilinear maps between integrable lattices

A bilinear map on which the Chevalley generators act as derivations, and which adds the weights,
commutes with the minimal Kac–Moody group.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

namespace DividedFamily

variable {F U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

section Ring

variable [CommRing F] [Module F U] [Module F V] [Module F W] {d₁ : DividedFamily F U}
  {d₂ : DividedFamily F V} {d₃ : DividedFamily F W} {Ψ : U →ₗ[F] V →ₗ[F] W}

/-- Exponentials of derivations commute with bilinear maps. -/
lemma expLin_bilinear (h : ∀ n u v, d₃.op n (Ψ u v) =
    ∑ p ∈ Finset.antidiagonal n, Ψ (d₁.op p.1 u) (d₂.op p.2 v)) (a : F) (u : U) (v : V) :
    d₃.expLin a (Ψ u v) = Ψ (d₁.expLin a u) (d₂.expLin a v) := by
  obtain ⟨N, hN⟩ := d₁.finite u
  obtain ⟨N', hN'⟩ := d₂.finite v
  have h0 (p q : ℕ) (hpq : N + N' ≤ p + q) : Ψ (d₁.op p u) (d₂.op q v) = 0 := by
    rcases le_or_gt N p with hp | hp
    · rw [hN p hp, map_zero, LinearMap.zero_apply]
    · rw [hN' q (by omega), map_zero]
  rw [d₁.expLin_eq a (N := N + N') fun n hn ↦ hN n ((Nat.le_add_right _ _).trans hn),
    d₂.expLin_eq a (N := N + N') fun n hn ↦ hN' n ((Nat.le_add_left _ _).trans hn),
    d₃.expLin_eq a (N := N + N') fun n hn ↦ by
      rw [h]
      exact Finset.sum_eq_zero fun p hp ↦ h0 _ _ (hn.trans (Finset.mem_antidiagonal.1 hp).ge)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm, sum_square _ (fun p q ↦ (a ^ q * a ^ p) • Ψ (d₁.op p u) (d₂.op q v))
    fun p q hpq ↦ by rw [h0 p q hpq, smul_zero]]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← pow_add, add_comm, Finset.mem_antidiagonal.1 hp]

/-- The product of the first and another divided power. -/
lemma op_one_op (d : DividedFamily F U) (n : ℕ) (u : U) :
    d.op 1 (d.op n u) = ((n + 1 : ℕ) : F) • d.op (n + 1) u := by
  rw [← Module.End.mul_apply, d.op_mul, Nat.choose_one_right, add_comm 1 n, LinearMap.smul_apply,
    Nat.cast_smul_eq_nsmul]

end Ring

variable [Field F] [CharZero F] [Module F U] [Module F V] [Module F W] {d₁ : DividedFamily F U}
  {d₂ : DividedFamily F V} {d₃ : DividedFamily F W} {Ψ : U →ₗ[F] V →ₗ[F] W}

/-- The divided powers of derivations. -/
lemma op_bilinear (h : ∀ u v, d₃.op 1 (Ψ u v) = Ψ (d₁.op 1 u) v + Ψ u (d₂.op 1 v)) (n : ℕ) (u : U)
    (v : V) : d₃.op n (Ψ u v) =
      ∑ p ∈ Finset.antidiagonal n, Ψ (d₁.op p.1 u) (d₂.op p.2 v) := by
  induction n with
  | zero => simp [op_zero]
  | succ n ih =>
    have h2 : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    refine smul_right_injective W h2 ?_
    dsimp only
    rw [← op_one_op, ih, map_sum, Finset.smul_sum]
    have h3 : ∑ p ∈ Finset.antidiagonal (n + 1), ((n + 1 : ℕ) : F) • Ψ (d₁.op p.1 u) (d₂.op p.2 v) =
        ∑ p ∈ Finset.antidiagonal (n + 1), (p.1 : F) • Ψ (d₁.op p.1 u) (d₂.op p.2 v) +
          ∑ p ∈ Finset.antidiagonal (n + 1), (p.2 : F) • Ψ (d₁.op p.1 u) (d₂.op p.2 v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← add_smul, ← Nat.cast_add, Finset.mem_antidiagonal.1 hp]
    rw [h3, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', Nat.cast_zero,
      zero_smul, zero_add, zero_smul, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [h, op_one_op, op_one_op, map_smul, map_smul, LinearMap.smul_apply]

end DividedFamily

/-- An endomorphism acts on a bilinear map through sums of products if it does so on the basis
vectors. -/
lemma bilinear_of_single {R B C W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {Ψ : (B →₀ R) →ₗ[R] (C →₀ R) →ₗ[R] W} {φ : Module.End R W} {S : Finset ι}
    {P : ι → Module.End R (B →₀ R)} {Q : ι → Module.End R (C →₀ R)}
    (h : ∀ x y, φ (Ψ (single x 1) (single y 1)) =
      ∑ r ∈ S, Ψ (P r (single x 1)) (Q r (single y 1))) (u : B →₀ R) (v : C →₀ R) :
    φ (Ψ u v) = ∑ r ∈ S, Ψ (P r u) (Q r v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', Finset.sum_add_distrib]
  | single x c =>
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, Finset.sum_const_zero]
    | add v v' hv hv' => simp only [map_add, hv, hv', Finset.sum_add_distrib]
    | single y d =>
      rw [← smul_single_one x, ← smul_single_one y]
      simp only [map_smul, LinearMap.smul_apply, ← Finset.smul_sum, h]

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X}

/-- The divided powers of the Chevalley generators on an integrable lattice, over a ring. -/
def latticeFamily (M : IntegrableLattice D) (R : Type*) [CommRing R] (s : ℤˣ) (i : I) :
    DividedFamily R (M.basis →₀ R) where
  op n := baseChange R (M.divPow s i n)
  op_zero := by
    rw [M.divPow_zero, baseChange_id]
    rfl
  op_mul m n := (baseChange_comp _ _).symm.trans (by rw [M.divPow_comp, baseChange_nsmul])
  finite := M.exists_forall_divPow_eq_zero s i

/-- The root groups consist of exponentials. -/
lemma rep_rootHom_eq {k : Type*} [Field k] (M : IntegrableLattice D) (s : ℤˣ) (i : I)
    (a : Multiplicative k) : MinimalKacMoody.rep k M (MinimalKacMoody.rootHom D k s i a) =
      (latticeFamily M k s i).expLin a.toAdd := by
  rw [MinimalKacMoody.rep_rootHom]
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i v
  exact (M.rootAction_apply s i a.toAdd hN).trans
    ((latticeFamily M k s i).expLin_eq a.toAdd hN).symm

/-- A bilinear map from integrable lattices to the direct sum of all integrable lattices commutes
with the minimal Kac–Moody group if the Chevalley generators act as derivations and if the weights
are added. -/
theorem action_bilinear {k : Type*} [Field k] {L M : IntegrableLattice D}
    {Ψ : (L.basis →₀ k) →ₗ[k] (M.basis →₀ k) →ₗ[k] Vectors D →₀ k}
    (h : ∀ s i n x y, (chevalley D k s i).op n (Ψ (single x 1) (single y 1)) =
      ∑ r ∈ Finset.antidiagonal n, Ψ (baseChange k (L.divPow s i r.1) (single x 1))
        (baseChange k (M.divPow s i r.2) (single y 1)))
    (hΨ : ∀ x y p, Ψ (single x 1) (single y 1) p ≠ 0 →
      p.1.weight p.2 = L.weight x + M.weight y) (g : D.MinimalKacMoodyGroup k) (u : L.basis →₀ k)
    (v : M.basis →₀ k) : (action D k g : Operators D k) (Ψ u v) =
      Ψ (MinimalKacMoody.rep k L g u) (MinimalKacMoody.rep k M g v) := by
  induction g using MinimalKacMoody.induction_on generalizing u v with
  | torus t =>
    rw [action_torus, torusElt_eq_diag, MinimalKacMoody.rep_torus, MinimalKacMoody.rep_torus]
    induction u using Finsupp.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | single x a =>
      induction v using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | single y b =>
        have h1 (K : IntegrableLattice D) (x : K.basis) (a : k) : K.torusEnd k t (single x a) =
            (t (.ofAdd (K.weight x)) : k) • single x a := by
          refine (linearCombination_single k a x).trans ?_
          rw [smul_single, smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
        rw [h1, h1, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
        refine Finsupp.ext fun p ↦ ?_
        rw [diag_apply, Finsupp.smul_apply, smul_eq_mul]
        by_cases hp : Ψ (single x a) (single y b) p = 0
        · rw [hp, mul_zero, mul_zero]
        · rw [← smul_single_one, ← smul_single_one y, map_smul, map_smul, LinearMap.smul_apply,
            Finsupp.smul_apply, Finsupp.smul_apply] at hp
          have h2 := hΨ x y p (right_ne_zero_of_mul (right_ne_zero_of_mul hp))
          change (t (.ofAdd (p.1.weight p.2)) : k) * _ = _
          rw [h2, ofAdd_add, map_mul, Units.val_mul, mul_comm (t _ : k)]
  | rootHom s i a =>
    rw [action_rootHom, rep_rootHom_eq, rep_rootHom_eq]
    exact DividedFamily.expLin_bilinear (d₁ := latticeFamily L k s i) (d₂ := latticeFamily M k s i)
      (d₃ := chevalley D k s i) (fun n ↦ bilinear_of_single (h s i n)) a.toAdd u v
  | mul g g' hg hg' =>
    rw [map_mul, Units.val_mul, Module.End.mul_apply, hg', hg, map_mul, map_mul]
    rfl

end ComplementaryLemmas.KacMoodyGroup
