import Canon.ClassicalLanglands.DModule.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Operators

/-!
# Conjugation by the exponential of a function keeps symbols

Conjugation by the exponential of a function changes an operator only by operators of lower order.
So twisting a module over the operators of an open keeps its good filtrations and their supports.

## Main results

* `ClassicalLanglands.expConjugation_sub_mem_belowDegree`.
* `ClassicalLanglands.characteristicLocus_twistedModule`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (F : Γ(X.left, ⊤))
  {U : X.left.Opens}

variable (X U) in
/-- The operators below an order, as a subspace. -/
def belowOrder (p : ℕ) : Submodule k (differentialOperatorsOn X U) where
  __ := belowDegree (orderFiltration X U) p
  smul_mem' c P hP := by
    cases p
    · obtain rfl : P = 0 := hP
      exact (smul_zero c : c • (0 : differentialOperatorsOn X U) = 0)
    · exact fun V => (hP V).smul c

theorem rightBracket_mem_belowDegree {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) :
    Module.End.rightBracket k (globalOperator F U) P ∈ belowDegree (orderFiltration X U) p :=
  (orderFiltration_isCommutatorFiltration (X := X) (U := U)).commutator_mem hP
    (show globalOperator F U ∈ orderFiltration X U 0 from
      fun _ => IsDifferentialOperatorLE.lsmul _)

theorem belowDegree_le (p : ℕ) : belowDegree (orderFiltration X U) p ≤ orderFiltration X U p := by
  cases p
  · exact bot_le
  · exact orderFiltration_mono (Nat.le_succ _)

variable [CharZero k] [NoetherianSpace X.left]

/-- **Conjugation by an exponential changes an operator by operators of lower order.** -/
theorem expConjugation_sub_mem_belowDegree {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) :
    expConjugation F U P - P ∈ belowDegree (orderFiltration X U) p := by
  refine Module.End.locExp_sub_mem (exists_rightBracket_pow_eq_zero F U) (belowOrder X U p)
    fun n => ?_
  induction n with
  | zero => rw [zero_add, pow_one]; exact rightBracket_mem_belowDegree F hP
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact rightBracket_mem_belowDegree F (belowDegree_le p ih)

theorem expConjugation_mem_orderFiltration {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) : expConjugation F U P ∈ orderFiltration X U p := by
  have := add_mem (belowDegree_le p (expConjugation_sub_mem_belowDegree F hP)) hP
  rwa [sub_add_cancel] at this

section Module

variable {N : Type u} [AddCommGroup N] [Module (differentialOperatorsOn X U) N]

variable (N U) in
/-- The action of the operators twisted by the exponential of a function. -/
@[implicit_reducible]
def twistedModule : Module (differentialOperatorsOn X U) N :=
  Module.compHom N (expConjugation F U).toRingEquiv.toRingHom

/-- Twisting keeps good filtrations. -/
theorem isGoodFiltration_twistedModule {G : ℕ → AddSubgroup N} :
    (letI := twistedModule F U N; IsGoodFiltration (X := X) (U := U) G) ↔
      IsGoodFiltration (X := X) (U := U) G := by
  have h : ∀ (r : ℕ) (m : Fin r → N) (d : Fin r → ℕ) (q : ℕ),
      {x | ∃ i, d i ≤ q ∧ ∃ P ∈ orderFiltration X U (q - d i), x = expConjugation F U P • m i} =
        {x | ∃ i, d i ≤ q ∧ ∃ P ∈ orderFiltration X U (q - d i), x = P • m i} := by
    intro r m d q
    ext x
    constructor
    · rintro ⟨i, hi, P, hP, rfl⟩
      exact ⟨i, hi, _, expConjugation_mem_orderFiltration F hP, rfl⟩
    · rintro ⟨i, hi, P, hP, rfl⟩
      exact ⟨i, hi, _, expConjugation_mem_orderFiltration (-F) hP, by rw [expConjugation_neg]⟩
  refine and_congr_right fun _ => exists_congr fun r => exists_congr fun m => exists_congr fun d =>
    forall_congr' fun q => ?_
  exact Eq.congr_right (congrArg AddSubgroup.closure (h r m d q))

/-- Twisting keeps the annihilator of the graded module of a good filtration. -/
theorem symbolAnnihilator_twistedModule {G : ℕ → AddSubgroup N}
    (hG : IsGoodFiltration (X := X) (U := U) G) :
    (letI := twistedModule F U N; symbolAnnihilator (X := X) (U := U) G) =
      symbolAnnihilator (X := X) (U := U) G := by
  have h : ∀ (p : ℕ) (P : differentialOperatorsOn X U), P ∈ orderFiltration X U p →
      ∀ q, ∀ x ∈ G q, (expConjugation F U P • x ∈ extendByZero G ((p : ℤ) + q - 1) ↔
        P • x ∈ extendByZero G ((p : ℤ) + q - 1)) := by
    intro p P hP q x hx
    have hd : (expConjugation F U P - P) • x ∈ extendByZero G ((p : ℤ) + q - 1) := by
      have h0 := expConjugation_sub_mem_belowDegree F hP
      rcases p with _ | p
      · rw [show expConjugation F U P - P = 0 from h0, zero_smul]
        exact zero_mem _
      · rw [show ((p + 1 : ℕ) : ℤ) + q - 1 = ((p + q : ℕ) : ℤ) by push_cast; ring,
          extendByZero_natCast]
        exact hG.smul_mem h0 hx
    rw [sub_smul] at hd
    exact ⟨fun h => by simpa using sub_mem h hd, fun h => by simpa using add_mem hd h⟩
  refine congrArg Ideal.span (Set.ext fun s => exists_congr fun p => exists_congr fun P =>
    exists_congr fun hP => and_congr_left fun _ => ?_)
  exact forall_congr' fun q => forall_congr' fun x => forall_congr' fun hx => h p P hP q x hx

/-- **Twisting keeps the support of the graded module.** -/
theorem characteristicLocus_twistedModule :
    (letI := twistedModule F U N; characteristicLocus X U N) = characteristicLocus X U N := by
  ext 𝔭
  constructor
  · rintro ⟨G, hG, h⟩
    have hG' := (isGoodFiltration_twistedModule F).1 hG
    exact ⟨G, hG', (symbolAnnihilator_twistedModule F hG').ge.trans h⟩
  · rintro ⟨G, hG, h⟩
    exact ⟨G, (isGoodFiltration_twistedModule F).2 hG,
      (symbolAnnihilator_twistedModule F hG).le.trans h⟩

end Module

end ClassicalLanglands

end
