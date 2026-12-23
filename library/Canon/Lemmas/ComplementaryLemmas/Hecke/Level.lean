import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Principal congruence levels

Let `F` be a number field.  The integral finite adeles of `F` are compact and open.  So are the
principal congruence subgroups `K(N)` of `GL_n(𝔸_{F,f})`, which consist of the matrices that are
congruent to `1` modulo `N`, like their inverses.
-/

open IsDedekindDomain HeightOneSpectrum NumberField
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.Level

variable {F : Type*} [Field F] [NumberField F]

/-- The integers of the completion of a number field at a finite place are compact. -/
theorem isCompact_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  refine isCompact_iff_totallyBounded_isComplete.2
    ⟨?_, (Valued.isClosed_valuationSubring _).isComplete⟩
  refine totallyBounded_iff_subset_finite_iUnion_nhds_zero.2 fun U hU => ?_
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hU
  obtain ⟨δ, hδ, hU', hδU⟩ : ∃ δ : WithZero (Multiplicative ℤ), δ ≠ 0 ∧
      {x : v.adicCompletion F | Valued.v x < δ} ∈ 𝓝 0 ∧
      {x : v.adicCompletion F | Valued.v x < δ} ⊆ U := by
    refine ⟨MonoidWithZeroHom.ValueGroup₀.embedding γ.1, by simp, ?_, ?_⟩
    · exact Valued.mem_nhds_zero.2 ⟨γ, fun x hx => by
        simpa [Valuation.restrict_lt_iff_lt_embedding] using hx⟩
    · exact fun x hx => hγ (by simpa [Valuation.restrict_lt_iff_lt_embedding] using hx)
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt hδ
  have : Finite (𝓞 F ⧸ v.asIdeal ^ n) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n v.ne_bot)
  refine ⟨Set.range fun q : 𝓞 F ⧸ v.asIdeal ^ n =>
    algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F q.out), Set.finite_range _,
    fun x hx => ?_⟩
  have h0 : (fun y => y - x) ⁻¹' ({x | Valued.v x < δ} ∩ v.adicCompletionIntegers F) ∈ 𝓝 x :=
    (continuous_sub_right x).continuousAt.preimage_mem_nhds (by
      rw [sub_self]
      exact Filter.inter_mem hU' ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _)))
  obtain ⟨y, hy1, hy2⟩ := (v.denseRange_algebraMap F).mem_nhds h0
  have hy : v.valuation F y ≤ 1 := by
    have := add_mem hy2 hx
    rw [sub_add_cancel] at this
    exact (v.valuedAdicCompletion_eq_valuation' y).symm.le.trans this
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy (Units.mk0 δ hδ)
  have hq : (Ideal.Quotient.mk (v.asIdeal ^ n) a).out - a ∈ v.asIdeal ^ n :=
    Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _)
  refine Set.mem_iUnion₂.2 ⟨_, ⟨Ideal.Quotient.mk _ a, rfl⟩, x - _, hδU ?_, add_sub_cancel _ _⟩
  beta_reduce
  generalize (Ideal.Quotient.mk (v.asIdeal ^ n) a).out = b at hq ⊢
  have hv : ∀ z : F, Valued.v (algebraMap F (v.adicCompletion F) z) = v.valuation F z :=
    v.valuedAdicCompletion_eq_valuation'
  have h1 : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a - y)) < δ := by
    rw [hv]
    exact ha
  have h2 : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (b - a))) < δ := by
    rw [hv]
    exact (v.valuation_of_algebraMap _).trans_lt
      (((v.intValuation_le_pow_iff_mem _ n).2 hq).trans_lt hn)
  rw [Set.mem_ofPred_eq, Valuation.map_sub_swap]
  refine (congrArg _ ?_).trans_lt (Valuation.map_add_lt _ (Valuation.map_add_lt _ hy1 h1) h2)
  simp only [map_sub]
  ring

variable (F) in
/-- The integral finite adeles. -/
def integralAdeles : Subring (FiniteAdeleRing (𝓞 F) F) where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers F}
  zero_mem' _ := zero_mem _
  one_mem' _ := one_mem _
  add_mem' hx hy v := add_mem (hx v) (hy v)
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  neg_mem' hx v := neg_mem (hx v)

/-- The integral finite adeles are open. -/
theorem isOpen_integralAdeles : IsOpen (integralAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) :=
  RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _

/-- The integral finite adeles are compact. -/
theorem isCompact_integralAdeles :
    IsCompact (integralAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  have : ∀ v : HeightOneSpectrum (𝓞 F),
      CompactSpace (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := fun v =>
    isCompact_iff_compactSpace.1 (isCompact_adicCompletionIntegers v)
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (A := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

/-- The component of a finite adele at a finite place. -/
def component (v : HeightOneSpectrum (𝓞 F)) : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F where
  toFun x := x v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The finite adeles are a Hausdorff space. -/
theorem t2Space_finiteAdeleRing : T2Space (FiniteAdeleRing (𝓞 F) F) :=
  .of_injective_continuous (f := fun (x : FiniteAdeleRing (𝓞 F) F) v => x v)
    DFunLike.coe_injective (RestrictedProduct.continuous_coe
      (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      (𝓕 := Filter.cofinite))

variable (F) (n N : ℕ)

/-- The matrices over the finite adeles that are congruent to `1` modulo `N`. -/
def congruenceMonoid : Submonoid (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) where
  carrier := {A | ∃ B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F),
    (∀ i j, B i j ∈ integralAdeles F) ∧ 1 + (N : FiniteAdeleRing (𝓞 F) F) • B = A}
  one_mem' := ⟨0, fun _ _ => zero_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩
    refine ⟨B + C + (N : FiniteAdeleRing (𝓞 F) F) • (B * C), fun i j => ?_, ?_⟩
    · refine add_mem (add_mem (hB i j) (hC i j)) (mul_mem (natCast_mem _ _) ?_)
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (hB i k) (hC k j)
    · simp only [smul_add, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      abel

/-- The principal congruence subgroup `K(N)` of `GL_n(𝔸_{F,f})`. -/
def principalLevel : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
  (congruenceMonoid F n N).units

/-- The group `K(N)` is compact. -/
theorem isCompact_principalLevel :
    IsCompact (principalLevel F n N : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
  have := t2Space_finiteAdeleRing (F := F)
  have : T2Space (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    inferInstanceAs (T2Space (Fin n → Fin n → _))
  refine Submonoid.units_isCompact ?_
  have h : IsCompact {B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) |
      ∀ i j, B i j ∈ integralAdeles F} := by
    have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
      isCompact_integralAdeles (F := F)
    simp only [Set.pi, Set.mem_univ, true_imp_iff] at h
    exact h
  exact h.image (f := fun B => 1 + (N : FiniteAdeleRing (𝓞 F) F) • B) (by fun_prop)

/-- The group `K(N)` is open. -/
theorem isOpen_principalLevel [NeZero N] :
    IsOpen (principalLevel F n N : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
  refine Submonoid.isOpen_units ?_
  have hN : (algebraMap F (FiniteAdeleRing (𝓞 F) F) (N : F)⁻¹) * N = 1 := by
    rw [← map_natCast (algebraMap F (FiniteAdeleRing (𝓞 F) F)), ← map_mul,
      inv_mul_cancel₀ (NeZero.ne _), map_one]
  have h : IsOpen {B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) |
      ∀ i j, B i j ∈ integralAdeles F} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_integralAdeles.preimage (continuous_id.matrix_elem i j)
  convert h.preimage (f := fun A => algebraMap F (FiniteAdeleRing (𝓞 F) F) (N : F)⁻¹ • (A - 1))
    (by fun_prop) using 1
  refine Set.ext fun A => ⟨?_, fun hA => ⟨_, hA, ?_⟩⟩
  · rintro ⟨B, hB, rfl⟩
    rw [Set.mem_preimage, add_sub_cancel_left, smul_smul, hN, one_smul]
    exact hB
  · rw [smul_smul, mul_comm, hN, one_smul, add_sub_cancel]

end ComplementaryLemmas.Level
