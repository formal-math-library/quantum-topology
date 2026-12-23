import Canon.Other.Proofs.Lemmas.Algebra.Adic.Eval
import Canon.Other.Proofs.Lemmas.Algebra.Lie.CompleteReducibility
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction

/-!
# Lifting invariants over formal power series

A semisimple Lie algebra that acts on a finite free module over `K⟦X⟧` has an invariant element
over every element that is invariant modulo `X`: the obstruction at each power of `X` is a cocycle
with values in the reduction, which Weyl's theorem removes.

## Main results

* `Bridge.FockRosly.exists_invariant_lift`: the invariant element.
-/

noncomputable section

open PowerSeries (C X)

namespace Bridge.FockRosly

attribute [local instance] Canon.WeightRepresentation.endAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L] {P : Type*} [AddCommGroup P]
  [Module (PowerSeries K) P] [Module.Free (PowerSeries K) P] [Module.Finite (PowerSeries K) P]
  (ρ : L →ₗ⁅K⁆ Module.End (PowerSeries K) P)

omit [CharZero K] in
/-- The reduction modulo `X` of a finite free module is finite over the coefficients. -/
theorem finite_quotient_X {S : Submodule (PowerSeries K) P}
    (hS : S = LinearMap.range (LinearMap.lsmul (PowerSeries K) P (X : PowerSeries K)))
    [Module K (P ⧸ S)] [IsScalarTower K (PowerSeries K) (P ⧸ S)] : Module.Finite K (P ⧸ S) := by
  let b := Module.Free.chooseBasis (PowerSeries K) P
  refine Module.Finite.of_surjective
    (Fintype.linearCombination K fun i => S.mkQ (b i)) fun z => ?_
  obtain ⟨p, rfl⟩ := S.mkQ_surjective z
  refine ⟨fun i => PowerSeries.constantCoeff (b.repr p i), ?_⟩
  rw [Fintype.linearCombination_apply]
  conv_rhs => rw [← b.sum_repr p, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← algebraMap_smul (PowerSeries K) (PowerSeries.constantCoeff (b.repr p i)),
    PowerSeries.algebraMap_eq]
  rw [← S.mkQ.map_smul, ← S.mkQ.map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, ← sub_smul]
  obtain ⟨s, hs⟩ := PowerSeries.X_dvd_iff.2
    (show PowerSeries.constantCoeff
      (C (PowerSeries.constantCoeff (b.repr p i)) - b.repr p i) = 0 by simp)
  rw [hS]
  exact ⟨s • b i, by rw [LinearMap.lsmul_apply, smul_smul, ← hs]⟩

/-- One step: an element invariant modulo `X ^ k` is corrected to one invariant modulo
`X ^ (k + 1)`. -/
theorem exists_correction (k : ℕ) {f : P}
    (hf : ∀ a, ∃ l : P, ρ a f = (X : PowerSeries K) ^ k • l) :
    ∃ h : P, ∀ a, ∃ l : P,
      ρ a (f + (X : PowerSeries K) ^ k • h) = (X : PowerSeries K) ^ (k + 1) • l := by
  choose c hc using hf
  set S : Submodule (PowerSeries K) P :=
    LinearMap.range (LinearMap.lsmul (PowerSeries K) P (X : PowerSeries K)) with hS
  let _ : Module K (P ⧸ S) := Module.compHom (P ⧸ S) (C (R := K))
  have : IsScalarTower K (PowerSeries K) (P ⧸ S) :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  have : Module.Finite K (P ⧸ S) := finite_quotient_X hS
  have hinj : Function.Injective fun p : P => (X : PowerSeries K) ^ k • p :=
    smul_right_injective P (pow_ne_zero _ PowerSeries.X_ne_zero)
  have hadd : ∀ a a', c (a + a') = c a + c a' := fun a a' => hinj (by
    simp only [smul_add, ← hc, map_add, LinearMap.add_apply])
  have hsmul : ∀ (r : K) a, c (r • a) = C r • c a := fun r a => hinj (by
    simp only [smul_comm _ (C r), ← hc, map_smul, Canon.WeightRepresentation.endAlgebra_smul,
      LinearMap.smul_apply])
  have hlie : ∀ a a', c ⁅a, a'⁆ = ρ a (c a') - ρ a' (c a) := fun a a' => hinj (by
    simp only [smul_sub, ← map_smul, ← hc, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_apply])
  have hS' : ∀ a, S ≤ S.comap (ρ a) := by
    rintro a _ ⟨p, rfl⟩
    exact ⟨ρ a p, by simp⟩
  let ρ' : L → Module.End K (P ⧸ S) := fun a => (S.mapQ S (ρ a) (hS' a)).restrictScalars K
  have hρ' : ∀ a p, ρ' a (S.mkQ p) = S.mkQ (ρ a p) := fun a p => rfl
  have hC : ∀ (r : K) (p : P), S.mkQ (C r • p) = r • S.mkQ p := fun r p =>
    (map_smul S.mkQ (C r) p).trans rfl
  -- the cocycle extends the reduction by a trivial module
  let ext : L →ₗ⁅K⁆ Module.End K ((P ⧸ S) × K) :=
    { toFun := fun a => LinearMap.inl K (P ⧸ S) K ∘ₗ
        (ρ' a ∘ₗ LinearMap.fst K (P ⧸ S) K +
          (LinearMap.snd K (P ⧸ S) K).smulRight (S.mkQ (c a)))
      map_add' := fun a a' => LinearMap.ext fun ⟨v, t⟩ => by
        obtain ⟨p, rfl⟩ := S.mkQ_surjective v
        refine Prod.ext ?_ (by simp)
        simp only [LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply, LinearMap.add_apply,
          LinearMap.fst_apply, LinearMap.smulRight_apply, LinearMap.snd_apply, Prod.fst_add, hρ',
          hadd, map_add, smul_add]
        abel
      map_smul' := fun r a => LinearMap.ext fun ⟨v, t⟩ => by
        obtain ⟨p, rfl⟩ := S.mkQ_surjective v
        refine Prod.ext ?_ (by simp)
        simp only [LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply, LinearMap.add_apply,
          LinearMap.fst_apply, LinearMap.smulRight_apply, LinearMap.snd_apply, LinearMap.smul_apply,
          RingHom.id_apply, Prod.smul_fst, hρ', hsmul, map_smul,
          Canon.WeightRepresentation.endAlgebra_smul, hC, smul_add, smul_comm t r]
      map_lie' := fun {a a'} => LinearMap.ext fun ⟨v, t⟩ => by
        obtain ⟨p, rfl⟩ := S.mkQ_surjective v
        refine Prod.ext ?_ (by simp [LieRing.of_associative_ring_bracket])
        simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
          LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply, LinearMap.add_apply,
          LinearMap.fst_apply, LinearMap.smulRight_apply, LinearMap.snd_apply, Prod.fst_sub, hρ',
          hlie, map_sub, map_add, map_smul, zero_smul, add_zero, LieHom.map_lie, smul_sub]
        abel }
  let N : Submodule K ((P ⧸ S) × K) := LinearMap.ker (LinearMap.snd K (P ⧸ S) K)
  obtain ⟨Q, hQ, hQi⟩ := Canon.Whitehead.exists_isCompl_invariant ext N fun a z _ => by
    simp [N, ext]
  obtain ⟨n, hn, q, hq, hnq⟩ := Submodule.mem_sup.1
    (hQ.sup_eq_top.symm ▸ Submodule.mem_top : ((0 : P ⧸ S), (1 : K)) ∈ N ⊔ Q)
  have hq1 : q.2 = 1 := by
    have := congrArg Prod.snd hnq
    simpa [show n.2 = 0 from hn] using this
  obtain ⟨h, hh⟩ := S.mkQ_surjective q.1
  refine ⟨h, fun a => ?_⟩
  have h0 : ext a q = 0 := (Submodule.mem_bot K).1 (hQ.inf_eq_bot ▸
    ⟨by simp [N, ext], hQi a q hq⟩)
  have h1 := congrArg Prod.fst h0
  simp only [ext, LieHom.coe_mk, LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply,
    LinearMap.add_apply, LinearMap.fst_apply, LinearMap.smulRight_apply, LinearMap.snd_apply,
    hq1, one_smul, ← hh, hρ', Prod.fst_zero, ← map_add] at h1
  obtain ⟨l, hl⟩ := (Submodule.Quotient.mk_eq_zero S).1 h1
  refine ⟨l, ?_⟩
  rw [LinearMap.lsmul_apply] at hl
  rw [map_add, map_smul, hc, ← smul_add, pow_succ, mul_smul, hl, add_comm]

/-- An element invariant modulo `X` is congruent modulo `X` to an invariant one. -/
theorem exists_invariant_lift {f : P} (hf : ∀ a, ∃ l : P, ρ a f = (X : PowerSeries K) • l) :
    ∃ g : P, (∀ a, ρ a g = 0) ∧ ∃ l : P, g - f = (X : PowerSeries K) • l := by
  classical
  let _ : Module K P := Module.compHom P (C (R := K))
  have : IsScalarTower K (PowerSeries K) P :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  let P' : ℕ → P → Prop := fun k g => ∀ a, ∃ l : P, ρ a g = (X : PowerSeries K) ^ (k + 1) • l
  have hstep : ∀ k g, ∃ h : P, P' k g → P' (k + 1) (g + (X : PowerSeries K) ^ (k + 1) • h) :=
    fun k g => by
      by_cases hg : P' k g
      · obtain ⟨h, hh⟩ := exists_correction ρ (k + 1) hg
        exact ⟨h, fun _ => hh⟩
      · exact ⟨0, fun h => absurd h hg⟩
  choose step hstep using hstep
  let seq : ℕ → P := fun k => Nat.rec f (fun j g => g + (X : PowerSeries K) ^ (j + 1) • step j g) k
  have hsucc : ∀ k, seq (k + 1) = seq k + (X : PowerSeries K) ^ (k + 1) • step k (seq k) :=
    fun k => rfl
  have hseq : ∀ k, P' k (seq k) := fun k => by
    induction k with
    | zero => simpa [P', seq] using hf
    | succ k ih => exact hstep k _ ih
  set g := f + (X : PowerSeries K) • Canon.adicSum K P fun m => step m (seq m) with hg
  have hsum : ∀ N, seq N = f + (X : PowerSeries K) •
      ∑ m ∈ Finset.range N, (X : PowerSeries K) ^ m • step m (seq m) := fun N => by
    induction N with
    | zero => simp [seq]
    | succ N ih =>
      rw [hsucc, Finset.sum_range_succ, smul_add, ← add_assoc, ← ih, smul_smul, ← pow_succ']
  refine ⟨g, fun a => Canon.eq_zero_of_X_pow_smul (k := K) fun N => ?_,
    ⟨_, by rw [hg, add_sub_cancel_left]⟩⟩
  obtain ⟨r, hr⟩ := Canon.adicSum_spec (k := K) (fun m => step m (seq m)) N
  obtain ⟨l, hl⟩ := hseq N a
  refine ⟨(X : PowerSeries K) • (l + ρ a r), ?_⟩
  rw [hg, sub_eq_iff_eq_add.1 hr, smul_add, ← add_assoc, add_comm f, add_assoc _ f, ← hsum,
    map_add, map_smul, map_smul, hl, smul_add, smul_add, smul_smul, smul_smul, ← pow_succ',
    ← pow_succ, add_comm, smul_smul, ← pow_succ]

end Bridge.FockRosly

end
