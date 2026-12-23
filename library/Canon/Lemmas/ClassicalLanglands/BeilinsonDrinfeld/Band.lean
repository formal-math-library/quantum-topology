import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lattice
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GraphChart

/-!
# Bounded lattices along a divisor that is finite over the base

A band divisor over `R` is a regular `f : S` whose powers have quotients finite projective over
`R`, such that submodules `f ^ e Sⁿ ⊆ L ⊆ Sⁿ` with quotient projective over `R` are finite
projective.  For such a divisor the lattices of `S[1/f]ⁿ` in a band are exactly the submodules
with quotient projective over `R`.  The divisors of graph charts are band divisors.
-/

noncomputable section

namespace BeilinsonDrinfeldGrassmannian

open Matrix HopfAlgebra

/-- A regular element with quotients of powers finite projective over `R`, for which quotients
projective over `R` have projective kernels. -/
structure IsBandDivisor (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : S) :
    Prop where
  /-- The divisor is regular. -/
  regular : ∀ s, f * s = 0 → s = 0
  /-- Its multiples are finite projective over the base. -/
  projective_quotient : ∀ e : ℕ, Module.Projective R (S ⧸ Ideal.span {f ^ e})
  /-- Its multiples are finite over the base. -/
  finite_quotient : ∀ e : ℕ, Module.Finite R (S ⧸ Ideal.span {f ^ e})
  /-- Kernels of quotients that it supports are finite projective. -/
  projective_of_projective_quotient : ∀ (n e : ℕ) (L : Submodule S (Fin n → S)),
    (∀ v : Fin n → S, f ^ e • v ∈ L) → Module.Projective R ((Fin n → S) ⧸ L) →
      Module.Finite R ((Fin n → S) ⧸ L) → Module.Projective S L ∧ Module.Finite S L

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {f : S} {n : ℕ}

/-- The powers of a band divisor are regular. -/
theorem IsBandDivisor.regular_pow (hf : IsBandDivisor R f) (e : ℕ) :
    ∀ s, f ^ e * s = 0 → s = 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro s hs
    rw [pow_succ', mul_assoc] at hs
    exact ih s (hf.regular _ hs)

/-- **A projective submodule containing `f ^ e Sⁿ` has quotient finite projective over the
base**: the quotient is a direct summand of `(S / f ^ e)ᵐ`. -/
theorem IsBandDivisor.projective_quotient_of_projective (hf : IsBandDivisor R f) {e : ℕ}
    {L : Submodule S (Fin n → S)} (hle : ∀ v : Fin n → S, f ^ e • v ∈ L) [Module.Projective S L]
    [Module.Finite S L] :
    Module.Projective R ((Fin n → S) ⧸ L) ∧ Module.Finite R ((Fin n → S) ⧸ L) := by
  classical
  set I := Ideal.span {f ^ e}
  have := hf.projective_quotient e
  have := hf.finite_quotient e
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ((Submodule.mkQ I).restrictScalars R)
    (LinearMap.id : (S ⧸ I) →ₗ[R] S ⧸ I) (Submodule.mkQ_surjective I)
  have hσ' : ∀ c, Submodule.mkQ I (σ c) = c := fun c => LinearMap.congr_fun hσ c
  -- division of the remainder by `f ^ e`
  let D := LinearEquiv.ofInjective (LinearMap.mulLeft R (f ^ e)) fun a b h => sub_eq_zero.1
    (hf.regular_pow e _ (by rw [mul_sub]; exact sub_eq_zero.2 h))
  let τ : S →ₗ[R] S := D.symm.toLinearMap ∘ₗ
    (LinearMap.id - σ ∘ₗ (Submodule.mkQ I).restrictScalars R).codRestrict _ fun s => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.eq I).1
        (show Submodule.mkQ I s = Submodule.mkQ I (σ (Submodule.mkQ I s)) from (hσ' _).symm))
      exact ⟨c, by rw [LinearMap.mulLeft_apply, mul_comm]; exact hc⟩
  have hτ : ∀ s, f ^ e * τ s = s - σ (Submodule.mkQ I s) := fun s =>
    congrArg Subtype.val (D.apply_symm_apply _)
  have hτmul : ∀ s, τ (f ^ e * s) = s := fun s => sub_eq_zero.1 (hf.regular_pow e _ (by
    rw [mul_sub, hτ, show Submodule.mkQ I (f ^ e * s) = 0 from
      (Submodule.Quotient.mk_eq_zero I).2 (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)),
      map_zero, sub_zero, sub_self]))
  let q : L →ₗ[R] (Fin n → S) ⧸ L :=
    (Submodule.mkQ L).restrictScalars R ∘ₗ τ.compLeft (Fin n) ∘ₗ L.subtype.restrictScalars R
  have hqmul : ∀ v : L, q (f ^ e • v) = 0 := fun v => by
    refine (Submodule.Quotient.mk_eq_zero L).2 ?_
    show τ.compLeft (Fin n) (((f ^ e • v : L) : Fin n → S)) ∈ L
    rw [show (τ.compLeft (Fin n)) (((f ^ e • v : L) : Fin n → S)) = v from funext fun i => hτmul _]
    exact v.2
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' S L
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let E : (Fin n → S) →ₗ[S] L := (f ^ e • LinearMap.id).codRestrict L hle
  let α : ((Fin n → S) ⧸ L) →ₗ[R] Fin m → S ⧸ I :=
    (L.liftQ ((Submodule.mkQ I).compLeft (Fin m) ∘ₗ s ∘ₗ E) fun v hv => by
      have hEv : E v = f ^ e • (⟨v, hv⟩ : L) := Subtype.ext rfl
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, hEv, map_smul, map_smul]
      refine funext fun a => ?_
      show f ^ e • Submodule.mkQ I (s ⟨v, hv⟩ a) = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero I).2
        (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))).restrictScalars R
  let β : (Fin m → S ⧸ I) →ₗ[R] (Fin n → S) ⧸ L :=
    q ∘ₗ p.restrictScalars R ∘ₗ σ.compLeft (Fin m)
  have hβα : β ∘ₗ α = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective L x
    show q (p (fun a => σ (Submodule.mkQ I (s (E w) a)))) = Submodule.mkQ L w
    have hsplit : (fun a => σ (Submodule.mkQ I (s (E w) a))) =
        s (E w) - f ^ e • τ.compLeft (Fin m) (s (E w)) :=
      funext fun a => by
        show _ = s (E w) a - f ^ e * τ (s (E w) a)
        rw [hτ, sub_sub_cancel]
    rw [hsplit, map_sub, map_smul, map_sub, hqmul, sub_zero,
      show p (s (E w)) = E w from LinearMap.congr_fun hs _]
    exact congrArg (Submodule.mkQ L) (funext fun i => hτmul (w i))
  have : Module.Projective R (Fin m → S ⧸ I) :=
    .of_equiv (DirectSum.linearEquivFunOnFintype R (Fin m) fun _ => S ⧸ I)
  exact ⟨Module.Projective.of_split α β hβα,
    Module.Finite.of_surjective β fun x => ⟨α x, LinearMap.congr_fun hβα x⟩⟩

/-- **A submodule containing `f ^ e Sⁿ` is finite projective exactly when its quotient is finite
projective over the base.** -/
theorem IsBandDivisor.projective_iff (hf : IsBandDivisor R f) {e : ℕ}
    {L : Submodule S (Fin n → S)} (hle : ∀ v : Fin n → S, f ^ e • v ∈ L) :
    Module.Projective S L ∧ Module.Finite S L ↔
      Module.Projective R ((Fin n → S) ⧸ L) ∧ Module.Finite R ((Fin n → S) ⧸ L) := by
  refine ⟨fun ⟨_, _⟩ => hf.projective_quotient_of_projective hle, fun ⟨h, h'⟩ => ?_⟩
  exact hf.projective_of_projective_quotient n e L hle h h'

section Lattice

variable {K : Type*} [CommRing K] [Algebra S K] [FaithfulSMul S K]

/-- A lattice is finite projective: it is a direct summand of `Sᵐ`. -/
theorem IsFrameLattice.projective_finite {Λ : Submodule S (Fin n → K)} (hΛ : IsFrameLattice Λ) :
    Module.Projective S Λ ∧ Module.Finite S Λ := by
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := hΛ
  let α : Λ →ₗ[S] Fin m → S := LinearMap.pi fun a => ofRange ∘ₗ
    ({ toFun := fun w : Λ => φ a ⬝ᵥ (w : Fin n → K)
       map_add' := fun w w' => by simp [dotProduct_add]
       map_smul' := fun r w => by simp [dotProduct_smul] } : Λ →ₗ[S] K).codRestrict _
      fun w => hφ a _ w.2
  let β : (Fin m → S) →ₗ[S] Λ :=
    ∑ a, (LinearMap.toSpanSingleton S Λ ⟨v a, hv a⟩) ∘ₗ LinearMap.proj a
  have hβα : β ∘ₗ α = LinearMap.id := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    have hw : (w : Fin n → K) = ∑ a, (φ a ⬝ᵥ (w : Fin n → K)) • v a := by
      conv_lhs => rw [← Matrix.one_mulVec (w : Fin n → K), ← hres, Matrix.sum_mulVec]
      simp [Matrix.vecMulVec_mulVec]
    conv_rhs => rw [LinearMap.id_apply, hw]
    simp only [β, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show α w a • v a = _
    rw [← algebraMap_smul K (α w a)]
    exact congrArg (· • v a) (algebraMap_ofRange _)
  exact ⟨Module.Projective.of_split α β hβα,
    Module.Finite.of_surjective β fun x => ⟨α x, LinearMap.congr_fun hβα x⟩⟩

variable [IsLocalization.Away f K]

omit [FaithfulSMul S K] in
/-- A finite projective submodule in a band is a lattice. -/
theorem isFrameLattice_of_projective {N : ℕ} {Λ : Submodule S (Fin n → K)}
    (hN : InBand f N Λ) [Module.Projective S Λ] [Module.Finite S Λ] : IsFrameLattice Λ := by
  classical
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' S Λ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let E : Fin n → Λ := fun i =>
    ⟨fun l => algebraMap S K (f ^ N * (Pi.single i 1 : Fin n → S) l), hN.lower _⟩
  let v : Fin m → Fin n → K := fun a => (p (Pi.single a 1) : Fin n → K)
  let φ : Fin m → Fin n → K := fun a i =>
    IsLocalization.mk' K (s (E i) a) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)
  have hφ : ∀ (a : Fin m) (i : Fin n),
      algebraMap S K (f ^ N) * φ a i = algebraMap S K (s (E i) a) := fun a i => by
    rw [mul_comm]
    exact IsLocalization.mk'_spec K _ _
  have hφw : ∀ (a : Fin m) (w : Λ), φ a ⬝ᵥ (w : Fin n → K) = algebraMap S K (s w a) := by
    intro a w
    choose r hr using hN.upper w.2
    have hwE : (f ^ N * f ^ N) • w = ∑ i, r i • E i := Subtype.ext (funext fun l => by
      simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, E]
      simp only [Algebra.smul_def, ← map_mul]
      rw [← map_sum, Finset.sum_eq_single l (fun i _ hi => by simp [Pi.single_eq_of_ne' hi])
        (by simp), Pi.single_eq_same, mul_one, map_mul, mul_assoc, ← hr l, ← map_mul, mul_comm])
    refine ((isUnit_algebraMap_pow f N).mul (isUnit_algebraMap_pow f N)).mul_left_cancel ?_
    rw [← map_mul, ← map_mul, ← smul_eq_mul (f ^ N * f ^ N) (s w a), ← Pi.smul_apply, ← map_smul,
      hwE, map_sum, Finset.sum_apply, map_sum, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, ← hφ a i, hr i]
    ring
  refine ⟨m, v, φ, fun a => (p (Pi.single a 1)).2, fun a w hw => ⟨_, (hφw a ⟨w, hw⟩).symm⟩, ?_⟩
  ext l i
  refine (isUnit_algebraMap_pow f N).mul_left_cancel ?_
  have hE : E i = ∑ a, s (E i) a • p (Pi.single a 1) := by
    conv_lhs => rw [← LinearMap.id_apply (R := S) (E i), ← hs, LinearMap.comp_apply,
      pi_eq_sum_univ (s (E i)), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    congr 2
    exact funext fun b => by simp [Pi.single_apply, eq_comm]
  have hl := congrArg (fun x : Λ => (x : Fin n → K) l) hE
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, E] at hl
  simp only [Algebra.smul_def] at hl
  rw [Matrix.sum_apply, Finset.mul_sum]
  simp only [Matrix.vecMulVec_apply, v]
  calc ∑ a, algebraMap S K (f ^ N) * ((p (Pi.single a 1) : Fin n → K) l * φ a i)
      = ∑ a, algebraMap S K (s (E i) a) * (p (Pi.single a 1) : Fin n → K) l := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hφ a i]
        ring
    _ = _ := by
        rw [← hl, Matrix.one_apply, Pi.single_apply, map_mul]
        split_ifs <;> simp

/-- Division by `f ^ N` is injective. -/
theorem divPow_injective (N : ℕ) : Function.Injective (divPow K f n N) := fun s t h =>
  funext fun i => FaithfulSMul.algebraMap_injective S K
    (by rw [← pow_mul_divPow f N s i, h, pow_mul_divPow])

omit [FaithfulSMul S K] in
/-- The image of `f ^ (2 * N) s` under division by `f ^ N` is `f ^ N s`. -/
theorem divPow_smul (N : ℕ) (s : Fin n → S) :
    divPow K f n N (f ^ (2 * N) • s) = fun i => algebraMap S K (f ^ N * s i) :=
  funext fun i => (isUnit_algebraMap_pow f N).mul_left_cancel (by
    rw [pow_mul_divPow, Pi.smul_apply, smul_eq_mul, ← map_mul, two_mul, pow_add, mul_assoc])

omit [FaithfulSMul S K] in
/-- A submodule in a band is the image of one containing `f ^ (2 * N) Sⁿ`. -/
theorem inBand_iff {N : ℕ} {Λ : Submodule S (Fin n → K)} :
    InBand f N Λ ↔ ∃ L : Submodule S (Fin n → S),
      (∀ v : Fin n → S, f ^ (2 * N) • v ∈ L) ∧ Λ = L.map (divPow K f n N) := by
  refine ⟨fun h => ⟨Λ.comap (divPow K f n N), fun v => ?_, ?_⟩, ?_⟩
  · rw [Submodule.mem_comap, divPow_smul]
    exact h.lower v
  · rw [Submodule.map_comap_eq, range_divPow, inf_eq_right.2 h.upper]
  · rintro ⟨L, hL, rfl⟩
    refine ⟨fun s => ?_, ?_⟩
    · rw [← divPow_smul]
      exact Submodule.mem_map_of_mem (hL s)
    · rw [← range_divPow]
      exact LinearMap.map_le_range

/-- **Lattices in a band correspond to submodules with quotient finite projective over the
base.** -/
theorem IsBandDivisor.isFrameLattice_iff (hf : IsBandDivisor R f) {N : ℕ}
    {L : Submodule S (Fin n → S)} (hle : ∀ v : Fin n → S, f ^ (2 * N) • v ∈ L) :
    IsFrameLattice (L.map (divPow K f n N)) ↔
      Module.Projective R ((Fin n → S) ⧸ L) ∧ Module.Finite R ((Fin n → S) ⧸ L) := by
  rw [← hf.projective_iff hle]
  let e : L ≃ₗ[S] L.map (divPow K f n N) :=
    Submodule.equivMapOfInjective _ (divPow_injective N) L
  constructor
  · intro h
    obtain ⟨_, _⟩ := IsFrameLattice.projective_finite h
    exact ⟨.of_equiv e.symm, .equiv e.symm⟩
  · rintro ⟨_, _⟩
    have : Module.Projective S (L.map (divPow K f n N)) := .of_equiv e
    have : Module.Finite S (L.map (divPow K f n N)) := .equiv e
    exact isFrameLattice_of_projective (inBand_iff.2 ⟨L, hle, rfl⟩)

end Lattice

section Chart

open Polynomial

variable {x : S} {l : List (S →ₐ[R] R)}

/-- **The divisor of a graph chart is a band divisor.** -/
theorem IsGraphChart.isBandDivisor (h : IsGraphChart x l) :
    IsBandDivisor R (aeval x (graphPoly x l)) where
  regular s hs := by
    have := h.isSMulRegular_pow 1
    rw [pow_one] at this
    exact this (show _ • s = _ • (0 : S) by rw [smul_zero]; exact hs)
  projective_quotient e := by
    have := Module.Free.of_equiv
      (Polynomial.degreeLTEquiv R (List.replicate e l).flatten.length).symm
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective _ (h.quotient_pow_bijective e))
  finite_quotient e := by
    have := Module.Finite.equiv
      (Polynomial.degreeLTEquiv R (List.replicate e l).flatten.length).symm
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ (h.quotient_pow_bijective e))
  projective_of_projective_quotient n e L hle _ _ := by
    have hsurj : ∀ a : S, ∃ (p : R[X]) (b : S),
        a = aeval x p + aeval x (graphPoly x l) ^ e * b := fun a => by
      obtain ⟨p, hp⟩ := (h.quotient_pow_bijective e).2 (Ideal.Quotient.mk _ a)
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hp.symm)
      exact ⟨p, b, by rw [mul_comm, hb]; exact (add_sub_cancel _ _).symm⟩
    have hkill : ∀ q : (Fin n → S) ⧸ L, aeval x (graphPoly x l) ^ e • q = 0 := fun q => by
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective L q
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero L).2 (hle v)
    have h1 := projective_ker (P := Fin n → S) x _ h.flat hsurj (graphPoly x l ^ e)
      (map_pow _ _ _) hkill L.mkQ L.mkQ_surjective
    have h2 := finite_ker (P := Fin n → S) x _ h.flat hsurj (graphPoly x l ^ e)
      (map_pow _ _ _) hkill L.mkQ L.mkQ_surjective
    rw [Submodule.ker_mkQ] at h1 h2
    exact ⟨h1, h2⟩

end Chart

end BeilinsonDrinfeldGrassmannian
