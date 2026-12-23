import Canon.Algebra.Vertex.FreeBoson.Potts
import Canon.Lemmas.ComplementaryLemmas.IsingDecoupling.ZeroModes
import Mathlib.RepresentationTheory.Basic

noncomputable section

open Complex MvPolynomial

namespace FreeBoson.ZTwoOrbifold

open ComplementaryLemmas.IsingDecoupling

/-- Charge conjugation on a sector.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
private lemma chargeConj_single (nm : ℤ × ℤ) (b : Fock) :
    chargeConj (Finsupp.single nm b) =
      Finsupp.single (-nm) (aeval (fun i => -X i : ℕ ⊕ ℕ → Fock) b) := by
  simp [chargeConj, Finsupp.mapDomain_single]

/-- `ι` on a chiral momentum sector.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
private lemma chiralChargeConj_single (q : ℝ) (b : MvPolynomial ℕ ℂ) :
    chiralChargeConj (Finsupp.single q b) =
      Finsupp.single (-q) (aeval (fun i => -X i : ℕ → MvPolynomial ℕ ℂ) b) := by
  simp [chiralChargeConj, Finsupp.mapDomain_single]

/-- A sector sign on one sector.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
private lemma sectorSign_single (f : ℤ × ℤ → ℤ) (nm : ℤ × ℤ) (b : Fock) :
    sectorSign f (Finsupp.single nm b) = ((-1 : ℂ) ^ (f nm).natAbs) • Finsupp.single nm b := by
  simp [sectorSign]

/-- Membership in the orbifold states, componentwise.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
private lemma mem_orbifoldStates_iff (p : StateSpace × TwistedStateSpace) :
    p ∈ orbifoldStates ↔ chargeConj p.1 = p.1 ∧ twistedParity p.2 = p.2 := by
  rw [orbifoldStates, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp [involution, projection, Prod.ext_iff]

/-- A single sector of the right weight.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma single_mem_weightSpace {R : ℝ} {w : ℝ × ℝ} {nm : ℤ × ℤ} {p : Fock}
    (hp : p.IsWeightedHomogeneous (modeWeight 1) (w - conformalWeight R nm)) :
    Finsupp.single nm p ∈ weightSpace R w := by
  simp only [weightSpace, Submodule.mem_iInf, Submodule.mem_comap, Finsupp.lapply_apply,
    mem_weightedHomogeneousSubmodule]
  intro nm'
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hp
  · exact isWeightedHomogeneous_zero ℂ _ _

/-- `V_{nm}` has weight `(h_{nm}, h̄_{nm})`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma vertexState_mem_weightSpace {R : ℝ} {w : ℝ × ℝ} {nm : ℤ × ℤ}
    (h : conformalWeight R nm = w) : vertexState nm ∈ weightSpace R w :=
  single_mem_weightSpace (by rw [h, sub_self]; exact isWeightedHomogeneous_one ℂ _)

/-- `a_{-1} ā_{-1} |0⟩` has weight `(1, 1)`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma pair_mem_weightSpace {w : ℝ × ℝ} (h : w = (1, 1)) :
    Finsupp.single 0 (X (Sum.inl 0) * X (Sum.inr 0)) ∈ weightSpace 1 w := by
  refine single_mem_weightSpace ?_
  convert (isWeightedHomogeneous_X ℂ (modeWeight 1) (Sum.inl 0)).mul
    (isWeightedHomogeneous_X ℂ (modeWeight 1) (Sum.inr 0)) using 1
  subst h
  norm_num [modeWeight, conformalWeight, momentumWinding]

/-- A twisted state concentrated over one fixed point.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma hasTwistedWeight_single {w : ℝ × ℝ} {i : Fin 2} {p : Fock}
    (hp : p.IsWeightedHomogeneous (modeWeight (1 / 2)) (w - (1 / 16, 1 / 16))) :
    HasTwistedWeight (Finsupp.single i p) w := by
  intro j
  rw [Finsupp.single_apply]
  split_ifs
  · exact hp
  · exact isWeightedHomogeneous_zero ℂ _ _

/-- `σᵢ` has weight `(1/16, 1/16)`.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
private lemma hasTwistedWeight_twistField {w : ℝ × ℝ} {i : Fin 2} (h : w = (1 / 16, 1 / 16)) :
    HasTwistedWeight (twistField i) w :=
  hasTwistedWeight_single (by rw [h, sub_self]; exact isWeightedHomogeneous_one ℂ _)

/-- `τᵢ` has weight `(9/16, 9/16)`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma hasTwistedWeight_twistPartner {w : ℝ × ℝ} {i : Fin 2}
    (h : w = (9 / 16, 9 / 16)) : HasTwistedWeight (twistPartner i) w := by
  refine hasTwistedWeight_single ?_
  convert (isWeightedHomogeneous_X ℂ (modeWeight (1 / 2)) (Sum.inl 0)).mul
    (isWeightedHomogeneous_X ℂ (modeWeight (1 / 2)) (Sum.inr 0)) using 1
  subst h
  norm_num [modeWeight]

/-- The zero twisted state has every weight.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma hasTwistedWeight_zero {w : ℝ × ℝ} : HasTwistedWeight 0 w :=
  fun _ => isWeightedHomogeneous_zero _ _ _

/-- The Fock-space norm `⟨a^d|a^d⟩ = ∏ₖ (k+1)^{d_k} d_k!` of the oscillator monomial `a^d`, where
`Sum.inl k` and `Sum.inr k` stand for `a_{-(k+1)}` and `ā_{-(k+1)}` (from `[a_m, a_n] = m δ_{m+n}`).
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
def fockNorm (d : ℕ ⊕ ℕ →₀ ℕ) : ℕ := d.prod fun v e => (Sum.elim id id v + 1) ^ e * e.factorial

/-- The Fock-space (Shapovalov) form on `StateSpace`, antilinear in the first argument: the sectors
`(n, m)` are orthonormal (`⟨V_{nm}|V_{nm}⟩ = 1`), distinct oscillator monomials are orthogonal, and
`⟨a^d|a^d⟩ = fockNorm d`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
def fockForm (ψ χ : StateSpace) : ℂ :=
  ψ.sum fun nm p => (AddMonoidAlgebra.coeff p).sum fun d c => star c * fockNorm d * coeff d (χ nm)

/-- `fockForm` is additive in its first argument.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma fockForm_add_left (ψ ψ' χ : StateSpace) :
    fockForm (ψ + ψ') χ = fockForm ψ χ + fockForm ψ' χ := by
  refine Finsupp.sum_add_index' (fun _ => by simp) fun _ p q => ?_
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by simp [add_mul]

/-- `fockForm` is antilinear in its first argument.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma fockForm_smul_left (a : ℂ) (ψ χ : StateSpace) :
    fockForm (a • ψ) χ = star a * fockForm ψ χ := by
  rw [fockForm, fockForm, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun nm _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun d _ => ?_
  simp [mul_assoc]

/-- `fockForm` on a vertex state `V_{nm}` in the first argument.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma fockForm_vertexState_left (nm : ℤ × ℤ) (χ : StateSpace) :
    fockForm (vertexState nm) χ = coeff 0 (χ nm) := by
  rw [vertexState, fockForm, Finsupp.sum_single_index (by simp), ← C_1, sum_C (by simp)]
  simp [fockNorm]

/-- `fockForm` on a monomial in one sector.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
private lemma fockForm_single_left (nm : ℤ × ℤ) (d : ℕ ⊕ ℕ →₀ ℕ) (c : ℂ) (χ : StateSpace) :
    fockForm (Finsupp.single nm (monomial d c)) χ = star c * fockNorm d * coeff d (χ nm) := by
  rw [fockForm, Finsupp.sum_single_index (by simp), sum_monomial_eq (by simp)]

/-- The `ι`-even vertex states `V⁺_{nm}`, the twist fields `σᵢ` and their partners `τᵢ` are states
of the orbifold model.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
theorem mem_orbifoldStates (nm : ℤ × ℤ) (i : Fin 2) :
    (vertexStatePlus nm, 0) ∈ orbifoldStates ∧ (0, twistField i) ∈ orbifoldStates ∧
      (0, twistPartner i) ∈ orbifoldStates := by
  simp [mem_orbifoldStates_iff, vertexStatePlus, vertexState, chargeConj_single, twistedParity,
    twistField, twistPartner, add_comm]

/-- Neither `V_{1,0}` (not `ι`-even) nor `a_{-1/2} σ₁` (odd oscillator number) is a state of the
orbifold model.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
theorem not_mem_orbifoldStates :
    (vertexState (1, 0), 0) ∉ orbifoldStates ∧
      ((0 : StateSpace), Finsupp.single 0 (X (Sum.inl 0))) ∉ orbifoldStates := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [orbifoldStates, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
  · have h1 := congrArg (fun p => p.1 (-1, 0)) h
    simp [involution, projection, vertexState, chargeConj_single] at h1
  · have h1 := congrArg (fun p => p.2 0) h
    simp only [involution, LinearMap.prodMap_apply, twistedParity,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, AlgHom.toLinearMap_apply,
      aeval_X, Finsupp.single_eq_same, Module.End.one_apply] at h1
    exact X_ne_zero (Sum.inl 0) (CharZero.neg_eq_self_iff.mp h1)

/-- In the rational orbifold, `cos √N φ = ½(V_{√N} + V_{-√N})` and the stress tensor
`½ a_{-1}² |0⟩` belong to `A_N/ℤ₂`.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
theorem mem_orbifoldChiralAlgebra (N : ℕ) :
    Finsupp.single (Real.sqrt N) 1 + Finsupp.single (-Real.sqrt N) 1 ∈ orbifoldChiralAlgebra N ∧
      Finsupp.single 0 (X 0 ^ 2) ∈ orbifoldChiralAlgebra N := by
  refine ⟨Submodule.mem_inf.mpr ⟨add_mem (Finsupp.single_mem_supported ℂ _ ⟨1, by simp⟩)
    (Finsupp.single_mem_supported ℂ _ ⟨-1, by simp⟩), ?_⟩,
    Submodule.mem_inf.mpr ⟨Finsupp.single_mem_supported ℂ _ ⟨0, by simp⟩, ?_⟩⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, map_add, chiralChargeConj_single,
      chiralChargeConj_single]
    simp only [map_one, neg_neg, Module.End.one_apply]
    abel
  · simp [chiralChargeConj_single]

/-- The `U(1)` current `J = a_{-1}|0⟩` is `ι`-odd, so not in `A_N/ℤ₂`.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
theorem current_not_mem_orbifoldChiralAlgebra (N : ℕ) :
    Finsupp.single 0 (X 0) ∉ orbifoldChiralAlgebra N := by
  intro h
  have h1 := congrArg (· 0) (LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2)
  simp only [LinearMap.sub_apply, Module.End.one_apply, chiralChargeConj_single, aeval_X,
    neg_zero, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
    Pi.zero_apply, sub_eq_zero] at h1
  exact X_ne_zero 0 (CharZero.neg_eq_self_iff.mp h1)

/-- The weight spaces exclude states of the wrong weight: at `R = 1` the vacuum `V_{0,0}` (weight
`(0, 0)`) is not of weight `(1, 0)`, and `V_{1,0}` (weight `(1/2, 1/2)`) is not of weight `(0, 0)`.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
theorem vertexState_not_mem_weightSpace :
    vertexState 0 ∉ weightSpace 1 (1, 0) ∧ vertexState (1, 0) ∉ weightSpace 1 (0, 0) := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩ <;>
    simp only [weightSpace, Submodule.mem_iInf, Submodule.mem_comap, Finsupp.lapply_apply,
      mem_weightedHomogeneousSubmodule] at hv
  · have h := @hv 0 0 (by simp [vertexState])
    norm_num [conformalWeight, Prod.ext_iff] at h
  · have h := @hv (1, 0) 0 (by simp [vertexState])
    norm_num [conformalWeight, momentumWinding, Prod.ext_iff] at h

/-- Test (6.40): `ε⁽¹⁾ ⊗ ε⁽²⁾ = -∂φ∂̄φ̄`, i.e. `a_{-1} ā_{-1} |0⟩` (with `J = i∂φ`).
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem decouplingState_two_two :
    decouplingState 2 2 = (mode 1 (-1) (modeBar 1 (-1) (vertexState 0)), 0) := by
  simp [decouplingState, mode, modeBar, oscillatorMode, vertexState]

/-- Every state `a⁽¹⁾ ⊗ b⁽²⁾` has conformal weight `(h_a + h_b, h_a + h_b)` at `R = 1`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem decouplingState_weight (a b : Fin 3) :
    (decouplingState a b).1 ∈
        weightSpace 1 (isingWeight a + isingWeight b, isingWeight a + isingWeight b) ∧
      HasTwistedWeight (decouplingState a b).2
        (isingWeight a + isingWeight b, isingWeight a + isingWeight b) := by
  fin_cases a <;> fin_cases b <;>
    dsimp only [decouplingState, vertexStatePlus, isingWeight, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val] <;> dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] <;>
    refine ⟨?_, ?_⟩ <;>
    repeat' (first
      | with_reducible exact Submodule.zero_mem _
      | with_reducible exact hasTwistedWeight_zero
      | with_reducible apply pair_mem_weightSpace
      | with_reducible apply hasTwistedWeight_twistField
      | with_reducible apply hasTwistedWeight_twistPartner
      | with_reducible apply vertexState_mem_weightSpace
      | with_reducible apply Submodule.add_mem
      | with_reducible apply Submodule.sub_mem
      | with_reducible apply Submodule.smul_mem) <;>
    norm_num [conformalWeight, momentumWinding]

/-- The zero mode `L₀` of the stress tensor of the first Ising model has the weight of `a` on
`a⁽¹⁾ ⊗ b⁽²⁾`, and that of the second the weight of `b`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem isingEnergy_decouplingState (i : Fin 2) (a b : Fin 3) :
    isingEnergy i (decouplingState a b) = (isingWeight (![a, b] i) : ℂ) • decouplingState a b := by
  have hsmul : ∀ {c w : ℂ} {x : StateSpace}, isingEnergy i (x, 0) = w • (x, 0) →
      isingEnergy i (c • x, 0) = w • (c • x, 0) := fun {c w x} hx => by
    rw [← smul_zero c, ← Prod.smul_mk, map_smul, hx, smul_comm]
  have h : ∃ w : ℂ, isingEnergy i (decouplingState a b) = w • decouplingState a b ∧
      w = isingWeight (![a, b] i) := by
    fin_cases a <;> fin_cases b
    · exact ⟨0, (isingEnergy_vacuum i).trans (zero_smul _ _).symm, by
        fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, isingEnergy_twistField i 1, by fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, hsmul (isingEnergy_cos_sub i), by fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, isingEnergy_twistField i 0, by fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, isingEnergy_spin i, by fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, isingEnergy_twistPartner i 0, by fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, hsmul (isingEnergy_cos_add i), by fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, isingEnergy_twistPartner i 1, by fin_cases i <;> simp [isingWeight]⟩
    · exact ⟨_, isingEnergy_pair i, by fin_cases i <;> simp [isingWeight]⟩
  obtain ⟨w, hw, rfl⟩ := h
  exact hw

/-- Every state `a⁽¹⁾ ⊗ b⁽²⁾` is a state of the orbifold model.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem decouplingState_mem (a b : Fin 3) : decouplingState a b ∈ orbifoldStates := by
  rw [mem_orbifoldStates_iff]
  fin_cases a <;> fin_cases b <;>
    simp [decouplingState, vertexStatePlus, vertexState, chargeConj_single, twistedParity,
      twistField, twistPartner] <;> abel

/-- The symmetry `σ₁ ↔ σ₂` of the orbifold interchanges the two Ising models.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem d4Generator_one_decouplingState (a b : Fin 3) :
    d4Generator 1 (decouplingState a b) = decouplingState b a := by
  fin_cases a <;> fin_cases b <;>
    simp [decouplingState, d4Generator, vertexStatePlus, vertexState, sectorSign_single,
      twistField, twistPartner, Finsupp.mapDomain_single, -Finsupp.smul_single] <;> module

/-- The symmetry `σ₁ ↦ -σ₁` of the orbifold is the spin flip of the first Ising model.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem d4Generator_zero_decouplingState (a b : Fin 3) :
    d4Generator 0 (decouplingState a b) = (if a = 1 then -1 else 1 : ℂ) • decouplingState a b := by
  fin_cases a <;> fin_cases b <;>
    simp [decouplingState, d4Generator, vertexStatePlus, vertexState, sectorSign_single,
      twistField, twistPartner]

/-- `T⁽¹⁾ + T⁽²⁾ = ½ a_{-1}² |0⟩ = L_{-2}|0⟩`, the stress tensor of the `c = 1` boson.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem isingStressTensor_add :
    isingStressTensor 0 + isingStressTensor 1 =
      (2 : ℂ)⁻¹ • mode 1 (-1) (mode 1 (-1) (vertexState 0)) := by
  have h : mode 1 (-1) (mode 1 (-1) (vertexState 0)) = Finsupp.single 0 (X (Sum.inl 0) ^ 2) := by
    simp [mode, oscillatorMode, vertexState, sq]
  rw [h]
  simp only [isingStressTensor, ← Finsupp.smul_single, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one]
  module

/-- Each `T⁽ⁱ⁾` has weight `(2, 0)` at `R = 1`: `cos 2φ` is the sector `(1, 2)`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem isingStressTensor_weight (i : Fin 2) : isingStressTensor i ∈ weightSpace 1 (2, 0) := by
  rw [isingStressTensor, ← Finsupp.smul_single]
  refine add_mem (Submodule.smul_mem _ _ (single_mem_weightSpace ?_)) (Submodule.smul_mem _ _
    (add_mem (vertexState_mem_weightSpace ?_) (vertexState_mem_weightSpace ?_)))
  · convert (isWeightedHomogeneous_X ℂ (modeWeight 1) (Sum.inl 0)).pow 2 using 1
    all_goals norm_num [modeWeight, conformalWeight, momentumWinding]
  all_goals norm_num [conformalWeight, momentumWinding]

/-- `τ⁽¹⁾ + τ⁽²⁾ = ½ ā_{-1}² |0⟩ = L̄_{-2}|0⟩`, the antiholomorphic stress tensor of the `c = 1`
boson.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem isingStressTensorBar_add :
    isingStressTensorBar 0 + isingStressTensorBar 1 =
      (2 : ℂ)⁻¹ • modeBar 1 (-1) (modeBar 1 (-1) (vertexState 0)) := by
  have h : modeBar 1 (-1) (modeBar 1 (-1) (vertexState 0)) =
      Finsupp.single 0 (X (Sum.inr 0) ^ 2) := by
    simp [modeBar, oscillatorMode, vertexState, sq]
  rw [h]
  simp only [isingStressTensorBar, ← Finsupp.smul_single, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one]
  module

/-- Each `τ⁽ⁱ⁾` has weight `(0, 2)` at `R = 1`: `cos 2φ̄` is the sector `(1, -2)`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem isingStressTensorBar_weight (i : Fin 2) :
    isingStressTensorBar i ∈ weightSpace 1 (0, 2) := by
  rw [isingStressTensorBar, ← Finsupp.smul_single]
  refine add_mem (Submodule.smul_mem _ _ (single_mem_weightSpace ?_)) (Submodule.smul_mem _ _
    (add_mem (vertexState_mem_weightSpace ?_) (vertexState_mem_weightSpace ?_)))
  · convert (isWeightedHomogeneous_X ℂ (modeWeight 1) (Sum.inr 0)).pow 2 using 1
    all_goals norm_num [modeWeight, conformalWeight, momentumWinding]
  all_goals norm_num [conformalWeight, momentumWinding]

/-- The Gram conditions of two commuting `c = ½` Virasoro algebras on `T⁽¹⁾, T⁽²⁾` in the
Fock-space form: `⟨T⁽¹⁾|T⁽²⁾⟩ = 0` and `⟨T⁽ⁱ⁾|T⁽ⁱ⁾⟩ = c/2 = ¼`. With `‖a_{-1}²|0⟩‖² = 2` and
`T⁽ⁱ⁾ = ¼ a_{-1}²|0⟩ ± y(V_{1,2} + V_{-1,-2})` they read `1/8 - 2y² = 0` and `1/8 + 2y² = ¼`,
so they fix the coefficient `y = ¼` of `(V_{1,2} + V_{-1,-2})`, i.e. `±½ cos 2φ`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem fockForm_isingStressTensor :
    fockForm (isingStressTensor 0) (isingStressTensor 1) = 0 ∧
      ∀ i, fockForm (isingStressTensor i) (isingStressTensor i) = 1 / 4 := by
  refine ⟨?_, fun i => ?_⟩ <;> [skip; fin_cases i] <;>
    simp only [isingStressTensor, X_pow_eq_monomial, smul_monomial, fockForm_add_left,
      fockForm_smul_left, fockForm_single_left, fockForm_vertexState_left] <;>
    norm_num [vertexState, coeff_monomial, fockNorm]

/-- The Gram conditions of two commuting `c̄ = ½` Virasoro algebras on `τ⁽¹⁾, τ⁽²⁾` in the
Fock-space form: `⟨τ⁽¹⁾|τ⁽²⁾⟩ = 0` and `⟨τ⁽ⁱ⁾|τ⁽ⁱ⁾⟩ = ¼`; they fix the coefficient `±½ cos 2φ̄`.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
theorem fockForm_isingStressTensorBar :
    fockForm (isingStressTensorBar 0) (isingStressTensorBar 1) = 0 ∧
      ∀ i, fockForm (isingStressTensorBar i) (isingStressTensorBar i) = 1 / 4 := by
  refine ⟨?_, fun i => ?_⟩ <;> [skip; fin_cases i] <;>
    simp only [isingStressTensorBar, X_pow_eq_monomial, smul_monomial, fockForm_add_left,
      fockForm_smul_left, fockForm_single_left, fockForm_vertexState_left] <;>
    norm_num [vertexState, coeff_monomial, fockNorm]

/-- The three twist operators have weight `(1/16, 1/16)` at the Potts radius `R = ½√2`.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
theorem twistOperator_weight (i : Fin 3) :
    (twistOperator i).1 ∈ weightSpace pottsRadius (1 / 16, 1 / 16) ∧
      HasTwistedWeight (twistOperator i).2 (1 / 16, 1 / 16) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · exact ⟨Submodule.zero_mem _, hasTwistedWeight_twistField rfl⟩
  · exact ⟨Submodule.zero_mem _, hasTwistedWeight_twistField rfl⟩
  · refine ⟨Submodule.smul_mem _ _ (add_mem (vertexState_mem_weightSpace ?_)
      (vertexState_mem_weightSpace ?_)), hasTwistedWeight_zero⟩ <;>
    norm_num [conformalWeight, momentumWinding, pottsRadius, div_pow, h2]

/-- The three twist operators are states of the orbifold model.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
theorem twistOperator_mem (i : Fin 3) : twistOperator i ∈ orbifoldStates := by
  fin_cases i <;>
    simp [twistOperator, mem_orbifoldStates_iff, vertexStatePlus, vertexState, chargeConj_single,
      twistedParity, twistField, add_comm]

/-- The `D₄` generators of (6.36) act on `σ₁, σ₂, σ₃` as the Potts permutations `s₁ ↦ -s₁` and
`s₁ ↔ s₂` act on the Ashkin–Teller spins `s₁, s₂, s₁s₂`: `(-σ₁, σ₂, -σ₃)` and `(σ₂, σ₁, σ₃)`.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
theorem d4Generator_twistOperator :
    (d4Generator 0 (twistOperator 0) = -twistOperator 0 ∧
      d4Generator 0 (twistOperator 1) = twistOperator 1 ∧
      d4Generator 0 (twistOperator 2) = -twistOperator 2) ∧
    (d4Generator 1 (twistOperator 0) = twistOperator 1 ∧
      d4Generator 1 (twistOperator 1) = twistOperator 0 ∧
      d4Generator 1 (twistOperator 2) = twistOperator 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [d4Generator, twistOperator, sectorSign_single, vertexStatePlus, vertexState, twistField,
      Finsupp.mapDomain_single]
  abel

end FreeBoson.ZTwoOrbifold

namespace FourStatePotts

/-- The Potts permutation exchanging the two Ising spins, `(s₁, s₂) ↦ (s₂, s₁)`.
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
def swapSpins : Equiv.Perm State := Equiv.swap ![1, -1] ![-1, 1]

/-- The Potts permutation `(s₁, s₂) ↦ (-s₁, s₂)`.
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
def flipFirst : Equiv.Perm State :=
  Equiv.swap ![1, 1] ![-1, 1] * Equiv.swap ![1, -1] ![-1, -1]

/-- The Ashkin–Teller spins are the three nontrivial characters of `ℤ₂ × ℤ₂`: each sums to zero
over the four Potts states and distinct ones are orthogonal.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
theorem spin_orthogonal :
    ∀ i j : Fin 3, ∑ s : State, (spin i s : ℤ) * spin j s = if i = j then 4 else 0 := by
  decide

/-- The symmetry group has order `24 = |S₃| · |ℤ₂ × ℤ₂|`.
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
theorem card_perm_state : Fintype.card (Equiv.Perm State) = 24 := by
  simp [Fintype.card_perm, Fintype.card_units_int]
  rfl

/-- `s₁ ↔ s₂` maps `(σ₁, σ₂, σ₃)` to `(σ₂, σ₁, σ₃)`: an odd permutation of the four states fixes
`σ₃` (the sign-product-one form of (6.39), not the rotation representation).
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
theorem symmetryRep_swapSpins :
    symmetryRep swapSpins (spinObservable 0) = spinObservable 1 ∧
      symmetryRep swapSpins (spinObservable 1) = spinObservable 0 ∧
      symmetryRep swapSpins (spinObservable 2) = spinObservable 2 := by
  have h : ∀ i : Fin 3, ∀ s : State, spin i (swapSpins.symm s) = spin (![1, 0, 2] i) s := by
    decide
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;>
    show spinObservable _ (swapSpins.symm s) = _ <;>
    simp only [spinObservable] <;> rw [h] <;> rfl

/-- `s₁ ↦ -s₁` maps `(σ₁, σ₂, σ₃)` to `(-σ₁, σ₂, -σ₃)`.
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
theorem symmetryRep_flipFirst :
    symmetryRep flipFirst (spinObservable 0) = -spinObservable 0 ∧
      symmetryRep flipFirst (spinObservable 1) = spinObservable 1 ∧
      symmetryRep flipFirst (spinObservable 2) = -spinObservable 2 := by
  have h : ∀ i : Fin 3, ∀ s : State, spin i (flipFirst.symm s) = ![-1, 1, -1] i * spin i s := by
    decide
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;>
    show spinObservable _ (flipFirst.symm s) = _ <;>
    simp only [spinObservable, Pi.neg_apply] <;> rw [h] <;> simp

/-- `S₄` acts faithfully on the observables.
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
theorem symmetryRep_injective : Function.Injective symmetryRep := by
  intro g h hgh
  have key : ∀ s, g.symm s = h.symm s := by
    intro s
    have := congrArg (fun T : Module.End ℂ (State → ℂ) =>
      T (fun t => if t = g.symm s then (1 : ℂ) else 0) s) hgh
    change (if g.symm s = g.symm s then (1 : ℂ) else 0) =
      (if h.symm s = g.symm s then (1 : ℂ) else 0) at this
    by_contra hs
    simp [Ne.symm hs] at this
  exact Equiv.symm_bijective.injective (Equiv.ext key)

/-- `symmetryRep` is Mathlib's permutation representation `Representation.ofMulAction` of
`Equiv.Perm State` on `ℂ[State]`, transported to functions along `MonoidAlgebra.coeffLinearEquiv`
and `Finsupp.linearEquivFunOnFinite`.
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
theorem symmetryRep_comp_eq_ofMulAction (g : Equiv.Perm State) :
    symmetryRep g ∘ₗ ((MonoidAlgebra.coeffLinearEquiv ℂ).trans
        (Finsupp.linearEquivFunOnFinite ℂ ℂ State)).toLinearMap =
      ((MonoidAlgebra.coeffLinearEquiv ℂ).trans
        (Finsupp.linearEquivFunOnFinite ℂ ℂ State)).toLinearMap ∘ₗ
        Representation.ofMulAction ℂ (Equiv.Perm State) State g := by
  refine LinearMap.ext fun f => funext fun s => ?_
  show ((MonoidAlgebra.coeffLinearEquiv ℂ).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ State) f)
    (g.symm s) = _
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.linearEquivFunOnFinite_apply, Representation.coeff_ofMulAction, Equiv.Perm.smul_def,
    Equiv.Perm.inv_def]

end FourStatePotts

