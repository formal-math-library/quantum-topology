import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Topology.Instances.AddCircle.Defs
/-!
# The free boson on a circle

The momentum lattice of a compactified free boson, its characters and torus partition function, its
Fock spaces with the modes of the two currents, the states of its vertex operators, and the known
theories of central charge one.
-/

open Complex MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FreeBoson

/-- A field `φ : X → ℝ` on the worldsheet `X`, reduced modulo `2πR` (`φ ∼ φ + 2πR`) to a field of
the compactified boson, valued in the circle `AddCircle (2πR)`.
See more: Dijkgraaf thesis, §6.1, eq. (6.1), pp. 90-91.
Catalogue: qt-con-free-boson-compactified-on-a-circle-of-radius-r. -/
noncomputable def compactify (X : Type*) [TopologicalSpace X] (R : ℝ) (φ : C(X, ℝ)) :
    C(X, AddCircle (2 * Real.pi * R)) :=
  (ContinuousMap.mk _ (AddCircle.continuous_mk' (2 * Real.pi * R))).comp φ

/-- Momentum and winding numbers `(n, m)` ↦ momenta `(p, p̄) = (n/R + mR/2, n/R - mR/2)`.
See more: Dijkgraaf thesis, §6.1, eq. (6.9)-(6.11), p. 92.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
noncomputable def momentumWinding (R : ℝ) : ℤ × ℤ →+ ℝ × ℝ where
  toFun nm := (nm.1 / R + nm.2 * R / 2, nm.1 / R - nm.2 * R / 2)
  map_zero' := by
    simp only [Prod.fst_zero, Int.cast_zero, zero_div, Prod.snd_zero, zero_mul, add_zero,
      sub_self, Prod.mk_eq_zero, and_self]
  map_add' a b := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] <;> ring

/-- The momentum lattice `Γ_R ⊆ ℝ²`: the Lorentz boost by `R` of the lattice `Γ^{1,1}`.
See more: Dijkgraaf thesis, §6.1, eq. (6.2)-(6.3), (6.5), p. 91.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
noncomputable def momentumLattice (R : ℝ) : AddSubgroup (ℝ × ℝ) := (momentumWinding R).range

/-- The `U(1)` current-algebra character of charge `p`: `χ_p(τ) = q^{p²/2} / η(τ)`, `q = e^{2πiτ}`.
See more: Dijkgraaf thesis, §6.1, eq. (6.8), p. 92.
Catalogue: qt-def-u-1-current-algebra-character. -/
noncomputable def u1Character (p : ℝ) (τ : ℂ) : ℂ :=
  cexp (Real.pi * I * τ * (p : ℂ) ^ 2) / ModularForm.eta τ

/-- The torus partition function `Z_R = |η|⁻² ∑_{Γ_R} q^{p²/2} q̄^{p̄²/2} = ∑ χ_p · conj χ_p̄`.
See more: Dijkgraaf thesis, §6.1, eq. (6.2)-(6.3), (6.5), p. 91.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
noncomputable def partitionFunction (R : ℝ) (τ : ℂ) : ℂ :=
  ∑' p : momentumLattice R,
    u1Character (p : ℝ × ℝ).1 τ * starRingEnd ℂ (u1Character (p : ℝ × ℝ).2 τ)

/-- The oscillator Fock space: `Sum.inl k` is `a_{-(k+1)}` and `Sum.inr k` is `ā_{-(k+1)}`.
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
abbrev Fock : Type := MvPolynomial (ℕ ⊕ ℕ) ℂ

/-- The state space of the compactified boson: the Fock space in each sector `(n, m)`.
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
abbrev StateSpace : Type := ℤ × ℤ →₀ Fock

/-- The `n`-th mode of one chirality: for `n < 0` multiplication by `osc (-n-1)`; for `n > 0`
`n ∂/∂(osc (n-1))`; for `n = 0` multiplication of the sector `(n, m)` by its charge.
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
noncomputable def oscillatorMode (osc : ℕ → ℕ ⊕ ℕ) (charge : ℤ × ℤ → ℝ) (n : ℤ) :
    Module.End ℂ StateSpace :=
  if n < 0 then Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (X (osc ((-n).toNat - 1))))
  else if n = 0 then Finsupp.lsum ℂ fun nm => ((charge nm : ℝ) : ℂ) • Finsupp.lsingle nm
  else Finsupp.mapRange.linearMap ((n : ℂ) • (pderiv (osc (n.toNat - 1))).toLinearMap)

/-- The modes `a_n` of the current `J(z) = i∂φ(z) = ∑ a_n z^{-n-1}`; `[a_m, a_n] = m δ_{m+n,0}`.
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
noncomputable def mode (R : ℝ) : ℤ → Module.End ℂ StateSpace :=
  oscillatorMode Sum.inl fun nm => (momentumWinding R nm).1

/-- The modes `ā_n` of the antiholomorphic current `J̄(z̄) = i∂̄φ̄(z̄)`.
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
noncomputable def modeBar (R : ℝ) : ℤ → Module.End ℂ StateSpace :=
  oscillatorMode Sum.inr fun nm => (momentumWinding R nm).2

/-- The current `J(z) = i∂φ(z) = ∑ a_n z^{-n-1}`, packaged as Mathlib's `VertexOperator`:
`(current R)[[n]] = a_n`. Every state is killed by `a_n` for `n ≫ 0` (the pole bound).
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
noncomputable def current (R : ℝ) : VertexOperator ℂ StateSpace :=
  VertexOperator.of_coeff (fun k => mode R (-k - 1)) fun x => by
    classical
    have hfin : {j : ℕ | ∃ nm ∈ x.support, Sum.inl j ∈ (x nm).vars}.Finite := by
      refine ((x.support.biUnion fun nm => (x nm).vars).preimage Sum.inl
        Sum.inl_injective.injOn).finite_toSet.subset ?_
      rintro j ⟨nm, hnm, hj⟩
      simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨nm, hnm, hj⟩
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨-(N : ℤ) - 2, fun k hk => ?_⟩
    by_contra hlt
    apply hk
    have h1 : ¬ (-k - 1 < 0) := by omega
    have h2 : -k - 1 ≠ 0 := by omega
    simp only [mode, oscillatorMode, h1, h2, if_false]
    ext nm
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hnm : nm ∈ x.support
    · rw [pderiv_eq_zero_of_notMem_vars, smul_zero]
      intro hv
      have := hN ⟨nm, hnm, hv⟩
      omega
    · rw [Finsupp.notMem_support_iff.mp hnm, map_zero, smul_zero]

/-- The antiholomorphic current `J̄(z̄) = i∂̄φ̄(z̄) = ∑ ā_n z̄^{-n-1}`, packaged as Mathlib's
`VertexOperator`: `(currentBar R)[[n]] = ā_n`.
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
noncomputable def currentBar (R : ℝ) : VertexOperator ℂ StateSpace :=
  VertexOperator.of_coeff (fun k => modeBar R (-k - 1)) fun x => by
    classical
    have hfin : {j : ℕ | ∃ nm ∈ x.support, Sum.inr j ∈ (x nm).vars}.Finite := by
      refine ((x.support.biUnion fun nm => (x nm).vars).preimage Sum.inr
        Sum.inr_injective.injOn).finite_toSet.subset ?_
      rintro j ⟨nm, hnm, hj⟩
      simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨nm, hnm, hj⟩
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨-(N : ℤ) - 2, fun k hk => ?_⟩
    by_contra hlt
    apply hk
    have h1 : ¬ (-k - 1 < 0) := by omega
    have h2 : -k - 1 ≠ 0 := by omega
    simp only [modeBar, oscillatorMode, h1, h2, if_false]
    ext nm
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hnm : nm ∈ x.support
    · rw [pderiv_eq_zero_of_notMem_vars, smul_zero]
      intro hv
      have := hN ⟨nm, hnm, hv⟩
      omega
    · rw [Finsupp.notMem_support_iff.mp hnm, map_zero, smul_zero]

/-- The `U(1) × U(1)` current algebra: the Lie algebra generated by the modes of `J` and `J̄`.
See more: Dijkgraaf thesis, §6.1, p. 92.
Catalogue: qt-def-u-1-current-algebra. -/
noncomputable def currentAlgebra (R : ℝ) : LieSubalgebra ℂ (Module.End ℂ StateSpace) :=
  LieSubalgebra.lieSpan ℂ _ (Set.range (mode R) ∪ Set.range (modeBar R))

/-- The state `V_{p,p̄}(0)|0⟩` of `V_{p,p̄} = exp(ipφ + ip̄φ̄)`, `(p, p̄)` from `(n, m)`.
`vertexState 0` is the vacuum `|0⟩`.
See more: Dijkgraaf thesis, §6.1, eq. (6.9)-(6.11), p. 92.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
noncomputable def vertexState (nm : ℤ × ℤ) : StateSpace := Finsupp.single nm 1

/-- The conformal weights `(h, h̄) = (p²/2, p̄²/2)` of `V_{nm}`.
See more: Dijkgraaf thesis, §6.1, eq. (6.9)-(6.11), p. 92.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
noncomputable def conformalWeight (R : ℝ) (nm : ℤ × ℤ) : ℝ × ℝ :=
  ((momentumWinding R nm).1 ^ 2 / 2, (momentumWinding R nm).2 ^ 2 / 2)

/-- The spin `s = h - h̄` of `V_{nm}`.
See more: Dijkgraaf thesis, §6.1, eq. (6.9)-(6.11), p. 92.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
noncomputable def spin (R : ℝ) (nm : ℤ × ℤ) : ℝ :=
  (conformalWeight R nm).1 - (conformalWeight R nm).2

/-- Charge conjugation `φ ↦ -φ`: `(n, m) ↦ (-n, -m)` and every oscillator to its negative.
See more: Dijkgraaf thesis, §6.1, eq. (6.9)-(6.11), p. 92.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
noncomputable def chargeConj : Module.End ℂ StateSpace :=
  (Finsupp.lmapDomain Fock ℂ Neg.neg).comp
    (Finsupp.mapRange.linearMap (aeval fun i => -X i : Fock →ₐ[ℂ] Fock).toLinearMap)

/-- The charge-conjugation-even state `V⁺_{nm} = √2 cos(pφ + p̄φ̄) = (V_{p,p̄} + V_{-p,-p̄})/√2`.
See more: Dijkgraaf thesis, §6.1, eq. (6.9)-(6.11), p. 92.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
noncomputable def vertexStatePlus (nm : ℤ × ℤ) : StateSpace :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (vertexState nm + vertexState (-nm))

/-- The charge-conjugation-odd state `V⁻_{nm} = √2 sin(pφ + p̄φ̄) = (V_{p,p̄} - V_{-p,-p̄})/(√2 i)`.
See more: Dijkgraaf thesis, §6.1, eq. (6.9)-(6.11), p. 92.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
noncomputable def vertexStateMinus (nm : ℤ × ℤ) : StateSpace :=
  ((Real.sqrt 2 : ℂ) * I)⁻¹ • (vertexState nm - vertexState (-nm))

/-- The electric operator `V_{n,0}`, of winding zero.
See more: Dijkgraaf thesis, §6.1, eq. (6.12), p. 92.
Catalogue: qt-def-electric-and-magnetic-operators-of-the-compactified-boson. -/
noncomputable def electricState (n : ℤ) : StateSpace := vertexState (n, 0)

/-- The magnetic (vortex) operator `V_{0,m}`, of momentum number zero.
See more: Dijkgraaf thesis, §6.1, eq. (6.12), p. 92.
Catalogue: qt-def-electric-and-magnetic-operators-of-the-compactified-boson. -/
noncomputable def magneticState (m : ℤ) : StateSpace := vertexState (0, m)

/-- Currents at `R = √2`: `J₁ = cos √2φ`, `J₂ = sin √2φ`, `J₃ = i∂φ/√2`; `e^{±i√2φ}` is `±(1, 1)`.
See more: Dijkgraaf thesis, §6.1.1, eq. (6.20)-(6.21), p. 94.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
noncomputable def su2Current : Fin 3 → StateSpace :=
  ![(2 : ℂ)⁻¹ • (vertexState (1, 1) + vertexState (-1, -1)),
    (2 * I)⁻¹ • (vertexState (1, 1) - vertexState (-1, -1)),
    ((Real.sqrt 2 : ℂ))⁻¹ • mode (Real.sqrt 2) (-1) (vertexState 0)]

/-- The antiholomorphic currents `J̄ᵢ` at `R = √2`, built from `φ̄`; `e^{±i√2φ̄}` is `±(1, -1)`.
See more: Dijkgraaf thesis, §6.1.1, eq. (6.20)-(6.21), p. 94.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
noncomputable def su2CurrentBar : Fin 3 → StateSpace :=
  ![(2 : ℂ)⁻¹ • (vertexState (1, -1) + vertexState (-1, 1)),
    (2 * I)⁻¹ • (vertexState (1, -1) - vertexState (-1, 1)),
    ((Real.sqrt 2 : ℂ))⁻¹ • modeBar (Real.sqrt 2) (-1) (vertexState 0)]

/-- `h_k` in the power sums `X i = p_{i+1}`, by Newton's identity `k h_k = ∑ p_i h_{k-i}`.
See more: Dijkgraaf thesis, §6.1, p. 93.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
noncomputable def completeHomog : ℕ → MvPolynomial ℕ ℂ
  | 0 => 1
  | k + 1 => ((k + 1 : ℕ) : ℂ)⁻¹ • ∑ i : Fin (k + 1), X (i : ℕ) * completeHomog (k - i)

/-- The Schur polynomial `s_{(nⁿ)}` of the `n × n` square, `det (h_{n-i+j})` (Jacobi–Trudi).
See more: Dijkgraaf thesis, §6.1, p. 93.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
noncomputable def schurSquare (n : ℕ) : MvPolynomial ℕ ℂ :=
  (Matrix.of fun i j : Fin n => completeHomog (n - i + j)).det

/-- The spin-`n²` chiral primary `J_{n²}(0)|0⟩` of the charge-zero sector, for `n ≥ 0`: the Schur
polynomial `s_{(nⁿ)}` evaluated at `p_k = √2 a_{-k}`. It is scaled by `√2^{-n}` so that `J_1 = J`.
See more: Dijkgraaf thesis, §6.1, p. 93.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
noncomputable def higherSpinPrimary (n : ℕ) : StateSpace :=
  Finsupp.single 0 ((((Real.sqrt 2 : ℂ)) ^ n)⁻¹ •
    aeval (fun k => (Real.sqrt 2 : ℂ) • (X (Sum.inl k) : Fock)) (schurSquare n))

/-- The gaussian model of radius `R > 0` as a point of the `c = 1` moduli space; `R ∼ 2/R`.
See more: Dijkgraaf thesis, Fig. 9, p. 90.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
noncomputable def gaussianPoint (R : ℝ) : ℝ × ℝ := (max R (2 / R), 0)

/-- The `ℤ₂`-orbifold of radius `R > 0`; `R ∼ 2/R`, and `R = √2` is the gaussian `R = 2√2`.
See more: Dijkgraaf thesis, Fig. 9, p. 90.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
noncomputable def orbifoldPoint (R : ℝ) : ℝ × ℝ := (2 * Real.sqrt 2, max R (2 / R) - Real.sqrt 2)

/-- The isolated models `SU(2)/T`, `SU(2)/O`, `SU(2)/I` (indices `0, 1, 2`).
See more: Dijkgraaf thesis, Fig. 9, p. 90.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
def isolatedPoint (k : Fin 3) : ℝ × ℝ := (0, (k : ℝ) + 1)

/-- The moduli space of known `c = 1` theories, as a subspace of `ℝ²`: the half-lines of the circle
theories and of the orbifold theories, glued at the multicritical point, plus three isolated points.
See more: Dijkgraaf thesis, Fig. 9, p. 90.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
noncomputable def c1ModuliSpace : Set (ℝ × ℝ) :=
  {x | ∃ R > 0, x = gaussianPoint R} ∪ {x | ∃ R > 0, x = orbifoldPoint R} ∪ Set.range isolatedPoint

end FreeBoson
