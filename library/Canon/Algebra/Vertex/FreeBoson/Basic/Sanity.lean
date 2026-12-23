import Canon.Algebra.Vertex.FreeBoson.Basic

open Complex MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FreeBoson

/-- Unfolding of the momentum-winding map.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
private lemma mw (R : ℝ) (nm : ℤ × ℤ) :
    momentumWinding R nm = (nm.1 / R + nm.2 * R / 2, nm.1 / R - nm.2 * R / 2) := rfl

/-- `√2 · √2 = 2`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
private lemma sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- `(√2 : ℂ) ≠ 0`.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
private lemma sqrt_two_ne_zero' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'

/-- `(√2)⁻¹ + (√2)⁻¹ = √2` in `ℂ`.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
private lemma inv_sqrt_two_add : ((Real.sqrt 2 : ℂ))⁻¹ + ((Real.sqrt 2 : ℂ))⁻¹ = Real.sqrt 2 := by
  have h : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  field_simp [sqrt_two_ne_zero']
  linear_combination -h

/-- Shifting a field by the period `2πR` does not change the compactified field.
Catalogue: qt-con-free-boson-compactified-on-a-circle-of-radius-r. -/
theorem compactify_add_period (X : Type*) [TopologicalSpace X] (R : ℝ) (φ : C(X, ℝ)) :
    compactify X R (φ + ContinuousMap.const X (2 * Real.pi * R)) = compactify X R φ := by
  ext x
  show ((φ x + 2 * Real.pi * R : ℝ) : AddCircle (2 * Real.pi * R)) = (φ x : AddCircle _)
  exact AddCircle.coe_add_period _ _

/-- Noncompact limit: a nonzero constant field is not identified with `0` once `R ≥ |a| + 1`.
Catalogue: qt-con-free-boson-compactified-on-a-circle-of-radius-r. -/
theorem compactify_const_ne_zero_of_large (a : ℝ) (ha : a ≠ 0) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, compactify PUnit R (ContinuousMap.const _ a) ≠
      compactify PUnit R (ContinuousMap.const _ 0) := by
  refine ⟨|a| + 1, fun R hR h => ha ?_⟩
  have h1 := congrArg (fun f => f PUnit.unit) h
  change ((a : ℝ) : AddCircle (2 * Real.pi * R)) = ((0 : ℝ) : AddCircle (2 * Real.pi * R)) at h1
  rw [← sub_eq_zero, ← AddCircle.coe_sub, sub_zero, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa only [zero_smul] using hn.symm
  · exfalso
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hR0 : 0 < R := by linarith [abs_nonneg a]
    have hP : 0 < 2 * Real.pi * R := mul_pos (by linarith) hR0
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have habs : |a| = |(n : ℝ)| * (2 * Real.pi * R) := by
      rw [← hn, zsmul_eq_mul, abs_mul, abs_of_pos hP]
    have h2 : 1 * (2 * Real.pi * R) ≤ |(n : ℝ)| * (2 * Real.pi * R) :=
      mul_le_mul_of_nonneg_right hn1 hP.le
    have h3 : 1 * R < 2 * Real.pi * R := mul_lt_mul_of_pos_right hpi hR0
    linarith

/-- T-duality of the momentum map: `(p, p̄)` at radius `2/R` and `(n, m)` is `(p, -p̄)` at radius
`R` and `(m, n)`. Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
theorem momentumWinding_two_div (R : ℝ) (hR : R ≠ 0) (n m : ℤ) :
    momentumWinding (2 / R) (n, m) =
      ((momentumWinding R (m, n)).1, -(momentumWinding R (m, n)).2) := by
  simp only [mw, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- At the self-dual radius `√2`, `(n, m) = (1, 1)` has momenta `(√2, 0)`.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
theorem momentumWinding_sqrt_two_one_one :
    momentumWinding (Real.sqrt 2) (1, 1) = (Real.sqrt 2, 0) := by
  have hs := sqrt_two_mul_self
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  simp only [mw, Prod.mk.injEq, Int.cast_one, one_mul]
  constructor
  · rw [div_add_div _ _ hpos.ne' two_ne_zero, div_eq_iff (by positivity)]; nlinarith
  · rw [div_sub_div _ _ hpos.ne' two_ne_zero, div_eq_iff (by positivity)]; nlinarith

/-- At the self-dual radius `√2`, `(n, m) = (1, -1)` has momenta `(0, √2)`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
private lemma momentumWinding_sqrt_two_one_neg_one :
    momentumWinding (Real.sqrt 2) (1, -1) = (0, Real.sqrt 2) := by
  have hs := sqrt_two_mul_self
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  simp only [mw, Prod.mk.injEq, Int.cast_one, Int.cast_neg, neg_one_mul]
  constructor
  · rw [div_add_div _ _ hpos.ne' two_ne_zero, div_eq_iff (by positivity)]; nlinarith
  · rw [div_sub_div _ _ hpos.ne' two_ne_zero, div_eq_iff (by positivity)]; nlinarith

/-- The momentum lattice at `R = √2` contains the current momentum `(√2, 0)`.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
theorem sqrt_two_mem_momentumLattice :
    (Real.sqrt 2, 0) ∈ momentumLattice (Real.sqrt 2) :=
  ⟨(1, 1), momentumWinding_sqrt_two_one_one⟩

/-- `(p, p̄) ∈ Γ_R` gives `(p, -p̄) ∈ Γ_{2/R}`.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
private lemma mem_momentumLattice_two_div {R : ℝ} (hR : R ≠ 0) {x : ℝ × ℝ}
    (hx : x ∈ momentumLattice R) : (x.1, -x.2) ∈ momentumLattice (2 / R) := by
  obtain ⟨⟨n, m⟩, rfl⟩ := hx
  exact ⟨(m, n), momentumWinding_two_div R hR m n⟩

/-- `Γ_R` is stable under `(p, p̄) ↦ (p̄, p)`, via `(n, m) ↦ (n, -m)`.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
private lemma swap_mem_momentumLattice {R : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ momentumLattice R) : x.swap ∈ momentumLattice R := by
  obtain ⟨⟨n, m⟩, rfl⟩ := hx
  refine ⟨(n, -m), ?_⟩
  simp only [mw, Int.cast_neg, neg_mul, neg_div, Prod.swap_prod_mk, sub_neg_eq_add,
    ← sub_eq_add_neg]

/-- The character depends only on `p²`: `χ_{-p} = χ_p`.
Catalogue: qt-def-u-1-current-algebra-character. -/
theorem u1Character_neg (p : ℝ) (τ : ℂ) : u1Character (-p) τ = u1Character p τ := by
  simp only [u1Character, ofReal_neg, even_two, Even.neg_pow]

/-- T-duality of the partition function: `Z_{2/R} = Z_R`, by reindexing along
`Γ_R ≃ Γ_{2/R}`, `(p, p̄) ↦ (p, -p̄)`.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
theorem partitionFunction_two_div (R : ℝ) (hR : R ≠ 0) (τ : ℂ) :
    partitionFunction (2 / R) τ = partitionFunction R τ := by
  have h2 : (2 : ℝ) / R ≠ 0 := div_ne_zero two_ne_zero hR
  have hR' : 2 / (2 / R) = R := by field_simp
  let e : momentumLattice R ≃ momentumLattice (2 / R) :=
    { toFun := fun x => ⟨(x.1.1, -x.1.2), mem_momentumLattice_two_div hR x.2⟩
      invFun := fun x => ⟨(x.1.1, -x.1.2), by
        have h := mem_momentumLattice_two_div h2 x.2
        rwa [hR'] at h⟩
      left_inv := fun x => Subtype.ext (by simp only [neg_neg])
      right_inv := fun x => Subtype.ext (by simp only [neg_neg]) }
  rw [partitionFunction, partitionFunction, ← e.tsum_eq]
  simp only [e, Equiv.coe_fn_mk, u1Character_neg]

/-- The partition function is real: `conj Z_R = Z_R`, by reindexing along `(p, p̄) ↦ (p̄, p)`.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
theorem conj_partitionFunction (R : ℝ) (τ : ℂ) :
    starRingEnd ℂ (partitionFunction R τ) = partitionFunction R τ := by
  let e : momentumLattice R ≃ momentumLattice R :=
    { toFun := fun x => ⟨x.1.swap, swap_mem_momentumLattice x.2⟩
      invFun := fun x => ⟨x.1.swap, swap_mem_momentumLattice x.2⟩
      left_inv := fun x => Subtype.ext (Prod.swap_swap _)
      right_inv := fun x => Subtype.ext (Prod.swap_swap _) }
  rw [partitionFunction, Complex.conj_tsum, ← e.tsum_eq]
  simp only [e, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_conj,
    mul_comm]

/-- The vacuum character is `1/η`.
Catalogue: qt-def-u-1-current-algebra-character. -/
theorem u1Character_zero (τ : ℂ) : u1Character 0 τ = (ModularForm.eta τ)⁻¹ := by
  simp only [u1Character, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, exp_zero, one_div]

/-- The character of the current `e^{i√2φ}` (charge `√2`, weight `1`) starts at `q¹`:
`η χ_{√2} = q` (tests the exponent `p²/2`).
Catalogue: qt-def-u-1-current-algebra-character. -/
theorem u1Character_sqrt_two_mul_eta {τ : ℂ} (hτ : τ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    u1Character (Real.sqrt 2) τ * ModularForm.eta τ = cexp (2 * Real.pi * I * τ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  rw [u1Character, div_mul_cancel₀ _ (ModularForm.eta_ne_zero hτ), hs]
  ring_nf

/-- `[a_1, a_{-1}] = 1` (Heisenberg relation at level one).
Catalogue: qt-def-u-1-current-algebra. -/
theorem lie_mode_one_mode_neg_one (R : ℝ) : ⁅mode R 1, mode R (-1)⁆ = 1 := by
  refine LinearMap.ext fun v => Finsupp.ext fun nm => ?_
  simp only [mode, oscillatorMode, Int.reduceLT, ↓reduceIte, one_ne_zero, Int.cast_one,
    Int.toNat_one, tsub_self, one_smul, Int.reduceNeg, Int.neg_neg_iff_pos, zero_lt_one, neg_neg,
    LieHom.lie_apply, Finsupp.mapRange.linearMap_apply, Module.End.lie_apply,
    Derivation.coeFn_coe, Finsupp.mapRange_mapRange, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.mapRange_apply, Function.comp_apply, LinearMap.mulLeft_apply, Derivation.leibniz,
    smul_eq_mul, pderiv_X, Pi.single_eq_same, mul_one, add_sub_cancel_left,
    Module.End.one_apply]

/-- `[a_2, a_{-2}] = 2` (Heisenberg relation at level two; tests the factor `k` in `a_k = k∂`).
Catalogue: qt-def-u-1-current-algebra. -/
theorem lie_mode_two_mode_neg_two (R : ℝ) : ⁅mode R 2, mode R (-2)⁆ = 2 := by
  refine LinearMap.ext fun v => Finsupp.ext fun nm => ?_
  simp only [mode, oscillatorMode, Int.reduceLT, ↓reduceIte, OfNat.ofNat_ne_zero, Int.cast_ofNat,
    Int.reduceToNat, Nat.add_one_sub_one, Int.reduceNeg, Int.neg_neg_iff_pos, Order.lt_two_iff,
    zero_le_one, neg_neg, LieHom.lie_apply, Finsupp.mapRange.linearMap_apply,
    Module.End.lie_apply, LinearMap.coe_smul, Derivation.coeFn_coe, Finsupp.mapRange_mapRange,
    Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, Function.comp_apply,
    LinearMap.mulLeft_apply, Pi.smul_apply, Derivation.leibniz, smul_eq_mul, pderiv_X,
    Pi.single_eq_same, mul_one, smul_add, map_smul, add_sub_cancel_left, Module.End.ofNat_apply,
    Finsupp.coe_smul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [two_smul, two_mul]

/-- `[a_1, a_{-2}] = 0`: distinct oscillators commute.
Catalogue: qt-def-u-1-current-algebra. -/
theorem lie_mode_one_mode_neg_two (R : ℝ) : ⁅mode R 1, mode R (-2)⁆ = 0 := by
  refine LinearMap.ext fun v => Finsupp.ext fun nm => ?_
  simp only [mode, oscillatorMode, Int.reduceLT, ↓reduceIte, one_ne_zero, Int.cast_one,
    Int.toNat_one, tsub_self, one_smul, Int.reduceNeg, Int.neg_neg_iff_pos, Order.lt_two_iff,
    zero_le_one, neg_neg, Int.reduceToNat, Nat.add_one_sub_one, LieHom.lie_apply,
    Finsupp.mapRange.linearMap_apply, Module.End.lie_apply, Derivation.coeFn_coe,
    Finsupp.mapRange_mapRange, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply,
    Function.comp_apply, LinearMap.mulLeft_apply, Derivation.leibniz, smul_eq_mul, pderiv_X,
    ne_eq, Sum.inl.injEq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, sub_self,
    LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]

/-- `[a_1, ā_{-1}] = 0`: the two chiralities commute.
Catalogue: qt-def-u-1-current-algebra. -/
theorem lie_mode_one_modeBar_neg_one (R : ℝ) : ⁅mode R 1, modeBar R (-1)⁆ = 0 := by
  refine LinearMap.ext fun v => Finsupp.ext fun nm => ?_
  simp only [mode, oscillatorMode, Int.reduceLT, ↓reduceIte, one_ne_zero, Int.cast_one,
    Int.toNat_one, tsub_self, one_smul, modeBar, Int.reduceNeg, Int.neg_neg_iff_pos, zero_lt_one,
    neg_neg, LieHom.lie_apply, Finsupp.mapRange.linearMap_apply, Module.End.lie_apply,
    Derivation.coeFn_coe, Finsupp.mapRange_mapRange, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.mapRange_apply, Function.comp_apply, LinearMap.mulLeft_apply, Derivation.leibniz,
    smul_eq_mul, pderiv_X, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
    add_zero, sub_self, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]

open VertexOperator in
/-- The modes of the packaged current are the `a_n`: `(current R)[[n]] = a_n`.
Catalogue: qt-def-u-1-current-algebra. -/
theorem ncoeff_current (R : ℝ) (n : ℤ) : (current R)[[n]] = mode R n := by
  rw [current, ncoeff_of_coeff]; congr 1; ring

open VertexOperator in
/-- The modes of the packaged antiholomorphic current are the `ā_n`.
Catalogue: qt-def-u-1-current-algebra. -/
theorem ncoeff_currentBar (R : ℝ) (n : ℤ) : (currentBar R)[[n]] = modeBar R n := by
  rw [currentBar, ncoeff_of_coeff]; congr 1; ring

open VertexOperator in
/-- The field `J(z)` satisfies the Heisenberg relation `[J_1, J_{-1}] = 1`.
Catalogue: qt-def-u-1-current-algebra. -/
theorem lie_ncoeff_current_one_neg_one (R : ℝ) : ⁅(current R)[[1]], (current R)[[-1]]⁆ = 1 := by
  rw [ncoeff_current, ncoeff_current, lie_mode_one_mode_neg_one]

open VertexOperator in
/-- The fields `J(z)` and `J̄(z̄)` commute: `[J_1, J̄_{-1}] = 0`.
Catalogue: qt-def-u-1-current-algebra. -/
theorem lie_ncoeff_current_one_currentBar_neg_one (R : ℝ) :
    ⁅(current R)[[1]], (currentBar R)[[-1]]⁆ = 0 := by
  rw [ncoeff_current, ncoeff_currentBar, lie_mode_one_modeBar_neg_one]

/-- The central element `1` lies in the current algebra.
Catalogue: qt-def-u-1-current-algebra. -/
theorem one_mem_currentAlgebra (R : ℝ) : (1 : Module.End ℂ StateSpace) ∈ currentAlgebra R := by
  rw [← lie_mode_one_mode_neg_one R]
  exact (currentAlgebra R).lie_mem (LieSubalgebra.subset_lieSpan (Or.inl ⟨1, rfl⟩))
    (LieSubalgebra.subset_lieSpan (Or.inl ⟨-1, rfl⟩))

/-- The Lie subalgebra of endomorphisms mapping each sector `(n, m)` into itself.
Catalogue: qt-def-u-1-current-algebra. -/
private def sectorPreserving : LieSubalgebra ℂ (Module.End ℂ StateSpace) where
  carrier := {x | ∀ nm f, ∃ g, x (Finsupp.single nm f) = Finsupp.single nm g}
  add_mem' {x y} hx hy nm f := by
    obtain ⟨g, hg⟩ := hx nm f
    obtain ⟨h, hh⟩ := hy nm f
    exact ⟨g + h, by rw [LinearMap.add_apply, hg, hh, Finsupp.single_add]⟩
  zero_mem' nm f := ⟨0, by rw [LinearMap.zero_apply, Finsupp.single_zero]⟩
  smul_mem' c x hx nm f := by
    obtain ⟨g, hg⟩ := hx nm f
    exact ⟨c • g, by rw [LinearMap.smul_apply, hg, Finsupp.smul_single]⟩
  lie_mem' {x y} hx hy nm f := by
    obtain ⟨g, hg⟩ := hy nm f
    obtain ⟨h, hh⟩ := hx nm f
    obtain ⟨g', hg'⟩ := hx nm g
    obtain ⟨h', hh'⟩ := hy nm h
    exact ⟨g' - h', by
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, hg, hg', hh, hh', Finsupp.single_sub]⟩

/-- Every mode preserves each sector.
Catalogue: qt-def-u-1-current-algebra. -/
private lemma oscillatorMode_mem_sectorPreserving (osc : ℕ → ℕ ⊕ ℕ) (charge : ℤ × ℤ → ℝ)
    (n : ℤ) : oscillatorMode osc charge n ∈ sectorPreserving := by
  intro nm f
  unfold oscillatorMode
  split_ifs
  · exact ⟨_, Finsupp.mapRange_single (hf := map_zero _)⟩
  · exact ⟨((charge nm : ℝ) : ℂ) • f, by
      rw [Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single]⟩
  · exact ⟨_, Finsupp.mapRange_single (hf := map_zero _)⟩

/-- Every element of the current algebra preserves each momentum/winding sector `(n, m)`
(the upper bound: the algebra is generated by the modes, which do).
Catalogue: qt-def-u-1-current-algebra. -/
theorem exists_single_of_mem_currentAlgebra {R : ℝ} {x : Module.End ℂ StateSpace}
    (hx : x ∈ currentAlgebra R) (nm : ℤ × ℤ) (f : Fock) :
    ∃ g, x (Finsupp.single nm f) = Finsupp.single nm g := by
  refine (LieSubalgebra.lieSpan_le.2 ?_ : currentAlgebra R ≤ sectorPreserving) hx nm f
  rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact oscillatorMode_mem_sectorPreserving _ _ n
  · exact oscillatorMode_mem_sectorPreserving _ _ n

/-- Charge conjugation is not in the current algebra: it moves sector `(1, 0)` to `(-1, 0)`.
Catalogue: qt-def-u-1-current-algebra. -/
theorem chargeConj_not_mem_currentAlgebra (R : ℝ) : chargeConj ∉ currentAlgebra R := by
  intro h
  obtain ⟨g, hg⟩ := exists_single_of_mem_currentAlgebra h (1, 0) 1
  have h1 := congrArg (fun v : StateSpace => v (-1, 0)) hg
  simp only [chargeConj, aeval_eq_bind₁, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.mapRange.linearMap_apply, AlgHom.coe_toLinearMap, Finsupp.mapRange_single, map_one,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h1
  rw [Finsupp.single_apply, Finsupp.single_apply] at h1
  simp only [Prod.neg_mk, Int.reduceNeg, neg_zero, ↓reduceIte, Prod.mk.injEq, reduceCtorEq,
    and_true, one_ne_zero] at h1

/-- `a_0` on a single sector.
Catalogue: qt-def-u-1-current-algebra. -/
private lemma mode_zero_single (R : ℝ) (nm : ℤ × ℤ) (f : Fock) :
    mode R 0 (Finsupp.single nm f) = ((momentumWinding R nm).1 : ℂ) • Finsupp.single nm f := by
  simp only [mode, oscillatorMode, lt_self_iff_false, ↓reduceIte, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, Complex.coe_smul]

/-- `ā_0` on a single sector.
Catalogue: qt-def-u-1-current-algebra. -/
private lemma modeBar_zero_single (R : ℝ) (nm : ℤ × ℤ) (f : Fock) :
    modeBar R 0 (Finsupp.single nm f) = ((momentumWinding R nm).2 : ℂ) • Finsupp.single nm f := by
  simp only [modeBar, oscillatorMode, lt_self_iff_false, ↓reduceIte, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, Complex.coe_smul]

/-- `a_{-1}` on a single sector.
Catalogue: qt-def-u-1-current-algebra. -/
private lemma mode_neg_one_single (R : ℝ) (nm : ℤ × ℤ) (f : Fock) :
    mode R (-1) (Finsupp.single nm f) = Finsupp.single nm (X (Sum.inl 0) * f) := by
  simp only [mode, oscillatorMode, Int.reduceNeg, Int.neg_neg_iff_pos, zero_lt_one, ↓reduceIte,
    neg_neg, Int.toNat_one, tsub_self, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
    LinearMap.mulLeft_apply]

/-- `ā_{-1}` on a single sector.
Catalogue: qt-def-u-1-current-algebra. -/
private lemma modeBar_neg_one_single (R : ℝ) (nm : ℤ × ℤ) (f : Fock) :
    modeBar R (-1) (Finsupp.single nm f) = Finsupp.single nm (X (Sum.inr 0) * f) := by
  simp only [modeBar, oscillatorMode, Int.reduceNeg, Int.neg_neg_iff_pos, zero_lt_one,
    ↓reduceIte, neg_neg, Int.toNat_one, tsub_self, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, LinearMap.mulLeft_apply]

/-- `a_0` acts on `V_{nm}(0)|0⟩` by the momentum `p = n/R + mR/2`.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem mode_zero_vertexState (R : ℝ) (nm : ℤ × ℤ) :
    mode R 0 (vertexState nm) = ((momentumWinding R nm).1 : ℂ) • vertexState nm :=
  mode_zero_single R nm 1

/-- `ā_0` acts on `V_{nm}(0)|0⟩` by `p̄ = n/R - mR/2`.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem modeBar_zero_vertexState (R : ℝ) (nm : ℤ × ℤ) :
    modeBar R 0 (vertexState nm) = ((momentumWinding R nm).2 : ℂ) • vertexState nm :=
  modeBar_zero_single R nm 1

/-- The spin of `V_{nm}` is `nm`.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem spin_eq (R : ℝ) (hR : R ≠ 0) (nm : ℤ × ℤ) : spin R nm = nm.1 * nm.2 := by
  simp only [spin, conformalWeight, mw]
  field_simp
  ring

/-- Every vertex operator has integer spin.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem spin_isInt (R : ℝ) (hR : R ≠ 0) (nm : ℤ × ℤ) : ∃ k : ℤ, spin R nm = k :=
  ⟨nm.1 * nm.2, by rw [spin_eq R hR]; push_cast; ring⟩

/-- Charge conjugation sends `V_{nm}(0)|0⟩` to `V_{-n,-m}(0)|0⟩`.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
private lemma chargeConj_vertexState (nm : ℤ × ℤ) :
    chargeConj (vertexState nm) = vertexState (-nm) := by
  simp only [chargeConj, aeval_eq_bind₁, vertexState, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.mapRange.linearMap_apply, AlgHom.coe_toLinearMap, Finsupp.mapRange_single, map_one,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `V⁺_{nm}` is charge-conjugation even.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem chargeConj_vertexStatePlus (nm : ℤ × ℤ) :
    chargeConj (vertexStatePlus nm) = vertexStatePlus nm := by
  rw [vertexStatePlus, map_smul, map_add, chargeConj_vertexState, chargeConj_vertexState, neg_neg,
    add_comm]

/-- `V⁻_{nm}` is charge-conjugation odd.
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem chargeConj_vertexStateMinus (nm : ℤ × ℤ) :
    chargeConj (vertexStateMinus nm) = -vertexStateMinus nm := by
  rw [vertexStateMinus, map_smul, map_sub, chargeConj_vertexState, chargeConj_vertexState,
    neg_neg, ← neg_sub, smul_neg]

/-- `V⁺ + i V⁻ = √2 V_{nm}` (`√2 cos x + i √2 sin x = √2 e^{ix}`): tests the normalisations `1/√2`
and `1/(√2 i)`. Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem vertexStatePlus_add_I_smul_vertexStateMinus (nm : ℤ × ℤ) :
    vertexStatePlus nm + I • vertexStateMinus nm = (Real.sqrt 2 : ℂ) • vertexState nm := by
  have hI : I * ((Real.sqrt 2 : ℂ) * I)⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    field_simp [sqrt_two_ne_zero', I_ne_zero]
  simp only [vertexStatePlus, vertexStateMinus, smul_add, smul_sub, smul_smul, hI]
  linear_combination (norm := module) inv_sqrt_two_add • vertexState nm

/-- `V⁻_{00} = 0` (degenerate case: `sin 0 = 0`).
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem vertexStateMinus_zero : vertexStateMinus 0 = 0 := by
  simp only [vertexStateMinus, neg_zero, sub_self, smul_zero]

/-- Charge conjugation anticommutes with the creation mode: `C a_{-1} = -a_{-1} C` (tests the
oscillator part `X i ↦ -X i` of `chargeConj`).
Catalogue: qt-def-momentum-and-winding-vertex-operators-of-the-compactified-bo. -/
theorem chargeConj_comp_mode_neg_one (R : ℝ) :
    chargeConj ∘ₗ mode R (-1) = -(mode R (-1) ∘ₗ chargeConj) := by
  refine Finsupp.lhom_ext fun nm f => ?_
  simp only [chargeConj, mode, oscillatorMode, Int.reduceNeg, Int.neg_neg_iff_pos, zero_lt_one,
    ↓reduceIte, neg_neg, Int.toNat_one, tsub_self, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearMap.mulLeft_apply,
    AlgHom.coe_toLinearMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    LinearMap.neg_apply, map_mul, aeval_X, neg_mul]
  exact Finsupp.single_neg _ _

/-- Electric operators carry no winding: `a_0 = ā_0` on `V_{n,0}`.
Catalogue: qt-def-electric-and-magnetic-operators-of-the-compactified-boson. -/
theorem mode_zero_electricState (R : ℝ) (n : ℤ) :
    mode R 0 (electricState n) = modeBar R 0 (electricState n) := by
  simp only [electricState, mode_zero_vertexState, mw, Int.cast_zero, zero_mul, zero_div,
    add_zero, sub_zero, ofReal_div, ofReal_intCast, modeBar_zero_vertexState]

/-- Magnetic operators carry no momentum: `a_0 = -ā_0` on `V_{0,m}`.
Catalogue: qt-def-electric-and-magnetic-operators-of-the-compactified-boson. -/
theorem mode_zero_magneticState (R : ℝ) (m : ℤ) :
    mode R 0 (magneticState m) = -modeBar R 0 (magneticState m) := by
  simp only [magneticState, mode_zero_vertexState, mw, Int.cast_zero, zero_div, zero_add,
    zero_sub, ofReal_div, ofReal_mul, ofReal_intCast, ofReal_ofNat, modeBar_zero_vertexState,
    ofReal_neg, neg_smul, neg_neg]

/-- T-duality exchanges electric and magnetic: `V_{n,0}` at `R` and `V_{0,n}` at `2/R` have the
same weights. Catalogue: qt-def-electric-and-magnetic-operators-of-the-compactified-boson. -/
theorem conformalWeight_electric_eq_magnetic (R : ℝ) (hR : R ≠ 0) (n : ℤ) :
    conformalWeight R (n, 0) = conformalWeight (2 / R) (0, n) := by
  simp only [conformalWeight, mw, Prod.mk.injEq]
  push_cast
  constructor <;> field_simp <;> ring

/-- `e^{i√2φ}` has weights `(1, 0)` at `R = √2`: a holomorphic spin-one current.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem conformalWeight_sqrt_two_one_one :
    conformalWeight (Real.sqrt 2) (1, 1) = (1, 0) := by
  rw [conformalWeight, momentumWinding_sqrt_two_one_one]
  norm_num

/-- `e^{i√2φ̄}` (sector `(1, -1)`) has weights `(0, 1)` at `R = √2`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem conformalWeight_sqrt_two_one_neg_one :
    conformalWeight (Real.sqrt 2) (1, -1) = (0, 1) := by
  rw [conformalWeight, momentumWinding_sqrt_two_one_neg_one]
  norm_num

/-- The `J₃`-charge `a_0/√2` of `J⁺ = e^{i√2φ}` is `1` at `R = √2`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem su2_charge_of_raising :
    ((Real.sqrt 2 : ℂ))⁻¹ • mode (Real.sqrt 2) 0 (vertexState (1, 1)) = vertexState (1, 1) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  rw [mode_zero_vertexState, momentumWinding_sqrt_two_one_one, smul_smul, inv_mul_cancel₀ hs,
    one_smul]

/-- The `su(2)` zero-mode relation `[J³_0, J¹] = i J²`, with `J³_0 = a_0/√2`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem su2Current_zero_mode :
    ((Real.sqrt 2 : ℂ))⁻¹ • mode (Real.sqrt 2) 0 (su2Current 0) = I • su2Current 1 := by
  have hn : ((-1, -1) : ℤ × ℤ) = -(1, 1) := rfl
  have hp : momentumWinding (Real.sqrt 2) (-1, -1) = (-Real.sqrt 2, 0) := by
    rw [hn, map_neg, momentumWinding_sqrt_two_one_one, Prod.neg_mk, neg_zero]
  simp only [su2Current, Matrix.cons_val_zero, Matrix.cons_val_one, vertexState, map_smul,
    map_add, mode_zero_single, momentumWinding_sqrt_two_one_one, hp]
  rw [smul_smul, smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ I_ne_zero, one_mul]
  simp only [smul_smul, ofReal_neg, neg_smul, ← sub_eq_add_neg, smul_sub]
  congr 1 <;> congr 1 <;> field_simp

/-- The holomorphic currents `Jᵢ` are annihilated by `ā_0`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem modeBar_zero_su2Current (i : Fin 3) :
    modeBar (Real.sqrt 2) 0 (su2Current i) = 0 := by
  have hn : ((-1, -1) : ℤ × ℤ) = -(1, 1) := rfl
  have hp : momentumWinding (Real.sqrt 2) (-1, -1) = (-Real.sqrt 2, 0) := by
    rw [hn, map_neg, momentumWinding_sqrt_two_one_one, Prod.neg_mk, neg_zero]
  fin_cases i <;>
    simp only [su2Current, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vertexState,
      map_smul, map_add, map_sub, modeBar_zero_single, mode_neg_one_single,
      momentumWinding_sqrt_two_one_one, hp, map_zero, Prod.snd_zero, ofReal_zero, zero_smul,
      add_zero, sub_zero, smul_zero]

/-- The antiholomorphic currents `J̄ᵢ` are annihilated by `a_0`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem mode_zero_su2CurrentBar (i : Fin 3) :
    mode (Real.sqrt 2) 0 (su2CurrentBar i) = 0 := by
  have hn : ((-1, 1) : ℤ × ℤ) = -(1, -1) := rfl
  have hp : momentumWinding (Real.sqrt 2) (-1, 1) = (0, -Real.sqrt 2) := by
    rw [hn, map_neg, momentumWinding_sqrt_two_one_neg_one, Prod.neg_mk, neg_zero]
  fin_cases i <;>
    simp only [su2CurrentBar, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vertexState,
      map_smul, map_add, map_sub, mode_zero_single, modeBar_neg_one_single,
      momentumWinding_sqrt_two_one_neg_one, hp, map_zero, Prod.fst_zero, ofReal_zero, zero_smul,
      add_zero, sub_zero, smul_zero]

/-- `J̄¹ + i J̄² = e^{i√2φ̄}`: tests the coefficients `1/2`, `1/(2i)` and the sectors of
`su2CurrentBar`.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem su2CurrentBar_zero_add_I_smul_one :
    su2CurrentBar 0 + I • su2CurrentBar 1 = vertexState (1, -1) := by
  have hI : I * (2 * I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp [I_ne_zero]
  simp only [su2CurrentBar, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_add, smul_sub, smul_smul, hI]
  module

/-- `h_1 = p_1`.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
private lemma completeHomog_one : completeHomog 1 = X 0 := by
  show completeHomog (0 + 1) = X 0
  rw [completeHomog.eq_2]
  simp only [zero_add, Nat.cast_one, inv_one, Nat.reduceAdd, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Fin.val_eq_zero, tsub_self, completeHomog, mul_one,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- Newton's identity at `k = 2`: `h_2 = (p_1² + p_2)/2`.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
theorem completeHomog_two : completeHomog 2 = (2 : ℂ)⁻¹ • (X 0 ^ 2 + X 1) := by
  show completeHomog (1 + 1) = _
  rw [completeHomog.eq_2]
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, tsub_zero, tsub_self,
    completeHomog_one, completeHomog.eq_1, Nat.cast_ofNat, mul_one, pow_two]

/-- Newton's identity at `k = 3`: `3 h_3 = p_1 h_2 + p_2 h_1 + p_3`.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
private lemma completeHomog_three :
    completeHomog 3 = (3 : ℂ)⁻¹ • (X 0 * completeHomog 2 + X 1 * X 0 + X 2) := by
  show completeHomog (2 + 1) = _
  rw [completeHomog.eq_2]
  simp only [Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    tsub_zero, Nat.add_one_sub_one, tsub_self, completeHomog_one, completeHomog.eq_1, mul_one,
    Nat.cast_ofNat]

/-- `J_0` is the vacuum.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
theorem higherSpinPrimary_zero : higherSpinPrimary 0 = vertexState 0 := by
  simp only [higherSpinPrimary, pow_zero, inv_one, Complex.coe_smul, aeval_eq_bind₁, schurSquare,
    zero_tsub, zero_add, Matrix.det_fin_zero, map_one, one_smul, vertexState]

/-- `J_1 = J`: the spin-one primary is the current `a_{-1}|0⟩`.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
theorem higherSpinPrimary_one (R : ℝ) : higherSpinPrimary 1 = mode R (-1) (vertexState 0) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  simp only [higherSpinPrimary, schurSquare, vertexState, mode_neg_one_single, mul_one]
  simp only [pow_one, Complex.coe_smul, aeval_eq_bind₁, Fin.val_eq_zero, tsub_zero, add_zero,
    completeHomog_one, Matrix.det_unique, Fin.default_eq_zero, Fin.isValue, Matrix.of_apply,
    bind₁_X_right]
  congr 1
  rw [← algebraMap_smul ℂ (Real.sqrt 2) (X (Sum.inl 0) : Fock), smul_smul]
  simp only [coe_algebraMap, ne_eq, hs, not_false_eq_true, inv_mul_cancel₀, one_smul]

/-- The spin-4 primary (characterisation 3): `J_4 = a_{-1}⁴/6 + a_{-2}²/4 - a_{-1}a_{-3}/3`.
This tests Newton's recursion at `k ≤ 3`, Jacobi–Trudi at `n = 2`, and the scaling
`p_k = √2 a_{-k}`.
Catalogue: qt-def-higher-spin-chiral-primary-fields-j-n-2-z-in-the-charge-zero. -/
theorem higherSpinPrimary_two : higherSpinPrimary 2 = Finsupp.single 0
    ((6 : ℂ)⁻¹ • X (Sum.inl 0) ^ 4 + (4 : ℂ)⁻¹ • X (Sum.inl 1) ^ 2
      - (3 : ℂ)⁻¹ • X (Sum.inl 0) * X (Sum.inl 2)) := by
  have hs : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  have hsC : (C (Real.sqrt 2 : ℂ) : Fock) ^ 2 = 2 := by rw [← map_pow, hs, map_ofNat]
  have htC : 2 * (C (2 : ℂ)⁻¹ : Fock) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have huC : 3 * (C (3 : ℂ)⁻¹ : Fock) = 1 := by
    rw [← map_ofNat C 3, ← map_mul, mul_inv_cancel₀ three_ne_zero, map_one]
  have h6 : (C (6 : ℂ)⁻¹ : Fock) = C (2 : ℂ)⁻¹ * C (3 : ℂ)⁻¹ := by rw [← map_mul]; norm_num
  have h4 : (C (4 : ℂ)⁻¹ : Fock) = C (2 : ℂ)⁻¹ * C (2 : ℂ)⁻¹ := by rw [← map_mul]; norm_num
  rw [higherSpinPrimary, schurSquare, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, tsub_zero, add_zero, Nat.reduceAdd,
    Nat.add_one_sub_one, completeHomog_three, completeHomog_two, completeHomog_one]
  congr 1
  simp only [smul_eq_C_mul, map_sub, map_mul, map_add, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, hs, h6, h4]
  set s : Fock := C (Real.sqrt 2 : ℂ)
  set t : Fock := C (2 : ℂ)⁻¹
  set u : Fock := C (3 : ℂ)⁻¹
  set y0 : Fock := X (Sum.inl 0)
  set y1 : Fock := X (Sum.inl 1)
  set y2 : Fock := X (Sum.inl 2)
  linear_combination
    (y0 ^ 4 * t ^ 2 * (t - u) * (s ^ 2 + 2) + y1 ^ 2 * t ^ 3 - y0 * y2 * t * u) * hsC
    + (y0 ^ 4 * t * (2 * t + 1 - 2 * u) + y0 ^ 2 * y1 * s ^ 3 * t * (t + u) + y1 ^ 2 * t ^ 2
      - y0 * y2 * u) * htC
    + (-y0 ^ 4 * t - y0 ^ 2 * y1 * s ^ 3 * t ^ 2) * huC

/-- The gaussian line is a half-line: `R` and `2/R` are the same point.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
theorem gaussianPoint_two_div (R : ℝ) (hR : R ≠ 0) : gaussianPoint (2 / R) = gaussianPoint R := by
  have h : 2 / (2 / R) = R := by field_simp
  rw [gaussianPoint, gaussianPoint, h, max_comm]

/-- The two half-lines meet: the gaussian model at `2√2` is the orbifold at `√2`.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
theorem gaussianPoint_eq_orbifoldPoint :
    gaussianPoint (2 * Real.sqrt 2) = orbifoldPoint (Real.sqrt 2) := by
  have hs := sqrt_two_mul_self
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h1 : 2 / (2 * Real.sqrt 2) ≤ 2 * Real.sqrt 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hpos.ne']; linarith
  rw [gaussianPoint, orbifoldPoint, max_eq_left h1, h2, max_self, sub_self]

/-- Not every gaussian model is an orbifold: the gaussian model at `R = 1` is not the orbifold at
`R = 1`. Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
theorem gaussianPoint_one_ne_orbifoldPoint_one : gaussianPoint 1 ≠ orbifoldPoint 1 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [gaussianPoint, orbifoldPoint] at h1
  norm_num at h1

/-- The isolated models do not lie on the gaussian line.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
theorem isolatedPoint_ne_gaussianPoint (k : Fin 3) (R : ℝ) (hR : 0 < R) :
    isolatedPoint k ≠ gaussianPoint R := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [isolatedPoint, gaussianPoint] at h1
  linarith [le_max_left R (2 / R)]

/-- `max (R, 2/R) ≥ 1` for `R > 0`.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
private lemma one_le_max_two_div {R : ℝ} (hR : 0 < R) : 1 ≤ max R (2 / R) := by
  rcases le_or_gt 1 R with h | h
  · exact h.trans (le_max_left _ _)
  · exact (le_of_lt ((one_lt_div hR).mpr (by linarith))).trans (le_max_right _ _)

/-- `(1, 0)` is not in the moduli space: the gaussian line starts at the self-dual radius
(`R > 0` and the duality fold force `max (R, 2/R) ≥ √2`).
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
theorem one_zero_not_mem_c1ModuliSpace : ((1, 0) : ℝ × ℝ) ∉ c1ModuliSpace := by
  have hs := sqrt_two_mul_self
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rintro ((⟨R, hR, h⟩ | ⟨R, hR, h⟩) | ⟨k, h⟩)
  · have h1 : 1 = max R (2 / R) := congrArg Prod.fst h
    have hR1 : R ≤ 1 := h1 ▸ le_max_left R (2 / R)
    have h2R : 2 / R ≤ 1 := h1 ▸ le_max_right R (2 / R)
    rw [div_le_one hR] at h2R
    linarith
  · have h1 : (1 : ℝ) = 2 * Real.sqrt 2 := congrArg Prod.fst h
    nlinarith
  · have h1 : (0 : ℝ) = 1 := congrArg Prod.fst h
    exact zero_ne_one h1

/-- The isolated models are isolated points of the moduli space.
Catalogue: qt-con-ginsparg-s-classification-of-c-1-conformal-field-theories. -/
theorem isolatedPoint_isolated (k : Fin 3) :
    ∃ U ∈ nhds (isolatedPoint k), U ∩ c1ModuliSpace = {isolatedPoint k} := by
  have hs := sqrt_two_mul_self
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨Set.Ioo (-2⁻¹) 2⁻¹ ×ˢ Set.Ioo ((k : ℝ) + 2⁻¹) ((k : ℝ) + 3 / 2),
    prod_mem_nhds (Ioo_mem_nhds (by norm_num [isolatedPoint]) (by norm_num [isolatedPoint]))
      (Ioo_mem_nhds (by norm_num [isolatedPoint]) (by norm_num [isolatedPoint])), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ((⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩) | ⟨j, rfl⟩)⟩
    · simp only [gaussianPoint] at h2
      linarith [one_le_max_two_div hR]
    · simp only [orbifoldPoint] at h2
      nlinarith
    · simp only [isolatedPoint] at h3 h4
      have hkj : (k : ℕ) < (j : ℕ) + 1 := by
        exact_mod_cast (by linarith : ((k : ℕ) : ℝ) < (j : ℕ) + 1)
      have hjk : (j : ℕ) < (k : ℕ) + 1 := by
        exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < (k : ℕ) + 1)
      rw [Fin.ext (by omega : (j : ℕ) = k)]
  · rintro rfl
    exact ⟨⟨⟨by norm_num [isolatedPoint], by norm_num [isolatedPoint]⟩,
      by norm_num [isolatedPoint], by norm_num [isolatedPoint]⟩, Or.inr ⟨k, rfl⟩⟩

end FreeBoson

namespace FreeBoson

/-- The Fock space contains the two distinct nonzero states `a_{-1}|0⟩` and `ā_{-1}|0⟩`: it is
neither the empty nor the one-point type.
Catalogue: qt-def-u-1-current-algebra. -/
theorem fock_X_inl_ne_X_inr :
    (X (Sum.inl 0) : Fock) ≠ X (Sum.inr 0) ∧ (X (Sum.inl 0) : Fock) ≠ 0 :=
  ⟨fun h => Sum.inl_ne_inr (X_injective h), X_ne_zero _⟩

/-- The state space contains the two distinct nonzero vacua of the sectors `(1, 0)` and `(0, 0)`:
it is neither the empty nor the one-point type.
Catalogue: qt-def-u-1-current-algebra. -/
theorem stateSpace_single_ne_single :
    (Finsupp.single (1, 0) 1 : StateSpace) ≠ Finsupp.single 0 1 ∧
      (Finsupp.single (1, 0) 1 : StateSpace) ≠ 0 := by
  refine ⟨fun h => ?_, Finsupp.single_ne_zero.mpr one_ne_zero⟩
  have h1 := congrArg (fun v : StateSpace => v (1, 0)) h
  simp [Prod.ext_iff] at h1

/-- The electric operator of charge `1` is the vacuum of the winding-zero sector `(1, 0)`; this
rules out the zero state and every other sector.
Catalogue: qt-def-electric-and-magnetic-operators-of-the-compactified-boson. -/
theorem electricState_one : electricState 1 = Finsupp.single (1, 0) 1 := rfl

/-- The magnetic operator of winding `1` is the vacuum of the momentum-zero sector `(0, 1)`; this
rules out the zero state and every other sector.
Catalogue: qt-def-electric-and-magnetic-operators-of-the-compactified-boson. -/
theorem magneticState_one : magneticState 1 = Finsupp.single (0, 1) 1 := rfl

/-- `J¹ + i J² = e^{i√2φ}`: the raising current is the vacuum of the sector `(1, 1)`, which rules
out the zero family of states.
Catalogue: qt-con-level-1-su-2-currents-of-the-self-dual-compactified-boson. -/
theorem su2Current_zero_add_I_smul_one :
    su2Current 0 + I • su2Current 1 = Finsupp.single (1, 1) 1 := by
  have hI : I * (2 * I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp [I_ne_zero]
  simp only [su2Current, vertexState, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_add, smul_sub, smul_smul, hI]
  module

/-- At `R = 1`, `τ = i` the partition function has positive real part: the lattice sum is
summable with terms `e^{-π(p² + p̄²)} / |η(i)|² > 0`, so its value is not the `0` that a
non-summable `tsum` (or a zero definition) would give.
Catalogue: qt-con-partition-function-of-the-compactified-free-boson. -/
theorem partitionFunction_one_I_re_pos : 0 < (partitionFunction 1 I).re := by
  have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show (0 : ℝ) < I.im
    rw [I_im]
    exact one_pos
  obtain ⟨N, hN⟩ : ∃ N, N = normSq (ModularForm.eta I) := ⟨_, rfl⟩
  have hNpos : 0 < N := hN ▸ Complex.normSq_pos.mpr (ModularForm.eta_ne_zero hI)
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ,
      F = fun x => Real.exp (-(Real.pi * x.1 ^ 2)) * Real.exp (-(Real.pi * x.2 ^ 2)) / N :=
    ⟨_, rfl⟩
  have hexp (a : ℝ) :
      cexp (Real.pi * I * I * (a : ℂ) ^ 2) = (Real.exp (-(Real.pi * a ^ 2)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((Real.pi : ℂ) * (a : ℂ) ^ 2) * I_sq
  have hterm (x : ℝ × ℝ) :
      u1Character x.1 I * starRingEnd ℂ (u1Character x.2 I) = (F x : ℂ) := by
    rw [u1Character, u1Character, hexp, hexp, map_div₀, Complex.conj_ofReal, hF, hN]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.mul_conj]
    ring
  have hZ : partitionFunction 1 I = ((∑' p : momentumLattice 1, F p : ℝ) : ℂ) := by
    rw [partitionFunction, Complex.ofReal_tsum]
    exact tsum_congr fun p => hterm p
  have hθ (c : ℝ) (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-Real.pi * n ^ 2 * c) := by
    have hc' : 0 < ((c : ℂ) * I).im := by simpa using hc
    refine (summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff 0 _).mpr hc')).congr
      fun n => ?_
    rw [norm_jacobiTheta₂_term]
    simp
  have hsum : Summable fun nm : ℤ × ℤ => F (momentumWinding 1 nm) := by
    refine (((hθ 2 two_pos).mul_of_nonneg (hθ (1 / 2) (by norm_num))
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).div_const N).congr
      fun nm => ?_
    simp only [hF, mw]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hinj : Function.Injective fun nm : ℤ × ℤ => momentumWinding 1 nm := by
    rintro ⟨n, m⟩ ⟨n', m'⟩ h
    simp only [mw, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hn : (n : ℝ) = n' := by linarith
    have hm : (m : ℝ) = m' := by linarith
    simp only [Prod.mk.injEq]
    exact ⟨by exact_mod_cast hn, by exact_mod_cast hm⟩
  have hsurj : Function.Surjective fun nm : ℤ × ℤ =>
      (⟨momentumWinding 1 nm, nm, rfl⟩ : momentumLattice 1) := by
    rintro ⟨x, nm, rfl⟩
    exact ⟨nm, rfl⟩
  let e : ℤ × ℤ ≃ momentumLattice 1 := Equiv.ofBijective
    (fun nm : ℤ × ℤ => (⟨momentumWinding 1 nm, nm, rfl⟩ : momentumLattice 1))
    ⟨fun a b h => hinj (congrArg Subtype.val h), hsurj⟩
  have hsumL : Summable fun p : momentumLattice 1 => F p := e.summable_iff.mp hsum
  have hpos : 0 < ∑' p : momentumLattice 1, F p := by
    refine hsumL.tsum_pos (fun p => ?_) 0 ?_
    · simp only [hF]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hNpos.le
    · simp only [hF]
      exact div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hNpos
  rw [hZ, Complex.ofReal_re]
  exact hpos

end FreeBoson

