import Canon.Algebra.Vertex.FreeBoson.Narain
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Free

noncomputable section

open Complex ComplexConjugate Matrix
open scoped UpperHalfPlane

namespace ToroidalModel

/-- The standard lattice of `ℝ¹` is `ℤ`. -/
theorem mem_lattice_standard_one {v : Fin 1 → ℝ} :
    v ∈ (Background.standard 1).lattice ↔ ∃ n : ℤ, v 0 = n := by
  change v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 1))) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, by simp⟩
  · rintro ⟨n, hn⟩
    refine ⟨fun _ => n, funext fun i => ?_⟩
    fin_cases i
    simp [hn]

/-- The dual of `ℤ ⊂ ℝ` is `ℤ`. -/
theorem mem_dual_standard_one {k : Fin 1 → ℝ} :
    k ∈ LinearMap.BilinForm.dualSubmodule (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ (Fin 1 → ℝ))
      (Background.standard 1).lattice ↔ ∃ n : ℤ, k 0 = n := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Submodule.mem_one.1 (h (fun _ => 1) (mem_lattice_standard_one.2 ⟨1, by simp⟩))
    exact ⟨n, by simpa [dotProduct] using hn.symm⟩
  · rintro ⟨n, hn⟩ y hy
    obtain ⟨m, hm⟩ := mem_lattice_standard_one.1 hy
    exact Submodule.mem_one.2 ⟨n * m, by simp [dotProduct, hn, hm]⟩

/-- `Γ^{1,1} = {(k + w/2, k - w/2) : k, w ∈ ℤ}`. -/
theorem mem_narainLattice_standard_one {p : Fin 1 ⊕ Fin 1 → ℝ} :
    p ∈ (Background.standard 1).narainLattice ↔
      ∃ k w : ℤ, p (.inl 0) = k + w / 2 ∧ p (.inr 0) = k - w / 2 := by
  rw [Background.narainLattice, Submodule.mem_map]
  constructor
  · rintro ⟨⟨k, w⟩, ⟨hk, hw⟩, rfl⟩
    obtain ⟨n, hn⟩ := mem_dual_standard_one.1 hk
    obtain ⟨m, hm⟩ := mem_lattice_standard_one.1 hw
    dsimp only at hn hm
    refine ⟨n, m, ?_, ?_⟩ <;> simp [momentumMap, Background.standard, hn, hm] <;> ring
  · rintro ⟨n, m, h1, h2⟩
    refine ⟨(fun _ => n, fun _ => m), ⟨mem_dual_standard_one.2 ⟨n, rfl⟩,
      mem_lattice_standard_one.2 ⟨m, rfl⟩⟩, ?_⟩
    ext (i | i) <;> fin_cases i <;> simp [momentumMap, Background.standard, h1, h2] <;> ring

/-- The Lorentzian form on `ℝ^{1,1}` is `p² - p̄²`. -/
theorem lorentzianSpace_form_one (p : Fin 1 ⊕ Fin 1 → ℝ) :
    (lorentzianSpace 1).form p = p (.inl 0) ^ 2 - p (.inr 0) ^ 2 := by
  simp [lorentzianSpace, QuadraticSpace.ofForm, Fintype.sum_sum_type, sq, sub_eq_add_neg]

/-- Degenerate case: a one-dimensional background has `B = 0`.
Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
theorem Background.bField_eq_zero_of_dim_one (X : Background 1) : X.bField = 0 := by
  have h : X.bField 0 0 = -X.bField 0 0 := congrFun (congrFun X.bField_antisymm 0) 0
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.zero_apply]
  linarith

/-- Non-instance: the lattice of a one-dimensional background is never zero (it has rank one).
Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
theorem Background.lattice_ne_bot_of_dim_one (X : Background 1) : X.lattice ≠ ⊥ := by
  obtain ⟨b, hb⟩ := X.exists_basis
  intro h
  have hb0 : b 0 ∈ X.lattice := hb ▸ Submodule.subset_span ⟨0, rfl⟩
  rw [h, Submodule.mem_bot] at hb0
  exact b.ne_zero 0 hb0

/-- The winding state `|½, -½⟩` (`k = 0`, `w = 1`) is a state of the circle at `Λ = ℤ`.
Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
theorem momentumState_winding_mem_states :
    momentumState (Sum.elim (fun _ => 1 / 2) (fun _ => -1 / 2)) ∈ (Background.standard 1).states :=
  Finsupp.single_mem_supported (R := ℂ) _
    (mem_narainLattice_standard_one.2 ⟨0, 1, by norm_num, by norm_num⟩)

/-- Non-instance: `|1, 0⟩` is not a state of the circle at `Λ = ℤ` (it would need `k = ½`).
Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
theorem momentumState_not_mem_states :
    momentumState (Sum.elim (fun _ => 1) (fun _ => 0)) ∉ (Background.standard 1).states := by
  intro h
  have hp : (Sum.elim (fun _ => 1) (fun _ => 0) : Fin 1 ⊕ Fin 1 → ℝ) ∈
      (Background.standard 1).narainLattice := by
    by_contra hn
    have := (Finsupp.mem_supported' _ _).1 h _ hn
    simp [momentumState] at this
  obtain ⟨k, w, h1, h2⟩ := mem_narainLattice_standard_one.1 hp
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
  have h3 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h4 : 2 * k = 1 := by exact_mod_cast h3
  omega

/-- Test (OPE `∂φ ∂φ ~ -1/(z-w)²`): the double-pole coefficient on the vacuum,
`J_1 J_{-1} |0⟩ = -|0⟩`.
Catalogue: qt-def-u-1-d-currents-of-the-toroidal-gaussian-model. -/
theorem current_one_current_neg_one_vacuum {d : ℕ} (i : Fin d ⊕ Fin d) :
    current i 1 (current i (-1) (momentumState 0)) = -momentumState 0 := by
  have h1 : alpha i 1 =
      ((0 + 1 : ℕ) : ℂ) • Finsupp.mapRange.linearMap (MvPolynomial.pderiv (i, 0)).toLinearMap :=
    rfl
  have hm1 : alpha i (-1) =
      Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (MvPolynomial.X (i, 0))) := rfl
  have hAB : Finsupp.mapRange.linearMap (MvPolynomial.pderiv (i, 0)).toLinearMap
      (Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (MvPolynomial.X (i, 0)))
        (momentumState 0)) = momentumState 0 := by
    simp [momentumState, MvPolynomial.pderiv_X]
  rw [current, current, h1, hm1]
  simp only [LinearMap.smul_apply, map_smul, smul_smul, hAB]
  rw [← neg_one_smul ℂ (momentumState 0)]
  congr 1
  simp only [zero_add, Nat.cast_one]
  linear_combination I_mul_I

/-- The zero mode of the current measures the momentum, `J^i_0 |p⟩ = -i p_i |p⟩`
(`p_L` for `∂φ`, `p_R` for `∂̄φ`).
Catalogue: qt-def-u-1-d-currents-of-the-toroidal-gaussian-model. -/
theorem current_zero_momentumState {d : ℕ} (i : Fin d ⊕ Fin d) (p : Fin d ⊕ Fin d → ℝ) :
    current i 0 (momentumState p) = (-I * p i) • momentumState p := by
  have h0 : alpha i 0 (momentumState p) = (p i : ℂ) • momentumState p := by
    change Finsupp.lsum ℂ (fun q => (q i : ℂ) • Finsupp.lsingle q) (Finsupp.single p 1) = _
    rw [Finsupp.lsum_single]
    rfl
  rw [current, LinearMap.smul_apply, h0, smul_smul]

/-- Characterisation (evenness): `p² - p̄² = 2 k·w` on the momentum of `(k, w)`, for every
background (`B` antisymmetric).
Catalogue: qt-con-narain-lattice. -/
theorem lorentzianSpace_form_momentumMap {d : ℕ} (X : Background d) (k w : Fin d → ℝ) :
    (lorentzianSpace d).form (momentumMap X.bField (k, w)) = 2 * (k ⬝ᵥ w) := by
  have hw : w ⬝ᵥ (X.bField *ᵥ w) = 0 := by
    have h1 : w ⬝ᵥ (X.bField *ᵥ w) = -(w ⬝ᵥ (X.bField *ᵥ w)) := by
      conv_lhs => rw [dotProduct_mulVec, ← transpose_transpose X.bField, vecMul_transpose,
        X.bField_antisymm, neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  simp only [lorentzianSpace, QuadraticSpace.ofForm, QuadraticMap.weightedSumSquares_apply,
    Fintype.sum_sum_type, momentumMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.neg_apply]
  have hs : 2 * (k ⬝ᵥ w) = ∑ i, (2 * (k i * w i) + w i * (X.bField *ᵥ w) i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [dotProduct] at hw ⊢
    rw [hw, add_zero]
  rw [← Finset.sum_add_distrib, hs]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Non-instance: `(1, 0) ∉ Γ^{1,1}` (it would need the momentum `k = ½ ∉ ℤ = Λ*`).
Catalogue: qt-con-narain-lattice. -/
theorem not_mem_narainLattice_standard_one :
    (Sum.elim (fun _ => 1) (fun _ => 0) : Fin 1 ⊕ Fin 1 → ℝ) ∉
      (Background.standard 1).narainLattice := by
  rw [mem_narainLattice_standard_one]
  rintro ⟨k, w, h1, h2⟩
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
  have h3 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h4 : 2 * k = 1 := by exact_mod_cast h3
  omega

/-- The circle background `Λ = 2ℤ`, `B = 0`: the `d = 1` toroidal model, the compactified boson
on the circle `ℝ/4πℤ` (Dijkgraaf thesis §2.2.2, eq. (2.39)-(2.40), pp. 27-28). -/
def Background.twoZ : Background 1 :=
  ⟨Submodule.span ℤ (Set.range ((Pi.basisFun ℝ (Fin 1)).isUnitSMul
    fun _ => (two_ne_zero : (2 : ℝ) ≠ 0).isUnit)), ⟨_, rfl⟩, 0, by simp⟩

/-- For `Λ = 2ℤ` the momentum `k = ½ ∈ Λ* = ½ℤ` gives `(½, ½) ∈ Γ` (momenta run over `Λ*`).
Catalogue: qt-con-narain-lattice. -/
theorem mem_narainLattice_twoZ :
    (Sum.elim (fun _ => 1 / 2) (fun _ => 1 / 2) : Fin 1 ⊕ Fin 1 → ℝ) ∈
      Background.twoZ.narainLattice := by
  refine Submodule.mem_map.2 ⟨(fun _ => 1 / 2, 0), Submodule.mem_prod.2 ⟨?_, zero_mem _⟩, ?_⟩
  · rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    change y ∈ Submodule.span ℤ _ at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain rfl := Subsingleton.elim i 0
      exact Submodule.mem_one.2 ⟨1, by norm_num [dotProduct, Module.Basis.isUnitSMul_apply]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ a hx
  · ext (i | i) <;> simp [Background.twoZ, momentumMap]

/-- Characterisation (`d = 1`): every line on which `p² - p̄²` is positive is a point of `X`.
Catalogue: qt-con-narain-moduli-space-covering-space. -/
theorem span_mem_narainCovering {v : Fin 1 ⊕ Fin 1 → ℝ} (hv : 0 < (lorentzianSpace 1).form v) :
    Submodule.span ℝ {v} ∈ narainCovering 1 := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  refine ⟨finrank_span_singleton hv0, fun w hw hw0 => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c ≠ 0 := by rintro rfl; simp at hw0
  rw [QuadraticMap.map_smul, smul_eq_mul]
  exact mul_pos (mul_self_pos.2 hc) hv

/-- Non-instance: the null line `p = p̄` (the noncompact boson's momenta) is not a point of `X`.
Catalogue: qt-con-narain-moduli-space-covering-space. -/
theorem span_diagonal_not_mem_narainCovering :
    Submodule.span ℝ {(Sum.elim (fun _ => 1) (fun _ => 1) : Fin 1 ⊕ Fin 1 → ℝ)} ∉
      narainCovering 1 := by
  rintro ⟨-, h⟩
  have := h _ (Submodule.mem_span_singleton_self _) fun h0 => by
    simpa using congrFun h0 (.inl 0)
  rw [lorentzianSpace_form_one] at this
  norm_num at this

/-- Non-instance: the zero subspace is not a point of `X` for `d = 1` (points are `d`-planes).
Catalogue: qt-con-narain-moduli-space-covering-space. -/
theorem bot_not_mem_narainCovering : (⊥ : Submodule ℝ (Fin 1 ⊕ Fin 1 → ℝ)) ∉ narainCovering 1 := by
  rintro ⟨h, -⟩
  simp at h

/-- An element of `GL(ℝ^{1,1})` from an involutive linear map. -/
def involution (f : Module.End ℝ (Fin 1 ⊕ Fin 1 → ℝ)) (hf : f * f = 1) :
    LinearMap.GeneralLinearGroup ℝ (Fin 1 ⊕ Fin 1 → ℝ) :=
  ⟨f, f, hf, hf⟩

/-- The reflection `(p, p̄) ↦ (p, -p̄)` of `ℝ^{1,1}`, an isometry. -/
def reflectionMap : Module.End ℝ (Fin 1 ⊕ Fin 1 → ℝ) where
  toFun p := Sum.elim (fun i => p (.inl i)) (fun i => -p (.inr i))
  map_add' p q := by
    ext (i | i) <;> simp
    ring
  map_smul' c p := by ext (i | i) <;> simp

/-- The T-duality `k ↔ w` of `Γ^{1,1}`, `(p, p̄) ↦ ((5p - 3p̄)/4, (3p - 5p̄)/4)`. -/
def tDualityMap : Module.End ℝ (Fin 1 ⊕ Fin 1 → ℝ) where
  toFun p := Sum.elim (fun _ => (5 * p (.inl 0) - 3 * p (.inr 0)) / 4)
    (fun _ => (3 * p (.inl 0) - 5 * p (.inr 0)) / 4)
  map_add' p q := by ext (i | i) <;> simp <;> ring
  map_smul' c p := by ext (i | i) <;> simp <;> ring

/-- The reflection as an element of `GL(ℝ^{1,1})`. -/
def reflection : LinearMap.GeneralLinearGroup ℝ (Fin 1 ⊕ Fin 1 → ℝ) :=
  involution reflectionMap (by ext p (i | i) <;> simp [reflectionMap])

/-- The T-duality as an element of `GL(ℝ^{1,1})`. -/
def tDuality : LinearMap.GeneralLinearGroup ℝ (Fin 1 ⊕ Fin 1 → ℝ) :=
  involution tDualityMap (LinearMap.ext fun p => funext fun j => by
    rcases j with j | j <;> obtain rfl := Subsingleton.elim j 0 <;> simp [tDualityMap] <;> ring)

/-- The T-duality `k ↔ w` lies in `O(1,1;ℤ)`.
Catalogue: qt-con-narain-moduli-space. -/
theorem tDuality_mem_narainDualityGroup : tDuality ∈ narainDualityGroup 1 := by
  show ∀ v, _
  intro v
  have e1 : tDuality.val v (.inl 0) = (5 * v (.inl 0) - 3 * v (.inr 0)) / 4 := rfl
  have e2 : tDuality.val v (.inr 0) = (3 * v (.inl 0) - 5 * v (.inr 0)) / 4 := rfl
  refine ⟨by rw [lorentzianSpace_form_one, lorentzianSpace_form_one, e1, e2]; ring, ?_⟩
  rw [mem_narainLattice_standard_one, mem_narainLattice_standard_one, e1, e2]
  constructor <;> rintro ⟨k, w, h1, h2⟩ <;> exact ⟨w, k, by linarith, by linarith⟩

/-- Non-instance: the isometry `(p, p̄) ↦ (p, -p̄)` is not in `O(1,1;ℤ)`: it sends the winding
vector `(½, -½)` to `(½, ½) ∉ Γ^{1,1}`.
Catalogue: qt-con-narain-moduli-space. -/
theorem reflection_not_mem_narainDualityGroup : reflection ∉ narainDualityGroup 1 := by
  intro hg
  have hv : (Sum.elim (fun _ => 1 / 2) (fun _ => -1 / 2) : Fin 1 ⊕ Fin 1 → ℝ) ∈
      (Background.standard 1).narainLattice :=
    mem_narainLattice_standard_one.2 ⟨0, 1, by norm_num, by norm_num⟩
  obtain ⟨k, w, h1, h2⟩ := mem_narainLattice_standard_one.1 ((hg _).2.2 hv)
  have e1 : reflection.val (Sum.elim (fun _ => 1 / 2) (fun _ => -1 / 2)) (.inl 0) = 1 / 2 := rfl
  have e2 : reflection.val (Sum.elim (fun _ => 1 / 2) (fun _ => -1 / 2)) (.inr 0) = 1 / 2 := by
    show -(-1 / 2 : ℝ) = 1 / 2
    norm_num
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h4 : 2 * k = 1 := by exact_mod_cast h3
  omega

/-- Test (T-duality): two distinct points of `X`, the line of `(1, 0)` and its T-dual, are the
same point of `T^1`.
Catalogue: qt-con-narain-moduli-space. -/
theorem narainModuliSpace_tDuality :
    ∃ W W' : narainCovering 1, W ≠ W' ∧ (Quot.mk _ W : NarainModuliSpace 1) = Quot.mk _ W' := by
  set e₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 1) (fun _ => 0) with he₀
  have hQ : 0 < (lorentzianSpace 1).form e₀ := by rw [lorentzianSpace_form_one]; norm_num [he₀]
  have hQ' : 0 < (lorentzianSpace 1).form (tDuality.val e₀) := by
    rw [(tDuality_mem_narainDualityGroup e₀).1]; exact hQ
  refine ⟨⟨_, span_mem_narainCovering hQ⟩, ⟨_, span_mem_narainCovering hQ'⟩, ?_,
    Quot.sound ⟨tDuality, tDuality_mem_narainDualityGroup, ?_⟩⟩
  · intro h
    have hmem : tDuality.val e₀ ∈ Submodule.span ℝ {e₀} := by
      rw [show Submodule.span ℝ {e₀} = Submodule.span ℝ {tDuality.val e₀} from
        congrArg Subtype.val h]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have h2 := congrFun hc (.inr 0)
    have e2 : tDuality.val e₀ (.inr 0) = 3 / 4 := by
      show (3 * 1 - 5 * 0) / 4 = (3 / 4 : ℝ)
      norm_num
    rw [e2] at h2
    norm_num [he₀] at h2
  · show (Submodule.span ℝ {e₀}).map tDuality.val = Submodule.span ℝ {tDuality.val e₀}
    rw [Submodule.map_span, Set.image_singleton]

/-- Degenerate case: `T^0` has at most one point (`X` of `d = 0` is a point).
Catalogue: qt-con-narain-moduli-space. -/
theorem narainModuliSpace_zero_subsingleton : Subsingleton (NarainModuliSpace 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  obtain ⟨W', rfl⟩ := Quot.exists_rep b
  have hW : W.1 = ⊥ := (Submodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0
  have hW' : W'.1 = ⊥ := (Submodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0
  rw [Subtype.ext (hW.trans hW'.symm)]

/-- The periods `(2i, 2)` are positively ordered. -/
theorem im_pos_square : 0 < ((![2 * I, 2] : Fin 2 → ℂ) 0 / ![2 * I, 2] 1).im := by
  show 0 < (2 * I / 2 : ℂ).im
  rw [show (2 * I / 2 : ℂ) = I by ring]
  simp

/-- The periods `(1 + i, 1)` are positively ordered. -/
theorem im_pos_tilted : 0 < ((![1 + I, 1] : Fin 2 → ℂ) 0 / ![1 + I, 1] 1).im := by
  show 0 < ((1 + I) / 1 : ℂ).im
  simp

/-- Positively ordered periods lie in the library's period domain `h^±(2)`. -/
theorem mem_periodDomain_of_im_pos {ω : Fin 2 → ℂ} (h : 0 < (ω 0 / ω 1).im) :
    (ω 0, ω 1) ∈ UpperHalfPlane.periodDomain := by
  have h1 : ω 1 ≠ 0 := fun h1 => by simp [h1] at h
  rw [Complex.div_im] at h
  have hn := Complex.normSq_pos.2 h1
  change (ω 0).re * (ω 1).im - (ω 0).im * (ω 1).re < 0
  rw [← sub_div] at h
  have := (div_pos_iff_of_pos_right hn).1 h
  linarith

/-- `τ` is the library's period coordinate `UpperHalfPlane.coordinate` at the basis `x = 1`. -/
theorem complexStructureModulus_eq_coordinate (ω : Fin 2 → ℂ) (h : 0 < (ω 0 / ω 1).im) :
    complexStructureModulus ω h =
      UpperHalfPlane.coordinate 1 (by simp) ⟨(ω 0, ω 1), mem_periodDomain_of_im_pos h⟩ := by
  ext
  simp [complexStructureModulus, UpperHalfPlane.coordinate]

/-- `τ = ω₁/ω₂`. -/
theorem coe_complexStructureModulus (ω : Fin 2 → ℂ) (h : 0 < (ω 0 / ω 1).im) :
    (complexStructureModulus ω h : ℂ) = ω 0 / ω 1 := by
  simp [complexStructureModulus, UpperHalfPlane.coordinate]

/-- The square torus with periods `(2i, 2)` has `τ = i`.
Catalogue: qt-def-complex-structure-and-complexified-kahler-modulus-of-t-2. -/
theorem complexStructureModulus_square :
    (complexStructureModulus ![2 * I, 2] im_pos_square : ℂ) = I := by
  rw [coe_complexStructureModulus]
  show (2 * I / 2 : ℂ) = I
  ring

/-- The square torus with periods `(2i, 2)` (area `4`) and `B = 0` has `σ = ½ · i · 4 = 2i`.
Catalogue: qt-def-complex-structure-and-complexified-kahler-modulus-of-t-2. -/
theorem kahlerModulus_square : (kahlerModulus ![2 * I, 2] im_pos_square 0 : ℂ) = 2 * I := by
  show (((0 : ℝ) : ℂ) + I) * ((normSq 2 * (2 * I / 2 : ℂ).im / 2 : ℝ) : ℂ) = 2 * I
  rw [show (2 * I / 2 : ℂ) = I by ring, I_im, show normSq (2 : ℂ) = 4 by norm_num [normSq_apply]]
  push_cast
  ring

/-- The tilted torus with periods `(1 + i, 1)` has `τ = 1 + i`.
Catalogue: qt-def-complex-structure-and-complexified-kahler-modulus-of-t-2. -/
theorem complexStructureModulus_tilted :
    (complexStructureModulus ![1 + I, 1] im_pos_tilted : ℂ) = 1 + I := by
  rw [coe_complexStructureModulus]
  show ((1 + I) / 1 : ℂ) = 1 + I
  rw [div_one]

/-- The tilted torus `(1 + i, 1)` (area `1`) with `B = 1` has `σ = (1 + i)/2`.
Catalogue: qt-def-complex-structure-and-complexified-kahler-modulus-of-t-2. -/
theorem kahlerModulus_tilted : (kahlerModulus ![1 + I, 1] im_pos_tilted 1 : ℂ) = (1 + I) / 2 := by
  show (((1 : ℝ) : ℂ) + I) * ((normSq 1 * ((1 + I) / 1 : ℂ).im / 2 : ℝ) : ℂ) = (1 + I) / 2
  rw [div_one, map_one]
  simp only [add_im, one_im, I_im, zero_add, one_mul]
  push_cast
  ring

/-- `(σ, τ) ↦ (σ, g • τ)`. -/
def onTau (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Equiv.Perm (ℍ × ℍ) :=
  (Equiv.refl ℍ).prodCongr (MulAction.toPerm g)

/-- `V (1 + i, 2 + i) = (-1 + i, -2 + i)`.
Catalogue: qt-con-free-generation-of-o-2-2-z-by-s-st-u-v. -/
theorem parityV_apply :
    ((parityV (UpperHalfPlane.mk (1 + I) (by simp), UpperHalfPlane.mk (2 + I) (by simp))).1 : ℂ) =
        -1 + I ∧
      ((parityV (UpperHalfPlane.mk (1 + I) (by simp), UpperHalfPlane.mk (2 + I) (by simp))).2 : ℂ) =
        -2 + I := by
  constructor
  · show ((UpperHalfPlane.J • UpperHalfPlane.mk (1 + I) _ : ℍ) : ℂ) = -1 + I
    rw [UpperHalfPlane.coe_J_smul]
    apply Complex.ext <;> simp
  · show ((UpperHalfPlane.J • UpperHalfPlane.mk (2 + I) _ : ℍ) : ℂ) = -2 + I
    rw [UpperHalfPlane.coe_J_smul]
    apply Complex.ext <;> simp

/-- The mirror `U` is in the group. -/
theorem prodComm_mem_twoTorusDualityGroup : Equiv.prodComm ℍ ℍ ∈ twoTorusDualityGroup :=
  Subgroup.subset_closure
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- Characterisation: the translation `T : τ ↦ τ + 1` lies in the group (`T = S⁻¹ · ST`).
Catalogue: qt-con-free-generation-of-o-2-2-z-by-s-st-u-v. -/
theorem onTau_T_mem_twoTorusDualityGroup : onTau ModularGroup.T ∈ twoTorusDualityGroup := by
  have hS : onTau ModularGroup.S ∈ twoTorusDualityGroup :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hST : onTau (ModularGroup.S * ModularGroup.T) ∈ twoTorusDualityGroup :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have e : onTau (ModularGroup.S * ModularGroup.T) =
      onTau ModularGroup.S * onTau ModularGroup.T := by
    ext x <;> simp [onTau, mul_smul]
  rw [e] at hST
  simpa using mul_mem (inv_mem hS) hST

/-- Characterisation: the translation `T' : σ ↦ σ + 1` lies in the group (`T' = U T U`).
Catalogue: qt-con-free-generation-of-o-2-2-z-by-s-st-u-v. -/
theorem sigmaTranslation_mem_twoTorusDualityGroup :
    (MulAction.toPerm ModularGroup.T).prodCongr (Equiv.refl ℍ) ∈ twoTorusDualityGroup := by
  have e : (MulAction.toPerm ModularGroup.T).prodCongr (Equiv.refl ℍ) =
      Equiv.prodComm ℍ ℍ * onTau ModularGroup.T * Equiv.prodComm ℍ ℍ := by
    ext x <;> simp [onTau]
  rw [e]
  exact mul_mem (mul_mem prodComm_mem_twoTorusDualityGroup onTau_T_mem_twoTorusDualityGroup)
    prodComm_mem_twoTorusDualityGroup

/-- The duality group is countable: it is generated by four elements. -/
theorem countable_twoTorusDualityGroup : Countable twoTorusDualityGroup := by
  rw [twoTorusDualityGroup, FreeGroup.closure_eq_range]
  exact (Set.countable_range _).to_subtype

/-- `ℍ × ℍ` is uncountable. -/
theorem not_countable_upperHalfPlane_prod : ¬ Countable (ℍ × ℍ) := by
  intro h
  have hinj : Function.Injective fun t : ℝ =>
      ((UpperHalfPlane.mk (t + I) (by simp), UpperHalfPlane.I) : ℍ × ℍ) := by
    intro s t hst
    have := congrArg (fun x : ℍ × ℍ => (x.1 : ℂ).re) hst
    simpa using this
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2 hinj.countable)

/-- No countable group of permutations of `ℍ × ℍ` has a single orbit. -/
theorem not_forall_mem_orbit_twoTorusDualityGroup (x : ℍ × ℍ) :
    ¬ ∀ y : ℍ × ℍ, ∃ g ∈ twoTorusDualityGroup, g x = y := by
  intro h
  have := countable_twoTorusDualityGroup
  refine not_countable_upperHalfPlane_prod
    (Function.Surjective.countable (f := fun g : twoTorusDualityGroup => (g : Equiv.Perm _) x) ?_)
  intro y
  obtain ⟨g, hg, rfl⟩ := h y
  exact ⟨⟨g, hg⟩, rfl⟩

/-- The duality group is not all of `Perm (ℍ × ℍ)`.
Catalogue: qt-con-free-generation-of-o-2-2-z-by-s-st-u-v. -/
theorem twoTorusDualityGroup_ne_top : twoTorusDualityGroup ≠ ⊤ := by
  classical
  intro h
  refine not_forall_mem_orbit_twoTorusDualityGroup (UpperHalfPlane.I, UpperHalfPlane.I) fun y =>
    ⟨Equiv.swap (UpperHalfPlane.I, UpperHalfPlane.I) y, h ▸ Subgroup.mem_top _,
      Equiv.swap_apply_left _ _⟩

/-- `(0, √2) = v₁ + v₄ ∈ Γ^{2,2}(i, i)`, a vector of norm `|p|² - |p̄|² = -2`.
Catalogue: qt-con-narain-lattice-gamma-2-2. -/
theorem mem_gammaTwoTwo_I_I :
    ((0 : ℂ), ((√2 : ℝ) : ℂ)) ∈ gammaTwoTwo UpperHalfPlane.I UpperHalfPlane.I := by
  set c : ℝ := (√(2 * UpperHalfPlane.I.im * UpperHalfPlane.I.im))⁻¹ with hc
  have h1 : c • ((1 : ℂ), (1 : ℂ)) ∈ gammaTwoTwo UpperHalfPlane.I UpperHalfPlane.I :=
    Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_insert _ _))
  have h4 : c • ((UpperHalfPlane.I : ℂ) * UpperHalfPlane.I,
      conj (UpperHalfPlane.I : ℂ) * UpperHalfPlane.I) ∈
      gammaTwoTwo UpperHalfPlane.I UpperHalfPlane.I :=
    Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  convert add_mem h1 h4 using 1
  have hc2 : c = (√2)⁻¹ := by rw [hc, UpperHalfPlane.I_im]; norm_num
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [hc2]

/-- Test (evenness): `|p|² - |p̄|²` is an even integer on `Γ^{2,2}(σ, τ)`; for
`v = m₁(1, 1) + m₂(σ, σ̄) + n₁(τ, τ) + n₂(στ, σ̄τ)` (scaled) it is `-2(m₁n₂ - m₂n₁)`.
Catalogue: qt-con-narain-lattice-gamma-2-2. -/
theorem gammaTwoTwo_even (σ τ : ℍ) {v : ℂ × ℂ} (hv : v ∈ gammaTwoTwo σ τ) :
    ∃ n : ℤ, normSq v.1 - normSq v.2 = 2 * n := by
  unfold gammaTwoTwo at hv
  simp only [Set.image_insert_eq, Set.image_singleton] at hv
  obtain ⟨a, z1, hz1, rfl⟩ := Submodule.mem_span_insert.1 hv
  obtain ⟨b, z2, hz2, rfl⟩ := Submodule.mem_span_insert.1 hz1
  obtain ⟨c, z3, hz3, rfl⟩ := Submodule.mem_span_insert.1 hz2
  obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hz3
  refine ⟨b * c - a * e, ?_⟩
  have hpos : 0 < 2 * σ.im * τ.im := by have := σ.im_pos; have := τ.im_pos; positivity
  have hs : (√(2 * σ.im * τ.im))⁻¹ ^ 2 * (2 * σ.im * τ.im) = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  set s := (√(2 * σ.im * τ.im))⁻¹
  simp [normSq_apply, real_smul, zsmul_eq_mul]
  linear_combination (2 * ((b : ℝ) * c - a * e)) * hs

/-- `p̄ ↦ conj p̄` on `ℂ × ℂ`, an element of `O(2) × O(2)`. -/
def conjSnd : ℂ × ℂ →ₗ[ℤ] ℂ × ℂ :=
  ((AddMonoidHom.id ℂ).prodMap (starRingEnd ℂ).toAddMonoidHom).toIntLinearMap

theorem conjSnd_smul (c : ℝ) (a b : ℂ) : conjSnd (c • (a, b)) = c • (a, conj b) := by
  refine Prod.ext ?_ ?_ <;> simp [conjSnd, real_smul]

/-- Characterisation (the `σ ↔ τ` symmetry): `Γ^{2,2}(τ, σ)` is the image of `Γ^{2,2}(σ, τ)` under
`p̄ ↦ conj p̄`.
Catalogue: qt-con-narain-lattice-gamma-2-2. -/
theorem gammaTwoTwo_symm (σ τ : ℍ) : gammaTwoTwo τ σ = (gammaTwoTwo σ τ).map conjSnd := by
  unfold gammaTwoTwo
  rw [Submodule.map_span, Set.image_image]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton]
  have hc : √(2 * τ.im * σ.im) = √(2 * σ.im * τ.im) := by ring_nf
  rw [hc]
  simp only [conjSnd_smul, map_one, map_mul, Complex.conj_conj]
  rw [mul_comm (τ : ℂ) σ, mul_comm (conj (τ : ℂ)) σ]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Test (mirror symmetry `U`): `(σ, τ)` and `(τ, σ)` are the same theory.
Catalogue: qt-con-moduli-space-of-elliptic-curve-cfts-t-duality-moduli-space-o. -/
theorem twoTorusModuliSpace_mirror (σ τ : ℍ) :
    (Quotient.mk _ (σ, τ) : TwoTorusModuliSpace) = Quotient.mk _ (τ, σ) :=
  Quotient.sound <| MulAction.orbitRel_apply.2 <| MulAction.mem_orbit_iff.2
    ⟨⟨_, prodComm_mem_twoTorusDualityGroup⟩, rfl⟩

/-- `(σ, τ + 1)` and `(σ, τ)` are the same theory (modular invariance in `τ`).
Catalogue: qt-con-moduli-space-of-elliptic-curve-cfts-t-duality-moduli-space-o. -/
theorem twoTorusModuliSpace_T (σ τ : ℍ) :
    (Quotient.mk _ (σ, ModularGroup.T • τ) : TwoTorusModuliSpace) = Quotient.mk _ (σ, τ) :=
  Quotient.sound <| MulAction.orbitRel_apply.2 <| MulAction.mem_orbit_iff.2
    ⟨⟨_, onTau_T_mem_twoTorusDualityGroup⟩, rfl⟩

/-- The duality identifies some but not all theories: the moduli space has two distinct points.
Catalogue: qt-con-moduli-space-of-elliptic-curve-cfts-t-duality-moduli-space-o. -/
theorem not_subsingleton_twoTorusModuliSpace : ¬ Subsingleton TwoTorusModuliSpace := by
  intro h
  refine not_forall_mem_orbit_twoTorusDualityGroup (UpperHalfPlane.I, UpperHalfPlane.I) fun y => ?_
  have e : (Quotient.mk _ y : TwoTorusModuliSpace) =
      Quotient.mk _ (UpperHalfPlane.I, UpperHalfPlane.I) :=
    @Subsingleton.elim _ h _ _
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact e))
  exact ⟨g, g.2, hg⟩

end ToroidalModel
