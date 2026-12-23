import Canon.Algebra.Vertex.Lattice

open MvPolynomial Matrix LatticeVertexAlgebra

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeVertexAlgebra.Sanity

/-- The Gram matrix `(2)` of the `A₁` root lattice. -/
abbrev gramA1 : Matrix (Fin 1) (Fin 1) ℤ := !![2]

lemma bilin_gramA1 (a b : Fin 1 → ℤ) : Matrix.toBilin' gramA1 a b = 2 * (a 0 * b 0) := by
  simp [Matrix.toBilin'_apply', gramA1, dotProduct, Matrix.mulVec]
  ring

/-- The Frenkel–Kac cocycle `ε(mα, nα) = (-1)^{mn}` on `A₁`, the root lattice of `sl₂`. -/
def a1Cocycle : FrenkelKacCocycle (Matrix.toBilin' gramA1) where
  toFun a b := (-1) ^ (a 0 * b 0)
  map_add_left a b c := by simp [add_mul, _root_.zpow_add]
  map_add_right a b c := by simp [mul_add, _root_.zpow_add]
  map_self a := by rw [bilin_gramA1, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- `A₁` carries a Frenkel–Kac cocycle. -/
theorem frenkelKac_a1_exists : Nonempty (FrenkelKacCocycle (Matrix.toBilin' gramA1)) :=
  ⟨a1Cocycle⟩

/-- Every Frenkel–Kac cocycle on `A₁` has `ε(α, α) = -1` (the trivial sign is not one). -/
theorem frenkelKac_a1_self (ε : FrenkelKacCocycle (Matrix.toBilin' gramA1)) :
    ε.toFun 1 1 = -1 := by
  rw [ε.map_self, bilin_gramA1]; simp

/-- On an even symmetric lattice a Frenkel–Kac cocycle has commutator `(-1)^{(α, β)}`. -/
theorem frenkelKac_comm {L : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
    (hB : ∀ x y, B x y = B y x) (hev : ∀ x, Even (B x x)) (ε : FrenkelKacCocycle B) (α β : L) :
    ε.toFun α β * ε.toFun β α = (-1) ^ B α β := by
  obtain ⟨k, hk⟩ := hev α
  obtain ⟨l, hl⟩ := hev β
  have e : B (α + β) (α + β) / 2 = k + B α β + l := by
    simp only [map_add, LinearMap.add_apply]; rw [hB β α]; omega
  have h := ε.map_self (α + β)
  rw [ε.map_add_left, ε.map_add_right, ε.map_add_right, ε.map_self α, ε.map_self β, e,
    show B α α / 2 = k by omega, show B β β / 2 = l by omega, _root_.zpow_add, _root_.zpow_add] at h
  apply mul_left_cancel (a := ((-1 : ℤˣ) ^ k * (-1) ^ l))
  calc (-1) ^ k * (-1) ^ l * (ε.toFun α β * ε.toFun β α)
      = (-1) ^ k * ε.toFun α β * (ε.toFun β α * (-1) ^ l) := by ac_rfl
    _ = (-1) ^ k * (-1) ^ B α β * (-1) ^ l := h
    _ = (-1) ^ k * (-1) ^ l * (-1) ^ B α β := by ac_rfl

/-- The trivial sign on `ℤ¹`. -/
def trivialBoseFermi : BoseFermiCocycle (Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) ℤ)) where
  toFun _ _ := 1
  map_add_left _ _ _ := (mul_one 1).symm
  map_add_right _ _ _ := (mul_one 1).symm
  map_comm a b := by
    have h : ∀ x y : Fin 1 → ℤ, Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) ℤ) x y = x 0 * y 0 := by
      intro x y; simp [Matrix.toBilin'_apply', dotProduct]
    rw [h, h, h, show a 0 * a 0 * (b 0 * b 0) + a 0 * b 0 = a 0 * b 0 * (a 0 * b 0 + 1) by ring,
      (Int.even_mul_succ_self _).neg_one_zpow, mul_one]

/-- On `ℤ¹` (one fermion) the trivial sign is a Bose–Fermi cocycle. -/
theorem boseFermi_trivial_Z1 :
    Nonempty (BoseFermiCocycle (Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) ℤ))) :=
  ⟨trivialBoseFermi⟩

/-- On `ℤ²` every Bose–Fermi cocycle anticommutes at the two unit vectors (so it is not trivial). -/
theorem boseFermi_Z2_units
    (ε : BoseFermiCocycle (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℤ))) :
    ε.toFun ![1, 0] ![0, 1] * ε.toFun ![0, 1] ![1, 0] = -1 := by
  rw [ε.map_comm]; simp [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_two]

/-- The exponent `∑_{i < j} α_i β_j` of the standard Bose–Fermi sign on `ℤⁿ`. -/
def boseFermiExp {n : ℕ} (α β : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then α i * β j else 0

lemma boseFermiExp_add_left {n : ℕ} (α β γ : Fin n → ℤ) :
    boseFermiExp (α + β) γ = boseFermiExp α γ + boseFermiExp β γ := by
  simp only [boseFermiExp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [add_mul]

lemma boseFermiExp_add_right {n : ℕ} (α β γ : Fin n → ℤ) :
    boseFermiExp α (β + γ) = boseFermiExp α β + boseFermiExp α γ := by
  simp only [boseFermiExp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mul_add]

lemma boseFermiExp_parity {n : ℕ} (α β : Fin n → ℤ) :
    Even ((α ⬝ᵥ α) * (β ⬝ᵥ β) + α ⬝ᵥ β - (boseFermiExp α β + boseFermiExp β α)) := by
  have split : ∑ i, ∑ j, α i * β j = boseFermiExp α β + boseFermiExp β α + α ⬝ᵥ β := by
    have h : ∀ i j : Fin n, α i * β j = (if i < j then α i * β j else 0) +
        (if j < i then β j * α i else 0) + (if i = j then α i * β j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp
      · simp [h, h.ne', h.not_gt, mul_comm]
    simp only [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j,
      Finset.sum_add_distrib, boseFermiExp, dotProduct]
    rw [Finset.sum_comm (f := fun i j => if j < i then β j * α i else 0)]
    simp
  have sq : ∀ x : ℤ, Even (x * x - x) := fun x => by
    rw [show x * x - x = x * (x - 1) by ring]; exact Int.even_mul_pred_self x
  have hs : ∀ γ : Fin n → ℤ, Even (γ ⬝ᵥ γ - ∑ i, γ i) := fun γ => by
    rw [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.even_sum _ fun i _ => sq (γ i)
  obtain ⟨a, ha⟩ := hs α
  obtain ⟨b, hb⟩ := hs β
  have hprod : (∑ i, α i) * (∑ j, β j) = ∑ i, ∑ j, α i * β j := Finset.sum_mul_sum _ _ _ _
  have e : (α ⬝ᵥ α) * (β ⬝ᵥ β) + α ⬝ᵥ β - (boseFermiExp α β + boseFermiExp β α) =
      (a + a) * (b + b) + (a + a) * (∑ j, β j) + (∑ i, α i) * (b + b) + 2 * (α ⬝ᵥ β) := by
    rw [show α ⬝ᵥ α = a + a + ∑ i, α i by omega, show β ⬝ᵥ β = b + b + ∑ j, β j by omega]
    linear_combination hprod + split
  rw [e]
  exact ⟨a * (b + b) + a * ∑ j, β j + (∑ i, α i) * b + α ⬝ᵥ β,  by ring⟩

/-- The standard Bose–Fermi cocycle `ε(α, β) = (-1)^{∑_{i < j} α_i β_j}` on `ℤⁿ` with the
standard form, the sign making the vertex operators of distinct unit vectors anticommute. -/
def boseFermiZn (n : ℕ) : BoseFermiCocycle (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) ℤ)) where
  toFun α β := (-1) ^ boseFermiExp α β
  map_add_left α β γ := by rw [boseFermiExp_add_left, _root_.zpow_add]
  map_add_right α β γ := by rw [boseFermiExp_add_right, _root_.zpow_add]
  map_comm α β := by
    simp only [Matrix.toBilin'_apply', Matrix.one_mulVec]
    have h := congrArg (fun k : ℤ => ((-1 : ℤˣ) ^ k))
      (sub_add_cancel ((α ⬝ᵥ α) * (β ⬝ᵥ β) + α ⬝ᵥ β) (boseFermiExp α β + boseFermiExp β α))
    simp only [_root_.zpow_add, (boseFermiExp_parity α β).neg_one_zpow, one_mul] at h
    rw [h, ← _root_.zpow_add]

/-- `ℤ²` carries a Bose–Fermi cocycle (the two-fermion case, where the trivial sign fails). -/
theorem boseFermi_Z2_exists :
    Nonempty (BoseFermiCocycle (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℤ))) :=
  ⟨boseFermiZn 2⟩

/-- The `gl₂` images `h_α ↦ α·diag(1, -1)`, `x_{±α} ↦ E₁₂, -E₂₁` of the `A₁` generators. -/
def a1Rep : FreeLieAlgebra ℂ ((Fin 1 → ℤ) ⊕ ChevalleyLieAlgebra.Root (Matrix.toBilin' gramA1))
    →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  FreeLieAlgebra.lift ℂ (Sum.elim (fun α => (α 0 : ℂ) • !![1, 0; 0, -1])
    fun a => if a.1 0 = 1 then !![0, 1; 0, 0] else !![0, 0; -1, 0])

lemma a1_root (a : ChevalleyLieAlgebra.Root (Matrix.toBilin' gramA1)) :
    a.1 0 = 1 ∨ a.1 0 = -1 := by
  have h := a.2
  rw [bilin_gramA1] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one (show a.1 0 * a.1 0 = 1 by linarith)

/-- The `A₁` relations hold in `gl₂` under `a1Rep`. -/
theorem chevalley_a1_relations_le_ker :
    ChevalleyLieAlgebra.relations a1Cocycle ⊆ (a1Rep.ker : Set _) := by
  intro r hr
  simp only [ChevalleyLieAlgebra.relations, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq] at hr
  rw [SetLike.mem_coe, LieHom.mem_ker]
  rcases hr with ((((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨a, b, hab, rfl⟩) | ⟨a, b, c, habc, rfl⟩) |
    ⟨a, b, hab, hc, rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [a1Rep]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [a1Rep, Ring.lie_def] <;> ring
  · rcases a1_root p.2 with h | h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [a1Rep, h, bilin_gramA1, Ring.lie_def] <;> ring
  · have hb : b.1 0 = -a.1 0 := by have := congrFun hab 0; simp at this; omega
    rcases a1_root a with h | h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [a1Rep, h, hb, Ring.lie_def]
  · exfalso
    have := congrFun habc 0
    simp at this
    rcases a1_root a with h1 | h1 <;> rcases a1_root b with h2 | h2 <;>
      rcases a1_root c with h3 | h3 <;> omega
  · have hab' : a.1 0 = b.1 0 := by
      rcases a1_root a with h1 | h1 <;> rcases a1_root b with h2 | h2 <;> try omega
      all_goals exact absurd (funext fun i => by fin_cases i; simp [h1, h2]) hab
    simp [a1Rep, hab']

/-- The positive root of `A₁`. -/
def a1Root : ChevalleyLieAlgebra.Root (Matrix.toBilin' gramA1) := ⟨1, by simp [bilin_gramA1]⟩

/-- In the `A₁` Chevalley presentation the root vector `x_α` is nonzero. -/
theorem chevalley_a1_rootVector_ne_zero :
    (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (Sum.inr a1Root)) :
      ChevalleyLieAlgebra a1Cocycle) ≠ 0 := by
  intro h0
  rw [LieSubmodule.Quotient.mk_eq_zero'] at h0
  have := LieSubmodule.lieSpan_le.2 chevalley_a1_relations_le_ker h0
  rw [LieHom.mem_ker, a1Rep, FreeLieAlgebra.lift_of_apply] at this
  have h01 := congrFun (congrFun this 0) 1
  simp [a1Root] at h01

/-- In the `A₁` Chevalley presentation the Cartan generator `h_α` is nonzero. -/
theorem chevalley_a1_cartan_ne_zero :
    (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (Sum.inl 1)) :
      ChevalleyLieAlgebra a1Cocycle) ≠ 0 := by
  intro h0
  rw [LieSubmodule.Quotient.mk_eq_zero'] at h0
  have := LieSubmodule.lieSpan_le.2 chevalley_a1_relations_le_ker h0
  rw [LieHom.mem_ker, a1Rep, FreeLieAlgebra.lift_of_apply] at this
  have h00 := congrFun (congrFun this 0) 0
  simp at h00

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma one_eq_basis : (1 : MvPolynomial (ι × ℕ) ℂ) = basisMonomials (ι × ℕ) ℂ 0 := by
  show (1 : MvPolynomial (ι × ℕ) ℂ) = monomial 0 1
  exact C_1.symm

lemma stateField_single_single (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G))
    (β γ : ι → ℤ) (n : ℤ) :
    VertexOperator.ncoeff (stateField G ε (Finsupp.single β 1)) n (Finsupp.single γ 1) =
      Finsupp.single (β + γ) ((stateFieldCoeff G (ε.toFun β γ) β 0 γ 0).coeff (-n - 1)) := by
  rw [VertexOperator.ncoeff_apply, HVertexOperator.coeff_apply_apply, stateField,
    Finsupp.lsum_single, one_eq_basis, Module.Basis.constr_basis, Finsupp.lsum_single,
    Module.Basis.constr_basis]
  simp

omit [DecidableEq ι] in
lemma stateFieldCoeff_zero (G : Matrix ι ι ℤ) (s : ℤˣ) (β γ : ι → ℤ) (j : ℕ) :
    (stateFieldCoeff G s β 0 γ 0).coeff ((j : ℤ) + β ⬝ᵥ G *ᵥ γ) =
      C ((s : ℤ) : ℂ) * schurCoeff (fun n => ∑ i, (β i : ℂ) • X (i, n)) j := by
  simp only [stateFieldCoeff, Finsupp.prod_zero_index, Finsupp.support_zero, Finset.prod_empty,
    one_mul, coeff_zero_one, mul_one]
  rw [HahnSeries.coeff_single_mul_add, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

lemma cocycle_zero_right (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G))
    (β : ι → ℤ) : ε.toFun β 0 = 1 := by
  have := ε.map_add_right β 0 0
  rw [add_zero] at this
  exact mul_eq_left.mp this.symm

/-- Creation: `X(β, z)𝟙 = e^β + O(z)`, i.e. `(e^β)_(-1) 𝟙 = e^β`. -/
theorem vertexOperator_vacuum (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G))
    (β : ι → ℤ) :
    VertexOperator.ncoeff (vertexOperator G ε β) (-1) vacuum = Finsupp.single β 1 := by
  have h := stateFieldCoeff_zero G 1 β 0 0
  simp only [Matrix.mulVec_zero, dotProduct_zero, Nat.cast_zero, add_zero] at h
  rw [vertexOperator, vacuum, stateField_single_single, add_zero, cocycle_zero_right,
    show (-(-1 : ℤ) - 1) = 0 by norm_num, h]
  simp [schurCoeff]

/-- Translation: `(e^β)_(-2) 𝟙 = β(-1) e^β = L_{-1} e^β`. -/
theorem vertexOperator_translation (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G))
    (β : ι → ℤ) :
    VertexOperator.ncoeff (vertexOperator G ε β) (-2) vacuum =
      translation (Finsupp.single β 1) := by
  have h := stateFieldCoeff_zero G 1 β 0 1
  simp only [Matrix.mulVec_zero, dotProduct_zero, Nat.cast_one, add_zero] at h
  rw [vertexOperator, vacuum, stateField_single_single, add_zero, cocycle_zero_right,
    show (-(-2 : ℤ) - 1) = 1 by norm_num, h]
  simp [translation, schurCoeff, Finsupp.single_finsetSum]

/-- `Y(𝟙, z) e^γ = e^γ + O(z)`: the vacuum's field starts with the identity. -/
theorem stateField_vacuum (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G))
    (γ : ι → ℤ) :
    VertexOperator.ncoeff (stateField G ε vacuum) (-1) (Finsupp.single γ 1) =
      Finsupp.single γ 1 := by
  have h := stateFieldCoeff_zero G (ε.toFun 0 γ) 0 γ 0
  simp only [zero_dotProduct, Nat.cast_zero, add_zero] at h
  have hε : ε.toFun 0 γ = 1 := by
    have := ε.map_add_left 0 0 γ
    rw [add_zero] at this
    exact mul_eq_left.mp this.symm
  rw [vacuum, stateField_single_single, zero_add, show (-(-1 : ℤ) - 1) = 0 by norm_num, h, hε]
  simp [schurCoeff]

omit [Fintype ι] [DecidableEq ι] in
lemma coeff_single_one_mul_eq {R : Type*} [CommRing R] (v : ι × ℕ)
    (p q : MvPolynomial (ι × ℕ) R) :
    coeff (Finsupp.single v 1) (p * q) = constantCoeff p * coeff (Finsupp.single v 1) q +
      coeff (Finsupp.single v 1) p * constantCoeff q := by
  classical
  have h : ∀ r : MvPolynomial (ι × ℕ) R,
      coeff (Finsupp.single v 1) r = constantCoeff (pderiv v r) := by
    intro r; rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [h, h, h, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
lemma constantCoeff_eval₂_shift (v : ι × ℕ)
    (B : ι × ℕ → HahnSeries ℤ (MvPolynomial (ι × ℕ) ℂ)) (p : MvPolynomial (ι × ℕ) ℂ) :
    constantCoeff (eval₂ (C.comp (HahnSeries.C.comp C))
      (fun w => C (HahnSeries.single 0 (X w)) + X v * C (B w)) p) = HahnSeries.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp => simp [hp]

omit [Fintype ι] [DecidableEq ι] in
/-- The first-order part of the annihilation shift `h_w ↦ h_w + s z^{e w} c w` is the derivation
`h_w ↦ c w` on the `z^{e w}` coefficient. -/
lemma coeff_eval₂_shift (v : ι × ℕ) (e : ι × ℕ → ℤ) (c : ι × ℕ → MvPolynomial (ι × ℕ) ℂ)
    (p : MvPolynomial (ι × ℕ) ℂ) (k : ℤ) :
    (coeff (Finsupp.single v 1) (eval₂ (C.comp (HahnSeries.C.comp C))
      (fun w => C (HahnSeries.single 0 (X w)) + X v * C (HahnSeries.single (e w) (c w)))
        p)).coeff k =
      mkDerivation ℂ (fun w => if e w = k then c w else 0) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    classical
    rw [derivation_C, eval₂_C, RingHom.comp_apply, coeff_C,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]
    rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp =>
    classical
    have h1 : coeff (Finsupp.single v 1)
        (C (HahnSeries.single 0 (X w)) + X v * C (HahnSeries.single (e w) (c w))) =
          HahnSeries.single (e w) (c w) := by
      rw [coeff_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, mul_comm,
        C_mul_X_eq_monomial, coeff_monomial, if_pos rfl, zero_add]
    have h2 : constantCoeff
        (C (HahnSeries.single 0 (X w)) + X v * C (HahnSeries.single (e w) (c w))) =
          HahnSeries.single 0 (X w) := by simp
    rw [eval₂_mul, eval₂_X, coeff_single_one_mul_eq, constantCoeff_eval₂_shift, h1, h2,
      Derivation.leibniz, mkDerivation_X, ← hp, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_add,
      HahnSeries.coeff_smul, HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_single,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    split_ifs with h h' h' <;> first | ring1 | exact absurd h.symm h' | exact absurd h'.symm h

omit [Fintype ι] [DecidableEq ι] in
lemma prod_eq_eval₂_monomial
    (f : ι × ℕ → MvPolynomial (ι × ℕ) (HahnSeries ℤ (MvPolynomial (ι × ℕ) ℂ)))
    (b : ι × ℕ →₀ ℕ) :
    (b.prod fun w m => f w ^ m) = eval₂ (C.comp (HahnSeries.C.comp C)) f (monomial b 1) := by
  rw [eval₂_monomial, map_one, one_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma schurCoeff_const_zero (k : ℕ) :
    schurCoeff (fun _ => (0 : MvPolynomial (ι × ℕ) ℂ)) k = if k = 0 then 1 else 0 := by
  cases k <;> simp [schurCoeff]

omit [Fintype ι] [DecidableEq ι] in
lemma ofPowerSeries_coeff_of_neg (x : PowerSeries (MvPolynomial (ι × ℕ) ℂ)) {k : ℤ}
    (hk : k < 0) : (HahnSeries.ofPowerSeries ℤ _ x).coeff k = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨n, -, hn⟩
  simp only [Nat.castOrderEmbedding_apply] at hn
  omega

omit [Fintype ι] [DecidableEq ι] in
lemma mkDerivation_const_zero :
    (mkDerivation ℂ fun _ : ι × ℕ => (0 : MvPolynomial (ι × ℕ) ℂ)) = 0 :=
  derivation_ext fun w => by simp

lemma cocycle_zero_left (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G))
    (γ : ι → ℤ) : ε.toFun 0 γ = 1 := by
  have := ε.map_add_left 0 0 γ
  rw [add_zero] at this
  exact mul_eq_left.mp this.symm

lemma stateField_monomial_monomial (G : Matrix ι ι ℤ)
    (ε : FrenkelKacCocycle (Matrix.toBilin' G)) (β γ : ι → ℤ) (a b : ι × ℕ →₀ ℕ) (n : ℤ) :
    VertexOperator.ncoeff (stateField G ε (Finsupp.single β (monomial a 1))) n
      (Finsupp.single γ (monomial b 1)) =
      Finsupp.single (β + γ) ((stateFieldCoeff G (ε.toFun β γ) β a γ b).coeff (-n - 1)) := by
  have hb : ∀ c, (monomial c 1 : MvPolynomial (ι × ℕ) ℂ) = basisMonomials (ι × ℕ) ℂ c :=
    fun c => by rw [coe_basisMonomials]
  rw [VertexOperator.ncoeff_apply, HVertexOperator.coeff_apply_apply, stateField,
    Finsupp.lsum_single, hb, Module.Basis.constr_basis, Finsupp.lsum_single, hb,
    Module.Basis.constr_basis]
  simp

/-- `Y(h_i(-1)𝟙, z) = h_i(z)`: the state–field map at the oscillator `X (i, 0) ⊗ e^0` is the
Heisenberg field of `e_i`, built independently from the modes. The creation part, the zero mode
on `e^γ`, and the annihilation shift `h_j(-l-1) ↦ … + (l+1) G_{ij} z^{-l-2}` are all compared. -/
theorem stateField_heisenberg (G : Matrix ι ι ℤ) (ε : FrenkelKacCocycle (Matrix.toBilin' G))
    (i : ι) :
    stateField G ε (Finsupp.single 0 (X (i, 0))) = heisenbergField G (Pi.single i 1) := by
  apply HVertexOperator.coeff_inj
  funext k
  apply Finsupp.lhom_ext'
  intro γ
  apply (basisMonomials (ι × ℕ) ℂ).ext
  intro b
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coe_basisMonomials,
    VertexOperator.coeff_eq_ncoeff, VertexOperator.coeff_eq_ncoeff, X,
    stateField_monomial_monomial, heisenbergField, VertexOperator.ncoeff_of_coeff,
    cocycle_zero_left, zero_add, show -(-k - 1) - 1 = k by ring]
  simp only [stateFieldCoeff, zero_dotProduct, Finsupp.support_single _ one_ne_zero,
    Finset.prod_singleton, Finset.sum_singleton, Finsupp.single_eq_same,
    Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero, Matrix.zero_vecMul]
  simp [Finset.sum_range_succ]
  have hS : PowerSeries.mk (schurCoeff fun _ => (0 : MvPolynomial (ι × ℕ) ℂ)) = 1 := by
    ext n; simp [schurCoeff_const_zero, PowerSeries.coeff_one]
  have h1 : ∀ A : HahnSeries ℤ (MvPolynomial (ι × ℕ) ℂ),
      coeff (Finsupp.single (i, 0) 1) (1 + X (i, 0) * C A) = A := fun A => by
    rw [coeff_add, coeff_one, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, mul_comm,
      C_mul_X_eq_monomial, coeff_monomial, if_pos rfl, zero_add]
  rw [hS, map_one, one_mul, prod_eq_eval₂_monomial, coeff_single_one_mul_eq, ← map_add, h1,
    constantCoeff_eval₂_shift]
  simp only [map_add, map_one, map_mul, constantCoeff_X, constantCoeff_C, zero_mul, add_zero,
    one_mul, HahnSeries.coeff_add, coeff_eval₂_shift, HahnSeries.C_apply,
    HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_single]
  rcases lt_trichotomy k (-1) with hk | rfl | hk
  · have hn : -k - 1 = ((-k - 2).toNat + 1 : ℕ) := by omega
    rw [ofPowerSeries_coeff_of_neg _ (by omega), if_neg hk.ne, hn]
    simp only [heisenbergMode, show ¬ (((-k - 2).toNat + 1 : ℕ) : ℤ) < 0 by omega,
      show (((-k - 2).toNat + 1 : ℕ) : ℤ) ≠ 0 by omega, if_false,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearMap.smul_apply,
      Derivation.coeFn_coe, add_zero, zero_mul]
    congr 1
    rw [← Derivation.smul_apply]
    congr 1
    refine derivation_ext fun w => ?_
    rw [Derivation.smul_apply, mkDerivation_X, mkDerivation_X]
    by_cases hw : w.2 = (-k - 2).toNat
    · rw [if_pos (by omega), if_pos (by omega)]
      simp [hw, single_vecMul, Algebra.smul_def]
      left; rw [← Int.toNat_eq_max]; norm_cast
    · rw [if_neg (by omega), if_neg (by omega), smul_zero]
  · have hne : ∀ w : ι × ℕ, ¬ (-(w.2 : ℤ) - 2 = -1) := fun w => by omega
    simp only [hne, if_false, if_true, mkDerivation_const_zero, Derivation.zero_apply, zero_add,
      ofPowerSeries_coeff_of_neg _ (show (-1 : ℤ) < 0 by norm_num)]
    simp [heisenbergMode, Finsupp.smul_single, Algebra.smul_def]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    have hne : ∀ w : ι × ℕ, ¬ (-(w.2 : ℤ) - 2 = m) := fun w => by omega
    simp only [hne, if_false, mkDerivation_const_zero, Derivation.zero_apply, zero_add,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
      show ¬ ((m : ℤ) = -1) by omega, add_zero]
    simp [heisenbergMode, show -(m : ℤ) - 1 < 0 by omega,
      show (1 + (m : ℤ)).toNat - 1 = m by omega, Pi.single_apply]

/-- Frenkel–Kac pole on `A₁`: `X(α, z) e^{-α} = ε(α, -α) z^{-2}(𝟙 + O(z))` with `ε(α, -α) = -1`. -/
theorem vertexOperator_a1_pole :
    VertexOperator.ncoeff (vertexOperator gramA1 a1Cocycle 1) 1 (Finsupp.single (-1) 1) =
      -vacuum := by
  have hk : (1 : Fin 1 → ℤ) ⬝ᵥ gramA1 *ᵥ (-1) = -2 := by
    rw [← Matrix.toBilin'_apply', bilin_gramA1]; simp
  have hε : a1Cocycle.toFun 1 (-1) = -1 := by decide
  rw [vertexOperator, stateField_single_single,
    show (-(1 : ℤ) - 1) = ((0 : ℕ) : ℤ) + (1 : Fin 1 → ℤ) ⬝ᵥ gramA1 *ᵥ (-1) by rw [hk]; norm_num,
    stateFieldCoeff_zero, hε]
  simp [schurCoeff, vacuum, Finsupp.single_neg]

/-- Borcherds bracket on `A₁`: `(e^α)_(0) e^{-α} = -α(-1)𝟙`, matching `[x_α, x_{-α}] = -h_α`. -/
theorem zeroModeBracket_a1 :
    zeroModeBracket gramA1 a1Cocycle (Finsupp.single 1 1) (Finsupp.single (-1) 1) =
      Finsupp.single 0 (-X (0, 0)) := by
  have hk : (1 : Fin 1 → ℤ) ⬝ᵥ gramA1 *ᵥ (-1) = -2 := by
    rw [← Matrix.toBilin'_apply', bilin_gramA1]; simp
  have hε : a1Cocycle.toFun 1 (-1) = -1 := by decide
  simp only [zeroModeBracket, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval]
  rw [stateField_single_single,
    show (-(0 : ℤ) - 1) = ((1 : ℕ) : ℤ) + (1 : Fin 1 → ℤ) ⬝ᵥ gramA1 *ᵥ (-1) by rw [hk]; norm_num,
    stateFieldCoeff_zero, hε]
  simp [schurCoeff]

/-- The Heisenberg zero mode acts on `e^γ` by `(α, γ)`. -/
theorem heisenbergField_zero_mode (G : Matrix ι ι ℤ) (α γ : ι → ℤ) :
    VertexOperator.ncoeff (heisenbergField G α) 0 (Finsupp.single γ 1) =
      ((α ⬝ᵥ G *ᵥ γ : ℤ) : ℂ) • Finsupp.single γ 1 := by
  rw [heisenbergField, VertexOperator.ncoeff_of_coeff]
  simp [heisenbergMode]

/-- Heisenberg relation on `A₁`: `α(1) α(-1) 𝟙 = (α, α) 𝟙 = 2 · 𝟙`. -/
theorem heisenbergMode_a1_comm :
    heisenbergMode gramA1 1 1 (heisenbergMode gramA1 1 (-1) vacuum) = Finsupp.single 0 (C 2) := by
  simp [heisenbergMode, vacuum, mkDerivation_X, Matrix.vecMul, dotProduct]

omit [DecidableEq ι] in
/-- `L_{-1} 𝟙 = 0`. -/
theorem translation_vacuum : translation (vacuum : LatticeVertexAlgebra ι) = 0 := by
  simp [translation, vacuum]

omit [DecidableEq ι] in
/-- Every `L_{-1} v` vanishes in `V_L / L_{-1} V_L`. -/
theorem translationQuotient_mk_translation (v : LatticeVertexAlgebra ι) :
    (Submodule.Quotient.mk (translation v) : TranslationQuotient ι) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)

end LatticeVertexAlgebra.Sanity
