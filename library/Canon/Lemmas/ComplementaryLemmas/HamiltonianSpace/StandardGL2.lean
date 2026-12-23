/-
The cotangent bundle of the plane as a pinned Hamiltonian space of `GL₂`.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.Lemmas.ComplementaryLemmas.HamiltonianSpace.PoissonCoaction
import Canon.RepresentationTheory.GeometricLanglands.Relative.DualGroup
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The cotangent bundle of the plane

The group `GL₂` acts on the cotangent bundle of its standard representation, with moment map
`(x, y) ↦ x ⊗ y`. With the point `((0, 1), (1, 0))` this is a pinned Hamiltonian space.

## Main results

* `ComplementaryLemmas.StandardGL2.stdHamiltonian`: the Hamiltonian space.
* `ComplementaryLemmas.StandardGL2.stdPinnedSpace`: the pinned Hamiltonian space.
-/

noncomputable section

open TensorProduct MvPolynomial HopfAlgebra HopfAlgebra.SplitReductiveGroup WithConv
open ReductivePinningSanity.GL2

namespace ComplementaryLemmas.StandardGL2

/-- `ℚ[x₀, x₁, y₀, y₁]`: `Sum.inl i` is `xᵢ`, `Sum.inr i` is `yᵢ`. -/
abbrev R4 := MvPolynomial (Fin 2 ⊕ Fin 2) ℚ

/-- The coordinate `xᵢ` of `std`. -/
abbrev xv (i : Fin 2) : R4 := X (Sum.inl i)

/-- The coordinate `yᵢ` of `std^*`. -/
abbrev yv (i : Fin 2) : R4 := X (Sum.inr i)

/-- Mixed partial derivatives commute. -/
lemma pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : σ) (q : Prop) [Decidable q],
      pderiv m (if q then (1 : MvPolynomial σ ℚ) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- `∂/∂xᵢ`. -/
abbrev px (i : Fin 2) : Derivation ℚ R4 R4 := pderiv (Sum.inl i)

/-- `∂/∂yᵢ`. -/
abbrev py (i : Fin 2) : Derivation ℚ R4 R4 := pderiv (Sum.inr i)

/-- The Darboux bracket `{f, g} = ∑ᵢ ∂_{xᵢ} f ∂_{yᵢ} g - ∂_{yᵢ} f ∂_{xᵢ} g`. -/
def darbouxFun (f g : R4) : R4 :=
  px 0 f * py 0 g - py 0 f * px 0 g + (px 1 f * py 1 g - py 1 f * px 1 g)

/-- The Darboux Poisson bracket of `T*𝔸²`, `{xᵢ, yⱼ} = δᵢⱼ`. -/
def darboux : PoissonAlgebra ℚ R4 where
  bracket := LinearMap.mk₂ ℚ darbouxFun
    (fun f f' g => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxFun]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply]
    simp only [darbouxFun, px, py, pderiv_mul, map_sub, map_add,
      pderiv_comm (Sum.inl (1 : Fin 2)) (Sum.inl (0 : Fin 2)),
      pderiv_comm (Sum.inr (0 : Fin 2)) (Sum.inl (0 : Fin 2)),
      pderiv_comm (Sum.inr (1 : Fin 2)) (Sum.inl (0 : Fin 2)),
      pderiv_comm (Sum.inr (0 : Fin 2)) (Sum.inl (1 : Fin 2)),
      pderiv_comm (Sum.inr (1 : Fin 2)) (Sum.inl (1 : Fin 2)),
      pderiv_comm (Sum.inr (1 : Fin 2)) (Sum.inr (0 : Fin 2))]
    ring

theorem darboux_apply (f g : R4) : darboux.bracket f g = darbouxFun f g := rfl

/-- The bracket matrix on the coordinates. -/
theorem darboux_X (i j : Fin 2 ⊕ Fin 2) : darboux.bracket (X i) (X j) =
    match i, j with
    | .inl a, .inr b => if a = b then 1 else 0
    | .inr a, .inl b => if a = b then -1 else 0
    | _, _ => 0 := by
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [darboux_apply, darbouxFun, pderiv_X]

/-- The Darboux bracket is nondegenerate: `dxᵢ ↦ ∂_{yᵢ}`, `dyᵢ ↦ -∂_{xᵢ}`. -/
theorem darboux_nondegenerate : darboux.Nondegenerate := by
  classical
  set L := darboux.hamiltonianDerivation.liftKaehlerDifferential
  set s : Fin 2 ⊕ Fin 2 → R4 := X
  have hs : Algebra.adjoin ℚ (Set.range s) = ⊤ := MvPolynomial.adjoin_range_X
  have hL : ∀ f g, L (KaehlerDifferential.D ℚ R4 f) g = darboux.bracket f g := fun f g => by
    simp only [L, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have hspan : Submodule.span R4 (Set.range fun i => KaehlerDifferential.D ℚ R4 (s i)) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have hf : f ∈ Algebra.adjoin ℚ (Set.range s) := hs ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have key : ∀ (c : Fin 2 ⊕ Fin 2 → R4) j,
      L (∑ i, c i • KaehlerDifferential.D ℚ R4 (s i)) (s j) =
      ∑ i, c i * darboux.bracket (s i) (s j) := by
    intro c j
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, map_add, map_smul, Derivation.add_apply,
      Derivation.smul_apply, hL, smul_eq_mul]
  refine ⟨(injective_iff_map_eq_zero L).mpr fun ω hω => ?_, fun δ => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R4).mp
      (hspan ▸ Submodule.mem_top : ω ∈ Submodule.span R4 _)
    have h : ∀ j, ∑ i, c i * darboux.bracket (s i) (s j) = 0 := fun j => by
      rw [← key, hω, Derivation.zero_apply]
    have h0 := h (.inl 0)
    have h1 := h (.inl 1)
    have h2 := h (.inr 0)
    have h3 := h (.inr 1)
    simp only [s, Fintype.sum_sum_type, Fin.sum_univ_two, darboux_X] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, h0, h1, h2, h3]
  · refine ⟨∑ i, (fun i => match i with
      | .inl a => δ (yv a)
      | .inr a => -δ (xv a)) i • KaehlerDifferential.D ℚ R4 (s i), ?_⟩
    refine Derivation.ext_of_adjoin_eq_top _ hs ?_
    rintro _ ⟨j, rfl⟩
    rw [key]
    rcases j with b | b <;> fin_cases b <;>
      simp [s, Fintype.sum_sum_type, darboux_X]

/-- The antipode `S(x_{ij})` of `k[GL₂]`: the entries of `g⁻¹ = adj(g) / det g`. -/
def sv : Fin 2 → Fin 2 → GL2 ℚ :=
  ![![x 1 1 * dinv, -x 0 1 * dinv], ![-x 1 0 * dinv, x 0 0 * dinv]]

/-- The coaction `xᵢ ↦ ∑ⱼ x_{ij} ⊗ xⱼ`, `yᵢ ↦ ∑ⱼ S(x_{ji}) ⊗ yⱼ`
(`g · (x, y) = (g x, g^{-T} y)`). -/
def coact : R4 →ₐ[ℚ] GL2 ℚ ⊗[ℚ] R4 :=
  aeval fun
    | .inl i => ∑ j, x i j ⊗ₜ xv j
    | .inr i => ∑ j, sv j i ⊗ₜ yv j

theorem coact_xv (i : Fin 2) : coact (xv i) = ∑ j, x i j ⊗ₜ xv j := by
  simp [coact]

theorem coact_yv (i : Fin 2) : coact (yv i) = ∑ j, sv j i ⊗ₜ yv j := by
  simp [coact]

lemma comul_det : Bialgebra.comulAlgHom ℚ (GL2 ℚ) (x 0 0 * x 1 1 - x 0 1 * x 1 0) =
    iL ℚ (x 0 0 * x 1 1 - x 0 1 * x 1 0) * iR ℚ (x 0 0 * x 1 1 - x 0 1 * x 1 0) := by
  simp only [map_sub, map_mul, comul_x, Fin.sum_univ_two, tmul_eq]
  ring

/-- `det⁻¹` is group-like. -/
lemma comul_dinv : Bialgebra.comulAlgHom ℚ (GL2 ℚ) dinv = iL ℚ dinv * iR ℚ dinv := by
  have h1 := congrArg (Bialgebra.comulAlgHom ℚ (GL2 ℚ)) (det_mul_dinv (k := ℚ))
  rw [map_mul, map_one, comul_det] at h1
  have hL := congrArg (iL ℚ) (det_mul_dinv (k := ℚ))
  have hR := congrArg (iR ℚ) (det_mul_dinv (k := ℚ))
  rw [map_mul, map_one] at hL hR
  linear_combination (iL ℚ dinv * iR ℚ dinv) * h1 -
    Bialgebra.comulAlgHom ℚ (GL2 ℚ) dinv * (iR ℚ (x 0 0 * x 1 1 - x 0 1 * x 1 0) *
      iR ℚ dinv * hL + hR)

lemma counit_dinv : Bialgebra.counitAlgHom ℚ (GL2 ℚ) dinv = 1 := by
  have h1 := congrArg (Bialgebra.counitAlgHom ℚ (GL2 ℚ)) (det_mul_dinv (k := ℚ))
  simp only [map_mul, map_sub, map_one, counit_x] at h1
  simpa using h1

/-- `Δ S(x_{ji}) = ∑ₗ S(x_{li}) ⊗ S(x_{jl})` (`S` is an anti-coalgebra map). -/
lemma comul_sv (i j : Fin 2) :
    Bialgebra.comulAlgHom ℚ (GL2 ℚ) (sv j i) = ∑ l, sv l i ⊗ₜ sv j l := by
  fin_cases i <;> fin_cases j <;>
    simp only [sv, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul, map_neg, comul_dinv, comul_x, Fin.sum_univ_two, tmul_eq] <;> ring

lemma counit_x' (i j : Fin 2) :
    Coalgebra.counit (R := ℚ) (x i j : GL2 ℚ) = if i = j then 1 else 0 :=
  counit_x i j

lemma counit_sv (i j : Fin 2) :
    Coalgebra.counit (R := ℚ) (sv j i) = if j = i then 1 else 0 := by
  have h : Coalgebra.counit (R := ℚ) (dinv : GL2 ℚ) = 1 := counit_dinv
  have hm : ∀ a b : GL2 ℚ, Coalgebra.counit (R := ℚ) (a * b) =
      Coalgebra.counit (R := ℚ) a * Coalgebra.counit (R := ℚ) b :=
    map_mul (Bialgebra.counitAlgHom ℚ (GL2 ℚ))
  fin_cases i <;> fin_cases j <;> simp [sv, hm, h, counit_x']

/-- `(Δ ⊗ id) ∘ ρ`, an algebra map. -/
def coassocLeft : R4 →ₐ[ℚ] (GL2 ℚ ⊗[ℚ] GL2 ℚ) ⊗[ℚ] R4 :=
  (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ (GL2 ℚ)) (AlgHom.id ℚ R4)).comp coact

/-- `assoc⁻¹ ∘ (id ⊗ ρ) ∘ ρ`, an algebra map. -/
def coassocRight : R4 →ₐ[ℚ] (GL2 ℚ ⊗[ℚ] GL2 ℚ) ⊗[ℚ] R4 :=
  (Algebra.TensorProduct.assoc ℚ ℚ ℚ (GL2 ℚ) (GL2 ℚ) R4).symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℚ (GL2 ℚ)) coact).comp coact)

lemma assocSymm_tmul (a b : GL2 ℚ) (c : R4) :
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ (GL2 ℚ) (GL2 ℚ) R4).symm.toAlgHom (a ⊗ₜ (b ⊗ₜ c)) =
      (a ⊗ₜ b) ⊗ₜ c :=
  Algebra.TensorProduct.assoc_symm_tmul ..

theorem coassocLeft_eq_right : coassocLeft = coassocRight := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with i | i
  · simp only [coassocLeft, coassocRight, AlgHom.comp_apply, coact_xv, map_add,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comul_x, Fin.sum_univ_two, add_tmul,
      tmul_add, assocSymm_tmul]
    abel
  · simp only [coassocLeft, coassocRight, AlgHom.comp_apply, coact_yv, map_add,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comul_sv, Fin.sum_univ_two, add_tmul,
      tmul_add, assocSymm_tmul]
    abel

/-- `(ε ⊗ id) ∘ ρ`, an algebra map. -/
def counitComp : R4 →ₐ[ℚ] R4 :=
  (Algebra.TensorProduct.lid ℚ R4).toAlgHom.comp
    ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ (GL2 ℚ)) (AlgHom.id ℚ R4)).comp coact)

theorem counitComp_eq_id : counitComp = AlgHom.id ℚ R4 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with i | i <;> fin_cases i <;>
    simp [counitComp, coact_xv, coact_yv, counit_x', counit_sv, Fin.sum_univ_two]

/-- The `GL₂`-variety `T*(std) = std ⊕ std^*`, `g · (x, y) = (g x, g^{-T} y)`. -/
def stdComodule : ComoduleAlgebra ℚ (GL2 ℚ) R4 where
  coaction := coact
  coassoc := by
    refine LinearMap.ext fun f => ?_
    exact congrArg (fun φ : R4 →ₐ[ℚ] (GL2 ℚ ⊗[ℚ] GL2 ℚ) ⊗[ℚ] R4 => φ f) coassocLeft_eq_right
  counit := by
    refine LinearMap.ext fun f => ?_
    exact congrArg (fun φ : R4 →ₐ[ℚ] R4 => φ f) counitComp_eq_id

section Moment

variable (ξ : tangentAtOne ℚ (GL2 ℚ))

lemma xi_mul (a b : GL2 ℚ) : (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (a * b) =
    Coalgebra.counit (R := ℚ) a * (ξ : GL2 ℚ →ₗ[ℚ] ℚ) b +
      Coalgebra.counit (R := ℚ) b * (ξ : GL2 ℚ →ₗ[ℚ] ℚ) a :=
  (mem_tangentAtOne ℚ (GL2 ℚ)).1 ξ.2 a b

lemma xi_one : (ξ : GL2 ℚ →ₗ[ℚ] ℚ) 1 = 0 := by
  have h := xi_mul ξ 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h
  linear_combination -h

lemma xi_dinv : (ξ : GL2 ℚ →ₗ[ℚ] ℚ) dinv =
    -((ξ : GL2 ℚ →ₗ[ℚ] ℚ) (x 0 0) + (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (x 1 1)) := by
  have h := xi_mul ξ (x 0 0 * x 1 1 - x 0 1 * x 1 0) dinv
  have hd : Coalgebra.counit (R := ℚ) (dinv : GL2 ℚ) = 1 := counit_dinv
  have hm : ∀ a b : GL2 ℚ, Coalgebra.counit (R := ℚ) (a * b) =
      Coalgebra.counit (R := ℚ) a * Coalgebra.counit (R := ℚ) b :=
    map_mul (Bialgebra.counitAlgHom ℚ (GL2 ℚ))
  have h1 := xi_mul ξ (x 0 0) (x 1 1)
  have h2 := xi_mul ξ (x 0 1) (x 1 0)
  rw [det_mul_dinv, xi_one] at h
  rw [map_sub (ξ : GL2 ℚ →ₗ[ℚ] ℚ), h1, h2] at h
  simp only [map_sub, hm, hd, counit_x'] at h
  simp at h
  linear_combination -h

/-- `ξ ∘ S = -ξ` on the coordinates. -/
lemma xi_sv (i j : Fin 2) : (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (sv j i) = -(ξ : GL2 ℚ →ₗ[ℚ] ℚ) (x j i) := by
  have hd : Coalgebra.counit (R := ℚ) (dinv : GL2 ℚ) = 1 := counit_dinv
  fin_cases i <;> fin_cases j <;>
    simp [sv, xi_mul, xi_dinv, hd, counit_x']

/-- `Φ_φ = (φ ⊗ id)` followed by `k ⊗ A ≅ A`. -/
abbrev contract (φ : GL2 ℚ →ₗ[ℚ] ℚ) : GL2 ℚ ⊗[ℚ] R4 →ₗ[ℚ] R4 :=
  (TensorProduct.lid ℚ R4).toLinearMap ∘ₗ φ.rTensor R4

/-- The product rule for contraction with an `ε`-derivation. -/
theorem contract_mul (Y Z : GL2 ℚ ⊗[ℚ] R4) :
    contract (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (Y * Z) =
      contract Coalgebra.counit Y * contract (ξ : GL2 ℚ →ₗ[ℚ] ℚ) Z +
      contract Coalgebra.counit Z * contract (ξ : GL2 ℚ →ₗ[ℚ] ℚ) Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y Y' hY hY' => simp only [add_mul, map_add, hY, hY']; ring
  | tmul h a =>
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add Z Z' hZ hZ' => simp only [mul_add, map_add, hZ, hZ']; ring
    | tmul h' a' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, contract, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        xi_mul, Algebra.smul_def, map_add, map_mul]
      ring

/-- The infinitesimal action `f ↦ (ξ ⊗ id) ρ f` of `ξ ∈ 𝔤𝔩₂` on `ℚ[x, y]`, a derivation. -/
def actionDerivation : Derivation ℚ R4 R4 :=
  Derivation.mk' (contract (ξ : GL2 ℚ →ₗ[ℚ] ℚ) ∘ₗ coact.toLinearMap) fun f g => by
    have hε : ∀ f, contract Coalgebra.counit (coact f) = f := fun f =>
      LinearMap.congr_fun stdComodule.counit f
    change contract (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (coact (f * g)) =
      f • contract (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (coact g) + g • contract (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (coact f)
    rw [map_mul, contract_mul, hε, hε, smul_eq_mul, smul_eq_mul]

theorem actionDerivation_xv (i : Fin 2) : actionDerivation ξ (xv i) =
    ∑ j, C ((ξ : GL2 ℚ →ₗ[ℚ] ℚ) (x i j)) * xv j := by
  simp [actionDerivation, coact_xv, Algebra.smul_def]

theorem actionDerivation_yv (i : Fin 2) : actionDerivation ξ (yv i) =
    -∑ j, C ((ξ : GL2 ℚ →ₗ[ℚ] ℚ) (x j i)) * yv j := by
  simp [actionDerivation, coact_yv, Algebra.smul_def, xi_sv]
  abel

end Moment

/-- The comoment map `μ* ξ = ∑ ξ(x_{ij}) yᵢ xⱼ` (moment map `μ(x, y) = x ⊗ y`). -/
def comoment : tangentAtOne ℚ (GL2 ℚ) →ₗ[ℚ] R4 where
  toFun ξ := ∑ a, ∑ b, C ((ξ : GL2 ℚ →ₗ[ℚ] ℚ) (x a b)) * (yv a * xv b)
  map_add' ξ η := by
    simp only [Submodule.coe_add, LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c ξ := by
    simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      RingHom.id_apply, Finset.mul_sum, smul_eq_C_mul, mul_assoc]

lemma convBracket_x (ξ η : GL2 ℚ →ₗ[ℚ] ℚ) (i j : Fin 2) :
    convBracket ℚ (GL2 ℚ) ξ η (x i j) =
      ∑ l, (ξ (x i l) * η (x l j) - η (x i l) * ξ (x l j)) := by
  have hc : Coalgebra.comul (R := ℚ) (x i j : GL2 ℚ) = ∑ l, x i l ⊗ₜ x l j := comul_x i j
  simp [convBracket, hc, Fin.sum_univ_two]

theorem hamiltonian_comoment (ξ : tangentAtOne ℚ (GL2 ℚ)) :
    darboux.hamiltonian (comoment ξ) = -actionDerivation ξ := by
  refine MvPolynomial.derivation_ext fun i => ?_
  rcases i with i | i <;> fin_cases i <;>
    simp [PoissonAlgebra.hamiltonian, comoment, darboux_apply, darbouxFun, Fin.sum_univ_two,
      pderiv_X, actionDerivation_xv, actionDerivation_yv] <;> ring

/-- The matrices `(S(x_{ij}))` and `(x_{ij})` are inverse to each other. -/
lemma sum_x_mul_sv (i j : Fin 2) : ∑ l, x i l * sv l j = if i = j then 1 else 0 := by
  have h := det_mul_dinv (k := ℚ)
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, sv] <;>
    first | linear_combination h | ring

/-- The matrices `(x_{ij})` and `(S(x_{ij}))` are inverse to each other. -/
lemma sum_sv_mul_x (i j : Fin 2) : ∑ l, sv i l * x l j = if i = j then 1 else 0 := by
  have h := det_mul_dinv (k := ℚ)
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, sv] <;>
    first | linear_combination h | ring

/-- The Hamiltonian `GL₂`-space `T*(std) = Spec ℚ[x₀, x₁, y₀, y₁]`: `g · (x, y) = (g x, g^{-T} y)`,
Darboux bracket `{xᵢ, yⱼ} = δᵢⱼ`, moment map `μ(x, y) = x ⊗ y`. -/
def stdHamiltonian : HamiltonianSpace ℚ (GL2 ℚ) R4 where
  toComoduleAlgebra := stdComodule
  poisson := darboux
  nondegenerate := darboux_nondegenerate
  symplectic := map_bracket_of_adjoin _ (adjoin_range_X (R := ℚ) (σ := Fin 2 ⊕ Fin 2)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    change coact _ = LinearMap.BilinMap.baseChange _ _ (coact _) (coact _)
    have hxx (a b : Fin 2) : darboux.bracket (xv a) (xv b) = 0 := darboux_X _ _
    have hyy (a b : Fin 2) : darboux.bracket (yv a) (yv b) = 0 := darboux_X _ _
    have hxy (a b : Fin 2) : darboux.bracket (xv a) (yv b) = if a = b then 1 else 0 := darboux_X _ _
    have hyx (a b : Fin 2) : darboux.bracket (yv a) (xv b) = if a = b then -1 else 0 :=
      darboux_X _ _
    have hite (a b : Fin 2) : (if a = b then (1 : GL2 ℚ) else 0) ⊗ₜ[ℚ] (1 : R4) =
        if a = b then 1 else 0 := by
      split_ifs
      · rfl
      · exact zero_tmul _ _
    rcases i with a | a <;> rcases j with b | b
    · change coact (darboux.bracket (xv a) (xv b)) = _
      rw [hxx, coact_xv, coact_xv]
      simp [hxx]
    · change coact (darboux.bracket (xv a) (yv b)) = _
      rw [hxy, coact_xv, coact_yv]
      simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinMap.baseChange_tmul, hxy]
      rw [apply_ite coact, map_one, map_zero, ← hite, ← sum_x_mul_sv, sum_tmul]
      simp
    · change coact (darboux.bracket (yv a) (xv b)) = _
      rw [hyx, coact_yv, coact_xv]
      simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinMap.baseChange_tmul, hyx]
      have e : (if a = b then (-1 : R4) else 0) = -if b = a then 1 else 0 := by
        rcases eq_or_ne a b with rfl | hab
        · simp
        · simp [hab, hab.symm]
      rw [e, map_neg, apply_ite coact, map_one, map_zero, ← hite, ← sum_x_mul_sv, sum_tmul]
      simp [tmul_neg, mul_comm, add_comm]
    · change coact (darboux.bracket (yv a) (yv b)) = _
      rw [hyy, coact_yv, coact_yv]
      simp [hyy])
  comoment := comoment
  isMoment ξ f := congrArg (fun D : Derivation ℚ R4 R4 => D f) (hamiltonian_comoment ξ)
  equivariant ξ η ζ h := by
    have e := congrArg (fun D : Derivation ℚ R4 R4 => D (comoment η)) (hamiltonian_comoment ξ)
    change darboux.bracket (comoment ξ) (comoment η) = _ at e
    rw [e]
    simp [comoment, h, convBracket_x, Fin.sum_univ_two, actionDerivation_xv,
      actionDerivation_yv]
    ring
  equivariant_point R _ _ g ξ t h := by
    have ht (t : R ⊗[ℚ] tangentAtOne ℚ (GL2 ℚ)) : comoment.lTensor R t =
        ∑ a, ∑ b, tangentAtOneForm ℚ (GL2 ℚ) R t (x a b) ⊗ₜ (yv a * xv b) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu =>
        simp only [map_add, ht, hu, LinearMap.add_apply, add_tmul, Finset.sum_add_distrib]
      | tmul r η =>
        simp [comoment, tangentAtOneForm, ← smul_eq_C_mul, tmul_add, smul_tmul']
    have hx (a b : Fin 2) : ∑ l, algebraMap ℚ R (ξ.1 (x a l)) * g (x l b) =
        ∑ l, g (x a l) * tangentAtOneForm ℚ (GL2 ℚ) R t (x l b) := by
      have h1 := congrArg (fun φ => φ.ofConv (x a b)) h
      have hc : Coalgebra.comul (R := ℚ) (x a b : GL2 ℚ) = ∑ l, x a l ⊗ₜ x l b := comul_x a b
      simpa [LinearMap.convMul_apply, hc] using h1
    have hs (a b : Fin 2) : tangentAtOneForm ℚ (GL2 ℚ) R t (x a b) =
        ∑ i, g (sv a i) * ∑ j, algebraMap ℚ R (ξ.1 (x i j)) * g (x j b) := by
      have hg (l : Fin 2) : ∑ i, g (sv a i) * g (x i l) = if a = l then 1 else 0 := by
        have := congrArg g (sum_sv_mul_x a l)
        rwa [map_sum, apply_ite g, map_one, map_zero, Finset.sum_congr rfl fun i _ => map_mul g _ _]
          at this
      simp only [hx, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, hg]
      simp
    change g.toLinearMap.rTensor _ (coact (comoment ξ)) = _
    rw [ht]
    simp only [hs]
    simp [comoment, coact_xv, coact_yv, ← smul_eq_C_mul, Fin.sum_univ_two, add_tmul, mul_add,
      add_mul, Algebra.algebraMap_eq_smul_one, smul_tmul']
    abel

/-- The point `m = (x, y) = ((0, 1), (1, 0))` of `T*(std)`, with `μ(m) = e₁ ⊗ e₀`. -/
def pinnedPoint : R4 →ₐ[ℚ] ℚ :=
  aeval fun
    | .inl i => ![0, 1] i
    | .inr i => ![1, 0] i

theorem pinnedPoint_comoment (ξ : tangentAtOne ℚ (GL2 ℚ)) :
    pinnedPoint (comoment ξ) = (ξ : GL2 ℚ →ₗ[ℚ] ℚ) (x 0 1) := by
  simp [pinnedPoint, comoment, Fin.sum_univ_two]

/-- The coefficients of `p(c X)`. -/
lemma coeff_aeval_C_mul_X {K : Type*} [CommRing K] [Algebra ℚ K] (c : K) (p : Polynomial ℚ)
    (n : ℕ) : (Polynomial.aeval (Polynomial.C c * Polynomial.X) p).coeff n =
      algebraMap ℚ K (p.coeff n) * c ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      Polynomial.algebraMap_apply, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]

/-- A root homomorphism `u` of `GL₂` for the negative root `-α` has `u(x₀₁)` without linear
term: `t u(s) t⁻¹ = u(α(t)⁻¹ s)` forces `(t₀/t₁) u(s)₀₁ = u((t₁/t₀) s)₀₁`. -/
lemma coeff_one_rootHom_neg (u : GL2 ℚ →ₐ[ℚ] Polynomial ℚ)
    (hu : IsRootHom (torusGL2 ℚ : GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ XG) (-αGL) u) :
    (u (x 0 1)).coeff 1 = 0 := by
  obtain ⟨-, -, h⟩ := hu
  set t := torusPoint (torusGL2 ℚ : GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ XG)
    (universalTorusPoint ℚ XG)
  have h' : t * rootPoint u Polynomial.X =
      rootPoint u (universalTorusPoint ℚ XG (Multiplicative.ofAdd (-αGL)) * Polynomial.X) * t := by
    rw [← h, inv_mul_cancel_right]
  have e := congrArg (fun g => g.val.ofConv (x 0 1)) h'
  simp only [mul_val, Fin.sum_univ_two, t, torusPoint_val, rootPoint_val, torusAlgHom_x] at e
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero,
    zero_mul, add_zero, zero_add, AddMonoidAlgebra.lift_single, one_smul] at e
  have e1 := congrArg (fun q : Polynomial (AddMonoidAlgebra ℚ XG) => q.coeff 1) e
  have hX : (Polynomial.aeval (Polynomial.X : Polynomial (AddMonoidAlgebra ℚ XG)) (u (x 0 1))) =
      Polynomial.aeval (Polynomial.C 1 * Polynomial.X) (u (x 0 1)) := by
    rw [map_one, one_mul]
  simp only [universalTorusPoint, MonoidHom.coe_comp, Function.comp_apply,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, AddMonoidAlgebra.of_apply,
    hX, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    coeff_aeval_C_mul_X, one_pow, mul_one] at e1
  have e2 := congrArg (fun f : AddMonoidAlgebra ℚ XG => f.coeff e₁) e1
  have hne : (LinearMap.snd ℤ ℤ ℤ - LinearMap.fst ℤ ℤ ℤ + e₂ : XG) ≠ e₁ := fun hh => by
    have := LinearMap.congr_fun hh (1, 0)
    simp at this
  simp [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.single_mul_single] at e2
  rwa [Finsupp.single_eq_of_ne hne.symm] at e2

/-- `μ(m)` is the canonical nilpotent of the standard pinning of `GL₂`. -/
theorem isPrincipalNilpotent_pinnedPoint :
    (gl2Pinning (k := ℚ)).IsPrincipalNilpotent (pinnedPoint.toLinearMap ∘ₗ comoment) := by
  refine ⟨fun ξ η hξ => ?_, fun i u hu hi ξ hξ => ?_, fun i ξ hξ => ?_⟩
  · change pinnedPoint (comoment ξ) = 0
    rw [pinnedPoint_comoment, hξ]
    change η (torusAlgHom ℚ (x 0 1)) = 0
    rw [torusAlgHom_x]
    simp
  · change pinnedPoint (comoment ξ) = 0
    rw [pinnedPoint_comoment, hξ]
    have hi' : i = false := by
      cases i
      · rfl
      · exact absurd (Finset.mem_singleton_self true) hi
    subst hi'
    exact coeff_one_rootHom_neg u hu
  · change pinnedPoint (comoment ξ) = 1
    rw [pinnedPoint_comoment, hξ]
    obtain ⟨i, hi⟩ := i
    have hi' : i = true := Finset.mem_singleton.1 hi
    subst hi'
    change (rootHomGL2 ℚ true (x 0 1)).coeff 1 = 1
    rw [rootHomGL2_true_x]
    simp

/-- The pinned Hamiltonian `GL₂`-space `(T*(std), m)`: `GL₂` over `ℚ` with its standard pinning
acting on `T*(std) = Spec ℚ[x₀, x₁, y₀, y₁]` by `g · (x, y) = (g x, g^{-T} y)`, Darboux bracket,
moment map `μ(x, y) = x ⊗ y`, and the point `m = ((0, 1), (1, 0))` with `μ(m) = f` the canonical
nilpotent (`f(ξ) = ξ(x₀₁)`). See more: ben-zvi-sakellaridis-venkatesh-relative, §4.8, p. 105.
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
def stdPinnedSpace : PinnedHamiltonianSpace (gl2Split (k := ℚ)) gl2Pinning R4 where
  toHamiltonianSpace := stdHamiltonian
  point := pinnedPoint
  isPrincipalNilpotent := isPrincipalNilpotent_pinnedPoint

end ComplementaryLemmas.StandardGL2

end
