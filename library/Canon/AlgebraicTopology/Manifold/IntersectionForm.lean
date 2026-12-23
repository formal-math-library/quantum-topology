import Canon.Topology.VectorBundle.StringStructure
import Canon.NumberTheory.ModularForms.LatticeTheta
import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.AlgebraicTopology.SingularHomology.Chains
import Mathlib.Algebra.Module.Torsion.Basic


open CategoryTheory Opposite SimplexCategory
open scoped Manifold ContDiff

universe u

namespace AlgebraicTopology

variable (X : TopCat.{u})

section Cochains

open Simplicial

noncomputable def cupProduct (R : Type*) [CommRing R] (p q : ℕ) :
    X.SimplexCochain R p →ₗ[R] X.SimplexCochain R q →ₗ[R] X.SimplexCochain R (p + q) :=
  LinearMap.mk₂ R (fun φ ψ σ =>
      φ ((TopCat.toSSet.obj X).map (subinterval 0 p (by omega)).op σ) *
        ψ ((TopCat.toSSet.obj X).map (subinterval p q le_rfl).op σ))
    (fun _ _ _ => by ext; simp only [Pi.add_apply, add_mul])
    (fun _ _ _ => by ext; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun _ _ _ => by ext; simp only [Pi.add_apply, mul_add])
    (fun _ _ _ => by ext; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm])

noncomputable def kroneckerPairing (F : Type*) [AddCommGroup F] (n : ℕ) (c : X.SingularChain n) :
    X.SimplexCochain F n →+ F where
  toFun γ := Finsupp.linearCombination ℤ γ c
  map_zero' := by
    simp only [Finsupp.linearCombination_apply, Pi.zero_apply, smul_zero, Finsupp.sum,
      Finset.sum_const_zero]
  map_add' γ γ' := by
    simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]


variable {X}

private theorem kroneckerPairing_coboundary {F : Type*} [AddCommGroup F] (n : ℕ)
    (c : X.SingularChain (n + 1)) (γ : X.SimplexCochain F n) :
    kroneckerPairing X F (n + 1) c (X.singularCoboundary F n γ) =
      kroneckerPairing X F n (X.singularBoundary n c) γ := by
  have h : Finsupp.linearCombination ℤ (X.singularCoboundary F n γ) =
      Finsupp.linearCombination ℤ γ ∘ₗ X.singularBoundary n :=
    Finsupp.lhom_ext fun σ r => by
      simp only [TopCat.singularBoundary, TopCat.singularCoboundary, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.linearCombination_single, map_sum, map_zsmul, one_smul, Finset.smul_sum,
        smul_comm r]
  exact LinearMap.congr_fun h c

private theorem subinterval_apply {n j l : ℕ} (h : j + l ≤ n) (i : Fin (l + 1)) :
    (subinterval j l h).toOrderHom i = ⟨i + j, by rw [len_mk]; omega⟩ := rfl

private theorem δ_apply {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (δ i).toOrderHom k = i.succAbove k := rfl

private noncomputable def edgeVal {R : Type*} [Zero R] (α : X.SimplexCochain R 1)
    (σ : (TopCat.toSSet.obj X) _⦋4⦌) (i j : Fin 5) : R :=
  if h : i ≤ j then α ((TopCat.toSSet.obj X).map (mkOfLe i j h).op σ) else 0

private noncomputable def triVal {R : Type*} [Zero R] (ψ : X.SimplexCochain R 2)
    (σ : (TopCat.toSSet.obj X) _⦋4⦌) (i j k : Fin 5) : R :=
  if h : i ≤ j ∧ j ≤ k then ψ ((TopCat.toSSet.obj X).map (mkOfLeComp i j k h.1 h.2).op σ)
  else 0

private theorem edgeVal_eq {R : Type*} [Zero R] (α : X.SimplexCochain R 1)
    (σ : (TopCat.toSSet.obj X) _⦋4⦌) (f : ⦋1⦌ ⟶ ⦋4⦌) :
    α ((TopCat.toSSet.obj X).map f.op σ) = edgeVal α σ (f.toOrderHom 0) (f.toOrderHom 1) := by
  have h : f.toOrderHom 0 ≤ f.toOrderHom 1 := f.toOrderHom.monotone (by decide)
  have e : f = mkOfLe _ _ h := by ext i; fin_cases i <;> rfl
  simp only [edgeVal, dif_pos h, ← e]

private theorem triVal_eq {R : Type*} [Zero R] (ψ : X.SimplexCochain R 2)
    (σ : (TopCat.toSSet.obj X) _⦋4⦌) (f : ⦋2⦌ ⟶ ⦋4⦌) :
    ψ ((TopCat.toSSet.obj X).map f.op σ) =
      triVal ψ σ (f.toOrderHom 0) (f.toOrderHom 1) (f.toOrderHom 2) := by
  have h : f.toOrderHom 0 ≤ f.toOrderHom 1 ∧ f.toOrderHom 1 ≤ f.toOrderHom 2 :=
    ⟨f.toOrderHom.monotone (by decide), f.toOrderHom.monotone (by decide)⟩
  have e : f = mkOfLeComp _ _ _ h.1 h.2 := by ext i; fin_cases i <;> rfl
  simp only [triVal, dif_pos h, ← e]

private theorem cupProduct_coboundary_left {R : Type*} [CommRing R] (α : X.SimplexCochain R 1)
    (ψ : X.SimplexCochain R 2) (σ : (TopCat.toSSet.obj X) _⦋4⦌) :
    cupProduct X R 2 2 (X.singularCoboundary R 1 α) ψ σ =
      X.singularCoboundary R 3 (cupProduct X R 1 2 α ψ) σ +
        cupProduct X R 1 3 α (X.singularCoboundary R 2 ψ) σ := by
  simp only [cupProduct, TopCat.singularCoboundary, LinearMap.mk₂_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, Fin.sum_univ_succ,
    Fin.sum_univ_zero, edgeVal_eq α σ, triVal_eq ψ σ, comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, δ_apply, subinterval_apply]
  simp only [Int.reduceNeg, Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, Fin.succAbove, Fin.castSucc_zero, lt_self_iff_false, ↓reduceIte,
    Fin.succ_zero_eq_one, Nat.one_mod, add_zero, Fin.mk_one, Fin.castSucc_one, not_lt_zero,
    Fin.succ_one_eq_two, Nat.mod_succ, Fin.reduceFinMk, one_smul, pow_one, Fin.lt_def,
    Order.lt_one_iff, Fin.zero_eta, neg_smul, even_two, Even.neg_pow, one_pow, Order.lt_two_iff,
    zero_le, Std.le_refl, zero_add, Fin.reduceCastSucc, Fin.reduceSucc, Nat.reduceMod,
    Nat.not_ofNat_le_one, Int.reducePow, Nat.ofNat_pos, Nat.one_lt_ofNat,
    Nat.lt_add_one, Nat.reduceLT, OfNat.ofNat_ne_zero]
  ring

private theorem cupProduct_coboundary_right {R : Type*} [CommRing R] (φ : X.SimplexCochain R 2)
    (β : X.SimplexCochain R 1) (σ : (TopCat.toSSet.obj X) _⦋4⦌) :
    cupProduct X R 2 2 φ (X.singularCoboundary R 1 β) σ =
      X.singularCoboundary R 3 (cupProduct X R 2 1 φ β) σ -
        cupProduct X R 3 1 (X.singularCoboundary R 2 φ) β σ := by
  simp only [cupProduct, TopCat.singularCoboundary, LinearMap.mk₂_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, Fin.sum_univ_succ,
    Fin.sum_univ_zero, edgeVal_eq β σ, triVal_eq φ σ, comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, δ_apply, subinterval_apply]
  simp only [Int.reduceNeg, Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, Fin.succAbove, Fin.castSucc_zero, lt_self_iff_false, ↓reduceIte,
    Fin.succ_zero_eq_one, Nat.one_mod, add_zero, Fin.mk_one, Fin.castSucc_one, not_lt_zero,
    Fin.succ_one_eq_two, Nat.mod_succ, Fin.reduceFinMk, one_smul, pow_one, Fin.lt_def,
    Order.lt_one_iff, Fin.zero_eta, neg_smul, even_two, Even.neg_pow, one_pow, Order.lt_two_iff,
    zero_le, Std.le_refl, zero_add, Fin.reduceCastSucc, Fin.reduceSucc, Nat.reduceMod,
    Nat.not_ofNat_le_one, Int.reducePow, Nat.ofNat_pos, Nat.one_lt_ofNat,
    Nat.lt_add_one, Nat.reduceLT, OfNat.ofNat_ne_zero]
  ring

private noncomputable def cupPairing (z : X.SingularChain 4) :
    X.singularCocycles ℤ 2 →+ X.singularCocycles ℤ 2 →+ ℤ :=
  AddMonoidHom.mk' (fun φ => AddMonoidHom.mk'
      (fun ψ => kroneckerPairing X ℤ 4 z (cupProduct X ℤ 2 2 φ ψ))
      fun ψ ψ' => by simp only [AddSubgroup.coe_add, map_add])
    fun φ φ' => by
      ext ψ
      simp only [AddMonoidHom.mk'_apply, AddSubgroup.coe_add, map_add, LinearMap.add_apply,
        AddMonoidHom.add_apply]

private theorem cupPairing_eq_zero (z : X.SingularChain 4) (hz : X.singularBoundary 3 z = 0)
    (φ ψ : X.singularCocycles ℤ 2)
    (h : (φ : X.SimplexCochain ℤ 2) ∈ X.singularCoboundaries ℤ 2 ∨
      (ψ : X.SimplexCochain ℤ 2) ∈ X.singularCoboundaries ℤ 2) :
    cupPairing z φ ψ = 0 := by
  have hφ : X.singularCoboundary ℤ 2 φ = 0 := φ.2
  have hψ : X.singularCoboundary ℤ 2 ψ = 0 := ψ.2
  simp only [cupPairing, AddMonoidHom.mk'_apply]
  rcases h with h | h
  · obtain ⟨α, hα⟩ : ∃ α, X.singularCoboundary ℤ 1 α = φ := h
    have e : cupProduct X ℤ 2 2 φ ψ =
        X.singularCoboundary ℤ 3 (cupProduct X ℤ 1 2 α ψ) := by
      funext σ
      rw [← hα, cupProduct_coboundary_left]
      simp only [hψ, map_zero, Pi.zero_apply, add_zero]
    rw [e, kroneckerPairing_coboundary, hz]
    simp only [kroneckerPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero]
  · obtain ⟨β, hβ⟩ : ∃ β, X.singularCoboundary ℤ 1 β = ψ := h
    have e : cupProduct X ℤ 2 2 φ ψ =
        X.singularCoboundary ℤ 3 (cupProduct X ℤ 2 1 φ β) := by
      funext σ
      rw [← hβ, cupProduct_coboundary_right]
      simp only [hφ, map_zero, LinearMap.zero_apply, Pi.zero_apply, sub_zero]
    rw [e, kroneckerPairing_coboundary, hz]
    simp only [kroneckerPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero]

variable (X)

noncomputable def intersectionForm (z : (X.singularBoundary 3).ker) :
    LinearMap.BilinForm ℤ (X.singularCohomology ℤ 2) :=
  let B := (X.singularCoboundaries ℤ 2).addSubgroupOf (X.singularCocycles ℤ 2)
  let F₁ : X.singularCohomology ℤ 2 →+ X.singularCocycles ℤ 2 →+ ℤ :=
    QuotientAddGroup.lift B (cupPairing (z : X.SingularChain 4)) fun φ hφ => by
      ext ψ
      exact cupPairing_eq_zero _ z.2 φ ψ (.inl (AddSubgroup.mem_addSubgroupOf.mp hφ))
  let F₂ : X.singularCocycles ℤ 2 →+ X.singularCohomology ℤ 2 →+ ℤ := F₁.flip
  let F : X.singularCohomology ℤ 2 →+ X.singularCohomology ℤ 2 →+ ℤ :=
    (QuotientAddGroup.lift B F₂ fun ψ hψ => by
      ext φ
      exact cupPairing_eq_zero _ z.2 φ ψ (.inr (AddSubgroup.mem_addSubgroupOf.mp hψ))).flip
  ((addMonoidHomLequivInt ℤ).toAddMonoidHom.comp F).toIntLinearMap

end Cochains

def IsRelativeCycle (A : Set X) : {n : ℕ} → X.SingularChain n → Prop
  | 0, _ => True
  | k + 1, c => ∀ σ ∈ (X.singularBoundary k c).support,
      Set.range (X.toSSetObjEquiv (op (SimplexCategory.mk k)) σ) ⊆ A

def IsFundamentalCycle (n : ℕ) (z : X.SingularChain n) : Prop :=
  IsRelativeCycle X ∅ z ∧ ∀ (x : X) (c : X.SingularChain n), IsRelativeCycle X {x}ᶜ c →
    ∃ (k : ℤ) (d : X.SingularChain (n + 1)),
      ∀ σ ∈ (c - k • z - X.singularBoundary n d).support,
      Set.range (X.toSSetObjEquiv (op (SimplexCategory.mk n)) σ) ⊆ {x}ᶜ

noncomputable def intersectionFormOfFundamentalCycle (z : (X.singularBoundary 3).ker)
    (_hz : IsFundamentalCycle X 4 (z : X.SingularChain 4)) :
    LinearMap.BilinForm ℤ (X.singularCohomology ℤ 2) :=
  intersectionForm X z

end AlgebraicTopology

open AlgebraicTopology
