/-
The pentagon and hexagon equations as commuting diagrams of linear maps between splitting spaces.
-/
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Canon.Lemmas.Anyon.Invariants

/-!
# The pentagon and hexagon equations as commuting diagrams

For fusion rules without multiplicities the library writes the associativity maps and the exchanges
as numbers, the F-symbols and the R-symbols.  Here these numbers are read as the matrix entries of
linear maps between the splitting spaces, which are one-dimensional or zero, and the equations
between the numbers are shown to say that the diagrams of these maps commute.  A map between
finite direct sums, over the inner labels of a tree, is given by its components.

## Main results

* `Checks.Anyon.pentagon_iff_diagram`: the pentagon diagram.
* `Checks.Anyon.hexagon_iff_diagram`: the two hexagon diagrams.
* `Checks.Anyon.quantumDim_eq_inner`: the quantum dimension as a matrix element.
* `Checks.Anyon.topologicalSpin_eq_trace`: the topological spin as a sum of traces.
-/

open Anyon

open scoped TensorProduct

noncomputable section

namespace Checks.Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ} {V : M → M → M → Type*}
  [∀ a b c, NormedAddCommGroup (V a b c)] [∀ a b c, InnerProductSpace ℂ (V a b c)]

/-- The vectors `v` are bases of the splitting spaces `V` for the fusion rules `N`: the space
`V a b c` of splittings of `c` into `a` and `b` is the line of the unit vector `v a b c` when `c`
occurs in `a × b`, and zero otherwise. -/
def IsSplittingBasis (N : M → M → M → Prop) (v : ∀ a b c, V a b c) : Prop :=
  ∀ a b c, Submodule.span ℂ {v a b c} = ⊤ ∧ (N a b c → ‖v a b c‖ = 1) ∧ (¬ N a b c → v a b c = 0)

/-- The maps `Φ a b c u e f` are the components of the associativity maps with matrix entries the
F-symbols: `Φ a b c u e f` goes from the summand of the inner label `e` of the trees `(a b) c` with
total charge `u` to the summand of the inner label `f` of the trees `a (b c)`. -/
def IsAssociativity (N : M → M → M → Prop) (F : M → M → M → M → M → M → ℂ) (v : ∀ a b c, V a b c)
    (Φ : ∀ a b c u e f, V a b e ⊗[ℂ] V e c u →ₗ[ℂ] V a f u ⊗[ℂ] V b c f) : Prop :=
  ∀ a b c u e f, N a b e → N e c u → N a f u → N b c f →
    Φ a b c u e f (v a b e ⊗ₜ v e c u) = F a b c u e f • (v a f u ⊗ₜ v b c f)

variable {v : ∀ a b c, V a b c}
  {Φ : ∀ a b c u e f, V a b e ⊗[ℂ] V e c u →ₗ[ℂ] V a f u ⊗[ℂ] V b c f}

/-- The line of the complex numbers if `p` holds, and zero otherwise. -/
def line (p : Prop) [Decidable p] : Submodule ℂ ℂ :=
  if p then ⊤ else ⊥

omit [Fintype M] in
/-- Splitting spaces and associativity maps with given numbers as matrix entries exist. -/
theorem exists_isAssociativity (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) :
    ∃ (v : ∀ a b c, line (N a b c))
      (Φ : ∀ a b c u e f, line (N a b e) ⊗[ℂ] line (N e c u) →ₗ[ℂ]
        line (N a f u) ⊗[ℂ] line (N b c f)), IsSplittingBasis N v ∧ IsAssociativity N F v Φ := by
  let v : ∀ a b c, line (N a b c) := fun a b c =>
    ⟨if N a b c then 1 else 0, by unfold line; split_ifs <;> simp⟩
  refine ⟨v, fun a b c u e f => (LinearMap.toSpanSingleton ℂ _
    (F a b c u e f • (v a f u ⊗ₜ v b c f))) ∘ₗ (LinearMap.mul' ℂ ℂ) ∘ₗ
      TensorProduct.map (line (N a b e)).subtype (line (N e c u)).subtype, fun a b c => ?_,
    fun a b c u e f h1 h2 _ _ => ?_⟩
  · refine ⟨eq_top_iff.2 fun x _ => Submodule.mem_span_singleton.2 ⟨x, Subtype.ext ?_⟩,
      fun h => by simp [v, h], fun h => Subtype.ext (by simp [v, h])⟩
    by_cases h : N a b c
    · simp [v, h]
    · have h0 : line (N a b c) = ⊥ := if_neg h
      have hx : (x : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := h0 ▸ x.2
      simp [(Submodule.mem_bot ℂ).1 hx]
  · simp [v, h1, h2]

/-- A linear map on a product of two lines is determined by its value at the basis vector. -/
theorem ext_of_span {A B W : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup W] [Module ℂ W] {a : A} {b : B} (ha : Submodule.span ℂ {a} = ⊤)
    (hb : Submodule.span ℂ {b} = ⊤) {f g : A ⊗[ℂ] B →ₗ[ℂ] W} (h : f (a ⊗ₜ b) = g (a ⊗ₜ b)) :
    f = g := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top : x ∈ _)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (hb ▸ Submodule.mem_top : y ∈ _)
  rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, h]

/-- A product of two lines is the line of the product of the basis vectors. -/
theorem span_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {a : A} {b : B} (ha : Submodule.span ℂ {a} = ⊤) (hb : Submodule.span ℂ {b} = ⊤) :
    Submodule.span ℂ {a ⊗ₜ[ℂ] b} = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul x y =>
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (hb ▸ Submodule.mem_top : y ∈ _)
    rw [TensorProduct.smul_tmul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

section Associativity

variable (hv : IsSplittingBasis N v) (hΦ : IsAssociativity N F v Φ)

omit [Fintype M] in
include hv hΦ in
/-- The value of an associativity map at the basis vector of a tree, allowed or not. -/
theorem associativity_apply (a b c u e f : M) :
    Φ a b c u e f (v a b e ⊗ₜ v e c u) =
      (if (N a b e ∧ N e c u) ∧ N a f u ∧ N b c f then F a b c u e f else 0) •
        (v a f u ⊗ₜ v b c f) := by
  split_ifs with h
  · exact hΦ a b c u e f h.1.1 h.1.2 h.2.1 h.2.2
  · rw [zero_smul]
    by_cases h1 : N a b e ∧ N e c u
    · have h0 : v a f u ⊗ₜ[ℂ] v b c f = 0 := by
        by_cases h2 : N a f u
        · rw [(hv b c f).2.2 fun h3 => h ⟨h1, h2, h3⟩, TensorProduct.tmul_zero]
        · rw [(hv a f u).2.2 h2, TensorProduct.zero_tmul]
      have hid : (LinearMap.id : V a f u ⊗[ℂ] V b c f →ₗ[ℂ] _) = 0 :=
        ext_of_span (hv a f u).1 (hv b c f).1 (by simp [h0])
      exact LinearMap.congr_fun hid _
    · have h0 : v a b e ⊗ₜ[ℂ] v e c u = 0 := by
        by_cases h2 : N a b e
        · rw [(hv e c u).2.2 fun h3 => h1 ⟨h2, h3⟩, TensorProduct.tmul_zero]
        · rw [(hv a b e).2.2 h2, TensorProduct.zero_tmul]
      rw [h0, map_zero]

end Associativity

/-! ### The pentagon -/

variable (Φ) in
/-- The upper path of the pentagon diagram: the component, from the inner labels `p q` to the inner
labels `s t`, of the two associativity maps through the trees `(x y) (z w)`. -/
def pentagonUpper (x y z w u p q s t : M) :
    V x y p ⊗[ℂ] (V p z q ⊗[ℂ] V q w u) →ₗ[ℂ] (V x s u ⊗[ℂ] V y t s) ⊗[ℂ] V z w t :=
  (Φ x y t u p s).rTensor (V z w t) ∘ₗ
    (TensorProduct.assoc ℂ (V x y p) (V p t u) (V z w t)).symm.toLinearMap ∘ₗ
      (Φ p z w u q t).lTensor (V x y p)

variable (Φ) in
/-- The lower path of the pentagon diagram: the component, from the inner labels `p q` to the inner
labels `s t` and through the label `r` of `y z`, of the three associativity maps through the trees
`(x (y z)) w` and `x ((y z) w)`. -/
def pentagonLower (x y z w u p q r s t : M) :
    V x y p ⊗[ℂ] (V p z q ⊗[ℂ] V q w u) →ₗ[ℂ] (V x s u ⊗[ℂ] V y t s) ⊗[ℂ] V z w t :=
  (TensorProduct.assoc ℂ (V x s u) (V y t s) (V z w t)).symm.toLinearMap ∘ₗ
    (Φ y z w s r t).lTensor (V x s u) ∘ₗ
      (TensorProduct.assoc ℂ (V x s u) (V y z r) (V r w s)).toLinearMap ∘ₗ
        (TensorProduct.rightComm ℂ (V x s u) (V r w s) (V y z r)).toLinearMap ∘ₗ
          (Φ x r w u q s).rTensor (V y z r) ∘ₗ
            (TensorProduct.rightComm ℂ (V x r q) (V y z r) (V q w u)).toLinearMap ∘ₗ
              (Φ x y z q p r).rTensor (V q w u) ∘ₗ
                (TensorProduct.assoc ℂ (V x y p) (V p z q) (V q w u)).symm.toLinearMap

/-- **The pentagon equation says that the pentagon diagram commutes.** -/
theorem pentagon_iff_diagram (hv : IsSplittingBasis N v) (hΦ : IsAssociativity N F v Φ) :
    Pentagon N F ↔ ∀ x y z w u p q s t : M,
      pentagonUpper Φ x y z w u p q s t = ∑ r, pentagonLower Φ x y z w u p q r s t := by
  have hΦ' := associativity_apply hv hΦ
  have key : ∀ x y z w u p q s t : M,
      pentagonUpper Φ x y z w u p q s t = ∑ r, pentagonLower Φ x y z w u p q r s t ↔
        (N x y p → N p z q → N q w u → N x s u → N y t s → N z w t →
          (if N p t u then F x y t u p s * F p z w u q t else 0) =
            ∑ r : M, if N y z r ∧ N x r q ∧ N r w s then
              F y z w s r t * F x r w u q s * F x y z q p r else 0) := by
    intro x y z w u p q s t
    have hU : pentagonUpper Φ x y z w u p q s t (v x y p ⊗ₜ (v p z q ⊗ₜ v q w u)) =
        ((if (N p z q ∧ N q w u) ∧ N p t u ∧ N z w t then F p z w u q t else 0) *
          if (N x y p ∧ N p t u) ∧ N x s u ∧ N y t s then F x y t u p s else 0) •
            ((v x s u ⊗ₜ v y t s) ⊗ₜ v z w t) := by
      simp only [pentagonUpper, LinearMap.comp_apply, LinearMap.lTensor_tmul, hΦ',
        TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul', smul_smul]
    have hL : ∀ r, pentagonLower Φ x y z w u p q r s t (v x y p ⊗ₜ (v p z q ⊗ₜ v q w u)) =
        ((if (N x y p ∧ N p z q) ∧ N x r q ∧ N y z r then F x y z q p r else 0) *
          (if (N x r q ∧ N q w u) ∧ N x s u ∧ N r w s then F x r w u q s else 0) *
            if (N y z r ∧ N r w s) ∧ N y t s ∧ N z w t then F y z w s r t else 0) •
              ((v x s u ⊗ₜ v y t s) ⊗ₜ v z w t) := fun r => by
      simp only [pentagonLower, LinearMap.comp_apply, LinearMap.lTensor_tmul, hΦ',
        TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
        TensorProduct.assoc_tmul, TensorProduct.rightComm_tmul,
        LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul', smul_smul]
    have hext : pentagonUpper Φ x y z w u p q s t = ∑ r, pentagonLower Φ x y z w u p q r s t ↔
        pentagonUpper Φ x y z w u p q s t (v x y p ⊗ₜ (v p z q ⊗ₜ v q w u)) =
          (∑ r, pentagonLower Φ x y z w u p q r s t) (v x y p ⊗ₜ (v p z q ⊗ₜ v q w u)) :=
      ⟨fun h => by rw [h], ext_of_span (hv x y p).1 (span_tmul (hv p z q).1 (hv q w u).1)⟩
    rw [hext, LinearMap.sum_apply, hU]
    simp only [hL]
    rw [← Finset.sum_smul]
    by_cases hT : N x s u ∧ N y t s ∧ N z w t
    · have hn : ‖(v x s u ⊗ₜ[ℂ] v y t s) ⊗ₜ[ℂ] v z w t‖ = 1 := by
        rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, (hv x s u).2.1 hT.1,
          (hv y t s).2.1 hT.2.1, (hv z w t).2.1 hT.2.2, one_mul, one_mul]
      have hT0 : (v x s u ⊗ₜ[ℂ] v y t s) ⊗ₜ[ℂ] v z w t ≠ 0 :=
        norm_ne_zero_iff.1 (hn ▸ one_ne_zero)
      rw [(smul_left_injective ℂ hT0).eq_iff]
      by_cases hS : N x y p ∧ N p z q ∧ N q w u
      · simp only [hT, hS, true_and, and_true, forall_const]
        refine Eq.congr ?_ (Finset.sum_congr rfl fun r _ => ?_)
        · split_ifs <;> ring
        · by_cases h1 : N y z r <;> by_cases h2 : N x r q <;> by_cases h3 : N r w s <;>
            simp [h1, h2, h3, mul_left_comm, mul_comm]
      · refine iff_of_true ?_ fun a b c => absurd ⟨a, b, c⟩ hS
        by_cases h1 : N x y p <;> by_cases h2 : N p z q <;> by_cases h3 : N q w u <;>
          simp_all
    · refine iff_of_true ?_ fun _ _ _ a b c => absurd ⟨a, b, c⟩ hT
      by_cases h1 : N x s u <;> by_cases h2 : N y t s <;> by_cases h3 : N z w t <;>
        simp_all
  simp only [key]
  rfl

/-! ### The hexagons -/

variable (Φ) in
/-- The upper path of a hexagon diagram, for exchange maps `σ`: exchange `x` and `y`, reassociate,
then exchange `x` and `z`. -/
def hexagonUpper (σ : ∀ a b c, V a b c →ₗ[ℂ] V b a c) (x y z u p q : M) :
    V x y p ⊗[ℂ] V p z u →ₗ[ℂ] V y q u ⊗[ℂ] V z x q :=
  (σ x z q).lTensor (V y q u) ∘ₗ Φ y x z u p q ∘ₗ (σ x y p).rTensor (V p z u)

variable (Φ) in
/-- The lower path of a hexagon diagram, for exchange maps `σ`, through the label `r` of `y z`:
reassociate, exchange `x` with `r`, then reassociate again. -/
def hexagonLower (σ : ∀ a b c, V a b c →ₗ[ℂ] V b a c) (x y z u p q r : M) :
    V x y p ⊗[ℂ] V p z u →ₗ[ℂ] V y q u ⊗[ℂ] V z x q :=
  Φ y z x u r q ∘ₗ (σ x r u).lTensor (V y z r) ∘ₗ
    (TensorProduct.comm ℂ (V x r u) (V y z r)).toLinearMap ∘ₗ Φ x y z u p r

/-- A hexagon diagram commutes when and only when the scalars of its maps satisfy the hexagon
equation. -/
theorem hexagon_diagram_iff (hv : IsSplittingBasis N v) (hΦ : IsAssociativity N F v Φ)
    (hN : ∀ a b c, N a b c → N b a c) (σ : ∀ a b c, V a b c →ₗ[ℂ] V b a c) (S : M → M → M → ℂ)
    (hσ : ∀ a b c, N a b c → σ a b c (v a b c) = S a b c • v b a c) (x y z u p q : M) :
    hexagonUpper Φ σ x y z u p q = ∑ r, hexagonLower Φ σ x y z u p q r ↔
      (N x y p → N p z u → N z x q → N y q u →
        S x z q * F y x z u p q * S x y p =
          ∑ r : M, if N y z r ∧ N x r u then F y z x u r q * S x r u * F x y z u p r else 0) := by
  have hΦ' := associativity_apply hv hΦ
  have hσ' : ∀ a b c, σ a b c (v a b c) = (if N a b c then S a b c else 0) • v b a c :=
    fun a b c => by
      split_ifs with h
      · exact hσ a b c h
      · rw [(hv a b c).2.2 h, map_zero, zero_smul]
  have hU : hexagonUpper Φ σ x y z u p q (v x y p ⊗ₜ v p z u) =
      ((if N x y p then S x y p else 0) *
        (if (N y x p ∧ N p z u) ∧ N y q u ∧ N x z q then F y x z u p q else 0) *
          if N x z q then S x z q else 0) • (v y q u ⊗ₜ v z x q) := by
    simp only [hexagonUpper, LinearMap.comp_apply, LinearMap.lTensor_tmul, hΦ', hσ',
      TensorProduct.tmul_smul, map_smul, LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul',
      smul_smul]
  have hL : ∀ r, hexagonLower Φ σ x y z u p q r (v x y p ⊗ₜ v p z u) =
      ((if (N x y p ∧ N p z u) ∧ N x r u ∧ N y z r then F x y z u p r else 0) *
        (if N x r u then S x r u else 0) *
          if (N y z r ∧ N r x u) ∧ N y q u ∧ N z x q then F y z x u r q else 0) •
            (v y q u ⊗ₜ v z x q) := fun r => by
    simp only [hexagonLower, LinearMap.comp_apply, LinearMap.lTensor_tmul, hΦ', hσ',
      TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, smul_smul]
  have hext : hexagonUpper Φ σ x y z u p q = ∑ r, hexagonLower Φ σ x y z u p q r ↔
      hexagonUpper Φ σ x y z u p q (v x y p ⊗ₜ v p z u) =
        (∑ r, hexagonLower Φ σ x y z u p q r) (v x y p ⊗ₜ v p z u) :=
    ⟨fun h => by rw [h], ext_of_span (hv x y p).1 (hv p z u).1⟩
  rw [hext, LinearMap.sum_apply, hU]
  simp only [hL]
  rw [← Finset.sum_smul]
  have e1 : N y x p ↔ N x y p := ⟨hN _ _ _, hN _ _ _⟩
  have e2 : N x z q ↔ N z x q := ⟨hN _ _ _, hN _ _ _⟩
  have e3 : ∀ r, N r x u ↔ N x r u := fun r => ⟨hN _ _ _, hN _ _ _⟩
  simp only [e1, e2, e3]
  by_cases hT : N y q u ∧ N z x q
  · have hn : ‖v y q u ⊗ₜ[ℂ] v z x q‖ = 1 := by
      rw [TensorProduct.norm_tmul, (hv y q u).2.1 hT.1, (hv z x q).2.1 hT.2, one_mul]
    have hT0 : v y q u ⊗ₜ[ℂ] v z x q ≠ 0 := norm_ne_zero_iff.1 (hn ▸ one_ne_zero)
    rw [(smul_left_injective ℂ hT0).eq_iff]
    by_cases hS : N x y p ∧ N p z u
    · simp only [hT, hS, true_and, and_true, if_true, forall_const]
      refine Eq.congr (by ring) (Finset.sum_congr rfl fun r _ => ?_)
      by_cases h1 : N y z r <;> by_cases h2 : N x r u <;>
        simp [h1, h2, mul_left_comm, mul_comm]
    · refine iff_of_true ?_ fun a b => absurd ⟨a, b⟩ hS
      by_cases h1 : N x y p <;> by_cases h2 : N p z u <;> simp_all
  · refine iff_of_true ?_ fun _ _ a b => absurd ⟨b, a⟩ hT
    by_cases h1 : N y q u <;> by_cases h2 : N z x q <;> simp_all

/-- **The hexagon equations say that the two hexagon diagrams commute**, the one of the
counterclockwise exchange maps `ρ` and the one of the clockwise exchange maps, their inverses. -/
theorem hexagon_iff_diagram (hv : IsSplittingBasis N v) (hΦ : IsAssociativity N F v Φ)
    (ρ : ∀ a b c, V a b c ≃ₗ[ℂ] V b a c)
    (hρ : ∀ a b c, N a b c → ρ a b c (v a b c) = R a b c • v b a c) :
    Hexagon N F R ↔
      (∀ x y z u p q : M, hexagonUpper Φ (fun a b c => (ρ a b c).toLinearMap) x y z u p q =
        ∑ r, hexagonLower Φ (fun a b c => (ρ a b c).toLinearMap) x y z u p q r) ∧
      ∀ x y z u p q : M, hexagonUpper Φ (fun a b c => (ρ b a c).symm.toLinearMap) x y z u p q =
        ∑ r, hexagonLower Φ (fun a b c => (ρ b a c).symm.toLinearMap) x y z u p q r := by
  have hN : ∀ a b c, N a b c → N b a c ∧ R a b c ≠ 0 := fun a b c h => by
    have h0 : ρ a b c (v a b c) ≠ 0 := fun e => by
      have h1 := (hv a b c).2.1 h
      rw [(LinearEquiv.map_eq_zero_iff _).1 e, norm_zero] at h1
      exact zero_ne_one h1
    rw [hρ a b c h] at h0
    exact ⟨by_contra fun h2 => h0 (by rw [(hv b a c).2.2 h2, smul_zero]),
      fun h2 => h0 (by rw [h2, zero_smul])⟩
  have hρ' : ∀ a b c, N a b c → (ρ b a c).symm (v a b c) = (R b a c)⁻¹ • v b a c :=
    fun a b c h => by
      have h1 := hN b a c (hN a b c h).1
      rw [LinearEquiv.symm_apply_eq, map_smul, hρ b a c (hN a b c h).1, smul_smul,
        inv_mul_cancel₀ h1.2, one_smul]
  simp only [hexagon_diagram_iff hv hΦ (fun a b c h => (hN a b c h).1) _ R hρ,
    hexagon_diagram_iff hv hΦ (fun a b c h => (hN a b c h).1) _ (fun a b c => (R b a c)⁻¹) hρ']
  exact ⟨fun h => h.2, fun h => ⟨hN, h⟩⟩

/-! ### Quantum dimension and topological spin -/

/-- A unit vector of a line is a phase times the unit basis vector. -/
theorem exists_phase {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {a x : A}
    (ha : Submodule.span ℂ {a} = ⊤) (ha1 : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • a := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top : x ∈ _)
  rw [norm_smul, ha1, mul_one] at hx
  exact ⟨c, hx, rfl⟩

/-- **The quantum dimension as a matrix element**: it is the inverse of the absolute value of the
matrix element of the associativity map between the products of any unit vectors of the four
splitting spaces that create and annihilate a pair. -/
theorem quantumDim_eq_inner {one : M} {dual : M → M} (hv : IsSplittingBasis N v)
    (hΦ : IsAssociativity N F v Φ) (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) (a : M) {ξ : V a (dual a) one} {η : V (dual a) a one}
    {α : V a one a} {β : V one a a} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    quantumDim N F one dual a =
      ‖inner ℂ (α ⊗ₜ[ℂ] η) (Φ a (dual a) a a one one (ξ ⊗ₜ β))‖⁻¹ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hD.2 a
  obtain ⟨x, hx, rfl⟩ := exists_phase (hv _ _ _).1 ((hv _ _ _).2.1 h1) hξ
  obtain ⟨y, hy, rfl⟩ := exists_phase (hv _ _ _).1 ((hv _ _ _).2.1 h2) hη
  obtain ⟨z, hz, rfl⟩ := exists_phase (hv _ _ _).1 ((hv _ _ _).2.1 h3) hα
  obtain ⟨w, hw, rfl⟩ := exists_phase (hv _ _ _).1 ((hv _ _ _).2.1 h4) hβ
  rw [quantumDim_eq hP hU hD, TensorProduct.smul_tmul_smul x w, map_smul,
    hΦ _ _ _ _ _ _ h1 h4 h3 h2, smul_smul, TensorProduct.smul_tmul', TensorProduct.inner_tmul]
  simp [inner_smul_left, inner_smul_right, hx, hy, hz, hw, (hv _ _ _).2.1 h3, (hv _ _ _).2.1 h2]

/-- The trace of a map of a line that multiplies the basis vector by a number. -/
theorem trace_of_span {A : Type*} [AddCommGroup A] [Module ℂ A] {a : A}
    (ha : Submodule.span ℂ {a} = ⊤) (T : A →ₗ[ℂ] A) {s : ℂ} (hT : T a = s • a) :
    LinearMap.trace ℂ A T = s * Module.finrank ℂ A := by
  have h : T = s • LinearMap.id := LinearMap.ext fun x => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top : x ∈ _)
    simp [hT]
  have : Module.Finite ℂ A := ⟨⟨{a}, by simpa using ha⟩⟩
  rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- **The topological spin as a sum of traces**: it is `d_a⁻¹ ∑_c d_c Tr R^{aa}_c`, where
`R^{aa}_c` is the exchange map of the space of splittings of `c` into `a` and `a`. -/
theorem topologicalSpin_eq_trace {one : M} {dual : M → M} (hv : IsSplittingBasis N v)
    (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R)
    (ρ : ∀ a b c, V a b c ≃ₗ[ℂ] V b a c)
    (hρ : ∀ a b c, N a b c → ρ a b c (v a b c) = R a b c • v b a c) (a : M) :
    topologicalSpin N F one dual R a = (quantumDim N F one dual a : ℂ)⁻¹ *
      ∑ c, (quantumDim N F one dual c : ℂ) *
        LinearMap.trace ℂ (V a a c) (ρ a a c).toLinearMap := by
  rw [topologicalSpin_eq hP hU hT hD hR hH, quantumDim_eq hP hU hD]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · have h1 : v a a c ≠ 0 := norm_ne_zero_iff.1 ((hv a a c).2.1 h ▸ one_ne_zero)
    rw [quantumDim_eq hP hU hD, trace_of_span (hv a a c).1 _ (hρ a a c h), ← finrank_top,
      ← (hv a a c).1, finrank_span_singleton h1, Nat.cast_one, mul_one]
  · have h1 : v a a c = 0 := (hv a a c).2.2 h
    rw [trace_of_span (hv a a c).1 _ (s := 0) (by simp [h1]), zero_mul, mul_zero]

end Checks.Anyon
