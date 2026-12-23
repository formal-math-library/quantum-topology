import Canon.Lemmas.Algebra.Lie.BracketKernel
import Canon.Lemmas.Algebra.Lie.FreeElimination
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The kernel of the bracket map as derivations

Let `H` be a free module with a symplectic form `ω`.  The form turns an element `∑ h_j ⊗ u_j` of
`H ⊗ L(H)` into a derivation of the free Lie algebra `L(H)`, the one that sends `h` in `H` to
`∑ ω(h_j, h) u_j`.  The elements in the kernel `D_k(H)` of the bracket go to the derivations that
send the symplectic element `∑ ⁅a_i, b_i⁆` to zero.

## Main results

* `FreeLieAlgebra.exists_bracketKernel_derivation`: `D_{k+1}(H)` is the module of the derivations
  of `L(H)` that raise the degree by `k` and annihilate the symplectic element.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-- Two derivations of a free Lie algebra with the same values at the generators are equal. -/
theorem derivation_ext {D D' : LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X)}
    (h : ∀ x, D (of R x) = D' (of R x)) : D = D' := by
  have hm : ∀ m, D (monomial R X m) = D' (monomial R X m) := by
    intro m
    induction m with
    | ih1 x => exact h x
    | ih2 a b ha hb =>
      rw [monomial_mul, LieDerivation.apply_lie_eq_sub, LieDerivation.apply_lie_eq_sub, ha, hb]
  refine LieDerivation.ext fun u => ?_
  induction mem_span_range_monomial u using Submodule.span_induction with
  | mem a ha => obtain ⟨m, rfl⟩ := ha; exact hm m
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

/-- The derivation of a free Lie algebra with given values at the generators. -/
def derivationOf : (X → FreeLieAlgebra R X) →ₗ[R]
    LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X) where
  toFun f := (exists_derivation f).choose
  map_add' f g := derivation_ext fun x => by
    rw [LieDerivation.add_apply, (exists_derivation (f + g)).choose_spec,
      (exists_derivation f).choose_spec, (exists_derivation g).choose_spec, Pi.add_apply]
  map_smul' r f := derivation_ext fun x => by
    rw [RingHom.id_apply, LieDerivation.smul_apply, (exists_derivation (r • f)).choose_spec,
      (exists_derivation f).choose_spec, Pi.smul_apply]

theorem derivationOf_of (f : X → FreeLieAlgebra R X) (x : X) : derivationOf f (of R x) = f x :=
  (exists_derivation f).choose_spec x

/-- The contraction `∑ h_j ⊗ u_j ↦ ∑ ω(h_j, h) u_j`. -/
def contraction (ω : LinearMap.BilinForm R (X →₀ R)) (h : X →₀ R) :
    (X →₀ R) ⊗[R] FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X :=
  (TensorProduct.lid R (FreeLieAlgebra R X)).toLinearMap ∘ₗ
    LinearMap.rTensor (FreeLieAlgebra R X) (ω.flip h)

theorem contraction_tmul (ω : LinearMap.BilinForm R (X →₀ R)) (h a : X →₀ R)
    (u : FreeLieAlgebra R X) : contraction ω h (a ⊗ₜ u) = ω a h • u := by
  simp [contraction]

theorem contraction_lTensor_mem (ω : LinearMap.BilinForm R (X →₀ R)) (h : X →₀ R)
    {M : Submodule R (FreeLieAlgebra R X)} (s : (X →₀ R) ⊗[R] M) :
    contraction ω h (LinearMap.lTensor (X →₀ R) M.subtype s) ∈ M := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [LinearMap.lTensor_tmul, contraction_tmul]
    exact Submodule.smul_mem _ _ y.2
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq

theorem generators_mem_gradedPart (h : X →₀ R) : generators R X h ∈ gradedPart R X 1 := by
  induction h using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single x c =>
    rw [generators_single]
    exact Submodule.smul_mem _ c (monomial_mem_gradedPart (FreeMagma.of x))

/-- A derivation whose values at the generators are contractions of `t` has the contractions of
`t` as its values on all of `H`. -/
theorem apply_generators_eq_contraction {ω : LinearMap.BilinForm R (X →₀ R)}
    {t : (X →₀ R) ⊗[R] FreeLieAlgebra R X}
    {D : LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X)}
    (hD : ∀ x, D (of R x) = contraction ω (Finsupp.single x 1) t) (h : X →₀ R) :
    D (generators R X h) = contraction ω h t := by
  have key : D.toLinearMap ∘ₗ generators R X =
      (TensorProduct.lid R (FreeLieAlgebra R X)).toLinearMap ∘ₗ
        ((LinearMap.rTensorHom (FreeLieAlgebra R X)) ∘ₗ ω.flip).flip t := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    have : D (generators R X (Finsupp.single x 1)) = contraction ω (Finsupp.single x 1) t := by
      rw [generators_single, one_smul, hD]
    exact this
  exact LinearMap.congr_fun key h

section Basis

variable {ι : Type*} [Fintype ι]

/-- An element of `H` in terms of its products with a symplectic basis. -/
theorem eq_sum_symplectic [DecidableEq ι] {ω : LinearMap.BilinForm R (X →₀ R)} (hω : ω.IsAlt)
    {e : Module.Basis (ι ⊕ ι) R (X →₀ R)}
    (ha : ∀ i j, ω (e (.inl i)) (e (.inl j)) = 0) (hb : ∀ i j, ω (e (.inr i)) (e (.inr j)) = 0)
    (hab : ∀ i j, ω (e (.inl i)) (e (.inr j)) = if i = j then 1 else 0) (x : X →₀ R) :
    ∑ i, (ω x (e (.inr i)) • e (.inl i) - ω x (e (.inl i)) • e (.inr i)) = x := by
  have hba : ∀ i j, ω (e (.inr i)) (e (.inl j)) = -if j = i then 1 else 0 := fun i j => by
    rw [← hab, hω.neg_eq]
  have key : ∑ i, ((ω.flip (e (.inr i))).smulRight (e (.inl i)) -
      (ω.flip (e (.inl i))).smulRight (e (.inr i))) = LinearMap.id := by
    refine e.ext fun j => ?_
    rcases j with j | j
    · simp [LinearMap.sum_apply, ha, hab]
    · simp [LinearMap.sum_apply, hb, hba]
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun key x

/-- An element of `H ⊗ L(H)` in terms of its contractions with a symplectic basis. -/
theorem sum_tmul_contraction [DecidableEq ι] {ω : LinearMap.BilinForm R (X →₀ R)} (hω : ω.IsAlt)
    {e : Module.Basis (ι ⊕ ι) R (X →₀ R)}
    (ha : ∀ i j, ω (e (.inl i)) (e (.inl j)) = 0) (hb : ∀ i j, ω (e (.inr i)) (e (.inr j)) = 0)
    (hab : ∀ i j, ω (e (.inl i)) (e (.inr j)) = if i = j then 1 else 0)
    (t : (X →₀ R) ⊗[R] FreeLieAlgebra R X) :
    ∑ i, (e (.inl i) ⊗ₜ[R] contraction ω (e (.inr i)) t -
      e (.inr i) ⊗ₜ[R] contraction ω (e (.inl i)) t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x u =>
    conv_rhs => rw [← eq_sum_symplectic hω ha hb hab x, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contraction_tmul, contraction_tmul, TensorProduct.sub_tmul, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul]
  | add s t hs ht =>
    conv_rhs => rw [← hs, ← ht, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel

/-- The value of a derivation at the symplectic element is the bracket of a tensor. -/
theorem apply_sum_lie_symplectic (e : Module.Basis (ι ⊕ ι) R (X →₀ R))
    (D : LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X)) :
    D (∑ i, ⁅generators R X (e (.inl i)), generators R X (e (.inr i))⁆) =
      tensorBracket R X (∑ i, (e (.inl i) ⊗ₜ[R] D (generators R X (e (.inr i))) -
        e (.inr i) ⊗ₜ[R] D (generators R X (e (.inl i))))) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, tensorBracket_tmul, tensorBracket_tmul, LieDerivation.apply_lie_eq_sub]
  rfl

end Basis

/-- **`D_k(H)` consists of derivations.**  Let `ω` be a symplectic form on the free module `H` on
`X`, with the symplectic basis `a_i`, `b_i`.  An element `∑ h_j ⊗ u_j` of the kernel `D_{k+1}(H)`
of the bracket map `H ⊗ L_{k+1}(H) → L_{k+2}(H)` gives the derivation of the free Lie algebra
`L(H)` that sends `h` in `H` to `∑ ω(h_j, h) u_j`.  This identifies the kernel with the module of
all derivations of `L(H)` that raise the degree by `k` and send the symplectic element
`∑ ⁅a_i, b_i⁆` to zero. -/
theorem exists_bracketKernel_derivation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : LinearMap.BilinForm R (X →₀ R)} (hω : ω.IsAlt)
    (e : Module.Basis (ι ⊕ ι) R (X →₀ R))
    (ha : ∀ i j, ω (e (.inl i)) (e (.inl j)) = 0) (hb : ∀ i j, ω (e (.inr i)) (e (.inr j)) = 0)
    (hab : ∀ i j, ω (e (.inl i)) (e (.inr j)) = if i = j then 1 else 0) (k : ℕ) :
    ∃ Φ : bracketKernelB R X (k + 1) →ₗ[R]
        LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X),
      (∀ t h, Φ t (generators R X h) =
        TensorProduct.lid R (FreeLieAlgebra R X)
          (LinearMap.rTensor (FreeLieAlgebra R X) (ω.flip h) t.1)) ∧
      Function.Injective Φ ∧
      ∀ D, D ∈ LinearMap.range Φ ↔
        (∀ n, ∀ u ∈ gradedPart R X n, D u ∈ gradedPart R X (n + k)) ∧
          D (∑ i, ⁅generators R X (e (.inl i)), generators R X (e (.inr i))⁆) = 0 := by
  set Φ : bracketKernelB R X (k + 1) →ₗ[R]
      LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X) :=
    derivationOf ∘ₗ (LinearMap.pi fun x => contraction ω (Finsupp.single x 1)) ∘ₗ
      (bracketKernelB R X (k + 1)).subtype with hΦ
  have hgen : ∀ t h, Φ t (generators R X h) = contraction ω h t.1 := fun t h =>
    apply_generators_eq_contraction (fun x => derivationOf_of _ x) h
  refine ⟨Φ, hgen, ?_, fun D => ⟨?_, ?_⟩⟩
  · intro s t hst
    have h0 : ∀ h, contraction ω h s.1 = contraction ω h t.1 := fun h => by
      rw [← hgen, ← hgen, hst]
    refine Subtype.ext ?_
    rw [← sum_tmul_contraction hω ha hb hab s.1, ← sum_tmul_contraction hω ha hb hab t.1]
    simp only [h0]
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨s, hs⟩, h0⟩ := mem_bracketKernel_iff_tensorBracket.mp t.2
    refine ⟨fun n u hu => ?_, ?_⟩
    · rw [← weightPart_one] at hu ⊢
      refine derivation_mem_weightPart _ (fun x => ?_) hu
      have hx : Φ t (of R x) = contraction ω (Finsupp.single x 1) t.1 := derivationOf_of _ x
      rw [hx, ← hs, weightPart_one, add_comm]
      exact contraction_lTensor_mem ω _ s
    · rw [apply_sum_lie_symplectic]
      simp only [hgen]
      rw [sum_tmul_contraction hω ha hb hab, h0]
  · rintro ⟨hdeg, hD⟩
    have h1 : ∀ h, D (generators R X h) ∈ gradedPart R X (k + 1) := fun h => by
      rw [add_comm]
      exact hdeg 1 _ (generators_mem_gradedPart h)
    refine ⟨⟨∑ i, (e (.inl i) ⊗ₜ[R] D (generators R X (e (.inr i))) -
        e (.inr i) ⊗ₜ[R] D (generators R X (e (.inl i)))),
      mem_bracketKernel_iff_tensorBracket.mpr ⟨?_, ?_⟩⟩, derivation_ext fun x => ?_⟩
    · refine Submodule.sum_mem _ fun i _ => ?_
      rw [sub_eq_add_neg, ← TensorProduct.tmul_neg]
      exact add_mem ⟨e (.inl i) ⊗ₜ[R] ⟨_, h1 (e (.inr i))⟩, rfl⟩
        ⟨e (.inr i) ⊗ₜ[R] ⟨_, neg_mem (h1 (e (.inl i)))⟩, rfl⟩
    · rw [← apply_sum_lie_symplectic, hD]
    · have hx : ∀ y, generators R X (Finsupp.single y 1) = of R y := fun y => by
        rw [generators_single, one_smul]
      rw [← hx, hgen, map_sum]
      conv_rhs => rw [← eq_sum_symplectic hω ha hb hab (Finsupp.single x 1), map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub, contraction_tmul, contraction_tmul, map_sub, map_sub, map_smul, map_smul,
        map_smul, map_smul, ← hω.neg_eq (e (.inl i)), ← hω.neg_eq (e (.inr i)), neg_smul, neg_smul]
      abel

end FreeLieAlgebra

end
