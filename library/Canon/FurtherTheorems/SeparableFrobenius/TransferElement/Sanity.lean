/-
Tests for the transfer of bicentral elements along Morita contexts.
-/
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.ContextIso
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.TransferElement
import Canon.Lemmas.Morita.Compatible
import Canon.Lemmas.Morita.MatrixContext
import Canon.FurtherTheorems.SeparableFrobenius.TransferElement
import Canon.Morita.Companion
import Canon.Morita.ContextOps

/-!
# Tests for the transfer of bicentral elements

* The transferred element as a double sum.
* The transfer is compatible with identities, composition and inverses of Morita contexts, and
  isomorphic contexts have the same transfer.
* An isomorphism `φ` of algebras carries `e` to `(φ ⊗ φ) e`. Between a ring and its matrices `1 ⊗ 1`
  corresponds to `∑ Eᵢⱼ ⊗ Eⱼᵢ`.
-/

namespace FurtherTheorems.SeparableFrobenius.TransferElementSanity

universe u

open CategoryTheory Morita MulOpposite Bimodule

open scoped TensorProduct

section

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k} (f : Context A B) (g : Context B C)
  (e : {e : A.carrier ⊗[k] A.carrier // Frobenius.IsBicentralElement e})

/-- Value. If `∑ η⁻¹ (pᵢ ⊗ qᵢ) = 1`, then `f_* (∑ xₗ ⊗ yₗ)` is the sum of the elements
`η⁻¹ (pᵢ xₗ ⊗ qⱼ) ⊗ η⁻¹ (pⱼ yₗ ⊗ qᵢ)`. -/
theorem transferElement_eq_sum {ι : Type*} [Fintype ι] {p : ι → f.M.carrier} {q : ι → f.N.carrier}
    (h : ∑ i, f.pairB (p i) (q i) = 1) : (transferElement f e).1 =
      ∑ i, ∑ j, TensorProduct.map (sandwich f (p i) (q j)) (sandwich f (p j) (q i)) e.1 := by
  simp_rw [← (coe_transferElement_eq_iff f e _).1 rfl, ← Finset.sum_mul, ← TensorProduct.tmul_sum,
    ← TensorProduct.sum_tmul, h]
  exact (one_mul _).symm

/-- Every Morita context has finite families with `∑ η⁻¹ (pᵢ ⊗ qᵢ) = 1`. -/
theorem exists_sum_pairB_eq_one : ∃ (r : ℕ) (p : Fin r → f.M.carrier) (q : Fin r → f.N.carrier),
    ∑ i, f.pairB (p i) (q i) = 1 := by
  obtain ⟨r, p, q, h⟩ := Tensor.exists_sum_tmul (s := f.M.str) (t := f.N.str)
    (f.unit.hom (1 : B.carrier))
  refine ⟨r, p, q, ?_⟩
  have h₁ := congrArg f.unit.inv h
  rw [Alg2.hom_inv_apply, map_sum] at h₁
  exact h₁.symm

/-- The identity context carries every bicentral element to itself. -/
theorem transferElement_refl : transferElement (Context.refl A) e = e := by
  refine Subtype.ext ((coe_transferElement_eq_iff _ e _).2 fun (m m' n n' : A.carrier) => ?_)
  have key (t : A.carrier ⊗[k] A.carrier) : TensorProduct.map (sandwich (Context.refl A) m n')
      (sandwich (Context.refl A) m' n) t = (m ⊗ₜ m') * (t * (n' ⊗ₜ n)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv, mul_add, add_mul]
  rw [key, ← tmul_mul_of_isBicentralElement e.2, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
  rfl

/-- Isomorphic contexts transfer elements in the same way. -/
theorem transferElement_congr {f f' : Context A B} (a : f ≅ f') :
    transferElement f e = transferElement f' e := by
  obtain ⟨r, p, q, h⟩ := exists_sum_pairB_eq_one f
  have key (m : f.M.carrier) (n : f.N.carrier) : f'.pairB (a.hom.f m) (a.hom.g n) = f.pairB m n :=
    a.hom.unit_inv_apply m n
  refine Subtype.ext ((transferElement_eq_sum f e h).trans (Eq.symm
    ((transferElement_eq_sum f' e (p := fun i => a.hom.f (p i)) (q := fun i => a.hom.g (q i))
      (by simpa only [key] using h)).trans ?_)))
  have h₁ (m : f.M.carrier) (n : f.N.carrier) :
      sandwich f' (a.hom.f m) (a.hom.g n) = sandwich f m n := by
    refine LinearMap.ext fun x => ?_
    rw [sandwich_apply, sandwich_apply, ← key, Alg2.map_rsmul]
  simp only [h₁]

/-- The composite of two contexts transfers an element first along the one and then along the
other. -/
theorem transferElement_comp :
    transferElement (f.comp g) e = transferElement g (transferElement f e) := by
  obtain ⟨r, p, q, h⟩ := exists_sum_pairB_eq_one f
  obtain ⟨r', p', q', h'⟩ := exists_sum_pairB_eq_one g
  have key (m' : g.M.carrier) (m : f.M.carrier) (n : f.N.carrier) (n' : g.N.carrier) :
      sandwich (f.comp g) (tmul g.M.str f.M.str m' m) (tmul f.N.str g.N.str n n') =
        sandwich g m' n' ∘ₗ sandwich f m n := by
    refine LinearMap.ext fun x => ?_
    have h₁ := Context.compUnitInv_hom_tmul f g m' (f.M.str.rsmul (op x) m) n n'
    refine h₁.trans ?_
    exact congrArg g.unit.inv (tmul_rsmul _ _ _).symm
  have h'' : ∑ i : Fin r' × Fin r, (f.comp g).pairB (tmul g.M.str f.M.str (p' i.1) (p i.2))
      (tmul f.N.str g.N.str (q i.2) (q' i.1)) = 1 := by
    rw [← h', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ (i : Fin r) : (f.comp g).pairB (tmul g.M.str f.M.str (p' j) (p i))
        (tmul f.N.str g.N.str (q i) (q' j)) = g.pairB (p' j) (g.N.str.lsmul
          (f.pairB (p i) (q i)) (q' j)) := Context.compUnitInv_hom_tmul f g _ _ _ _
    simp only [h₁, ← map_sum, ← LinearMap.sum_apply, h, map_one, Module.End.one_apply]
  refine Subtype.ext ((transferElement_eq_sum (f.comp g) e h'').trans ?_)
  rw [transferElement_eq_sum g _ h', transferElement_eq_sum f _ h]
  simp only [key, TensorProduct.map_comp, map_sum, LinearMap.comp_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The inverse context carries `f_* e` back to `e`. So `f_*` is a bijection of the bicentral
elements of `A ⊗ A` to those of `B ⊗ B`. -/
theorem transferElement_symm : transferElement f.symm (transferElement f e) = e := by
  obtain ⟨a, -⟩ := FrobeniusTheories.exists_secondIso_eq (c := f.comp f.symm) (c' := Context.refl A)
    f.counit
  rw [← transferElement_comp, transferElement_congr e a, transferElement_refl]

/-- Value. The context of an isomorphism `φ` of algebras carries `e` to `(φ ⊗ φ) e`. -/
theorem transferElement_ofAlgEquiv (φ : A.carrier ≃ₐ[k] B.carrier) :
    (transferElement (Context.ofAlgEquiv φ) e).1 =
      TensorProduct.map φ.toLinearMap φ.toLinearMap e.1 := by
  have h₁ : sandwich (Context.ofAlgEquiv φ) (1 : A.carrier) (1 : A.carrier) = φ.toLinearMap :=
    LinearMap.ext fun (a : A.carrier) => by
      show φ (1 * a * 1) = φ a
      rw [one_mul, mul_one]
  have h₂ : (Context.ofAlgEquiv φ).pairB (1 : A.carrier) (1 : A.carrier) = 1 := by
    show φ (1 * 1) = 1
    rw [one_mul, map_one]
  rw [transferElement_eq_sum _ e (ι := Unit) (p := fun _ => (1 : A.carrier))
    (q := fun _ => (1 : A.carrier)) (by rw [Fintype.sum_unique, h₂])]
  simp only [Finset.univ_unique, Finset.sum_singleton, h₁]

end

/-- Value. The context between `k` and the matrices over `k` carries `c ⊗ 1` to `c ∑ Eᵢⱼ ⊗ Eⱼᵢ`. -/
theorem transferElement_matrix (k : Type u) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι]
    [Inhabited ι] (c : k) (h : Frobenius.IsBicentralElement (c ⊗ₜ[k] (1 : k))) :
    (transferElement (Context.matrix k ι) ⟨c ⊗ₜ[k] (1 : k), h⟩).1 =
      c • ∑ i, ∑ j, Matrix.single i j (1 : k) ⊗ₜ[k] Matrix.single j i (1 : k) := by
  have h₁ (i j : ι) (a : k) : sandwich (Context.matrix k ι) (Pi.single i (1 : k))
      (Pi.single j (1 : k)) a = a • Matrix.single i j (1 : k) := by
    rw [Matrix.single_eq_single_vecMulVec_single]
    exact Matrix.smul_vecMulVec a (Pi.single i (1 : k)) (Pi.single j (1 : k))
  rw [transferElement_eq_sum _ _ (p := fun i => Pi.single i (1 : k))
    (q := fun i => Pi.single i (1 : k)) (by
      simp_rw [Context.matrix_pairB, ← Matrix.single_eq_single_vecMulVec_single]
      exact Matrix.sum_single_one)]
  simp only [TensorProduct.map_tmul, h₁, one_smul, ← TensorProduct.smul_tmul', ← Finset.smul_sum]

end FurtherTheorems.SeparableFrobenius.TransferElementSanity
