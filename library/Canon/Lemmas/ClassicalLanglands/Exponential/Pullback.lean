import Canon.Lemmas.ClassicalLanglands.Exponential.Action
import Canon.ClassicalLanglands.ExponentialDModule
import Canon.ClassicalLanglands.AffineDeRham
import Canon.Lemmas.ClassicalLanglands.Exponential.Polynomial
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Pullbacks of the exponential D-module

The pullback of the exponential module along a polynomial map `F : 𝔸^σ → 𝔸¹` is free of rank one
on the inverse image of the unit section, and `∂_i` acts on it as `p ↦ ∂_i p + (∂_i F) p`. The
same presentation holds for the external square of the exponential module with `F` the sum of the
two coordinates, which gives the character property of the exponential module.

## Main results

* `ExponentialPullback.bijective_generate`: the pullback is free on the unit section.
* `ExponentialPullback.D_smul_generate`: its connection.
* `ExponentialPullback.exists_linearEquiv_externalProduct`: the pullback along addition is the
  external square, the unit sections corresponding.
* `ExponentialPullback.bijective_nabla`: on a linear form the derivative along a vector on which
  the form is one is bijective.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace ExponentialPullback

open AffineDModule
open MvPolynomial (pderiv aeval)

variable (k : Type u) [CommRing k]

/-- The unit section of the exponential module. -/
abbrev unit : exponential k := (1 : MvPolynomial (Fin 1) k)

variable {k}

/-- A polynomial acts on the exponential module by multiplication. -/
theorem exponential_smul (q p : MvPolynomial (Fin 1) k) :
    (show exponential k from q * p) =
      WeylAlgebra.ofPolynomial q • (show exponential k from p) :=
  (Connection.ofPolynomial_smul_section (N := ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k))
    _ q p).symm

/-- The unit section is an eigenvector of the derivation. -/
theorem D_smul_unit (j : Fin 1) : (WeylAlgebra.D j : WeylAlgebra k (Fin 1)) • unit k = unit k := by
  refine (Connection.D_smul_section (N := ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k))
    _ j (1 : MvPolynomial (Fin 1) k)).trans ?_
  show pderiv j (1 : MvPolynomial (Fin 1) k) + 1 = 1
  rw [Derivation.map_one_eq_zero, zero_add]

/-- An additive map commuting with the functions and the derivations commutes with every
differential operator. -/
theorem map_smul_of_generators {σ : Type} {M N : ModuleCat.{u} (WeylAlgebra k σ)} (f : M →+ N)
    (hp : ∀ (p : MvPolynomial σ k) (m : M),
      f (WeylAlgebra.ofPolynomial p • m) = WeylAlgebra.ofPolynomial p • f m)
    (hD : ∀ (i : σ) (m : M),
      f ((WeylAlgebra.D i : WeylAlgebra k σ) • m) = (WeylAlgebra.D i : WeylAlgebra k σ) • f m)
    (a : WeylAlgebra k σ) (m : M) : f (a • m) = a • f m := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k σ) a
  induction b using FreeAlgebra.induction generalizing m with
  | grade0 r =>
    rw [AlgHom.commutes, ← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := σ))]
    exact hp _ m
  | grade1 x =>
    rcases x with i | i
    · have h : RingQuot.mkAlgHom k (WeylAlgebra.Rel k σ) (FreeAlgebra.ι k (Sum.inl i)) =
          WeylAlgebra.ofPolynomial (MvPolynomial.X i : MvPolynomial σ k) := by
        rw [WeylAlgebra.ofPolynomial_X]; rfl
      rw [h]; exact hp _ m
    · exact hD i m
  | mul x y hx hy => rw [map_mul, mul_smul, mul_smul, hx, hy]
  | add x y hx hy => rw [map_add, add_smul, add_smul, map_add, hx, hy]

variable {σ : Type} (F : Fin 1 → MvPolynomial σ k)

/-- The inverse image of the unit section multiplied by a function. -/
def generate : MvPolynomial σ k →+ pullback F (exponential k) where
  toFun p := pullbackTmul F (exponential k) p (unit k)
  map_zero' := zero_pullbackTmul F _ _
  map_add' p p' := add_pullbackTmul F _ p p' _

/-- The generator is the inverse image of the unit section. -/
theorem generate_one : generate F 1 = pullbackSection F (exponential k) (unit k) := rfl

/-- The functions act on the generated sections by multiplication. -/
theorem ofPolynomial_smul_generate (q p : MvPolynomial σ k) :
    WeylAlgebra.ofPolynomial q • generate F p = generate F (q * p) :=
  (Connection.ofPolynomial_smul_section _ q (pullbackTmul F (exponential k) p (unit k))).trans
    (smul_pullbackTmul F (exponential k) q p (unit k))

/-- The connection of the pullback: `∂_i p + (∂_i F) p` on the generated sections. -/
theorem D_smul_generate (i : σ) (p : MvPolynomial σ k) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • generate F p =
      generate F (pderiv i p + pderiv i (F 0) * p) := by
  refine (Connection.D_smul_section _ i (pullbackTmul F (exponential k) p (unit k))).trans ?_
  have h : del (exponential k) 0 (show functions (exponential k) from unit k) =
      (show functions (exponential k) from unit k) := D_smul_unit 0
  refine (pullbackDel_tmul F (exponential k) i p
    (show functions (exponential k) from unit k)).trans ?_
  rw [Fin.sum_univ_one, h, ← add_pullbackTmul, mul_comm p]
  rfl

/-- The pullback is free of rank one over the functions on the inverse image of the unit
section. -/
theorem bijective_generate : Function.Bijective (generate (k := k) F) := by
  let : Algebra (MvPolynomial (Fin 1) k) (MvPolynomial σ k) :=
    (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  let e : functions (exponential k) ≃ₗ[MvPolynomial (Fin 1) k] MvPolynomial (Fin 1) k :=
    { toFun := fun m => m
      invFun := fun m => m
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun q m => (exponential_smul q m).symm }
  let E : MvPolynomial σ k ⊗[MvPolynomial (Fin 1) k] functions (exponential k) ≃ₗ[
      MvPolynomial (Fin 1) k] MvPolynomial σ k :=
    (TensorProduct.congr (LinearEquiv.refl _ _) e).trans (TensorProduct.rid _ _)
  have h : ∀ p, E (generate F p) = p := fun p => one_smul (MvPolynomial (Fin 1) k) p
  exact ⟨fun p q hpq => (h p).symm.trans ((congrArg E hpq).trans (h q)),
    fun x => ⟨E x, E.injective (h (E x))⟩⟩

/-- Every section is an inverse image of the unit section times a function; that of a section of
the exponential module is its composite with `F`. -/
theorem pullbackSection_eq_generate (m : MvPolynomial (Fin 1) k) :
    pullbackSection F (exponential k) (show exponential k from m) =
      generate F (aeval F m) := by
  have h : (show functions (exponential k) from (show exponential k from m)) =
      m • (show functions (exponential k) from unit k) :=
    (congrArg (fun x => show exponential k from x) (mul_one m)).symm.trans (exponential_smul m 1)
  refine (congrArg (pullbackTmul F (exponential k) 1) h).trans
    ((pullbackTmul_smul F (exponential k) 1 m _).trans ?_)
  rw [mul_one]
  rfl

variable (k) in
/-- Addition of two coordinates. -/
abbrev addition : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) k :=
  fun _ => MvPolynomial.X (.inl 0) + MvPolynomial.X (.inr 0)

/-- The derivatives of the sum of the two coordinates are one. -/
theorem pderiv_addition (i : Fin 1 ⊕ Fin 1) : pderiv i (addition k 0) = 1 := by
  classical
  rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0 <;>
    simp [addition, MvPolynomial.pderiv_X]

/-- The unit section of the external square. -/
abbrev unitSquare : externalProduct (exponential k) (exponential k) :=
  externalProductSection (exponential k) (exponential k) (unit k) (unit k)

/-- The derivations fix the unit section of the external square. -/
theorem D_smul_unitSquare (i : Fin 1 ⊕ Fin 1) :
    (WeylAlgebra.D i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) • unitSquare (k := k) = unitSquare := by
  rcases i with i | i
  · rw [D_inl_smul_section i (unit k) (unit k),
      D_smul_unit]
  · rw [D_inr_smul_section i (unit k) (unit k),
      D_smul_unit]

/-- The external square is free of rank one over the functions on the product of the unit
sections. -/
theorem bijective_generateSquare : Function.Bijective
    fun p : MvPolynomial (Fin 1 ⊕ Fin 1) k => WeylAlgebra.ofPolynomial p • unitSquare (k := k) := by
  let : Module k (exponential k) := Module.compHom _ (algebraMap k (WeylAlgebra k (Fin 1)))
  let e : exponential k ≃ₗ[k] MvPolynomial (Fin 1) k :=
    { toFun := fun m => m
      invFun := fun m => m
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c m => by
        refine ((congrArg (fun a : WeylAlgebra k (Fin 1) => a • (show exponential k from m))
          (AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)) c).symm).trans
          (exponential_smul (algebraMap k _ c) m).symm).trans (Algebra.smul_def (A := MvPolynomial (Fin 1) k) c _).symm }
  have : IsScalarTower k (WeylAlgebra k (Fin 1)) (exponential k) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let E : externalProduct (exponential k) (exponential k) ≃+ MvPolynomial (Fin 1 ⊕ Fin 1) k :=
    ((TensorProduct.congr e e).trans
      (MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k).toLinearEquiv).toAddEquiv
  have hX : ∀ (i : Fin 1 ⊕ Fin 1) (x : externalProduct (exponential k) (exponential k)),
      E ((WeylAlgebra.X i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) • x) = MvPolynomial.X i * E x := by
    intro i x
    induction x using TensorProduct.induction_on with
    | zero =>
      show E ((WeylAlgebra.X i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) •
        (0 : externalProduct (exponential k) (exponential k))) =
          MvPolynomial.X i * E (0 : externalProduct (exponential k) (exponential k))
      rw [smul_zero, map_zero, mul_zero]
    | add x y hx hy =>
      show E ((WeylAlgebra.X i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) •
        ((show externalProduct (exponential k) (exponential k) from x) +
          (show externalProduct (exponential k) (exponential k) from y))) =
        MvPolynomial.X i * E ((show externalProduct (exponential k) (exponential k) from x) +
          (show externalProduct (exponential k) (exponential k) from y))
      rw [smul_add, map_add, map_add, hx, hy, mul_add]
    | tmul m n =>
      show E ((WeylAlgebra.X i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) •
          externalProductSection (exponential k) (exponential k) m n) =
        MvPolynomial.X i * MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k (e m ⊗ₜ e n)
      rcases i with i | i
      · rw [X_inl_smul_section i m n,
          ← MvPolynomial.tensorEquivSum_X_tmul_one (R := k) (S := k) (ι := Fin 1) i, ← map_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← WeylAlgebra.ofPolynomial_X]
        show MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k (e (WeylAlgebra.ofPolynomial
          (MvPolynomial.X i) • m) ⊗ₜ e n) = _
        exact congrArg (fun y => MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k (y ⊗ₜ e n))
          (exponential_smul (MvPolynomial.X i) m).symm
      · rw [X_inr_smul_section i m n,
          ← MvPolynomial.tensorEquivSum_one_tmul_X (R := k) (S := k) (σ := Fin 1) i, ← map_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← WeylAlgebra.ofPolynomial_X]
        show MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k (e m ⊗ₜ e (WeylAlgebra.ofPolynomial
          (MvPolynomial.X i) • n)) = _
        exact congrArg (fun y => MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k (e m ⊗ₜ y))
          (exponential_smul (MvPolynomial.X i) n).symm
  have h1 : E (unitSquare (k := k)) = 1 :=
    map_one (MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k)
  have hC : ∀ (c : k) (x : externalProduct (exponential k) (exponential k)),
      E (algebraMap k (WeylAlgebra k (Fin 1 ⊕ Fin 1)) c • x) = MvPolynomial.C c * E x := by
    intro c x
    rw [← MvPolynomial.smul_eq_C_mul]
    refine (congrArg E ?_).trans (map_smul ((TensorProduct.congr e e).trans
      (MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k).toLinearEquiv) c _)
    show externalAction (exponential k) (exponential k) (algebraMap k _ c) x = _
    rw [AlgHom.commutes]
    rfl
  have h : ∀ p, E (WeylAlgebra.ofPolynomial p • unitSquare) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hC, h1, mul_one]
      rfl
    | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq]
    | mul_X p i hp =>
      rw [mul_comm p, map_mul, WeylAlgebra.ofPolynomial_X, mul_smul, hX, hp]
  exact ⟨fun p q hpq => (h p).symm.trans ((congrArg E hpq).trans (h q)),
    fun x => ⟨E x, E.injective (h (E x))⟩⟩

/-- The derivations of the external square on its unit section times a function. -/
theorem D_smul_generateSquare (i : Fin 1 ⊕ Fin 1) (p : MvPolynomial (Fin 1 ⊕ Fin 1) k) :
    (WeylAlgebra.D i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) •
        WeylAlgebra.ofPolynomial p • unitSquare (k := k) =
      WeylAlgebra.ofPolynomial (pderiv i p + p) • unitSquare := by
  rw [smul_smul, WeylAlgebra.D_mul_ofPolynomial, add_smul, mul_smul, D_smul_unitSquare, map_add,
    add_smul, add_comm]

variable (k) in
/-- The pullback of the exponential module along addition is its external square, by an
isomorphism sending the inverse image of every section `m` to `m(x + y)` times the product of the
unit sections; in particular the unit sections correspond. -/
theorem exists_linearEquiv_externalProduct :
    ∃ e : pullback (addition k) (exponential k) ≃ₗ[WeylAlgebra k (Fin 1 ⊕ Fin 1)]
        externalProduct (exponential k) (exponential k),
      e (pullbackSection (addition k) (exponential k) (unit k)) = unitSquare ∧
      ∀ m : MvPolynomial (Fin 1) k,
        e (pullbackSection (addition k) (exponential k) (show exponential k from m)) =
          WeylAlgebra.ofPolynomial (aeval (addition k) m) • unitSquare := by
  let g := AddEquiv.ofBijective (generate (k := k) (addition k)) (bijective_generate _)
  let g' : MvPolynomial (Fin 1 ⊕ Fin 1) k →+
      externalProduct (exponential k) (exponential k) :=
    AddMonoidHom.mk' (fun p => WeylAlgebra.ofPolynomial p • unitSquare)
      (fun p q => by simp only [map_add, add_smul])
  let e := g.symm.trans (AddEquiv.ofBijective g' bijective_generateSquare)
  have he : ∀ p, e (generate (addition k) p) = WeylAlgebra.ofPolynomial p • unitSquare := fun p =>
    congrArg g' (g.symm_apply_apply p)
  have hlin : ∀ (a : WeylAlgebra k (Fin 1 ⊕ Fin 1)) x, e (a • x) = a • e x := by
    refine map_smul_of_generators e.toAddMonoidHom (fun q x => ?_) (fun i x => ?_)
    · obtain ⟨p, rfl⟩ := (bijective_generate (addition k)).2 x
      show e (WeylAlgebra.ofPolynomial q • generate (addition k) p) = _
      rw [ofPolynomial_smul_generate, he, map_mul, mul_smul]
      exact congrArg (WeylAlgebra.ofPolynomial q • ·) (he p).symm
    · obtain ⟨p, rfl⟩ := (bijective_generate (addition k)).2 x
      show e ((WeylAlgebra.D i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) • generate (addition k) p) = _
      rw [D_smul_generate, he, pderiv_addition, one_mul, ← D_smul_generateSquare]
      exact congrArg ((WeylAlgebra.D i : WeylAlgebra k (Fin 1 ⊕ Fin 1)) • ·) (he p).symm
  refine ⟨{ e with map_smul' := hlin }, ?_, fun m => ?_⟩
  · show e (generate (addition k) 1) = _
    rw [he, map_one, one_smul]
  · show e (pullbackSection (addition k) (exponential k) (show exponential k from m)) = _
    rw [pullbackSection_eq_generate, he]

section Field

attribute [local instance] AffineDModule.functionsModule AffineDModule.functions_isScalarTower

variable {K : Type u} [Field K] [Fintype σ]

/-- On the pullback along a linear form the derivative along a vector on which the form is one
is bijective. -/
theorem bijective_nabla (c v : σ → K) (hv : ∑ i, v i * c i = 1) :
    Function.Bijective (nabla (pullback (fun _ : Fin 1 => ∑ i, MvPolynomial.C (c i) *
      MvPolynomial.X i) (exponential K)) v) := by
  classical
  let F : Fin 1 → MvPolynomial σ K := fun _ => ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i
  let g := AddEquiv.ofBijective (generate (k := K) F) (bijective_generate F)
  have hF : ∀ i, pderiv i (F 0) = MvPolynomial.C (c i) := fun i => by
    simp [F, MvPolynomial.pderiv_X, Pi.single_apply]
  have h : ∀ p, nabla (pullback F (exponential K)) v (g p) =
      g ((∑ i, v i • (pderiv i).toLinearMap + 1 : Module.End K (MvPolynomial σ K)) p) := by
    intro p
    refine (nabla_apply (pullback F (exponential K)) v
      (show functions (pullback F (exponential K)) from g p)).trans ?_
    have h1 : ∀ i, v i • del (pullback F (exponential K)) i (g p) =
        g (v i • (pderiv i p + pderiv i (F 0) * p)) := fun i => by
      show WeylAlgebra.ofPolynomial (algebraMap K (MvPolynomial σ K) (v i)) •
          ((WeylAlgebra.D i : WeylAlgebra K σ) • generate F p) = generate F _
      rw [D_smul_generate, ofPolynomial_smul_generate, ← Algebra.smul_def]
    refine ((Finset.sum_congr rfl fun i _ => h1 i).trans (map_sum g _ _).symm).trans ?_
    congr 1
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, Module.End.one_apply, smul_add, Finset.sum_add_distrib, hF,
      ← MvPolynomial.smul_eq_C_mul, smul_smul, ← Finset.sum_smul, hv, one_smul]
  have hb := ExponentialOperator.bijective_derivation_add_one (k := K) v
  have : (nabla (pullback F (exponential K)) v : _ → _) =
      g ∘ (∑ i, v i • (pderiv i).toLinearMap + 1 : Module.End K (MvPolynomial σ K)) ∘ g.symm :=
    funext fun x => (congrArg _ (g.apply_symm_apply x).symm).trans (h (g.symm x))
  show Function.Bijective (nabla (pullback F (exponential K)) v)
  rw [this]
  exact g.bijective.comp (hb.comp g.symm.bijective)

/-- A non-zero linear form takes the value one at some vector. -/
theorem exists_vector_eq_one {c : σ → K} (hc : c ≠ 0) : ∃ v : σ → K, ∑ i, v i * c i = 1 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  exact ⟨Pi.single j (c j)⁻¹, by simpa [Pi.single_apply] using inv_mul_cancel₀ hj⟩

end Field

end ExponentialPullback
