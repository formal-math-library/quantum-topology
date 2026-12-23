/-
The homology of an infinite cyclic covering as a module over the Laurent polynomials.
-/
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Canon.Lemmas.TwistedAlexander.Laurent

/-!
# Modules over `ℤ[t, t⁻¹]` given by the homology of an infinite cyclic covering

The homology groups of an infinite cyclic covering are modules over the ring `ℤ[t, t⁻¹]` of
Laurent polynomials, the variable acting as the map induced by a generating covering
transformation.  This file identifies, as modules, abelian groups that carry such a structure
with the standard models in degrees `0` and `1`.

* `LaurentPolynomial.exists_linearEquiv_of_addEquiv`: an isomorphism of abelian groups between
  modules over `ℤ[t, t⁻¹]` that commutes with multiplication by `t` is linear.
* `LaurentPolynomial.nonempty_linearEquiv_quotient_span_T_sub_one`: a module on which `t` acts
  as the identity and whose underlying group is infinite cyclic is `ℤ[t, t⁻¹] / (t - 1)`.
* `Alexander.nonempty_linearEquiv_quotient_of_homology_zero`: the zeroth homology of a path
  connected space, with `t` acting through a self-map, is `ℤ[t, t⁻¹] / (t - 1)`.
* `Alexander.nonempty_linearEquiv_module_of_homology_one`: the first homology of an infinite
  cyclic covering is the Alexander module of the inverse of its monodromy character.
-/

open LaurentPolynomial CategoryTheory

universe u

namespace LaurentPolynomial

variable {M N : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [AddCommGroup N]
  [Module ℤ[T;T⁻¹] N]

/-- An additive map between modules over `ℤ[t, t⁻¹]` that commutes with multiplication by `t`
and by `t⁻¹` commutes with every scalar. -/
private theorem map_smul_of_map_T_smul (f : M →+ N)
    (hf : ∀ x, f ((T 1 : ℤ[T;T⁻¹]) • x) = (T 1 : ℤ[T;T⁻¹]) • f x)
    (hf' : ∀ x, f ((T (-1) : ℤ[T;T⁻¹]) • x) = (T (-1) : ℤ[T;T⁻¹]) • f x)
    (a : ℤ[T;T⁻¹]) (x : M) : f (a • x) = a • f x := by
  have hT : ∀ (n : ℤ) (x : M), f ((T n : ℤ[T;T⁻¹]) • x) = (T n : ℤ[T;T⁻¹]) • f x := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; rw [T_zero, one_smul, one_smul]
    | succ n ih => intro x; rw [T_add, mul_smul, ih, hf, mul_smul]
    | pred n ih =>
      intro x
      rw [sub_eq_add_neg, T_add, mul_smul, ih, hf', mul_smul]
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | C_mul_T n c =>
    have hC : (C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) := (map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) c)
    rw [mul_smul, mul_smul, hC, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, hT]

/-- **An isomorphism of abelian groups between modules over `ℤ[t, t⁻¹]` that commutes with
multiplication by `t` is linear.** -/
theorem exists_linearEquiv_of_addEquiv (f : M ≃+ N)
    (hf : ∀ x, f ((T 1 : ℤ[T;T⁻¹]) • x) = (T 1 : ℤ[T;T⁻¹]) • f x) :
    ∃ g : M ≃ₗ[ℤ[T;T⁻¹]] N, ∀ x, g x = f x := by
  have hf' : ∀ x, f ((T (-1) : ℤ[T;T⁻¹]) • x) = (T (-1) : ℤ[T;T⁻¹]) • f x := by
    intro x
    have h1 : (T 1 : ℤ[T;T⁻¹]) • f ((T (-1) : ℤ[T;T⁻¹]) • x) = f x := by
      rw [← hf, ← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
    rw [← h1, ← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  exact ⟨{ f with map_smul' := map_smul_of_map_T_smul f.toAddMonoidHom hf hf' }, fun _ => rfl⟩

/-- Modulo `t - 1`, every Laurent polynomial with integer coefficients is a constant. -/
private theorem exists_sub_C_mem_span (a : ℤ[T;T⁻¹]) :
    ∃ c : ℤ, a - C c ∈ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])} := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c₁, h₁⟩ := hp
    obtain ⟨c₂, h₂⟩ := hq
    refine ⟨c₁ + c₂, ?_⟩
    have h : p + q - C (c₁ + c₂) = (p - C c₁) + (q - C c₂) := by
      rw [map_add]
      ring
    rw [h]
    exact Ideal.add_mem _ h₁ h₂
  | C_mul_T n c =>
    refine ⟨c, ?_⟩
    have h : (C c * T n - C c : ℤ[T;T⁻¹]) = C c * (T n - 1) := by ring
    rw [h]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_span_singleton.2 (TwistedAlexanderB.T_one_sub_one_dvd n))

/-- **A module over `ℤ[t, t⁻¹]` on which `t` acts as the identity and whose underlying group is
infinite cyclic is `ℤ[t, t⁻¹] / (t - 1)`.** -/
theorem nonempty_linearEquiv_quotient_span_T_sub_one
    (hT : ∀ x : M, (T 1 : ℤ[T;T⁻¹]) • x = x) (θ : M ≃+ ℤ) :
    Nonempty (M ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) := by
  have hspan : ∀ b ∈ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}, ∀ x : M, b • x = 0 := by
    intro b hb x
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hb
    rw [mul_smul, sub_smul, hT, one_smul, sub_self]
  have hconst : ∀ (a : ℤ[T;T⁻¹]) (c : ℤ), a - C c ∈ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])} →
      ∀ x : M, a • x = c • x := by
    intro a c h x
    have h1 : a • x = (a - C c) • x + (C c : ℤ[T;T⁻¹]) • x := by
      rw [← add_smul, sub_add_cancel]
    have hC : (C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) := map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) c
    rw [h1, hspan _ h, zero_add, hC, Int.cast_smul_eq_zsmul]
  let g : M := θ.symm 1
  let L : (ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) →ₗ[ℤ[T;T⁻¹]] M :=
    Submodule.liftQ _ (LinearMap.toSpanSingleton ℤ[T;T⁻¹] M g) fun b hb => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hspan b hb g
  have hL : ∀ a : ℤ[T;T⁻¹], L (Submodule.Quotient.mk a) = a • g := fun a => rfl
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, hc⟩ := exists_sub_C_mem_span a
    rw [hL, hconst a c hc g] at hy
    have h1 : θ (c • g) = c := by
      rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rw [hy, map_zero] at h1
    rw [← h1, map_zero, sub_zero] at hc
    exact (Submodule.Quotient.mk_eq_zero _).2 hc
  have hsurj : Function.Surjective L := by
    intro x
    refine ⟨Submodule.Quotient.mk (C (θ x)), ?_⟩
    have hC : (C (θ x) : ℤ[T;T⁻¹]) = ((θ x : ℤ) : ℤ[T;T⁻¹]) :=
      map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) (θ x)
    rw [hL, hC, Int.cast_smul_eq_zsmul]
    apply θ.injective
    rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  exact ⟨(LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).symm⟩

end LaurentPolynomial

namespace Alexander

open AlgebraicTopology

/-- A continuous map from a path connected space to itself induces the identity on the zeroth
singular homology. -/
private theorem singularHomologyZero_map_self {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (A : ModuleCat.{u} ℤ) (f : C(X, X))
    (z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj A).obj (TopCat.of X)) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj A).map
      (TopCat.ofHom f)).hom z = z := by
  have hsub : Subsingleton (ZerothHomotopy X) :=
    (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
  obtain ⟨v, rfl⟩ := (singularHomologyZeroLinearEquiv.{u, 0, u} A X).symm.surjective z
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single c a =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
    refine (singularHomologyZeroLinearEquiv_symm_single_map.{u, 0, u} A f x a).trans ?_
    congr 2
    exact Subsingleton.elim _ _

variable {M : Type*} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]

/-- **The zeroth homology of an infinite cyclic covering as a module**, in any universe, the
coefficient module being any free module of rank one over the integers. -/
theorem nonempty_linearEquiv_quotient_of_homology_zero_of_linearEquiv {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] {A : ModuleCat.{u} ℤ} (θ : A ≃ₗ[ℤ] ℤ)
    (δ : C(X, X)) (Φ : M ≃+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj A).obj (TopCat.of X))
    (hΦ : ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj A).map (TopCat.ofHom δ)).hom (Φ x)) :
    Nonempty (M ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) := by
  refine LaurentPolynomial.nonempty_linearEquiv_quotient_span_T_sub_one (fun x => ?_)
    (Φ.trans ((singularHomologyZeroLinearEquivOfPathConnected A X).trans θ).toAddEquiv)
  apply Φ.injective
  rw [hΦ, singularHomologyZero_map_self]

/-- **The zeroth homology of an infinite cyclic covering as a module.**  If a module over
`ℤ[t, t⁻¹]` is, as an abelian group, the zeroth singular homology of a path connected space, with
`t` acting as the map induced by a continuous map of the space to itself, then it is
`ℤ[t, t⁻¹] / (t - 1)`. -/
theorem nonempty_linearEquiv_quotient_of_homology_zero {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (δ : C(X, X))
    (Φ : M ≃+ ((singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))
    (hΦ : ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) =
      (((singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom δ)).hom (Φ x)) :
    Nonempty (M ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) := by
  exact nonempty_linearEquiv_quotient_of_homology_zero_of_linearEquiv
    (A := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) δ Φ hΦ

/-- **The first homology of an infinite cyclic covering as a module.**  Let `p : E → X` be a
quotient covering map for an action of the integers on a path connected space `E`, and `e` a
point of `E`.  If a module over `ℤ[t, t⁻¹]` is, as an abelian group, the first singular homology
of `E`, with `t` acting as the map induced by the covering transformation `y ↦ 1 +ᵥ y`, then it
is the Alexander module of the inverse of the monodromy character of the fundamental group of
`X` at `p e`. -/
theorem nonempty_linearEquiv_module_of_homology_one {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ)
    [PathConnectedSpace E] (e : E)
    (Φ : M ≃+ ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E))
    (hΦ : ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) =
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom (Φ x)) :
    Nonempty (M ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module (Hurewicz.monodromyInt hp e)⁻¹
      (surjective_inv (Hurewicz.monodromyInt_surjective hp e))) := by
  obtain ⟨Ψ, hΨ⟩ := exists_addEquiv_homology_vadd hp e
  obtain ⟨g, -⟩ := LaurentPolynomial.exists_linearEquiv_of_addEquiv (Φ.trans Ψ.symm) fun x => by
    change Ψ.symm (Φ ((T 1 : ℤ[T;T⁻¹]) • x)) = (T 1 : ℤ[T;T⁻¹]) • Ψ.symm (Φ x)
    rw [AddEquiv.symm_apply_eq, hΨ, AddEquiv.apply_symm_apply, hΦ]
  exact ⟨g⟩

end Alexander
