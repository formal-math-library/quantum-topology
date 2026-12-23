import Canon.Lemmas.Lie.CasimirTensorSum
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.DrinfeldCategory.Braiding
import Canon.DrinfeldCategory.Monoidal
import Canon.Lemmas.DrinfeldCategory.Action
import Canon.Lemmas.KZAssociator.Eval
import Canon.Lemmas.LinearAlgebraicGroup.OneParameter
import Canon.Lie.Casimir
import Canon.Lie.KZAssociator
import Canon.LinearAlgebraicGroup.Representation

/-!
# Coefficients of the braiding and of the Knizhnik–Zamolodchikov associativity constraint

This file computes the first coefficients of the braiding `flip ∘ exp(ℏ t / 2)` and of the
associativity constraint of the Knizhnik–Zamolodchikov associator on topologically free modules
of a Lie algebra, in terms of the action of the tensor `t`.

* The Casimir tensor of an invariant form is invariant, and it is `∑ i, e' i ⊗ e i` for a basis
  `e` and a family `e'` dual to it with respect to the form.
* On modules with an action constant in `ℏ`, the braiding of an invariant tensor `t` has the
  coefficient `flip ∘ T ^ N / (2 ^ N N!)` at `ℏ ^ N`, where `T` is the action of `t`.
* The associativity constraint of the Knizhnik–Zamolodchikov associator of an invariant tensor
  is the reassociation modulo `ℏ²`, and its coefficient of `ℏ²` is `[T₁₂, T₂₃] / 24` after the
  reassociation.
* For the group `GL n ℂ` with the trace form, the Casimir tensor is `∑ i j, E j i ⊗ E i j`; it
  acts on the tensor square of the column vectors by the exchange of the two factors.  So the
  braiding of `c t` has the coefficient `(c / 2) ^ N / N!` times the exchange (`N` even) or the
  identity (`N` odd) at `ℏ ^ N`, and the associativity constraint of `c t` sends `(u ⊗ v) ⊗ w`
  to `(c² / 24) (w ⊗ (u ⊗ v) - v ⊗ (w ⊗ u))` in degree two.
* The standard representation of a subgroup of `GL n ℂ` is rational, with differential the
  action of the matrices of the Lie algebra on column vectors.
-/

universe u

open scoped TensorProduct Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

section Generators

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
variable (X Y Z : TopologicallyFreeLieModule k g)

theorem constantCoeff_mapAlgHom {A B : Type*} [Semiring A] [Semiring B] [Algebra k A]
    [Algebra k B] (φ : A →ₐ[k] B) (s : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.mapAlgHom φ s) = φ (PowerSeries.constantCoeff s) := by
  rw [PowerSeries.mapAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

/-- The constant term of the action of `(a ⊗ b)₁₂` on `(V ⊗ W)[[ℏ]]` is the tensor product of the
constant terms of the actions of `a` on `V` and of `b` on `W`. -/
theorem constantCoeff_act₂_legPair_tmul (a b : g) :
    PowerSeries.constantCoeff (act₂ X Y (legPair k g 2 0 1 (a ⊗ₜ[k] b))) =
      TensorProduct.map (PowerSeries.constantCoeff (X.ρ a))
        (PowerSeries.constantCoeff (Y.ρ b)) := by
  rw [legPair_tmul, map_mul, act₂_legι_zero, act₂_legι_one, map_mul, constantCoeff_mapAlgHom,
    constantCoeff_mapAlgHom]
  exact TensorProduct.ext' fun v w => rfl

/-- The constant term of the action of `(a ⊗ b)₁₂` on `(V ⊗ (W ⊗ Z))[[ℏ]]`. -/
theorem constantCoeff_act₃_legPair_zero_one_tmul (a b : g) :
    PowerSeries.constantCoeff (act₃ X Y Z (legPair k g 3 0 1 (a ⊗ₜ[k] b))) =
      TensorProduct.map (PowerSeries.constantCoeff (X.ρ a))
        ((PowerSeries.constantCoeff (Y.ρ b)).rTensor Z.V) := by
  rw [legPair_tmul, map_mul, act₃_legι_zero, act₃_legι_one, map_mul, constantCoeff_mapAlgHom,
    constantCoeff_mapAlgHom, constantCoeff_mapAlgHom]
  exact TensorProduct.ext' fun u vw => rfl

/-- The constant term of the action of `(a ⊗ b)₂₃` on `(V ⊗ (W ⊗ Z))[[ℏ]]`. -/
theorem constantCoeff_act₃_legPair_one_two_tmul (a b : g) :
    PowerSeries.constantCoeff (act₃ X Y Z (legPair k g 3 1 2 (a ⊗ₜ[k] b))) =
      (TensorProduct.map (PowerSeries.constantCoeff (Y.ρ a))
        (PowerSeries.constantCoeff (Z.ρ b))).lTensor X.V := by
  rw [legPair_tmul, map_mul, act₃_legι_one, act₃_legι_two, map_mul, constantCoeff_mapAlgHom,
    constantCoeff_mapAlgHom, constantCoeff_mapAlgHom, constantCoeff_mapAlgHom, ← map_mul]
  refine TensorProduct.ext' fun u vw => ?_
  change u ⊗ₜ[k] _ = u ⊗ₜ[k] _
  congr 1
  induction vw using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- On modules with actions constant in `ℏ`, the elements `t₁₂` act on `(V ⊗ W)[[ℏ]]` by
constant series. -/
theorem act₂_legPair_eq_C (hX : ∀ x, X.ρ x = PowerSeries.C (PowerSeries.constantCoeff (X.ρ x)))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (PowerSeries.constantCoeff (Y.ρ x))) (t : g ⊗[k] g) :
    act₂ X Y (legPair k g 2 0 1 t) =
      PowerSeries.C (PowerSeries.constantCoeff (act₂ X Y (legPair k g 2 0 1 t))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [legPair_tmul, map_mul, act₂_legι_zero, act₂_legι_one, hX a, hY b,
      PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
      PowerSeries.map_C, ← map_mul, PowerSeries.constantCoeff_C]
  | add s s' hs hs' =>
    rw [map_add, map_add, map_add, map_add, ← hs, ← hs']

end Generators

section Braiding

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]
variable (X Y : TopologicallyFreeLieModule k g)

/-- On modules with actions constant in `ℏ`, the series `exp(ℏ t / 2)` acts on `(V ⊗ W)[[ℏ]]` by
the exponential series of the constant term `T` of the action of `t₁₂`: its coefficient of `ℏ ^ N`
is `T ^ N / (2 ^ N N!)`. -/
theorem coeff_actSeries₂_expHalf
    (hX : ∀ x, X.ρ x = PowerSeries.C (PowerSeries.constantCoeff (X.ρ x)))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (PowerSeries.constantCoeff (Y.ρ x))) (t : g ⊗[k] g)
    (N : ℕ) :
    PowerSeries.coeff N (actSeries₂ X Y (expHalf k g t)) =
      algebraMap ℚ k ((2 ^ N * (N.factorial : ℚ))⁻¹) •
        PowerSeries.constantCoeff (act₂ X Y (legPair k g 2 0 1 t)) ^ N := by
  have key : ∀ i : ℕ, (act₂ X Y).toRingHom (PowerSeries.coeff i (expHalf k g t)) =
      PowerSeries.C (algebraMap ℚ k ((2 ^ i * (i.factorial : ℚ))⁻¹) •
        PowerSeries.constantCoeff (act₂ X Y (legPair k g 2 0 1 t)) ^ i) := by
    intro i
    rw [coeff_expHalf]
    change act₂ X Y (_ • _) = _
    rw [map_smul, map_pow, act₂_legPair_eq_C X Y hX hY t, ← map_pow,
      PowerSeries.constantCoeff_C]
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs
    · rfl
    · rw [smul_zero]
  rw [actSeries₂, PowerSeries.coeff_extend, Finset.sum_eq_single (N, 0)]
  · rw [key, PowerSeries.coeff_zero_C]
  · rintro ⟨i, j⟩ hij hne
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [Finset.mem_antidiagonal, add_zero] at hij
      exact hne (by rw [hij])
    rw [key, PowerSeries.coeff_C, if_neg hj]
  · intro h
    simp at h

/-- On modules with actions constant in `ℏ`, the braiding of an invariant tensor `t` has the
coefficient `flip ∘ T ^ N / (2 ^ N N!)` at `ℏ ^ N`, for the constant term `T` of the action of
`t₁₂`. -/
theorem braidHom_val_apply
    (hX : ∀ x, X.ρ x = PowerSeries.C (PowerSeries.constantCoeff (X.ρ x)))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (PowerSeries.constantCoeff (Y.ρ x))) {t : g ⊗[k] g}
    (ht : ∀ x : g, ⁅x, t⁆ = 0) (N : ℕ) (z : X.V ⊗[k] Y.V) :
    (braidHom k g t X Y).1 N z = TensorProduct.comm k X.V Y.V
      ((algebraMap ℚ k ((2 ^ N * (N.factorial : ℚ))⁻¹) •
        PowerSeries.constantCoeff (act₂ X Y (legPair k g 2 0 1 t)) ^ N) z) := by
  have hb : braidTensor t = t := if_pos ht
  have h2 := congrFun (FormalHom.const_comp (TensorProduct.comm k X.V Y.V).toLinearMap
    (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g t)))) N
  rw [FormalHom.ofSeries_apply, coeff_actSeries₂_expHalf X Y hX hY] at h2
  refine Eq.trans ?_ (LinearMap.congr_fun h2 z)
  change FormalHom.comp (FormalHom.const _)
    (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g (braidTensor t)))) N z = _
  rw [hb]
  rfl

/-- The constant term of the braiding of any tensor is the exchange of the two factors. -/
theorem braidHom_val_zero_apply (t : g ⊗[k] g) (z : X.V ⊗[k] Y.V) :
    (braidHom k g t X Y).1 0 z = TensorProduct.comm k X.V Y.V z := by
  have h1 : PowerSeries.coeff 0 (actSeries₂ X Y (expHalf k g (braidTensor t))) = 1 := by
    rw [actSeries₂, PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_zero_expHalf, map_one, PowerSeries.coeff_zero_one]
  have h2 := congrFun (FormalHom.const_comp (TensorProduct.comm k X.V Y.V).toLinearMap
    (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g (braidTensor t))))) 0
  rw [FormalHom.ofSeries_apply, h1] at h2
  exact LinearMap.congr_fun h2 z

end Braiding

section Associator

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (X Y Z : TopologicallyFreeLieModule ℂ g)

/-- For an invariant tensor the Knizhnik–Zamolodchikov associator is invertible with invariant
coefficients, so that it is the series used for the associativity constraint. -/
theorem assocUnit_kzAssociator {t : g ⊗[ℂ] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    (assocUnit (LieAlgebra.kzAssociator g t) :
      PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g)) =
        LieAlgebra.kzAssociator g t := by
  refine assocUnit_of_isUnit ?_ fun d => ?_
  · rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LieAlgebra.kzAssociator, KZAssociator.coeff_zero_eval_phi]
    exact isUnit_one
  · exact KZAssociator.coeff_eval_phi_mem _
      (Subalgebra.smul_mem _ (legPair_mem_invariants ℂ g 3 0 1 ht) _)
      (Subalgebra.smul_mem _ (legPair_mem_invariants ℂ g 3 1 2 ht) _) d

/-- The coefficient of `ℏ ^ N` of the associativity constraint of the Knizhnik–Zamolodchikov
associator of an invariant tensor: the reassociation followed by the coefficient of the action
of the associator. -/
theorem associator_kzAssociator_hom_val_apply {t : g ⊗[ℂ] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) (N : ℕ)
    (z : (X.V ⊗[ℂ] Y.V) ⊗[ℂ] Z.V) :
    (associator (LieAlgebra.kzAssociator g t) X Y Z).hom.1 N z =
      PowerSeries.coeff N (actSeries₃ X Y Z (LieAlgebra.kzAssociator g t))
        (TensorProduct.assoc ℂ X.V Y.V Z.V z) := by
  change assocSeries _ X Y Z N z = _
  rw [assocSeries, assocUnit_kzAssociator ht, FormalHom.comp_const]
  rfl

/-- The Knizhnik–Zamolodchikov associator acts on `(V ⊗ (W ⊗ Z))[[ℏ]]` by a series with constant
term `1`. -/
theorem coeff_zero_actSeries₃_kzAssociator (t : g ⊗[ℂ] g) :
    PowerSeries.coeff 0 (actSeries₃ X Y Z (LieAlgebra.kzAssociator g t)) = 1 := by
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    LieAlgebra.kzAssociator, KZAssociator.coeff_zero_eval_phi, map_one,
    PowerSeries.coeff_zero_one]

/-- The action of the Knizhnik–Zamolodchikov associator on `(V ⊗ (W ⊗ Z))[[ℏ]]` has no term in
`ℏ`. -/
theorem coeff_one_actSeries₃_kzAssociator (t : g ⊗[ℂ] g) :
    PowerSeries.coeff 1 (actSeries₃ X Y Z (LieAlgebra.kzAssociator g t)) = 0 := by
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, LieAlgebra.kzAssociator,
    KZAssociator.coeff_zero_eval_phi, KZAssociator.coeff_one_eval_phi, map_one, map_zero]
  simp

/-- The coefficient of `ℏ²` of the action of the Knizhnik–Zamolodchikov associator of the
tensor `c t` on `(V ⊗ (W ⊗ Z))[[ℏ]]` is `c² [T₁₂, T₂₃] / 24`, for the constant terms `T₁₂` and
`T₂₃` of the actions of `t₁₂` and `t₂₃`. -/
theorem coeff_two_actSeries₃_kzAssociator (c : ℂ) (t : g ⊗[ℂ] g) :
    PowerSeries.coeff 2 (actSeries₃ X Y Z (LieAlgebra.kzAssociator g (c • t))) =
      (c ^ 2 / 24) •
        (PowerSeries.constantCoeff (act₃ X Y Z (legPair ℂ g 3 0 1 t)) *
            PowerSeries.constantCoeff (act₃ X Y Z (legPair ℂ g 3 1 2 t)) -
          PowerSeries.constantCoeff (act₃ X Y Z (legPair ℂ g 3 1 2 t)) *
            PowerSeries.constantCoeff (act₃ X Y Z (legPair ℂ g 3 0 1 t))) := by
  have h2 : PowerSeries.coeff 2 (LieAlgebra.kzAssociator g (c • t)) = (c ^ 2 / 24) •
      (legPair ℂ g 3 0 1 t * legPair ℂ g 3 1 2 t -
        legPair ℂ g 3 1 2 t * legPair ℂ g 3 0 1 t) := by
    rw [LieAlgebra.kzAssociator, KZAssociator.coeff_two_eval_phi, map_smul, map_smul, smul_smul,
      smul_smul, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have h0 : PowerSeries.coeff 0 (LieAlgebra.kzAssociator g (c • t)) = 1 :=
    KZAssociator.coeff_zero_eval_phi _ _
  have h1 : PowerSeries.coeff 1 (LieAlgebra.kzAssociator g (c • t)) = 0 :=
    KZAssociator.coeff_one_eval_phi _ _
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, map_one,
    map_zero]
  have h3 : (act₃ X Y Z).toRingHom ((c ^ 2 / 24) •
      (legPair ℂ g 3 0 1 t * legPair ℂ g 3 1 2 t -
        legPair ℂ g 3 1 2 t * legPair ℂ g 3 0 1 t)) = (c ^ 2 / 24) •
      (act₃ X Y Z (legPair ℂ g 3 0 1 t) * act₃ X Y Z (legPair ℂ g 3 1 2 t) -
        act₃ X Y Z (legPair ℂ g 3 1 2 t) * act₃ X Y Z (legPair ℂ g 3 0 1 t)) := by
    change act₃ X Y Z _ = _
    rw [map_smul, map_sub, map_mul, map_mul]
  rw [h3]
  simp [PowerSeries.coeff_one]

/-- The associativity constraint of the Knizhnik–Zamolodchikov associator of an invariant
tensor is the reassociation modulo `ℏ`. -/
theorem associator_kzAssociator_hom_val_zero_apply {t : g ⊗[ℂ] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (z : (X.V ⊗[ℂ] Y.V) ⊗[ℂ] Z.V) :
    (associator (LieAlgebra.kzAssociator g t) X Y Z).hom.1 0 z =
      TensorProduct.assoc ℂ X.V Y.V Z.V z := by
  rw [associator_kzAssociator_hom_val_apply X Y Z ht, coeff_zero_actSeries₃_kzAssociator]
  rfl

/-- The associativity constraint of the Knizhnik–Zamolodchikov associator of an invariant
tensor has no term in `ℏ`. -/
theorem associator_kzAssociator_hom_val_one_apply {t : g ⊗[ℂ] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (z : (X.V ⊗[ℂ] Y.V) ⊗[ℂ] Z.V) :
    (associator (LieAlgebra.kzAssociator g t) X Y Z).hom.1 1 z = 0 := by
  rw [associator_kzAssociator_hom_val_apply X Y Z ht, coeff_one_actSeries₃_kzAssociator]
  rfl

end Associator

section OfLieHom

attribute [local instance] LieAlgebra.ofAssociativeAlgebra

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The homomorphism of algebras sending an element to the constant series. -/
private noncomputable def constAlgHom (E : Type u) [Ring E] [Algebra k E] :
    E →ₐ[k] PowerSeries E :=
  { (PowerSeries.C : E →+* PowerSeries E) with
    commutes' := fun c => (PowerSeries.algebraMap_apply (R := k) (A := E) (r := c)).symm }

/-- The topologically free module `V[[ℏ]]` on which the Lie algebra `g` acts through a
representation `r` on the free module `V`, constantly in `ℏ`. -/
noncomputable def ofLieHom {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V]
    (r : g →ₗ⁅k⁆ Module.End k V) : TopologicallyFreeLieModule k g :=
  ofFormalAction V ((constAlgHom (Module.End k V)).toLieHom.comp r)

theorem ofLieHom_ρ {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V]
    (r : g →ₗ⁅k⁆ Module.End k V) (x : g) : (ofLieHom r).ρ x = PowerSeries.C (r x) :=
  ρ_ofFormalAction_apply V ((constAlgHom (Module.End k V)).toLieHom.comp r) x

theorem constantCoeff_ofLieHom_ρ {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V]
    (r : g →ₗ⁅k⁆ Module.End k V) (x : g) :
    PowerSeries.constantCoeff ((ofLieHom r).ρ x) = r x :=
  (congrArg PowerSeries.constantCoeff (ofLieHom_ρ r x)).trans (PowerSeries.constantCoeff_C (r x))

/-- The action of `ofLieHom r` is constant in `ℏ`. -/
theorem ofLieHom_ρ_eq_C_constantCoeff {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Free k V] (r : g →ₗ⁅k⁆ Module.End k V) (x : g) :
    (ofLieHom r).ρ x = PowerSeries.C (PowerSeries.constantCoeff ((ofLieHom r).ρ x)) :=
  (ofLieHom_ρ r x).trans (congrArg PowerSeries.C (constantCoeff_ofLieHom_ρ r x).symm)

end OfLieHom

end TopologicallyFreeLieModule

namespace LinearAlgebraicGroup

open UniversalEnvelopingAlgebra Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

section TraceForm

/-- The matrix unit `E i j`, as an element of the Lie algebra of the whole group `GL n ℂ`. -/
def lieAlgebraSingle (hG : G = ⊤) (i j : n) : lieAlgebra G :=
  ⟨Matrix.single i j 1, mem_lieAlgebra_of_eq_top hG _⟩

/-- The Lie algebra of the whole group `GL n ℂ` is the space of all matrices. -/
def lieAlgebraEquivOfEqTop (hG : G = ⊤) : Matrix n n ℂ ≃ₗ[ℂ] lieAlgebra G where
  toFun A := ⟨A, mem_lieAlgebra_of_eq_top hG A⟩
  invFun A := A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}

theorem traceForm_lieAlgebraSingle (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (x : lieAlgebra G) (i j : n) : κ x (lieAlgebraSingle hG i j) = (x : Matrix n n ℂ) j i := by
  rw [hκ]
  simp [lieAlgebraSingle, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- The trace form on the Lie algebra of `GL n ℂ` induces a bijection onto the dual. -/
theorem bijective_of_traceForm (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ))) :
    Function.Bijective κ := by
  have hinj : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    ext i j
    have h := traceForm_lieAlgebraSingle hG hκ x j i
    rw [hx] at h
    exact h.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 hinj⟩

/-- The trace form on a Lie algebra of matrices is invariant. -/
theorem lieInvariant_of_traceForm
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ))) :
    κ.lieInvariant (lieAlgebra G) := by
  intro x y z
  rw [hκ, hκ, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, Ring.lie_def, Ring.lie_def,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The Casimir tensor of the trace form on the Lie algebra of `GL n ℂ` is
`∑ i j, E j i ⊗ E i j`. -/
theorem casimirTensor_of_traceForm (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ))) :
    LieAlgebra.casimirTensor κ =
      ∑ p : n × n, lieAlgebraSingle hG p.2 p.1 ⊗ₜ[ℂ] lieAlgebraSingle hG p.1 p.2 := by
  have h := LieAlgebra.casimirTensor_eq_sum_tmul κ (bijective_of_traceForm hG hκ)
    ((Matrix.stdBasis ℂ n n).map (lieAlgebraEquivOfEqTop hG))
    (fun p => lieAlgebraSingle hG p.2 p.1) (fun p q => by
      rw [Module.Basis.map_apply, Matrix.stdBasis_eq_single, hκ]
      change Matrix.trace (Matrix.single p.2 p.1 (1 : ℂ) * Matrix.single q.1 q.2 (1 : ℂ)) = _
      rcases p with ⟨i, j⟩
      rcases q with ⟨i', j'⟩
      simp only [Prod.mk.injEq]
      by_cases h1 : i = i'
      · subst h1
        by_cases h2 : j = j'
        · subst h2
          simp
        · simp [h2, Matrix.trace_single_eq_of_ne _ _ _ h2]
      · simp [h1, Matrix.single_mul_single_of_ne _ _ _ _ h1])
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Module.Basis.map_apply, Matrix.stdBasis_eq_single]
  rfl

end TraceForm

section Flip

variable {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
variable (X : TopologicallyFreeLieModule ℂ (lieAlgebra G)) (e : X.V ≃ₗ[ℂ] (n → ℂ))

/-- On a module of the Lie algebra of `GL n ℂ` whose constant terms are the column vectors with
the action of matrices, the tensor `∑ i j, E j i ⊗ E i j` exchanges the two factors of a tensor
product of two vectors. -/
theorem sum_lieAlgebraSingle_tmul (hG : G = ⊤)
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v) (u v : X.V) :
    ∑ p : n × n, PowerSeries.constantCoeff (X.ρ (lieAlgebraSingle hG p.2 p.1)) u ⊗ₜ[ℂ]
        PowerSeries.constantCoeff (X.ρ (lieAlgebraSingle hG p.1 p.2)) v = v ⊗ₜ[ℂ] u := by
  have hf : ∀ w : X.V, w = ∑ i, e w i • e.symm (Pi.single i 1) := fun w => by
    apply e.injective
    rw [map_sum]
    simp_rw [map_smul, e.apply_symm_apply]
    exact pi_eq_sum_univ' (e w)
  have hact : ∀ (i j : n) (w : X.V), PowerSeries.constantCoeff (X.ρ (lieAlgebraSingle hG j i)) w =
      e w i • e.symm (Pi.single j 1) := by
    intro i j w
    apply e.injective
    rw [hS, map_smul, e.apply_symm_apply]
    change Matrix.single j i (1 : ℂ) *ᵥ e w = _
    rw [Matrix.single_mulVec]
    ext l
    by_cases hl : l = j
    · subst hl
      simp
    · simp [hl]
  rw [Fintype.sum_prod_type]
  simp_rw [hact]
  conv_rhs => rw [hf v, hf u]
  rw [TensorProduct.sum_tmul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]

/-- The Casimir tensor of the trace form acts on the tensor square of the column vectors by
the exchange of the two factors. -/
theorem constantCoeff_act₂_casimirTensor_apply (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v) (u v : X.V) :
    PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₂ X X
      (legPair ℂ (lieAlgebra G) 2 0 1 (LieAlgebra.casimirTensor κ))) (u ⊗ₜ[ℂ] v) =
        v ⊗ₜ[ℂ] u := by
  rw [casimirTensor_of_traceForm hG hκ, map_sum, map_sum, map_sum, LinearMap.sum_apply]
  simp_rw [TopologicallyFreeLieModule.constantCoeff_act₂_legPair_tmul, TensorProduct.map_tmul]
  exact sum_lieAlgebraSingle_tmul X e hG hS u v

/-- The element `t₁₂` of the Casimir tensor of the trace form exchanges the first two factors
of the tensor cube of the column vectors. -/
theorem constantCoeff_act₃_zero_one_casimirTensor_apply (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v) (u v w : X.V) :
    PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
      (legPair ℂ (lieAlgebra G) 3 0 1 (LieAlgebra.casimirTensor κ))) (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
        v ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] w) := by
  rw [casimirTensor_of_traceForm hG hκ, map_sum, map_sum, map_sum, LinearMap.sum_apply]
  simp_rw [TopologicallyFreeLieModule.constantCoeff_act₃_legPair_zero_one_tmul,
    TensorProduct.map_tmul, LinearMap.rTensor_tmul]
  have h := congrArg (fun s => TensorProduct.assoc ℂ X.V X.V X.V (s ⊗ₜ[ℂ] w))
    (sum_lieAlgebraSingle_tmul X e hG hS u v)
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul] at h
  exact h

/-- The element `t₂₃` of the Casimir tensor of the trace form exchanges the last two factors
of the tensor cube of the column vectors. -/
theorem constantCoeff_act₃_one_two_casimirTensor_apply (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v) (u v w : X.V) :
    PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
      (legPair ℂ (lieAlgebra G) 3 1 2 (LieAlgebra.casimirTensor κ))) (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
        u ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] v) := by
  rw [casimirTensor_of_traceForm hG hκ, map_sum, map_sum, map_sum, LinearMap.sum_apply]
  simp_rw [TopologicallyFreeLieModule.constantCoeff_act₃_legPair_one_two_tmul,
    LinearMap.lTensor_tmul, TensorProduct.map_tmul]
  rw [← TensorProduct.tmul_sum, sum_lieAlgebraSingle_tmul X e hG hS v w]

/-- The multiples of the Casimir tensor of the trace form are invariant. -/
theorem lie_nsmul_casimirTensor_of_traceForm
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (c : ℕ) (x : lieAlgebra G) : ⁅x, c • LieAlgebra.casimirTensor κ⁆ = 0 := by
  rw [lie_nsmul, LieAlgebra.lie_casimirTensor_of_lieInvariant κ (lieInvariant_of_traceForm hκ),
    smul_zero]

/-- The braiding of the tensor `c t`, for the Casimir tensor `t` of the trace form of `GL n ℂ`,
on the tensor square of the column vectors: the coefficient of `ℏ ^ N` is `(c / 2) ^ N / N!`
times the exchange of the two factors for even `N` and times the identity for odd `N`. -/
theorem braidHom_nsmul_casimirTensor_apply (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hc : ∀ A, X.ρ A = PowerSeries.C (PowerSeries.constantCoeff (X.ρ A)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    (c N : ℕ) (u v : X.V) :
    (TopologicallyFreeLieModule.braidHom ℂ (lieAlgebra G) (c • LieAlgebra.casimirTensor κ)
        X X).1 N (u ⊗ₜ[ℂ] v) =
      ((c : ℂ) ^ N / (2 ^ N * (N.factorial : ℂ))) •
        (if Even N then v ⊗ₜ[ℂ] u else u ⊗ₜ[ℂ] v) := by
  have hT : PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₂ X X
      (legPair ℂ (lieAlgebra G) 2 0 1 (c • LieAlgebra.casimirTensor κ))) =
      (c : ℂ) • PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₂ X X
        (legPair ℂ (lieAlgebra G) 2 0 1 (LieAlgebra.casimirTensor κ))) := by
    rw [map_nsmul, map_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  have hpow : ∀ (N : ℕ) (u v : X.V),
      (PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₂ X X
        (legPair ℂ (lieAlgebra G) 2 0 1 (c • LieAlgebra.casimirTensor κ))) ^ N) (u ⊗ₜ[ℂ] v) =
      (c : ℂ) ^ N • (if Even N then u ⊗ₜ[ℂ] v else v ⊗ₜ[ℂ] u) := by
    intro N
    induction N with
    | zero =>
      intro u v
      simp
    | succ N ih =>
      intro u v
      rw [pow_succ, Module.End.mul_apply, hT, LinearMap.smul_apply,
        constantCoeff_act₂_casimirTensor_apply X e hG hκ hS, map_smul, ← hT, ih, smul_smul,
        ← pow_succ']
      congr 1
      by_cases hN : Even N
      · rw [if_pos hN, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hN)]
      · rw [if_neg hN, if_pos (by rw [Nat.even_add_one]; exact hN)]
  refine (TopologicallyFreeLieModule.braidHom_val_apply X X hc hc
    (lie_nsmul_casimirTensor_of_traceForm hκ c) N (u ⊗ₜ[ℂ] v)).trans ?_
  rw [LinearMap.smul_apply, hpow, map_smul, map_smul, smul_smul]
  congr 1
  · rw [map_inv₀, map_mul, map_pow, map_natCast]
    simp [div_eq_mul_inv, mul_comm]
  · split_ifs <;> rfl

/-- The coefficient of `ℏ²` of the action of the Knizhnik–Zamolodchikov associator of the tensor
`c t`, for the Casimir tensor `t` of the trace form of `GL n ℂ`, on the tensor cube of the column
vectors. -/
theorem coeff_two_actSeries₃_kzAssociator_casimirTensor_apply (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    (c : ℂ) (u v w : X.V) :
    PowerSeries.coeff 2 (TopologicallyFreeLieModule.actSeries₃ X X X
        (LieAlgebra.kzAssociator (lieAlgebra G) (c • LieAlgebra.casimirTensor κ)))
        (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
      (c ^ 2 / 24) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v) - v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u)) := by
  have hP01 := constantCoeff_act₃_zero_one_casimirTensor_apply X e hG hκ hS
  have hP12 := constantCoeff_act₃_one_two_casimirTensor_apply X e hG hκ hS
  rw [TopologicallyFreeLieModule.coeff_two_actSeries₃_kzAssociator]
  generalize PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
    (legPair ℂ (lieAlgebra G) 3 0 1 (LieAlgebra.casimirTensor κ))) = P01 at hP01 ⊢
  generalize PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
    (legPair ℂ (lieAlgebra G) 3 1 2 (LieAlgebra.casimirTensor κ))) = P12 at hP12 ⊢
  rw [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    hP12, hP01, hP01, hP12]

/-- The associativity constraint of the Knizhnik–Zamolodchikov associator of the tensor `c t`,
for the Casimir tensor `t` of the trace form of `GL n ℂ`, on the tensor cube of the column
vectors: its coefficient of `ℏ²` sends `(u ⊗ v) ⊗ w` to
`(c² / 24) (w ⊗ (u ⊗ v) - v ⊗ (w ⊗ u))`. -/
theorem associator_kzAssociator_nsmul_casimirTensor_apply (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    (c : ℕ) (u v w : X.V) :
    (TopologicallyFreeLieModule.associator (LieAlgebra.kzAssociator (lieAlgebra G)
        (c • LieAlgebra.casimirTensor κ)) X X X).hom.1 2 ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      ((c : ℂ) ^ 2 / 24) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v) - v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u)) := by
  refine (TopologicallyFreeLieModule.associator_kzAssociator_hom_val_apply X X X
    (lie_nsmul_casimirTensor_of_traceForm hκ c) 2 ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w)).trans ?_
  rw [TensorProduct.assoc_tmul, ← Nat.cast_smul_eq_nsmul ℂ c (LieAlgebra.casimirTensor κ)]
  exact coeff_two_actSeries₃_kzAssociator_casimirTensor_apply X e hG hκ hS c u v w

end Flip

section StandardModule

attribute [local instance] LieAlgebra.ofAssociativeAlgebra

variable (G)

/-- The standard representation of a subgroup `G` of `GL n ℂ` on the space of column vectors: a
matrix of `G` acts by multiplication. -/
def standardRep : Representation ℂ G (n → ℂ) where
  toFun g := Matrix.toLin' ((g : GL n ℂ) : Matrix n n ℂ)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The standard representation is rational: its matrix coefficients are linear combinations of
the matrix entries. -/
theorem isRational_standardRep : IsRational G (standardRep G) := by
  intro v φ
  refine ⟨∑ i, ∑ j, ((v j * φ (fun k => if i = k then 1 else 0)) •
    (fun g : GL n ℂ => (g : Matrix n n ℂ) i j)), ?_, fun g => ?_⟩
  · have hentry : ∀ i j : n, (fun g : GL n ℂ => (g : Matrix n n ℂ) i j) ∈ regularFunctions n ℂ :=
      fun i j => Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
    exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (hentry i j) _
  · rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp only [standardRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The action of the Lie algebra of `G` on column vectors, a representation of this Lie
algebra. -/
noncomputable def standardAction : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).toAlgHom.toLieHom.comp
    (lieAlgebra G).incl

theorem standardAction_apply (A : lieAlgebra G) :
    standardAction G A = Matrix.toLin' (A : Matrix n n ℂ) :=
  rfl

/-- The differential of the standard representation is the action of the matrices of the Lie
algebra on column vectors. -/
theorem isDifferential_standardRep :
    IsDifferential G (standardRep G) fun A => standardAction G A := by
  intro A γ hγ v φ
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (A : Matrix n n ℂ)))
      (A : Matrix n n ℂ) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (A : Matrix n n ℂ) (0 : ℝ)
  have h := (((LinearMap.toContinuousLinearMap (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ
    (Matrix.toLin' : Matrix n n ℂ ≃ₗ[ℂ] _).toLinearMap)).restrictScalars ℝ).hasFDerivAt
      ).comp_hasDerivAt (0 : ℝ) hexp
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [standardRep, hγ t]

/-- A rational representation of `G` of finite dimension with a differential `r` that is a
representation of the Lie algebra gives the module `V[[ℏ]]` with the action through `r`: its
space of constant terms has finite dimension, its action is constant in `ℏ`, and its constant
terms are the differential of a rational representation. -/
theorem ofLieHom_spec {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (R : Representation ℂ G V) (r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (hR : IsRational G R)
    (hr : IsDifferential G R r) :
    Module.Finite ℂ (TopologicallyFreeLieModule.ofLieHom r).V ∧
      (∀ A, (TopologicallyFreeLieModule.ofLieHom r).ρ A = PowerSeries.C
        (PowerSeries.constantCoeff ((TopologicallyFreeLieModule.ofLieHom r).ρ A))) ∧
      ∃ R' : Representation ℂ G (TopologicallyFreeLieModule.ofLieHom r).V, IsRational G R' ∧
        IsDifferential G R' fun A =>
          PowerSeries.constantCoeff ((TopologicallyFreeLieModule.ofLieHom r).ρ A) := by
  have h : (fun A : lieAlgebra G => PowerSeries.constantCoeff
      ((TopologicallyFreeLieModule.ofLieHom r).ρ A)) = fun A => r A :=
    funext fun A => TopologicallyFreeLieModule.constantCoeff_ofLieHom_ρ r A
  exact ⟨inferInstanceAs (Module.Finite ℂ V), fun A =>
    TopologicallyFreeLieModule.ofLieHom_ρ_eq_C_constantCoeff r A, R, hR,
    (congrArg (IsDifferential G R) h).mpr hr⟩

/-- The trace form `⟨x, y⟩ = tr (x y)` on the Lie algebra of a group of matrices. -/
noncomputable def traceForm : LinearMap.BilinForm ℂ (lieAlgebra G) :=
  ((LinearMap.mul ℂ (Matrix n n ℂ)).compr₂ (Matrix.traceLinearMap n ℂ ℂ)).compl₁₂
    (lieAlgebra G).toSubmodule.subtype (lieAlgebra G).toSubmodule.subtype

theorem traceForm_apply (x y : lieAlgebra G) :
    traceForm G x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)) :=
  rfl

/-- On the module of column vectors the constant term of the action of a matrix of the Lie
algebra is the multiplication by this matrix. -/
theorem constantCoeff_ofLieHom_standardAction_apply (A : lieAlgebra G) (v : n → ℂ) :
    PowerSeries.constantCoeff ((TopologicallyFreeLieModule.ofLieHom (standardAction G)).ρ A) v =
      (A : Matrix n n ℂ) *ᵥ v :=
  (LinearMap.congr_fun (TopologicallyFreeLieModule.constantCoeff_ofLieHom_ρ (standardAction G) A)
    v).trans (Matrix.toLin'_apply _ _)

/-- For the standard representation of `GL 2 ℂ` and the trace form, the coefficient of `ℏ²` of
the associativity constraint of the Knizhnik–Zamolodchikov associator of `c t` is not the one of
`2 t`, unless `c² = 4`. -/
theorem exists_associator_standard_ne (c : ℕ) (hc : (c : ℂ) ^ 2 / 24 ≠ 1 / 6) :
    ∃ u v w : Fin 2 → ℂ,
      (TopologicallyFreeLieModule.associator
        (LieAlgebra.kzAssociator (lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)))
          (c • LieAlgebra.casimirTensor (traceForm (⊤ : Subgroup (GL (Fin 2) ℂ)))))
        (TopologicallyFreeLieModule.ofLieHom (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ))))
        (TopologicallyFreeLieModule.ofLieHom (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ))))
        (TopologicallyFreeLieModule.ofLieHom (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ))))).hom.1
          2 ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) ≠
        (1 / 6 : ℂ) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v) - v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u)) := by
  refine ⟨Pi.single 0 1, Pi.single 0 1, Pi.single 1 1, fun h => ?_⟩
  have hD : (Pi.single 1 1 ⊗ₜ[ℂ] (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) -
      Pi.single 0 1 ⊗ₜ[ℂ] (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1) :
        (Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) ≠ 0 := by
    intro h0
    have h2 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 1)
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 0))) h0
    simp at h2
  have h1 := associator_kzAssociator_nsmul_casimirTensor_apply
    (TopologicallyFreeLieModule.ofLieHom (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ))))
    (LinearEquiv.refl ℂ (Fin 2 → ℂ)) rfl (traceForm_apply _)
    (constantCoeff_ofLieHom_standardAction_apply _) c (Pi.single 0 1) (Pi.single 0 1)
    (Pi.single 1 1)
  exact hc (smul_left_injective ℂ hD (h1.symm.trans h))

/-- For the standard representation of `GL 2 ℂ` and the trace form, the coefficient of `ℏ` of
the braiding of `c t` is not the one of `2 t`, unless `c = 2`. -/
theorem exists_braidHom_standard_ne (c : ℕ) (hc : (c : ℂ) ≠ 2) :
    ∃ u v : Fin 2 → ℂ,
      (TopologicallyFreeLieModule.braidHom ℂ (lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)))
        (c • LieAlgebra.casimirTensor (traceForm (⊤ : Subgroup (GL (Fin 2) ℂ))))
        (TopologicallyFreeLieModule.ofLieHom (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ))))
        (TopologicallyFreeLieModule.ofLieHom (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ))))).1
          1 (u ⊗ₜ[ℂ] v) ≠
        ((Nat.factorial 1 : ℕ) : ℂ)⁻¹ • (if Even 1 then v ⊗ₜ[ℂ] u else u ⊗ₜ[ℂ] v) := by
  refine ⟨Pi.single 0 1, Pi.single 0 1, fun h => ?_⟩
  have hD : (if Even 1 then (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)
      else (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) ≠ 0 := by
    intro h0
    have h2 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 0)
      (LinearMap.proj 0)) h0
    simp at h2
  have h1 := braidHom_nsmul_casimirTensor_apply
    (TopologicallyFreeLieModule.ofLieHom (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ))))
    (LinearEquiv.refl ℂ (Fin 2 → ℂ)) rfl (traceForm_apply _)
    (fun A => TopologicallyFreeLieModule.ofLieHom_ρ_eq_C_constantCoeff _ A)
    (constantCoeff_ofLieHom_standardAction_apply _) c 1 (Pi.single 0 1) (Pi.single 0 1)
  have h3 := smul_left_injective ℂ hD (h1.symm.trans h)
  apply hc
  simp at h3
  field_simp at h3
  exact h3

end StandardModule

end LinearAlgebraicGroup
