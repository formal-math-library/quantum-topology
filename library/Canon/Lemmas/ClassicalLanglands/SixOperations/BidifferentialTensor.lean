import Canon.Lemmas.ClassicalLanglands.SixOperations.BidifferentialCoordinates
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.TopForm.Frame

/-!
# Bidifferential operators are pairs of operators

On a smooth scheme over a field of characteristic zero the bidifferential operators are locally the
tensor product `D ⊗_O D` of the differential operators with themselves over the functions, which is
the transfer module of the diagonal.

## Main results

* `ClassicalLanglands.exists_tensor_equiv_bidifferentialOperatorsOn`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens)

/-- The operators on an open as a module over its functions, which multiply from the left. -/
@[instance_reducible]
def functionsModule : Module Γ(X.left, U) (differentialOperatorsOn X U) :=
  Module.compHom _ (mulOn X U)

attribute [local instance] functionsModule

/-- A pair of operators over the functions, as the bidifferential operator `(a, b) ↦ P a * Q b`. -/
def tensorToBidifferential :
    differentialOperatorsOn X U ⊗[Γ(X.left, U)] differentialOperatorsOn X U →+
      Bidifferential X U :=
  TensorProduct.liftAddHom
    { toFun := fun P => ((mulPrecomp U).comp (TensorProduct.mk k _ _ P)).toAddMonoidHom
      map_zero' := by ext1; simp
      map_add' := fun P P' => by ext1; simp } fun f P Q => Bidifferential.ext fun V a b =>
    (mulPrecomp_tmul_apply (f • P) Q V a b).trans (((mul_assoc (restrictSections X V.2 f)
      (P.1 V a) (Q.1 V b)).trans (mul_left_comm _ _ _)).trans
        (mulPrecomp_tmul_apply P (f • Q) V a b).symm)

/-- Constants act as constant functions. -/
theorem operator_smul_eq_algebraMap_smul (r : k) (P : differentialOperatorsOn X U) :
    r • P = algebraMap k Γ(X.left, U) r • P :=
  Subtype.ext (funext fun V => LinearMap.ext fun a => by
    change r • P.1 V a = restrictSections X V.2 (algebraMap k Γ(X.left, U) r) * P.1 V a
    rw [AlgHom.commutes, Algebra.smul_def])

/-- Pairs of operators over `k` as pairs over the functions. -/
def toTensor : BiOperators X U →+
    differentialOperatorsOn X U ⊗[Γ(X.left, U)] differentialOperatorsOn X U :=
  TensorProduct.liftAddHom
    { toFun := fun P => (TensorProduct.mk Γ(X.left, U) _ _ P).toAddMonoidHom
      map_zero' := by ext1; simp
      map_add' := fun P P' => by ext1; simp } fun r P Q =>
    (congrArg (· ⊗ₜ[Γ(X.left, U)] Q) (operator_smul_eq_algebraMap_smul U r P)).trans
      ((smul_tmul (R := Γ(X.left, U)) _ P Q).trans
        (congrArg (P ⊗ₜ[Γ(X.left, U)] ·) (operator_smul_eq_algebraMap_smul U r Q).symm))

variable {U}

theorem toTensor_surjective : Function.Surjective (toTensor U) := fun t => by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, (toTensor U).map_zero⟩
  | tmul P Q => exact ⟨P ⊗ₜ Q, rfl⟩
  | add t t' h h' =>
    obtain ⟨E, rfl⟩ := h
    obtain ⟨E', rfl⟩ := h'
    exact ⟨E + E', (toTensor U).map_add E E'⟩

theorem tensorToBidifferential_toTensor (E : BiOperators X U) :
    tensorToBidifferential U (toTensor U E) = mulPrecomp U E := by
  induction E using TensorProduct.induction_on with
  | zero =>
    exact (congrArg (tensorToBidifferential U) (toTensor U).map_zero).trans
      ((tensorToBidifferential U).map_zero.trans (mulPrecomp U).map_zero.symm)
  | tmul P Q => rfl
  | add E E' h h' =>
    exact (congrArg (tensorToBidifferential U) ((toTensor U).map_add E E')).trans
      (((tensorToBidifferential U).map_add _ _).trans ((congrArg₂ (· + ·) h h').trans
        ((mulPrecomp U).map_add E E').symm))

/-- Functions pass from the first operator to the second one. -/
theorem toTensor_mulOn_mul (f : Γ(X.left, U)) (G : BiOperators X U) :
    toTensor U ((mulOn X U f ⊗ₜ[k] 1) * G) = toTensor U ((1 ⊗ₜ[k] mulOn X U f) * G) := by
  induction G using TensorProduct.induction_on with
  | zero => exact congrArg (toTensor U) ((mul_zero _).trans (mul_zero _).symm)
  | tmul P Q =>
    have h : toTensor U ((f • P) ⊗ₜ[k] Q) = toTensor U (P ⊗ₜ[k] (f • Q)) :=
      smul_tmul (R := Γ(X.left, U)) f P Q
    refine Eq.trans (congrArg (toTensor U) ?_) (h.trans (congrArg (toTensor U) ?_))
    · exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
        (congrArg ((f • P) ⊗ₜ[k] ·) (one_mul Q))
    · exact ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
        (congrArg (· ⊗ₜ[k] (f • Q)) (one_mul P))).symm
  | add G G' h h' =>
    exact (congrArg (toTensor U) (mul_add _ G G')).trans (((toTensor U).map_add _ _).trans
      ((congrArg₂ (· + ·) h h').trans (((toTensor U).map_add _ _).symm.trans
        (congrArg (toTensor U) (mul_add _ G G').symm))))

/-- Combinations of the `f ⊗ 1 - 1 ⊗ f` are zero over the functions. -/
theorem toTensor_add_eq {E : BiOperators X U} (hE : E ∈ diagonalIdeal X U) (F : BiOperators X U) :
    toTensor U (E + F) = toTensor U F := by
  induction hE using AddSubgroup.iSup_induction' generalizing F with
  | hp f E hE =>
    obtain ⟨G, rfl⟩ := hE
    let a : BiOperators X U := mulOn X U f ⊗ₜ[k] 1
    let b : BiOperators X U := 1 ⊗ₜ[k] mulOn X U f
    have h : (a - b) * G + F = a * G + (F - b * G) := by rw [sub_mul]; abel
    exact (congrArg (toTensor U) h).trans (((toTensor U).map_add _ _).trans
      ((congrArg (· + toTensor U (F - b * G)) (toTensor_mulOn_mul f G)).trans
        (((toTensor U).map_add _ _).symm.trans (congrArg (toTensor U) (add_sub_cancel _ _)))))
  | h1 => exact congrArg (toTensor U) (zero_add F)
  | hadd E E' _ _ h h' =>
    exact (congrArg (toTensor U) (add_assoc E E' F)).trans ((h _).trans (h' F))

/-- On an affine open with coordinates the pairs of operators over the functions are the
bidifferential operators. -/
theorem tensorToBidifferential_bijective [CharZero k] (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    Function.Bijective (tensorToBidifferential U) := by
  refine ⟨fun t t' ht => ?_, fun Φ => ?_⟩
  · obtain ⟨E, rfl⟩ := toTensor_surjective t
    obtain ⟨E', rfl⟩ := toTensor_surjective t'
    rw [tensorToBidifferential_toTensor, tensorToBidifferential_toTensor] at ht
    have h0 : mulPrecomp U (E - E') = 0 := ((mulPrecomp U).map_sub E E').trans (sub_eq_zero.2 ht)
    exact (congrArg (toTensor U) (sub_add_cancel E E').symm).trans
      (toTensor_add_eq ((mulPrecomp_eq_zero_iff hU c).1 h0) E')
  · obtain ⟨E, rfl⟩ := mulPrecomp_surjective hU c Φ
    exact ⟨_, tensorToBidifferential_toTensor E⟩

/-- **Bidifferential operators are pairs of operators.**  On a smooth scheme over a field of
characteristic zero every point has arbitrarily small affine neighbourhoods `V` on which the
operators `ClassicalLanglands.bidifferentialOperatorsOn` are the tensor product `D ⊗_O D` of the
differential operators over the functions, which multiply from the left: the pair `P ⊗ Q` is
`(a, b) ↦ P a * Q b`. -/
theorem exists_tensor_equiv_bidifferentialOperatorsOn [CharZero k] [Smooth X.hom] {x : X.left}
    (hx : x ∈ U) : ∃ V ≤ U, x ∈ V ∧ IsAffineOpen V ∧
      ∃ e : differentialOperatorsOn X V ⊗[Γ(X.left, V)] differentialOperatorsOn X V ≃+
          bidifferentialOperatorsOn X V,
        ∀ P Q W a b, (e (P ⊗ₜ Q)).1 W a b = P.1 W a * Q.1 W b := by
  obtain ⟨n, V, hVU, hxV, hV, ⟨c⟩⟩ :=
    SatakeTheory.RankOne.ClassicalLanglands.exists_coordinateChart (X := X) hx
  exact ⟨V, hVU.trans inf_le_left, hxV, hV,
    { Equiv.ofBijective _ (tensorToBidifferential_bijective hV c) with
      map_add' := (tensorToBidifferential V).map_add }, mulPrecomp_tmul_apply⟩

end ClassicalLanglands

end
