/-
Adjoint forms as sections of the adjoint bundle.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.AffineGroup.TorsorLifting.Twist

/-!
# Adjoint forms as sections of the adjoint bundle

Let `b` be a basis of the Lie algebra of `G = Spec H` and `c` the matrix with
`ad bⱼ = ∑ bᵢ ⊗ c i j` for the adjoint coaction, for instance the matrix of coefficients of
`adjointComodule`.  A pointed derivation `H → C` is `f ↦ ∑ ξⱼ(f) vⱼ` for a unique
row `v`, and it is an adjoint form exactly when `v` is a row of the matrix `S (c l i)`, that is a
section of the adjoint bundle in the coordinates of `b`.

## Main results

* `RightComodule.adjointFormsEquivRows`: adjoint forms with values in an ideal are the rows with
  entries in the ideal.
* `RightComodule.comp_formOfRow`: naturality along equivariant maps.
* `RightComodule.IsAlgebraCoaction.IsTorsor.adjointFormsEquivEquivariantRows`: for a torsor they
  are the module of equivariant rows.
-/

noncomputable section

open TensorProduct Coalgebra HopfAlgebra

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A form at `g⁻¹ x g` is the antipode of the form at `g x g⁻¹`. -/
theorem lid_rTensor_toForm_inverseConjugation (ξ : PointDerivation k H) (f : H) :
    TensorProduct.lid k H
        ((PointDerivation.toForm k H ξ).rTensor H (inverseConjugation (k := k) f)) =
      antipode k (conjugatedForm ξ f) := by
  rw [inverseConjugation, AlgHom.comp_apply, conjugatedForm_apply]
  induction conjugationAlgHom k H f with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Algebra.FiniteType k H] {n : ℕ} (b : Module.Basis (Fin n) k (PointDerivation k H))

/-- There are functions dual to a basis of the Lie algebra. -/
theorem exists_dual_elements_fin :
    ∃ a : Fin n → H, ∀ i j, PointDerivation.toForm k H (b i) (a j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_dual_elements (b.reindex Equiv.ulift.{u}.symm)
  exact ⟨fun j ↦ a ⟨j⟩, fun i j ↦ by simpa using ha ⟨i⟩ ⟨j⟩⟩

variable {c : Fin n → Fin n → H}

/-- The matrix of the adjoint representation gives the conjugates of the basis forms. -/
theorem conjugatedForm_basis (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) (j : Fin n)
    (f : H) : conjugatedForm (b j) f = ∑ i, PointDerivation.toForm k H (b i) f • c i j := by
  rw [← evalTensor_adjointCoact, hc, map_sum, LinearMap.sum_apply]
  rfl

end HopfAlgebra

namespace RightComodule

variable {k H C : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing C] [Algebra k C]
  [Algebra.FiniteType k H] {n : ℕ} (b : Module.Basis (Fin n) k (PointDerivation k H))
  {c : Fin n → Fin n → H}

/-- The form `f ↦ ∑ ξⱼ(f) vⱼ` of a row. -/
def formOfRow : (Fin n → C) →ₗ[k] H →ₗ[k] C where
  toFun v := ∑ j, (PointDerivation.toForm k H (b j)).smulRight (v j)
  map_add' v w := LinearMap.ext fun f ↦ by simp [Finset.sum_add_distrib]
  map_smul' r v := LinearMap.ext fun f ↦ by simp [Finset.smul_sum, smul_comm r]

omit [Algebra.FiniteType k H] in
/-- The values of the form of a row. -/
theorem formOfRow_apply (v : Fin n → C) (f : H) :
    formOfRow b v f = ∑ j, PointDerivation.toForm k H (b j) f • v j := by
  simp [formOfRow]

omit [Algebra.FiniteType k H] in
/-- The form of a row has the Leibniz rule at the unit. -/
theorem isPointedDerivation_formOfRow (v : Fin n → C) :
    IsAlgebraCoaction.IsPointedDerivation (formOfRow b v) := fun x y ↦ by
  simp only [formOfRow_apply, PointDerivation.toForm_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_comm (counit (R := k) y)]

/-- Every pointed derivation is the form of a row. -/
theorem exists_formOfRow_eq {δ : H →ₗ[k] C} (hδ : IsAlgebraCoaction.IsPointedDerivation δ) :
    ∃ v : Fin n → C, formOfRow b v = δ ∧ ∀ j, v j ∈ Set.range δ := by
  classical
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  refine ⟨fun j ↦ δ (a j), LinearMap.ext fun f ↦ ?_, fun j ↦ ⟨a j, rfl⟩⟩
  refine eq_of_sub_eq_zero ((Module.forall_dual_apply_eq_zero_iff k _).1 fun l ↦ ?_)
  let η : PointDerivation k H := PointDerivation.mk (l ∘ₗ δ) fun x y ↦ by
    simp only [LinearMap.comp_apply, hδ x y, map_add, map_smul, smul_eq_mul]
    ring
  have hη : ∀ g, PointDerivation.toForm k H η g = l (δ g) := fun g ↦ rfl
  have hb : η = ∑ j, l (δ (a j)) • b j := by
    conv_lhs => rw [← b.sum_repr η]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • b j) ?_
    have := congrArg (fun ξ ↦ PointDerivation.toForm k H ξ (a j)) (b.sum_repr η)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ha, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this.trans (hη _)
  have := congrArg (fun ξ ↦ PointDerivation.toForm k H ξ f) hb
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hη] at this
  rw [map_sub, formOfRow_apply, map_sum, this, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A row is determined by its form. -/
theorem formOfRow_injective : Function.Injective (formOfRow (C := C) b) := fun v w h ↦ by
  classical
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  funext i
  simpa [formOfRow_apply, ha, ite_smul] using LinearMap.congr_fun h (a i)

/-- A form is equivariant exactly when its row is one of the contragredient adjoint matrix. -/
theorem coact_formOfRow_iff (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j)
    (Q : RightComodule k H C) (v : Fin n → C) :
    (∀ f, Q.coact (formOfRow b v f) = (formOfRow b v).rTensor H (inverseConjugation f)) ↔
      ∀ j, Q.coact (v j) =
        ∑ i, v i ⊗ₜ[k] antipode k (c j i) := by
  classical
  have key : ∀ f, (formOfRow b v).rTensor H (inverseConjugation f) =
      ∑ j, PointDerivation.toForm k H (b j) f •
        ∑ i, v i ⊗ₜ[k] antipode k (c j i) := fun f ↦ by
    have hsum : ∀ w : H ⊗[k] H, (formOfRow b v).rTensor H w =
        ∑ i, v i ⊗ₜ[k]
          TensorProduct.lid k H ((PointDerivation.toForm k H (b i)).rTensor H w) := fun w ↦ by
      induction w with
      | zero => simp
      | tmul x y => simp [formOfRow_apply, sum_tmul, smul_tmul]
      | add x y hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]
    simp only [hsum, lid_rTensor_toForm_inverseConjugation, conjugatedForm_basis b hc, map_sum,
      map_smul, tmul_sum, tmul_smul, Finset.smul_sum]
    exact Finset.sum_comm
  refine ⟨fun h j ↦ ?_, fun h f ↦ by simp [key, formOfRow_apply, h]⟩
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  have := h (a j)
  rwa [key, formOfRow_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [ha, hi]) (by simp),
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [ha, hi]) (by simp), ha, if_pos rfl, one_smul,
    one_smul] at this

/-- The rows of the contragredient adjoint matrix with entries in an ideal. -/
def adjointRows (c : Fin n → Fin n → H) (Q : RightComodule k H C) (I : Ideal C) :
    Submodule k (Fin n → C) where
  carrier := {v | (∀ j, v j ∈ I) ∧ ∀ j, Q.coact (v j) =
    ∑ i, v i ⊗ₜ[k] antipode k (c j i)}
  zero_mem' := ⟨fun _ ↦ I.zero_mem, fun _ ↦ by simp⟩
  add_mem' := fun {v w} hv hw ↦ ⟨fun j ↦ I.add_mem (hv.1 j) (hw.1 j), fun j ↦ by
    simp [hv.2 j, hw.2 j, add_tmul, Finset.sum_add_distrib]⟩
  smul_mem' := fun r v hv ↦ ⟨fun j ↦ I.smul_of_tower_mem r (hv.1 j), fun j ↦ by
    simp [hv.2 j, Finset.smul_sum, smul_tmul']⟩

/-- The form of an adjoint row is an adjoint form. -/
theorem formOfRow_mem_adjointForms (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) {Q : RightComodule k H C} {I : Ideal C} {v : Fin n → C}
    (hv : v ∈ adjointRows c Q I) : formOfRow b v ∈ adjointForms Q I :=
  ⟨isPointedDerivation_formOfRow b v, fun f ↦ by
    rw [formOfRow_apply]
    exact I.sum_mem fun j _ ↦ I.smul_of_tower_mem _ (hv.1 j),
    (coact_formOfRow_iff b hc Q v).2 hv.2⟩

/-- Adjoint forms with values in an ideal are the rows of the contragredient adjoint matrix with
entries in it. -/
def adjointFormsEquivRows (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) (Q : RightComodule k H C) (I : Ideal C) :
    adjointRows c Q I ≃ₗ[k] adjointForms Q I :=
  LinearEquiv.ofBijective
    ((formOfRow (C := C) b).restrict fun _ ↦ formOfRow_mem_adjointForms b hc)
    ⟨fun _ _ h ↦ Subtype.ext (formOfRow_injective b (congrArg Subtype.val h)), fun δ ↦ by
      obtain ⟨v, hv, hmem⟩ := exists_formOfRow_eq b δ.2.1
      refine ⟨⟨v, fun j ↦ ?_, (coact_formOfRow_iff b hc Q v).1 fun f ↦ by rw [hv]; exact δ.2.2.2 f⟩,
        Subtype.ext hv⟩
      obtain ⟨f, hf⟩ := hmem j
      exact hf ▸ δ.2.2.1 f⟩

/-- The values of the equivalence. -/
@[simp]
theorem coe_adjointFormsEquivRows (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) (Q : RightComodule k H C) (I : Ideal C)
    (v : adjointRows c Q I) :
    (adjointFormsEquivRows b hc Q I v : H →ₗ[k] C) = formOfRow b (v : Fin n → C) :=
  rfl

omit [Algebra.FiniteType k H] in
/-- An equivariant map carries the form of a row to the form of the image of the row. -/
theorem comp_formOfRow {C' : Type u} [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')
    (v : Fin n → C) : φ.toLinearMap ∘ₗ formOfRow b v = formOfRow b (φ ∘ v) :=
  LinearMap.ext fun f ↦ by simp [formOfRow_apply]

namespace IsAlgebraCoaction.IsTorsor

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra R C] [IsScalarTower k R C]
  {P : RightComodule k H C} {hP : P.IsAlgebraCoaction}

/-- For a torsor, adjoint forms are the equivariant rows of the contragredient adjoint matrix,
the sections of the adjoint bundle. -/
def adjointFormsEquivEquivariantRows (h : hP.IsTorsor R)
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) :
    hP.equivariantRows (fun i l ↦ antipode k (c l i))
      h.isInvariantOver ≃ₗ[k] adjointForms P ⊤ :=
  (LinearEquiv.ofEq _ _ (SetLike.ext fun v ↦ by
    rw [Submodule.restrictScalars_mem, mem_equivariantRows]
    exact ⟨fun hv ↦ ⟨fun _ ↦ trivial, hv⟩, fun hv ↦ hv.2⟩) :
    (hP.equivariantRows _ h.isInvariantOver).restrictScalars k ≃ₗ[k] adjointRows c P ⊤).trans
      (adjointFormsEquivRows b hc P ⊤)

/-- The adjoint form of a section is the form of its row. -/
@[simp]
theorem coe_adjointFormsEquivEquivariantRows (h : hP.IsTorsor R)
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j)
    (v : hP.equivariantRows (fun i l ↦ antipode k (c l i)) h.isInvariantOver) :
    (adjointFormsEquivEquivariantRows b h hc v : H →ₗ[k] C) = formOfRow b (v : Fin n → C) :=
  rfl

end IsAlgebraCoaction.IsTorsor

end RightComodule
