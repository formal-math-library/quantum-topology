import Canon.Lemmas.ComplementaryLemmas.GradedModules.Category
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The tensor product of graded modules

Graded modules form a monoidal category, with the tensor product of the modules, in which the
degrees of homogeneous elements add. The functor that forgets the grading respects it.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedModules.GradedMod

variable {R : Type u} [CommRing R] {X Y Z W : GradedMod R}

/-- Two linear maps on a tensor product of graded modules agree as soon as they agree on the
tensors of homogeneous elements. -/
theorem tensor_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : X.carrier ⊗[R] Y.carrier →ₗ[R] M}
    (h : ∀ i j, ∀ v ∈ X.piece i, ∀ w ∈ Y.piece j, f (v ⊗ₜ w) = g (v ⊗ₜ w)) : f = g :=
  TensorProduct.ext (linearMap_ext fun i v hv => linearMap_ext fun j w hw => h i j v hv w hw)

variable (X Y) in
/-- The submodule of the tensor product of two graded modules that is spanned by the tensors of
homogeneous elements whose degrees have the sum `n`. -/
def tensorPiece (n : ℤ) : Submodule R (X.carrier ⊗[R] Y.carrier) :=
  Submodule.span R {t | ∃ i j, i + j = n ∧ ∃ v ∈ X.piece i, ∃ w ∈ Y.piece j, v ⊗ₜ[R] w = t}

/-- The degrees of homogeneous elements add under the tensor product. -/
theorem tmul_mem {i j n : ℤ} (h : i + j = n) {v : X.carrier} (hv : v ∈ X.piece i) {w : Y.carrier}
    (hw : w ∈ Y.piece j) : v ⊗ₜ[R] w ∈ tensorPiece X Y n :=
  Submodule.subset_span ⟨i, j, h, v, hv, w, hw, rfl⟩

/-- A linear map sends the elements of degree `n` of a tensor product into a submodule as soon as it
does so with the tensors of homogeneous elements whose degrees have the sum `n`. -/
theorem apply_mem_of_tmul {M : Type*} [AddCommGroup M] [Module R M] {N : Submodule R M} {n : ℤ}
    (f : X.carrier ⊗[R] Y.carrier →ₗ[R] M)
    (h : ∀ i j, i + j = n → ∀ v ∈ X.piece i, ∀ w ∈ Y.piece j, f (v ⊗ₜ w) ∈ N)
    {t : X.carrier ⊗[R] Y.carrier} (ht : t ∈ tensorPiece X Y n) : f t ∈ N := by
  have hle : tensorPiece X Y n ≤ N.comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, j, hij, v, hv, w, hw, rfl⟩
    exact h i j hij v hv w hw
  exact hle ht

variable (X Y) in
/-- The tensor product of two graded modules is the direct sum of its homogeneous parts. -/
theorem tensorPiece_isInternal : DirectSum.IsInternal (tensorPiece X Y) := by
  let π (n : ℤ) : X.carrier ⊗[R] Y.carrier →ₗ[R] X.carrier ⊗[R] Y.carrier :=
    TensorProduct.lift (X.desc fun i =>
      (TensorProduct.mk R X.carrier Y.carrier).compl₁₂ (X.piece i).subtype (Y.proj (n - i)))
  have hπ (n i : ℤ) (v : X.carrier) (hv : v ∈ X.piece i) (w : Y.carrier) :
      π n (v ⊗ₜ w) = v ⊗ₜ Y.proj (n - i) w := by
    rw [TensorProduct.lift.tmul, desc_of_mem _ hv]
    rfl
  refine isInternal_of_projections π (fun n t ht => ?_) (fun m n h t ht => ?_) ?_
  · refine sub_eq_zero.1 ((Submodule.mem_bot R).1 (apply_mem_of_tmul (π n - LinearMap.id) ?_ ht))
    intro i j hij v hv w hw
    rw [Submodule.mem_bot, LinearMap.sub_apply, hπ n i v hv, LinearMap.id_apply,
      proj_of_mem (by rwa [← hij, add_sub_cancel_left]), sub_self]
  · refine (Submodule.mem_bot R).1 (apply_mem_of_tmul (π n) ?_ ht)
    intro i j hij v hv w hw
    rw [Submodule.mem_bot, hπ n i v hv, proj_of_mem_of_ne (by omega) hw, tmul_zero]
  · have h : (⨆ n, tensorPiece X Y n).mkQ = 0 := tensor_ext fun i j v hv w hw =>
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_iSup_of_mem (i + j) (tmul_mem rfl hv hw))
    rw [← Submodule.ker_mkQ (⨆ n, tensorPiece X Y n), h, LinearMap.ker_zero]

variable (X Y) in
/-- The tensor product of two graded modules. -/
@[simps carrier]
def tensorObj : GradedMod R where
  carrier := X.carrier ⊗ Y.carrier
  piece := tensorPiece X Y
  isInternal := tensorPiece_isInternal X Y

variable (X Y Z) in
/-- The associator of modules preserves the degree. -/
def associator : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoMk (α_ X.carrier Y.carrier Z.carrier)
    (fun n t ht => by
      refine apply_mem_of_tmul (X := tensorObj X Y)
        (TensorProduct.assoc R X.carrier Y.carrier Z.carrier).toLinearMap
        (fun i j hij t ht w hw => ?_) ht
      refine apply_mem_of_tmul ((TensorProduct.assoc R X.carrier Y.carrier Z.carrier).toLinearMap ∘ₗ
        (TensorProduct.mk R (X.carrier ⊗[R] Y.carrier) Z.carrier).flip w)
        (fun a b hab v hv u hu => ?_) ht
      exact tmul_mem (Y := tensorObj Y Z) (j := b + j) (by omega) hv (tmul_mem rfl hu hw))
    (fun n t ht => by
      refine apply_mem_of_tmul (Y := tensorObj Y Z)
        (TensorProduct.assoc R X.carrier Y.carrier Z.carrier).symm.toLinearMap
        (fun i j hij v hv t ht => ?_) ht
      refine apply_mem_of_tmul
        ((TensorProduct.assoc R X.carrier Y.carrier Z.carrier).symm.toLinearMap ∘ₗ
          TensorProduct.mk R X.carrier (Y.carrier ⊗[R] Z.carrier) v)
        (fun a b hab u hu w hw => ?_) ht
      exact tmul_mem (X := tensorObj X Y) (i := i + a) (by omega) (tmul_mem rfl hv hu) hw)

variable (X) in
/-- The left unitor of modules preserves the degree. -/
def leftUnitor : tensorObj (single 0 (𝟙_ _)) X ≅ X :=
  isoMk (λ_ X.carrier)
    (fun n t ht => by
      refine apply_mem_of_tmul (X := single 0 (𝟙_ _)) (TensorProduct.lid R X.carrier).toLinearMap
        (fun i j hij (r : R) hr v hv => ?_) ht
      change r • v ∈ X.piece n
      rcases mem_single.1 hr with rfl | rfl
      · rw [← hij, zero_add]
        exact (X.piece j).smul_mem r hv
      · rw [zero_smul]
        exact (X.piece n).zero_mem)
    (fun n v hv => tmul_mem (X := single 0 (𝟙_ _)) (zero_add n) (mem_single.2 (Or.inl rfl)) hv)

variable (X) in
/-- The right unitor of modules preserves the degree. -/
def rightUnitor : tensorObj X (single 0 (𝟙_ _)) ≅ X :=
  isoMk (ρ_ X.carrier)
    (fun n t ht => by
      refine apply_mem_of_tmul (Y := single 0 (𝟙_ _)) (TensorProduct.rid R X.carrier).toLinearMap
        (fun i j hij v hv (r : R) hr => ?_) ht
      change r • v ∈ X.piece n
      rcases mem_single.1 hr with rfl | rfl
      · rw [← hij, add_zero]
        exact (X.piece i).smul_mem r hv
      · rw [zero_smul]
        exact (X.piece n).zero_mem)
    (fun n v hv => tmul_mem (Y := single 0 (𝟙_ _)) (add_zero n) hv (mem_single.2 (Or.inl rfl)))

instance : MonoidalCategoryStruct (GradedMod R) where
  tensorObj := tensorObj
  tensorUnit := single 0 (𝟙_ _)
  whiskerLeft X _ _ f := ⟨X.carrier ◁ f.toHom, fun _ _ =>
    apply_mem_of_tmul (X.carrier ◁ f.toHom).hom
      fun _ j h _ hv w hw => tmul_mem h hv (f.mem j w hw)⟩
  whiskerRight f Y := ⟨f.toHom ▷ Y.carrier, fun _ _ =>
    apply_mem_of_tmul (f.toHom ▷ Y.carrier).hom
      fun i _ h v hv _ hw => tmul_mem h (f.mem i v hv) hw⟩
  tensorHom f g := ⟨f.toHom ⊗ₘ g.toHom, fun _ _ => apply_mem_of_tmul (f.toHom ⊗ₘ g.toHom).hom
    fun i j h v hv w hw => tmul_mem h (f.mem i v hv) (g.mem j w hw)⟩
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The functor that forgets the grading respects tensor products. -/
def inducingData : Monoidal.InducingFunctorData (forget R) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext (TensorProduct.ext rfl))
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext rfl)

instance : MonoidalCategory (GradedMod R) := Monoidal.induced (forget R) inducingData

instance : (forget R).Monoidal := Monoidal.fromInducedMonoidal (forget R) inducingData

instance : MonoidalPreadditive (GradedMod R) where
  whiskerLeft_zero := hom_ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := hom_ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := hom_ext (MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight _ _ := hom_ext (MonoidalPreadditive.add_whiskerRight _ _)

end ComplementaryLemmas.GradedModules.GradedMod

end
