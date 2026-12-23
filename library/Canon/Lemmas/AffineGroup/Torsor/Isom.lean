/-
Isomorphisms of affine torsors are represented by an affine scheme.
-/
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.AffineGroup.Torsor.Descent

/-!
# The scheme of isomorphisms of two torsors

Let `Spec A` and `Spec A'` be torsors over `Spec R` under `G = Spec H`.  The invariants `B` of
`A ⊗[R] A'` are the `R`-algebra of isomorphisms of the two torsors: over `A` it becomes the
second torsor, and it is of finite presentation when the group is.

* `RightComodule.IsAlgebraCoaction.IsTorsor.isomAlgebra`: the algebra `B`.
* `RightComodule.IsAlgebraCoaction.IsTorsor.isomTrivialization`: `A ⊗[R] B ≅ A ⊗[R] A'`.
* `RightComodule.IsAlgebraCoaction.IsTorsor.finitePresentation_isomAlgebra`: it is of finite
  presentation.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace RightComodule.IsAlgebraCoaction

variable {k H R A E F : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [CommRing E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
  [CommRing F] [Algebra k F]
  {P : RightComodule k H A} {Q : RightComodule k H E} {W : RightComodule k H F}

/-- An algebra map out of a fibred product of actions is equivariant when it is so on both
factors. -/
theorem isEquivariant_of_relTensor (hP : P.IsAlgebraCoaction) (hPR : P.IsInvariantOver R)
    (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R) (hW : W.IsAlgebraCoaction)
    (f : A ⊗[R] E →ₐ[k] F)
    (ha : P.IsEquivariant W (f.comp
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E).restrictScalars k)).toLinearMap)
    (he : Q.IsEquivariant W (f.comp
      ((Algebra.TensorProduct.includeRight : E →ₐ[R] A ⊗[R] E).restrictScalars k)).toLinearMap) :
    (hP.relTensor hPR hQ hQR).IsEquivariant W f.toLinearMap := by
  have key : (Algebra.TensorProduct.map f (AlgHom.id k H)).comp
      ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k) = hW.algHom.comp f := by
    refine algHom_relTensor_ext (fun a ↦ ?_) fun e ↦ ?_
    · refine Eq.trans ?_ (ha.apply a)
      rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, relTensorAlgHom_tmul_one]
      show f.toLinearMap.rTensor H _ = _
      rw [← LinearMap.rTensor_comp_apply]
      rfl
    · refine Eq.trans ?_ (he.apply e)
      rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, relTensorAlgHom_one_tmul]
      show f.toLinearMap.rTensor H _ = _
      rw [← LinearMap.rTensor_comp_apply]
      rfl
  exact LinearMap.ext fun z ↦ DFunLike.congr_fun key z

omit [Algebra R A] [IsScalarTower k R A] [CommRing R] [Algebra k R] in
/-- The inverse of a bijective equivariant map is equivariant. -/
theorem isEquivariant_symm {e : A ≃ₐ[k] F} (he : P.IsEquivariant W e.toAlgHom.toLinearMap) :
    W.IsEquivariant P e.symm.toAlgHom.toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  have hid : e.symm.toAlgHom.toLinearMap ∘ₗ e.toAlgHom.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  simp only [LinearMap.comp_apply]
  rw [show W.coact (e x) = _ from (he.apply x).symm, ← LinearMap.rTensor_comp_apply, hid,
    LinearMap.rTensor_id, LinearMap.id_apply]
  exact congrArg P.coact (e.symm_apply_apply x).symm

namespace IsTorsor

section Constants

variable (k H R) in
omit [Algebra k R] in
/-- The trivial coaction fixes every base. -/
theorem isInvariantOver_trivialAlgebra (S : Type*) [CommRing S] [Algebra k S] [Algebra R S] :
    (trivialAlgebra k H S).IsInvariantOver R :=
  fun _ ↦ rfl

variable {hP : P.IsAlgebraCoaction}

/-- The diagonal coaction on `A ⊗[R] S` for a constant factor `S`. -/
abbrev constTensor (h : hP.IsTorsor R) (S : Type*) [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] : RightComodule k H (A ⊗[R] S) :=
  hP.relTensor h.isInvariantOver isAlgebraCoaction_trivialAlgebra
    (isInvariantOver_trivialAlgebra k H R S)

end Constants

section Isom

variable {A' : Type*} [CommRing A'] [Algebra k A'] [Algebra R A'] [IsScalarTower k R A']
  {P' : RightComodule k H A'} {hP : P.IsAlgebraCoaction} {hP' : P'.IsAlgebraCoaction}
  (h : hP.IsTorsor R) (h' : hP'.IsTorsor R)

/-- The algebra of isomorphisms of two torsors: the invariants of `A ⊗[R] A'`. -/
def isomAlgebra : Subalgebra R (A ⊗[R] A') :=
  (hP.isAlgebraCoaction_relTensor h.isInvariantOver hP' h'.isInvariantOver).invariantsOver
    (hP.isInvariantOver_relTensor h.isInvariantOver hP' h'.isInvariantOver)

/-- Over `A` the algebra of isomorphisms becomes the second torsor. -/
theorem bijective_isomTrivializationMap :
    Function.Bijective (Algebra.TensorProduct.lift (S := A) Algebra.TensorProduct.includeLeft
      (h.isomAlgebra h').val fun _ _ ↦ Commute.all _ _ :
        A ⊗[R] h.isomAlgebra h' →ₐ[A] A ⊗[R] A') := by
  have hb := h.bijective_liftInvariants
    (hP.isAlgebraCoaction_relTensor h.isInvariantOver hP' h'.isInvariantOver)
    (hP.isInvariantOver_relTensor h.isInvariantOver hP' h'.isInvariantOver)
    Algebra.TensorProduct.includeLeft
    (hP.isEquivariant_relIncludeLeft h.isInvariantOver hP' h'.isInvariantOver)
  exact hb

/-- The trivialisation `A ⊗[R] B ≅ A ⊗[R] A'` of the algebra of isomorphisms `B`. -/
def isomTrivialization : A ⊗[R] h.isomAlgebra h' ≃ₐ[A] A ⊗[R] A' :=
  AlgEquiv.ofBijective _ (h.bijective_isomTrivializationMap h')

/-- The value of the trivialisation on a pure tensor. -/
@[simp]
theorem isomTrivialization_tmul (a : A) (b : h.isomAlgebra h') :
    h.isomTrivialization h' (a ⊗ₜ b) = (a ⊗ₜ 1) * (b : A ⊗[R] A') := by
  rw [isomTrivialization, AlgEquiv.ofBijective_apply, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The algebra of isomorphisms is of finite presentation when the group is. -/
theorem finitePresentation_isomAlgebra [Algebra.FinitePresentation k H] :
    Algebra.FinitePresentation R (h.isomAlgebra h') :=
  have := h.faithfullyFlat
  have := h'.finitePresentation
  have : Algebra.FinitePresentation A (A ⊗[R] h.isomAlgebra h') :=
    Algebra.FinitePresentation.equiv (h.isomTrivialization h').symm
  .of_finitePresentation_tensorProduct_of_faithfullyFlat A

/-- The trivialisation of the algebra of isomorphisms is equivariant. -/
theorem isEquivariant_isomTrivialization :
    (h.constTensor (h.isomAlgebra h')).IsEquivariant
      (hP.relTensor h.isInvariantOver hP' h'.isInvariantOver)
      ((h.isomTrivialization h').restrictScalars k).toAlgHom.toLinearMap := by
  refine hP.isEquivariant_of_relTensor _ isAlgebraCoaction_trivialAlgebra
    (isInvariantOver_trivialAlgebra k H R _)
    (hP.isAlgebraCoaction_relTensor h.isInvariantOver hP' h'.isInvariantOver) _ ?_
    (LinearMap.ext fun b ↦ ?_)
  · have : ((h.isomTrivialization h').restrictScalars k).toAlgHom.comp
        ((Algebra.TensorProduct.includeLeft :
          A →ₐ[R] A ⊗[R] h.isomAlgebra h').restrictScalars k) =
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A').restrictScalars k :=
      AlgHom.ext fun a ↦ (h.isomTrivialization_tmul h' a 1).trans (mul_one _)
    rw [this]
    exact hP.isEquivariant_relIncludeLeft h.isInvariantOver hP' h'.isInvariantOver
  · have hb : h.isomTrivialization h' (1 ⊗ₜ b) = (b : A ⊗[R] A') := by
      rw [isomTrivialization_tmul, ← Algebra.TensorProduct.one_def, one_mul]
    show LinearMap.rTensor H _ (b ⊗ₜ[k] (1 : H)) = _
    rw [LinearMap.rTensor_tmul]
    show h.isomTrivialization h' (1 ⊗ₜ b) ⊗ₜ[k] (1 : H) =
      (hP.relTensor _ hP' _).coact (h.isomTrivialization h' (1 ⊗ₜ b))
    rw [hb]
    exact (mem_invariants.mp b.2).symm

end Isom

end IsTorsor

end RightComodule.IsAlgebraCoaction
