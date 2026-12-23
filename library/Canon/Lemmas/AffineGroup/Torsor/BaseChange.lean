/-
Base change and finiteness of affine torsors.
-/
import Canon.Lemmas.AffineGroup.Torsor.Tensor
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Etale.Descent

/-!
# Torsors inherit the properties of the group

A torsor `Spec A → Spec R` under an affine group `Spec H` becomes trivial over `A`, so it is of
finite presentation or smooth when the group is.  Its base change along `R → S` is a torsor.

* `RightComodule.IsAlgebraCoaction.IsTorsor.relShearEquiv`: the trivialisation over `A`.
* `RightComodule.IsAlgebraCoaction.IsTorsor.finitePresentation`,
  `RightComodule.IsAlgebraCoaction.IsTorsor.smooth`: finiteness and smoothness.
* `RightComodule.IsAlgebraCoaction.IsTorsor.bijective_relShear_of_isEquivariant`: a criterion for
  the shear map of an algebra generated over its base by an equivariant image of a torsor.
* `RightComodule.IsAlgebraCoaction.IsTorsor.baseChange`: base change.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace RightComodule.IsAlgebraCoaction.IsTorsor

variable {k H R A : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}

/-- A torsor is trivial over itself: the shear map as an isomorphism of `A`-algebras. -/
def relShearEquiv (h : hP.IsTorsor R) : A ⊗[R] A ≃ₐ[A] A ⊗[k] H :=
  AlgEquiv.ofRingEquiv (f := (AlgEquiv.ofBijective _ h.bijective_relShear).toRingEquiv) fun a ↦ by
    show hP.relShear h.isInvariantOver (a ⊗ₜ 1) = a ⊗ₜ 1
    rw [relShear_tmul, hP.coact_one, mul_one]

/-- A torsor under a group of finite presentation is of finite presentation. -/
theorem finitePresentation (h : hP.IsTorsor R) [Algebra.FinitePresentation k H] :
    Algebra.FinitePresentation R A :=
  have := h.faithfullyFlat
  have : Algebra.FinitePresentation A (A ⊗[R] A) :=
    Algebra.FinitePresentation.equiv h.relShearEquiv.symm
  .of_finitePresentation_tensorProduct_of_faithfullyFlat A

/-- A torsor under a smooth group is smooth. -/
theorem smooth (h : hP.IsTorsor R) [Algebra.Smooth k H] : Algebra.Smooth R A :=
  have := h.faithfullyFlat
  have : Algebra.Smooth A (A ⊗[R] A) := .of_equiv h.relShearEquiv.symm
  .of_smooth_tensorProduct_of_faithfullyFlat A

variable {R' E : Type*} [CommRing R'] [Algebra k R'] [CommRing E] [Algebra k E] [Algebra R' E]
  [IsScalarTower k R' E] {Q : RightComodule k H E}

/-- The shear map over `R'` is bijective when `E` receives an equivariant map from a torsor over
`R → R'` that generates it over `R'`. -/
theorem bijective_relShear_of_isEquivariant (h : hP.IsTorsor R) (hQ : Q.IsAlgebraCoaction)
    (hQR : Q.IsInvariantOver R') (f : A →ₐ[k] E) (hf : P.IsEquivariant Q f.toLinearMap)
    (hbase : ∀ r : R, ∃ r' : R', algebraMap R' E r' = f (algebraMap R A r))
    (hgen : ∀ u v : E →ₐ[k] E ⊗[R'] E, (∀ r', u (algebraMap R' E r') = v (algebraMap R' E r')) →
      u.comp f = v.comp f → u = v) :
    Function.Bijective (hQ.relShear hQR) := by
  let x₀ : E →ₐ[k] E ⊗[R'] E := (Algebra.TensorProduct.includeLeft (S := R')).restrictScalars k
  let y₀ : E →ₐ[k] E ⊗[R'] E :=
    (Algebra.TensorProduct.includeRight (R := R') (A := E)).restrictScalars k
  have hxy₀ : ∀ r', x₀ (algebraMap R' E r') = y₀ (algebraMap R' E r') := fun r' ↦ by
    simp [x₀, y₀, Algebra.TensorProduct.algebraMap_apply]
  have hxy : ∀ r : R, (x₀.comp f) (algebraMap R A r) = (y₀.comp f) (algebraMap R A r) := fun r ↦ by
    obtain ⟨r', hr'⟩ := hbase r
    simpa only [AlgHom.comp_apply, hr'] using hxy₀ r'
  let g := h.translation (x₀.comp f) (y₀.comp f) hxy
  have hact : hQ.act x₀ g = y₀ := by
    refine hgen _ _ (fun r' ↦ (hQ.act_algebraMap hQR x₀ g r').trans (hxy₀ r')) ?_
    rw [hP.act_comp_of_isEquivariant hQ hf, h.act_translation]
  let ψ : E ⊗[k] H →ₐ[k] E ⊗[R'] E :=
    Algebra.TensorProduct.lift x₀ g.ofConv fun _ _ ↦ Commute.all _ _
  let φ : E ⊗[R'] E →ₐ[k] E ⊗[k] H := (hQ.relShear hQR).restrictScalars k
  have hψφ : ψ.comp φ = AlgHom.id k _ := by
    refine algHom_relTensor_ext (fun e ↦ ?_) fun e ↦ ?_
    · simp [ψ, φ, x₀, hQ.coact_one]
    · have := DFunLike.congr_fun hact e
      rw [hQ.act_apply] at this
      simp only [AlgHom.comp_apply, φ, AlgHom.restrictScalars_apply, relShear_tmul,
        ← Algebra.TensorProduct.one_def, one_mul, AlgHom.id_apply]
      exact this
  have hφx : φ.comp x₀ = Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun e ↦ by simp [φ, x₀, hQ.coact_one]
  have hφg : φ.comp g.ofConv = Algebra.TensorProduct.includeRight := by
    refine congrArg WithConv.ofConv
      (a₁ := toConv (φ.comp g.ofConv)) (a₂ := toConv Algebra.TensorProduct.includeRight) ?_
    refine (h.existsUnique_act_eq ((φ.comp x₀).comp f) ((φ.comp y₀).comp f) fun r ↦
      congrArg φ (hxy r)).unique ?_ ?_
    · rw [AlgHom.comp_assoc, ← hP.comp_act, h.act_translation, AlgHom.comp_assoc]
    · rw [← hP.act_comp_of_isEquivariant hQ hf, hφx, ← hQ.algHom_eq_act]
      exact AlgHom.ext fun a ↦ by simp [φ, y₀, ← Algebra.TensorProduct.one_def]
  have hφψ : φ.comp ψ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext' fun e c ↦ ?_
    have e₁ := DFunLike.congr_fun hφx e
    have e₂ := DFunLike.congr_fun hφg c
    simp only [AlgHom.comp_apply] at e₁ e₂
    simp [ψ, e₁, e₂]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, DFunLike.congr_fun hψφ, DFunLike.congr_fun hφψ⟩

omit [IsScalarTower k R' E] [Algebra R' E] [CommRing R'] [Algebra k R'] [CommRing E] [Algebra k E] in
/-- The base change of a torsor is a torsor. -/
theorem baseChange (h : hP.IsTorsor R) (S : Type*) [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] :
    ((isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := S)).isAlgebraCoaction_relTensor
      (fun _ ↦ rfl) hP h.isInvariantOver).IsTorsor S := by
  set hS := isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := S)
  have hS' : (trivialAlgebra k H S).IsInvariantOver R := fun _ ↦ rfl
  have hinv : (hS.relTensor hS' hP h.isInvariantOver).IsInvariantOver S := fun s ↦ by
    show _ = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    exact ((hS.isEquivariant_relIncludeLeft hS' hP h.isInvariantOver).map_mem_invariants
      (m := s) rfl : _)
  have := h.faithfullyFlat
  refine ⟨hinv, inferInstance, h.bijective_relShear_of_isEquivariant _ hinv
    ((Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).restrictScalars k)
    (hS.isEquivariant_relIncludeRight hS' hP h.isInvariantOver)
    (fun r ↦ ⟨algebraMap R S r, by simp [Algebra.TensorProduct.algebraMap_apply]⟩)
    fun u v hu hf ↦ algHom_relTensor_ext (fun s ↦ ?_) fun a ↦ ?_⟩
  · have := hu s
    rwa [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply] at this
  · exact DFunLike.congr_fun hf a

end RightComodule.IsAlgebraCoaction.IsTorsor
