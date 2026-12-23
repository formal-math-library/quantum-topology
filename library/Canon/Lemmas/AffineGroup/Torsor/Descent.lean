/-
Descent along an affine torsor.
-/
import Canon.Lemmas.AffineGroup.Torsor.Tensor
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Descent along a torsor

Let `Spec A → Spec R` be a torsor and `E` a comodule algebra fixing `R` with an equivariant map
`A → E`.  Then `E` is the base change to `A` of its invariants: the map `A ⊗[R] E^G → E` is
bijective.  In particular the invariants of a torsor are its base.

* `RightComodule.IsAlgebraCoaction.invariantsOver`: the invariants as an `R`-algebra.
* `RightComodule.IsAlgebraCoaction.IsTorsor.bijective_liftInvariants`: descent.
* `RightComodule.IsAlgebraCoaction.IsTorsor.mem_range_algebraMap`: the invariants are `R`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace RightComodule.IsAlgebraCoaction

variable {k H R A E : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [CommRing E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
  {P : RightComodule k H A} {Q : RightComodule k H E}

/-- The invariants as an algebra over a fixed ring. -/
def invariantsOver (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R) : Subalgebra R E :=
  AlgHom.equalizer (hQ.relAlgHom hQR) Algebra.TensorProduct.includeLeft

/-- Membership in the invariants over a fixed ring. -/
@[simp]
theorem mem_invariantsOver (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R) {e : E} :
    e ∈ hQ.invariantsOver hQR ↔ e ∈ Q.invariants :=
  Iff.rfl

/-- The map `A ⊗[R] E^G → E` of an equivariant map `A → E`. -/
def liftInvariants (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R) (ι : A →ₐ[R] E) :
    A ⊗[R] hQ.invariantsOver hQR →ₐ[R] E :=
  Algebra.TensorProduct.lift ι (hQ.invariantsOver hQR).val fun _ _ ↦ Commute.all _ _

namespace IsTorsor

variable {hP : P.IsAlgebraCoaction}

/-- Descent along a torsor: an equivariant algebra over it is the base change of its
invariants. -/
theorem bijective_liftInvariants (h : hP.IsTorsor R) (hQ : Q.IsAlgebraCoaction)
    (hQR : Q.IsInvariantOver R) (ι : A →ₐ[R] E)
    (hι : P.IsEquivariant Q (ι.restrictScalars k).toLinearMap) :
    Function.Bijective (hQ.liftInvariants hQR ι) := by
  have := h.faithfullyFlat
  let ιk : A →ₐ[k] E := ι.restrictScalars k
  let x : A →ₐ[k] A ⊗[R] E := (Algebra.TensorProduct.includeLeft (S := R)).restrictScalars k
  let y : E →ₐ[k] A ⊗[R] E :=
    (Algebra.TensorProduct.includeRight (R := R) (A := A)).restrictScalars k
  have hxy : ∀ r : R, (y.comp ιk) (algebraMap R A r) = x (algebraMap R A r) := fun r ↦ by
    simp [x, y, ιk, Algebra.TensorProduct.algebraMap_apply]
  let g := h.translation (y.comp ιk) x hxy
  let σ : E →ₐ[k] A ⊗[R] E := hQ.act y g
  have hσι : σ.comp ιk = x := by
    rw [hP.act_comp_of_isEquivariant hQ hι, h.act_translation]
  let μ : A ⊗[R] E →ₐ[k] E :=
    (Algebra.TensorProduct.lift ι (AlgHom.id R E) fun _ _ ↦ Commute.all _ _).restrictScalars k
  have hμσ : μ.comp σ = AlgHom.id k E := by
    have e₁ : μ.comp y = AlgHom.id k E := AlgHom.ext fun e ↦ by simp [μ, y]
    have e₂ : μ.comp x = ιk := AlgHom.ext fun a ↦ by simp [μ, x, ιk]
    have hg : toConv (μ.comp g.ofConv) = 1 := by
      refine (h.existsUnique_act_eq ιk ιk fun _ ↦ rfl).unique ?_ (hP.act_one ιk)
      have := hP.comp_act μ (y.comp ιk) g
      rw [h.act_translation, e₂, ← AlgHom.comp_assoc, e₁, AlgHom.id_comp] at this
      exact this.symm
    rw [hQ.comp_act, e₁, hg, hQ.act_one]
  let Φ : A ⊗[R] E →ₐ[R] A ⊗[R] (E ⊗[k] H) :=
    Algebra.TensorProduct.map (AlgHom.id R A) (hQ.relAlgHom hQR)
  let J : A ⊗[R] E →ₐ[R] A ⊗[R] (E ⊗[k] H) :=
    Algebra.TensorProduct.map (AlgHom.id R A) Algebra.TensorProduct.includeLeft
  let Φk := Φ.restrictScalars k
  let Jk := J.restrictScalars k
  have hΦσ : Φk.comp σ = Jk.comp σ := by
    let j : E ⊗[k] H →ₐ[k] A ⊗[R] (E ⊗[k] H) :=
      (Algebra.TensorProduct.includeRight (R := R) (A := A)).restrictScalars k
    let g₀ : WithConv (H →ₐ[k] A ⊗[R] (E ⊗[k] H)) :=
      toConv (j.comp Algebra.TensorProduct.includeRight)
    have e₁ : Φk.comp y = hQ.act (Jk.comp y) g₀ := by
      have : Jk.comp y = j.comp Algebra.TensorProduct.includeLeft :=
        AlgHom.ext fun e ↦ by simp [Jk, J, y, j]
      rw [this, show g₀ = toConv (j.comp
        (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] E ⊗[k] H)).ofConv) from rfl,
        ← hQ.comp_act, ← hQ.algHom_eq_act]
      exact AlgHom.ext fun e ↦ by simp [Φk, Φ, y, j]
    have e₂ : Φk.comp x = Jk.comp x :=
      AlgHom.ext fun a ↦ by simp [Φk, Φ, Jk, J, x, hQ.coact_one, Algebra.TensorProduct.one_def]
    have hxy' : ∀ r : R, ((Jk.comp y).comp ιk) (algebraMap R A r) =
        (Jk.comp x) (algebraMap R A r) := fun r ↦ congrArg Jk (hxy r)
    have hg : g₀ * toConv (Φk.comp g.ofConv) = toConv (Jk.comp g.ofConv) := by
      refine (h.existsUnique_act_eq _ _ hxy').unique ?_ ?_
      · rw [← hP.act_act, ← hP.act_comp_of_isEquivariant hQ hι, ← e₁, AlgHom.comp_assoc,
          ← hP.comp_act, h.act_translation, e₂]
      · rw [AlgHom.comp_assoc, ← hP.comp_act, h.act_translation]
    rw [hQ.comp_act, hQ.comp_act, e₁, hQ.act_act, hg]
  let ν : A ⊗[R] hQ.invariantsOver hQR →ₐ[R] A ⊗[R] E :=
    Algebra.TensorProduct.map (AlgHom.id R A) (hQ.invariantsOver hQR).val
  have hσν : σ.comp ((hQ.liftInvariants hQR ι).restrictScalars k) = ν.restrictScalars k := by
    refine algHom_relTensor_ext (fun a ↦ ?_) fun b ↦ ?_
    · have := DFunLike.congr_fun hσι a
      simpa [liftInvariants, ν, x, ιk] using this
    · have := hQ.act_apply_of_mem_invariants y g (a := (b : E)) b.2
      simpa [liftInvariants, ν, σ, y] using this
  have hν : Function.Injective ν :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A)
      (hQ.invariantsOver hQR).val.toLinearMap Subtype.val_injective
  refine ⟨fun z z' hzz' ↦ hν ?_, fun e ↦ ?_⟩
  · have := congrArg σ hzz'
    exact (DFunLike.congr_fun hσν z).symm.trans (this.trans (DFunLike.congr_fun hσν z'))
  · let f : E →ₗ[R] E ⊗[k] H := (hQ.relAlgHom hQR).toLinearMap
    let f' : E →ₗ[R] E ⊗[k] H :=
      (Algebra.TensorProduct.includeLeft : E →ₐ[R] E ⊗[k] H).toLinearMap
    have hmem : σ e ∈ LinearMap.eqLocus (AlgebraTensorModule.lTensor R A f)
        (AlgebraTensorModule.lTensor R A f') := DFunLike.congr_fun hΦσ e
    rw [Module.Flat.eqLocus_lTensor_eq] at hmem
    obtain ⟨z, hz⟩ := hmem
    let φ : LinearMap.eqLocus f f' →ₗ[R] hQ.invariantsOver hQR :=
      LinearMap.codRestrict (Subalgebra.toSubmodule (hQ.invariantsOver hQR))
        (LinearMap.eqLocus f f').subtype fun b ↦ b.2
    refine ⟨φ.lTensor A z, ?_⟩
    have hz' : ν (φ.lTensor A z) = σ e := by
      rw [← hz]
      show (hQ.invariantsOver hQR).val.toLinearMap.lTensor A (φ.lTensor A z) = _
      rw [← LinearMap.lTensor_comp_apply]
      rfl
    have hcomp : ∀ w, μ (ν w) = hQ.liftInvariants hQR ι w := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [μ, ν, liftInvariants]
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [← hcomp, hz']
    exact DFunLike.congr_fun hμσ e

/-- The invariants of a torsor are its base. -/
theorem mem_range_algebraMap (h : hP.IsTorsor R) {a : A} (ha : a ∈ P.invariants) :
    a ∈ Set.range (algebraMap R A) := by
  have := h.faithfullyFlat
  have hb := h.bijective_liftInvariants hP h.isInvariantOver (AlgHom.id R A)
    (by simp [IsEquivariant])
  set B := hP.invariantsOver h.isInvariantOver
  have hcomp : ((hP.liftInvariants h.isInvariantOver (AlgHom.id R A)).toLinearMap ∘ₗ
      (Algebra.linearMap R B).lTensor A) = (TensorProduct.rid R A).toLinearMap := by
    refine TensorProduct.ext' fun b r ↦ ?_
    simp [liftInvariants, Algebra.smul_def, mul_comm]
  have hbij : Function.Bijective ((Algebra.linearMap R B).lTensor A) := by
    refine (Function.Bijective.of_comp_iff' hb _).mp ?_
    rw [show (hP.liftInvariants h.isInvariantOver (AlgHom.id R A) : _ → A) ∘
      ((Algebra.linearMap R B).lTensor A) = TensorProduct.rid R A from
      funext fun z ↦ LinearMap.congr_fun hcomp z]
    exact (TensorProduct.rid R A).bijective
  obtain ⟨r, hr⟩ :=
    ((Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := R) (M := A) _).mp hbij).2 ⟨a, ha⟩
  exact ⟨r, congrArg Subtype.val hr⟩

end IsTorsor

end RightComodule.IsAlgebraCoaction
