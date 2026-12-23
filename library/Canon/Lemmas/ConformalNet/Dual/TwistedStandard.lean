/-
Standard spaces twisted by homomorphisms on the two sides, and their fusion.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Twisted standard bimodules

The standard space of an algebra `N` with two algebras acting through homomorphisms into `N` is
fused with another such by cancelling the middle homomorphism, and with the same bijection on
both sides it is the standard bimodule.

## Main definitions

* `VonNeumannAlgebra.Bimodule.IsTwistedStandard`: such bimodules.

## Main results

* `VonNeumannAlgebra.Bimodule.IsTwistedStandard.exists_fusion`: their fusion.
* `VonNeumannAlgebra.Bimodule.IsTwistedStandard.isUnitarilyEquivalent_standard`: with one
  bijection on both sides, the standard bimodule.
-/

noncomputable section

namespace VonNeumannAlgebra

variable {H K L E : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M : VonNeumannAlgebra H} {P : VonNeumannAlgebra L} {Q : VonNeumannAlgebra E}
  {N : VonNeumannAlgebra K}

namespace Bimodule

/-- `X` is the standard space of `N`, `M` acting from the left through `α` and `P` from the right
through `β`. -/
def IsTwistedStandard (X : Bimodule M P) (S : StandardForm N) (α : NormalStarAlgHom M N)
    (β : NormalStarAlgHom P N) : Prop :=
  ∃ U : S.space ≃ₗᵢ[ℂ] X.space, (∀ x v, U (S.rep (α x) v) = X.left x (U v)) ∧
    ∀ y v, U ((S.right (β y)).unop v) = (X.right y).unop (U v)

namespace IsTwistedStandard

variable {S : StandardForm N} {α : NormalStarAlgHom M N} {β : NormalStarAlgHom P N}
  {γ : NormalStarAlgHom Q N}

/-- **Fusion cancels the middle homomorphism.** -/
theorem exists_fusion {X : Bimodule M P} {Y : Bimodule P Q} (hX : X.IsTwistedStandard S α β)
    (hβ : Function.Bijective β.toStarAlgHom) (hY : Y.IsTwistedStandard S β γ) :
    ∃ (S' : StandardForm P) (R : RelativeTensorProduct S' X Y),
      R.toBimodule.IsTwistedStandard S α γ := by
  obtain ⟨U, hl, hr⟩ := hX
  obtain ⟨W, hl', hr'⟩ := hY
  refine ⟨S.pullback β hβ, RelativeTensorProduct.ofUnitaryFirst (S := S.pullback β hβ) U hr Y,
    W, fun x v => ?_, hr'⟩
  show W (S.rep (α x) v) = Y.left ((S.pullback β hβ).unitaryHom U hr x) (W v)
  rw [← hl']
  exact congrArg W (U.injective ((hl x v).trans
    ((S.pullback β hβ).rep_unitaryHom (X := X) U hr x v).symm))

/-- **With the same bijection on both sides it is the standard bimodule**, of any standard
form. -/
theorem isUnitarilyEquivalent_standard {X : Bimodule M M} (hX : X.IsTwistedStandard S α α)
    (hα : Function.Bijective α.toStarAlgHom) (T : StandardForm M) {Y : Bimodule M M}
    (hY : T.toBimodule.IsUnitarilyEquivalent Y) : X.IsUnitarilyEquivalent Y := by
  obtain ⟨U, hl, hr⟩ := hX
  obtain ⟨V, hVl, hVr⟩ := hY
  obtain ⟨W, hW, -, hWR, -⟩ := (S.pullback α hα).exists_unitary T
  refine ⟨(U.symm.trans W).trans V, fun x v => ?_, fun y v => ?_⟩
  · obtain ⟨v, rfl⟩ := U.surjective v
    show V (W (U.symm (X.left x (U v)))) = Y.left x (V (W (U.symm (U v))))
    rw [← hl, U.symm_apply_apply, U.symm_apply_apply]
    exact (congrArg V (hW x v)).trans (hVl x _)
  · obtain ⟨v, rfl⟩ := U.surjective v
    show V (W (U.symm ((X.right y).unop (U v)))) = (Y.right y).unop (V (W (U.symm (U v))))
    rw [← hr, U.symm_apply_apply, U.symm_apply_apply]
    exact (congrArg V (hWR y v)).trans (hVr y _)

/-- With the same bijection on both sides it is standard. -/
theorem exists_standard {X : Bimodule M M} (hX : X.IsTwistedStandard S α α)
    (hα : Function.Bijective α.toStarAlgHom) :
    ∃ T : StandardForm M, T.toBimodule.IsUnitarilyEquivalent X := by
  obtain ⟨U, hl, hr⟩ := hX
  exact ⟨S.pullback α hα, U, hl, hr⟩

end IsTwistedStandard

end Bimodule

end VonNeumannAlgebra
