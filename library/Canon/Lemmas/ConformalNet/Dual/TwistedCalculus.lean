/-
Division and conjugation of twisted standard bimodules.
-/
import Canon.Lemmas.ConformalNet.Dual.TwistedStandard
import Canon.Lemmas.VonNeumann.AdjunctionTransport
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# Calculus of twisted standard bimodules

A twisted standard bimodule with bijective homomorphisms can be cancelled from a fusion, and the
conjugate of a twisted standard bimodule has the two homomorphisms exchanged. Fusion does not
depend on the standard form along which it is taken.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_changeForm`: change of the standard form.
* `VonNeumannAlgebra.Bimodule.IsTwistedStandard.of_fusion`: cancellation.
* `VonNeumannAlgebra.Bimodule.IsTwistedStandard.conjugate`: the conjugate.
-/

open TomitaTakesaki
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K L E : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M : VonNeumannAlgebra H} {P : VonNeumannAlgebra L} {Q : VonNeumannAlgebra E}
  {N : VonNeumannAlgebra K}

/-- **A fusion is one along every standard form.** -/
theorem RelativeTensorProduct.exists_changeForm {S : StandardForm P} {X : Bimodule M P}
    {Y : Bimodule P Q} (R : RelativeTensorProduct S X Y) (S' : StandardForm P) :
    ∃ R' : RelativeTensorProduct S' X Y, R'.toBimodule = R.toBimodule := by
  obtain ⟨U, hl, -, hr, -⟩ := S.exists_unitary S'
  let pull : S'.boundedVectors X → S.boundedVectors X := fun ξ =>
    ⟨ξ.1 ∘L (U : S.space →L[ℂ] S'.space), mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun v => by
        show ξ.1 (U ((S.right y).unop v)) = (X.right y).unop (ξ.1 (U v))
        rw [hr]
        exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) (U v)⟩
  have hN : ∀ ξ ξ', innerN (pull ξ) (pull ξ') = innerN ξ ξ' := fun ξ ξ' =>
    S.rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      rw [inner_rep_innerN, ← U.inner_map_map w (S.rep _ v), hl, inner_rep_innerN]
      rfl
  refine ⟨
    { toBimodule := R.toBimodule
      tmul := fun ξ η => R.tmul (pull ξ) η
      inner_tmul := fun ξ ξ' η η' => by rw [R.inner_tmul, hN]
      dense_span := R.dense_span.mono (Submodule.span_mono ?_)
      left_tmul := fun x ξ ξ' η h => R.left_tmul x _ _ η <| ContinuousLinearMap.ext fun v => by
        show ξ'.1 (U v) = X.left x (ξ.1 (U v))
        rw [h]
        rfl
      tmul_right := fun z ξ η => R.tmul_right z _ η }, rfl⟩
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  refine ⟨(⟨ξ.1 ∘L (U.symm : S'.space →L[ℂ] S.space), mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => ?_⟩, η), ?_⟩
  · have h : U.symm ((S'.right y).unop v) = (S.right y).unop (U.symm v) :=
      U.injective (by rw [U.apply_symm_apply, hr, U.apply_symm_apply])
    show ξ.1 (U.symm ((S'.right y).unop v)) = (X.right y).unop (ξ.1 (U.symm v))
    rw [h]
    exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) (U.symm v)
  · exact congrArg (fun ζ => R.tmul ζ η) (Subtype.ext <| ContinuousLinearMap.ext fun v =>
      congrArg ξ.1 (U.symm_apply_apply v))

namespace Bimodule.IsTwistedStandard

variable {S : StandardForm N} {α : NormalStarAlgHom M N} {β : NormalStarAlgHom P N}
  {γ : NormalStarAlgHom Q N}

/-- Twisted standard bimodules are closed under unitary equivalence. -/
theorem congr {X X' : Bimodule M P} (hX : X.IsTwistedStandard S α β)
    (h : X.IsUnitarilyEquivalent X') : X'.IsTwistedStandard S α β := by
  obtain ⟨U, hl, hr⟩ := hX
  obtain ⟨W, hl', hr'⟩ := h
  exact ⟨U.trans W, fun x v => (congrArg W (hl x v)).trans (hl' x _),
    fun y v => (congrArg W (hr y v)).trans (hr' y _)⟩

/-- **A twisted standard second factor can be cancelled.** -/
theorem of_fusion {X : Bimodule M P} {Y : Bimodule P Q} {Z : Bimodule M Q}
    (hY : Y.IsTwistedStandard S β γ) (hβ : Function.Bijective β.toStarAlgHom)
    (hγ : Function.Surjective γ.toStarAlgHom) (hZ : Z.IsTwistedStandard S α γ)
    {T : StandardForm P} (R : RelativeTensorProduct T X Y)
    (hR : R.toBimodule.IsUnitarilyEquivalent Z) : X.IsTwistedStandard S α β := by
  obtain ⟨W, hl, hr⟩ := hY
  obtain ⟨R', hR'⟩ := R.exists_changeForm (S.pullback β hβ)
  let R₀ : RelativeTensorProduct (S.pullback β hβ) X Y :=
    RelativeTensorProduct.ofUnitarySecond (S := S.pullback β hβ) X W hl
  obtain ⟨e, -, i, hi⟩ := R'.exists_iso R₀
  obtain ⟨U, hUl, hUr⟩ := hZ.congr (X' := R'.toBimodule) (by
    rw [hR']
    obtain ⟨V, hVl, hVr⟩ := hR
    exact ⟨V.symm, fun x ξ => V.injective (by
        rw [V.apply_symm_apply, hVl, V.apply_symm_apply]),
      fun y ξ => V.injective (by rw [V.apply_symm_apply, hVr, V.apply_symm_apply])⟩)
  refine ⟨U.trans e, fun x v => ?_, fun y v => ?_⟩
  · show e (U (S.rep (α x) v)) = R₀.toBimodule.left x (e (U v))
    rw [hUl, ← hi, ← hi]
    exact DFunLike.congr_fun (i.hom.comp_left x) (U v)
  · obtain ⟨z, hz⟩ := hγ (β y)
    have hh : (S.pullback β hβ).unitaryHomRight W hl z = y := by
      refine hβ.1 (S.right_injective (MulOpposite.unop_injective
        (ContinuousLinearMap.ext fun w => W.injective ?_)))
      refine ((S.pullback β hβ).right_unitaryHomRight W hl z w).trans ?_
      exact (hr z w).symm.trans (congrArg (fun n => W ((S.right n).unop w)) hz)
    show e (U ((S.right (β y)).unop v)) = (X.right y).unop (e (U v))
    rw [← hz, hUr, ← hi, ← hi, ← hh]
    exact DFunLike.congr_fun (i.hom.comp_right z) (U v)

/-- **The conjugate has the homomorphisms exchanged.** The conjugate of `X` is a bimodule `X'` with
an antiunitary map `j` from `X` that exchanges the two actions up to the star. -/
theorem conjugate {X : Bimodule M P} (hX : X.IsTwistedStandard S α β) {X' : Bimodule P M}
    (j : X.space ≃ₗᵢ⋆[ℂ] X'.space)
    (hjl : ∀ y (v : X.space), X'.left y (j v) = j ((X.right (star y)).unop v))
    (hjr : ∀ x (v : X.space), (X'.right x).unop (j v) = j (X.left (star x) v)) :
    X'.IsTwistedStandard S β α := by
  obtain ⟨U, hl, hr⟩ := hX
  refine ⟨(S.J.trans U).trans j, fun y v => ?_, fun x v => ?_⟩
  · show j (U (S.J (S.rep (β y) v))) = X'.left y (j (U (S.J v)))
    rw [hjl, ← hr]
    refine congrArg (fun w => j (U w)) ?_
    rw [S.right_apply, S.J_J, map_star β.toStarAlgHom, star_star]
  · show j (U (S.J ((S.right (α x)).unop v))) = (X'.right x).unop (j (U (S.J v)))
    rw [hjr, ← hl]
    refine congrArg (fun w => j (U w)) ?_
    rw [S.right_apply, S.J_J, map_star α.toStarAlgHom]

end Bimodule.IsTwistedStandard

end VonNeumannAlgebra
