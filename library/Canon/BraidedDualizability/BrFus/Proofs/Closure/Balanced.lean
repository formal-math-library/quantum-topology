import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Basic
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Multifusion
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraMultifusion
import Canon.PrTensor.Fusion
import Canon.PrTensor.IndCompletion

/-!
# Balanced products in `BrFus`

Over a multifusion category in characteristic zero, a relative Deligne–Kelly product of finite
semisimple module categories is finite semisimple, a monoidal one of multifusion categories is
multifusion, and a cocontinuous functor between two such products that on pure tensors is given
by compact-preserving functors preserves compact objects.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace BraidedDualizability.Closure

variable {k : Type u} [Field k] [CharZero k]

section

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  {A : TensCat k} [MonoidalRightAction A.carrier M] [MonoidalLeftAction A.carrier N]
  [MonoidalRightAction A.carrier M'] [MonoidalLeftAction A.carrier N']

/-- A relative Deligne–Kelly product over a multifusion category of finite semisimple module
categories is finite semisimple. -/
theorem isFiniteSemisimple_balanced (hA : IsPrMultifusion k A.carrier)
    (hMa : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A.carrier M))
    (hNa : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A.carrier N))
    {B : TensorCat.BalancedFunctor k A.carrier M N P} (hB : IsRelativeDeligneKellyProduct k B)
    (hM : IsFiniteSemisimple k M) (hN : IsFiniteSemisimple k N) :
    IsFiniteSemisimple k P := by
  have : MonoidalPreadditive A.carrier := A.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k A.carrier := A.isPrTensor.monoidalLinear
  obtain ⟨iA, hA⟩ := exists_isIndMultifusionCategory A hA
  obtain ⟨iM, hM⟩ := exists_isIndFiniteSemisimple hM
  obtain ⟨iN, hN⟩ := exists_isIndFiniteSemisimple hN
  let _ := iA.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  exact isFiniteSemisimple_of_ind
    (((isRelativeDeligneKellyProduct_iff B).1 hB).exists_isIndFiniteSemisimple
      (fun n => isCocontinuousLinear_iff.1 (hNa.2 n))
      (fun a => isCocontinuousLinear_iff.1 (hNa.1 a))
      (fun a => isCocontinuousLinear_iff.1 (hMa.1 a))
      (fun m => isCocontinuousLinear_iff.1 (hMa.2 m)))

/-- A cocontinuous functor between relative Deligne–Kelly products over a multifusion category
of finite semisimple module categories preserves compact objects when on pure tensors it is
given by two functors that do. -/
theorem preservesCompactObjects_balanced (hA : IsPrMultifusion k A.carrier)
    (hMa : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A.carrier M))
    (hNa : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A.carrier N))
    (hMa' : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A.carrier M'))
    (hNa' : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A.carrier N'))
    {B : TensorCat.BalancedFunctor k A.carrier M N P} (hB : IsRelativeDeligneKellyProduct k B)
    (hM : IsFiniteSemisimple k M) (hN : IsFiniteSemisimple k N)
    {B' : TensorCat.BalancedFunctor k A.carrier M' N' P'}
    (hB' : IsRelativeDeligneKellyProduct k B')
    (hM' : IsFiniteSemisimple k M') (hN' : IsFiniteSemisimple k N')
    (H : P ⥤ P') [PreservesColimitsOfSize.{u, u} H] (F : M ⥤ M') (G : N ⥤ N')
    (e : ∀ m n, H.obj ((B.functor.obj m).obj n) ≅ (B'.functor.obj (F.obj m)).obj (G.obj n))
    (hF : PreservesCompactObjects F) (hG : PreservesCompactObjects G) :
    PreservesCompactObjects H := by
  have : MonoidalPreadditive A.carrier := A.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k A.carrier := A.isPrTensor.monoidalLinear
  obtain ⟨iP, hP⟩ := exists_isIndFiniteSemisimple (isFiniteSemisimple_balanced hA hMa hNa hB hM hN)
  obtain ⟨iA, hA⟩ := exists_isIndMultifusionCategory A hA
  obtain ⟨iM, hM⟩ := exists_isIndFiniteSemisimple hM
  obtain ⟨iN, hN⟩ := exists_isIndFiniteSemisimple hN
  obtain ⟨iM', hM'⟩ := exists_isIndFiniteSemisimple hM'
  obtain ⟨iN', hN'⟩ := exists_isIndFiniteSemisimple hN'
  let _ := iA.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iM'.abelian
  let _ := iN'.abelian
  let _ := iP.abelian
  refine ((isRelativeDeligneKellyProduct_iff B).1 hB).isCompactPreserving
    (fun n => isCocontinuousLinear_iff.1 (hNa.2 n))
    (fun a => isCocontinuousLinear_iff.1 (hNa.1 a))
    (fun a => isCocontinuousLinear_iff.1 (hMa.1 a))
    (fun m => isCocontinuousLinear_iff.1 (hMa.2 m)) H fun m n hm hn => ?_
  obtain ⟨h, -⟩ := ((isRelativeDeligneKellyProduct_iff B').1 hB').exists_compact_generator
    (fun n => isCocontinuousLinear_iff.1 (hNa'.2 n))
    (fun a => isCocontinuousLinear_iff.1 (hNa'.1 a))
    (fun a => isCocontinuousLinear_iff.1 (hMa'.1 a))
    (fun m => isCocontinuousLinear_iff.1 (hMa'.2 m))
  have : IsFinitelyPresentable.{u} ((B'.functor.obj (F.obj m)).obj (G.obj n)) :=
    h _ _ (hF m hm) (hG n hn)
  exact isCardinalPresentable_of_iso (e m n).symm Cardinal.aleph0.{u}

end

/-- A monoidal relative Deligne–Kelly product over a multifusion category of multifusion
categories is multifusion. -/
theorem isPrMultifusion_balanced {A C D E : TensCat k} (hA : IsPrMultifusion k A.carrier)
    [MonoidalRightAction A.carrier C.carrier] [MonoidalLeftAction A.carrier D.carrier]
    (hCa : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A.carrier C.carrier))
    (hDa : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A.carrier D.carrier))
    {B : TensorCat.BalancedFunctor k A.carrier C.carrier D.carrier E.carrier}
    [(Functor.uncurry.obj B.functor).Monoidal] (hB : IsRelativeDeligneKellyProduct k B)
    (hC : IsPrMultifusion k C.carrier) (hD : IsPrMultifusion k D.carrier) :
    IsPrMultifusion k E.carrier := by
  have : MonoidalPreadditive A.carrier := A.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k A.carrier := A.isPrTensor.monoidalLinear
  have : MonoidalPreadditive C.carrier := C.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k C.carrier := C.isPrTensor.monoidalLinear
  have : MonoidalPreadditive D.carrier := D.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k D.carrier := D.isPrTensor.monoidalLinear
  have : MonoidalPreadditive E.carrier := E.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k E.carrier := E.isPrTensor.monoidalLinear
  obtain ⟨iA, hA⟩ := exists_isIndMultifusionCategory A hA
  obtain ⟨iC, hC⟩ := exists_isIndMultifusionCategory C hC
  obtain ⟨iD, hD⟩ := exists_isIndMultifusionCategory D hD
  let _ := iA.abelian
  let _ := iC.abelian
  let _ := iD.abelian
  have hDr := fun d => isCocontinuousLinear_iff.1 (hDa.2 d)
  have hDl := fun a => isCocontinuousLinear_iff.1 (hDa.1 a)
  have hCr := fun a => isCocontinuousLinear_iff.1 (hCa.1 a)
  have hCl := fun c => isCocontinuousLinear_iff.1 (hCa.2 c)
  have hB := (isRelativeDeligneKellyProduct_iff B).1 hB
  obtain ⟨iE, hE⟩ := hB.exists_isIndFiniteSemisimple hDr hDl hCr hCl
  refine isPrMultifusion_of_ind E ⟨iE, ?_⟩
  let _ := iE.abelian
  refine { hE with
    preservesColimits_tensorLeft := E.isPrTensor.preservesColimits_tensorLeft
    preservesColimits_tensorRight := E.isPrTensor.preservesColimits_tensorRight
    hasDuals_of_compact := fun X hX =>
      Canon.IsIndFiniteSemisimple.hasDuals_of_retracts k ?_ X hX }
  intro S hS
  obtain ⟨c, d, hc, hd, r⟩ := hB.exists_retract_simple hDr hDl hCr hCl S
  obtain ⟨⟨l₁⟩, ⟨r₁⟩⟩ := hC.hasDuals_of_compact c hc
  obtain ⟨⟨l₂⟩, ⟨r₂⟩⟩ := hD.hasDuals_of_compact d hd
  let T := Functor.uncurry.obj B.functor
  refine ⟨_, r, ⟨?_⟩, ⟨?_⟩⟩
  · let _ := Canon.prodExactPairing (ᘁc) c (ᘁd) d
    exact { leftDual := T.obj (ᘁc, ᘁd), exact := Canon.mapExactPairing T (ᘁc, ᘁd) (c, d) }
  · let _ := Canon.prodExactPairing c cᘁ d dᘁ
    exact { rightDual := T.obj (cᘁ, dᘁ), exact := Canon.mapExactPairing T (c, d) (cᘁ, dᘁ) }

end BraidedDualizability.Closure
