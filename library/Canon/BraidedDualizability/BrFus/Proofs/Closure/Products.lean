import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Basic
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.SemisimpleField
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.FusionProduct
import Canon.PrTensor.SubBrTens

/-!
# Products of the cells of `BrFus`

Over a field of characteristic zero Deligne–Kelly products of braided fusion categories, of
multifusion categories and of finite semisimple categories are again such, and a cocontinuous
functor between products of finite semisimple categories that carries pure tensors to pure
tensors of compact-preserving functors preserves compact objects.
-/

universe u

namespace BraidedDualizability.Closure

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon.Bridge.PrTensorCells

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type u} [Field k]

variable [CharZero k]

/-- In characteristic zero a product of two objects of `BrFus` is an object of `BrFus`. -/
theorem isObj_product {X Y P : BrTensCat k} (T : BrTensCat.Product X Y P)
    (hX : SubBrTens.IsBrFus.IsObj X) (hY : SubBrTens.IsBrFus.IsObj Y) :
    SubBrTens.IsBrFus.IsObj P :=
  let T' : TensCat.Product X.toTensCat Y.toTensCat P.toTensCat :=
    { functor := T.functor
      monoidal := T.monoidal
      isDeligneKellyProduct := T.isDeligneKellyProduct }
  (isObj_iff P).2 ((tensProduct T').exists_isIndFusionCategory ((isObj_iff X).1 hX)
    ((isObj_iff Y).1 hY))

/-- In characteristic zero a product of two multifusion categories is multifusion. -/
theorem isPrMultifusion_product {C D E : TensCat k} (T : TensCat.Product C D E)
    (hC : IsPrMultifusion k C.carrier) (hD : IsPrMultifusion k D.carrier) :
    IsPrMultifusion k E.carrier :=
  isPrMultifusion_of_ind E ((tensProduct T).exists_isIndMultifusionCategory
    (exists_isIndMultifusionCategory C hC) (exists_isIndMultifusionCategory D hD))

section

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']

/-- In characteristic zero a Deligne–Kelly product of finite semisimple categories is finite
semisimple. -/
theorem isFiniteSemisimple_deligneKelly {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    (hM : IsFiniteSemisimple k M) (hN : IsFiniteSemisimple k N) :
    IsFiniteSemisimple k P := by
  obtain ⟨iM, hM⟩ := exists_isIndFiniteSemisimple hM
  obtain ⟨iN, hN⟩ := exists_isIndFiniteSemisimple hN
  let _ := iM.abelian
  let _ := iN.abelian
  exact isFiniteSemisimple_of_ind
    (isDeligneKellyProduct_iff.1 hT).exists_isIndFiniteSemisimple

/-- In characteristic zero a cocontinuous functor between products of finite semisimple categories
that agrees on pure tensors with two functors preserving compact objects preserves them too. -/
theorem preservesCompactObjects_deligneKelly {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    (hM : IsFiniteSemisimple k M) (hN : IsFiniteSemisimple k N)
    {T' : M' ⥤ N' ⥤ P'} (hT' : IsDeligneKellyProduct k T')
    (hM' : IsFiniteSemisimple k M') (hN' : IsFiniteSemisimple k N')
    (H : P ⥤ P') [PreservesColimitsOfSize.{u, u} H] (F : M ⥤ M') (G : N ⥤ N')
    (e : ∀ m n, H.obj ((T.obj m).obj n) ≅ (T'.obj (F.obj m)).obj (G.obj n))
    (hF : PreservesCompactObjects F) (hG : PreservesCompactObjects G) :
    PreservesCompactObjects H := by
  obtain ⟨iP, hP⟩ := exists_isIndFiniteSemisimple (isFiniteSemisimple_deligneKelly hT hM hN)
  obtain ⟨iM, hM⟩ := exists_isIndFiniteSemisimple hM
  obtain ⟨iN, hN⟩ := exists_isIndFiniteSemisimple hN
  obtain ⟨iM', hM'⟩ := exists_isIndFiniteSemisimple hM'
  obtain ⟨iN', hN'⟩ := exists_isIndFiniteSemisimple hN'
  let _ := iP.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iM'.abelian
  let _ := iN'.abelian
  refine (isDeligneKellyProduct_iff.1 hT).isCompactPreserving H fun m n hm hn => ?_
  have := hF m hm
  have := hG n hn
  have : IsFinitelyPresentable.{u} ((T'.obj (F.obj m)).obj (G.obj n)) :=
    (isDeligneKellyProduct_iff.1 hT').isFinitelyPresentable_obj (F.obj m) (G.obj n)
  exact isCardinalPresentable_of_iso (e m n).symm Cardinal.aleph0.{u}

end

end BraidedDualizability.Closure
