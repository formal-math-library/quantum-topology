/-
The chosen units and counits exchange the bimodule category of a functor with its reversal.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ChosenPairs
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ExternalRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Induction
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ProductFunctor
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.RestrictIso
import Canon.Lemmas.PrTensor.ExternalProductRegular

/-!
# Exchange along functors

* `BraidedDualizability.TensBridge.LabelData.coev_exchange_and_ev_exchange`: the chosen unit and
  counit exchange the label of the bimodule category of a monoidal functor with that of the
  reversed one.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.TensBridge.LabelData

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]
  (L : LabelData k H)

/-- A bimodule category restricted along the identity keeps its label. -/
theorem hom_restrictLeft_id {C D : TensCat k} (M : BimodCatB C D)
    (h : IsCocontinuousLinear k (𝟭 C.carrier)) :
    L.hom (restrictLeft (𝟭 C.carrier) h M) = L.hom M :=
  (L.hom_eq_iff _ _).2 nonempty_equivalence_restrictLeft_id

/-- A bimodule category restricted along the identity on the right keeps its label. -/
theorem hom_restrictRight_id {C D : TensCat k} (M : BimodCatB C D)
    (h : IsCocontinuousLinear k (𝟭 D.carrier)) :
    L.hom (restrictRight (𝟭 D.carrier) h M) = L.hom M :=
  (L.hom_eq_iff _ _).2 nonempty_equivalence_restrictRight_id

variable {C D E E₁ E₂ : TensCat k} {F : D.carrier ⥤ C.carrier} [F.Monoidal]

/-- The two exchanges, from products and an induced coevaluation. -/
theorem exchange (hF : IsCocontinuousLinear k F) {PC : TensCat.Product C.mulOpposite C E}
    {KC : BimodCatB (BrTensCat.vect k).toTensCat E} {PD : TensCat.Product D.mulOpposite D E₁}
    {KD : BimodCatB (BrTensCat.vect k).toTensCat E₁} {P : TensCat.Product D.mulOpposite C E₂}
    (ω : BimodCatB (BrTensCat.vect k).toTensCat.mulOpposite (BrTensCat.vect k).toTensCat)
    {G₁ : E₁.carrier ⥤ E₂.carrier} [G₁.Monoidal] (h₁ : IsCocontinuousLinear k G₁)
    (i₁ : PD.functor ⋙ G₁ ≅ (𝟭 D.mulOpposite.carrier).prod F ⋙ P.functor)
    [NatTrans.IsMonoidal i₁.hom]
    {G₂ : E₂.carrier ⥤ E.carrier} [G₂.Monoidal] (h₂ : IsCocontinuousLinear k G₂)
    (i₂ : P.functor ⋙ G₂ ≅ (reverseFunctor F).prod (𝟭 C.carrier) ⋙ PC.functor)
    [NatTrans.IsMonoidal i₂.hom]
    (c : BimodCatB.Composite KD (restrictLeft G₁ h₁ (BimodCatB.regular E₂))
      (restrictRight G₂ h₂ KC)) :
    L.unitHom PD KD ≫ L.obj D.mulOpposite ◁ L.hom (restrictLeft F hF (BimodCatB.regular C)) =
        L.unitHom PC KC ≫
          L.hom (reverse (restrictLeft F hF (BimodCatB.regular C))) ▷ L.obj C ∧
      L.hom (restrictLeft F hF (BimodCatB.regular C)) ▷ L.obj C.mulOpposite ≫
          L.counitHom PC KC ω =
        L.obj D ◁ L.hom (reverse (restrictLeft F hF (BimodCatB.regular C))) ≫
          L.counitHom PD KD ω := by
  obtain ⟨eG⟩ := nonempty_externalProduct_restrictLeft (BimodCatB.ExternalProduct.regular P) PD
    (F₁ := 𝟭 D.mulOpposite.carrier) (isCocontinuousLinear_id k) hF h₁ i₁
  obtain ⟨eG'⟩ := nonempty_externalProduct_restrictRight (BimodCatB.ExternalProduct.regular PC) P
    (F₁ := reverseFunctor F) hF (isCocontinuousLinear_id k) h₂ i₂
  obtain ⟨c'⟩ := nonempty_composite_restrictRight_regular G₂ h₂ KC
  have hI : L.hom (restrictLeft (𝟭 D.mulOpposite.carrier) (isCocontinuousLinear_id k)
      (BimodCatB.regular D.mulOpposite)) = 𝟙 _ :=
    (L.hom_restrictLeft_id _ _).trans (L.hom_regular _)
  have hJ : L.hom (restrictRight (𝟭 C.carrier) (isCocontinuousLinear_id k)
      (BimodCatB.regular C)) = 𝟙 _ :=
    (L.hom_restrictRight_id _ _).trans (L.hom_regular _)
  have h := (L.hom_composite c).symm.trans (L.hom_composite c')
  exact ⟨L.unitHom_exchange hI hJ eG eG' h, L.counitHom_exchange hI hJ eG eG' h⟩

/-- The chosen unit and counit exchange the label of the bimodule category of a functor with
that of the reversed one. -/
theorem coev_exchange_and_ev_exchange {C D : TensCat k} (F : D.carrier ⥤ C.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) :
    L.coev D ≫ L.obj D.mulOpposite ◁ L.hom (restrictLeft F hF (BimodCatB.regular C)) =
        L.coev C ≫ L.hom (reverse (restrictLeft F hF (BimodCatB.regular C))) ▷ L.obj C ∧
      L.hom (restrictLeft F hF (BimodCatB.regular C)) ▷ L.obj C.mulOpposite ≫ L.ev C =
        L.obj D ◁ L.hom (reverse (restrictLeft F hF (BimodCatB.regular C))) ≫ L.ev D := by
  obtain ⟨E₂, ⟨P⟩⟩ := exists_tensProduct (TensDual.mop D) C
  obtain ⟨G₁, _, i₁, h₁, _⟩ := exists_productFunctor
    (TensDual.leftMopProduct (pairProduct D)) (TensDual.leftMopProduct P)
    (𝟭 D.mulOpposite.carrier) (isCocontinuousLinear_id k) F hF
  obtain ⟨G₂, _, i₂, h₂, _⟩ := exists_productFunctor
    (TensDual.leftMopProduct P) (TensDual.leftMopProduct (pairProduct C))
    (reverseFunctor F) hF (𝟭 C.carrier) (isCocontinuousLinear_id k)
  obtain ⟨c⟩ := nonempty_composite_coevaluation_induced (PD := pairProduct D) (P := P)
    (PC := pairProduct C) hF h₁ i₁ h₂ i₂
  exact L.exchange hF (vectReversal k) h₁ i₁ h₂ i₂ c

end BraidedDualizability.TensBridge.LabelData
