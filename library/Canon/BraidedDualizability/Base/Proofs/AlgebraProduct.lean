import Canon.BraidedDualizability.Base.Proofs.PairingDecomposition
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.CentralAlgebra
import Canon.PrTensor.CentralProduct

/-!
# Products of central algebras

A `Canon.CentralAlgebraProduct` is a `PrTensor.CentralAlg.Product`: the two central
functors on the slots determine the central functor on pairs, monoidally and with its
half-braidings. In particular two central algebras have a product over any products of their
sources and of their targets.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  Canon.prodBraidedCategory brBraided

variable {k : Type u} [Field k]

section Lift

variable {C D T : Canon.TensorCat.{u, u, u + 1} k} (X : Canon.TensorCatProduct C D T)

/-- An isomorphism of underlying objects that crosses the half-braidings on pure tensors is an
isomorphism of central objects. -/
noncomputable def centerIsoOfPure {A B : Canon.DrinfeldCenter T.carrier} (i : A.1 ≅ B.1)
    (h : ∀ p, i.hom ▷ X.box.obj p ≫ (B.2.β (X.box.obj p)).hom =
      (A.2.β (X.box.obj p)).hom ≫ X.box.obj p ◁ i.hom) : A ≅ B :=
  @Center.isoMk T.carrier _ _ A B
    ⟨i.hom, X.extendsAlong.crossing_comm ⟨inferInstance, inferInstance, inferInstance⟩
      (NatIso.ofComponents (fun U => A.2.β U) fun f => A.2.naturality f)
      (NatIso.ofComponents (fun U => B.2.β U) fun f => B.2.naturality f) i.hom h⟩
    (inferInstanceAs (IsIso i.hom))

variable {S S' SS : Type (u + 1)} [Category.{u} S] [Category.{u} S'] [Category.{u} SS]
  [MonoidalCategory S] [MonoidalCategory S'] [MonoidalCategory SS]
  {Q : S × S' ⥤ SS} {U : S ⥤ Canon.DrinfeldCenter C.carrier}
  {U' : S' ⥤ Canon.DrinfeldCenter D.carrier} {H : SS ⥤ Canon.DrinfeldCenter T.carrier}

/-- A natural family into pairs of central objects that crosses on pure tensors, as a natural
isomorphism of functors to the centre. -/
noncomputable def centerPairingIso
    (α : Q ⋙ H ⋙ Canon.DrinfeldCenter.forget T.carrier ≅
      (U ⋙ Canon.DrinfeldCenter.forget C.carrier).prod
        (U' ⋙ Canon.DrinfeldCenter.forget D.carrier) ⋙ X.box)
    (h : ∀ x p, ((H.obj (Q.obj x)).2.β (X.box.obj p)).hom ≫ X.box.obj p ◁ α.hom.app x =
      α.hom.app x ▷ X.box.obj p ≫ Canon.pairCrossing X.box (U.obj x.1) (U'.obj x.2) p) :
    Q ⋙ H ≅ U.prod U' ⋙ X.centerPairing :=
  NatIso.ofComponents
    (fun x => centerIsoOfPure X (α.app x) fun p =>
      (congrArg (α.hom.app x ▷ X.box.obj p ≫ ·)
        (X.centerPairing_β (U.obj x.1) (U'.obj x.2) p)).trans (h x p).symm)
    (fun f => Canon.DrinfeldCenter.hom_ext (α.hom.naturality f))

variable [Q.Monoidal] [U.Monoidal] [U'.Monoidal] [H.Monoidal]

/-- The lifted isomorphism is monoidal if the one of underlying functors is. -/
theorem centerPairingIso_isMonoidal
    (α : Q ⋙ H ⋙ Canon.DrinfeldCenter.forget T.carrier ≅
      (U ⋙ Canon.DrinfeldCenter.forget C.carrier).prod
        (U' ⋙ Canon.DrinfeldCenter.forget D.carrier) ⋙ X.box)
    [NatTrans.IsMonoidal α.hom]
    (h : ∀ x p, ((H.obj (Q.obj x)).2.β (X.box.obj p)).hom ≫ X.box.obj p ◁ α.hom.app x =
      α.hom.app x ▷ X.box.obj p ≫ Canon.pairCrossing X.box (U.obj x.1) (U'.obj x.2) p) :
    NatTrans.IsMonoidal (centerPairingIso X α h).hom where
  unit := by
    apply Canon.DrinfeldCenter.hom_ext
    have e := NatTrans.IsMonoidal.unit (τ := α.hom)
    simp only [Functor.LaxMonoidal.comp_ε] at e ⊢
    change ((ε H).f ≫ (H.map (ε Q)).f) ≫ α.hom.app _ =
      (ε X.box ≫ X.box.map (𝟙 _)) ≫ X.box.map (Prod.mkHom (ε U).f (ε U').f)
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    change ((𝟙 _ ≫ (ε H).f) ≫ (H.map (ε Q)).f) ≫ α.hom.app _ =
      ε X.box ≫ X.box.map (Prod.mkHom (𝟙 _ ≫ (ε U).f) (𝟙 _ ≫ (ε U').f)) at e
    erw [Category.id_comp, Category.id_comp, Category.id_comp] at e
    exact e
  tensor x y := by
    apply Canon.DrinfeldCenter.hom_ext
    have e := NatTrans.IsMonoidal.tensor (τ := α.hom) x y
    simp only [Functor.LaxMonoidal.comp_μ] at e ⊢
    change ((μ H (Q.obj x) (Q.obj y)).f ≫ (H.map (μ Q x y)).f) ≫ α.hom.app _ =
      (α.hom.app x ⊗ₘ α.hom.app y) ≫
        (μ X.box ((U.obj x.1).1, (U'.obj x.2).1) ((U.obj y.1).1, (U'.obj y.2).1) ≫
          X.box.map (𝟙 _)) ≫ X.box.map (Prod.mkHom (μ U x.1 y.1).f (μ U' x.2 y.2).f)
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    change ((𝟙 _ ≫ (μ H (Q.obj x) (Q.obj y)).f) ≫ (H.map (μ Q x y)).f) ≫ α.hom.app _ =
      (α.hom.app x ⊗ₘ α.hom.app y) ≫
        μ X.box ((U.obj x.1).1, (U'.obj x.2).1) ((U.obj y.1).1, (U'.obj y.2).1) ≫
          X.box.map (Prod.mkHom (𝟙 _ ≫ (μ U x.1 y.1).f) (𝟙 _ ≫ (μ U' x.2 y.2).f)) at e
    erw [Category.id_comp, Category.id_comp, Category.id_comp] at e
    exact e

end Lift

section Product

set_option backward.isDefEq.respectTransparency false

variable {A A' AA B B' BB : BrTensCat k} {C : CentralAlg A B} {C' : CentralAlg A' B'}
  {PA : BrTensCat.Product A A' AA} {PB : BrTensCat.Product B B' BB}
  {E : Canon.CentralAlgebra (br AA) (br BB)}
  (π : Canon.CentralAlgebraProduct (brProduct PA) (brProduct PB) (alg C) (alg C') E)

/-- The central functor of a central algebra, with values in `Canon.DrinfeldCenter`. -/
@[reducible]
noncomputable def centralFunctorOther (Z : CentralAlg A B) :
    A.carrier × B.bop.carrier ⥤ Canon.DrinfeldCenter (tens Z.toTensCat).carrier :=
  Z.functor

noncomputable instance centralFunctorOtherMonoidal (Z : CentralAlg A B) :
    (centralFunctorOther Z).Monoidal :=
  Z.monoidal

/-- The central functor is, monoidally, the tensor product of its restrictions. -/
theorem isMonoidal_prodSectIso_functor (Z : CentralAlg A B) :
    NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso (centralFunctorOther Z)).hom :=
  PrTensorLemmas.isMonoidal_prodSectIso (centralFunctorOther Z) rfl (fun _ _ => rfl) rfl
    (fun _ _ => rfl) Z.isProdBraided

/-- Pairing central objects of the factors of a product of central algebras is braided. -/
@[instance_reducible]
noncomputable def productPairingBraided {P : Canon.CentralAlgebra (br AA) (br BB)}
    (ρ : Canon.CentralAlgebraProduct (brProduct PA) (brProduct PB) (alg C) (alg C') P) :
    ρ.toTensorCatProduct.centerPairing.Braided :=
  Canon.TensorCatProduct.centerPairingBraided ρ.toTensorCatProduct

attribute [local instance] productPairingBraided

/-- The comparison of the central functors of a product, on the first slot. -/
noncomputable def leftSlotIso :
    PA.functor ⋙ E.central.left ≅
      (Prod.sectL A.carrier (𝟙_ B.bop.carrier) ⋙ centralFunctorOther C).prod
        (Prod.sectL A'.carrier (𝟙_ B'.bop.carrier) ⋙ centralFunctorOther C') ⋙
          π.toTensorCatProduct.centerPairing :=
  centerPairingIso π.toTensorCatProduct π.leftIso π.leftIso_crossing

/-- The comparison of the central functors of a product, on the second slot. -/
noncomputable def rightSlotIso :
    PB.functor ⋙ E.central.right ≅
      (Prod.sectR (𝟙_ A.carrier) B.bop.carrier ⋙ centralFunctorOther C).prod
        (Prod.sectR (𝟙_ A'.carrier) B'.bop.carrier ⋙ centralFunctorOther C') ⋙
          π.toTensorCatProduct.centerPairing :=
  centerPairingIso π.toTensorCatProduct π.rightIso π.rightIso_crossing

theorem leftSlotIso_isMonoidal : NatTrans.IsMonoidal (leftSlotIso π).hom :=
  haveI := π.leftIso_isMonoidal
  centerPairingIso_isMonoidal (Q := PA.functor) π.toTensorCatProduct π.leftIso π.leftIso_crossing

theorem rightSlotIso_isMonoidal : NatTrans.IsMonoidal (rightSlotIso π).hom :=
  haveI := π.rightIso_isMonoidal
  centerPairingIso_isMonoidal (Q := PB.functor) π.toTensorCatProduct π.rightIso π.rightIso_crossing

/-- The central functor of the product on a pair of pairs, in the centre. -/
noncomputable def centralPairIso (p : A.carrier × B.bop.carrier)
    (p' : A'.carrier × B'.bop.carrier) :=
  pairIso (T := centralFunctorOther C) (T' := centralFunctorOther C') (leftSlotIso π)
    (rightSlotIso π) p p'

/-- A `Canon.CentralAlgebraProduct` as a `PrTensor.CentralAlg.Product`. -/
noncomputable def algProductBack : CentralAlg.Product C C' PA PB (algBack E) where
  toProduct := tensProductBack π.toTensorCatProduct
  centralIso p p' := ((Canon.DrinfeldCenter.forget _).mapIso (centralPairIso π p p')).symm
  centralIso_naturality {p q p' q'} f f' := by
    have h := congrArg (fun t => t.f) (pairIso_naturality (T := centralFunctorOther C)
      (T' := centralFunctorOther C') (leftSlotIso π) (rightSlotIso π) f f')
    simp only [Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm
  centralIso_tensor p q p' q' := by
    have := leftSlotIso_isMonoidal π
    have := rightSlotIso_isMonoidal π
    have := isMonoidal_prodSectIso_functor C
    have := isMonoidal_prodSectIso_functor C'
    have h₀ := pairIso_tensor (T := centralFunctorOther C)
      (T' := centralFunctorOther C') (leftSlotIso π) (rightSlotIso π) p q p' q'
    rw [← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc, ← Category.assoc] at h₀
    have h := congrArg (fun t => t.f) h₀
    simp only [Iso.symm_hom]
    rw [← Category.assoc, Iso.comp_inv_eq, ← tensorIso_inv, Category.assoc, Iso.eq_inv_comp]
    let _ := π.toTensorCatProduct.monoidal
    refine Eq.trans ?_ (h.symm.trans ?_)
    · change _ = _ ≫ (μ π.box (_, _) (_, _) ≫ π.box.map (𝟙 _)) ≫ _
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    · rfl
  centralIso_unit := by
    have := leftSlotIso_isMonoidal π
    have := rightSlotIso_isMonoidal π
    have := isMonoidal_prodSectIso_functor C
    have := isMonoidal_prodSectIso_functor C'
    have h₀ := pairIso_unit (T := centralFunctorOther C)
      (T' := centralFunctorOther C') (leftSlotIso π) (rightSlotIso π)
    rw [← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc, ← Category.assoc] at h₀
    have h := congrArg (fun t => t.f) h₀
    simp only [Iso.symm_hom]
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    let _ := π.toTensorCatProduct.monoidal
    refine Eq.trans ?_ (h.symm.trans ?_)
    · change _ = (_ ≫ π.box.map (𝟙 _)) ≫ _
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    · exact Category.assoc _ _ _
  centralIso_halfBraiding p p' c c' := by
    have h := (centralPairIso π p p').inv.comm (π.box.obj (c, c'))
    have h' := π.toTensorCatProduct.centerPairing_β ((centralFunctorOther C).obj p)
      ((centralFunctorOther C').obj p') (c, c')
    refine h.trans ((congrArg (· ≫ _) h').trans ?_)
    simp only [Canon.pairCrossing, Category.assoc]
    rfl

end Product

/-- Two central algebras have a product over any products of their sources and targets. -/
theorem exists_algProduct {A A' AA B B' BB : BrTensCat k} (PA : BrTensCat.Product A A' AA)
    (PB : BrTensCat.Product B B' BB) (C : CentralAlg A B) (C' : CentralAlg A' B') :
    ∃ E : CentralAlg AA BB, Nonempty (CentralAlg.Product C C' PA PB E) := by
  obtain ⟨P, box, h⟩ := (alg C).toPresentableLinearCategory.exists_deligneKellyProduct
    (alg C').toPresentableLinearCategory
  obtain ⟨E, -, ⟨π⟩⟩ := h.exists_centralAlgebraProduct (brProduct PA)
    (brProduct PB) (alg C) (alg C')
  exact ⟨algBack E, ⟨algProductBack π⟩⟩

end BraidedDualizability
