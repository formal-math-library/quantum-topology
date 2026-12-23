import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.BrTensDuality
import Canon.BraidedDualizability.CentralAdjunction.Proofs.BimoduleTransport
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Invertible
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Transport

/-!
# Equivalence of central algebras by cells is equivalence in the Morita theory

Equivalence of central algebras by centered bimodule categories is Morita equivalence in the
library under `Canon.Other`, and the latter depends on the central structures only up to
isomorphism.

* `BraidedDualizability.Invertible.isEquivalentOne_iff`: the two equivalences of central algebras.
-/

universe w v₁ v₂ v₃ v₄ v₅ v₆ v₇ u u₁ u₂ u₃ u₄ u₅ u₆ u₇

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

open Canon.Bridge.PrTensorCells

namespace CenteredTransport

section

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₄} [Category.{v₄} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {F F' : A ⥤ Canon.DrinfeldCenter C} [F.Monoidal] [F'.Monoidal]
  {G G' : A ⥤ Canon.DrinfeldCenter D} [G.Monoidal] [G'.Monoidal]
  {H H' : A ⥤ Canon.DrinfeldCenter E} [H.Monoidal] [H'.Monoidal]
  {M : Type u₅} [Category.{v₅} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]
  {N : Type u₆} [Category.{v₆} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [Canon.BimoduleCategory k D E N]
  {P : Type u₇} [Category.{v₇} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [Canon.BimoduleCategory k C E P]
  {T : Canon.BimoduleBalancedFunctor k C D E M N P}
  {η : Canon.CenteredStructure k F G M} {η' : Canon.CenteredStructure k G H N}
  {θ : Canon.CenteredStructure k F H P}

/-- A composite of centred structures moved along the source. -/
theorem carriesCentering_mapSource (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    (h : T.CarriesCentering η η' θ) :
    T.CarriesCentering (mapSource φ η) η' (mapSource φ θ) := fun a m n => by
  rw [mapSource_iso_hom, mapSource_iso_hom, Category.assoc, h a m n,
    reassoc_of% (T.leftIso_naturality_left (φ.inv.app a).f m n), Functor.map_comp,
    NatTrans.comp_app]
  simp only [Category.assoc]

/-- A composite of centred structures moved along the target. -/
theorem carriesCentering_mapTarget (ψ : H ≅ H') [NatTrans.IsMonoidal ψ.hom]
    (h : T.CarriesCentering η η' θ) :
    T.CarriesCentering η (mapTarget ψ η') (mapTarget ψ θ) := fun a m n => by
  rw [mapTarget_iso_hom, mapTarget_iso_hom, Category.assoc, T.rightIso_naturality_right,
    reassoc_of% (h a m n), Functor.map_comp]

/-- A composite of centred structures is kept when the middle central functor is replaced by an
isomorphic one. -/
theorem carriesCentering_middle (φ : G ≅ G') [NatTrans.IsMonoidal φ.hom]
    (h : T.CarriesCentering η η' θ) :
    T.CarriesCentering (mapTarget φ η) (mapSource φ η') θ := fun a m n => by
  have hi : (φ.hom.app a).f ≫ (φ.inv.app a).f = 𝟙 _ :=
    congrArg Center.Hom.f (φ.hom_inv_id_app a)
  rw [h a m n, mapTarget_iso_hom, mapSource_iso_hom, Functor.map_comp, NatTrans.comp_app,
    Functor.map_comp, Category.assoc,
    reassoc_of% (T.balance_naturality_middle m (φ.hom.app a).f n),
    ← Functor.map_comp_assoc, ← MonoidalLeftAction.comp_actionHomLeft, hi,
    MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, Category.id_comp]

end

end CenteredTransport

namespace CentralStructureIso

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

/-- A vertical composite moved along the source. -/
theorem isComposite_source (e : CentralStructureIso s t) {D E : Canon.CentralAlgebra A B}
    {M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D}
    {N : Canon.CenteredBimodule D E}
    {P : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) E}
    (h : M.IsComposite N P) : (e.source M).IsComposite N (e.source P) := by
  obtain ⟨U, hU, hl, hr⟩ := h
  exact ⟨U, hU, CenteredTransport.carriesCentering_mapSource e.leftIso hl,
    CenteredTransport.carriesCentering_mapSource e.rightIso hr⟩

/-- A vertical composite moved along the target. -/
theorem isComposite_target (e : CentralStructureIso s t) {C D : Canon.CentralAlgebra A B}
    {M : Canon.CenteredBimodule C D}
    {N : Canon.CenteredBimodule D (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    {P : Canon.CenteredBimodule C (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    (h : M.IsComposite N P) : M.IsComposite (e.target N) (e.target P) := by
  obtain ⟨U, hU, hl, hr⟩ := h
  exact ⟨U, hU, CenteredTransport.carriesCentering_mapTarget e.leftIso hl,
    CenteredTransport.carriesCentering_mapTarget e.rightIso hr⟩

/-- A vertical composite moved in the middle. -/
theorem isComposite_middle (e : CentralStructureIso s t) {C E : Canon.CentralAlgebra A B}
    {M : Canon.CenteredBimodule C (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    {N : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) E}
    {P : Canon.CenteredBimodule C E}
    (h : M.IsComposite N P) : (e.target M).IsComposite (e.source N) P := by
  obtain ⟨U, hU, hl, hr⟩ := h
  exact ⟨U, hU, CenteredTransport.carriesCentering_middle e.leftIso hl,
    CenteredTransport.carriesCentering_middle e.rightIso hr⟩

/-- Equivalence of central algebras depends on the central structure of the first one only up to
isomorphism. -/
theorem areEquivalent_left (e : CentralStructureIso s t) {D : Canon.CentralAlgebra A B}
    (h : (⟨T, s⟩ : Canon.CentralAlgebra A B).AreEquivalent D) :
    (⟨T, t⟩ : Canon.CentralAlgebra A B).AreEquivalent D := by
  obtain ⟨f⟩ := h
  refine ⟨⟨e.source f.hom, e.target f.inv, ?_, e.isComposite_middle f.inv_hom⟩⟩
  rw [← e.target_source_identityBimodule]
  exact e.isComposite_target (e.isComposite_source f.hom_inv)

/-- Equivalence of central algebras depends on the central structure of the second one only up to
isomorphism. -/
theorem areEquivalent_right (e : CentralStructureIso s t) {C : Canon.CentralAlgebra A B}
    (h : C.AreEquivalent (⟨T, s⟩ : Canon.CentralAlgebra A B)) :
    C.AreEquivalent (⟨T, t⟩ : Canon.CentralAlgebra A B) :=
  have symm : ∀ {C' D' : Canon.CentralAlgebra A B}, C'.AreEquivalent D' → D'.AreEquivalent C' :=
    fun ⟨f⟩ ↦ ⟨⟨f.inv, f.hom, f.inv_hom, f.hom_inv⟩⟩
  symm (e.areEquivalent_left (symm h))

end CentralStructureIso

namespace Invertible

variable {k : Type u} [Field k]

section

variable {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- An equivalence of centered bimodule categories gives one of the other part of the library, in the
opposite direction. -/
theorem areEquivalent_centered {M N : PrTensor.CenteredBimod C D}
    (e : Bicategory.Equivalence M N) : (centered N).AreEquivalent (centered M) :=
  ⟨centeredHom e.inv, (CategoryTheory.Equivalence.mk e.inv.toHom.toBimoduleFunctor.toFunctor
    e.hom.toHom.toBimoduleFunctor.toFunctor
    { hom := e.counit.inv.1
      inv := e.counit.hom.1
      hom_inv_id := congrArg Subtype.val e.counit.inv_hom_id
      inv_hom_id := congrArg Subtype.val e.counit.hom_inv_id }
    { hom := e.unit.inv.1
      inv := e.unit.hom.1
      hom_inv_id := congrArg Subtype.val e.unit.inv_hom_id
      inv_hom_id := congrArg Subtype.val e.unit.hom_inv_id }).isEquivalence_functor⟩

/-- Equivalence of central algebras by cells is equivalence in the other part of the library. -/
theorem isEquivalentOne_iff {X Y : (⊤ : PrTensor.SubBrTens k).Obj}
    (C D : (⊤ : PrTensor.SubBrTens k).One X Y) :
    IsEquivalentOne (⊤ : PrTensor.SubBrTens k) C D ↔ (alg C.1).AreEquivalent (alg D.1) := by
  constructor
  · rintro ⟨M, N, P, Q, ⟨p⟩, ⟨e, -, -⟩, ⟨q⟩, ⟨f, -, -⟩⟩
    exact ⟨⟨centered M.1, centered N.1,
      centered_regular (C := C.1) ▸ (isComposite_centered p).of_areEquivalent
        (areEquivalent_centered e),
      centered_regular (C := D.1) ▸ (isComposite_centered q).of_areEquivalent
        (areEquivalent_centered f)⟩⟩
  · rintro ⟨f⟩
    obtain ⟨p⟩ := nonempty_centeredComposite_centeredBack f.hom_inv
    obtain ⟨q⟩ := nonempty_centeredComposite_centeredBack f.inv_hom
    rw [centeredBack_identityBimodule] at p q
    exact ⟨⟨centeredBack f.hom, trivial⟩, ⟨centeredBack f.inv, trivial⟩,
      ⟨PrTensor.CenteredBimod.regular C.1, trivial⟩,
      ⟨PrTensor.CenteredBimod.regular D.1, trivial⟩,
      ⟨p⟩, ⟨Bicategory.Equivalence.id _, trivial, trivial⟩,
      ⟨q⟩, ⟨Bicategory.Equivalence.id _, trivial, trivial⟩⟩

end

end Invertible

end BraidedDualizability
