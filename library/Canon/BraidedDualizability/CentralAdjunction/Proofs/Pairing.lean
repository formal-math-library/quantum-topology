import Canon.BraidedDualizability.CentralAdjunction.Proofs.CentralIso
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.Mop

/-!
# Pairings of a central algebra with its two opposites

A pairing of central algebras moves along an isomorphism of central structures on either side,
keeping its functor. Translating a `Canon.CentralAlgebra` to a `PrTensor.CentralAlg` and back
changes its central structure only by such an isomorphism, so the translation of a
`PrTensor.CentralAlg` is paired, by equivalences, with those of its two opposites.

* `BraidedDualizability.algBackIso`: a translation there and back changes the central structure by
  an isomorphism.
* `BraidedDualizability.pairingMoveRight`, `BraidedDualizability.pairingMoveLeft`: pairings moved
  along isomorphisms of central structures.
* `BraidedDualizability.mopAlg`, `BraidedDualizability.mopInvAlg`: the two opposites.
* `BraidedDualizability.mopAlgPairing`, `BraidedDualizability.mopInvAlgPairing`: their pairings,
  whose functors are equivalences.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability

universe u

variable {k : Type u} [Field k]

section Round

open Canon.Bridge.PrTensorCells

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided

variable {A B : PrTensor.BrTensCat k} (Z : Canon.CentralAlgebra (br A) (br B))

/-- A `Canon.CentralAlgebra`, translated to a `PrTensor.CentralAlg` and back, has an isomorphic
central structure. -/
noncomputable def algBackIso :
    CentralStructureIso (alg (algBack Z)).central Z.central where
  leftIso := PrTensorLemmas.sectLCompProdCompTensorIso Z.central.left
    (Z.central.right : B.bop.carrier ⥤ Center (tensBack Z.toTensorCat).carrier)
  leftIso_isMonoidal := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso Z.central.left
    (Z.central.right : B.bop.carrier ⥤ Center (tensBack Z.toTensorCat).carrier)
    rfl (fun _ _ => rfl)
  rightIso := PrTensorLemmas.sectRCompProdCompTensorIso Z.central.left
    (Z.central.right : B.bop.carrier ⥤ Center (tensBack Z.toTensorCat).carrier)
  rightIso_isMonoidal := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso Z.central.left
    (Z.central.right : B.bop.carrier ⥤ Center (tensBack Z.toTensorCat).carrier)
    rfl (fun _ _ => rfl)

end Round

section Move

section Generic

variable {D E : Type*} [Category D] [MonoidalCategory D] [Category E] [MonoidalCategory E]

/-- A morphism out of the image of an object that respects crossings still does so after
precomposition with the image of a morphism that commutes with the crossings. -/
theorem crossing_map_comp (F : D ⥤ E) [F.Monoidal] {X Y d : D} {R : E} (f : X ⟶ Y)
    (σ : X ⊗ d ⟶ d ⊗ X) (τ : Y ⊗ d ⟶ d ⊗ Y) (g : F.obj Y ⟶ R)
    (β : R ⊗ F.obj d ⟶ F.obj d ⊗ R) (hf : f ▷ d ≫ τ = σ ≫ d ◁ f)
    (h : F.map τ ≫ δ F d Y ≫ F.obj d ◁ g = δ F Y d ≫ g ▷ F.obj d ≫ β) :
    F.map σ ≫ δ F d X ≫ F.obj d ◁ (F.map f ≫ g) =
      δ F X d ≫ (F.map f ≫ g) ▷ F.obj d ≫ β := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, δ_natural_right_assoc,
    ← Functor.map_comp_assoc, ← hf, Functor.map_comp_assoc, h, ← δ_natural_left_assoc]
  simp

/-- A morphism that respects crossings still does so after postcomposition with a morphism that
commutes with the crossings. -/
theorem crossing_comp_map {W V L R R' X : E} (a : W ⟶ V) (b : V ⟶ X ⊗ L) (c : W ⟶ L ⊗ X)
    (g : L ⟶ R) (m : R ⟶ R') (β : R ⊗ X ⟶ X ⊗ R) (β' : R' ⊗ X ⟶ X ⊗ R')
    (hm : m ▷ X ≫ β' = β ≫ X ◁ m) (h : a ≫ b ≫ X ◁ g = c ≫ g ▷ X ≫ β) :
    a ≫ b ≫ X ◁ (g ≫ m) = c ≫ (g ≫ m) ▷ X ≫ β' := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, reassoc_of% h, Category.assoc, hm]

end Generic

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {C : Canon.CentralAlgebra A B}
  {D : Canon.CentralAlgebra B A} (h : Canon.CentralAlgebra.MopPairing C D)

/-- A pairing moves along an isomorphism of the central structures of the paired algebra, with
the same functor. -/
noncomputable def pairingMoveRight
    {s : Canon.CentralStructure k B.carrier A.carrier D.carrier}
    (e : CentralStructureIso s D.central) :
    Canon.CentralAlgebra.MopPairing C ⟨D.toTensorCat, s⟩ where
  functor := h.functor
  monoidal := h.monoidal
  cocontinuous := h.cocontinuous
  leftIso := Functor.isoWhiskerRight
    (Functor.isoWhiskerRight e.leftIso (Canon.DrinfeldCenter.forget D.carrier)) h.functor ≪≫
      h.leftIso
  leftIso_isMonoidal := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ h.leftIso_isMonoidal
    exact inferInstance
  leftIso_crossing b d :=
    crossing_map_comp h.functor (e.leftIso.hom.app b).f _ _ _ _
      ((e.leftIso.hom.app b).comm d) (h.leftIso_crossing b d)
  rightIso := Functor.isoWhiskerRight
    (Functor.isoWhiskerRight e.rightIso (Canon.DrinfeldCenter.forget D.carrier)) h.functor ≪≫
      h.rightIso
  rightIso_isMonoidal := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ h.rightIso_isMonoidal
    exact inferInstance
  rightIso_crossing a d :=
    crossing_map_comp h.functor (e.rightIso.hom.app a).f _ _ _ _
      ((e.rightIso.hom.app a).comm d) (h.rightIso_crossing a d)

open Canon.DrinfeldCenter in
/-- A pairing moves along an isomorphism of the central structures of the algebra acted on, with
the same functor. -/
noncomputable def pairingMoveLeft
    {s : Canon.CentralStructure k A.carrier B.carrier C.carrier}
    (e : CentralStructureIso C.central s) :
    Canon.CentralAlgebra.MopPairing ⟨C.toTensorCat, s⟩ D where
  functor := h.functor
  monoidal := h.monoidal
  cocontinuous := h.cocontinuous
  leftIso := h.leftIso ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerRight e.rightIso mopFunctor) (forget C.carrierᴹᵒᵖ)
  leftIso_isMonoidal := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.leftIso_isMonoidal ?_
    exact inferInstance
  leftIso_crossing b d :=
    crossing_comp_map _ _ _ _ _ _ _
      ((mopFunctor.map (e.rightIso.hom.app b)).comm (h.functor.obj d)) (h.leftIso_crossing b d)
  rightIso := h.rightIso ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerRight e.leftIso mopFunctorInv) (forget C.carrierᴹᵒᵖ)
  rightIso_isMonoidal := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.rightIso_isMonoidal ?_
    exact inferInstance
  rightIso_crossing a d :=
    crossing_comp_map _ _ _ _ _ _ _
      ((mopFunctorInv.map (e.leftIso.hom.app a)).comm (h.functor.obj d))
      (h.rightIso_crossing a d)

end Move

section Opposites

open Canon.Bridge.PrTensorCells

variable {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B)

/-- The opposite of a central algebra, a central algebra in the other direction. -/
noncomputable def mopAlg : PrTensor.CentralAlg B A :=
  algBack (alg C).mop

/-- The other opposite of a central algebra, with the braiding and its inverse exchanged. -/
noncomputable def mopInvAlg : PrTensor.CentralAlg B A :=
  algBack (alg C).mopInv

/-- A central algebra is paired with its opposite. -/
noncomputable def mopAlgPairing :
    Canon.CentralAlgebra.MopPairing (alg C) (alg (mopAlg C)) :=
  pairingMoveRight (alg C).mopPairing (algBackIso (alg C).mop)

/-- The other opposite of a central algebra is paired with it. -/
noncomputable def mopInvAlgPairing :
    Canon.CentralAlgebra.MopPairing (alg (mopInvAlg C)) (alg C) :=
  pairingMoveLeft (alg C).mopInvPairing (algBackIso (alg C).mopInv).symm

instance isEquivalence_mopAlgPairing : (mopAlgPairing C).functor.IsEquivalence :=
  (alg C).isEquivalence_mopPairing

instance isEquivalence_mopInvAlgPairing : (mopInvAlgPairing C).functor.IsEquivalence :=
  (alg C).isEquivalence_mopInvPairing

end Opposites

end BraidedDualizability
