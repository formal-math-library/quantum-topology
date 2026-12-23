/-
The comparison of composites of the pseudofunctor on labels.
-/
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.LabelFunctor
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.WitnessIso

/-!
# Composites of labels under a map of presented spaces

In a space presented as `BrTens` the witnesses with labels as their sides identify the labels of
presented composites with the composites of the labels, naturally in the 2-morphisms. When a map
from a space presented as a sub-4-category of `BrTens` carries such witnesses to such witnesses,
its pseudofunctor on labels compares composites by these identifications, up to automorphisms of
the composites.

* `BraidedDualizability.RigidSpace.CompositeIso`: natural identifications of composites.
* `BraidedDualizability.RigidSpace.exists_compositeIso`: those of the pseudofunctor.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Simplicial HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.RigidSpace

open Reading RigidField

/-- Other names for the values of a pseudofunctor do not change the classes of its comparisons of
composites. -/
theorem arrow_withNames_mapComp {W : SimplicialObject (SimplicialObject SSet.{v})} {T : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace T} {h : IsMarked σ} {M : Type u₁} [Bicategory.{w₁, v₁} M]
    (H : M ⥤ᵖ MarkedBicat h) (G : M ⥤q MarkedBicat h) (e : H.toPrefunctor = G) {x y z : M}
    (f : x ⟶ y) (g : y ⟶ z) {k : x ⟶ z} (η : k ⟶ f ≫ g) :
    HoPoint.arrow (p := (G.map k).point) (q := (G.map f ≫ G.map g).point)
        ((H.withNames G e).map₂ η ≫ ((H.withNames G e).mapComp f g).hom) =
      HoPoint.arrow (p := (H.map k).point) (q := (H.map f ≫ H.map g).point)
        (H.map₂ η ≫ (H.mapComp f g).hom) := by
  subst e
  rfl

/-- An identification of a composite in the target of transported data, as an automorphism of the
composite up to the comparison of composites, and its image under a pseudofunctor. -/
theorem map₂_preimageIso_comp_mapComp {B C : Type*} [Bicategory B] [Bicategory C] {I : Type*}
    (D : TransportData B I) (G : B ⥤ᵖ C) {X Y Z : D.Index} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : (D.map X Z).obj (f ≫ g) ≅ (D.map X Y).obj f ≫ (D.map Y Z).obj g) :
    (D.pseudofunctor.comp G).map₂ ((D.map X Z).preimageIso (i ≪≫ (D.mapComp f g).symm)).hom ≫
        ((D.pseudofunctor.comp G).mapComp f g).hom =
      G.map₂ i.hom ≫ (G.mapComp _ _).hom := by
  change G.map₂ ((D.map X Z).map ((D.map X Z).preimage (i.hom ≫ (D.mapComp f g).inv))) ≫
    G.map₂ (D.mapComp f g).hom ≫ (G.mapComp _ _).hom = _
  rw [Functor.map_preimage, ← PrelaxFunctor.map₂_comp_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

variable {k : Type u} [Field k] {S : SubBrTens k} {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P' : BrTensPresentation S A'} {P : BrTensPresentation (⊤ : SubBrTens k) A} {F : A' ⟶ A}

variable (P) in
/-- Identifications of the presented composites with those of the bicategory, natural in the
2-morphisms. -/
structure CompositeIso (X Y Z : LabelBicat P) where
  /-- The identification. -/
  iso (τ : Reading.OneTriple X.val Y.val Z.val) :
    labelHom P (markedComparison P.complete) (i := X) (j := Z) τ.1.2.2 ≅
      labelHom P (markedComparison P.complete) (i := X) (j := Y) τ.1.1 ≫
        labelHom P (markedComparison P.complete) (i := Y) (j := Z) τ.1.2.1
  natural {τ τ' : Reading.OneTriple X.val Y.val Z.val}
    (M : (⊤ : SubBrTens k).Two τ.1.1 τ'.1.1) (N : (⊤ : SubBrTens k).Two τ.1.2.1 τ'.1.2.1)
    (Q : (⊤ : SubBrTens k).Two τ.1.2.2 τ'.1.2.2)
    (c : CenteredBimod.HComposite M.1 N.1 τ.2 τ'.2 Q.1) :
    labelCell P _ (i := X) (j := Z) (twoMor P (markedComparison P.complete) Q) ≫ (iso τ').hom =
      (iso τ).hom ≫
        labelCell P _ (i := X) (j := Y) (twoMor P (markedComparison P.complete) M) ▷ _ ≫
          _ ◁ labelCell P _ (i := Y) (j := Z) (twoMor P (markedComparison P.complete) N)

/-- The identifications of witnesses are natural in the 2-morphisms. -/
theorem twoClass_comp_witnessIso {X Y Z : LabelBicat P} {t}
    (ht : IsOneWitness P.toBrTensLabels X.val Y.val Z.val t)
    {τ τ' : Reading.OneTriple X.val Y.val Z.val}
    (M : (⊤ : SubBrTens k).Two τ.1.1 τ'.1.1) (N : (⊤ : SubBrTens k).Two τ.1.2.1 τ'.1.2.1)
    (Q : (⊤ : SubBrTens k).Two τ.1.2.2 τ'.1.2.2)
    (c : CenteredBimod.HComposite M.1 N.1 τ.2 τ'.2 Q.1) :
    (markedHom P.complete (P.obj X.val) (P.obj Z.val)).map (twoClass P Q) ≫
        (witnessIso P.complete (t τ') (ht.first τ') (ht.second τ') (ht.third τ')).hom =
      (witnessIso P.complete (t τ) (ht.first τ) (ht.second τ) (ht.third τ)).hom ≫
        (markedHom P.complete (P.obj X.val) (P.obj Y.val)).map (twoClass P M) ▷ _ ≫
          _ ◁ (markedHom P.complete (P.obj Y.val) (P.obj Z.val)).map (twoClass P N) :=
  ht.witnessIso_natural P.complete (τ := τ) (τ' := τ') ⟨(M, N, Q), c⟩

/-- Witnesses with the labels as their sides give identifications of composites. -/
def CompositeIso.ofWitness {X Y Z : LabelBicat P} {t}
    (ht : IsOneWitness P.toBrTensLabels X.val Y.val Z.val t) : CompositeIso P X Y Z where
  iso τ := witnessIso P.complete (t τ) (ht.first τ) (ht.second τ) (ht.third τ)
  natural M N Q c := twoClass_comp_witnessIso ht M N Q c

variable {h : P'.toBrTensLabels.IsCarried P.toBrTensLabels F}

/-- **The pseudofunctor on labels compares composites** by natural identifications, up to
automorphisms of the composites. -/
theorem exists_compositeIso (hc : CarriesComposites h) (X Y Z : LabelBicat P') :
    ∃ ψ : CompositeIso P (topIndex P X) (topIndex P Y) (topIndex P Z),
      ∀ (f : X ⟶ Y) (g : Y ⟶ Z), ∃ a : f ≫ g ≅ f ≫ g,
        (labelFunctor h).map₂ a.hom ≫ ((labelFunctor h).mapComp f g).hom =
          (ψ.iso ⟨(topHom P f, topHom P g, topHom P (f ≫ g)),
            (oneComposite S ((oneLabels P').label _ f) ((oneLabels P').label _ g)).2⟩).hom := by
  obtain ⟨t', t, ht', ht, e⟩ := hc X.val Y.val Z.val
  refine ⟨.ofWitness ht, fun f g => ?_⟩
  let τ := oneComposite S ((oneLabels P').label _ f) ((oneLabels P').label _ g)
  let D := (oneLabels P').transportData (markedComparison P'.complete)
  let i : (D.map X Z).obj (f ≫ g) ≅ (D.map X Y).obj f ≫ (D.map Y Z).obj g :=
    witnessIso P'.complete (t' τ) (ht'.first τ) (ht'.second τ) (ht'.third τ)
  refine ⟨(D.map X Z).preimageIso (i ≪≫ (D.mapComp f g).symm), HoPoint.arrow_injective ?_⟩
  refine (arrow_withNames_mapComp _ _ (toPrefunctor_eq h) f g _).trans
    ((congrArg HoPoint.arrow (map₂_preimageIso_comp_mapComp D
      (cellsPseudofunctor P'.complete.1.1 P.complete.1.1 (F.app (1 : ℕ))) f g i)).trans ?_)
  exact arrow_map_witnessIso P'.complete P.complete (F.app (1 : ℕ)) (h.obj X.val) (h.obj Y.val)
    (h.obj Z.val) (e τ) _ _ _ _ _ _

end BraidedDualizability.RigidSpace

end
