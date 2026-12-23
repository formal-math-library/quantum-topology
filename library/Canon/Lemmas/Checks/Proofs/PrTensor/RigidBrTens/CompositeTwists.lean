/-
The comparisons of presented composites of labels.
-/
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.CompositeIso
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.LabelFrames
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.RigidClasses

/-!
# Twists of composites

Natural identifications of presented composites of labels with the composites of the bicategory
differ from its own comparisons by twists, which are labelled and natural. Twists need not be
2-morphisms of `RigidBrTens`, but a 2-morphism belongs to it when its composite with a point does,
read through twists.

* `BraidedDualizability.RigidSpace.CompositeIso.twist`: the twist.
* `BraidedDualizability.RigidSpace.CompositeIso.twoMor_comp_twist`: it is natural.
* `BraidedDualizability.RigidSpace.isTwoIn_of_twist`: 2-morphisms read through twists.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

noncomputable section

universe u v

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidSpace

open Reading LevelOne RigidField

attribute [local instance] brBraided CentralAlg.leftAction CentralAlg.rightAction
  CenteredBimod.leftAction CenteredBimod.rightAction

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {X Y Z : LabelBicat P}

namespace CompositeIso

variable (ψ : CompositeIso P X Y Z) {p : X ⟶ Y} {C C' : Y ⟶ Z} {E E' : X ⟶ Z}
  (c : CentralAlg.Composite ((oneLabels P).label _ p).1 ((oneLabels P).label _ C).1
    ((oneLabels P).label _ E).1)
  (c' : CentralAlg.Composite ((oneLabels P).label _ p).1 ((oneLabels P).label _ C').1
    ((oneLabels P).label _ E').1)

/-- A presented composite is the chosen one, by the natural identifications. -/
def twist : E ≅ p ≫ C :=
  (((oneLabels P).transportData (markedComparison P.complete)).map X Z).preimageIso
    (ψ.iso ⟨(p, C, E), c⟩ ≪≫
      (((oneLabels P).transportData (markedComparison P.complete)).mapComp p C).symm)

/-- The twist, followed by the comparison of composites. -/
theorem labelCell_twist : labelCell P (markedComparison P.complete) (ψ.twist c).hom ≫
    (((oneLabels P).transportData (markedComparison P.complete)).mapComp p C).hom =
      (ψ.iso ⟨(p, C, E), c⟩).hom := by
  simp [labelCell, twist]

variable {c c'}

/-- The twists are natural. -/
theorem twoMor_comp_twist
    {N : (⊤ : SubBrTens k).Two ((oneLabels P).label (markedComparison P.complete) C)
      ((oneLabels P).label (markedComparison P.complete) C')}
    {Q : (⊤ : SubBrTens k).Two ((oneLabels P).label (markedComparison P.complete) E)
      ((oneLabels P).label (markedComparison P.complete) E')}
    (h : CenteredBimod.HComposite (CenteredBimod.regular ((oneLabels P).label _ p).1) N.1 c c'
      Q.1) :
    twoMor P (markedComparison P.complete) Q ≫ (ψ.twist c').hom =
      (ψ.twist c).hom ≫ p ◁ twoMor P (markedComparison P.complete) N := by
  let D := (oneLabels P).transportData (markedComparison P.complete)
  have e := ψ.natural (τ := ⟨(p, C, E), c⟩) (τ' := ⟨(p, C', E'), c'⟩)
    (regularTwo P (markedComparison P.complete) p) N Q h
  have hr : labelCell P (markedComparison P.complete)
      (twoMor P _ (regularTwo P (markedComparison P.complete) p)) = 𝟙 _ :=
    (congrArg (D.map X Y).map (twoMor_regular P)).trans ((D.map X Y).map_id p)
  refine (D.map X Z).map_injective ?_
  rw [← cancel_mono (D.mapComp p C').hom, Functor.map_comp, Functor.map_comp, Category.assoc,
    D.map_whiskerLeft]
  refine (congrArg (labelCell P _ (twoMor P (markedComparison P.complete) Q) ≫ ·)
      (ψ.labelCell_twist c')).trans (e.trans ?_)
  rw [hr, id_whiskerRight, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((congrArg (· ≫ _) (ψ.labelCell_twist c)).symm.trans (Category.assoc _ _ _))

end CompositeIso

variable {R : SubBrTens k} (hR : R.IsRigidBrTens) {C C' : Y ⟶ Z}
  {E E' : vectObj P (markedComparison P.complete) ⟶ Z}
  (ψ : CompositeIso P (vectObj P (markedComparison P.complete)) Y Z)
  {c : CentralAlg.Composite
    ((oneLabels P).label _ (pointLabel P (markedComparison P.complete) Y)).1
    ((oneLabels P).label _ C).1 ((oneLabels P).label _ E).1}
  {c' : CentralAlg.Composite
    ((oneLabels P).label _ (pointLabel P (markedComparison P.complete) Y)).1
    ((oneLabels P).label _ C').1 ((oneLabels P).label _ E').1}

include hR in
/-- A 2-morphism whose composite with the point, read through the twists, is in `RigidBrTens` is
in `RigidBrTens`. -/
theorem isTwoIn_of_twist (hC : IsOneIn P _ R C) (hC' : IsOneIn P _ R C') (hE : IsOneIn P _ R E)
    (hE' : IsOneIn P _ R E') {θ : C ⟶ C'}
    (h : IsTwoIn P _ R ((ψ.twist c).hom ≫ pointLabel P _ Y ◁ θ ≫ (ψ.twist c').inv)) :
    IsTwoIn P _ R θ := by
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P θ
  obtain ⟨Q, -, ⟨q⟩⟩ := Closure.exists_two_hcomposite (⊤ : SubBrTens k) c c'
    (CenteredBimod.regular ((oneLabels P).label _ (pointLabel P _ Y)).1) N.1 trivial trivial
  rw [← reassoc_of% ψ.twoMor_comp_twist (N := N) (Q := ⟨Q, trivial⟩) q, Iso.hom_inv_id,
    Category.comp_id, isTwoIn_twoMor_iff hR hE hE'] at h
  refine (isTwoIn_twoMor_iff hR hC hC' N).2 ?_
  obtain ⟨L, _, hL⟩ : ∃ L : N.1.carrier ⥤ Q.carrier, L.IsEquivalence ∧ IsCocontinuousLinear k L :=
    ⟨_, isEquivalence_hcomposite_snd (isEquivalence_right_point Y.val.1) q,
      q.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 _⟩
  have : L.asEquivalence.functor.Additive := hL.1
  have : L.asEquivalence.functor.Linear k := hL.2.1
  have : L.inv.Additive := inferInstanceAs L.asEquivalence.inverse.Additive
  have : L.inv.Linear k := inferInstanceAs (L.asEquivalence.inverse.Linear k)
  exact PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k L.inv h

include hR in
/-- Two presented composites of 1-morphisms of `RigidBrTens` differ by a 2-morphism of it. -/
theorem isTwoIn_twist_change {c₁ : CentralAlg.Composite
    ((oneLabels P).label _ (pointLabel P (markedComparison P.complete) Y)).1
    ((oneLabels P).label _ C).1 ((oneLabels P).label _ E').1}
    (hY : R.obj Y.val.1) (hC : IsOneIn P _ R C) :
    IsTwoIn P _ R ((ψ.twist c).hom ≫ (ψ.twist c₁).inv) := by
  have hp := point_isOneIn (P := P) (C₀ := markedComparison P.complete) hR Y hY
  obtain ⟨Q, hQ, ⟨q⟩⟩ := Closure.exists_two_hcomposite R c c₁
    (CenteredBimod.regular ((oneLabels P).label _ (pointLabel P _ Y)).1)
    (CenteredBimod.regular ((oneLabels P).label _ C).1) (R.two_regular hp) (R.two_regular hC)
  refine ⟨⟨Q, trivial⟩, ?_, hQ⟩
  have e := ψ.twoMor_comp_twist (N := regularTwo P _ C) (Q := ⟨Q, trivial⟩) q
  have hr : twoMor P (markedComparison P.complete) (regularTwo P _ C) = 𝟙 C := twoMor_regular P
  rw [hr, Bicategory.whiskerLeft_id, Category.comp_id] at e
  rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end BraidedDualizability.RigidSpace
