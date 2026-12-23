/-
Valid pointings and good 2-morphisms in terms of presented composites.
-/
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.CompositeTwists

/-!
# Presented pointings

A presented pointing is a 2-morphism of `RigidBrTens` from the point of a labelled object to a
presented composite of a point with a 1-morphism, read by natural identifications of composites.
Every valid pointing is presented after an isomorphism, and good 2-morphisms between presented
pointings are given by 2-morphisms of `RigidBrTens`.

* `BraidedDualizability.RigidSpace.exists_presented_of_isValid`: valid pointings.
* `BraidedDualizability.RigidSpace.exists_isTwoIn_of_isGood`: good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

noncomputable section

universe u v

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidSpace

open Reading LevelOne RigidField

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {Y Z : LabelBicat P} {R : SubBrTens k}
  (hR : R.IsRigidBrTens) (hC : RigidField.Closed P (markedComparison P.complete) R)
  (hY : R.obj Y.val.1) (hZ : R.obj Z.val.1)
  (ψ : CompositeIso P (vectObj P (markedComparison P.complete)) Y Z)

/-- The point of a labelled object. -/
abbrev labelPoint (Y : LabelBicat P) :
    labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
      labelObj P (markedComparison P.complete) Y :=
  labelHom P (markedComparison P.complete) (pointLabel P (markedComparison P.complete) Y)

variable {C C' : Y ⟶ Z} {E E' : vectObj P (markedComparison P.complete) ⟶ Z}
  {c : CentralAlg.Composite
    ((oneLabels P).label _ (pointLabel P (markedComparison P.complete) Y)).1
    ((oneLabels P).label _ C).1 ((oneLabels P).label _ E).1}
  {c' : CentralAlg.Composite
    ((oneLabels P).label _ (pointLabel P (markedComparison P.complete) Y)).1
    ((oneLabels P).label _ C').1 ((oneLabels P).label _ E').1}

include hR hY hZ in
/-- The identification in a labelled pointing of a presented pointing is in `RigidBrTens`, read
through the twist. -/
theorem isTwoIn_of_presented (hE : IsOneIn P _ R E)
    {π : labelPoint Z ⟶ labelPoint Y ≫ labelHom P (markedComparison P.complete) C}
    {π' : pointLabel P (markedComparison P.complete) Z ⟶ E} (hπ' : IsTwoIn P _ R π')
    (e : labelCell P _ π' ≫ (ψ.iso ⟨(pointLabel P _ Y, C, E), c⟩).hom = π)
    (a : LabelledPointing (labelFrame P _ R Y hY) (labelFrame P _ R Z hZ) π)
    {u : a.one ≅ C} (hu : labelCell P (markedComparison P.complete) (i := Y) (j := Z) u.hom =
      a.labelIso.hom) :
    IsTwoIn P _ R (pointLabel P _ Y ◁ u.hom ≫ (ψ.twist c).inv) := by
  let D := (oneLabels P).transportData (markedComparison P.complete)
  let p := pointLabel P (markedComparison P.complete) Y
  have h : a.gen ≫ p ◁ u.hom = π' ≫ (ψ.twist c).hom := by
    refine (D.map _ Z).map_injective ?_
    rw [← cancel_mono (D.mapComp p C).hom, Functor.map_comp, Functor.map_comp, D.map_whiskerLeft,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact ((congrArg (fun t ↦ labelCell P _ a.gen ≫ (D.mapComp p a.one).hom ≫ labelPoint Y ◁ t)
      hu).trans a.labelCell_gen).trans (e.symm.trans
        (congrArg (labelCell P _ π' ≫ ·) (ψ.labelCell_twist c)).symm)
  refine IsTwoIn.of_comp hR (point_isOneIn hR Z hZ) ((point_isOneIn hR Y hY).comp a.mem) hE
    a.hasRightGenerator ?_
  rwa [reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

include hR hC hY hZ in
/-- A good 2-morphism between presented pointings is given by a 2-morphism of `RigidBrTens`. -/
theorem exists_isTwoIn_of_isGood (hC₁ : IsOneIn P _ R C) (hC₂ : IsOneIn P _ R C')
    (hE : IsOneIn P _ R E) (hE' : IsOneIn P _ R E')
    {π : labelPoint Z ⟶ labelPoint Y ≫ labelHom P (markedComparison P.complete) C}
    {σ : labelPoint Z ⟶ labelPoint Y ≫ labelHom P (markedComparison P.complete) C'}
    {π' : pointLabel P (markedComparison P.complete) Z ⟶ E} (hπ' : IsTwoIn P _ R π')
    {σ' : pointLabel P (markedComparison P.complete) Z ⟶ E'} (hσ' : IsTwoIn P _ R σ')
    (e : labelCell P _ π' ≫ (ψ.iso ⟨(pointLabel P _ Y, C, E), c⟩).hom = π)
    (e' : labelCell P _ σ' ≫ (ψ.iso ⟨(pointLabel P _ Y, C', E'), c'⟩).hom = σ)
    {θ : labelHom P (markedComparison P.complete) C ⟶ labelHom P (markedComparison P.complete) C'}
    (hθ : IsGood P (markedComparison P.complete) R π σ (labelPoint Y ◁ θ)) :
    ∃ θ' : C ⟶ C', labelCell P (markedComparison P.complete) θ' = θ ∧ IsTwoIn P _ R θ' := by
  let D := (oneLabels P).transportData (markedComparison P.complete)
  let p := pointLabel P (markedComparison P.complete) Y
  obtain ⟨a⟩ := hC.labelled hθ.source (labelFrame P _ R Y hY) (labelFrame P _ R Z hZ)
  obtain ⟨b⟩ := hC.labelled hθ.target (labelFrame P _ R Y hY) (labelFrame P _ R Z hZ)
  obtain ⟨μ, hμ, h⟩ := hC.exists_isTwoIn_label hθ a b
  replace h := a.labelIso_hom_comp b h
  let u : a.one ≅ C := (D.map Y Z).preimageIso a.labelIso
  let v : b.one ≅ C' := (D.map Y Z).preimageIso b.labelIso
  have hu : labelCell P (markedComparison P.complete) (i := Y) (j := Z) u.hom = a.labelIso.hom :=
    (D.map Y Z).map_preimage _
  have hv : labelCell P (markedComparison P.complete) (i := Y) (j := Z) v.hom = b.labelIso.hom :=
    (D.map Y Z).map_preimage _
  obtain ⟨θ', hθ'⟩ := (D.map Y Z).map_surjective θ
  refine ⟨θ', hθ', ?_⟩
  have hx := isTwoIn_of_presented hR hY hZ ψ hE hπ' e a hu
  have hy := isTwoIn_of_presented hR hY hZ ψ hE' hσ' e' b hv
  have hθ₂ : u.hom ≫ θ' = μ ≫ v.hom := (D.map Y Z).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hθ']
    exact (congrArg (· ≫ θ) hu).trans (h.trans (congrArg (labelCell P _ μ ≫ ·) hv).symm))
  have hxy : (ψ.twist c).hom ≫ p ◁ θ' ≫ (ψ.twist c').inv =
      CategoryTheory.inv (p ◁ u.hom ≫ (ψ.twist c).inv) ≫ p ◁ μ ≫ p ◁ v.hom ≫
        (ψ.twist c').inv := by
    rw [IsIso.eq_inv_comp, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, hθ₂,
      whiskerLeft_comp_assoc]
  refine isTwoIn_of_twist hR ψ (c := c) (c' := c') hC₁ hC₂ hE hE' (hxy ▸ ?_)
  exact (hx.inv hR).comp ((hμ.whiskerLeft (point_isOneIn hR Y hY)).comp hy)

/-- The twist of the composite of the bicategory. -/
def selfTwist (C : Y ⟶ Z) : pointLabel P _ Y ≫ C ≅ pointLabel P _ Y ≫ C :=
  ψ.twist (p := pointLabel P _ Y) (C := C) (E := pointLabel P _ Y ≫ C)
    (oneComposite (⊤ : SubBrTens k) ((oneLabels P).label _ (pointLabel P _ Y))
      ((oneLabels P).label _ C)).2

/-- The twist of the composite of the bicategory is natural. -/
theorem whiskerLeft_comp_selfTwist (θ : C ⟶ C') :
    pointLabel P _ Y ◁ θ ≫ (selfTwist ψ C').hom =
      (selfTwist ψ C).hom ≫ pointLabel P _ Y ◁ θ := by
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P θ
  obtain ⟨Q, ⟨q⟩, hQ⟩ := exists_whiskerLeft P _ (pointLabel P (markedComparison P.complete) Y) N
  exact (congrArg (· ≫ _) hQ).trans (ψ.twoMor_comp_twist q)

include hR hC hY hZ in
/-- A valid pointing is presented, at every composite, for a 1-morphism of `RigidBrTens`. -/
theorem exists_presented_of_isValid
    {g : labelObj P (markedComparison P.complete) Y ⟶ labelObj P (markedComparison P.complete) Z}
    {σ : labelPoint Z ⟶ labelPoint Y ≫ g} (hσ : IsValid P (markedComparison P.complete) R σ) :
    ∃ (C : Y ⟶ Z) (i : labelHom P (markedComparison P.complete) C ≅ g), IsOneIn P _ R C ∧
      ∀ (E : vectObj P (markedComparison P.complete) ⟶ Z) (c : CentralAlg.Composite
        ((oneLabels P).label _ (pointLabel P (markedComparison P.complete) Y)).1
        ((oneLabels P).label _ C).1 ((oneLabels P).label _ E).1),
        ∃ σ' : pointLabel P (markedComparison P.complete) Z ⟶ E, IsTwoIn P _ R σ' ∧
          labelCell P _ σ' ≫ (ψ.iso ⟨(pointLabel P _ Y, C, E), c⟩).hom =
            σ ≫ labelPoint Y ◁ i.inv := by
  let D := (oneLabels P).transportData (markedComparison P.complete)
  let p := pointLabel P (markedComparison P.complete) Y
  have hp := point_isOneIn (P := P) (C₀ := markedComparison P.complete) hR Y hY
  obtain ⟨a⟩ := hC.labelled hσ (labelFrame P _ R Y hY) (labelFrame P _ R Z hZ)
  let T : p ≫ a.one ≅ p ≫ a.one := selfTwist ψ a.one
  obtain ⟨C, θ, hC₁, hgen⟩ := exists_label P (isOneIn_of_toTensCat_eq P hR hY hZ)
    (D := p ≫ a.one) (hp.comp a.mem) T.symm
  refine ⟨C, (D.map Y Z).mapIso θ ≪≫ a.labelIso, hC₁, fun E c ↦ ?_⟩
  let T' : p ≫ C ≅ p ≫ C := selfTwist ψ C
  refine ⟨a.gen ≫ (T.inv ≫ p ◁ θ.inv) ≫ T'.hom ≫ (ψ.twist c).inv, ?_, ?_⟩
  · exact (isTwoIn_of_hasRightGenerator hR (point_isOneIn hR Z hZ) (hp.comp a.mem)
      a.hasRightGenerator).comp ((isTwoIn_of_hasRightGenerator hR (hp.comp a.mem) (hp.comp hC₁)
        hgen).comp (isTwoIn_twist_change hR ψ hY hC₁))
  · have h : (a.gen ≫ (T.inv ≫ p ◁ θ.inv) ≫ T'.hom ≫ (ψ.twist c).inv) ≫ (ψ.twist c).hom =
        a.gen ≫ p ◁ θ.inv := by
      have e : p ◁ θ.inv ≫ T'.hom = T.hom ≫ p ◁ θ.inv := whiskerLeft_comp_selfTwist ψ θ.inv
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [e, Iso.inv_hom_id_assoc]
    have h₁ : (D.map _ Z).map (a.gen ≫ p ◁ θ.inv) ≫ (D.mapComp p C).hom =
        (D.map _ Z).map a.gen ≫ (D.mapComp p a.one).hom ≫ labelPoint Y ◁ (D.map Y Z).map θ.inv := by
      rw [Functor.map_comp, D.map_whiskerLeft, Category.assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    refine (congrArg (labelCell P _ _ ≫ ·) (ψ.labelCell_twist c)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (((D.map _ Z).map_comp _ _).symm.trans
        (congrArg (D.map _ Z).map h))).trans (h₁.trans ?_)))
    rw [← congrArg (· ≫ labelPoint Y ◁ ((D.map Y Z).mapIso θ ≪≫ a.labelIso).inv) a.labelCell_gen]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.trans_inv, Functor.mapIso_inv,
      Iso.hom_inv_id_assoc]
    rfl

end BraidedDualizability.RigidSpace
