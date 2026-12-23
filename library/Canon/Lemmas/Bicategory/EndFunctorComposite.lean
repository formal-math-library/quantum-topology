import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.Lemmas.Bicategory.EndFunctorSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OverComposite

/-!
# Endomorphism functors of composites

Let `F` and `G` be composable pseudofunctors and `e₁ : I ≌ F a` and `e₂ : J ≌ G I` equivalences.
The monoidal functor from the endomorphisms of `a` to those of `J` that the composite of `F` and `G`
defines is isomorphic to the composite of those that `F` and `G` define.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.compEndFunctorIso`: the isomorphism.
* `CategoryTheory.Pseudofunctor.isMonoidal_compEndFunctorIso`: it is monoidal.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : A ⥤ᵖ B) (G : B ⥤ᵖ D) {a : A} {I : B} {J : D}
  (e₁ : Bicategory.Equivalence I (F.obj a)) (e₂ : Bicategory.Equivalence J (G.obj I))

/-- The composite of the equivalences, with the image of `a` under the composite. -/
abbrev compEquivalence : Bicategory.Equivalence J ((F.comp G).obj a) :=
  SymBicatComp.compIota (K := G) e₁ e₂

/-- The square between an endomorphism conjugated twice and its image. -/
def compConjCancel (f : a ⟶ a) :
    ((F.endFunctor a ⋙ e₁.endFunctor) ⋙ G.endFunctor I ⋙ e₂.endFunctor).obj f ≫
        (F.compEquivalence G e₁ e₂).hom ≅
      (F.compEquivalence G e₁ e₂).hom ≫ (F.comp G).map f :=
  pasteNat (e₂.conjCancel (G.map ((F.endFunctor a ⋙ e₁.endFunctor).obj f)))
    (G.mapSquare (e₁.conjCancel (F.map f)))

/-- The squares are natural. -/
theorem overCell_compConjCancel {f g : a ⟶ a} (η : f ⟶ g) :
    (F.comp G).OverCell (F.compConjCancel G e₁ e₂ f) (F.compConjCancel G e₁ e₂ g)
      (((F.endFunctor a ⋙ e₁.endFunctor) ⋙ G.endFunctor I ⋙ e₂.endFunctor).map η) η :=
  .composite (ε := Iso.refl _) (ε' := Iso.refl _) (SquareComm.refl _) (SquareComm.refl _)
    (G.overCell_conjCancel e₂ _) (F.overCell_conjCancel e₁ η)

/-- The endomorphism functor of a composite is the composite of the endomorphism functors. -/
def compEndFunctorIso :
    (F.comp G).endFunctor a ⋙ (F.compEquivalence G e₁ e₂).endFunctor ≅
      (F.endFunctor a ⋙ e₁.endFunctor) ⋙ G.endFunctor I ⋙ e₂.endFunctor :=
  (F.comp G).endFunctorIsoOfSquares _ (F.compConjCancel G e₁ e₂)
    (F.overCell_compConjCancel G e₁ e₂)

/-- The isomorphism is monoidal. -/
theorem isMonoidal_compEndFunctorIso :
    NatTrans.IsMonoidal (F.compEndFunctorIso G e₁ e₂).hom := by
  refine (F.comp G).isMonoidal_endFunctorIsoOfSquares _ _ _ ?_ fun f g => ?_
  · refine .composite (ε := Iso.refl _) (ε' := Iso.refl _) (idOver_composite (Iso.refl _))
      (SquareComm.refl _) ?_ (F.overCell_conjCancel_ε e₁)
    have h := (G.overCell_conjCancel_ε e₂).comp
      (G.overCell_conjCancel e₂ (Functor.LaxMonoidal.ε (F.endFunctor a ⋙ e₁.endFunctor)))
    rw [Category.id_comp] at h
    exact h
  · refine .composite (ε := Iso.refl _) (ε' := Iso.refl _)
      (compOver_composite (ε' := Iso.refl _) (SquareComm.refl _) (SquareComm.refl _))
      (SquareComm.refl _) ?_ (F.overCell_conjCancel_μ e₁ f g)
    have h := (G.overCell_conjCancel_μ e₂ _ _).comp
      (G.overCell_conjCancel e₂ (Functor.LaxMonoidal.μ (F.endFunctor a ⋙ e₁.endFunctor) f g))
    rw [Category.id_comp] at h
    exact h

/-- The square of an isomorphism of endomorphisms conjugated twice is pasted from two squares. -/
theorem conjSquare_compEndFunctorIso {f : a ⟶ a} {g : I ⟶ I} {h : J ⟶ J}
    (i : e₁.hom ≫ F.map f ≫ e₁.inv ≅ g) (j : e₂.hom ≫ G.map g ≫ e₂.inv ≅ h) :
    (F.compEquivalence G e₁ e₂).conjSquare ((F.compEndFunctorIso G e₁ e₂).app f ≪≫
        (G.endFunctor I ⋙ e₂.endFunctor).mapIso i ≪≫ j) =
      pasteNat (e₂.conjSquare j) (G.mapSquare (e₁.conjSquare i)) := by
  have h₂ := (G.overCell_conjCancel e₂ i.hom).comp (G.overCell_conjSquare e₂ j)
  rw [Category.comp_id] at h₂
  have h₃ := ((F.comp G).overCell_conjSquare_symm _ (F.compConjCancel G e₁ e₂) f).comp
    (OverCell.composite (F := F) (ε := Iso.refl (e₂.hom ≫ G.map e₁.hom)) (ε' := Iso.refl _)
      (SquareComm.refl _) (SquareComm.refl _) h₂ (F.overCell_conjSquare e₁ i))
  have h₄ := (F.comp G).overCell_conjSquare (F.compEquivalence G e₁ e₂)
    ((F.compEndFunctorIso G e₁ e₂).app f ≪≫ (G.endFunctor I ⋙ e₂.endFunctor).mapIso i ≪≫ j)
  rw [Category.id_comp] at h₃
  exact Iso.ext ((cancel_epi (whiskerRightIso _ _).hom).1 (h₄.trans h₃.symm))

end CategoryTheory.Pseudofunctor
