/-
The homotopy bicategory of a presented 3-category of finite tensor categories reads bimodule
categories.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.CompositeIso
import Canon.FusionFieldTheory.Framed.Proofs.Converse.TwoClasses
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading

/-!
# The reading of a presentation

For a presentation `P` of `A`, finite tensor categories, bimodule categories and bimodule functors
are read in the homotopy bicategory of the cells of degree one of `A⟨1⟩`: as the objects of their
labels, as the pinned edges of their labels and as the classes of their labels, with composites
going to composites by the composition witnesses.

## Main definitions

* `FusionFieldTheory.Dualizable.reading`: the reading of a presentation.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart

universe u w

section Generic

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- The composite of two cells along an object is their two whiskerings in turn. -/
theorem horHom_eq {f f' : pt hX x ⟶ pt hX y} {g g' : pt hX y ⟶ pt hX z} (φ : f ⟶ f')
    (ψ : g ⟶ g') : horHom hX φ ψ = φ ▷ g ≫ f' ◁ ψ :=
  ((horCell_comp _ _ _ _).trans
    (congrArg₂ horCell (Category.comp_id _) (Category.id_comp _))).symm

/-- Composition given naturally by arrows gives, naturally, composites of 1-morphisms. -/
theorem exists_compIso {T : Type*} {S : T → T → Type*} {F : T → (X.homSpace x y).Obj}
    {G : T → (X.homSpace y z).Obj} {K : T → (X.homSpace x z).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x y).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace y z).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x z).homSpace (K τ) (K τ')).Obj}
    (h : TCPresentation.IsNaturalComposite (X.compFirst x y z) (X.compSecond x y z)
      (X.compComposite x y z) F G K Fm Gm Km) :
    ∃ e : ∀ τ, compArr ((arrFunctor hX x y).obj (hoCat.mk (F τ)))
        ((arrFunctor hX y z).obj (hoCat.mk (G τ))) ≅ (arrFunctor hX x z).obj (hoCat.mk (K τ)),
      ∀ {τ τ' : T} (s : S τ τ'),
        horHom hX ((arrFunctor hX x y).map (hoCat.homMk (Fm s)))
            ((arrFunctor hX y z).map (hoCat.homMk (Gm s))) ≫ (e τ').hom =
          (e τ).hom ≫ (arrFunctor hX x z).map (hoCat.homMk (Km s)) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨e, he⟩ := exists_compIso_of_isNaturalCompositeAt ht
    (B := MarkedBicat (isMarked_cells hX)) (a := pt hX x) (b := pt hX y) (c := pt hX z)
    (arrFunctor hX x y) (arrFunctor hX y z) (arrFunctor hX x z) (fun w => compIso hX w.as)
    (fun u => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (horHom_eq hX _ _).symm).trans (compIso_natural hX u)))
  exact ⟨e, fun s => (congrArg (· ≫ _) (horHom_eq hX _ _)).trans
    ((Category.assoc _ _ _).trans (he s))⟩

end Generic

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

/-- Composites of bimodule categories are read, naturally in the induced functors, as composites of
1-morphisms. -/
theorem exists_readingComp (C D E : FinTensorCat.{w, w, w + 1} k) :
    ∃ e : ∀ (M : FinBimodCat k C D) (N : FinBimodCat k D E) (Q : FinBimodCat k C E),
        FinBimodCat.Composite M N Q →
          (compArr ((arrFunctor P.complete _ _).obj (hoCat.mk (P.one M)))
              ((arrFunctor P.complete _ _).obj (hoCat.mk (P.one N))) ≅
            (arrFunctor P.complete _ _).obj (hoCat.mk (P.one Q))),
      ∀ {M M' : FinBimodCat k C D} {N N' : FinBimodCat k D E} {Q Q' : FinBimodCat k C E}
        {c : FinBimodCat.Composite M N Q} {c' : FinBimodCat.Composite M' N' Q'}
        {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}, c.IsInduced c' F G H →
        horHom P.complete ((arrFunctor P.complete _ _).map (twoClass P F))
            ((arrFunctor P.complete _ _).map (twoClass P G)) ≫ (e M' N' Q' c').hom =
          (e M N Q c).hom ≫ (arrFunctor P.complete _ _).map (twoClass P H) := by
  obtain ⟨t, ht⟩ := P.composite C D E
  obtain ⟨e, he⟩ := exists_compIso_of_isNaturalCompositeAt ht
    (B := MarkedBicat (isMarked_cells P.complete)) (a := pt P.complete (P.obj C))
    (b := pt P.complete (P.obj D)) (c := pt P.complete (P.obj E))
    (arrFunctor P.complete _ _) (arrFunctor P.complete _ _) (arrFunctor P.complete _ _)
    (fun w => compIso P.complete w.as)
    (fun u => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (horHom_eq P.complete _ _).symm).trans (compIso_natural P.complete u)))
  exact ⟨fun M N Q c => e ⟨M, N, Q, c⟩, fun {M M' N N' Q Q' c c' F G H} h =>
    ((congrArg (· ≫ _) (horHom_eq P.complete _ _)).trans (Category.assoc _ _ _)).trans
      (@he ⟨M, N, Q, c⟩ ⟨M', N', Q', c'⟩ ⟨(F, G, H), h⟩)⟩

/-- **The reading of a presentation in the homotopy bicategory of the cells of degree one.** -/
noncomputable def reading : TCReading k (MarkedBicat (isMarked_cells P.complete)) where
  pt C := pt P.complete (P.obj C)
  one M := (arrFunctor P.complete _ _).obj (hoCat.mk (P.one M))
  two f := (arrFunctor P.complete _ _).map (twoClass P f)
  two_id M := (congrArg _ (twoClass_id P M)).trans ((arrFunctor P.complete _ _).map_id _)
  two_comp f g := (congrArg _ (twoClass_comp P f g)).trans
    ((arrFunctor P.complete _ _).map_comp _ _)
  two_eq_iff := (arrFunctor P.complete _ _).map_injective.eq_iff.trans (twoClass_eq_iff P)
  exists_two {C D M N} φ := by
    obtain ⟨ψ, rfl⟩ := (arrFunctor P.complete (P.obj C) (P.obj D)).map_surjective φ
    obtain ⟨f, rfl⟩ := exists_twoClass_eq P ψ
    exact ⟨f, rfl⟩
  unit C := (arrFunctor P.complete _ _).mapIso (nonempty_iso_regular P C).some ≪≫
    arrIdIso P.complete (P.obj C)
  comp {C D E M N Q} c := (exists_readingComp P C D E).choose M N Q c
  comp_natural {C D E} {M M' N N' Q Q' c c'} {F G H} h :=
    (congrArg (· ≫ _) (horHom_eq P.complete _ _).symm).trans
      ((exists_readingComp P C D E).choose_spec h)

end FusionFieldTheory.Dualizable
