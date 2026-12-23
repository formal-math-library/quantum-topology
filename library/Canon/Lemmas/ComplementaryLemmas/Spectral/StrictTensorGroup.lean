import Canon.AlgebraicGeometry.Spectral.Picard
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.StrictFamilies

/-!
# Strict groups of sheaves

A contravariant functor from stacks to strict commutative groups of Kan complexes, whose underlying
Kan complexes are spaces of sheaves with sums given by tensor products and transition maps by
pullbacks, is an `E∞`-group structure on these spaces of sheaves.

## Main definitions

* `ComplementaryLemmas.Spectral.strictTensorGroup`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry.Spectral (QCohStacks)

noncomputable section

namespace ComplementaryLemmas.Spectral

variable {C : QCohStacks.{w}} {D : Type w} [Category.{w} D] (p : C.dmStacks ⟶ nerve D)
  {G : Dᵒᵖ ⥤ FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w}}
  (hG : ∀ X, IsSegalCommGroup (segalNerve (G.obj X) ≫ CoherentNerve.ofNerve _))
  {K : ∀ X, (C.qcoh X).Subcomplex} [∀ X, KanComplex (K X : SSet.{w})]
  (e : ∀ X : C.dmStacks _⦋0⦌, (G.obj (op (nerveEquiv (p.app _ X)))).obj
    (show FinBasedSet.Skel from (1 : ℕ)) ≅ ⟨K X, inferInstance⟩)

/-- **A group of sheaves under the tensor product**, from a family of strict commutative groups of
Kan complexes. -/
def strictTensorGroup (h : ∀ X, Subcomplex.range (((K X).ι ⊗ₘ (K X).ι) ≫ C.tensor X) ≤ K X)
    (hm : ∀ X : C.dmStacks _⦋0⦌, Nonempty (SSet.Homotopy
      ((G.obj (op (nerveEquiv (p.app _ X)))).map (FinBasedSet.fold 2) ≫ (e X).hom).hom
      (lift ((G.obj (op (nerveEquiv (p.app _ X)))).map (FinBasedSet.rho 2 0) ≫ (e X).hom).hom
        ((G.obj (op (nerveEquiv (p.app _ X)))).map (FinBasedSet.rho 2 1) ≫ (e X).hom).hom ≫
          Subcomplex.lift _ (h X))))
    (h' : ∀ {U X : C.dmStacks _⦋0⦌} (f : Edge U X), K X ≤ (K U).preimage (C.pullback f))
    (hp : ∀ {U X : C.dmStacks _⦋0⦌} (f : Edge U X), (e X).hom ≫ ObjectProperty.homMk
        (Subcomplex.homOfLE (h' f) ≫ Subcomplex.fromPreimage _ (C.pullback f)) =
      (G.map (nerve.homEquiv (f.map p)).op).app _ ≫ (e U).hom) :
    C.TensorGroup K where
  group := uliftFunctor.map (opFunctor.map p) ≫ StrictFamilies.family hG
  underlying X := strictUnderlying
    (eqToIso (StrictFamilies.segalDiagram_family hG (p.app _ X))) (e X)
  range_tensor_le := h
  mul X _ _ _ _ := comp_fold_strictUnderlying _ (e X) (hm X)
  le_preimage_pullback := h'
  map_pullback {U X} f g hg := StrictFamilies.comp_strictUnderlying
    (StrictFamilies.segalDiagram_family hG (p.app _ X))
    (StrictFamilies.segalDiagram_family hG (p.app _ U))
    (Truncated.HomotopyCategory.congr_arrowMk_homMk g.toTruncated (spaceEdge _).toTruncated
      (hg.trans (StrictFamilies.family_comp_app_one hG (f.map p) _))) (e X) (e U) (hp f)

end ComplementaryLemmas.Spectral
