/-
The dimension of a tensor category in a symmetric monoidal reading is its cocentre.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.CircleCocentre
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.SymmetricReading

/-!
# The dimension of a tensor category

In a reading of bimodule categories that exchanges factors by the braiding, let the coevaluation
and the evaluation of a tensor category form an exact pairing. Then coevaluation, braiding and
evaluation compose to the relative Deligne product of the two bimodule categories.

* `FurtherProofs.TVRT.coevaluation_braiding_evaluation`: the composite.
* `FurtherProofs.TVRT.exists_truncArrowClass_dimension`: its class of 1-morphisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory.Dualizable
open TensorCat.FinTensorCat (vect)

namespace FurtherProofs.TVRT

universe w v u

open Functor.LaxMonoidal in
/-- A product with its factors exchanged is a flip of it. -/
theorem isFlip_swap {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}
    (P : FinTensorCat.Product C D E) : P.IsFlip P.swap :=
  ⟨fun _ _ => Iso.refl _, fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun c c' d d' => ((Category.comp_id _).trans (P.swap_μ c c' d d').symm).trans
      ((Category.id_comp _).symm.trans
        (congrArg (fun t => t ≫ μ P.swap.functor (d, c) (d', c')) (id_tensorHom_id _ _).symm)),
    (Category.comp_id _).trans P.swap_ε.symm⟩

/-- Coevaluation, braiding and evaluation compose to their relative Deligne product. -/
theorem coevaluation_braiding_evaluation {k : Type w} [Field k] {W : Type u} [Category.{v} W]
    [MonoidalCategory W] [SymmetricCategory W] (R : MonoidalReading k W)
    {C E : FinTensorCat.{w, w, w + 1} k} (P : FinTensorCat.Product C C.mop E)
    (hβ : (β_ (R.pt C.mop) (R.pt C)).hom ≫ (R.prod P).hom = (R.prod P.swap).hom)
    {Q : FinBimodCat k (vect k) (vect k)}
    (c : FinBimodCat.Composite P.swap.coevaluation P.evaluation Q) :
    R.copairing P.swap P.swap.coevaluation ≫ (β_ (R.pt C.mop) (R.pt C)).hom ≫
        R.pairing P P.evaluation =
      R.unit.hom ≫ R.one Q ≫ R.unit.inv := by
  simp [R.one_comp c, reassoc_of% hβ]

section Classes

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)

/-- Composing with isomorphisms keeps the class of 1-morphisms. -/
theorem truncArrowClass_conj {p q r s : hoCat ((truncOne A).obj (1 : ℕ))} (i : p ⟶ q) [IsIso i]
    (f : q ⟶ r) (j : r ⟶ s) [IsIso j] :
    truncArrowClass hA (i ≫ f ≫ j) = truncArrowClass hA f := by
  let F := toSpace (A.obj (1 : ℕ))
  have hi : IsIso (F.map i) := inferInstance
  have hj : IsIso (F.map j) := inferInstance
  rw [truncArrowClass_eq_edgeClassOf hA, truncArrowClass_eq_edgeClassOf hA, Functor.map_comp,
    Functor.map_comp]
  exact (@edgeClassOf_comp_left _ (hA.2 (1 : ℕ)) _ _ _ (F.map i) hi _).trans
    (@edgeClassOf_comp_right _ (hA.2 (1 : ℕ)) _ _ _ (F.map f) (F.map j) hj)

variable {k : Type} [Field k] [PerfectField k] (P : TCPresentation k A)
  [MonoidalCategory (hoCat ((truncOne A).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((truncOne A).obj (1 : ℕ)))]

/-- **The dimension of a tensor category.** The object of a tensor category whose coevaluation and
evaluation are exact in every reading has an exact pairing with coevaluation, braiding and
evaluation of the class of their relative Deligne product. -/
theorem exists_truncArrowClass_dimension (hI : Nonempty (InducedComparisons (truncOne A)))
    {C E : FinTensorCat.{0, 0, 1} k} (T : FinTensorCat.Product C C.mop E)
    (hT : ∀ R : MonoidalReading k (hoCat ((truncOne A).obj (1 : ℕ))),
      ∃ p : ExactPairing (R.pt C.mop) (R.pt C),
        p.coevaluation' = R.copairing T.swap T.swap.coevaluation ∧
          p.evaluation' = R.pairing T T.evaluation)
    {Q : FinBimodCat k (vect k) (vect k)}
    (c : FinBimodCat.Composite T.swap.coevaluation T.evaluation Q) :
    ∃ (X Y : hoCat ((truncOne A).obj (1 : ℕ))) (p : ExactPairing X Y),
      objClass X = SSet.π₀.mk (P.obj C) ∧
        truncArrowClass hA (p.coevaluation' ≫ (β_ X Y).hom ≫ p.evaluation') = labelEdge P Q := by
  obtain ⟨R, hpt, hone, hβ⟩ := exists_symmetricReading P hA hI
  obtain ⟨p, hc, he⟩ := hT R
  have hflip : (β_ (R.pt C.mop) (R.pt C)).hom ≫ (R.prod T).hom = (R.prod T.swap).hom := by
    rw [← hβ (isFlip_swap T), SymmetricCategory.symmetry_assoc]
  refine ⟨R.pt C, R.pt C.mop, BraidedCategory.exactPairing_swap _ _, hpt C, ?_⟩
  have h : (BraidedCategory.exactPairing_swap (R.pt C.mop) (R.pt C)).coevaluation' ≫
      (β_ (R.pt C) (R.pt C.mop)).hom ≫
        (BraidedCategory.exactPairing_swap (R.pt C.mop) (R.pt C)).evaluation' =
      R.unit.hom ≫ R.one Q ≫ R.unit.inv := by
    rw [← coevaluation_braiding_evaluation R T hflip c, ← hc, ← he]
    exact (Category.assoc _ _ _).trans (congrArg (p.coevaluation' ≫ ·) (Iso.inv_hom_id_assoc _ _))
  rw [h, truncArrowClass_conj, hone]

end Classes

end FurtherProofs.TVRT
