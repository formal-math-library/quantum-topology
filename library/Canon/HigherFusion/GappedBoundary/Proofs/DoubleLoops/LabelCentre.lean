/-
The action of a labelled loop is its label.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.TransferCrossing
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.LoopBraiding
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.LabelledLoops
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreTransfer

/-!
# Labelled loops act by their labels

Let `z` be a central object of `Φ`. The double loop at `Φ` labelled by `z` lifts to the witnesses
over the regular module category and over the arrow module of a generator, where its composites
are the endofunctors `- ⊙ᵣ z`. So its action on the endomorphisms of the regular module category
has as half-braiding the interchange of these, which read in `Φ` is the half-braiding of `z`.

* `HigherFusion.nonempty_regularEnd_obj`: central objects as endomorphisms of the regular module
  category.
* `HigherFusion.nonempty_centre_labelledLoop`: the value of the functor to the centre.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open HigherFusion.ArrowModule
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.OplaxRightLinear
open scoped Bicategory MonoidalRightAction

noncomputable section

namespace HigherFusion

universe w

/-- An image of a loop, from its image up to the names of the objects. -/
theorem nonempty_loopImage {K K' : Type*} [Bicategory K] [Bicategory K'] (H : Pseudofunctor K K')
    {t : K} {a : K'} (e : H.obj t = a) (l : t ⟶ t) {c : a ⟶ a}
    (i : H.map l ≅ eqToHom e ≫ c ≫ eqToHom e.symm) : Nonempty (loopImage H e l ≅ c) := by
  subst e
  exact ⟨i ≪≫ Bicategory.leftUnitor _ ≪≫ Bicategory.rightUnitor _⟩

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C : FinTensorCat.{w, w, w + 1} k}

/-- A central object as an endomorphism of the regular module category. -/
theorem nonempty_regularEnd_obj (z : DrinfeldCenter C.carrier) :
    Nonempty (((regularEnd P C).obj ((DrinfeldCenter.forget _).obj z)).unmop ≅
      centralArr P C (vectRegular C) z) := by
  let E := endCoord (regularUnit C)
  let i : E.obj ((vectRegular C).actCenterRightObj z) ≅ (DrinfeldCenter.forget _).obj z :=
    ((orbit (regularUnit C)).asEquivalence.unitIso.app _).symm
  exact ⟨(twoLabelFunctor P (vectRegular C) (vectRegular C)).mapIso
    (E.inv.mapIso i.symm ≪≫ (E.asEquivalence.unitIso.app _).symm)⟩

attribute [local instance] ArrowModule.rightAction precompAction

variable [(regularEnd P C).Monoidal]

/-- The commutation of a loop read in `C`, as its image. -/
theorem map_loopBraiding {z : C.carrier} {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
    (u : ((regularEnd P C).obj z).unmop ≅ ξ) (d : C.carrier)
    (c : CategoryStruct.comp ξ ((regularEnd P C).obj d).unmop ≅
      CategoryStruct.comp ((regularEnd P C).obj d).unmop ξ)
    (u' : (regularEnd P C).obj z ≅ MonoidalOpposite.mop (ξ : EndMonoidal _))
    (hu : u' = u.mop)
    (c' : (regularEnd P C).obj d ⊗ MonoidalOpposite.mop (ξ : EndMonoidal _) ≅
      MonoidalOpposite.mop (ξ : EndMonoidal _) ⊗ (regularEnd P C).obj d)
    (hc : c' = c.mop) :
    (regularEnd P C).map (loopBraiding P u d c) =
      δ (regularEnd P C) d z ≫ (regularEnd P C).obj d ◁ u'.hom ≫ c'.hom ≫
        u'.inv ▷ (regularEnd P C).obj d ≫ μ (regularEnd P C) z d := by
  subst hu hc
  rw [loopBraiding, Functor.map_preimage]
  change δ (regularEnd P C) d z ≫ (((regularEnd P C).obj d ◁ u.mop.hom) ≫ c.mop.hom ≫
    u.mop.inv ▷ (regularEnd P C).obj d) ≫ μ (regularEnd P C) z d = _
  simp only [Category.assoc]

section Centre

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {C : FinTensorCat.{0, 0, 1} ℂ} [(regularEnd P C).Monoidal] {X : C.carrier}
  (hX : GeneratesByRetracts X)
  (hcoh : ∀ x c d : C.carrier,
    (twice (regularEnd P C) (pairArrow P (X := X)) (Functor.Monoidal.μIso (regularEnd P C))
      (arrowActIso P) ((incl X).obj x) c d).right = (α_ x c d).hom)

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

include hX hcoh in
/-- An action whose interchanges at the regular module category and at an arrow module are the
endofunctors `- ⊙ᵣ z` acts by `z`. -/
theorem exists_iso_of_interchange (z : DrinfeldCenter C.carrier)
    {ξ : twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C)}
    {ζ : twoPt P (bimodule X) ⟶ twoPt P (bimodule X)} (iξ : ξ ≅ centralArr P C (vectRegular C) z)
    (iζ : ζ ≅ centralArr P C (bimodule X) z) {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    {N : C.carrier × B ⥤ C.carrier} [N.Monoidal] {i : ∀ φ, N.obj (φ, 𝟙_ B) ≅ φ} {w : B}
    (H : HasTransferredInterchange (regularEnd P C) N i ξ ζ w) :
    ∃ k : (DrinfeldCenter.forget _).obj z ≅ actionObj N w, ∀ d,
      k.hom ▷ d ≫ (actionBraiding N i w d).hom =
        (DrinfeldCenter.halfBraiding z d).hom ≫ d ◁ k.hom := by
  obtain ⟨j, ι, cc, hι, hcomp, hj⟩ := H
  obtain ⟨ir⟩ := nonempty_regularEnd_obj P z
  obtain ⟨θ, hθ⟩ := exists_iso_loopBraiding_eq P hX hcoh (ir ≪≫ iξ.symm)
    (H := (bimodule X).actCenterRightObj z) iζ.symm (DrinfeldCenter.halfBraiding z)
    (fun f => DrinfeldCenter.halfBraiding_naturality z f)
    (HalfBraiding.β_tensorUnit_hom_eq (show Center C.carrier from z).2)
    (fun n => Iso.refl _) (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun d => by
      change swapAct inclUnit (DrinfeldCenter.halfBraiding z d).inv ≫ 𝟙 _ ⊵ᵣ d ≫
        swapAct inclUnit (DrinfeldCenter.halfBraiding z d).hom = 𝟙 _
      simp [swapAct])
    ι hι (fun d => cc ((regularEnd P C).obj d).unmop)
    (fun d => hcomp ((regularEnd P C).obj d).unmop ((regularHom P (bimodule X)).obj inclUnit))
  exact exists_iso_of_crossings (regularEnd P C) (ir ≪≫ iξ.symm).mop j _ _
    (fun d => (cc ((regularEnd P C).obj d).unmop).mop) hj _
    (fun d => map_loopBraiding P (ir ≪≫ iξ.symm) d _ _ rfl _ rfl) θ hθ

include hX hcoh in
set_option maxHeartbeats 4000000 in
-- the homotopy bicategories of a presentation are unified with the generic ones
/-- **A labelled loop acts by its label.** For comparisons that `regularEnd` carries to the
endomorphisms of the regular module category, the functor of the action of the double loops takes
the loop labelled by `z` to `z`. -/
theorem nonempty_centre_labelledLoop {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    [BraidedCategory B] (LC : GridComparisons (n := 0) (A.obj (1 : ℕ)) (P.obj C) B)
    (c : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (A.obj (1 : ℕ))
      (P.obj (FinTensorCat.vect ℂ)) (P.obj C)) (P.one (vectRegular C)) C.carrier)
    (hc : IsReadingFactor c.toReading
      (markedComparisons (isCompleteNFoldSegal_oneHom P _ C) (P.one (vectRegular C))).toReading
      (regularEnd P C))
    (h : (ArrowOver (n := 0 + 1) (P.obj (FinTensorCat.vect ℂ)) (P.obj C)).Obj)
    (hh : objMap (arrowOverFst (n := 0 + 1) _ _) h = P.one (vectRegular C))
    (T : ActionAssociator (loopAction (n := 0) c LC h hh P.complete))
    (b₀ : twoPt P (regular C) ≌ idPt (P.obj C) P.complete) (z : DrinfeldCenter C.carrier) :
    Nonempty (T.centre.obj ((loopValue (n := 0) P.complete LC).obj (labelledLoop P b₀ z)) ≅ z) := by
  -- the lifts of the loop
  obtain ⟨h', hh'⟩ := exists_arrowOver (n := 0 + 1) (P.obj (FinTensorCat.vect ℂ)) (P.obj C)
    P.complete (P.one (bimodule X))
  obtain ⟨l, ⟨il⟩⟩ := exists_liftedLoop P b₀ (vectRegular C) (arrowPt P.complete h)
    (overFirst_arrowPt P.complete h hh) (overComposite_arrowPt P.complete h hh) z
  obtain ⟨m, ⟨im⟩⟩ := exists_liftedLoop P b₀ (bimodule X) (arrowPt P.complete h')
    (overFirst_arrowPt P.complete h' hh') (overComposite_arrowPt P.complete h' hh') z
  have H := exists_transferCrossing (n := 0) P.complete LC c (regularEnd P C) hc h hh h' hh' T l m
  -- the two images are the central endofunctors
  obtain ⟨iξ⟩ := nonempty_loopImage _ (overComposite_arrowPt P.complete h hh) l.hom il
  obtain ⟨iζ⟩ := nonempty_loopImage _ (overComposite_arrowPt P.complete h' hh') m.hom im
  obtain ⟨k, hk⟩ := exists_iso_of_interchange P hX hcoh z iξ iζ H
  let f : z ⟶ T.centre.obj ((loopValue (n := 0) P.complete LC).obj (labelledLoop P b₀ z)) :=
    DrinfeldCenter.homMk k.hom hk
  have : IsIso ((DrinfeldCenter.forget _).map f) := k.isIso_hom
  have := isIso_of_reflects_iso f (DrinfeldCenter.forget C.carrier)
  exact ⟨(asIso f).symm⟩

end Centre

end HigherFusion

end
