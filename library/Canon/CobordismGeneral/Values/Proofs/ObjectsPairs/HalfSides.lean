import Canon.CobordismGeneral.Values.Proofs.CapHalves.CapPairs
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.SliceInputs
import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm

/-!
# Pairs with a chosen cap are objects, from the sides of the cap

A cap on a diagram with its boundary among the bordisms without critical points has, up to an
equivalence, two sides glued along their ends.  When the boundary is up to homotopy that of a map
of the left side into the lower half and of the right side into the upper one, the caps in chosen
components are their left sides, theories on the lower half have such left sides, theories on the
upper half are pairs of a theory on the overlap and a right side in chosen components, and these
components hold the right sides of the chosen caps over lower halves, then evaluation at the
labelled point is a weak equivalence on the pairs of a theory and a chosen cap.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_capPairs_of_sides`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow (objectIndex)
open CobordismLow.Local (capPairs)
open CobordismLow.Slices (elementMap)
open CobordismLow.Opens (fieldBord)
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismGeneral.Slices (forgetLast slicedType regularMap labelledPoint)
open CobordismGeneral.Generation (filtration)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
  {O B S L R E : CobordismLow.Local.Diagram (n + 2)}

/-- **Pairs with a chosen cap are objects, from the sides of the cap.** The cap `B` has boundary
`O`, seen on `S`, the left side `L` and the right side `R` glued along `E`, whose maps `l`, `r`,
`w` into the halves and the overlap give the boundary up to homotopy.  With `U` the chosen caps
and `U'` the chosen pairs on the upper half, evaluation at the labelled point is a weak
equivalence on the pairs of a theory without critical points and a cap in `U`. -/
theorem isWeakEquivalence_capPairs_of_sides (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) D))
    {v : O ⟶ (filtration (n + 1) 0).toDiagram} {i : O ⟶ B} [Mono i] {j : S ⟶ O} [Mono j]
    (hj : Canon.IsWeakEquivalence (mapSpace.precomp j (CobordismLow.Local.model C)))
    {inL : L ⟶ S} {inR : R ⟶ S} {ends : E ⟶ L} {ιE : E ⟶ R} [Mono ιE]
    (sides : IsPushout ends ιE inL inR)
    {l : L ⟶ halfDiagram n (-1)} {r : R ⟶ halfDiagram n 1} {w : E ⟶ overlapDiagram n}
    (hl : ends ≫ l = w ≫ Functor.whiskerLeft (forgetLast (n + 1))
      (CobordismLow.Local.Sub.homOfLE (overlapSub_le (n := n) (ε := -1))))
    (hr : w ≫ Functor.whiskerLeft (forgetLast (n + 1))
      (CobordismLow.Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) = ιE ≫ r)
    {g : S ⟶ forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))}
    (hgL : inL ≫ g = l ≫ Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n (-1)).ι)
    (hgR : inR ≫ g = r ≫ Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n 1).ι)
    (hhom : Canon.IsHomotopic (mapSpace.precomp (j ≫ v) (CobordismLow.Local.model C))
      (mapSpace.precomp (g ≫ regularMap (n + 1)) (CobordismLow.Local.model C)))
    (U : Set (SSet.π₀ (mapSpace B (CobordismLow.Local.model C))))
    {A₀ : Set (SSet.π₀ (mapSpace L (CobordismLow.Local.model C)))}
    (hUA : ∃ h, Canon.IsWeakEquivalence (componentsLift A₀ ((componentsSubcomplex _ U).ι ≫
      mapSpace.precomp (inL ≫ j ≫ i) (CobordismLow.Local.model C)) h))
    (hlA : ∀ z, SSet.π₀.mk
      ((mapSpace.precomp l (CobordismLow.Local.model C)).app (op ⦋0⦌) z) ∈ A₀)
    (U' : Set (SSet.π₀ (pullback (mapSpace.precomp w (CobordismLow.Local.model C))
      (mapSpace.precomp ιE (CobordismLow.Local.model C)) : SSet.{0})))
    (hP : ∃ h, Canon.IsWeakEquivalence
      (componentsLift U' (pairsMap hr (CobordismLow.Local.model C)) h))
    (hgood : ∀ (z : (mapSpace (halfDiagram n (-1)) (CobordismLow.Local.model C)) _⦋0⦌)
      (b : (mapSpace B (CobordismLow.Local.model C)) _⦋0⦌)
      (y : (pullback (mapSpace.precomp w (CobordismLow.Local.model C))
        (mapSpace.precomp ιE (CobordismLow.Local.model C)) : SSet.{0}) _⦋0⦌),
      SSet.π₀.mk b ∈ U →
      (mapSpace.precomp (inL ≫ j ≫ i) (CobordismLow.Local.model C)).app (op ⦋0⦌) b =
        (mapSpace.precomp l (CobordismLow.Local.model C)).app (op ⦋0⦌) z →
      (pullback.fst (mapSpace.precomp w (CobordismLow.Local.model C))
        (mapSpace.precomp ιE (CobordismLow.Local.model C))).app (op ⦋0⦌) y =
        (restrictOverlap n (-1) (CobordismLow.Local.model C)).app (op ⦋0⦌) z →
      (pullback.snd (mapSpace.precomp w (CobordismLow.Local.model C))
        (mapSpace.precomp ιE (CobordismLow.Local.model C))).app (op ⦋0⦌) y =
        (mapSpace.precomp (inR ≫ j ≫ i) (CobordismLow.Local.model C)).app (op ⦋0⦌) b →
      SSet.π₀.mk y ∈ U') :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp v (CobordismLow.Local.model C))
        (mapSpace.precomp i (CobordismLow.Local.model C)) U).ι ≫ pullback.fst _ _ ≫
          mapSpace.precomp (elementMap (labelledPoint (n + 1))) (CobordismLow.Local.model C)) := by
  let Z := CobordismLow.Local.model C
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF : Canon.IsInjectivelyFibrant Z := CobordismLow.Local.isInjectivelyFibrant_model hT
  have hK : ∀ W : CobordismLow.Local.Diagram (n + 2), SSet.KanComplex (mapSpace W Z) := fun W ↦
    CobordismLow.Local.kanComplex_mapSpace_model hT W
  have := Canon.mapSpace.fibration_precomp i hF
  have := Canon.mapSpace.fibration_precomp ιE hF
  have : Fibration (mapSpace.precomp i Z ≫ mapSpace.precomp j Z) := by
    rw [← Canon.mapSpace.precomp_comp]
    exact Canon.mapSpace.fibration_precomp (j ≫ i) hF
  have := fibration_restrictOverlap n (-1) hF
  have eL : mapSpace.precomp i Z ≫ mapSpace.precomp j Z ≫ mapSpace.precomp inL Z =
      mapSpace.precomp (inL ≫ j ≫ i) Z := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc]
  have eR : mapSpace.precomp i Z ≫ mapSpace.precomp j Z ≫ mapSpace.precomp inR Z =
      mapSpace.precomp (inR ≫ j ≫ i) Z := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc]
  refine isWeakEquivalence_capPairs_of_halves (g := mapSpace.precomp v Z) hj
    (a := mapSpace.precomp (regularMap (n + 1)) Z) (isWeakEquivalence_precomp_regularMap hC)
    (c := mapSpace.precomp g Z) ?_ (u := restrictOverlap n (-1) Z) (s := restrictOverlap n 1 Z)
    (isWeakEquivalence_restrictHalves hC)
    (Canon.mapSpace.isPullback_precomp sides Z) (l := mapSpace.precomp l Z)
    (r := mapSpace.precomp r Z) (w := mapSpace.precomp w Z) ?_ ?_ ?_ ?_ U ?_ hlA
    (cE := 𝟙 _) (bR := 𝟙 _) (q := 𝟙 _) (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (.of_isIso _) (.of_isIso _) (.of_isIso _) U' hP ?_ ?_
    (isWeakEquivalence_lowerEvaluation hframed hC hd)
    (isHomotopic_evaluation_labelledPoint Z)
  · rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
    exact hhom
  · rw [restrictOverlap, ← Canon.mapSpace.precomp_comp, hl, Canon.mapSpace.precomp_comp]
  · rw [restrictOverlap, ← Canon.mapSpace.precomp_comp, ← hr, Canon.mapSpace.precomp_comp]
  · rw [restrictHalves, pullback.lift_fst_assoc, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, hgL]
  · rw [restrictHalves, pullback.lift_snd_assoc, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, hgR]
  · obtain ⟨h, hUA⟩ := hUA
    refine ⟨fun z ↦ ?_, CobordismLow.Slices.isWeakEquivalence_componentsLift_of_eq eL hUA _⟩
    rw [eL]
    exact h z
  · refine congrArg (fun f ↦ SSet.π₀.mk (Canon.ihomVertex f)) ?_
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
        restrictOverlap]
    · exact (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).symm
  · intro z b y hb hz h₁ h₂
    refine hgood z b y hb ?_ ?_ ?_
    · rwa [eL] at hz
    · rwa [Category.comp_id] at h₁
    · rwa [Category.comp_id, eR] at h₂

end CobordismGeneral.Values
