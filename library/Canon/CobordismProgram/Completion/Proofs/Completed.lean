import Canon.CobordismLurie.Completion
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.Realisation.Proofs.Comparison
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Realisations of completions

For a Kan complex `W` the powers `k ↦ W ^ (Δ[k₁] × ⋯ × Δ[kₙ])` are an injectively fibrant
complete n-fold Segal space, levelwise equivalent to the constant one.  Maps into it see
completions as equivalences and are the maps out of realisations.  So a completion induces a weak
equivalence of realisations: the realisation is the groupoid completion also of the completed
object.

## Main results

* `CobordismProgram.isWeakEquivalence_realisation_of_isCompletion`
* `CobordismProgram.areWeaklyEquivalent_realisation_of_isCompletionOfGamma`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed
open HigherCat (NUpleSimplicialSpace IsCompletion)

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace CobordismProgram

variable {n : ℕ}

/-- The powers of a Kan complex are a complete n-fold Segal space. -/
theorem isCompleteNFoldSegalSpace_sing (n : ℕ) (W : SSet.{0}) [hW : SSet.KanComplex W] :
    Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (sing (diagonalIndex n) W) := by
  let c : NUpleSimplicialSpace.const n W ⟶ sing (diagonalIndex n) W :=
    { app := fun k ↦ Canon.constantFamilyMaps ((shape (diagonalIndex n)).obj k.unop) W
      naturality := fun k k' b ↦ by
        refine uncurry_injective ?_
        refine (uncurry_natural_left _ _).trans ?_
        refine Eq.trans ?_ (uncurry_pre_app W (Canon.constantFamilyMaps _ W)
          ((shape (diagonalIndex n)).map b.unop)).symm
        refine (congrArg (_ ≫ ·) (uncurry_curry _)).trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (uncurry_curry _)).symm
        ext q ⟨t, y⟩
        rfl }
  refine Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace.of_levelwise
    (HigherCat.Bridge.canon_isCompleteNFoldSegalSpace
      (HigherCat.isCompleteNFoldSegal_const_of_kanComplex n W)) (F := c) ?_ ?_
  · exact fun k ↦ isWeakEquivalence_constPower
      (H := (Functor.const (Discrete PUnit.{1})).obj W) (fun _ ↦ hW) (⟨⟨⟩⟩, k)
  · exact fun k ↦ inferInstanceAs (SSet.KanComplex ((ihom _).obj W))

/-- A map that maps into powers of Kan complexes see as an equivalence gives a weak equivalence
of realisations. -/
theorem isWeakEquivalence_realisation_of_precomp {X Y : NUpleSimplicialSpace.{0} n} (f : X ⟶ Y)
    (h : ∀ (W : SSet.{0}) [SSet.KanComplex W],
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp f (sing (diagonalIndex n) W))) :
    HigherCat.IsWeakEquivalence ((realisation n).map f) := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 fun W hW ↦ ?_
  have h' := (Canon.IsWeakEquivalence.of_isIso (mapSpaceSingIso Y W).inv).comp
    ((h W).comp (Canon.IsWeakEquivalence.of_isIso (mapSpaceSingIso X W).hom))
  have e : (mapSpaceSingIso Y W).inv ≫ Canon.mapSpace.precomp f (sing (diagonalIndex n) W) ≫
      (mapSpaceSingIso X W).hom =
      (MonoidalClosed.pre ((realisation n).map f)).app W := by
    rw [precomp_mapSpaceSingIso, Iso.inv_hom_id_assoc]
    rfl
  exact (e ▸ h').bijective_mapπ₀

/-- **Completions do not change the realisation.** A levelwise weak equivalence followed by a
completion gives a weak equivalence of realisations. -/
theorem isWeakEquivalence_realisation_of_isCompletion {A P B : NUpleSimplicialSpace.{0} n}
    {j : A ⟶ P} {i : P ⟶ B} (hj : ∀ k, HigherCat.IsWeakEquivalence (j.app k))
    (hi : IsCompletion i) : HigherCat.IsWeakEquivalence ((realisation n).map (j ≫ i)) :=
  isWeakEquivalence_realisation_of_precomp (j ≫ i) fun W _ ↦
    HigherCat.Bridge.isWeakEquivalence_precomp_of_isCompletion hj hi
      (isCompleteNFoldSegalSpace_sing n W)
      (isInjectivelyFibrant_sing (fun α hα ↦ isWeakEquivalence_realisation_map α hα) W)

/-- A completion of a `Γ`-object, value by value, induces weak equivalences of realisations. -/
theorem isWeakEquivalence_realisation_completion
    {A B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {k : A ⟶ B}
    (hk : CobordismLurie.IsCompletionOfGamma k) (r : HigherCat.SegalGamma) :
    HigherCat.IsWeakEquivalence ((Functor.whiskerRight k (realisation n)).app r) := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  exact isWeakEquivalence_realisation_of_isCompletion (fun K ↦ hj r K) (hi r)

/-- What the realisation of a `Γ`-object is weakly equivalent to, the realisation of each of its
completions is weakly equivalent to. -/
theorem areWeaklyEquivalent_realisation_of_isCompletionOfGamma
    {A B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {k : A ⟶ B}
    (hk : CobordismLurie.IsCompletionOfGamma k) {G : HigherCat.SegalGamma ⥤ SSet.{0}}
    (h : AreWeaklyEquivalent (A ⋙ realisation n) G) :
    AreWeaklyEquivalent (B ⋙ realisation n) G :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ ⟨Functor.whiskerRight k (realisation n),
      isWeakEquivalence_realisation_completion hk⟩)) h

end CobordismProgram
