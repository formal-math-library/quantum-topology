import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Bridge.Proofs.InfinityCat.Representability.Representable
import Canon.Bridge.Proofs.InfinityCat.Presheaves.SliceOrth
import Canon.Lemmas.InfinityCat.LocalObjects.CoconeEdges
import Canon.Lemmas.InfinityCat.LocalObjects.GeneratorDetection
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex

/-!
# Edges of presheaves that test cocones of the source

A small family of cocones in `C` gives, through the Yoneda embedding, a small set of edges of
presheaves.  A presheaf is local for it exactly when the reversed values of the presheaf carry the
cocones to colimit cocones in the opposite of spaces, and a functor that preserves small colimits
inverts it exactly when its restriction to `C` carries them to colimit cocones.  Each edge is the
projection of an edge of the slice from a colimit cocone to the image of the cocone.

See more: Lurie, *Higher topos theory*, Section 5.5.4.

## Main results

* `InfinityFoundations.exists_edges_testing_cocones`
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat

/-- **Edges of presheaves testing cocones.** -/
theorem exists_edges_testing_cocones {C : SSet.{w + 1}} [Quasicategory C]
    [Quasicategory (presheaves.{w} C)] (j : C ⟶ presheaves.{w} C)
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (hφ : IsEquivalenceOver (mapsFromRepresentables.proj j)
      (classifiedFibration.proj (evaluation C)) φ)
    {ι : Type v} (U : ι → SSet.{w + 1}) (hU : ∀ i n, Small.{w} ((U i).obj n))
    (h : ∀ i, U i ⊗ Δ[1] ⟶ C) (x : ι → C _⦋0⦌) (hx : ∀ i, ι₁ ≫ h i = SSet.const (x i)) :
    ∃ s : ι → (presheaves.{w} C) _⦋1⦌,
      (∀ X, IsLocalObject (Set.range s) X ↔
        ∀ i, IsColimitCocone (h i ≫ LeftExactCone.opMap (homOfVertex X))
          ((LeftExactCone.opMap (homOfVertex X)).app _ (x i))) ∧
      (∀ (D : SSet.{w + 1}) [Quasicategory D] (F : presheaves.{w} C ⟶ D),
        PreservesSmallColimits.{w} F →
          ∀ i, (D.IsInvertibleEdge (F.app _ (s i)) ↔
            IsColimitCocone (h i ≫ j ≫ F) ((j ≫ F).app _ (x i)))) ∧
      ∀ i, ∃ (hc : U i ⊗ Δ[1] ⟶ presheaves.{w} C) (c : (presheaves.{w} C) _⦋0⦌)
        (hcx : ι₁ ≫ hc = SSet.const c) (hp : ι₀ ≫ h i ≫ j = ι₀ ≫ hc)
        (hb : ι₁ ≫ h i ≫ j = SSet.const (j.app _ (x i)))
        (e : SSet.Edge (altSlice.coconeVertex hc c hcx)
          (altSlice.coconeVertexOf (h i ≫ j) (j.app _ (x i)) hp hb)),
        IsColimitCocone hc c ∧ s i = (e.map (altSlice.forget _)).edge := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  have hxj : ∀ i, ι₁ ≫ h i ≫ j = SSet.const (j.app _ (x i)) := fun i => by
    rw [reassoc_of% (hx i), const_comp]
  obtain ⟨s, hs, hinv, hedge⟩ := exists_edges_of_cocones U (fun i => h i ≫ j) (fun i => j.app _ (x i))
    hxj fun i => by
      obtain ⟨hc, c, hp, hhc⟩ := hasColimitsOfShape_of_hasSmallColimits
        (hasSmallColimits_presheaves C) (hU i) (ι₀ ≫ h i ≫ j)
      exact ⟨hc, c, hp.symm, hhc⟩
  refine ⟨s, fun X => (hs X).trans (forall_congr' fun i => ?_), fun D _ F hF i => ?_, fun i =>
    let ⟨hc, c, hcx, hp, e, he⟩ := hedge i
    ⟨hc, c, hcx, hp, hxj i, e, he⟩⟩
  · let g := LeftExactCone.opMap (homOfVertex X)
    have hxg : ι₁ ≫ h i ≫ g = SSet.const (g.app _ (x i)) := by
      rw [reassoc_of% (hx i), const_comp]
    obtain ⟨hc, c, hp, hhc⟩ :=
      hasColimitsOfShape_op hasSmallLimits_kanComplexNerve.{w} (hU i) (ι₀ ≫ h i ≫ g)
    rw [isColimitCocone_iff_isOrth_generator
      (fun z => let ⟨L, k, hk₀, hk⟩ := exists_isColimitCocone_const_point z; ⟨L, k, hk₀, hk⟩)
      hxg hhc hp.symm, ← coneDesc_comp (h i) (x i) (hx i) j (hxj i),
      ← coneDesc_comp (h i) (x i) (hx i) g hxg]
    have := mono_coneBase (U i)
    exact isOrth_slice_comp_iff j hφ X (coneDesc (h i) (x i) (hx i)) (coneBase (U i))
  · have e := hinv D F (fun i hc c _ hhc =>
      (preservesSmallColimits_iff F).1 hF (U i) (hU i) hc c hhc) i
    rwa [Category.assoc] at e

end InfinityFoundations
