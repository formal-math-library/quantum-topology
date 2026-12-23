import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints

/-!
# Theories of coloured framings over an open cover of the colours

Reading coloured curves as bordisms with coloured framings is natural in the colours and is an
equivalence on theories with complete values.  So theories of coloured framings glue over an open
cover of the colours as those of coloured curves do.

## Main definitions

* `CobordismLow.Slices.restrictFields U V Z`: restriction to the two sets of a cover.

## Main results

* `CobordismLow.Slices.fibration_precomp_recolour`: restriction to a part of the colours is a Kan
  fibration.
* `CobordismLow.Slices.isWeakEquivalence_restrictFields`: theories over an open cover.
-/

open CategoryTheory Limits HigherCat HigherBord Canon.Bordism Set HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Slices

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Reading colours along an injective map is a monomorphism. -/
theorem mono_recolour {c : C(X, Y)} (hc : Function.Injective c) :
    Mono (Functor.whiskerLeft forgetLast (recolour c)) := by
  have : ∀ d, Mono ((Functor.whiskerLeft forgetLast (recolour c)).app d) := fun d ↦ by
    have : ∀ L, Mono (((Functor.whiskerLeft forgetLast (recolour c)).app d).app L) := fun L ↦
      (mono_iff_injective _).2 (Opens.fieldBordMap_injective
        (D := colouredFrameType X) (E := colouredFrameType Y)
        ⟨fun v ↦ (v.1, c v.2), continuous_fst.prodMk (c.continuous.comp continuous_snd)⟩
        (fun _ _ h ↦ ⟨h.1, trivial⟩) fun v w e ↦ by
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (show (v.1, c v.2) = (w.1, c w.2) from e)
          exact Prod.ext h₁ (hc h₂))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Restriction to a part of the colours is a Kan fibration. -/
theorem fibration_precomp_recolour {Z : Local.Diagram 2} (hZ : Canon.IsInjectivelyFibrant Z)
    {c : C(X, Y)} (hc : Function.Injective c) :
    Fibration (mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour c)) Z) := by
  have := mono_recolour hc
  exact Canon.mapSpace.fibration_precomp _ hZ

variable (U V : Set X)

/-- Restriction of theories of coloured framings to the two parts of a cover, into those which
agree on the intersection. -/
def restrictFields (Z : Local.Diagram 2) :
    mapSpace (colouredFields X) Z ⟶
      pullback (mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (interLeft U V))) Z)
        (mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (interRight U V))) Z) :=
  pullback.lift
    (mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (partColours U))) Z)
    (mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (partColours V))) Z)
    (by
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
      rfl)

/-- **Theories of coloured framings glue over an open cover of the colours**, for complete
targets. -/
theorem isWeakEquivalence_restrictFields [T1Space X]
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
    (oU : IsOpen U) (oV : IsOpen V) (hUV : U ∪ V = univ) :
    Canon.IsWeakEquivalence (restrictFields U V (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hfib := Local.isInjectivelyFibrant_model hT
  let G := Local.model C
  have w : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (c : C(A, B)),
      mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour c)) G ≫
          mapSpace.precomp (toFields A) G =
        mapSpace.precomp (toFields B) G ≫ mapSpace.precomp (colourMap c) G := fun c ↦ by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, toFields_natural]
  have hi : Function.Injective (interLeft U V) := fun x y h ↦
    Subtype.ext (congrArg (fun z : U ↦ (z : X)) h)
  have := fibration_precomp_recolour hfib hi
  have := fibration_precomp_colourMap hfib _ hi
  have := Local.kanComplex_mapSpace_model hT (colouredFields V)
  have := Local.kanComplex_mapSpace_model hT (colouredFields (U ∩ V : Set X))
  have := Local.kanComplex_mapSpace_model hT (colouredCurves V)
  have := Local.kanComplex_mapSpace_model hT (colouredCurves (U ∩ V : Set X))
  have hm := Canon.IsWeakEquivalence.pullback_map (w (interLeft U V)) (w (interRight U V))
    (isWeakEquivalence_precomp_toFields (X := U) hC)
    (isWeakEquivalence_precomp_toFields (X := V) hC)
    (isWeakEquivalence_precomp_toFields (X := (U ∩ V : Set X)) hC)
  refine (Canon.IsWeakEquivalence.comp_iff_left hm).1 ?_
  have e : restrictFields U V G ≫ pullback.map _ _ _ _ _ _ _ (w (interLeft U V))
      (w (interRight U V)) = mapSpace.precomp (toFields X) G ≫ restrictCover U V G := by
    refine pullback.hom_ext ?_ ?_
    · simp only [restrictFields, restrictCover, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      exact w (partColours U)
    · simp only [restrictFields, restrictCover, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      exact w (partColours V)
  rw [e]
  exact (isWeakEquivalence_precomp_toFields hC).comp
    (isWeakEquivalence_restrictCover U V hfib oU oV hUV)

end CobordismLow.Slices
