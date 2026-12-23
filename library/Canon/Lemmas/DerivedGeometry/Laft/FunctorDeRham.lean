import Canon.DerivedGeometry.RanFunctor
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.DerivedGeometry.Laft.ComponentsPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.LanglandsSpectral.SL.Ran.ElementsDeRham

/-!
# De Rham prestacks of functors to sets are locally almost of finite type

A functor from commutative `k`-algebras to sets that preserves filtered colimits has a de Rham
prestack that is locally almost of finite type: its points over `A` are the values at the reduced
ring of `π₀ A`. The points of a scheme locally of finite presentation preserve filtered colimits,
and so do their powers.

## Main results

* `DerivedGeometry.preservesFilteredColimits_schemePoints`: points of schemes.
* `DerivedGeometry.preservesFilteredColimits_powers`: powers of a functor.
* `DerivedGeometry.isLocallyAlmostOfFiniteType_functorDeRham`: the de Rham prestack of a functor.
* `DerivedGeometry.isLocallyAlmostOfFiniteType_functorDeRham_powers`: that of the powers of a
  scheme.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- **Points of schemes locally of finite presentation** preserve filtered colimits of algebras. -/
theorem preservesFilteredColimits_schemePoints (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFinitePresentation X.hom] :
    PreservesFilteredColimitsOfSize.{u, u} ((Scheme.schemePoints (CommRingCat.of k)).obj X) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := ⟨fun hc => ⟨Types.FilteredColimit.isColimitOf' _ _
        (fun x => (LanglandsSpectral.exists_stage_point X hc x).imp fun _ h => h.imp fun _ e => e.symm)
        fun _ a b h => LanglandsSpectral.exists_stage_point_eq X hc a b h⟩⟩ }

/-- The powers of a functor to sets that preserves filtered colimits preserve them. -/
theorem preservesFilteredColimits_powers {C : Type*} [Category* C] (P : C ⥤ Type u)
    [PreservesFilteredColimitsOfSize.{u, u} P] (I : FiniteSurjections.{u}ᵒᵖ) :
    PreservesFilteredColimitsOfSize.{u, u} ((powers P).obj I) where
  preserves_filtered_colimits J _ _ :=
    { preservesColimit := fun {G} => ⟨fun {c} hc => by
        have := PreservesFilteredColimitsOfSize.preserves_filtered_colimits (F := P) J
        have hP := isColimitOfPreserves P hc
        refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun t => ?_) fun i t t' e => ?_⟩
        · choose j s hs using fun a => Types.jointly_surjective_of_isColimit hP (t a)
          have := Fintype.ofFinite I.unop.carrier
          classical
          obtain ⟨m, hm⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
          let g := fun a => (hm (Finset.mem_image_of_mem j (Finset.mem_univ a))).some
          refine ⟨m, fun a => P.map (G.map (g a)) (s a), funext fun a => ?_⟩
          refine (hs a).symm.trans ?_
          change P.map (c.ι.app (j a)) (s a) = P.map (c.ι.app m) (P.map (G.map (g a)) (s a))
          rw [← Functor.map_comp_apply, c.w]
        · choose j f hf using fun a => (Types.FilteredColimit.isColimit_eq_iff' hP (t a) (t' a)).1
            (congrFun e a)
          obtain ⟨m, g, h, hg⟩ := IsFiltered.wideSpan f
          refine ⟨m, g, funext fun a => ?_⟩
          change P.map (G.map g) (t a) = P.map (G.map g) (t' a)
          rw [← hg a, G.map_comp, Functor.map_comp_apply, Functor.map_comp_apply]
          exact congrArg (P.map (G.map (h a))) (hf a)⟩ }

/-- **De Rham prestacks of functors that preserve filtered colimits** are locally almost of finite
type. -/
theorem isLocallyAlmostOfFiniteType_functorDeRham (F : CommAlgCat.{u} k ⥤ Type u)
    [PreservesFilteredColimitsOfSize.{u, u} F] :
    Prestack.IsLocallyAlmostOfFiniteType ((functorDeRham k).obj F) := by
  let N := ClassicalPrestack.ofFunctor F
  refine ⟨Prestack.isConvergent_of_isPullback_piZero (V := Over.mk N.pointsProjection)
    N.leftFibrations_pointsProjection (nerveMap (CommAlgCat.nilradicalReduction k))
    (isPullback_fibreProduct N.pointsProjection (reducedPiZero k)), fun n J _ _ h x hh => ?_⟩
  have := small_nerve_asSmall J
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  let F' := F ⋙ uliftFunctor.{u + 1}
  have hE := LanglandsSpectral.isWeakEquivalence_start_nerveElements (reducedPiZero k) F' le_rfl
    isCardinalFiltered_aleph0_nerve (ι₁_comp_comp_eq_const (truncated n).ι hh.1)
    (isColimitCocone_comp_reducedPiZero hh) (fun J _ _ G d hd => by
      have := PreservesFilteredColimitsOfSize.preserves_filtered_colimits (F := F) J
      have hF := isColimitOfPreserves F' hd
      exact ⟨Types.jointly_surjective_of_isColimit hF,
        fun i a b => (Types.FilteredColimit.isColimit_eq_iff' hF a b).1⟩)
  have := LanglandsSpectral.isIso_elementsToDeRham (𝟙 F')
  have sq : IsPullback (LanglandsSpectral.elementsToDeRham (𝟙 F')).left
      (nerveElements (reducedPiZero k) F').hom ((functorDeRham k).obj F).proj (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w _).trans (Category.comp_id _).symm⟩
  exact (Ulift.isWeakEquivalence_iff_higherCat _).2
    ((Prestack.isWeakEquivalence_fst_iff_pointsAtStart _ _
      (congrArg (_ ≫ ·) (Category.comp_id _).symm)).1
        ((Eventual.isWeakEquivalence_start_comp_iff sq (h ≫ (truncated n).ι)).1 hE))

/-- **The de Rham prestacks of the powers of a scheme** locally of finite presentation are locally
almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_functorDeRham_powers (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFinitePresentation X.hom] (I : FiniteSurjections.{u}ᵒᵖ) :
    Prestack.IsLocallyAlmostOfFiniteType ((functorDeRham k).obj
      ((powers ((Scheme.schemePoints (CommRingCat.of k)).obj X)).obj I)) :=
  have := preservesFilteredColimits_schemePoints X
  have := preservesFilteredColimits_powers ((Scheme.schemePoints (CommRingCat.of k)).obj X) I
  isLocallyAlmostOfFiniteType_functorDeRham _

end DerivedGeometry
