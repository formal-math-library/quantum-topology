import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SiftedTransports
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Sifted colimits in presentably symmetric monoidal infinity-categories

In a presentably symmetric monoidal infinity-category all fibres have small colimits, and the
functors associated to the edges of the base preserve the sifted ones; both facts pass to base
changes, such as the underlying monoidal infinity-category.

See more: Lurie, *Higher algebra*, Proposition 3.2.3.1.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.fibre_colimits`
* `InfinityCat.exists_preservesColimitsOfShape_of_isPullback`
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.associative`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {K : SSet.{u}}

/-- An isomorphism preserves colimits. -/
theorem preservesColimitsOfShape_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    PreservesColimitsOfShape K f :=
  fun h x hh => (isColimitCocone_comp_iso_iff f h x).2 hh

/-- Base changes have the colimits in the fibres and, for each edge, an associated functor which
preserves them. -/
theorem exists_preservesColimitsOfShape_of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g)
    (hcol : ∀ v, HasColimitsOfShape K (fibre p v : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape K F) :
    (∀ s, HasColimitsOfShape K (fibre p' s : SSet.{u})) ∧
      ∀ {s t : S' _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p' f F ∧
        PreservesColimitsOfShape K F := by
  refine ⟨fun s d => ?_, fun {s t} f => ?_⟩
  · obtain ⟨h, x, h₀, hh⟩ := hcol _ (d ≫ (fibreIsoOfIsPullback sq s).hom)
    refine ⟨_, _, ?_, preservesColimitsOfShape_of_isIso (fibreIsoOfIsPullback sq s).inv h x hh⟩
    rw [← Category.assoc, h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · obtain ⟨F, hF, hFK⟩ := hF (f.map g)
    refine ⟨_, hF.of_isPullback sq f, fun h x hh => ?_⟩
    have e := preservesColimitsOfShape_of_isIso (fibreIsoOfIsPullback sq t).inv _ _
      (hFK _ _ (preservesColimitsOfShape_of_isIso (fibreIsoOfIsPullback sq s).hom h x hh))
    rw [Category.assoc, Category.assoc] at e
    exact e

namespace SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal

variable {C : SymmetricMonoidalInfinityCategory.{u}} (hC : C.IsPresentablySymmetricMonoidal.{w})
  (hKs : ∀ n, Small.{w} (K.obj n))

include hC hKs

/-- All fibres of a presentably symmetric monoidal infinity-category have small colimits. -/
theorem fibre_colimits (s : NFin.{u} _⦋0⦌) : HasColimitsOfShape K (fibre C.proj s : SSet.{u}) := by
  obtain ⟨⟨_, hX⟩, -⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, s = NFin.pt m :=
    ⟨(nerveEquiv s).down, (nerveEquiv.symm_apply_apply s).symm⟩
  exact C.hasColimitsOfShape_fibre (hX.hasColimitsOfShape hKs) m

/-- In a presentably symmetric monoidal infinity-category, functors associated to edges of the
base preserve small sifted colimits. -/
theorem preservesColimitsOfShape (hK : IsSifted K) {s t : NFin.{u} _⦋0⦌} (f : Edge s t)
    {F : (fibre C.proj s : SSet.{u}) ⟶ fibre C.proj t} (hF : IsAssociatedFunctor C.proj f F) :
    PreservesColimitsOfShape K F := by
  obtain ⟨⟨_, -⟩, hT⟩ := hC
  obtain ⟨G, hG, -, -, s', hs', -⟩ := C.isSymmetricMonoidal.segal 2
  obtain ⟨F₂, hF₂⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 2)
  let U : SSet.{u} := (underlying C.proj : SSet.{u})
  let π : Fin 2 → (U ⊗ U ⟶ U) := ![fst U U, snd U U]
  have hπ : lift (G 0) (G 1) ≫ Pi.lift π = Pi.lift G := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _
  have hT' : C.IsTensorProduct (Pi.lift π ≫ s' ≫ F₂) := by
    refine ⟨F₂, G, hF₂, hG, ?_⟩
    have h := hs'.comp_right F₂
    rw [Category.id_comp, ← hπ, Category.assoc, Category.assoc] at h
    exact h
  exact C.preservesColimitsOfShape_of_isAssociatedFunctor
    ⟨hK.1, (Export.isCofinal_iff_o _).1 hK.2⟩ hT'
    (fun y => (preservesSmallColimits_iff _).1 ((hT _ hT').1 y) K hKs)
    (fun x => (preservesSmallColimits_iff _).1 ((hT _ hT').2 x) K hKs) f hF

/-- The underlying monoidal infinity-category has small colimits in its fibres and, for each edge
of its base, an associated functor which preserves the sifted ones. -/
theorem associative (hK : IsSifted K) :
    (∀ s, HasColimitsOfShape K (fibre (associativeMonoidal C.proj) s : SSet.{u})) ∧
      ∀ {s t : (NDelta.{u} 1) _⦋0⦌} (f : Edge s t), ∃ F,
        IsAssociatedFunctor (associativeMonoidal C.proj) f F ∧ PreservesColimitsOfShape K F :=
  exists_preservesColimitsOfShape_of_isPullback (IsPullback.of_hasPullback _ _)
    (hC.fibre_colimits hKs) fun f => by
      obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor f
      exact ⟨F, hF, hC.preservesColimitsOfShape hKs hK f hF⟩

end SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal

end InfinityCat
