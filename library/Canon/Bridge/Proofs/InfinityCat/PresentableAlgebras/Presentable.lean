import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.Cocomplete
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Presentability from a conservative right adjoint that preserves sifted colimits

Let `F ⊣ G` with `C` presentable and `G` conservative, preserving small sifted colimits, which
exist in `D`, and let `D` have small fillers.  Then `D` is cocomplete, the images under `F` of
generators of `C` are compact, as `G` preserves filtered colimits, and they detect invertible
edges, every object being a small colimit of small colimits of them.

See more: Lurie, *Higher algebra*, Corollary 3.2.3.5.

## Main results

* `InfinityCat.Adjunction.isCocomplete_of_siftedColimits`: `D` is cocomplete.
* `InfinityCat.Adjunction.exists_compact_detecting`: a small set of compact objects detecting
  invertible edges.
* `InfinityCat.Adjunction.isPresentable_of_conservative`: `D` is presentable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.DiscreteDiagram (sset)

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] quasicategory_obj

/-- A quasicategory with a conservative right adjoint to a cocomplete one, preserving small
sifted colimits, is cocomplete. -/
theorem isCocomplete_of_siftedColimits (adj : InfinityCat.Adjunction F G)
    (hC : IsCocomplete.{w} C.obj) (hG : IsConservative G.hom) (hD : HasSmallFillers.{w} D.obj)
    (hsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K → HasColimitsOfShape K D.obj)
    (hGsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K →
      PreservesColimitsOfShape K G.hom) :
    IsCocomplete.{w} D.obj := fun K hK p => by
  obtain ⟨h, x, hp, hh⟩ := adj.hasColimitsOfShape_of_siftedColimits hG hD
    (fun L hL => hasColimitsOfShape_of_isCocomplete hC hL) hsift hGsift hK p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.1
  rw [← hc, ← ha] at hh
  exact ⟨c, hh.sset⟩

/-- The images of compact generators are compact and detect invertible edges. -/
theorem exists_compact_detecting (adj : InfinityCat.Adjunction F G)
    (hC : IsPresentable.{w} C.obj) (hG : IsConservative G.hom) (hD : HasSmallFillers.{w} D.obj)
    (hsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K → HasColimitsOfShape K D.obj)
    (hGsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K →
      PreservesColimitsOfShape K G.hom) :
    ∃ (κ : Cardinal.{w}) (T : Set (D.obj _⦋0⦌)), κ.IsRegular ∧ Small.{w} T ∧
      (∀ t ∈ T, SSet.IsCardinalCompact.{w} κ t) ∧ DetectsInvertible T := by
  obtain ⟨-, -, κ, S, hκ, hS, hSκ, hSgen⟩ := id hC
  refine ⟨κ, F.hom.app _ '' S, hκ, small_image _ _, ?_, fun a b e he => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine adj.isCardinalCompact_app (fun K hK p c hK' hc => ?_) (hSκ s hs)
    exact (mapsToColimit_iff_isColimitCocone _ c).2
      (hGsift K hK (isSifted_of_isCardinalFiltered hκ hK') _ _ (isColimitCocone_of_sset hc))
  let P : Set (D.obj _⦋0⦌) := {d | SolvesBoxes
    (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D.obj)) (SSet.yonedaEquiv.symm e.edge)}
  have hFP : ∀ y : C.obj _⦋0⦌, F.hom.app _ y ∈ P := fun y => by
    obtain ⟨K, hK, p, c, -, hpS, hc, rfl⟩ := hSgen y
    refine solvesBoxes_of_isColimitCocone
      (adj.isColimitCocone_comp (isColimitCocone_of_sset hc)) fun k => ?_
    rw [← Category.assoc, ι₀_coconeCylinder]
    exact he _ ⟨_, hpS k, rfl⟩
  have hpair : ∀ n, Small.{w} ((sset (ULift.{u} Bool)).obj n) := fun n => by
    change Small.{w} (ULift.{u} Bool)
    infer_instance
  have hP : ∀ d, d ∈ P := fun d => by
    obtain ⟨J, hJ, φ, -, hφ, hfree⟩ := adj.exists_siftedColimit_free hG hD
      (hC.hasColimitsOfShape hpair) hsift hGsift d
    refine solvesBoxes_of_isColimitCocone hφ fun v => ?_
    obtain ⟨y, hy⟩ := hfree v
    exact hy ▸ hFP y
  exact isInvertibleEdge_of_solvesBoxes e (hP a) (hP b)

/-- **A quasicategory with a conservative right adjoint to a presentable one, preserving small
sifted colimits, is presentable.** -/
theorem isPresentable_of_conservative (adj : InfinityCat.Adjunction F G)
    (hC : IsPresentable.{w} C.obj) (hG : IsConservative G.hom) (hD : HasSmallFillers.{w} D.obj)
    (hsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K → HasColimitsOfShape K D.obj)
    (hGsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K →
      PreservesColimitsOfShape K G.hom) :
    IsPresentable.{w} D.obj := by
  obtain ⟨κ, T, hκ, hT, hTκ, hdet⟩ := adj.exists_compact_detecting hC hG hD hsift hGsift
  have hcc := adj.isCocomplete_of_siftedColimits hC.1 hG hD hsift hGsift
  obtain ⟨T', hT', -, hT'κ, -, hgen⟩ :=
    exists_filteredGenerators hcc hD.locallySmall hκ T hTκ hdet
  refine ⟨hcc, hD.locallySmall, κ, T', hκ, hT', hT'κ, fun x => ?_⟩
  obtain ⟨K, hK, h, hKfilt, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hKfilt, hk, hh.sset, ha⟩

end InfinityCat.Adjunction
