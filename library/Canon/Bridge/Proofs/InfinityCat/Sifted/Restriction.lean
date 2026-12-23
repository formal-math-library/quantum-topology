import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CollageUnit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Restriction
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.InfinityCat.SiftedCocompletion
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Restriction is an equivalence on maps preserving sifted colimits

Let `f : C ⟶ D` be fully faithful with small source, dense, and with sifted slices
`C ×_D D_{/d}`, as the inclusion of a small infinity-category with finite coproducts in its sifted
cocompletion is.  A map out of `D` that preserves small sifted colimits is then pointwise left
extended along `f`, and into a target with small sifted colimits every map out of `C` has such an
extension.  If these extensions preserve small sifted colimits, restriction along `f` from the
maps preserving them to all maps out of `C` is an equivalence; this also holds after lifting to a
larger universe.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14 and Proposition 5.5.8.15.

## Main results

* `InfinityCat.PreservesSiftedColimits.isExtendedAt`
* `InfinityCat.hasColimitsAlong_of_isSifted`
* `InfinityCat.isEquivalence_restriction_preservesSiftedColimits`
* `InfinityCat.isEquivalence_restriction_sifted_lifted`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open SSet (mapCollage homOfVertex diagramVertex)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase toSlice)
open InfinityCat.KanExtensions (IsExtendedAt HasColimitsAlong comma commaProj)

universe w v u

noncomputable section

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- A map preserving small sifted colimits carries colimit cylinders on small sifted shapes to
colimit cylinders. -/
theorem PreservesSiftedColimits.isColimitCocone_comp [SSet.Quasicategory E] {G : D ⟶ E}
    (hG : PreservesSiftedColimits.{w} G) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n))
    (hsift : IsSifted K) {h : K ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌}
    (hh : IsColimitCocone h x) : IsColimitCocone (h ≫ G) (G.app _ x) := by
  obtain ⟨c, hc, hx⟩ := SSet.exists_coconeCylinder_eq (p := SSet.ι₀ ≫ h) h x rfl hh.choose
  rw [← hc, ← hx] at hh ⊢
  exact (mapsToColimit_iff_isColimitCocone G c).1 (hG K hK hsift _ c hh.sset)

/-- A map preserves small sifted colimits as soon as it carries colimit cylinders on small sifted
shapes to colimit cylinders. -/
theorem preservesSiftedColimits_of_isColimitCocone_comp [SSet.Quasicategory D]
    [SSet.Quasicategory E] {G : D ⟶ E}
    (hG : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → IsSifted K →
      ∀ (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), IsColimitCocone h x →
        IsColimitCocone (h ≫ G) (G.app _ x)) :
    PreservesSiftedColimits.{w} G := fun K hK hsift _ c hc ↦
  (mapsToColimit_iff_isColimitCocone G c).2 (hG K hK hsift _ _ (isColimitCocone_of_sset hc))

variable (f : C ⟶ D)

/-- Along a map with small sifted slices the diagrams into a quasicategory with small sifted
colimits have colimits. -/
theorem hasColimitsAlong_of_isSifted [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) [SSet.Quasicategory E] (hsift : ∀ d, IsSifted (comma f d))
    (hE : HasSiftedColimits.{w} E) (F : C ⟶ E) : HasColimitsAlong f F := fun d ↦ by
  obtain ⟨c, hc⟩ := hE _ (small_baseChange_slice f hD d) (hsift d) (commaProj f d ≫ F)
  exact ⟨_, _, (SSet.ι₀_coconeCylinder c).trans (Category.assoc _ _ _),
    isColimitCocone_iff_isColimitCylinder.1 (isColimitCocone_of_sset hc)⟩

/-- A map preserving small sifted colimits is extended along `f` wherever the identity is and the
slice is sifted. -/
theorem PreservesSiftedColimits.isExtendedAt [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) [SSet.Quasicategory D] [SSet.Quasicategory E] {G : D ⟶ E}
    (hG : PreservesSiftedColimits.{w} G) {d : D _⦋0⦌} (hsift : IsSifted (comma f d))
    (hd : IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d)) :
    IsExtendedAt (IsSource f) (proj f ≫ G) ((inclBase f).app _ d) := by
  have h := hG.isColimitCocone_comp (small_collage_slice f hD d)
    (hsift.of_iso (asIso (toSlice f d))) (isColimitCocone_iff_isColimitCylinder.2 hd)
  rw [Category.assoc] at h
  exact isColimitCocone_iff_isColimitCylinder.1 h

/-- Restriction along a dense fully faithful map with small sifted slices, from the maps
preserving small sifted colimits to all maps out of the source, is an equivalence as soon as
pointwise extensions preserve small sifted colimits. -/
theorem isEquivalence_restriction_preservesSiftedColimits [SSet.Quasicategory C]
    [SSet.Quasicategory D] [SSet.Quasicategory E] [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) (hf : IsFullyFaithful f) (hsift : ∀ d, IsSifted (comma f d))
    (hdense : ∀ d, IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d))
    (hE : HasSiftedColimits.{w} E)
    (hext : ∀ K : mapCollage f ⟶ E,
      (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) →
        PreservesSiftedColimits.{w} (inclBase f ≫ K)) :
    IsEquivalence ((siftedColimitFunctors.{w} D E).ι ≫ (pre f).app E) :=
  isEquivalence_restriction_of_extended f _ (hasColimitsAlong_of_isSifted f hD hsift hE)
    (KanExtensions.isInvertibleTransformation_toBase hf)
    (fun K hK ↦ by
      show PreservesSiftedColimits.{w} (homOfVertex (diagramVertex (inclBase f ≫ K)))
      rw [SSet.homOfVertex_diagramVertex_eq]
      exact hext K hK)
    fun _ hv d ↦ PreservesSiftedColimits.isExtendedAt f hD hv (hsift d) (hdense d)

end InfinityCat

namespace InfinityCat

variable {C S P : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory S] [SSet.Quasicategory P]

/-- **Restriction to the generators.**  Let `j : C ⟶ S` be a map from a small infinity-category
to a full part of `P`, dense in `P` at the vertices of `S`, fully faithful there and with sifted
slices.  Lifted to any larger universe, restriction along it from the maps preserving small sifted
colimits is an equivalence, as soon as pointwise extensions preserve these colimits. -/
theorem isEquivalence_restriction_sifted_lifted [∀ n, Small.{w} (C.obj n)]
    (hP : HasSmallSimplices.{w} P) (j : C ⟶ S) {i : S ⟶ P} (hi : SSet.IsFullInclusion i)
    (hff : IsFullyFaithful (j ≫ i))
    (hdense : ∀ x : S _⦋0⦌,
      IsExtendedAt (IsSource (j ≫ i)) (proj (j ≫ i)) ((inclBase (j ≫ i)).app _ (i.app _ x)))
    (hsift : ∀ x : S _⦋0⦌, IsSifted (comma j x))
    {D : SSet.{max u v}} [SSet.Quasicategory D] (hD : HasSiftedColimits.{w} D)
    (hext : ∀ K : SSet.mapCollage (SSet.uliftFunctor.{v, u}.map j) ⟶ D,
      (∀ d, IsExtendedAt (IsSource (SSet.uliftFunctor.{v, u}.map j)) K
        ((inclBase (SSet.uliftFunctor.{v, u}.map j)).app _ d)) →
        PreservesSiftedColimits.{w} (inclBase (SSet.uliftFunctor.{v, u}.map j) ≫ K)) :
    IsEquivalence ((siftedColimitFunctors.{w} (SSet.uliftFunctor.{v, u}.obj S) D).ι ≫
      (pre (SSet.uliftFunctor.{v, u}.map j)).app D) := by
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{v, u}.obj C).obj n) := fun n ↦
    (SSet.Ulift.small_obj_iff C n).2 inferInstance
  refine isEquivalence_restriction_preservesSiftedColimits _
    ((hP.of_fullInclusion hi).ulift) (isFullyFaithful_ulift
      (isFullyFaithful_of_fullInclusion hi hff)) (fun ⟨x⟩ ↦ ?_) (fun ⟨x⟩ ↦ ?_) hD hext
  · exact ((isSifted_ulift_iff _).2 (hsift x)).of_iso (uliftCommaIso.{v} j x)
  · exact isExtendedAt_proj_ulift j (isExtendedAt_proj_of_fullInclusion j hi (hdense x))

end InfinityCat
