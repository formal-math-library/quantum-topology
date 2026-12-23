import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CollageUnit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Restriction
import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Restriction is an equivalence on maps preserving filtered colimits

Let `f : C ⟶ D` be fully faithful with small source, dense, and with filtered slices `C ×_D D_{/d}`,
as the inclusion of a small infinity-category in its Ind-completion is.  A map out of `D` that
preserves small filtered colimits is then pointwise left extended along `f`, and into a target
with small filtered colimits every map out of `C` has such an extension.  If these extensions
preserve small filtered colimits, restriction along `f` from the maps preserving them to all maps
out of `C` is an equivalence.

See more: Lurie, *Higher topos theory*, Lemma 5.3.5.8 and Proposition 5.3.5.10.

## Main results

* `InfinityCat.PreservesFilteredColimits.isExtendedAt`
* `InfinityCat.hasColimitsAlong_of_isCardinalFiltered`
* `InfinityCat.isEquivalence_restriction_preservesFilteredColimits`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed Cardinal
open CartesianMonoidalCategory (fst snd)
open SSet (mapCollage homOfVertex diagramVertex)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase toSlice)
open InfinityCat.KanExtensions (IsExtendedAt HasColimitsAlong comma commaProj)
open Canon.RelativeExtension (slice)

universe w u

noncomputable section

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- A map preserving small filtered colimits carries colimit cylinders on small filtered shapes to
colimit cylinders. -/
theorem PreservesFilteredColimits.isColimitCocone_comp [SSet.Quasicategory E] {G : D ⟶ E}
    (hG : PreservesFilteredColimits.{w} G) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n))
    (hfil : SSet.IsCardinalFiltered.{w} ℵ₀ K) {h : K ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌}
    (hh : IsColimitCocone h x) : IsColimitCocone (h ≫ G) (G.app _ x) := by
  obtain ⟨c, hc, hx⟩ := SSet.exists_coconeCylinder_eq (p := SSet.ι₀ ≫ h) h x rfl hh.choose
  rw [← hc, ← hx] at hh ⊢
  exact (mapsToColimit_iff_isColimitCocone G c).1 (hG K hK _ c hfil hh.sset)

/-- A map preserves small filtered colimits as soon as it carries colimit cylinders on small
filtered shapes to colimit cylinders. -/
theorem preservesFilteredColimits_of_isColimitCocone_comp [SSet.Quasicategory D]
    [SSet.Quasicategory E] {G : D ⟶ E}
    (hG : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → SSet.IsCardinalFiltered.{w} ℵ₀ K →
      ∀ (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), IsColimitCocone h x →
        IsColimitCocone (h ≫ G) (G.app _ x)) :
    PreservesFilteredColimits.{w} G := fun K hK _ c hfil hc ↦
  (mapsToColimit_iff_isColimitCocone G c).2 (hG K hK hfil _ _ (isColimitCocone_of_sset hc))

variable (f : C ⟶ D)

/-- Along a map with small filtered slices the diagrams into a quasicategory with small filtered
colimits have colimits. -/
theorem hasColimitsAlong_of_isCardinalFiltered [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) [SSet.Quasicategory E]
    (hfil : ∀ d, SSet.IsCardinalFiltered.{w} ℵ₀ (comma f d))
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), SSet.IsCardinalFiltered.{w} ℵ₀ K →
      ∀ p : K ⟶ E, ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c) (F : C ⟶ E) :
    HasColimitsAlong f F := fun d ↦ by
  obtain ⟨c, hc⟩ := hE _ (small_baseChange_slice f hD d) (hfil d) (commaProj f d ≫ F)
  exact ⟨_, _, (SSet.ι₀_coconeCylinder c).trans (Category.assoc _ _ _),
    isColimitCocone_iff_isColimitCylinder.1 (isColimitCocone_of_sset hc)⟩

/-- A map preserving small filtered colimits is extended along `f` wherever the identity is and
the slice is filtered. -/
theorem PreservesFilteredColimits.isExtendedAt [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) [SSet.Quasicategory D] [SSet.Quasicategory E] {G : D ⟶ E}
    (hG : PreservesFilteredColimits.{w} G) {d : D _⦋0⦌}
    (hfil : SSet.IsCardinalFiltered.{w} ℵ₀ (comma f d))
    (hd : IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d)) :
    IsExtendedAt (IsSource f) (proj f ≫ G) ((inclBase f).app _ d) := by
  have h := hG.isColimitCocone_comp (small_collage_slice f hD d)
    (hfil.of_iso (asIso (toSlice f d))) (isColimitCocone_iff_isColimitCylinder.2 hd)
  rw [Category.assoc] at h
  exact isColimitCocone_iff_isColimitCylinder.1 h

/-- Restriction along a dense fully faithful map with small filtered slices, from the maps
preserving small filtered colimits to all maps out of the source, is an equivalence as soon as
pointwise extensions preserve small filtered colimits. -/
theorem isEquivalence_restriction_preservesFilteredColimits [SSet.Quasicategory C]
    [SSet.Quasicategory D] [SSet.Quasicategory E] [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) (hf : IsFullyFaithful f)
    (hfil : ∀ d, SSet.IsCardinalFiltered.{w} ℵ₀ (comma f d))
    (hdense : ∀ d, IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d))
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), SSet.IsCardinalFiltered.{w} ℵ₀ K →
      ∀ p : K ⟶ E, ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    (hext : ∀ K : mapCollage f ⟶ E,
      (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) →
        PreservesFilteredColimits.{w} (inclBase f ≫ K)) :
    IsEquivalence ((fullSubcomplex ((ihom D).obj E)
      {F | PreservesFilteredColimits.{w} (homOfVertex F)}).ι ≫ (pre f).app E) :=
  isEquivalence_restriction_of_extended f _ (hasColimitsAlong_of_isCardinalFiltered f hD hfil hE)
    (KanExtensions.isInvertibleTransformation_toBase hf)
    (fun K hK ↦ by
      show PreservesFilteredColimits.{w} (homOfVertex (diagramVertex (inclBase f ≫ K)))
      rw [SSet.homOfVertex_diagramVertex_eq]
      exact hext K hK)
    fun _ hv d ↦ PreservesFilteredColimits.isExtendedAt f hD hv (hfil d) (hdense d)

end InfinityCat
