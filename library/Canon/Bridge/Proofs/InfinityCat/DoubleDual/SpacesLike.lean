import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesPointCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.UniversalArrowCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.SSet.UliftHomSpace
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Quasicategories that behave like the spaces

The proofs about presheaves of small quasicategories use of the spaces and their point only the
properties collected here: few simplices with prescribed vertices, small colimits, compactness of
the point, and that a family of points on a small Kan complex is a colimit cocone exactly when it
is a weak equivalence onto the mapping space.  The spaces of a universe `w` have them, and so has
their lift to any larger universe.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main definitions

* `InfinityCat.IsSpacesLike E pt`: the properties.

## Main results

* `InfinityCat.isSpacesLike_kanComplexNerve`, `InfinityCat.isSpacesLike_ulift_kanComplexNerve`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped Cardinal
open SSet (kanComplexNerve IsColimitCylinder)

universe w v u

namespace InfinityCat

/-- A quasicategory with a vertex that behaves like the spaces with their point, for diagrams
with `w`-small sets of simplices. -/
structure IsSpacesLike (E : SSet.{u}) (pt : E _⦋0⦌) : Prop where
  /-- The underlying simplicial set is a quasicategory. -/
  quasicategory : SSet.Quasicategory E
  /-- Prescribed vertices leave few simplices. -/
  small : HasSmallSimplices.{w} E
  /-- Small diagrams have colimits. -/
  hasColimits : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K E
  /-- The vertex is compact. -/
  compact : SSet.IsCardinalCompact.{w} ℵ₀ pt
  /-- A family of arrows out of the vertex which is a weak equivalence onto the mapping space is a
  colimit cocone. -/
  isColimitCylinder : ∀ {M : SSet.{u}} {z : E _⦋0⦌} (θ : M ⟶ SSet.mapSpace E pt z),
    Canon.IsWeakEquivalence θ → IsColimitCylinder (MapSpace.family θ) z
  /-- A colimit cocone of the constant diagram at the vertex on a small Kan complex gives a weak
  equivalence onto the mapping space. -/
  isWeakEquivalence : ∀ {M : SSet.{u}}, (∀ n, Small.{w} (M.obj n)) → SSet.KanComplex M →
    ∀ {z : E _⦋0⦌} (θ : M ⟶ SSet.mapSpace E pt z),
      IsColimitCocone (MapSpace.family θ) z → Canon.IsWeakEquivalence θ

/-- The spaces and their point. -/
theorem isSpacesLike_kanComplexNerve :
    IsSpacesLike.{w} kanComplexNerve.{w} kanComplexNerve.point.{w} where
  quasicategory := SSet.kanComplexNerve_isQuasicategory.{w}
  small := hasSmallSimplices_simplicialNerve _
  hasColimits _ hK := hasColimitsOfShape_kanComplexNerve hK
  compact := isCardinalCompact_point le_rfl
  isColimitCylinder θ hθ := isColimitCylinder_of_isWeakEquivalence_points _ _ θ rfl
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hθ)
  isWeakEquivalence _ _ _ θ hθ := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_of_isColimitCocone_pointFamily _ θ hθ)

section Ulift

variable {X : SSet.{u}} {a b : X _⦋0⦌}

/-- The family of a map into a mapping space is the cylinder it is adjoint to. -/
theorem MapSpace.family_eq_homSpaceCylinder {M : SSet.{u}} (θ : M ⟶ SSet.mapSpace X a b) :
    MapSpace.family θ = (β_ M Δ[1]).hom ≫ SSet.homSpaceCylinder θ :=
  (congrArg (θ ▷ Δ[1] ≫ ·) (mapSpaceEval_eq_homSpaceCylinder a b)).trans
    ((BraidedCategory.braiding_naturality_left_assoc θ Δ[1] _).trans
      (congrArg ((β_ M Δ[1]).hom ≫ ·) ((SSet.homSpaceCylinder_comp θ (𝟙 _)).symm.trans
        (congrArg SSet.homSpaceCylinder (Category.comp_id θ)))))

/-- Maps into mapping spaces of a lift are lifts of maps into mapping spaces, their families
correspond, and so do weak equivalences. -/
theorem exists_family_uliftCylinder_eq {K : SSet.{u}} {M : SSet.{max u v}}
    (e : SSet.uliftFunctor.{v}.obj K ≅ M)
    (θ : M ⟶ SSet.mapSpace (SSet.uliftFunctor.{v}.obj X) (ULift.up a) (ULift.up b)) :
    ∃ θ₀ : K ⟶ SSet.mapSpace X a b,
      uliftCylinder.{v} (MapSpace.family θ₀) = (e.hom ▷ Δ[1]) ≫ MapSpace.family θ ∧
        (Canon.IsWeakEquivalence θ ↔ Canon.IsWeakEquivalence θ₀) := by
  obtain ⟨Φ, hΦ⟩ := SSet.Ulift.exists_homSpace_iso.{v} a b
  obtain ⟨θ₀, hθ₀⟩ := SSet.Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ θ ≫ Φ.inv)
  have h : SSet.uliftFunctor.{v}.map θ₀ ≫ Φ.hom = e.hom ≫ θ :=
    (congrArg (· ≫ Φ.hom) hθ₀).trans ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·)
      ((Category.assoc _ _ _).trans
        ((congrArg (θ ≫ ·) Φ.inv_hom_id).trans (Category.comp_id θ)))))
  refine ⟨θ₀, ?_, ?_⟩
  · refine Eq.trans ?_ (MapSpace.family_comp e.hom θ)
    refine Eq.trans ?_ (congrArg MapSpace.family h)
    refine Eq.trans ?_ ((congrArg ((β_ _ _).hom ≫ ·) (hΦ θ₀).symm).trans
      (MapSpace.family_eq_homSpaceCylinder _).symm)
    refine (congrArg uliftCylinder.{v} (MapSpace.family_eq_homSpaceCylinder θ₀)).trans ?_
    exact (congrArg ((uliftCylinderIso K).inv ≫ ·) (Functor.map_comp _ _ _)).trans rfl
  · refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso e.hom)).symm.trans ?_
    refine (Iff.of_eq (congrArg _ h.symm)).trans ?_
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso Φ.hom)).trans ?_
    exact (HigherCat.Bridge.isWeakEquivalence_iff _).trans
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).symm.trans
        ((SSet.Ulift.isWeakEquivalence_map_iff θ₀).trans
          ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).trans
            (HigherCat.Bridge.isWeakEquivalence_iff _).symm)))

/-- The properties do not depend on the universe that holds the quasicategory. -/
theorem IsSpacesLike.ulift [UnivLE.{w, u}] {pt : X _⦋0⦌} (h : IsSpacesLike.{w} X pt) :
    IsSpacesLike.{w} (SSet.uliftFunctor.{v}.obj X) (ULift.up pt) := by
  have := h.quasicategory
  have hq := (SSet.Ulift.quasicategory_iff.{v} X).2 h.quasicategory
  refine ⟨hq, h.small.ulift, fun A hA p' ↦ ?_, (isCardinalCompact_ulift_iff _ pt).2 h.compact,
    fun {M} {z} θ hθ ↦ ?_, fun {M} hM hMK {z} θ hθ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hasSmallColimits_ulift_iff.2
      (hasSmallColimits_of_hasColimitsOfShape fun K hK ↦ h.hasColimits K hK) A hA p'
    exact ⟨_, _, SSet.ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩
  · obtain ⟨z⟩ := z
    obtain ⟨Φ, -⟩ := SSet.Ulift.exists_homSpace_iso.{v} pt z
    -- the tautological family of the lifted mapping space is a colimit cocone
    obtain ⟨θ₀, he, hw⟩ := exists_family_uliftCylinder_eq Φ (𝟙 _)
    refine isColimitCylinder_family_of_isWeakEquivalence (Canon.IsWeakEquivalence.of_isIso (𝟙 _))
      (isColimitCocone_iff_isColimitCylinder.1 ((isColimitCocone_iff_of_uliftCylinder_eq Φ he z).2
        (isColimitCocone_iff_isColimitCylinder.2 (h.isColimitCylinder θ₀
          (hw.1 (Canon.IsWeakEquivalence.of_isIso (𝟙 _))))))) hθ
  · obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} M
    obtain ⟨z⟩ := z
    obtain ⟨θ₀, he, hw⟩ := exists_family_uliftCylinder_eq e θ
    have : SSet.KanComplex K := (SSet.Ulift.kanComplex_iff K).1
      (HigherCat.kanComplex_of_isIso e.hom)
    exact hw.2 (h.isWeakEquivalence hK inferInstance θ₀
      ((isColimitCocone_iff_of_uliftCylinder_eq e he z).1 hθ))

/-- The spaces of a universe, in a larger universe, and their point. -/
theorem isSpacesLike_ulift_kanComplexNerve :
    IsSpacesLike.{w} (SSet.uliftFunctor.{v}.obj kanComplexNerve.{w})
      (ULift.up kanComplexNerve.point.{w}) :=
  isSpacesLike_kanComplexNerve.ulift

end Ulift

end InfinityCat
