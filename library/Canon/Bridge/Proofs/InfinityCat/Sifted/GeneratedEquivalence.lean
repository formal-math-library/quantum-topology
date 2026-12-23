import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.Sifted.ExtensionUnique
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Quasicategories freely generated under sifted colimits

Let `f : C ⟶ A` be dense with small sifted slices and let `g : C ⟶ B` go to a quasicategory with
small sifted colimits.  A conservative map `G : B ⟶ A` which preserves these colimits of diagrams
through `g`, is fully faithful out of the values of `g` and carries `g` to `f` is an equivalence:
every object of `A` is
a sifted colimit of values of `f`.  If `f` is fully faithful, the inverse of `G` is the only map
preserving small sifted colimits which carries `f` to `g`.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.22.

## Main results

* `InfinityCat.isEquivalence_of_sifted_generators`
* `InfinityCat.exists_extension_of_sifted_generators`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj sourceIso toSlice)

universe w u

noncomputable section

namespace InfinityCat

open KanExtensions

/-- An equivalence of quasicategories preserves small sifted colimits. -/
theorem IsEquivalence.preservesSiftedColimits {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F) :
    PreservesSiftedColimits.{w} F := fun _ _ _ _ c hc => (hF.mapsToColimit_iff c).2 hc

variable {A B C : SSet.{u}} [SSet.Quasicategory A] [SSet.Quasicategory B] [SSet.Quasicategory C]
  [∀ n, Small.{w} (C.obj n)] {f : C ⟶ A} {g : C ⟶ B} {G : B ⟶ A}

omit [SSet.Quasicategory C] in
/-- **The criterion.**  A conservative map preserving the small sifted colimits of diagrams
through `g`, fully faithful out of the values of `g` and carrying `g` to a dense map with sifted
slices, is an equivalence. -/
theorem isEquivalence_of_sifted_generators (hA : HasSmallSimplices.{w} A)
    (hsift : ∀ a, IsSifted (comma f a))
    (hdense : ∀ a, IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ a))
    (hB : HasSiftedColimits.{w} B) (hGc : IsConservative G)
    (hG : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), IsSifted K →
      ∀ (q : K ⟶ C) (c : (SSet.coconeSpace (q ≫ g)) _⦋0⦌), SSet.IsColimitCocone c →
        SSet.MapsToColimit G c)
    (hff : ∀ (c : C _⦋0⦌) (y : B _⦋0⦌),
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G (g.app _ c) y))
    (hgG : AreNaturallyEquivalent (g ≫ G) f) : IsEquivalence G := by
  refine isEquivalence_of_colimit_generated G hGc (Set.range fun c => g.app _ c) ?_ fun z => ?_
  · rintro _ ⟨c, rfl⟩ y
    exact hff c y
  let b := (inclBase f).app _ z
  let S : SSet.{u} := Canon.RelativeExtension.slice (IsSource f) b
  let q : S ⟶ C := sliceProj (IsSource f) b ≫ (sourceIso f).inv
  have hS : ∀ n, Small.{w} (S.obj n) := small_collage_slice f hA z
  have hsS : IsSifted S := (hsift z).of_iso (asIso (toSlice f z))
  obtain ⟨c, hc⟩ := hB S hS hsS (q ≫ g)
  have hc' := isColimitCocone_of_sset hc
  have hcG := (mapsToColimit_iff_isColimitCocone G c).1 (hG S hS hsS q c hc)
  have hz : IsColimitCocone (sliceCylinder (IsSource f) b ≫ proj f) z :=
    isColimitCocone_iff_isColimitCylinder.2 (hdense z)
  have hq : SSet.ι₀ ≫ sliceCylinder (IsSource f) b ≫ proj f = q ≫ f := by
    rw [← Category.assoc, ι₀_sliceCylinder, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, ← Category.assoc, SSet.mapCollage.sourceIso_hom_ι,
      SSet.mapCollage.inclSource_proj]
  have hp : SSet.ι₀ ≫ SSet.coconeCylinder c ≫ G = q ≫ g ≫ G := by
    rw [← Category.assoc, SSet.ι₀_coconeCylinder, Category.assoc]
  have he : AreNaturallyEquivalent (SSet.ι₀ ≫ SSet.coconeCylinder c ≫ G) (q ≫ f) := by
    obtain ⟨H, h₀, h₁, hH⟩ := hgG
    rw [hp]
    exact ⟨q ▷ Δ[1] ≫ H, by rw [SSet.ι₀_comp_assoc, h₀], by rw [SSet.ι₁_comp_assoc, h₁],
      fun k => isInvertibleEdge_of_edge_eq (by
        have e : CartesianMonoidalCategory.lift (SSet.const (X := (Δ[1] : SSet.{u})) k) (𝟙 _) ≫
            q ▷ Δ[1] = CartesianMonoidalCategory.lift (SSet.const (q.app _ k)) (𝟙 _) := by
          ext n p <;> first | rfl | exact NatTrans.naturality_apply q _ k
        rw [reassoc_of% e]) (hH (q.app _ k))⟩
  obtain ⟨h', h'₀, hh'⟩ := hcG.exists_of_areNaturallyEquivalent_of_apex he
  obtain ⟨i⟩ := hh'.nonempty_iso_of_isIso hz h'₀ hq (Iso.refl _)
  obtain ⟨e, he'⟩ := exists_isInvertibleEdge_of_iso i
  refine ⟨S, SSet.coconeCylinder c, SSet.coconeApex c, fun k => ?_, hc', hcG, e, he'⟩
  rw [SSet.ι₀_coconeCylinder]
  exact ⟨q.app _ k, rfl⟩

/-- **Free generation.**  In the situation of the criterion, with `f` fully faithful, the inverse
of `G` is an equivalence preserving small sifted colimits, it carries `f` to `g`, and every map
preserving these colimits which does so is naturally equivalent to it. -/
theorem exists_extension_of_sifted_generators (hA : HasSmallSimplices.{w} A)
    (hf : IsFullyFaithful f) (hsift : ∀ a, IsSifted (comma f a))
    (hdense : ∀ a, IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ a))
    (hB : HasSiftedColimits.{w} B) (hGc : IsConservative G)
    (hG : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), IsSifted K →
      ∀ (q : K ⟶ C) (c : (SSet.coconeSpace (q ≫ g)) _⦋0⦌), SSet.IsColimitCocone c →
        SSet.MapsToColimit G c)
    (hff : ∀ (c : C _⦋0⦌) (y : B _⦋0⦌),
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G (g.app _ c) y))
    (hgG : AreNaturallyEquivalent (g ≫ G) f) :
    ∃ Φ : A ⟶ B, PreservesSiftedColimits.{w} Φ ∧ IsEquivalence Φ ∧
      AreNaturallyEquivalent (Φ ≫ G) (𝟙 A) ∧ AreNaturallyEquivalent (G ≫ Φ) (𝟙 B) ∧
      AreNaturallyEquivalent (f ≫ Φ) g ∧
      ∀ Φ' : A ⟶ B, PreservesSiftedColimits.{w} Φ' → AreNaturallyEquivalent (f ≫ Φ') g →
        AreNaturallyEquivalent Φ Φ' := by
  obtain ⟨-, -, Φ, h₁, h₂⟩ := isEquivalence_of_sifted_generators hA hsift hdense hB hGc hG hff hgG
  rw [areNaturallyEquivalent_iff_natEquiv] at h₁ h₂ hgG
  have hΦ : IsEquivalence Φ := ⟨inferInstance, inferInstance, G,
    areNaturallyEquivalent_iff_natEquiv.2 (CobordismGeneral.Localisation.natEquiv_symm h₂),
    areNaturallyEquivalent_iff_natEquiv.2 (CobordismGeneral.Localisation.natEquiv_symm h₁)⟩
  have hfΦ : SSet.NatEquiv (f ≫ Φ) g := by
    have e₁ := CobordismGeneral.Localisation.natEquiv_comp_right hgG Φ
    have e₂ := CobordismGeneral.Localisation.natEquiv_comp_left g h₁
    rw [Category.comp_id] at e₂
    rw [Category.assoc] at e₁
    exact CobordismGeneral.Localisation.natEquiv_trans
      (CobordismGeneral.Localisation.natEquiv_symm e₁)
      (CobordismGeneral.Localisation.natEquiv_symm e₂)
  refine ⟨Φ, hΦ.preservesSiftedColimits, hΦ, areNaturallyEquivalent_iff_natEquiv.2 h₂,
    areNaturallyEquivalent_iff_natEquiv.2 (CobordismGeneral.Localisation.natEquiv_symm h₁),
    areNaturallyEquivalent_iff_natEquiv.2 hfΦ, fun Φ' hΦ' h' => ?_⟩
  refine areNaturallyEquivalent_of_preservesSiftedColimits hA hf hsift hdense hB
    hΦ.preservesSiftedColimits hΦ' (areNaturallyEquivalent_iff_natEquiv.2 ?_)
  exact CobordismGeneral.Localisation.natEquiv_trans hfΦ
    (CobordismGeneral.Localisation.natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 h'))

end InfinityCat

end
