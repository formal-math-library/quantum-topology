import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedTransfer
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# Cofinal maps and spaces of maps over a base

The simplicial set `InfinityCat.mapOver p q` of maps over the base agrees with the older
`SSet.sectionSpace_o p q`, compatibly with restriction. For a right fibration both are Kan
complexes, so the restriction is a homotopy equivalence exactly when it is a weak equivalence and
the two notions of a cofinal map agree.

## Main results

* `Export.isRightFibration_iff_o`: the two notions of a right fibration agree.
* `Export.mapOverIso`: the two simplicial sets of maps over a base agree.
* `Export.isCofinal_iff_o`: the two notions of a cofinal map agree.
* `Export.isWeakEquivalence_precomp_of_isCofinal`: restriction along a cofinal map over any map
  to the base of a right fibration is a weak equivalence.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat (mapOver)

noncomputable section

namespace Export

variable {S S' T X Y : SSet.{u}}

/-- The two notions of a right fibration agree. -/
theorem isRightFibration_iff_o (q : X ⟶ T) :
    InfinityCat.IsRightFibration q ↔ SSet.IsRightFibration_o q := by
  refine ⟨fun hq n i hi ↦ ⟨fun {f g} sq ↦ ?_⟩, fun hq n i hi σ₀ τ w ↦ ?_⟩
  · obtain ⟨σ, h₁, h₂⟩ := hq n i hi f g sq.w
    exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩
  · have := hq n i hi
    have sq : CommSq σ₀ _ q τ := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Maps over the base, in two forms. -/
def mapOverIso (p : S ⟶ T) (q : X ⟶ T) : (SSet.sectionSpace_o p q : SSet.{u}) ≅ mapOver p q where
  hom := mapOver.curry p q (uncurry (SSet.sectionSpace_o p q).ι) (by
    have h := SSet.sectionSpace_o.uncurry_ι_comp (𝟙 (SSet.sectionSpace_o p q : SSet.{u}))
    rwa [Category.id_comp] at h)
  inv := SSet.sectionSpace_o.liftHom (mapOver.ev p q) (mapOver.ev_comp p q)
  hom_inv_id := by
    refine (cancel_mono (SSet.sectionSpace_o p q).ι).1 (((Category.assoc _ _ _).trans ?_).trans
      (Category.id_comp _).symm)
    apply uncurry_injective
    rw [uncurry_natural_left]
    change _ ≫ uncurry (curry _) = _
    rw [uncurry_curry, mapOver.whiskerLeft_curry_ev]
  inv_hom_id := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← uncurry_natural_left]
    change uncurry (curry _) = _
    rw [uncurry_curry, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The identification of maps over the base commutes with evaluation. -/
theorem whiskerLeft_mapOverIso_hom_ev (p : S ⟶ T) (q : X ⟶ T) :
    (S ◁ (mapOverIso p q).hom) ≫ mapOver.ev p q = uncurry (SSet.sectionSpace_o p q).ι :=
  by rw [mapOverIso, mapOver.whiskerLeft_curry_ev]

/-- The identification of maps over the base commutes with composition with a map over it. -/
theorem mapOverIso_hom_precomp (i : S' ⟶ S) (p : S ⟶ T) (q : X ⟶ T) :
    (mapOverIso p q).hom ≫ mapOver.precomp i rfl q =
      SSet.sectionSpace_o.restrict i p q ≫ (mapOverIso (i ≫ p) q).hom := by
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_mapOverIso_hom_ev, whiskerLeft_mapOverIso_hom_ev, ← uncurry_natural_left]
  have h := SSet.sectionSpace_o.uncurry_restrict i (𝟙 (SSet.sectionSpace_o p q : SSet.{u}))
  rw [Category.id_comp, Category.id_comp] at h
  exact h.symm

/-- The identification of sections commutes with restriction. -/
theorem mapOverIso_hom_restrict (v : S ⟶ T) (q : X ⟶ T) :
    (mapOverIso (𝟙 T) q).hom ≫ mapOver.restrict v q =
      SSet.sectionSpace_o.restrict v (𝟙 T) q ≫ (mapOverIso (v ≫ 𝟙 T) q).hom ≫
        (mapOver.precompIso (Iso.refl S) (p := v) (π := v ≫ 𝟙 T) (by simp) q).hom := by
  have h : mapOver.restrict v q = mapOver.precomp v rfl q ≫
      (mapOver.precompIso (Iso.refl S) (p := v) (π := v ≫ 𝟙 T) (by simp) q).hom := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    change _ = _ ≫ (S ◁ mapOver.precomp (p := v) (π := v ≫ 𝟙 T) (𝟙 S) (by simp) q) ≫ _
    rw [mapOver.whiskerLeft_precomp_ev, mapOver.whiskerLeft_restrict_ev, id_whiskerRight,
      Category.id_comp, mapOver.whiskerLeft_precomp_ev]
  rw [h, ← Category.assoc, mapOverIso_hom_precomp, Category.assoc]

/-- The maps over the base into a right fibration form a Kan complex. -/
theorem kanComplex_mapOver (p : S ⟶ T) {q : X ⟶ T} (hq : InfinityCat.IsRightFibration q) :
    SSet.KanComplex (mapOver p q) := by
  have := SSet.kanComplex_sectionSpace ((isRightFibration_iff_o q).1 hq) p
  exact Canon.kanComplex_of_iso (mapOverIso p q)

/-- A homotopy equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_isHomotopyEquivalence {f : X ⟶ Y}
    (hf : InfinityCat.IsHomotopyEquivalence f) : HigherCat.IsWeakEquivalence f := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  exact HigherCat.isWeakEquivalence_of_homotopyInverse f g
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H₁) (HigherCat.HomotopyClass.mk_eq_of_homotopy H₂)

/-- A weak equivalence of Kan complexes is a homotopy equivalence. -/
theorem isHomotopyEquivalence_of_isWeakEquivalence [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : Canon.IsWeakEquivalence f) : InfinityCat.IsHomotopyEquivalence f := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopy_inverse
  obtain ⟨H₁, a₁, b₁⟩ := h₁.exists_homotopy
  obtain ⟨H₂, a₂, b₂⟩ := h₂.exists_homotopy
  exact ⟨g, ⟨InfinityCat.homotopyMk H₁ a₁ b₁⟩, ⟨InfinityCat.homotopyMk H₂ a₂ b₂⟩⟩

/-- The two notions of a cofinal map agree. -/
theorem isCofinal_iff_o (v : S ⟶ T) : InfinityCat.IsCofinal v ↔ SSet.IsCofinal v := by
  constructor
  · intro hv Z q hq
    have h := (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_of_isHomotopyEquivalence (hv Z q ((isRightFibration_iff_o q).2 hq)))
    have h' := (Canon.IsWeakEquivalence.of_isIso (mapOverIso (𝟙 T) q).hom).comp h
    rw [mapOverIso_hom_restrict] at h'
    exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 h'
  · intro hv Z q hq
    have := kanComplex_mapOver (𝟙 T) hq
    have := kanComplex_mapOver v hq
    refine isHomotopyEquivalence_of_isWeakEquivalence
      ((Canon.IsWeakEquivalence.of_isIso (mapOverIso (𝟙 T) q).hom).comp_iff_right.1 ?_)
    rw [mapOverIso_hom_restrict]
    exact (hv q ((isRightFibration_iff_o q).1 hq)).comp (Canon.IsWeakEquivalence.of_isIso _)

/-- Composition with a cofinal map is a weak equivalence of maps over any base into a right
fibration. -/
theorem isWeakEquivalence_precomp_of_isCofinal {v : S' ⟶ S} (hv : InfinityCat.IsCofinal v)
    (p : S ⟶ T) {q : X ⟶ T} (hq : InfinityCat.IsRightFibration q) :
    HigherCat.IsWeakEquivalence (mapOver.precomp v (rfl : v ≫ p = v ≫ p) q) := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.of_isIso (mapOverIso p q).hom).comp_iff_right.1 ?_)
  rw [mapOverIso_hom_precomp]
  exact (((isCofinal_iff_o v).1 hv).isWeakEquivalence_restrict p
    ((isRightFibration_iff_o q).1 hq)).comp (Canon.IsWeakEquivalence.of_isIso _)

end Export
