import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftRefinement
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageComposition

/-!
# Extraordinary inverse images compose

For maps `f : X ⟶ Y` and `g : Y ⟶ Z` of smooth quasi-compact schemes over a field of
characteristic zero, `f^! g^!` is `(g f)^!` on bounded complexes of D-modules: the derived inverse
image along `f` respects the parts of `Y`, so it passes through the componentwise shift of `g^!`,
and on the common refinement of the parts the shifts add up.

## Main results

* `ClassicalLanglands.shriekPullbackCompIso`: `f^! g^! ≅ (g f)^!` on bounded objects.
-/

noncomputable section

universe w₁ w₂ w₃ u t

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (g : Y ⟶ Z)

section Parts

variable [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [CompactSpace X.left] [CompactSpace Y.left] {ι : Type t} {W : ι → Y.left.Opens}
  (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)

omit [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [CompactSpace X.left] [CompactSpace Y.left] in
lemma pairwise_disjoint_preimage (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) :
    Pairwise fun i j => (f.left ⁻¹ᵁ W i) ⊓ (f.left ⁻¹ᵁ W j) = ⊥ := fun i j h =>
  eq_bot_iff.2 fun x hx => ((hdisj h).le (show f.left x ∈ W i ⊓ W j from hx)).elim

omit [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [CompactSpace X.left] [CompactSpace Y.left] in
lemma iSup_preimage (hcov : ⨆ i, W i = ⊤) : ⨆ i, f.left ⁻¹ᵁ W i = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (trivial : f.left x ∈ (⊤ : Y.left.Opens)))
    exact Opens.mem_iSup.2 ⟨i, hi⟩

/-- **The derived inverse image commutes with componentwise shifts.** -/
def derivedInverseImageShiftIso (d : ι → ℤ) :
    componentShift (differentialOperatorSheaf Y) hdisj hcov d ⋙ derivedInverseImage f ≅
      derivedInverseImage f ⋙ componentShift (differentialOperatorSheaf X)
        (pairwise_disjoint_preimage f hdisj) (iSup_preimage f hcov) d :=
  letI : ∀ i, HasDerivedCategory
      (SheafOfModules.{u} (restrictSheafRing (W i) (differentialOperatorSheaf Y))) :=
    fun _ => HasDerivedCategory.standard _
  letI : ∀ i, HasDerivedCategory
      (SheafOfModules.{u} (restrictSheafRing (f.left ⁻¹ᵁ W i) (differentialOperatorSheaf X))) :=
    fun _ => HasDerivedCategory.standard _
  componentShiftCompIso hdisj hcov (pairwise_disjoint_preimage f hdisj) (iSup_preimage f hcov) id
    (RelativeBimodule.derivedTensor (constantsHom Y) (transferBimodule f))
    (fun _ _ => rfl) fun _ m hm A hA => by
      refine IsZero.of_iso ?_ ((RelativeBimodule.derivedTensorRestrictIso (D := W m)
        (U := f.left ⁻¹ᵁ W m) (g := preimageRestrictMap f.left.base (W m)) (constantsHom Y)
        (transferBimodule f) rfl).app A)
      exact Functor.map_isZero (RelativeBimodule.derivedTensor
        (restrictSheafScalar (W m) (constantsHom Y)) ((transferBimodule f).restrictSheafOpen
          (g := preimageRestrictMap f.left.base (W m)) rfl)) (hA m hm)

end Parts

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [QuasiCompact X.hom]
  [QuasiCompact Y.hom]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The parts of `X` on which the dimensions of `X`, `Y` and `Z` are constant. -/
abbrev compPartsLocus (p : (ℕ × ℕ) × (ℕ × ℕ)) : X.left.Opens :=
  dimensionPairLocus f p.1 ⊓ f.left ⁻¹ᵁ dimensionPairLocus g p.2

omit [CharZero k] [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] in
lemma compPartsLocus_le (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    compPartsLocus f g p ≤ dimensionPairLocus (f ≫ g) (p.1.1, p.2.2) :=
  fun _ hx => ⟨hx.1.1, hx.2.2⟩

omit [CharZero k] [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] in
lemma snd_eq_fst_of_compPartsLocus_ne_bot {p : (ℕ × ℕ) × (ℕ × ℕ)}
    (h : compPartsLocus f g p ≠ ⊥) : p.1.2 = p.2.1 := by
  by_contra hne
  exact h (eq_bot_iff.2 fun x hx => ((pairwise_disjoint_dimensionLocus Y hne).le
    (show f.left x ∈ dimensionLocus Y p.1.2 ⊓ dimensionLocus Y p.2.1 from
      ⟨hx.1.2, hx.2.1⟩)).elim)

/-- On the common refinement the shifts of `g^!` and `f^!` add up to that of `(g f)^!`. -/
def componentShiftDimensionIso :
    haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
    componentShift (differentialOperatorSheaf X)
        (pairwise_disjoint_preimage f (pairwise_disjoint_dimensionPairLocus g))
        (iSup_preimage f (iSup_dimensionPairLocus g)) (fun p => (p.1 : ℤ) - p.2) ⋙
      componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
        (iSup_dimensionPairLocus f) (fun p => (p.1 : ℤ) - p.2) ≅
      componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus (f ≫ g))
        (iSup_dimensionPairLocus (f ≫ g)) fun p => (p.1 : ℤ) - p.2 :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  letI : ∀ i, HasDerivedCategory
      (SheafOfModules.{u}
        (restrictSheafRing (compPartsLocus f g i) (differentialOperatorSheaf X))) :=
    fun _ => HasDerivedCategory.standard _
  let hd := pairwise_disjoint_inf (pairwise_disjoint_dimensionPairLocus f)
    (pairwise_disjoint_preimage f (pairwise_disjoint_dimensionPairLocus g))
  let hc :=
    iSup_inf_eq_top (iSup_dimensionPairLocus f) (iSup_preimage f (iSup_dimensionPairLocus g))
  Functor.isoWhiskerRight (componentShiftRefineIso (pairwise_disjoint_preimage f
      (pairwise_disjoint_dimensionPairLocus g)) (iSup_preimage f (iSup_dimensionPairLocus g))
      hd hc Prod.snd (fun _ => inf_le_right) _) _ ≪≫
    Functor.isoWhiskerLeft _ (componentShiftRefineIso (pairwise_disjoint_dimensionPairLocus f)
      (iSup_dimensionPairLocus f) hd hc Prod.fst (fun _ => inf_le_left) _) ≪≫
    componentShiftAddIso hd hc _ _ ≪≫
    componentShiftCongr hd hc (fun p hp => by
      have e := snd_eq_fst_of_compPartsLocus_ne_bot f g hp
      show ((p.2.1 : ℤ) - p.2.2) + ((p.1.1 : ℤ) - p.1.2) = (p.1.1 : ℤ) - p.2.2
      rw [e]
      ring) ≪≫
    (componentShiftRefineIso (pairwise_disjoint_dimensionPairLocus (f ≫ g))
      (iSup_dimensionPairLocus (f ≫ g)) hd hc (fun p => (p.1.1, p.2.2)) (compPartsLocus_le f g)
      fun p => (p.1 : ℤ) - p.2).symm

/-- **`f^! g^! ≅ (g f)^!` on bounded objects.** -/
def shriekPullbackCompIso :
    DerivedCategory.TStructure.t.bounded.ι ⋙ shriekPullback g ⋙ shriekPullback f ≅
      DerivedCategory.TStructure.t.bounded.ι ⋙ shriekPullback (f ≫ g) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  haveI : CompactSpace Y.left := compactSpace_of_quasiCompact Y
  Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (derivedInverseImage g) ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (derivedInverseImageShiftIso f
          (pairwise_disjoint_dimensionPairLocus g) (iSup_dimensionPairLocus g) _) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (componentShiftDimensionIso f g)) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedInverseImageCompIso f g) _ ≪≫ Functor.associator _ _ _

end ClassicalLanglands
