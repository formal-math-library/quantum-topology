import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeFibreRestriction
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceInitial

/-!
# Cones with a given apex as maps into a slice

The cones with apex `t` over a diagram `g : A ⟶ X` are the maps over `X` from `A` to the arrows
out of `t`, compatibly with restriction of diagrams.

## Main definitions and results

* `InfinityCat.LeftLocalization.coneToSlice`: the comparison.
* `InfinityCat.LeftLocalization.isIso_coneToSlice`: it is bijective.
* `InfinityCat.LeftLocalization.coneToSlice_restrict`: naturality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {X A A' Z : SSet.{u}}

/-- The start of the cylinder, in the order of factors of a family of cones. -/
theorem lift_const_zero_coneUnshuffle (A Z : SSet.{u}) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A ⊗ Z)) ≫
      SSet.coneUnshuffle A Z = lift (snd A Z) (fst A Z) ≫ SSet.ι₀ := by
  ext n x <;> rfl

/-- The end of the cylinder, in the order of factors of a family of cones. -/
theorem lift_const_one_coneUnshuffle (A Z : SSet.{u}) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A ⊗ Z)) ≫
      SSet.coneUnshuffle A Z = lift (snd A Z) (fst A Z) ≫ SSet.ι₁ := by
  ext n x <;> rfl

/-- The end of a family of arrows given by a homotopy. -/
theorem sliceLift_sliceEnd {s : X _⦋0⦌} (F : Δ[1] ⊗ Z ⟶ X)
    (hF : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ F = SSet.const s) :
    sliceLift F hF ≫ sliceEnd s =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ F := by
  conv_rhs => rw [← whiskerLeft_sliceLift_sliceEval F hF]
  rw [← endIncl_one_sliceEval, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
    SSet.comp_const, Category.comp_id]

variable (g : A ⟶ X) (t : X _⦋0⦌)

/-- The legs of the cones with apex `t`, as arrows out of `t`. -/
def coneLegsFamily : A ⊗ (SSet.coneFibre g t : SSet.{u}) ⟶ slice t :=
  sliceLift (SSet.coneUnshuffle A _ ≫ SSet.coneSpaceCylinder (SSet.coneFibre g t).ι) (by
    rw [← Category.assoc, lift_const_zero_coneUnshuffle, Category.assoc,
      SSet.ι₀_coneSpaceCylinder, SSet.coneFibre_ι_snd, lift_fst_assoc, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (snd A _ ≫ _)
        (SSet.stdSimplex.isTerminalObj₀.from _)]
    exact (congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const t).symm))).trans
        (SSet.comp_const _ _))

/-- The legs end at the diagram. -/
theorem coneLegsFamily_sliceEnd : coneLegsFamily g t ≫ sliceEnd t = fst _ _ ≫ g := by
  rw [coneLegsFamily, sliceLift_sliceEnd, ← Category.assoc, lift_const_one_coneUnshuffle,
    Category.assoc, SSet.ι₁_coneSpaceCylinder, lift_snd_assoc]

/-- **Cones as maps into the slice.** -/
def coneToSlice : (SSet.coneFibre g t : SSet.{u}) ⟶ mapOver g (sliceEnd t) :=
  mapOver.curry g (sliceEnd t) (coneLegsFamily g t) (coneLegsFamily_sliceEnd g t)

variable {g t}

/-- The legs of a family of cones from the arrows out of the apex. -/
theorem coneSpaceCylinder_eq_of_coneToSlice {φ : Z ⟶ (SSet.coneFibre g t : SSet.{u})} :
    SSet.coneSpaceCylinder (φ ≫ (SSet.coneFibre g t).ι) =
      SSet.coneShuffle A Z ≫
        (Δ[1] ◁ ((A ◁ (φ ≫ coneToSlice g t)) ≫ mapOver.ev _ _)) ≫ sliceEval t := by
  rw [coneToSlice, MonoidalCategory.whiskerLeft_comp A, Category.assoc,
    mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    coneLegsFamily, whiskerLeft_sliceLift_sliceEval, SSet.coneSpaceCylinder_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1

variable (g t)

/-- The comparison is bijective. -/
theorem isIso_coneToSlice : IsIso (coneToSlice g t) := by
  let Z := mapOver g (sliceEnd t)
  let G : (Z ⊗ A) ⊗ Δ[1] ⟶ X :=
    SSet.coneShuffle A Z ≫ (Δ[1] ◁ mapOver.ev g (sliceEnd t)) ≫ sliceEval t
  have h₀ : SSet.ι₀ ≫ G = fst Z A ≫ SSet.const t := by
    have e : SSet.ι₀ ≫ SSet.coneShuffle A Z ≫ (Δ[1] ◁ mapOver.ev g (sliceEnd t)) =
        lift (snd Z A) (fst Z A) ≫ mapOver.ev g (sliceEnd t) ≫ endIncl 0 (slice t) := by
      ext n x <;> rfl
    rw [reassoc_of% e, endIncl_zero_sliceEval, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ G = snd Z A ≫ g := by
    have e : SSet.ι₁ ≫ SSet.coneShuffle A Z ≫ (Δ[1] ◁ mapOver.ev g (sliceEnd t)) =
        lift (snd Z A) (fst Z A) ≫ mapOver.ev g (sliceEnd t) ≫ endIncl 1 (slice t) := by
      ext n x <;> rfl
    rw [reassoc_of% e, endIncl_one_sliceEval, mapOver.ev_comp, lift_fst_assoc]
  obtain ⟨ψ, hψ, hψt⟩ := SSet.exists_coneSpaceCylinder_eq G (SSet.const t) h₀ h₁
  let ψ' : Z ⟶ (SSet.coneFibre g t : SSet.{u}) := SSet.Subcomplex.lift ψ
    (SSet.range_le_coneFibre _ (hψt.trans ((congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const t).symm))).trans
        (SSet.comp_const _ _)).symm))
  have hψ' : ψ' ≫ (SSet.coneFibre g t).ι = ψ := SSet.Subcomplex.lift_ι _ _
  refine ⟨ψ', ?_, ?_⟩
  · rw [← cancel_mono (SSet.coneFibre g t).ι, Category.assoc, hψ', Category.id_comp]
    refine SSet.coneSpace_hom_ext_cylinder ?_ ?_
    · rw [SSet.coneSpaceCylinder_comp, hψ,
        ← Category.id_comp (SSet.coneFibre g t).ι, coneSpaceCylinder_eq_of_coneToSlice,
        Category.id_comp, MonoidalCategory.whiskerLeft_comp Δ[1], Category.assoc]
      simp only [G, ← Category.assoc]
      congr 2
    · rw [Category.assoc, hψt, SSet.coneFibre_ι_snd, SSet.comp_const]
      exact ((congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective
        ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const t).symm))).trans
          (SSet.comp_const _ _)).symm
  · have e : SSet.coneUnshuffle A Z ≫ SSet.coneShuffle A Z = 𝟙 _ := by
      ext n x <;> rfl
    have : IsSplitEpi (SSet.coneShuffle A Z) := ⟨⟨⟨_, e⟩⟩⟩
    refine mapOver.hom_ext g (sliceEnd t) (slice_hom_ext ?_)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← cancel_epi (SSet.coneShuffle A Z), ← coneSpaceCylinder_eq_of_coneToSlice, hψ', hψ]

/-- The comparison is compatible with restriction of diagrams. -/
theorem coneToSlice_restrict {g' : A' ⟶ X} (f : A' ⟶ A) (h : f ≫ g = g') :
    SSet.coneFibreMap t f h ≫ coneToSlice g' t =
      coneToSlice g t ≫ mapOver.precomp f h (sliceEnd t) := by
  refine mapOver.hom_ext g' (sliceEnd t) (slice_hom_ext ?_)
  rw [MonoidalCategory.whiskerLeft_comp A', MonoidalCategory.whiskerLeft_comp A', Category.assoc,
    Category.assoc, coneToSlice, coneToSlice, mapOver.whiskerLeft_curry_ev,
    mapOver.whiskerLeft_precomp_ev, ← Category.assoc, whisker_exchange, Category.assoc,
    mapOver.whiskerLeft_curry_ev]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, coneLegsFamily,
    whiskerLeft_sliceLift_sliceEval]
  have e₁ : (Δ[1] : SSet.{u}) ◁ (A' ◁ SSet.coneFibreMap t f h) ≫ SSet.coneUnshuffle A' _ =
      SSet.coneUnshuffle A' _ ≫ (SSet.coneFibreMap t f h ▷ A') ▷ Δ[1] := by
    ext n x <;> rfl
  have e₂ : (Δ[1] : SSet.{u}) ◁ (f ▷ (SSet.coneFibre g t : SSet.{u})) ≫ SSet.coneUnshuffle A _ =
      SSet.coneUnshuffle A' _ ≫ ((SSet.coneFibre g t : SSet.{u}) ◁ f) ▷ Δ[1] := by
    ext n x <;> rfl
  rw [reassoc_of% e₁, reassoc_of% e₂, ← SSet.coneSpaceCylinder_comp, SSet.coneFibreMap_ι,
    SSet.coneSpaceCylinder_comp_coneRestrict]

end InfinityCat.LeftLocalization

end
