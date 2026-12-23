import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Opens that stay schematically dense after flat base change

An open `U` of a scheme `Y` is flatly dense if, for every flat `π : P ⟶ Y`, a function on `P` is
determined by its restriction to `π⁻¹ U`.  This holds when, locally, `U` contains the locus where a
regular function is invertible.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsFlatlyDense.hom_ext`: maps to affine schemes are determined
  on the inverse image.
* `BeilinsonDrinfeldGrassmannian.isFlatlyDense_of_cover`: the criterion by regular functions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace BeilinsonDrinfeldGrassmannian

variable {Y : Scheme.{u}} {U : Y.Opens}

/-- Functions on flat schemes over `Y` are determined on the inverse image of `U`. -/
def IsFlatlyDense (U : Y.Opens) : Prop :=
  ∀ ⦃P : Scheme.{u}⦄ (π : P ⟶ Y) [Flat π],
    Function.Injective (P.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ U ≤ ⊤)).op)

/-- Maps to an affine scheme are determined on the inverse image of a flatly dense open. -/
theorem IsFlatlyDense.hom_ext (h : IsFlatlyDense U) {P A : Scheme.{u}} [IsAffine A] (π : P ⟶ Y)
    [Flat π] {f g : P ⟶ A} (e : (π ⁻¹ᵁ U).ι ≫ f = (π ⁻¹ᵁ U).ι ≫ g) : f = g := by
  refine ext_of_isAffine (ConcreteCategory.hom_ext _ _ fun r => ?_)
  have e' := congrArg (fun t => t.appTop r) e
  have key : ∀ (W : P.Opens) (_ : W = π ⁻¹ᵁ U),
      Function.Injective (P.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op) := by
    rintro W rfl
    exact h π
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop] at e'
  exact key _ (π ⁻¹ᵁ U).ι_image_top e' 

/-- The inverse image of a flatly dense open along a flat map is flatly dense. -/
theorem IsFlatlyDense.preimage (h : IsFlatlyDense U) {W : Scheme.{u}} (w : W ⟶ Y) [Flat w] :
    IsFlatlyDense (w ⁻¹ᵁ U) :=
  fun _ π _ => h (π ≫ w)

/-- An open which locally contains the non-vanishing locus of a regular function is flatly
dense. -/
theorem isFlatlyDense_of_exists_regular
    (h : ∀ y : Y, ∃ V : Y.Opens, IsAffineOpen V ∧ y ∈ V ∧
      ∃ f : Γ(Y, V), IsSMulRegular Γ(Y, V) f ∧ Y.basicOpen f ≤ U) : IsFlatlyDense U := by
  intro P π _ s t hst
  choose V hV hyV f hf hfU using h
  have hW : ∀ p : P, ∃ W : P.Opens, IsAffineOpen W ∧ p ∈ W ∧ W ≤ π ⁻¹ᵁ V (π p) := fun p => by
    obtain ⟨W, hW, hpW, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 P.isBasis_affineOpens
      (show p ∈ π ⁻¹ᵁ V (π p) from hyV (π p))
    exact ⟨W, hW, hpW, hle⟩
  choose W hWa hpW hle using hW
  refine P.sheaf.eq_of_locally_eq' W ⊤ (fun p => homOfLE le_top)
    (fun p _ => TopologicalSpace.Opens.mem_iSup.2 ⟨p, hpW p⟩) s t fun p => ?_
  let g : Γ(P, W p) := π.appLE (V (π p)) (W p) (hle p) (f (π p))
  have hflat := π.flat_appLE (hV (π p)) (hWa p) (hle p)
  have hg : IsSMulRegular Γ(P, W p) g := by
    algebraize [(π.appLE (V (π p)) (W p) (hle p)).hom]
    exact IsSMulRegular.of_flat (hf (π p))
  have hle' : P.basicOpen g ≤ π ⁻¹ᵁ U := by
    rw [Scheme.basicOpen_appLE]
    exact inf_le_right.trans (π.preimage_mono (hfU (π p)))
  have hloc := (hWa p).isLocalization_basicOpen g
  have e := congrArg (P.presheaf.map (homOfLE hle').op) hst
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at e
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
    Γ(P, P.basicOpen g) (x := P.presheaf.map (homOfLE (le_top : W p ≤ ⊤)).op s)
    (y := P.presheaf.map (homOfLE (le_top : W p ≤ ⊤)).op t)).1 (by
      simp only [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← op_comp, homOfLE_comp]
      exact e)
  exact hg.pow n hn

/-- **The criterion on a cover by spectra.** -/
theorem isFlatlyDense_of_cover {ι : Type*} {S : ι → CommRingCat.{u}} (c : ∀ i, Spec (S i) ⟶ Y)
    [∀ i, IsOpenImmersion (c i)] (f : ∀ i, S i) (hf : ∀ i, IsSMulRegular (S i) (f i))
    (hfU : ∀ i, (PrimeSpectrum.basicOpen (f i) : Set (PrimeSpectrum (S i))) ⊆ c i ⁻¹' U)
    (hcov : ∀ y : Y, y ∈ U ∨ ∃ i, y ∈ Set.range (c i)) : IsFlatlyDense U := by
  refine isFlatlyDense_of_exists_regular fun y => ?_
  obtain hy | ⟨i, hy⟩ := hcov y
  · obtain ⟨V, hV, hyV, hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens hy
    exact ⟨V, hV, hyV, 1, IsSMulRegular.one _, (Y.basicOpen_le _).trans hle⟩
  · let e : S i ≅ Γ(Y, c i ''ᵁ ⊤) := (Scheme.ΓSpecIso (S i)).symm ≪≫ ((c i).appIso ⊤).symm
    refine ⟨c i ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _, ?_, e.hom (f i), ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := hy
      exact ⟨z, trivial, rfl⟩
    · intro a b hab
      have hab' := congrArg e.inv hab
      simp only [smul_eq_mul, map_mul, ← ConcreteCategory.comp_apply, Iso.hom_inv_id] at hab'
      exact (ConcreteCategory.bijective_of_isIso e.inv).1 (hf i hab')
    · show Y.basicOpen (((c i).appIso ⊤).inv ((Scheme.ΓSpecIso (S i)).inv (f i))) ≤ U
      rw [← Scheme.image_basicOpen, basicOpen_eq_of_affine]
      rintro _ ⟨z, hz, rfl⟩
      exact hfU i hz

end BeilinsonDrinfeldGrassmannian
