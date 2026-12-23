/-
Principal parts along the diagonal of a family.
-/
import Canon.Lemmas.AlgebraicGeometry.EtaleDiagonal

/-!
# Principal parts along the diagonal of a family

Let `V` be an affine open subset of a scheme `X` over `Spec A` with a function `T`.  On the fibre
product of `X` and `V` a section `e` of a module over `V` can be divided by powers of the difference
of the two copies of `T` where this has no zeros.  On the fibre over a point `y` of `V` the result
is the quotient of `e` by a power of `T - T(y)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.existsUnique_pow_smul_eq`: division by a function without zeros.
* `AlgebraicGeometry.IsAffineOpen.exists_principalPart`: the quotients on all fibres.
-/

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

open Scheme.Modules

/-- A function is invertible where it has no zeros. -/
theorem Scheme.isUnit_map_of_le_basicOpen {Y : Scheme.{u}} {D W : Y.Opens} (τ : Γ(Y, D))
    (hWD : W ≤ D) (hW : W ≤ Y.basicOpen τ) : IsUnit (Y.presheaf.map (homOfLE hWD).op τ) := by
  have h := (RingedSpace.isUnit_res_basicOpen Y.toRingedSpace τ).map
    (Y.presheaf.map (homOfLE hW).op).hom
  have e : Y.presheaf.map (homOfLE (Y.basicOpen_le τ)).op ≫ Y.presheaf.map (homOfLE hW).op =
      Y.presheaf.map (homOfLE hWD).op := (Y.presheaf.map_comp _ _).symm
  exact ConcreteCategory.congr_hom e τ ▸ h

/-- A section can be divided by the powers of a function without zeros. -/
theorem Scheme.Modules.existsUnique_pow_smul_eq {Y : Scheme.{u}} (M : Y.Modules) {D W : Y.Opens}
    {τ : Γ(Y, D)} (hWD : W ≤ D) (hW : W ≤ Y.basicOpen τ) (k : ℕ) (t : Γ(M, W)) :
    ∃! s : Γ(M, W), Y.presheaf.map (homOfLE hWD).op τ ^ k • s = t := by
  obtain ⟨v, hv⟩ := (Y.isUnit_map_of_le_basicOpen τ hWD hW).pow k
  rw [← hv]
  refine ⟨(↑v⁻¹ : Γ(Y, W)) • t, (smul_smul _ _ _).trans ?_, fun s hs => ?_⟩
  · rw [v.mul_inv, one_smul]
  · rw [← hs, smul_smul, v.inv_mul, one_smul]

namespace IsAffineOpen

variable {X X' : Scheme.{u}} {V : X.Opens} {g : X' ⟶ X}
  {f' : X' ⟶ Spec Γ(X, V)}

/-- The difference of the two copies of a function, on a fibre. -/
theorem appLE_sub {K : CommRingCat.{u}} {y : Γ(X, V) ⟶ K} {F : Scheme.{u}} {i : F ⟶ X'}
    {r : F ⟶ Spec K} (hi : i ≫ f' = r ≫ Spec.map y) (T : Γ(X, V)) {W : F.Opens}
    (e : W ≤ i ⁻¹ᵁ g ⁻¹ᵁ V) :
    i.appLE (g ⁻¹ᵁ V) W e (g.app V T - baseToSections f' (g ⁻¹ᵁ V) T) =
      (i ≫ g).appLE V W e T - baseToSections r W (y T) := by
  rw [map_sub, appLE_baseToSections f' r i hi]
  exact congrArg (· - _) (ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE i g V W e) T).symm

/-- **Principal parts.**  Let the difference of the two copies of `T` have no zeros on `U`.  For a
section `e` over `V` there is a section over `U` that is `(T - T(y)) ^ (-k) e` on the fibre over
every point `y` of `V`. -/
theorem exists_principalPart (M : X.Modules) (e : Γ(M, V)) (T : Γ(X, V)) (k : ℕ) {U : X'.Opens}
    (hUV : U ≤ g ⁻¹ᵁ V) (hU : U ≤ X'.basicOpen (g.app V T - baseToSections f' (g ⁻¹ᵁ V) T)) :
    ∃ s : Γ((pullback g).obj M, U), ∀ ⦃K : CommRingCat.{u}⦄ ⦃y : Γ(X, V) ⟶ K⦄ ⦃F : Scheme.{u}⦄
      ⦃i : F ⟶ X'⦄ ⦃r : F ⟶ Spec K⦄, i ≫ f' = r ≫ Spec.map y → ∀ ⦃W : F.Opens⦄ (hW : W ≤ i ⁻¹ᵁ U),
      ((i ≫ g).appLE V W (hW.trans (i.preimage_mono hUV)) T - baseToSections r W (y T)) ^ k •
          ((pullbackComp i g).hom.app M).app W (pullbackSectionHom i _ hW s) =
        pullbackSectionHom (i ≫ g) M (hW.trans (i.preimage_mono hUV)) e := by
  obtain ⟨s, hs, -⟩ := existsUnique_pow_smul_eq ((pullback g).obj M) hUV hU k
    (pullbackSectionHom g M hUV e)
  refine ⟨s, fun K y F i r hi W hW => ?_⟩
  have h1 : i.appLE U W hW (X'.presheaf.map (homOfLE hUV).op
      (g.app V T - baseToSections f' (g ⁻¹ᵁ V) T)) = _ :=
    (ConcreteCategory.congr_hom (i.map_appLE (hW.trans (i.preimage_mono le_rfl)) (homOfLE hUV).op)
      _).trans (appLE_sub hi T (hW.trans (i.preimage_mono hUV)))
  rw [← pullbackComp_hom_pullbackSection i g M hUV hW, ← hs, pullbackSection_smul, Hom.app_smul,
    map_pow, h1]

end IsAffineOpen

end AlgebraicGeometry
