import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Affine-space charts of a product over an affine base

If each factor of a finite product over `Spec K` has a chart that is an affine space, then the
affine space on all the variables maps isomorphically onto the open of the product lying over the
charts.

## Main results

* `AlgebraicGeometry.over_pi_hom_ext`, `AlgebraicGeometry.over_pi_lift_left`: maps into a product
  over a base.
* `AlgebraicGeometry.isOpenImmersion_productChart`, `AlgebraicGeometry.range_productChart`.
-/

open CategoryTheory Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry

/-- Maps into a product over a base are equal when they agree to the base and to the factors. -/
theorem over_pi_hom_ext {S : Scheme.{u}} {J : Type*} {Y : J → Over S} [HasProduct Y]
    {T : Scheme.{u}} {f g : T ⟶ (∏ᶜ Y).left} (w : f ≫ (∏ᶜ Y).hom = g ≫ (∏ᶜ Y).hom)
    (h : ∀ j, f ≫ (Pi.π Y j).left = g ≫ (Pi.π Y j).left) : f = g :=
  congrArg CommaMorphism.left (Pi.hom_ext (Over.homMk f rfl : Over.mk (f ≫ (∏ᶜ Y).hom) ⟶ _)
    (Over.homMk g w.symm) fun j => Over.OverMorphism.ext (h j))

/-- A lift into a product over a base is computed factor by factor. -/
theorem over_pi_lift_left {S : Scheme.{u}} {J : Type*} {Y : J → Over S} [HasProduct Y]
    {P : Over S} (p : ∀ j, P ⟶ Y j) (j : J) : (Pi.lift p).left ≫ (Pi.π Y j).left = (p j).left := by
  rw [← Over.comp_left, Pi.lift_π]

/-- A map to an affine scheme is given by its effect on global functions. -/
theorem eq_toSpecΓ_SpecMap {T : Scheme.{u}} {R : CommRingCat.{u}} (f : T ⟶ Spec R) :
    f = T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

section Chart

variable {K : Type u} [CommRing K] {J : Type} [Finite J]
  {Y : J → Over (Spec (CommRingCat.of K))} [HasProduct Y] {σ : J → Type u}
  (ι : ∀ j, Spec (CommRingCat.of (MvPolynomial (σ j) K)) ⟶ (Y j).left)
  [∀ j, IsOpenImmersion (ι j)]
  (hι : ∀ j, ι j ≫ (Y j).hom = Spec.map (CommRingCat.ofHom MvPolynomial.C))
  (c : Spec (CommRingCat.of (MvPolynomial (Σ j, σ j) K)) ⟶ (∏ᶜ Y).left)
  (hc : c ≫ (∏ᶜ Y).hom = Spec.map (CommRingCat.ofHom MvPolynomial.C))
  (hπ : ∀ j, c ≫ (Pi.π Y j).left =
    Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) (Sigma.mk j)).toRingHom) ≫ ι j)
include hι hc hπ

theorem exists_isOpenImmersion_range :
    IsOpenImmersion c ∧ Set.range c = ⋂ j, (Pi.π Y j).left ⁻¹' Set.range (ι j) := by
  let X := (∏ᶜ Y).left
  let U : X.Opens := ⟨⋂ j, (Pi.π Y j).left ⁻¹' Set.range (ι j),
    isOpen_iInter_of_finite fun j =>
      (ι j).isOpenEmbedding.isOpen_range.preimage (Pi.π Y j).left.continuous⟩
  have hU : ∀ j, Set.range (U.ι ≫ (Pi.π Y j).left) ⊆ Set.range (ι j) := by
    rintro j _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact Set.mem_iInter.1 x.2 j
  let lift (j : J) := IsOpenImmersion.lift (ι j) (U.ι ≫ (Pi.π Y j).left) (hU j)
  let Φ {R : CommRingCat.{u}} (f : U.toScheme ⟶ Spec R) := (Scheme.ΓSpecIso R).inv ≫ f.appTop
  have hΦ : ∀ {R R' : CommRingCat.{u}} (f : U.toScheme ⟶ Spec R) (g : R' ⟶ R),
      Φ (f ≫ Spec.map g) = g ≫ Φ f := fun f g => by
    simp only [Φ, Scheme.Hom.comp_appTop]
    rw [← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  let β := Φ (U.ι ≫ (∏ᶜ Y).hom)
  have hβ : ∀ j, CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (σ j) K) ≫ Φ (lift j) =
      β := fun j => by
    rw [← hΦ, ← hι j, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w (Pi.π Y j)]
  let χ : CommRingCat.of (MvPolynomial (Σ j, σ j) K) ⟶ Γ(U.toScheme, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom β.hom fun p => Φ (lift p.1) (MvPolynomial.X p.2))
  let q := U.toScheme.toSpecΓ ≫ Spec.map χ
  have hqj : ∀ j, q ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.rename (R := K) (Sigma.mk j)).toRingHom) = lift j := fun j => by
    rw [eq_toSpecΓ_SpecMap (lift j), Category.assoc, ← Spec.map_comp]
    congr 2
    ext : 1
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun x => ?_
    · refine (?_ : _ = β.hom a).trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hβ j)) a).symm
      change MvPolynomial.eval₂Hom β.hom _ (MvPolynomial.rename (Sigma.mk j) (MvPolynomial.C a)) = _
      rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
    · change MvPolynomial.eval₂Hom β.hom _ (MvPolynomial.rename (Sigma.mk j) (MvPolynomial.X x)) = _
      rw [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
  have hqX : q ≫ c = U.ι := by
    refine over_pi_hom_ext ?_ fun j => ?_
    · rw [Category.assoc, hc, eq_toSpecΓ_SpecMap (U.ι ≫ (∏ᶜ Y).hom), Category.assoc,
        ← Spec.map_comp]
      congr 2
      ext a
      exact MvPolynomial.eval₂_C _ _ a
    · rw [Category.assoc, hπ, ← Category.assoc, hqj, IsOpenImmersion.lift_fac]
  have hcU : Set.range c ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    refine Set.mem_iInter.2 fun j => ⟨Spec.map (CommRingCat.ofHom
      (MvPolynomial.rename (R := K) (Sigma.mk j)).toRingHom) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hπ, Scheme.Hom.comp_apply]
  let m := IsOpenImmersion.lift U.ι c hcU
  have hqm : q ≫ m = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, hqX, Category.id_comp]
  have hmq : m ≫ q = 𝟙 _ := by
    obtain ⟨θ, hθ⟩ := Spec.map_surjective (m ≫ q)
    have hcomp : (m ≫ q) ≫ c = c := by
      rw [Category.assoc, hqX, IsOpenImmersion.lift_fac]
    have h0 := congrArg (· ≫ (∏ᶜ Y).hom) hcomp
    simp only [Category.assoc, hc] at h0
    rw [← Category.assoc, ← hθ, ← Spec.map_comp] at h0
    have hj : ∀ j, CommRingCat.ofHom (MvPolynomial.rename (R := K) (Sigma.mk j)).toRingHom ≫ θ =
        CommRingCat.ofHom (MvPolynomial.rename (R := K) (Sigma.mk j)).toRingHom := fun j => by
      apply Spec.map_injective
      rw [← cancel_mono (ι j), Spec.map_comp, Category.assoc, ← hπ, hθ, ← Category.assoc, hcomp]
    rw [← hθ, ← Spec.map_id]
    congr 1
    ext : 1
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun p => ?_
    · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h0)) a
    · have := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hj p.1)) (MvPolynomial.X p.2)
      simpa using this
  have : IsIso m := ⟨q, hmq, hqm⟩
  have hm : c = m ≫ U.ι := (IsOpenImmersion.lift_fac _ _ _).symm
  refine ⟨hm ▸ inferInstance, ?_⟩
  change _ = (U : Set X)
  refine Set.Subset.antisymm (hcU.trans U.range_ι.subset) fun x hx => ?_
  exact ⟨q ⟨x, hx⟩, (congrArg (fun f : U.toScheme ⟶ X => f ⟨x, hx⟩) hqX)⟩

/-- The affine space on all the variables is an open of the product. -/
theorem isOpenImmersion_productChart : IsOpenImmersion c :=
  (exists_isOpenImmersion_range ι hι c hc hπ).1

/-- It consists of the points lying over all the charts. -/
theorem range_productChart : Set.range c = ⋂ j, (Pi.π Y j).left ⁻¹' Set.range (ι j) :=
  (exists_isOpenImmersion_range ι hι c hc hπ).2

end Chart

end AlgebraicGeometry
