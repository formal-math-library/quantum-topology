import Canon.Lemmas.ComplementaryLemmas.DeRham.Chart
import Canon.Lemmas.ComplementaryLemmas.DeRham.Hodge
import Canon.Lemmas.ComplementaryLemmas.EllipticDeRham.InvariantForm
import Canon.Lemmas.FurtherNotions.EllipticCurve.Sum

/-!
# The first de Rham cohomology of an elliptic curve

A Weierstrass curve over a ring `R` is covered by two affine charts. The functions and the one-forms
on the charts and on their common part give the first de Rham cohomology.

## Main results

* `ComplementaryLemmas.EllipticDeRham.exists_frame`: the one-forms are the multiples of a global one-form.
* `ComplementaryLemmas.EllipticDeRham.nonempty_linearEquiv_globalOneForms`: the global one-forms are free
  of rank one.
* `ComplementaryLemmas.EllipticDeRham.nonempty_linearEquiv_cechCohomologyOne`: so is the first cohomology
  of the structure sheaf.
* `ComplementaryLemmas.EllipticDeRham.injective_formClass_curve`,
  `ComplementaryLemmas.EllipticDeRham.surjective_toCechCohomologyOne_curve`: the Hodge filtration
  degenerates.
* `ComplementaryLemmas.EllipticDeRham.nonempty_linearEquiv_cohomologyOne`: the first de Rham cohomology is
  free of rank two.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry AbelianScheme
open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme ComplementaryLemmas.DeRham KaehlerDifferential

universe u

noncomputable section

namespace ComplementaryLemmas.EllipticDeRham

attribute [local instance] sectionsAlgebra

variable {R : Type u} [CommRing R] (W : Projective R)

/-- A Weierstrass curve is separated. -/
instance isSeparated_left : (curve W).left.IsSeparated where
  isSeparated_terminal_from :=
    (Subsingleton.elim _ _ : structureMap W ≫ terminal.from (Spec (.of R)) = terminal.from _) ▸
      inferInstance

/-- The ranges of the charts `Y ≠ 0` and `Z ≠ 0` of a Weierstrass curve. -/
def chartOpen (i : Fin 2) : (curve W).left.affineOpens :=
  ⟨chart W i ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion (chart W i)⟩

/-- The charts cover the curve. -/
theorem sup_chartOpen : (chartOpen W 0).1 ⊔ (chartOpen W 1).1 = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨i, y, rfl⟩ := exists_chart_eq W x
  match i with
  | 0 => exact .inl ⟨y, trivial, rfl⟩
  | 1 => exact .inr ⟨y, trivial, rfl⟩

/-- The range of the overlap of the charts. -/
theorem image_overlap :
    (overlapInl W ≫ chart W 1) ''ᵁ ⊤ = (chartOpen W 0).1 ⊓ (chartOpen W 1).1 := by
  ext z
  constructor
  · rintro ⟨w, -, rfl⟩
    refine ⟨⟨overlapInr W w, trivial, ?_⟩, ⟨overlapInl W w, trivial, rfl⟩⟩
    exact congrArg (fun f => f w) (pushout.condition (f := overlapInl W) (g := overlapInr W)).symm
  · rintro ⟨⟨y, -, rfl⟩, x, -, hx⟩
    obtain ⟨w, rfl, -⟩ := (inl_eq_inr_iff _ _).1 hx
    exact ⟨w, trivial, hx⟩

/-- The functions on a chart. -/
def chartFunctions (i : Fin 2) : Γ((curve W).left, (chartOpen W i).1) ≃ₐ[R] ChartRing W i.succ :=
  chartEquiv (X := curve W) (chart W i) (chart_structureMap W i) rfl

private theorem overlapInr_eq :
    overlapInr W = Spec.map (CommRingCat.ofHom (restrict W 0).toRingHom) :=
  (Spec.map_comp _ _).symm

private theorem specMap_restrict : (i : Fin 2) →
    Spec.map (CommRingCat.ofHom (restrict W i).toRingHom) ≫ chart W i = overlapInl W ≫ chart W 1
  | 0 => by
    rw [← overlapInr_eq]
    exact (pushout.condition (f := overlapInl W) (g := overlapInr W)).symm
  | 1 => rfl

private theorem overlap_structureMap : (overlapInl W ≫ chart W 1) ≫ structureMap W =
    Spec.map (CommRingCat.ofHom (algebraMap R (OverlapRing W 2 1))) := by
  rw [← specMap_restrict W 1, Category.assoc, chart_structureMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (restrict W 1).comp_algebraMap

/-- The functions on the overlap of the charts. -/
def overlapFunctions :
    Γ((curve W).left, (chartOpen W 0).1 ⊓ (chartOpen W 1).1) ≃ₐ[R] OverlapRing W 2 1 :=
  chartEquiv (X := curve W) (overlapInl W ≫ chart W 1) (overlap_structureMap W) (image_overlap W)

/-- Restriction of functions from a chart to the overlap. -/
theorem overlapFunctions_restrictSections (i : Fin 2)
    (h : (chartOpen W 0).1 ⊓ (chartOpen W 1).1 ≤ (chartOpen W i).1)
    (a : Γ((curve W).left, (chartOpen W i).1)) :
    overlapFunctions W (restrictSections (curve W) h a) = restrict W i (chartFunctions W i a) :=
  chartEquiv_restrictSections (X := curve W) (chart_structureMap W i) (overlap_structureMap W)
    (specMap_restrict W i) rfl (image_overlap W) h a

variable {W} in
/-- The functions on the curve are the constants. -/
theorem exists_eq_algebraMap_of_restrictSections {a₀ : Γ((curve W).left, (chartOpen W 0).1)}
    {a₁ : Γ((curve W).left, (chartOpen W 1).1)}
    (h : restrictSections (curve W)
      (inf_le_left : (chartOpen W 0).1 ⊓ (chartOpen W 1).1 ≤ (chartOpen W 0).1) a₀ =
        restrictSections (curve W) inf_le_right a₁) :
    ∃ r : R, a₀ = algebraMap R _ r ∧ a₁ = algebraMap R _ r := by
  have h := congrArg (overlapFunctions W) h
  rw [overlapFunctions_restrictSections W 0, overlapFunctions_restrictSections W 1] at h
  obtain ⟨r, h₀, h₁⟩ := exists_eq_algebraMap h
  exact ⟨r, (chartFunctions W 0).injective (h₀.trans ((chartFunctions W 0).commutes r).symm),
    (chartFunctions W 1).injective (h₁.trans ((chartFunctions W 1).commutes r).symm)⟩

/-- The function `x ^ 2 / y` on the common part of the charts. -/
def mixedSection : Γ((curve W).left, (chartOpen W 0).1 ⊓ (chartOpen W 1).1) :=
  (overlapFunctions W).symm (mixed W)

/-- The functions on the common part of the charts. -/
theorem exists_eq_smul_mixedSection (b : Γ((curve W).left, (chartOpen W 0).1 ⊓ (chartOpen W 1).1)) :
    ∃ (g₀ : Γ((curve W).left, (chartOpen W 0).1)) (g₁ : Γ((curve W).left, (chartOpen W 1).1))
      (r : R), b = r • mixedSection W + restrictSections (curve W) inf_le_right g₁ -
        restrictSections (curve W) inf_le_left g₀ := by
  obtain ⟨a₁, a₂, r, h⟩ := exists_eq_add (overlapFunctions W b)
  refine ⟨(chartFunctions W 0).symm (-a₁), (chartFunctions W 1).symm a₂, r,
    (overlapFunctions W).injective ?_⟩
  rw [map_sub, map_add, map_smul, overlapFunctions_restrictSections W 0,
    overlapFunctions_restrictSections W 1, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    mixedSection, AlgEquiv.apply_symm_apply, h, map_neg]
  abel

variable {W} in
/-- No multiple of `x ^ 2 / y` is a difference of functions on the charts. -/
theorem eq_zero_of_smul_mixedSection {r : R} {g₀ : Γ((curve W).left, (chartOpen W 0).1)}
    {g₁ : Γ((curve W).left, (chartOpen W 1).1)}
    (h : r • mixedSection W = restrictSections (curve W) inf_le_right g₁ -
      restrictSections (curve W) inf_le_left g₀) : r = 0 := by
  have h := congrArg (overlapFunctions W) h
  rw [map_smul, map_sub, overlapFunctions_restrictSections W 0,
    overlapFunctions_restrictSections W 1, mixedSection, AlgEquiv.apply_symm_apply] at h
  refine eq_zero_of_eq_add (a₁ := -chartFunctions W 0 g₀) (a₂ := chartFunctions W 1 g₁) ?_
  rw [h, map_neg]
  abel

variable {W} in
/-- The ground ring is a subring of the functions on a chart. -/
theorem eq_zero_of_algebraMap {r : R}
    (h : algebraMap R Γ((curve W).left, (chartOpen W 0).1) r = 0) : r = 0 := by
  refine eq_zero_of_smul_mixedSection (W := W) (g₀ := 0) (g₁ := 0) ?_
  have h := congrArg (restrictSections (curve W)
    (inf_le_left : (chartOpen W 0).1 ⊓ (chartOpen W 1).1 ≤ (chartOpen W 0).1)) h
  rw [AlgHom.commutes, map_zero] at h
  rw [Algebra.smul_def, h, zero_mul, map_zero, map_zero, sub_zero]

/-- Restriction of one-forms from a chart to the overlap. -/
theorem restrictKaehler_formsMap (i : Fin 2)
    (h : (chartOpen W 0).1 ⊓ (chartOpen W 1).1 ≤ (chartOpen W i).1) (w : Ω[ChartRing W i.succ⁄R]) :
    restrictKaehler (curve W) h (formsMap (chartFunctions W i).symm.toAlgHom w) =
      formsMap (overlapFunctions W).symm.toAlgHom (formsMap (restrict W i) w) := by
  refine (formsMap_formsMap (restrictSections (curve W) h) _ w).trans
    (.trans ?_ (formsMap_formsMap _ _ w).symm)
  refine congrArg (fun f => formsMap f w) (AlgHom.ext fun a => (overlapFunctions W).injective ?_)
  refine (overlapFunctions_restrictSections W i h _).trans ?_
  refine (congrArg _ ((chartFunctions W i).apply_symm_apply a)).trans ?_
  exact ((overlapFunctions W).apply_symm_apply _).symm

/-- The first cohomology of the structure sheaf of a Weierstrass curve is free of rank one. -/
theorem nonempty_linearEquiv_cechCohomologyOne :
    Nonempty (R ≃ₗ[R] CechCohomologyOne (curve W)
      fun V : (curve W).left.affineOpens => V.1) :=
  ComplementaryLemmas.DeRham.nonempty_linearEquiv_cechCohomologyOne (sup_chartOpen W)
    (exists_eq_smul_mixedSection W) eq_zero_of_smul_mixedSection

section Elliptic

variable [W.IsElliptic]

/-- The differentials of functions on the common part of the charts are differences of one-forms on
the charts. -/
theorem exists_restrictKaehler_sub_eq
    (b : Γ((curve W).left, (chartOpen W 0).1 ⊓ (chartOpen W 1).1)) :
    ∃ (w₀ : Ω[Γ((curve W).left, (chartOpen W 0).1)⁄R])
      (w₁ : Ω[Γ((curve W).left, (chartOpen W 1).1)⁄R]),
      restrictKaehler (curve W) inf_le_right w₁ - restrictKaehler (curve W) inf_le_left w₀ =
        D R _ b := by
  obtain ⟨g₀, g₁, r, rfl⟩ := exists_eq_smul_mixedSection W b
  obtain ⟨w₀, w₁, h⟩ := exists_D_mixed_eq W
  have h := congrArg (formsMap (overlapFunctions W).symm.toAlgHom) h
  rw [formsMap_D, map_sub] at h
  have h' : D R _ (mixedSection W) =
      restrictKaehler (curve W) inf_le_right (formsMap (chartFunctions W 1).symm.toAlgHom w₁) -
        restrictKaehler (curve W) inf_le_left (formsMap (chartFunctions W 0).symm.toAlgHom w₀) :=
    h.trans (congrArg₂ _ (restrictKaehler_formsMap W 1 _ w₁).symm
      (restrictKaehler_formsMap W 0 _ w₀).symm)
  refine ⟨r • formsMap (chartFunctions W 0).symm.toAlgHom w₀ + D R _ g₀,
    r • formsMap (chartFunctions W 1).symm.toAlgHom w₁ + D R _ g₁, ?_⟩
  rw [map_add, map_add, map_smul, map_smul, restrictKaehler_D, restrictKaehler_D,
    Derivation.map_sub, Derivation.map_add, Derivation.map_smul, h', smul_sub]
  abel

/-- **The invariant one-form** of an elliptic curve is a frame on every affine open. -/
theorem exists_frame : ∃ w : globalOneForms (curve W),
    ∀ V, Function.Bijective fun a : Γ((curve W).left, V.1) => a • w.1 V := by
  have hb (i : Fin 2) : Function.Bijective fun a : Γ((curve W).left, (chartOpen W i).1) =>
      a • formsMap (chartFunctions W i).symm.toAlgHom (invariantForm W i.succ) :=
    bijective_smul_formsMap (RingHom.Etale.of_bijective (chartFunctions W i).symm.bijective)
      (bijective_smul_invariantForm W i.succ)
  have h : restrictKaehler (curve W) inf_le_left
      (formsMap (chartFunctions W 0).symm.toAlgHom (invariantForm W 1)) =
        restrictKaehler (curve W) inf_le_right
          (formsMap (chartFunctions W 1).symm.toAlgHom (invariantForm W 2)) :=
    (restrictKaehler_formsMap W 0 _ _).trans
      ((congrArg _ (formsMap_restrict W)).trans (restrictKaehler_formsMap W 1 _ _).symm)
  obtain ⟨w, -, -, hw⟩ := exists_globalOneForms (sup_chartOpen W) h (hb 0) (hb 1)
  exact ⟨w, hw⟩

/-- The one-forms on an elliptic curve are closed. -/
theorem exteriorDerivative_eq_zero (V : (curve W).left.affineOpens)
    (w : Ω[Γ((curve W).left, V.1)⁄R]) : exteriorDerivative R _ w = 0 := by
  obtain ⟨w₀, h⟩ := exists_frame W
  exact ComplementaryLemmas.DeRham.exteriorDerivative_eq_zero (h V).2 w

/-- The class of a global one-form on an elliptic curve determines the form. -/
theorem injective_formClass_curve :
    Function.Injective (formClass (exteriorDerivative_eq_zero W)) :=
  injective_formClass _ (sup_chartOpen W) exists_eq_algebraMap_of_restrictSections

/-- The first de Rham cohomology of an elliptic curve maps onto the first cohomology of its
structure sheaf. -/
theorem surjective_toCechCohomologyOne_curve : Function.Surjective
    (toCechCohomologyOne (curve W) fun V : (curve W).left.affineOpens => V.1) :=
  surjective_toCechCohomologyOne (exteriorDerivative_eq_zero W) (sup_chartOpen W)
    (exists_restrictKaehler_sub_eq W)

/-- The global one-forms of an elliptic curve are the multiples of one of them. -/
theorem nonempty_linearEquiv_globalOneForms : Nonempty (R ≃ₗ[R] globalOneForms (curve W)) := by
  obtain ⟨w, hw⟩ := exists_frame W
  exact ⟨.ofBijective (LinearMap.toSpanSingleton R _ w) (bijective_smul_globalOneForms
    (sup_chartOpen W) hw exists_eq_algebraMap_of_restrictSections fun _ => eq_zero_of_algebraMap)⟩

/-- **The first de Rham cohomology of an elliptic curve** is free of rank two. -/
theorem nonempty_linearEquiv_cohomologyOne :
    Nonempty ((CohomologyOne (curve W) fun V : (curve W).left.affineOpens => V.1) ≃ₗ[R] R × R) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_globalOneForms W
  obtain ⟨e'⟩ := nonempty_linearEquiv_cechCohomologyOne W
  have := Module.Projective.of_equiv e'
  obtain ⟨f⟩ := nonempty_linearEquiv_prod (exteriorDerivative_eq_zero W)
    (injective_formClass_curve W) (surjective_toCechCohomologyOne_curve W)
  exact ⟨f.trans (e.prodCongr e').symm⟩

end Elliptic

end ComplementaryLemmas.EllipticDeRham
