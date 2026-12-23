import Canon.Lemmas.ClassicalLanglands.Curve.DifferentialsComparison
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleOperations
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf

/-!
# Frames of the sheaves of differential forms

Let `X` be a scheme over a ring and `W` an affine open with coordinates `x₁, …, xₙ`. Then
`dx₁, …, dxₙ` is a basis of the sections of the sheaf of differentials over every open subset of
`W`, and `dx₁ ∧ … ∧ dxₙ` one of the sections of its `n`-th exterior power.

## Main results

* `ClassicalLanglands.isFrame_relativeDifferentialsSheaf`,
  `ClassicalLanglands.isFrame_relativeDifferentialForms`,
  `ClassicalLanglands.isFrame_topDifferentialForm`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

open CurveBridge Scheme.Modules

/-- The image of a frame under an isomorphism is a frame. -/
theorem CurveBridge.IsFrame.map {X : Scheme.{u}} {M N : X.Modules} {ι : Type*} [Fintype ι]
    {U : X.Opens} {e : ι → Γ(M, U)} (he : IsFrame M e) (φ : M ≅ N) :
    IsFrame N fun i => φ.hom.app U (e i) := fun V h => by
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp
    ((ConcreteCategory.bijective_of_isIso (φ.hom.app V)).comp (he V h))
  exact (map_sum (φ.hom.app V).hom _ _).trans (Finset.sum_congr rfl fun i _ =>
    (Hom.app_smul φ.hom (a i) _).trans (congrArg (a i • ·)
      (ConcreteCategory.congr_hom (φ.hom.mapPresheaf.naturality (homOfLE h).op) (e i))))

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The presheaf of the modules of differentials of the sections over the base ring. -/
abbrev kaehlerPresheaf : Presheaves X.left :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials' X.hom.constToPresheaf

variable {X} {W : X.left.Opens} (hW : IsAffineOpen W) {ι : Type} [Fintype ι]
  (c : CoordinateSystem k Γ(X.left, W) ι)

/-- The differential of a section in the presheaf of differentials. -/
def kaehlerSection {U : X.left.Opens} (a : Γ(X.left, U)) : (kaehlerPresheaf X).obj (op U) :=
  KaehlerDifferential.D k Γ(X.left, U) a

include hW in
/-- On basic open subsets the differentials of the coordinates are a basis. -/
theorem exists_bijective_combination_kaehlerSection {V : X.left.Opens} (h : V ≤ W) {x : X.left}
    (hx : x ∈ V) : ∃ (V' : X.left.Opens) (hV : V' ≤ V), x ∈ V' ∧ Function.Bijective
      (combination (kaehlerPresheaf X) (fun i => kaehlerSection (c.coord i)) (hV.trans h)) := by
  obtain ⟨g, hgV, hxg⟩ := hW.exists_basicOpen_le ⟨x, hx⟩ (h hx)
  refine ⟨X.left.basicOpen g, hgV, hxg, ?_⟩
  let _ := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hW.isLocalization_basicOpen g
  let b := (c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)).basis
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp b.equivFun.symm.bijective
  refine (b.equivFun_symm_apply a).trans (Finset.sum_congr rfl fun i _ => congrArg (a i • ·) ?_)
  exact (CoordinateSystem.basis_apply _ i).trans
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d
      X.hom.constToPresheaf (homOfLE (X.left.basicOpen_le g)).op (c.coord i)).symm

include hW in
/-- **The differentials of coordinates are a frame of the sheaf of differentials.** -/
theorem isFrame_relativeDifferentialsSheaf :
    IsFrame X.hom.relativeDifferentialsSheaf fun i =>
      X.hom.relativeDifferentialsSheafDerivation.d (X := op W) (c.coord i) := by
  refine (congrArg (IsFrame _) (funext fun i => ?_)).mp
    ((isFrame_toSheafify_of_exists_nhds (P := kaehlerPresheaf X)
      (e := fun i => kaehlerSection (c.coord i)) fun V h _ hx =>
        exists_bijective_combination_kaehlerSection hW c h hx).map
          (Scheme.DifferentialsComparison.relativeDifferentialsIso X.hom))
  exact Scheme.DifferentialsComparison.relativeDifferentialsIso_hom_d X.hom (op W) (c.coord i)

include hW in
/-- **The exterior products of the differentials of coordinates are a frame of the sheaf of
forms.** -/
theorem isFrame_relativeDifferentialForms {n : ℕ} (c : CoordinateSystem k Γ(X.left, W) (Fin n))
    (j : ℕ) : IsFrame (X.hom.relativeDifferentialForms j) fun s : Set.powersetCard (Fin n) j =>
      wedge (M := X.hom.relativeDifferentialsSheaf) (exteriorPower.ιMulti_family Γ(X.left, W) j
        (fun i => X.hom.relativeDifferentialsSheafDerivation.d (X := op W) (c.coord i)) s) :=
  (isFrame_relativeDifferentialsSheaf hW c).exteriorPower j

include hW in
/-- **The exterior product of the differentials of `n` coordinates is a frame of the sheaf of forms
of degree `n`.** -/
theorem isFrame_topDifferentialForm {n : ℕ} (c : CoordinateSystem k Γ(X.left, W) (Fin n)) :
    IsFrame (X.hom.relativeDifferentialForms n) fun _ : Fin 1 =>
      wedge (M := X.hom.relativeDifferentialsSheaf) (exteriorPower.ιMulti Γ(X.left, W) n fun i =>
        X.hom.relativeDifferentialsSheafDerivation.d (X := op W) (c.coord i)) :=
  (isFrame_relativeDifferentialsSheaf hW c).det

end ClassicalLanglands
