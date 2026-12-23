import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Affine charts of a scheme over an affine base

An affine open `V` of a scheme `Y` over `Spec k` gives an open immersion `Spec Γ(Y, V) ⟶ Y` over
`k`, and a point of `Y` with values in a `k`-algebra whose image lies in `V` factors through it.

## Main results

* `AlgebraicGeometry.affineChart`: the chart.
* `AlgebraicGeometry.exists_affineChart_factor`: factorisation of points.
-/

noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] (Y : Over (Spec (CommRingCat.of k)))

/-- The structure of a `k`-algebra on the functions on an open of a scheme over `k`. -/
@[implicit_reducible]
def chartAlgebra (V : Y.left.Opens) : Algebra k Γ(Y.left, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    Y.hom.appLE ⊤ V (le_top.trans_eq Y.hom.preimage_top.symm)).hom.toAlgebra

variable {Y} {V : Y.left.Opens} (hV : IsAffineOpen V)

/-- The functions on an open, as a `k`-algebra. -/
abbrev chartRing (Y : Over (Spec (CommRingCat.of k))) (V : Y.left.Opens) : CommAlgCat.{u} k :=
  letI := chartAlgebra Y V
  CommAlgCat.of k Γ(Y.left, V)

/-- The chart of an affine open is a morphism over the base. -/
theorem fromSpec_comp_hom : hV.fromSpec ≫ Y.hom = Spec.map
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Y.hom.appLE ⊤ V (le_top.trans_eq Y.hom.preimage_top.symm)) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec Y.hom (isAffineOpen_top _) hV
    (le_top.trans_eq Y.hom.preimage_top.symm), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

/-- The chart of an affine open. -/
def affineChart : (algSpec (CommRingCat.of k)).obj (op (chartRing Y V)) ⟶ Y :=
  Over.homMk hV.fromSpec (fromSpec_comp_hom hV)

/-- The chart is the inclusion of the affine open. -/
@[simp]
theorem affineChart_left : (affineChart hV).left = hV.fromSpec :=
  rfl

instance isOpenImmersion_affineChart : IsOpenImmersion (affineChart hV).left :=
  inferInstanceAs (IsOpenImmersion hV.fromSpec)

/-- A point with values in an algebra whose image lies in an affine open factors through its
chart. -/
theorem exists_affineChart_factor {A : CommAlgCat.{u} k}
    (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ Y) (hp : ∀ x, p.left x ∈ V) :
    ∃ φ : chartRing Y V ⟶ A, (algSpec (CommRingCat.of k)).map φ.op ≫ affineChart hV = p := by
  have hrange : Set.range p.left ⊆ Set.range (affineChart hV).left := by
    rintro _ ⟨x, rfl⟩
    exact hV.range_fromSpec.ge (hp x)
  let l : (algSpec (CommRingCat.of k)).obj (op A) ⟶
      (algSpec (CommRingCat.of k)).obj (op (chartRing Y V)) :=
    Over.homMk (IsOpenImmersion.lift (affineChart hV).left p.left hrange) (by
      rw [← Over.w (affineChart hV), IsOpenImmersion.lift_fac_assoc, Over.w p])
  obtain ⟨φ, hφ⟩ := (algSpec.fullyFaithful.map_bijective _ _).2 l
  refine ⟨φ.unop, ?_⟩
  rw [Quiver.Hom.op_unop, hφ]
  exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hrange)

end AlgebraicGeometry

end
