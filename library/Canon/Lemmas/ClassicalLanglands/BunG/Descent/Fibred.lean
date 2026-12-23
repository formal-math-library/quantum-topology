/-
Bundles form a category fibred in groupoids.
-/
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.ClassicalLanglands.Bun

/-!
# Bundles form a category fibred in groupoids

Inverse images of torsors lift maps of test schemes, and every map of families is cartesian
because its square of total spaces is.

## Main results

* `ClassicalLanglands.Bun.isFiberedInGroupoids`.
* `ClassicalLanglands.Bun.hom_ext_of_map`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G]

/-- A map of families into the source of `f` is determined by its map of test schemes and its
composite with `f`. -/
theorem hom_ext_of_map {a b c : Bun C G} (f : b ⟶ c) {m n : a ⟶ b} (hb : m.base = n.base)
    (h : m.map.hom ≫ f.map.hom = n.map.hom ≫ f.map.hom) : m = n :=
  Hom.ext' hb (f.map.isPullback.hom_ext h
    (by rw [m.map.isPullback.w, n.map.isPullback.w, hb]))

/-- Families of torsors form a category fibred in groupoids over test schemes. -/
instance isFiberedInGroupoids : (toBase : Bun C G ⥤ Over B).IsFiberedInGroupoids where
  exists_lift {a R} f :=
    let φ : (⟨R, a.torsor.pullback (C ◁ f)⟩ : Bun C G) ⟶ a :=
      { base := f, map := .ofPullback _ _ }
    ⟨_, φ, IsHomLift.map toBase φ⟩
  isStronglyCartesian {a b} φ :=
    { toIsHomLift := IsHomLift.map toBase φ
      universal_property' := by
        intro a' (g : a'.base ⟶ a.base) f' hf'
        have hf : f'.base = g ≫ φ.base := ((@IsHomLift.fac _ _ _ _ toBase _ _ _ _ _ f' hf').trans
          ((Category.id_comp _).trans (Category.comp_id _))).symm
        have w : (C ◁ g) ≫ (C ◁ φ.base) = C ◁ f'.base := by
          rw [hf, MonoidalCategory.whiskerLeft_comp]
        refine ⟨{ base := g, map := φ.map.lift f'.map _ w }, ⟨IsHomLift.map toBase
          ({ base := g, map := φ.map.lift f'.map _ w } : a' ⟶ a),
          Hom.ext' hf.symm (SchemeTorsor.MapOver.lift_hom_fst φ.map f'.map _ w)⟩, ?_⟩
        rintro χ ⟨hχ, hc⟩
        have hb : χ.base = g := ((@IsHomLift.fac _ _ _ _ toBase _ _ _ _ _ χ hχ).trans
          ((Category.id_comp _).trans (Category.comp_id _))).symm
        exact hom_ext_of_map φ hb ((congrArg (fun m ↦ m.map.hom) hc).trans
          (SchemeTorsor.MapOver.lift_hom_fst φ.map f'.map _ w).symm) }

end ClassicalLanglands.Bun
