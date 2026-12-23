import Canon.ClassicalLanglands.AlgebraicStack
import Mathlib.CategoryTheory.SingleObj

/-!
# The product of a category with a group

The projection `Y × BG ⥤ Y`, for a group `G`, is fibred in groupoids: every map of the product is
cartesian, and every object has pullbacks along the maps of `Y`.

## Main results

* `ComplementaryLemmas.Gerbe.isStronglyCartesian_fst`: every map of `Y × BG` is cartesian
* `ComplementaryLemmas.Gerbe.isFiberedInGroupoids_fst`: `Y × BG ⥤ Y` is fibred in groupoids
-/

namespace ComplementaryLemmas.Gerbe

open CategoryTheory

variable {Y : Type*} [Category Y] {G : Type*} [Group G]

/-- Every map of `Y × BG` is cartesian over `Y`. -/
theorem isStronglyCartesian_fst {a b : Y × SingleObj G} (φ : a ⟶ b) :
    (CategoryTheory.Prod.fst Y (SingleObj G)).IsStronglyCartesian
      ((CategoryTheory.Prod.fst Y (SingleObj G)).map φ) φ where
  universal_property' {c} g ψ hψ := by
    have h : g ≫ φ.1 = ψ.1 :=
      IsHomLift.eq_of_isHomLift (p := CategoryTheory.Prod.fst Y (SingleObj G))
        (g ≫ (CategoryTheory.Prod.fst Y (SingleObj G)).map φ) ψ
    let k : c ⟶ a := ((g : c.1 ⟶ a.1), ((φ.2 : G)⁻¹ * (ψ.2 : G) : G))
    refine ⟨k, ⟨inferInstanceAs ((CategoryTheory.Prod.fst Y (SingleObj G)).IsHomLift
      ((CategoryTheory.Prod.fst Y (SingleObj G)).map k) k), Prod.ext h ?_⟩, ?_⟩
    · exact mul_inv_cancel_left (φ.2 : G) (ψ.2 : G)
    · rintro χ ⟨hχ, hc⟩
      have h' : g = χ.1 :=
        IsHomLift.eq_of_isHomLift (p := CategoryTheory.Prod.fst Y (SingleObj G)) g χ
      refine Prod.ext h'.symm ?_
      have h2 : (φ.2 : G) * (χ.2 : G) = (ψ.2 : G) := congrArg Prod.snd hc
      exact eq_inv_mul_of_mul_eq h2

variable (Y G) in
/-- The projection `Y × BG ⥤ Y` is fibred in groupoids. -/
theorem isFiberedInGroupoids_fst :
    (CategoryTheory.Prod.fst Y (SingleObj G)).IsFiberedInGroupoids where
  exists_lift {a R} f :=
    let φ : (R, a.2) ⟶ a := ((f : R ⟶ a.1), 𝟙 a.2)
    ⟨(R, a.2), φ, inferInstanceAs ((CategoryTheory.Prod.fst Y (SingleObj G)).IsHomLift
      ((CategoryTheory.Prod.fst Y (SingleObj G)).map φ) φ)⟩
  isStronglyCartesian φ := isStronglyCartesian_fst φ

end ComplementaryLemmas.Gerbe
