/-
Families of maps as maps into slices of a coherent nerve.
-/
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentCopower

/-!
# Families of maps as maps into slices of a coherent nerve

For objects `X` and `T` of a simplicial category with Kan mapping objects the simplices of maps
from `X` to `T` form a family of edges of the coherent nerve, hence a map to the slice under `X`.
It is a weak equivalence onto the fibre over `T`, and composition with a map `Z ⟶ X` is carried
by a map of slices over the coherent nerve.

## Main definitions and results

* `CoherentNerve.familyInSlice`, `CoherentNerve.familyInFibre`: the family.
* `CoherentNerve.isWeakEquivalence_familyInFibre`
* `CoherentNerve.exists_precompFamily`: composition with a vertex of maps.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet Limits
  InfinityCat InfinityCat.KanExtensions
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (X T : C)

/-- The cylinder of the simplices of maps from `X` to `T`. -/
def homCylinder : liftedHom X T ⊗ Δ[1] ⟶ SimplicialNerve C :=
  BottomAction.nerveMap (fst (liftedHom X T) Δ[1])
    (isConstantAtZero_const T (snd (liftedHom X T) Δ[1]))

/-- The cylinder starts at the vertex of `X`. -/
theorem ι₀_homCylinder : ι₀ ≫ homCylinder X T = SSet.const (vertexOf X) := by
  ext d f
  exact BottomAction.nerveMap_app_of_zero (fst (liftedHom X T) Δ[1])
    (isConstantAtZero_const T (snd (liftedHom X T) Δ[1])) _ fun _ => rfl

/-- The cylinder ends at the vertex of `T`. -/
theorem ι₁_homCylinder : ι₁ ≫ homCylinder X T = SSet.const (vertexOf T) := by
  ext d f
  exact BottomAction.nerveMap_app_of_one (fst (liftedHom X T) Δ[1])
    (isConstantAtZero_const T (snd (liftedHom X T) Δ[1])) _ fun _ => rfl

/-- The simplices of maps from `X` to `T`, as simplices of the slice under `X`. -/
def familyInSlice : liftedHom X T ⟶ altSlice (SSet.const (vertexOf X) :
    (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) :=
  altSlice.lift (snd (Δ[0] : SSet.{max u v}) (liftedHom X T) ▷ Δ[1] ≫ homCylinder X T)
    (SSet.const (vertexOf T))
    (by rw [ι₀_comp_assoc, ι₀_homCylinder, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, ι₁_homCylinder])

/-- They lie over the vertex of `T`. -/
theorem familyInSlice_forget :
    familyInSlice X T ≫ altSlice.forget _ = SSet.const (vertexOf T) :=
  altSlice.lift_forget' _ _ _ _

/-- The simplices of maps from `X` to `T`, in the fibre of the slice over `T`. -/
def familyInFibre : liftedHom X T ⟶
    pullback (altSlice.forget (SSet.const (vertexOf X) :
        (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))
      (SSet.const (vertexOf T) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) :=
  pullback.lift (familyInSlice X T) (stdSimplex.isTerminalObj₀.from _)
    (by rw [familyInSlice_forget, comp_const])

variable [∀ A B : C, KanComplex (sHom A B)]

/-- The simplices of maps are the fibre of the slice, up to weak equivalence. -/
theorem isWeakEquivalence_familyInFibre :
    HigherCat.IsWeakEquivalence (familyInFibre X T) := by
  obtain ⟨a, k, ν, h₀, h₁, hν, rfl, hk, hkw⟩ := exists_sliceUnit (P := X) T
  suffices e : k = familyInFibre X T by rwa [← e]
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hk, familyInFibre, pullback.lift_fst, familyInSlice]
  congr 1
  rw [MapSpace.family_comp, hν]
  rfl

variable {X}

/-- Composition with a vertex of maps is carried by a map of slices over the coherent nerve. -/
theorem exists_precompFamily {Z : C} (g : (liftedHom Z X) _⦋0⦌) :
    ∃ Φ : altSlice (SSet.const (vertexOf X) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶
        altSlice (SSet.const (vertexOf Z) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C),
      Φ ≫ altSlice.forget _ = altSlice.forget _ ∧ ∀ T : C,
        familyInSlice X T ≫ Φ =
          (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (liftedHom X T)) ≫
            familyComp (SSet.const g : (Δ[0] : SSet.{max u v}) ⟶ liftedHom Z X) T) ≫
            familyInSlice Z T := by
  obtain ⟨Φ, hΦ, hl⟩ := exists_precompBottom
    (SSet.const g : (Δ[0] : SSet.{max u v}) ⟶ liftedHom Z X)
  refine ⟨Φ, hΦ, fun T => ?_⟩
  obtain ⟨νX, hX, -⟩ := exists_mappingUnit X T
  obtain ⟨νZ, hZ, -⟩ := exists_mappingUnit Z T
  let el : (Δ[0] : SSet.{max u v}) ⟶ liftedHom Z X := SSet.const g
  let pre : liftedHom X T ⟶ liftedHom Z T :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (liftedHom X T)) ≫ familyComp el T
  have hpre : snd (Δ[0] : SSet.{max u v}) (liftedHom X T) ≫ pre = familyComp el T := by
    have : snd (Δ[0] : SSet.{max u v}) (liftedHom X T) ≫
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (liftedHom X T)) = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [reassoc_of% this]
  have hG : (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{max u v}) ▷ liftedHom X T) ▷ Δ[1] ≫
      snd _ _ ▷ Δ[1] ≫ homCylinder X T =
        MapSpace.family (snd (Δ[0] : SSet.{max u v}) (liftedHom X T) ≫ νX) := by
    rw [MapSpace.family_comp, hX, ← comp_whiskerRight_assoc,
      CartesianMonoidalCategory.whiskerRight_snd]
    rfl
  obtain ⟨k₀, k₁, h⟩ := hl _ _ _ _ _ (by rw [hG]; exact MapSpace.ι₀_family _)
  refine h.trans ?_
  change _ = pre ≫ familyInSlice Z T
  rw [familyInSlice, altSlice.comp_lift]
  simp only [comp_const]
  congr 1
  refine (BottomAction.nerveMap_congr _ _ _ rfl hG rfl).trans
    ((family_familyComp el T hX hZ).trans ?_)
  rw [MapSpace.family_comp, hZ, ← comp_whiskerRight_assoc,
    CartesianMonoidalCategory.whiskerLeft_snd, hpre]
  rfl

end CoherentNerve

end
