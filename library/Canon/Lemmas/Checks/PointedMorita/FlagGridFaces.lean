import Canon.Lemmas.Checks.PointedMorita.Cells

/-!
# Restriction of flag grids along maps of shapes

A map of shapes from `L` to `K` sends globular morphisms to `L` to globular morphisms to `K`.
With increasing maps of the line in every direction, it sends flag grids over `L` to flag grids
over `K`.

## Main definitions

* `FactorizationHomology.Globular.map`: the functor of globular morphisms.
* `FactorizationHomology.FlagGrid.map`: the functor of flag grids.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L K : Fin n → SimplexCategory}

/-- The composites of globular morphisms to `L` with a map from `L` to `K`. -/
def globularPost (φ : L ⟶ K) : globularMaps.{u} L ⟶ globularMaps.{u} K where
  app J := ↾Quotient.map (· ≫ (DeltaN.lift.{u} n).map φ) fun f g h => h.imp (congrArg (· ≫ _))
    fun ⟨d, h, v, hv⟩ => ⟨d, fun i hi => congrArg (· ≫ φ i) (h i hi), _,
      (congrArg (· ≫ φ d) hv).trans (SimplexCategory.const_comp _ _ _)⟩
  naturality J J' f := by
    ext x
    induction x using Quotient.ind with | _ g =>
    exact congrArg (Quotient.mk _) (Category.assoc _ _ _)

/-- The functor of globular morphisms that is given by a map from `L` to `K`. -/
def Globular.map (φ : L ⟶ K) : Globular.{u} L ⥤ Globular.{u} K :=
  CategoryOfElements.map (globularPost φ)

/-- Passing to globular morphisms is compatible with maps of shapes. -/
theorem overFunctor_map_comp_toGlobular (φ : L ⟶ K) :
    (NDelta.overFunctor.{u} n).map φ ≫ nerveMap (toGlobular.{u} K) =
      nerveMap (toGlobular.{u} L) ≫ nerveMap (Globular.map φ) :=
  rfl

variable {a' b' : ∀ d, Fin ((L d).len + 1) → ℝ} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- Increasing maps of the line in every direction, together with a map from `L` to `K`, send flag
grids over `L` to flag grids over `K`. -/
def FlagGrid.map (φ : L ⟶ K) {e : Fin n → ℝ → ℝ} (he : ∀ d, StrictMono (e d))
    (h : ∀ d j t, a' d j < t → t < b' d j →
      a d ((φ d).toOrderHom j) < e d t ∧ e d t < b d ((φ d).toOrderHom j)) :
    FlagGrid.{u} L a' b' ⥤ FlagGrid.{u} K a b where
  obj g :=
    { base := (Globular.map φ).obj g.base
      lo := fun d l => e d (g.lo d l)
      hi := fun d l => e d (g.hi d l)
      lo_lt_hi := fun d l => he d (g.lo_lt_hi d l)
      hi_lt_lo := fun d l l' hl => he d (g.hi_lt_lo d l l' hl)
      fits := by
        obtain ⟨f, hf, hfit⟩ := g.fits
        refine ⟨f ≫ (DeltaN.lift.{u} n).map φ, congrArg (ConcreteCategory.hom
          ((globularPost φ).app g.base.1)) hf, fun d hd l => ?_⟩
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hfit d (fun i hi ⟨v, hv⟩ => hd i hi ⟨_,
          (congrArg (· ≫ φ i) hv).trans (SimplexCategory.const_comp _ _ _)⟩) l
        exact ⟨(h d _ _ h₁ h₂).1, (h d _ _ h₁ h₂).2, (h d _ _ h₃ h₄).1, (h d _ _ h₃ h₄).2⟩ }
  map f := ⟨(Globular.map φ).map f.1, fun d l l' hl =>
    ⟨(he d).monotone (f.2 d l l' hl).1, (he d).monotone (f.2 d l l' hl).2⟩⟩
  map_id g := Subtype.ext ((Globular.map φ).map_id g.base)
  map_comp f f' := Subtype.ext ((Globular.map φ).map_comp f.1 f'.1)

end FactorizationHomology
