import Canon.CobordismGeneral.Generation.Proofs.Legs.LineData
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightTilt

/-!
# Standard line data as straight data

Line data whose rows, form and labels are those of their framings, with a straight fold, are
straight data: the families are the same, the last vector is orthogonal to the others, and data
which agree on faces give natural straight data.

## Main definitions

* `CobordismGeneral.Generation.LineData.straightData`: the straight data.

## Main results

* `CobordismGeneral.Generation.IsLineData.family_straightData`: the families are equal.
* `CobordismGeneral.Generation.IsLineData.orth_last`: the last vector is orthogonal to the others.
* `CobordismGeneral.Generation.LineData.isNatural_straightData`: naturality.
-/

open CategoryTheory Simplicial Opposite Set Matrix Function Canon Canon.Bordism HigherCat
open CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- The labels of standard data move continuously. -/
theorem continuous_frameLabel {i n : ℕ} {B : C(P, FramingSpace i n)} :
    Continuous fun s ↦ frameLabel (B s) :=
  continuous_pi fun a ↦ by
    simp only [frameLabel]
    split_ifs with ha
    · exact (continuous_apply _).comp (continuous_subtype_val.comp B.continuous)
    · exact continuous_const

/-- The straight data of line data with straight intervals and fold. -/
def LineData.straightData (X : LineData P k m p)
    (hs : IsStraightBirth ((p : ℕ) + 1) X.grid X.profile X.left X.right) :
    StraightData P k m ((p : ℕ) + 1) where
  grid := X.grid
  profile := X.profile
  left := X.left
  right := X.right
  framing := X.framing
  colour := X.colour
  one_le := Nat.le_add_left 1 p
  le_top := p.isLt
  straight := hs

namespace IsLineData

variable {X : LineData P k m p} (h : IsLineData X)
include h

/-- The last vector of standard line data is orthogonal to the others. -/
theorem orth_last (hrows : X.rows = timedRows X.framing)
    (hform : X.form = modelForm X.framing (p : ℕ))
    (hlabel : ∀ s, X.label s = frameLabel (X.framing s)) (s : P) (b : Fin (p : ℕ)) :
    (X.framing s).1 b.castSucc ⬝ᵥ (X.framing s).1 (Fin.last (p : ℕ)) = 0 := by
  have hshape := h.line.shape s
  rw [hrows, hform, hlabel] at hshape
  exact hshape.orth_last b

/-- **The families are equal.** -/
theorem family_straightData [T2Space P] (hrows : X.rows = timedRows X.framing)
    (hform : X.form = modelForm X.framing (p : ℕ))
    (hlabel : ∀ s, X.label s = frameLabel (X.framing s))
    (hs : IsStraightBirth ((p : ℕ) + 1) X.grid X.profile X.left X.right) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    (X.straightData hs).family g = h.family g :=
  IsProfileModel.family_congr _ _ g _ _ g rfl rfl (fun u s ↦ by rw [hrows, hform]; rfl)
    fun _ s _ ↦ ⟨rfl, hlabel (g s)⟩

end IsLineData

/-- **Line data which agree on faces give natural straight data.** -/
theorem LineData.isNatural_straightData {K : SSet.{0}}
    {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      LineData (Canon.TopologicalSimplex L.unop.len) k m p}
    (hs : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      IsStraightBirth ((p : ℕ) + 1) (X x).grid (X x).profile (X x).left (X x).right)
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      X (K.map f x) = (X x).comap (Canon.TopologicalSimplex.map f.unop)) :
    StraightData.IsNatural fun _ x ↦ (X x).straightData (hs x) where
  colour _ _ f x := (congrArg LineData.colour (hface f x) :)
  grid _ _ f x := (congrArg LineData.grid (hface f x) :)
  profile _ _ f x Y s := (congrArg (fun A ↦ A.profile (Y, s)) (hface f x) :)
  left _ _ f x s := (congrArg (fun A ↦ A.left s) (hface f x) :)
  right _ _ f x s := (congrArg (fun A ↦ A.right s) (hface f x) :)
  framing _ _ f x s := (congrArg (fun A ↦ A.framing s) (hface f x) :)

end CobordismGeneral.Generation
