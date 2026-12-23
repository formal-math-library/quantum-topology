import Canon.CobordismGeneral.Rotation.Proofs.SignPairs

/-!
# The sign of a kink

A kink is an arc that folds back twice.  Cut in the middle it is a pair of composable 1-morphisms,
each of them a union of two, and between them lie three bands.  When each half can be moved to a
half of a circle, the bands of the middle moving to two bands of the circle with the two outer ones
exchanged against the middle one, and the circle is null, the signs of all straight pieces cancel
and what is left is the sign of the exchange of two odd objects.

## Main definitions

* `CobordismGeneral.Rotation.KinkCells A s t d₀ d₁ d₂`: the cells of such a kink.

## Main results

* `CobordismGeneral.Rotation.SignReading.kink_sign`: what is left of the kink.
* `CobordismGeneral.Rotation.SignReading.cellSign_boundary`: the side of a square whose other
  sides are empty.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.GammaHom (exchange joinLeft joinRight keepLeft keepRight)

namespace CobordismGeneral.Rotation

variable {Q : Type} [Category.{0} Q] {L₂ L₁ L₀ : Q}

/-- The cells of a kink over the arrows `s`, `t` from 1-morphisms to objects and `d₀`, `d₁`, `d₂`
from composable pairs to 1-morphisms, with the families that move its two halves to a circle. -/
structure KinkCells (A : SegalGamma ⥤ Q ⥤ SSet.{0}) (s t : L₁ ⟶ L₀) (d₀ d₁ d₂ : L₂ ⟶ L₁) where
  /-- The kink. -/
  cell : ((A.obj (1 : ℕ)).obj L₂) _⦋0⦌
  /-- The lower half, as the lowest strand and a fold open upwards. -/
  lower : ((A.obj (2 : ℕ)).obj L₁) _⦋0⦌
  /-- The upper half, as a fold open downwards and the highest strand. -/
  upper : ((A.obj (2 : ℕ)).obj L₁) _⦋0⦌
  /-- The lower end of the kink. -/
  bottom : ((A.obj (1 : ℕ)).obj L₀) _⦋0⦌
  /-- The upper end of the kink. -/
  top : ((A.obj (1 : ℕ)).obj L₀) _⦋0⦌
  /-- The three bands in the middle. -/
  bands : ((A.obj (3 : ℕ)).obj L₀) _⦋0⦌
  /-- The motion of the lower fold. -/
  lowerMove : ((A.obj (1 : ℕ)).obj L₁) _⦋1⦌
  /-- The motion of the upper fold. -/
  upperMove : ((A.obj (1 : ℕ)).obj L₁) _⦋1⦌
  /-- The motion of the two bands of the lower fold. -/
  lowerBands : ((A.obj (2 : ℕ)).obj L₀) _⦋1⦌
  /-- The motion of the two bands of the upper fold. -/
  upperBands : ((A.obj (2 : ℕ)).obj L₀) _⦋1⦌
  /-- The empty object at the lower end. -/
  emptyBottom : ((A.obj (0 : ℕ)).obj L₀) _⦋0⦌
  /-- The empty object at the upper end. -/
  emptyTop : ((A.obj (0 : ℕ)).obj L₀) _⦋0⦌
  map_cell_lower : ((A.obj (1 : ℕ)).map d₂).app _ cell =
    ((A.map SegalGamma.fold).app L₁).app _ lower
  map_cell_upper : ((A.obj (1 : ℕ)).map d₀).app _ cell =
    ((A.map SegalGamma.fold).app L₁).app _ upper
  source_lower : ((A.obj (2 : ℕ)).map s).app _ lower = ((A.map firstColour).app L₀).app _ bottom
  target_lower : ((A.obj (2 : ℕ)).map t).app _ lower = ((A.map joinRight).app L₀).app _ bands
  source_upper : ((A.obj (2 : ℕ)).map s).app _ upper = ((A.map joinLeft).app L₀).app _ bands
  target_upper : ((A.obj (2 : ℕ)).map t).app _ upper = ((A.map secondColour).app L₀).app _ top
  forget_bottom : ((A.map forgetColour).app L₀).app _ bottom = emptyBottom
  forget_top : ((A.map forgetColour).app L₀).app _ top = emptyTop
  lowerMove_start : ((A.obj (1 : ℕ)).obj L₁).δ 1 lowerMove =
    ((A.map (SegalGamma.segalMorphism 2 1)).app L₁).app _ lower
  upperMove_start : ((A.obj (1 : ℕ)).obj L₁).δ 1 upperMove =
    ((A.map (SegalGamma.segalMorphism 2 0)).app L₁).app _ upper
  source_lowerMove : ((A.obj (1 : ℕ)).map s).app _ lowerMove =
    ((A.map SegalGamma.fromZero).app L₀).app _ (((A.obj (0 : ℕ)).obj L₀).σ 0 emptyBottom)
  target_lowerMove : ((A.obj (1 : ℕ)).map t).app _ lowerMove =
    ((A.map SegalGamma.fold).app L₀).app _ lowerBands
  source_upperMove : ((A.obj (1 : ℕ)).map s).app _ upperMove =
    ((A.map SegalGamma.fold).app L₀).app _ upperBands
  target_upperMove : ((A.obj (1 : ℕ)).map t).app _ upperMove =
    ((A.map SegalGamma.fromZero).app L₀).app _ (((A.obj (0 : ℕ)).obj L₀).σ 0 emptyTop)
  lowerBands_start : ((A.obj (2 : ℕ)).obj L₀).δ 1 lowerBands =
    ((A.map keepRight).app L₀).app _ bands
  upperBands_start : ((A.obj (2 : ℕ)).obj L₀).δ 1 upperBands =
    ((A.map keepLeft).app L₀).app _ bands
  middle_band : ((A.map (SegalGamma.segalMorphism 2 0)).app L₀).app _ lowerBands =
    ((A.map (SegalGamma.segalMorphism 2 1)).app L₀).app _ upperBands
  bands_end : ((A.obj (2 : ℕ)).obj L₀).δ 0 lowerBands =
    ((A.map exchange).app L₀).app _ (((A.obj (2 : ℕ)).obj L₀).δ 0 upperBands)

namespace SignReading

variable {A : SegalGamma ⥤ Q ⥤ SSet.{0}} (R : SignReading A) {s t : L₁ ⟶ L₀}
  {d₀ d₁ d₂ : L₂ ⟶ L₁}

/-- The band common to both folds at the end of the moves has the parity of the other band. -/
theorem parity_middle (C : KinkCells A s t d₀ d₁ d₂) :
    R.parity (((A.map (SegalGamma.segalMorphism 2 1)).app L₀).app _
        (((A.obj (2 : ℕ)).obj L₀).δ 0 C.upperBands)) 0 =
      R.parity (((A.map (SegalGamma.segalMorphism 2 0)).app L₀).app _
        (((A.obj (2 : ℕ)).obj L₀).δ 0 C.upperBands)) 0 := by
  have h := R.parity_fold (((A.obj (2 : ℕ)).obj L₀).δ 0 C.upperBands)
  rw [SSet.δ_naturality_apply, ← C.source_upperMove, ← SSet.δ_naturality_apply,
    parity_source_eq_target R s t, SSet.δ_naturality_apply, C.target_upperMove,
    ← SSet.δ_naturality_apply, R.parity_fromZero] at h
  grind

/-- **The sign of a kink.**  When the kink and its straight pieces have the signs of numbers at
their ends and the two halves of the circle add up to the empty one, the numbers at the two outer
bands of the circle differ by the parity of these bands. -/
theorem kink_sign (h₀ : d₂ ≫ s = d₁ ≫ s) (h₁ : d₂ ≫ t = d₀ ≫ s) (h₂ : d₀ ≫ t = d₁ ≫ t)
    (C : KinkCells A s t d₀ d₁ d₂) (a b w₁ w₃ w₁' w₃' : ZMod 2)
    (hlong : R.cellSign s t (((A.obj (1 : ℕ)).map d₁).app _ C.cell) 0 = a + b)
    (hlow : R.cellSign s t
      (((A.map (SegalGamma.segalMorphism 2 0)).app L₁).app _ C.lower) 0 = a + w₁)
    (hhigh : R.cellSign s t
      (((A.map (SegalGamma.segalMorphism 2 1)).app L₁).app _ C.upper) 0 = w₃ + b)
    (hband₃ : R.val (((A.map (SegalGamma.segalMorphism 2 1)).app L₀).app _ C.lowerBands) 0 =
      w₃ + w₃')
    (hband₁ : R.val (((A.map (SegalGamma.segalMorphism 2 0)).app L₀).app _ C.upperBands) 0 =
      w₁ + w₁')
    (hcircle : R.cellSign s t (((A.obj (1 : ℕ)).obj L₁).δ 0 C.lowerMove) 0 +
        R.cellSign s t (((A.obj (1 : ℕ)).obj L₁).δ 0 C.upperMove) 0 =
      R.unitDefect C.emptyBottom + R.unitDefect C.emptyTop) :
    w₁' + w₃' = R.parity (((A.map (SegalGamma.segalMorphism 2 0)).app L₀).app _
      (((A.obj (2 : ℕ)).obj L₀).δ 0 C.upperBands)) 0 := by
  have eK := congrFun (R.cellSign_triangle d₀ d₁ d₂ s t h₀ h₁ h₂ C.cell) 0
  rw [C.map_cell_lower, C.map_cell_upper, Pi.add_apply, R.cellSign_fold, R.cellSign_fold,
    C.source_lower, C.target_lower, C.source_upper, C.target_upper, R.pairDefect_firstColour,
    R.pairDefect_secondColour, C.forget_bottom, C.forget_top, hlong, hlow, hhigh] at eK
  have eU := congrFun (R.cellSign_edge s t C.lowerMove) 0
  rw [C.lowerMove_start, C.source_lowerMove, C.target_lowerMove, Pi.add_apply, Pi.add_apply,
    R.val_fromZero, R.val_fold, C.lowerBands_start, C.bands_end, R.pairDefect_exchange, hband₃,
    C.middle_band, R.parity_middle C, (δ_σ_zero _ _).1, (δ_σ_zero _ _).2] at eU
  have eE := congrFun (R.cellSign_edge s t C.upperMove) 0
  rw [C.upperMove_start, C.source_upperMove, C.target_upperMove, Pi.add_apply, Pi.add_apply,
    R.val_fromZero, R.val_fold, C.upperBands_start, hband₁, (δ_σ_zero _ _).1, (δ_σ_zero _ _).2] at eE
  have hA := R.pairDefect_assoc C.bands
  generalize R.parity (((A.map (SegalGamma.segalMorphism 2 0)).app L₀).app _
    (((A.obj (2 : ℕ)).obj L₀).δ 0 C.upperBands)) 0 = p at eU ⊢
  have hp : ∀ x : ZMod 2, x * x = x := by decide
  rw [hp] at eU
  grind

/-- In a square whose other three sides are empty the sign of the remaining side is that of the
empty one with the same ends. -/
theorem cellSign_boundary {S L L' : Q} (a b : S ⟶ L) (a' b' : S ⟶ L') (s t : L ⟶ L₀)
    (s' t' : L' ⟶ L₀) (h₀ : a ≫ s = a' ≫ s') (h₁ : a ≫ t = b' ≫ s') (h₂ : b ≫ s = a' ≫ t')
    (h₃ : b ≫ t = b' ≫ t') (D : ((A.obj (1 : ℕ)).obj S) _⦋0⦌)
    (E : ((A.obj (0 : ℕ)).obj S) _⦋0⦌)
    (hb : ((A.obj (1 : ℕ)).map b).app _ D =
      ((A.map SegalGamma.fromZero).app L).app _ (((A.obj (0 : ℕ)).map b).app _ E))
    (ha' : ((A.obj (1 : ℕ)).map a').app _ D =
      ((A.map SegalGamma.fromZero).app L').app _ (((A.obj (0 : ℕ)).map a').app _ E))
    (hb' : ((A.obj (1 : ℕ)).map b').app _ D =
      ((A.map SegalGamma.fromZero).app L').app _ (((A.obj (0 : ℕ)).map b').app _ E)) :
    R.cellSign s t (((A.obj (1 : ℕ)).map a).app _ D) 0 =
      R.unitDefect (((A.obj (0 : ℕ)).map (a ≫ s)).app _ E) +
        R.unitDefect (((A.obj (0 : ℕ)).map (a ≫ t)).app _ E) := by
  have e := congrFun (R.cellSign_square a b a' b' s t s' t' h₀ h₁ h₂ h₃ D) 0
  rw [hb, ha', hb', Pi.add_apply, Pi.add_apply, R.cellSign_fromZero, R.cellSign_fromZero,
    R.cellSign_fromZero] at e
  simp only [← NatTrans.comp_app_apply, ← Functor.map_comp, h₂, h₃, h₀, h₁] at e ⊢
  grind

end SignReading

end CobordismGeneral.Rotation
