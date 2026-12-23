import Canon.CobordismGeneral.Rotation.Proofs.SignReading
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.CocycleTarget

/-!
# Exchange, association and units in a sign reading

The defects of the unions of pairs read from a theory are symmetric up to the product of the two
parities, associate, and at a pair with an empty entry are the defects of the unit.

## Main definitions

* `CobordismGeneral.Rotation.firstColour`, `secondColour`, `forgetColour`: the unit maps of colours;
  the exchange and the maps of triples are those of `CobordismGeneral.GammaHom`.

## Main results

* `CobordismGeneral.Rotation.SignReading.pairDefect_exchange`: the exchange gives the product of
  the parities, so the sign `1` for two odd objects.
* `CobordismGeneral.Rotation.SignReading.pairDefect_assoc`: association.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.GammaHom

namespace CobordismGeneral.Rotation

/-- The first colour of two. -/
abbrev firstColour : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) := SegalGamma.ofFun (m' := 2) ![1]

/-- The second colour of two. -/
abbrev secondColour : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) := SegalGamma.ofFun (m' := 2) ![2]

/-- The map forgetting the only colour. -/
abbrev forgetColour : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]

namespace SignReading

variable {Q : Type} [Category.{0} Q] {A : SegalGamma ⥤ Q ⥤ SSet.{0}} (R : SignReading A)

/-- The comparison along a map followed by a projection, at the projected colour. -/
theorem gammaTurn_comp_segal {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (d : Fin k) {K : Q}
    (x : ((A.obj m).obj K) _⦋0⦌) :
    R.gammaTurn (f ≫ SegalGamma.segalMorphism k d) x 0 = R.gammaTurn f x d +
      R.gammaTurn (SegalGamma.segalMorphism k d) (((A.map f).app K).app _ x) 0 +
      signCocycle f.hom.toFun (SegalGamma.segalMorphism k d).hom.toFun (R.parity x) 0 := by
  rw [R.gammaTurn_comp f (SegalGamma.segalMorphism k d) x]
  simp only [Pi.add_apply]
  rw [show gammaPush (SegalGamma.segalMorphism k d).hom.toFun (R.gammaTurn f x) 0 =
    R.gammaTurn f x d by simp [gammaPush_segalMorphism]]

/-- The comparison along a map to a pair followed by the fold. -/
theorem gammaTurn_comp_fold {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (2 : ℕ)) {K : Q}
    (x : ((A.obj m).obj K) _⦋0⦌) :
    R.gammaTurn (f ≫ SegalGamma.fold) x 0 = R.gammaTurn f x 0 + R.gammaTurn f x 1 +
      R.gammaTurn SegalGamma.fold (((A.map f).app K).app _ x) 0 +
      signCocycle f.hom.toFun SegalGamma.fold.hom.toFun (R.parity x) 0 := by
  rw [R.gammaTurn_comp f SegalGamma.fold x]
  simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]

/-- The defect of a recoloured union of two is that of the union it is. -/
theorem pairDefect_map {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (2 : ℕ)) {K : Q}
    (x : ((A.obj m).obj K) _⦋0⦌) :
    R.pairDefect (((A.map f).app K).app _ x) = R.gammaTurn (f ≫ SegalGamma.fold) x 0 +
      R.gammaTurn (f ≫ SegalGamma.segalMorphism 2 0) x 0 +
      R.gammaTurn (f ≫ SegalGamma.segalMorphism 2 1) x 0 +
      (signCocycle f.hom.toFun SegalGamma.fold.hom.toFun (R.parity x) 0 +
        signCocycle f.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun (R.parity x) 0 +
        signCocycle f.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun (R.parity x) 0) := by
  rw [gammaTurn_comp_fold, gammaTurn_comp_segal, gammaTurn_comp_segal, pairDefect]
  grind

/-- The sum of the cocycles of the exchange is the product of the two parities. -/
theorem signCocycle_exchange : ∀ p : Fin 2 → ZMod 2,
    signCocycle exchange.hom.toFun SegalGamma.fold.hom.toFun p 0 +
      signCocycle exchange.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun p 0 +
      signCocycle exchange.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun p 0 = p 0 * p 1 := by
  decide

/-- **The exchange**: the defects of a pair and of the exchanged pair differ by the product of
the parities. -/
theorem pairDefect_exchange {K : Q} (x : ((A.obj (2 : ℕ)).obj K) _⦋0⦌) :
    R.pairDefect (((A.map exchange).app K).app _ x) = R.pairDefect x +
      R.parity (((A.map (SegalGamma.segalMorphism 2 0)).app K).app _ x) 0 *
        R.parity (((A.map (SegalGamma.segalMorphism 2 1)).app K).app _ x) 0 := by
  rw [pairDefect_map, signCocycle_exchange,
    show exchange ≫ SegalGamma.fold = SegalGamma.fold from SegalGamma.hom_ext (by decide),
    show exchange ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 2 1 from
      SegalGamma.hom_ext (by decide),
    show exchange ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 2 0 from
      SegalGamma.hom_ext (by decide)]
  simp [R.parity_gamma, gammaPush_segalMorphism, pairDefect]
  grind

/-- The cocycles of association vanish altogether. -/
theorem signCocycle_assoc : ∀ p : Fin 3 → ZMod 2,
    (signCocycle joinRight.hom.toFun SegalGamma.fold.hom.toFun p 0 +
      signCocycle joinRight.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun p 0 +
      signCocycle joinRight.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun p 0) +
    (signCocycle keepRight.hom.toFun SegalGamma.fold.hom.toFun p 0 +
      signCocycle keepRight.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun p 0 +
      signCocycle keepRight.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun p 0) +
    (signCocycle joinLeft.hom.toFun SegalGamma.fold.hom.toFun p 0 +
      signCocycle joinLeft.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun p 0 +
      signCocycle joinLeft.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun p 0) +
    (signCocycle keepLeft.hom.toFun SegalGamma.fold.hom.toFun p 0 +
      signCocycle keepLeft.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun p 0 +
      signCocycle keepLeft.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun p 0) = 0 := by
  decide

/-- **Association**: the two ways to form the union of three. -/
theorem pairDefect_assoc {K : Q} (x : ((A.obj (3 : ℕ)).obj K) _⦋0⦌) :
    R.pairDefect (((A.map joinRight).app K).app _ x) +
        R.pairDefect (((A.map keepRight).app K).app _ x) =
      R.pairDefect (((A.map joinLeft).app K).app _ x) +
        R.pairDefect (((A.map keepLeft).app K).app _ x) := by
  have hc := signCocycle_assoc (R.parity x)
  simp only [pairDefect_map]
  rw [show joinRight ≫ SegalGamma.fold = joinLeft ≫ SegalGamma.fold from
      SegalGamma.hom_ext (by decide),
    show joinRight ≫ SegalGamma.segalMorphism 2 1 = keepRight ≫ SegalGamma.fold from
      SegalGamma.hom_ext (by decide),
    show joinLeft ≫ SegalGamma.segalMorphism 2 0 = keepLeft ≫ SegalGamma.fold from
      SegalGamma.hom_ext (by decide),
    show joinRight ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 from
      SegalGamma.hom_ext (by decide),
    show keepLeft ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 from
      SegalGamma.hom_ext (by decide),
    show joinLeft ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 2 from
      SegalGamma.hom_ext (by decide),
    show keepRight ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 2 from
      SegalGamma.hom_ext (by decide),
    show keepRight ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 1 from
      SegalGamma.hom_ext (by decide),
    show keepLeft ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 1 from
      SegalGamma.hom_ext (by decide)]
  grind

/-- The cocycles of the two unit maps vanish altogether. -/
theorem signCocycle_unit : ∀ p : Fin 1 → ZMod 2,
    (signCocycle firstColour.hom.toFun SegalGamma.fold.hom.toFun p 0 +
      signCocycle firstColour.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun p 0 +
      signCocycle firstColour.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun p 0 = 0) ∧
    (signCocycle secondColour.hom.toFun SegalGamma.fold.hom.toFun p 0 +
      signCocycle secondColour.hom.toFun (SegalGamma.segalMorphism 2 0).hom.toFun p 0 +
      signCocycle secondColour.hom.toFun (SegalGamma.segalMorphism 2 1).hom.toFun p 0 = 0) ∧
    signCocycle forgetColour.hom.toFun SegalGamma.fromZero.hom.toFun p 0 = 0 := by
  decide

/-- The comparison along the collapse is the defect of the unit. -/
theorem gammaTurn_collapse {K : Q} (x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    R.gammaTurn (forgetColour ≫ SegalGamma.fromZero) x 0 =
      R.unitDefect (((A.map forgetColour).app K).app _ x) := by
  rw [R.gammaTurn_comp forgetColour SegalGamma.fromZero x]
  simp [gammaPush, (signCocycle_unit _).2.2, unitDefect]

/-- **The right unit**: a pair with empty second entry. -/
theorem pairDefect_firstColour {K : Q} (x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    R.pairDefect (((A.map firstColour).app K).app _ x) =
      R.unitDefect (((A.map forgetColour).app K).app _ x) := by
  rw [pairDefect_map, (signCocycle_unit _).1, ← gammaTurn_collapse,
    show firstColour ≫ SegalGamma.fold = @CategoryStruct.id SegalGamma _ (1 : ℕ) from
      SegalGamma.hom_ext (by decide),
    show firstColour ≫ SegalGamma.segalMorphism 2 0 = @CategoryStruct.id SegalGamma _ (1 : ℕ) from
      SegalGamma.hom_ext (by decide),
    show firstColour ≫ SegalGamma.segalMorphism 2 1 = forgetColour ≫ SegalGamma.fromZero from
      SegalGamma.hom_ext (by decide)]
  simp [R.gammaTurn_id]

/-- **The left unit**: a pair with empty first entry. -/
theorem pairDefect_secondColour {K : Q} (x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    R.pairDefect (((A.map secondColour).app K).app _ x) =
      R.unitDefect (((A.map forgetColour).app K).app _ x) := by
  rw [pairDefect_map, (signCocycle_unit _).2.1, ← gammaTurn_collapse,
    show secondColour ≫ SegalGamma.fold = @CategoryStruct.id SegalGamma _ (1 : ℕ) from
      SegalGamma.hom_ext (by decide),
    show secondColour ≫ SegalGamma.segalMorphism 2 1 = @CategoryStruct.id SegalGamma _ (1 : ℕ) from
      SegalGamma.hom_ext (by decide),
    show secondColour ≫ SegalGamma.segalMorphism 2 0 = forgetColour ≫ SegalGamma.fromZero from
      SegalGamma.hom_ext (by decide)]
  simp [R.gammaTurn_id]

end SignReading

end CobordismGeneral.Rotation
