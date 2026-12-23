import Canon.Lemmas.CobordismGeneral.Values.Exchange
import Canon.CobordismGeneral.Values.Proofs.Exchange.Words
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# The exchange of a handle

Let `f` and `h` be composable both ways, with `u` and `u'` units of dualities between them, the
two ways round.  Let `v` and `v'` be such that the composites of `u` with `v` along `h` and of
`u'` with `v'` along `h` are invertible; they need not be identities, so nothing depends on how
the 1-morphisms at the ends of the four are chosen.  If some `f'` is left adjoint to `v` and `v'`
has some right adjoint, then a 2-morphism into `v' g'` whose bending is conjugate to that of the
counit of `f' ⊣ v` is the unit of an adjunction `v' ⊣ g'`.

This is the step by which the value at a handle of one index determines that at the next.

## Main results

* `CobordismGeneral.Exchange.WordSystem.leftBendCompIso`: bending after composing with a counit is
  whiskering, precomposed with the zigzag.
* `CobordismGeneral.Exchange.WordSystem.exists_unit_eq_of_twistedBends`: the exchange.
-/

universe w v u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Bicat

open Bicategory

/-- Precomposing with an invertible 1-morphism is an equivalence. -/
theorem isEquivalence_precomposing {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    (hf : IsInvertible f) (c : B) : ((precomposing a b c).obj f).IsEquivalence := by
  obtain ⟨g, ⟨l⟩, ⟨r⟩⟩ := hf
  exact (precompEquivalenceOfIso l r c).isEquivalence_functor

end Bicat

end CobordismGeneral.Exchange

namespace CobordismGeneral.Exchange.WordSystem

variable {K : Type u} [Category.{v} K]
  {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})} {hY : IsSegalFamily Y}
  {edge : Bool → Bool → K}
  {cut : ∀ a b c, ShapePair Y (edge a b) (edge b c) (edge a c)}
  {cut₃ : ∀ a b c d, ShapeTriple Y (cut a b c) (cut a c d) (cut b c d) (cut a b d)}
  (D : WordSystem hY edge cut cut₃) {x y : Bool}
  (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)
  (u : D.empty x ⟶ D.loop hf hh) (v : D.loop hh hf ⟶ D.empty y)
  (u' : D.empty y ⟶ D.loop hh hf) (v' : D.loop hf hh ⟶ D.empty x)

/-- Whiskering on the left by the second letter. -/
abbrev letterWhisk : (D.empty x ⟶ D.loop hf hh) ⥤
    (D.word 1 hh ⟶ D.word 3 (hh.add (hf.add hh rfl) rfl)) :=
  CompObj.whiskLeft (D.pair hh (IsAlternating.zero x) rfl)
    (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))

/-- Bending on the left after composing with the counit is whiskering, precomposed with the
zigzag. -/
def leftBendCompIso :
    (Bicategory.precomposing (D.loop hf hh) (D.empty x) (D.loop hf hh)).obj v' ⋙
        D.leftBend hh hf u' (n := 1) (k := 2) hh (hf.add hh rfl) ≅
      D.letterWhisk hf hh ⋙ (Bicategory.precomposing _ _ _).obj
        (D.unitThenLetter hh hf u' ≫ D.letterThenCounit hh hf v') :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (CompObj.whiskLeftPre (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))
        (D.pair hh (IsAlternating.zero x) rfl)
        (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)) v') _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Bicategory.associatorNatIsoRight _ _ _).symm

variable {v₀ : D.loop hh hf ⟶ D.empty y} {v₀' : D.loop hf hh ⟶ D.empty x}

/-- Bending back by `v` is an equivalence, as bending there and back is an invertible twist. -/
theorem isEquivalence_leftBendBack (z : D.Zigzags hf hh u v₀)
    (hv : IsInvertible (D.letterThenUnit hf hh u ≫ D.counitThenLetter hf hh v)) :
    (D.leftBendBack hf hh v (n := 0) (k := 1) (IsAlternating.zero x) hh).IsEquivalence := by
  let P := D.leftBend hf hh u (n := 0) (k := 1) (IsAlternating.zero x) hh
  have : P.IsEquivalence := (isEquivalence_bend _ _ _ _
    (D.leftBendIso hf hh u v₀ (IsAlternating.zero x) hh z)
    (D.leftBendIso' hf hh u v₀ (IsAlternating.zero x) hh z)).1
  have : (P ⋙ D.leftBendBack hf hh v (n := 0) (k := 1) (IsAlternating.zero x) hh).IsEquivalence :=
    by
    have := isEquivalence_precomposing (CompObj.isInvertible_whiskRight
      (D.pair hh (IsAlternating.zero x) rfl) (D.pair hh (IsAlternating.zero x) rfl) hv)
      (D.word 1 hh)
    exact Functor.isEquivalence_of_iso (D.leftBendPreIso hf hh u v (IsAlternating.zero x) hh).symm
  exact Functor.isEquivalence_of_comp_left P _

/-- **The exchange, twisted at the source.** Let `u` and `u'` be units of dualities and their
zigzags along the second letter with `v` and `v'` be invertible.  A 2-morphism whose bending,
after an invertible 1-morphism at the source, is conjugate to that of the counit of an adjunction
with right adjoint `v` is a unit, as soon as its 1-morphism `v'` has a right adjoint. -/
theorem exists_unit_eq_of_twistedBends (z : D.Zigzags hf hh u v₀) (z' : D.Zigzags hh hf u' v₀')
    (hv : IsInvertible (D.letterThenUnit hf hh u ≫ D.counitThenLetter hf hh v))
    (hv' : IsInvertible (D.unitThenLetter hh hf u' ≫ D.letterThenCounit hh hf v'))
    {f' : D.empty y ⟶ D.loop hh hf} (adj : Bicategory.Adjunction f' v)
    {g g' : D.empty x ⟶ D.loop hf hh}
    (adj' : Bicategory.Adjunction v' g) (γ : 𝟙 (D.loop hf hh) ⟶ v' ≫ g')
    {ε : D.word 1 hh ⟶ D.word 1 hh} (hε : IsInvertible ε)
    (e : Nonempty
      (Arrow.mk (((Bicategory.precomposing _ _ _).obj ε).map
          ((D.leftBend hh hf u' (n := 1) (k := 2) hh (hf.add hh rfl)).map γ)) ≅
        Arrow.mk ((D.rightBend hf hh u (n := 1) (k := 2) hh (hh.add hf rfl)).map adj.counit))) :
    ∃ adj'' : Bicategory.Adjunction v' g', adj''.unit = γ := by
  obtain ⟨e⟩ := e
  let R := D.rightBend hf hh u (n := 1) (k := 2) hh (hh.add hf rfl)
  let L := D.leftBend hh hf u' (n := 1) (k := 2) hh (hf.add hh rfl)
  let R' := D.rightBendBack hf hh v₀ (n := 1) (k := 2) hh (hh.add hf rfl)
  have : R.IsEquivalence := (isEquivalence_bend _ _ _ _
    (D.rightBendIso hf hh u v₀ hh (hh.add hf rfl) z)
    (D.rightBendIso' hf hh u v₀ hh (hh.add hf rfl) z)).1
  have : L.IsEquivalence := (isEquivalence_bend _ _ _ _
    (D.leftBendIso hh hf u' v₀' hh (hf.add hh rfl) z')
    (D.leftBendIso' hh hf u' v₀' hh (hf.add hh rfl) z')).1
  let T := (Bicategory.precomposing (D.word 1 hh) (D.word 1 hh)
    (D.word 3 (hh.add (hf.add hh rfl) rfl))).obj ε
  let s := ε ≫ D.unitThenLetter hh hf u' ≫ D.letterThenCounit hh hf v'
  let T₁ := (Bicategory.precomposing (D.word 1 hh) (D.word 1 hh) (D.word 1 hh)).obj s
  have : T.IsEquivalence := isEquivalence_precomposing hε _
  have : T₁.IsEquivalence := isEquivalence_precomposing (hε.comp hv') _
  let W := D.letterWhisk hf hh ⋙ (Bicategory.precomposing _ _ _).obj s
  let ν : (W ⋙ R') ⋙ R ≅ (Bicategory.precomposing _ _ _).obj v' ⋙ L ⋙ T :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (D.rightBendIso' hf hh u v₀ hh (hh.add hf rfl) z) ≪≫
      Functor.rightUnitor _ ≪≫
      Functor.isoWhiskerLeft _ (Bicategory.associatorNatIsoRight _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (D.leftBendCompIso hf hh u' v').symm T ≪≫
      Functor.associator _ _ _
  let B := D.rightBend hf hh u (n := 1) (k := 0) hh (IsAlternating.zero y)
  have : B.Faithful :=
    Functor.Faithful.of_comp_iso (D.rightBendIso hf hh u v₀ hh (IsAlternating.zero y) z)
  let post := (Bicategory.postcomposing (D.loop hh hf) (D.loop hh hf) (D.empty y)).obj v
  let c := (Bicategory.postcomposing (D.word 1 hh) (D.word 3 (hh.add (hf.add hh rfl) rfl))
    (D.word 1 hh)).obj (D.counitThenLetter hf hh v)
  let ρ : post ⋙ B ≅ R ⋙ c :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (CompObj.whiskRightPost (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))
          (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))
          (D.pair (IsAlternating.zero y) hh rfl) v) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Bicategory.associatorNatIsoMiddle _ _).symm ≪≫
      (Functor.associator _ _ _).symm
  let Φ := D.leftBendBack hf hh v (n := 0) (k := 1) (IsAlternating.zero x) hh
  have : Φ.IsEquivalence := D.isEquivalence_leftBendBack hf hh u v z hv
  let κ : ((W ⋙ R') ⋙ post) ⋙ B ≅ Φ ⋙ T₁ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ρ ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (D.rightBendIso' hf hh u v₀ hh (hh.add hf rfl) z) ≪≫
        Functor.rightUnitor _) c ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (Bicategory.associatorNatIsoMiddle s (D.counitThenLetter hf hh v)) ≪≫
      (Functor.associator _ _ _).symm
  have : (((W ⋙ R') ⋙ post) ⋙ B).IsEquivalence :=
    Functor.isEquivalence_of_iso κ.symm
  have : ((W ⋙ R') ⋙ post).Full := Functor.Full.of_comp_faithful _ B
  have : ((W ⋙ R') ⋙ post).Faithful := Functor.Faithful.of_comp _ B
  refine exists_unit_eq_of_exchange adj adj' R (L ⋙ T) (W ⋙ R') ν
    (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) ?_
  exact ((Iso.eq_comp_inv _).2 e.hom.w.symm).trans (Category.assoc _ _ _)

end CobordismGeneral.Exchange.WordSystem
