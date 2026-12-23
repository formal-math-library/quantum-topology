/-
Morphisms from unions of open boundaries and complexes of cyclic words.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Pieces
import Canon.Lemmas.CategoryTheory.Twisted.Powers
import Canon.Lemmas.ChainFactorization.CircleResolution.Outgoing

/-!
# Unions of open boundaries and complexes of cyclic words

The annuli from the twisted complex of cyclic words to the circle induce quasi-isomorphisms on the
morphisms from all unions of copies of this complex and open boundaries, also beside every other
twisted complex.

## Main definitions

* `ChainFactorization.CircleResolution.HasOpenSummands`: no summand has a circle.

## Main results

* `ChainFactorization.CircleResolution.isHomologyIso_rightComp_union`
-/

universe t u

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau ClosedSector
  AnnulusFreeness

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
  {W X : TwistedComplexes.{u} K (OpenClosed K d L)}

/-- The summands of a twisted complex have no circles. -/
def HasOpenSummands (W : TwistedComplexes.{u} K (OpenClosed K d L)) : Prop :=
  ∀ i, OpenClosed.hasNoClosed K d L (W.obj.obj i).obj

theorem hasOpenSummands_closedResolution : HasOpenSummands (closedResolution K d L) :=
  fun W => (wordObject W : Open K d L).property

theorem hasOpenSummands_inclusion (a : Open K d L) :
    HasOpenSummands ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj a.obj) :=
  fun _ => a.property

theorem HasOpenSummands.tensor (hW : HasOpenSummands W) (hX : HasOpenSummands X) :
    HasOpenSummands (tensorObj W X) :=
  fun i => OpenClosed.hasNoClosed_tensorObj _ _ (hW i.1) (hX i.2)

theorem HasOpenSummands.power (hW : HasOpenSummands W) (hX : HasOpenSummands X) :
    ∀ n, HasOpenSummands (power W n X)
  | 0 => hX
  | n + 1 => hW.tensor (hW.power hX n)

/-- **Cyclic words as a model of an outgoing circle.** Composition with the annuli beside `X` is a
quasi-isomorphism on the morphisms from `W`, if no summand of `W` has a circle. -/
theorem isHomologyIso_rightComp_union (hW : HasOpenSummands W) {s : W.obj.ι → ℕ}
    (hs : W.HasRank s) {r : X.obj.ι → ℕ} (hX : X.HasRank r) :
    IsHomologyIso (ChainDGCategory.d W (tensorObj (closedResolution K d L) X))
      (ChainDGCategory.d W (tensorObj
        ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj (oneCircle K d L)) X))
      (Linear.rightComp K W (tensorHom (annuli K d L) (𝟙 X))) :=
  Twisted.isHomologyIso_rightComp_union hs hX closed_annuli fun i j =>
    isHomologyIso_rightComp_annuli (X.obj.obj j) ⟨(W.obj.obj i).obj, hW i⟩ (W.obj.obj i).shift

end ChainFactorization.CircleResolution
