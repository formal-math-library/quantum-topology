/-
Exchange of two handles of index one, and of two of index two.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresOp
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Uniqueness

/-!
# Exchange of two handles of one index

Two handles of index one with apart belts are a side over the composite, and so are the two handles
in the other order.  Either the first side is admissible or the second is, since an ascending class
carries only null-homotopic circles to null-homotopic ones; the opposite of an admissible side
exists and has its value, and values of sides are unique.  Two handles of index two are two of
index one read backwards, and the squares may be read backwards.

## Main results

* `BordismPresentation.Surgery.exchange_one_one`: exchange of two handles of index one.
* `BordismPresentation.Surgery.exchange_two_two`: exchange of two handles of index two.
-/

open scoped Manifold ContDiff
open Set CategoryTheory BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z} {K L L' M : ClosedOrientedManifold 2}

/-- **Exchange of two handles of index one.** -/
theorem exchange_one_one
    (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
    {x : K ⟶ L} {y : L ⟶ M} {x' : K ⟶ L'} {y' : L' ⟶ M} {a : C(Circle, L.carrier)}
    {b a' : C(Circle, M.carrier)} {c : C(Circle, L'.carrier)} (hx : IsBelt x a) (hy : IsBelt y b)
    (hx' : IsBelt x' c) (hy' : IsBelt y' a') (heq : x ≫ y = x' ≫ y')
    (h₁ : Carried y (some a) (some a')) (h₂ : Carried y' (some c) (some b))
    (hap : Apart (some a') (some b)) :
    S.el (.one a hx) ≫ S.el (.one b hy) = S.el (.one c hx') ≫ S.el (.one a' hy') := by
  let P : Side (x ≫ y) b a' :=
    ⟨L, x, y, a, b, hx, hy, rfl, SameCircle.refl b, h₁⟩
  let P' : Side (x ≫ y) a' b :=
    ⟨L', x', y', c, a', hx', hy', heq.symm, SameCircle.refl a', h₂⟩
  show P.value S = P'.value S
  by_cases hP : P.IsAdmissible
  · obtain ⟨N, hN, -⟩ := Side.exists_opposite hsq P hap.symm hP
    exact hN.symm.trans (Side.value_eq hsq N P' hap)
  · have hb : ¬b.Nullhomotopic → P.IsAdmissible := .inl
    have ha : ¬a.Nullhomotopic := fun ha => hP (.inr (.inl ha))
    have hP' : P'.IsAdmissible := .inl fun ha' =>
      ha (h₁.nullhomotopic (fun _ e => hy.isAscending e) ha')
    obtain ⟨N, hN, -⟩ := Side.exists_opposite hsq P' hap hP'
    exact (Side.value_eq hsq P N hap.symm).trans hN

/-- **Exchange of two handles of index two.** -/
theorem exchange_two_two
    (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
    {x : K ⟶ L} {y : L ⟶ M} {x' : K ⟶ L'} {y' : L' ⟶ M} (p : Piece x) (q : Piece y)
    (q' : Piece x') (p' : Piece y') (hp : p.index = 2) (hq : q.index = 2) (heq : x ≫ y = x' ≫ y')
    (hi : p.index = p'.index) (hj : q.index = q'.index)
    (c₁ : Carried y p.outCircle p'.outCircle) (c₂ : Carried y' q'.outCircle q.outCircle)
    (c₃ : Carried x q'.inCircle q.inCircle) (c₄ : Carried x' p.inCircle p'.inCircle)
    (a₁ : Apart p.outCircle q.inCircle) (a₂ : Apart q'.outCircle p'.inCircle)
    (a₃ : Apart p'.outCircle q.outCircle) (a₄ : Apart p.inCircle q'.inCircle) :
    S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  refine S.exchange_of_op (fun p q q' p' hp hq heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ => ?_)
    p q q' p' hp hq heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄
  cases p <;> simp [Piece.index] at hp
  cases q <;> simp [Piece.index] at hq
  cases p' <;> simp [Piece.index] at hi
  cases q' <;> simp [Piece.index] at hj
  exact exchange_one_one (fun K p q => (hsq K p q).op) _ _ _ _ heq c₁ c₂ a₃

end BordismPresentation.Surgery
