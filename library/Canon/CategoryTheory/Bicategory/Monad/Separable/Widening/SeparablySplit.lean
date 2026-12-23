import Canon.CategoryTheory.Bicategory.Monad.Separable
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonadSeparable.WideningSeparablySplit

open TypeCat

/-- The monoid `(ℕ, *)` as a monoid object in `Type`.

See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1.3.3, pdf p. 23.
Catalogue: qt-def-separably-split-able-monad. -/
noncomputable def natMon : Mon Type := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)

/-- The 1-cell `ℕ` on the object of the delooping of `Type`.

See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1.3.3, pdf p. 23.
Catalogue: qt-def-separably-split-able-monad. -/
abbrev natMonad : MonoidalSingleObj.star Type ⟶ MonoidalSingleObj.star Type := natMon.X

/-- The 1-cell `ℕ` is a monad, with multiplication `(x, y) ↦ x * y` and unit `1`.

See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1.3.3, pdf p. 23.
Catalogue: qt-def-separably-split-able-monad. -/
noncomputable instance natMonadMonObj : MonObj natMonad := natMon.mon

/-- Widening witness (degenerate: the value is `False`): `IsSeparablySplit` is evaluated at the
monad `(ℕ, *)` of the delooping of `Type`, which is not separable, so the source's standing
assumption excludes it. Not separably split: the triangle identities of an adjunction `l ⊣ r`
there, evaluated at the unit's point `(a, b)`, give `x = a` for every `x : l` and `y = b` for every
`y : r`, so `l × r` has at most one element, and `ℕ ≅ l × r` is impossible. Not separable: a
section `s` of the multiplication satisfying both bimodule laws has
`s(x * y) = (x * s(y).1, s(y).2)` and `s(x * y) = (s(x).1, s(x).2 * y)`; at `(0, 1)` and `(1, 0)`
these give `s(1).1 = 0`, contradicting `s(1).1 * s(1).2 = 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1.3.3, pdf p. 23.
Catalogue: qt-def-separably-split-able-monad. -/
theorem natMonad_not_isSeparablySplit_not_separable :
    ¬ IsSeparablySplit natMonad ∧ ¬ Nonempty (SeparabilitySection natMonad) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, l, r, S, -⟩
    let u : Prod (l : Type) (r : Type) :=
      (show (PUnit.{1} : Type) ⟶ Prod (l : Type) (r : Type) from S.adj.unit) PUnit.unit
    have hl : ∀ x : (l : Type), u.1 = x := fun x =>
      congrArg _root_.Prod.fst (types_congr_hom S.adj.left_triangle (PUnit.unit, x))
    have hr : ∀ y : (r : Type), u.2 = y := fun y =>
      congrArg _root_.Prod.snd (types_congr_hom S.adj.right_triangle (y, PUnit.unit))
    let i : (ℕ : Type) ⟶ Prod (l : Type) (r : Type) := S.ψ.inv
    let h : Prod (l : Type) (r : Type) ⟶ (ℕ : Type) := S.ψ.hom
    have e : ∀ n : ℕ, h (i n) = n := fun n => types_congr_hom S.ψ.inv_hom_id n
    have hi : i 0 = i 1 :=
      _root_.Prod.ext ((hl _).symm.trans (hl _)) ((hr _).symm.trans (hr _))
    exact absurd ((e 0).symm.trans ((congrArg h hi).trans (e 1))) (by decide)
  · rintro ⟨Δ⟩
    let s : (ℕ : Type) ⟶ ℕ × ℕ := Δ.sec
    have hm : (s 1).1 * (s 1).2 = 1 := types_congr_hom Δ.sec_mul 1
    have hd : s (0 * 1) = (0 * (s 1).1, (s 1).2) :=
      types_congr_hom Δ.mul_sec_dom ((0 : ℕ), (1 : ℕ))
    have hc : s (1 * 0) = ((s 1).1, (s 1).2 * 0) :=
      types_congr_hom Δ.mul_sec_cod ((1 : ℕ), (0 : ℕ))
    have h0 : (s 1).1 = 0 := by
      have := congrArg _root_.Prod.fst (hc.symm.trans ((congrArg s (by simp)).trans hd))
      simpa using this
    rw [h0, zero_mul] at hm
    exact zero_ne_one hm

end CategoryTheory.Bicategory.MonadSeparable.WideningSeparablySplit
