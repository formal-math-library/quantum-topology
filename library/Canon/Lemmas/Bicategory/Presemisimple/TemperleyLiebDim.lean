/-
Squared norms and dimension in the one-object bicategory of the Temperley–Lieb category.
-/
import Canon.Lemmas.Bicategory.Presemisimple.TemperleyLiebLoop
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm

/-!
# Squared norms in the one-object bicategory of the Temperley–Lieb category

In the one-object bicategory of the Temperley–Lieb category over a field `k` with loop value
`δ`, the strand is a 1-morphism with only scalar 2-endomorphisms that is its own adjoint, and
its squared norm is `δ ^ 2`: the product of the two circles.  When `δ ≠ 0` the simple
1-morphisms are, up to isomorphism, the empty object, of squared norm `1`, and the strand, so
the category of 1-morphisms has dimension `1 + δ ^ 2`.  This is an example where the squared
norm of a simple 1-morphism is not `1`, and where the dimension is neither the number of simple
1-morphisms nor the sum of their loop values.

## Main results

* `CategoryTheory.MonoidalSingleObj.squaredNorm_strand`: the squared norm of the strand.
* `CategoryTheory.MonoidalSingleObj.squaredNorm_temperleyLieb_unit`: the squared norm of the
  empty object.
* `CategoryTheory.MonoidalSingleObj.homDim_temperleyLieb`: the dimension of the category of
  1-morphisms.
-/

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory TemperleyLiebB

attribute [local instance] preadditiveHom linearHom

universe u

variable (k : Type u) [Field k] (δ : k)

/-- The strand of the Temperley–Lieb category with loop value `δ`, as a 1-morphism of its
one-object bicategory, has squared norm `δ ^ 2`. -/
theorem squaredNorm_strand : Bicategory.squaredNorm k (strand k δ) = δ ^ 2 := by
  rw [Bicategory.squaredNorm_eq_squaredNormWith (C := MonoidalSingleObj (TLCat k δ)) k
    (fun p _ _ t η => MonoidalLinear.whiskerLeft_smul (C := TLCat k δ) p t η)
    (fun t η r => MonoidalLinear.smul_whiskerRight (C := TLCat k δ) t η r)
    (strandAdjunction k δ) (strandAdjunction k δ) (Iso.refl _)
    (TLCat.exists_eq_smul_id card_diagram_one), Bicategory.squaredNormWith,
    strand_loop_left, strand_loop_right, Bicategory.endScalar_smul_id k (TLCat.id_ne_zero 0)]
  ring

/-- The empty object of the Temperley–Lieb category, the identity 1-morphism of its one-object
bicategory, has squared norm `1`. -/
theorem squaredNorm_temperleyLieb_unit :
    Bicategory.squaredNorm k (𝟙 (MonoidalSingleObj.star (TLCat k δ))) = 1 :=
  Bicategory.squaredNorm_id (C := MonoidalSingleObj (TLCat k δ)) k
    (fun p _ _ t η => MonoidalLinear.whiskerLeft_smul (C := TLCat k δ) p t η)
    (fun t η r => MonoidalLinear.smul_whiskerRight (C := TLCat k δ) t η r)
    (MonoidalSingleObj.star _) (TLCat.id_ne_zero 0) (TLCat.exists_eq_smul_id card_diagram_zero)

/-- For a non-zero loop value `δ`, the category of 1-morphisms of the one-object bicategory of
the Temperley–Lieb category has dimension `1 + δ ^ 2`: its simple objects are, up to
isomorphism, the empty object, of squared norm `1`, and the strand, of squared norm `δ ^ 2`. -/
theorem homDim_temperleyLieb (hδ : δ ≠ 0) (X Y : MonoidalSingleObj (TLCat k δ)) :
    Bicategory.homDim k X Y = 1 + δ ^ 2 := by
  rw [Bicategory.homDim_eq_sum (C := MonoidalSingleObj (TLCat k δ)) k
    (fun p _ _ t η => MonoidalLinear.whiskerLeft_smul (C := TLCat k δ) p t η)
    (fun t η r => MonoidalLinear.smul_whiskerRight (C := TLCat k δ) t η r)
    (A := X) (B := Y) (ι := Bool) (fun b => TLCat.obj k δ (cond b 1 0))
    (fun b => by
      cases b
      exacts [TLCat.simple_zero, TLCat.simple_one])
    (fun b c ⟨e⟩ => by
      cases b <;> cases c
      · rfl
      · exact ((TLCat.isEmpty_iso_of_odd (m := 0) (n := 1) (by decide)).false e).elim
      · exact ((TLCat.isEmpty_iso_of_odd (m := 1) (n := 0) (by decide)).false e).elim
      · rfl)
    (fun g hg => by
      rcases (TLCat.simple_obj_iff hδ g).1 hg with h | h
      · exact ⟨false, ⟨eqToIso (congrArg (TLCat.obj k δ) h)⟩⟩
      · exact ⟨true, ⟨eqToIso (congrArg (TLCat.obj k δ) h)⟩⟩)
    (fun b φ => by
      cases b
      · exact TLCat.exists_eq_smul_id card_diagram_zero φ
      · exact TLCat.exists_eq_smul_id card_diagram_one φ)]
  rw [Fintype.sum_bool]
  exact (congrArg₂ (· + ·) (squaredNorm_strand k δ)
    (squaredNorm_temperleyLieb_unit k δ)).trans (add_comm _ _)

end CategoryTheory.MonoidalSingleObj
