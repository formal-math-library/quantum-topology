/-
Levine's algebraic concordance group.
-/
import Canon.Knot.AlgebraicConcordance
import Canon.Lemmas.AlgebraicConcordance.Integral

/-!
# The algebraic concordance group

Algebraic concordance is an equivalence relation on abstract Seifert forms.  Orthogonal sum is
well defined on the classes and makes them an abelian group, Levine's algebraic concordance group
`G`, whose zero is the class of the form on the zero module and in which the class of `-V` is the
inverse of the class of `V`.

A finitely generated free `ℤ`-module is isomorphic to some `ℤ ^ n` and isometric forms are
algebraically concordant, so the classes are taken among the forms on the modules `ℤ ^ n`.

## Main definitions

* `AbstractSeifertForm`: an abstract Seifert form on some `ℤ ^ n`.
* `AbstractSeifertForm.add`: the orthogonal sum of two abstract Seifert forms.
* `Knot.AlgebraicConcordanceGroup`: the group `G`, with `Knot.AlgebraicConcordanceGroup.mk`.
-/

open LinearMap.BilinForm

/-- An **abstract Seifert form** on the module `ℤ ^ rank`: an integer bilinear form whose skew
part is unimodular.

See more: livingston-survey-knot-concordance p.5
Convention: the module is a `ℤ ^ rank`, `rank ≥ 0`; every finitely generated free module is isomorphic to one of them, and isometric forms are algebraically concordant. -/
structure AbstractSeifertForm where
  /-- The rank of the module. -/
  rank : ℕ
  /-- The bilinear form. -/
  form : LinearMap.BilinForm ℤ (Fin rank → ℤ)
  /-- The skew part of the form is unimodular. -/
  isSeifertForm : form.IsSeifertForm

namespace AbstractSeifertForm

/-- The identification of `ℤ ^ (m + n)` with `ℤ ^ m × ℤ ^ n`. -/
def splitEquiv (m n : ℕ) : (Fin (m + n) → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) × (Fin n → ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ finSumFinEquiv ≪≫ₗ
    LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℤ ℤ

/-- The **orthogonal sum** (direct sum) `U ⊕ V` of two abstract Seifert forms: the form on
`ℤ ^ (m + n) = ℤ ^ m × ℤ ^ n` that restricts to `U` and to `V` on the two summands and pairs each
summand with the other to zero.  Its skew part is again unimodular.

See more: livingston-survey-knot-concordance p.5
Convention: the first `m` coordinates are those of `U` and the last `n` those of `V`; the other order gives an isometric form. -/
@[reducible] def add (U V : AbstractSeifertForm) : AbstractSeifertForm where
  rank := U.rank + V.rank
  form := (orthogonalSum U.form V.form).comp (splitEquiv U.rank V.rank).toLinearMap
    (splitEquiv U.rank V.rank).toLinearMap
  isSeifertForm := (U.isSeifertForm.sum V.isSeifertForm).of_isometry
    (splitEquiv U.rank V.rank).symm fun x y => by simp

/-- The form on the zero module. -/
@[reducible] def zero : AbstractSeifertForm where
  rank := 0
  form := 0
  isSeifertForm := ⟨0, Pi.basisFun ℤ (Fin 0), by simp⟩

/-- The negative of an abstract Seifert form. -/
@[reducible] def neg (U : AbstractSeifertForm) : AbstractSeifertForm where
  rank := U.rank
  form := -U.form
  isSeifertForm := U.isSeifertForm.neg

/-- Algebraic concordance is an equivalence relation on abstract Seifert forms. -/
instance setoid : Setoid AbstractSeifertForm where
  r U V := U.form.IsAlgebraicallyConcordant V.form
  iseqv :=
    ⟨fun U => IsAlgebraicallyConcordant.refl U.form, fun h => h.symm,
      fun {U V W} h₁ h₂ => h₁.trans U.isSeifertForm V.isSeifertForm W.isSeifertForm h₂⟩

/-- Orthogonal sums of concordant forms are concordant. -/
theorem add_congr {U U' V V' : AbstractSeifertForm} (hU : U ≈ U') (hV : V ≈ V') :
    add U V ≈ add U' V' :=
  IsMetabolic.of_isometry (IsAlgebraicallyConcordant.sum hU hV)
    ((splitEquiv U.rank V.rank).symm.prodCongr (splitEquiv U'.rank V'.rank).symm) fun x y => by
      simp [add]

/-- Negatives of concordant forms are concordant. -/
theorem neg_congr {U U' : AbstractSeifertForm} (hU : U ≈ U') : neg U ≈ neg U' :=
  IsAlgebraicallyConcordant.neg hU

/-- The orthogonal sum is associative up to isometry. -/
theorem add_assoc_equiv (U V W : AbstractSeifertForm) : add (add U V) W ≈ add U (add V W) :=
  IsAlgebraicallyConcordant.of_isometry
    (splitEquiv (U.rank + V.rank) W.rank ≪≫ₗ
      (splitEquiv U.rank V.rank).prodCongr (LinearEquiv.refl ℤ _) ≪≫ₗ
      LinearEquiv.prodAssoc ℤ _ _ _ ≪≫ₗ
      (LinearEquiv.refl ℤ _).prodCongr (splitEquiv V.rank W.rank).symm ≪≫ₗ
      (splitEquiv U.rank (V.rank + W.rank)).symm) fun x y => by
    simp [add, add_assoc]

/-- The orthogonal sum is commutative up to isometry. -/
theorem add_comm_equiv (U V : AbstractSeifertForm) : add U V ≈ add V U :=
  IsAlgebraicallyConcordant.of_isometry
    (splitEquiv U.rank V.rank ≪≫ₗ LinearEquiv.prodComm ℤ _ _ ≪≫ₗ
      (splitEquiv V.rank U.rank).symm) fun x y => by
    simp [add, add_comm]

/-- The form on the zero module is a neutral element up to isometry. -/
theorem zero_add_equiv (U : AbstractSeifertForm) : add zero U ≈ U :=
  IsAlgebraicallyConcordant.of_isometry
    (splitEquiv 0 U.rank ≪≫ₗ
      LinearEquiv.ofLinearMap (LinearMap.snd ℤ (Fin 0 → ℤ) (Fin U.rank → ℤ))
        (LinearMap.inr ℤ (Fin 0 → ℤ) (Fin U.rank → ℤ))
        (LinearMap.ext fun x => rfl) (LinearMap.ext fun x => Prod.ext (Subsingleton.elim _ _) rfl))
    fun x y => by
      simp [add, zero]

/-- The negative is an inverse: `-U ⊕ U` is concordant to the form on the zero module. -/
theorem neg_add_equiv (U : AbstractSeifertForm) : add (neg U) U ≈ zero :=
  (IsMetabolic.sum (IsMetabolic.neg (IsAlgebraicallyConcordant.refl U.form))
    (isMetabolic_of_subsingleton (0 : LinearMap.BilinForm ℤ (Fin 0 → ℤ)))).of_isometry
    ((splitEquiv U.rank U.rank).symm.prodCongr (LinearEquiv.refl ℤ (Fin 0 → ℤ))) fun x y => by
      simp [add, neg, zero, add_comm]

end AbstractSeifertForm

open AbstractSeifertForm

/-- **Levine's algebraic concordance group** `G` of classical knots, as a set: the classes of
abstract Seifert forms under algebraic concordance.  The operation induced by orthogonal sum is
`Knot.AlgebraicConcordanceGroup.instAddCommGroup`.

See more: livingston-survey-knot-concordance p.5
Convention: the classes are taken among forms on the modules `ℤ ^ n`, which meet every isometry class. -/
def Knot.AlgebraicConcordanceGroup : Type :=
  Quotient AbstractSeifertForm.setoid

namespace Knot.AlgebraicConcordanceGroup

/-- The class of an abstract Seifert form. -/
def mk (U : AbstractSeifertForm) : Knot.AlgebraicConcordanceGroup :=
  Quotient.mk _ U

/-- The sum of two classes is the class of the orthogonal sum. -/
local instance : Add Knot.AlgebraicConcordanceGroup :=
  ⟨Quotient.map₂ AbstractSeifertForm.add fun _ _ h₁ _ _ h₂ => add_congr h₁ h₂⟩

/-- The zero class is that of the form on the zero module. -/
local instance : Zero Knot.AlgebraicConcordanceGroup :=
  ⟨mk AbstractSeifertForm.zero⟩

/-- The opposite of the class of a form is the class of its negative. -/
local instance : Neg Knot.AlgebraicConcordanceGroup :=
  ⟨Quotient.map AbstractSeifertForm.neg fun _ _ h => neg_congr h⟩

/-- **The group structure on the algebraic concordance classes**: the sum of the classes of two
forms is the class of their orthogonal sum, the zero is the class of the form on the zero module,
and the opposite of the class of `V` is the class of `-V`.

See more: livingston-survey-knot-concordance p.5
Convention: the opposite of a class is given by the negative form, which the source leaves implicit; orthogonal sums are carried to coordinates along `ℤ ^ (m + n) = ℤ ^ m × ℤ ^ n`. -/
instance instAddCommGroup : AddCommGroup Knot.AlgebraicConcordanceGroup where
  add_assoc := by
    rintro ⟨U⟩ ⟨V⟩ ⟨W⟩
    exact Quotient.sound (add_assoc_equiv U V W)
  zero_add := by
    rintro ⟨U⟩
    exact Quotient.sound (zero_add_equiv U)
  add_zero := by
    rintro ⟨U⟩
    exact Quotient.sound (Setoid.trans (add_comm_equiv U AbstractSeifertForm.zero) (zero_add_equiv U))
  add_comm := by
    rintro ⟨U⟩ ⟨V⟩
    exact Quotient.sound (add_comm_equiv U V)
  neg_add_cancel := by
    rintro ⟨U⟩
    exact Quotient.sound (neg_add_equiv U)
  nsmul := nsmulRec
  zsmul := zsmulRec

end Knot.AlgebraicConcordanceGroup
