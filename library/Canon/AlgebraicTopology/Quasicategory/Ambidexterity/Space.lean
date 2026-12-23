import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Basic
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem.Fibration
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

universe u

open CategoryTheory Limits Simplicial CartesianMonoidalCategory

namespace SSet

/-- `X` is a finite `(k - 2)`-type. At `k = 0`, `X` is contractible; at `k + 1`, `X` is a
Kan complex with finitely many components and every path space `P_{x,y}` is a finite
`(k - 3)`-type.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.4.1.
Catalogue: ht-def-finite-n-type. -/
def IsFiniteTypeAux : ℕ → SSet.{u} → Prop
  | 0, X => trivialFibrations (toUnit X)
  | k + 1, X => KanComplex X ∧ Finite (π₀ X) ∧
      ∀ x y : X _⦋0⦌, IsFiniteTypeAux k (pathSpace X x y)

/-- A Kan complex `X` is a *finite `n`-type* (`n ≥ -2`) if it is `n`-truncated and all its
homotopy sets `π_m(X, x)`, `m ≥ 0`, are finite. This is stated by recursion on path spaces: a
finite `(-2)`-type is contractible, and for `n ≥ -1` a finite `n`-type is a Kan complex with
finitely many components whose path spaces are finite `(n - 1)`-types.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.4.1.
Catalogue: ht-def-finite-n-type. -/
def IsFiniteNType (n : ℤ) (X : SSet.{u}) : Prop :=
  -2 ≤ n ∧ IsFiniteTypeAux (n + 2).toNat X

/-- The Kan complex underlying a vertex `s` of `S = SSet.kanComplexNerve`, the value of
the simplicial functor `s` at the single object of the thickening of `[0]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.3.4.
Catalogue: ht-def-ambidextrous-space. -/
abbrev kanComplexNerveObj (s : kanComplexNerve.{u} _⦋0⦌) : SSet.{u} :=
  (EnrichedFunctor.obj s ⟨⟨0⟩⟩).obj

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.3.4.
Catalogue: ht-def-ambidextrous-space. -/
local instance homCategoryQCatSpace (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q]

/-- A Kan complex `X` is *weakly ambidextrous* with respect to base-change data `D` for a
fibration `q` over `S`, such as the fibration of local systems in `C`
(`LocalSystemCat.proj C`), if the projection `X ⟶ *` is weakly ambidextrous
(Definition 4.1.11). That is, `X` is a Kan complex and every edge `f : s ⟶ t` of `S` with
`s ≅ X` and `t` terminal is weakly ambidextrous, so that `ν_f : f^* f_! ⟶ id` is defined.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.3.4.
Catalogue: ht-def-ambidextrous-space. -/
def IsWeaklyAmbidextrousSpace (D : BaseChange q) (X : SSet.{u}) : Prop :=
  KanComplex X ∧ ∀ ⦃s t : kanComplexNerve.{u} _⦋0⦌⦄, Nonempty (kanComplexNerveObj s ≅ X) →
    Nonempty (IsTerminal (kanComplexNerveObj t)) → ∀ f : Edge s t, D.IsWeaklyAmbidextrous f

/-- A Kan complex `X` is *ambidextrous* with respect to base-change data `D` if it is weakly
ambidextrous and, for the projection `f : X ⟶ *` (every edge `f : s ⟶ t` of `S` with `s ≅ X`
and `t` terminal), the transformation `ν_f : f^* f_! ⟶ id_{Fun(X, C)}` is the counit of an
adjunction `f^* ⊣ f_!`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.3.4.
Catalogue: ht-def-ambidextrous-space. -/
def IsAmbidextrousSpace (D : BaseChange q) (X : SSet.{u}) : Prop :=
  ∃ h : IsWeaklyAmbidextrousSpace D X, ∀ ⦃s t : kanComplexNerve.{u} _⦋0⦌⦄
    (hs : Nonempty (kanComplexNerveObj s ≅ X)) (ht : Nonempty (IsTerminal (kanComplexNerveObj t)))
    (f : Edge s t), ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push,
      A.counit = D.nu f (h.2 hs ht f)

end SSet
