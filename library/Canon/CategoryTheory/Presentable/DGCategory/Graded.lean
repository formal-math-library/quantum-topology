import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Linear
import Mathlib.CategoryTheory.Shift.Pullback

universe w v u

open CategoryTheory Limits

namespace Rep

variable (k : Type u) [Field k]

/-- `Rep(𝔾_m)` at chain level: chain complexes of `ℤ`-graded `k`-vector spaces, a cochain
complex `M n` for each weight `n`; `M_{(i,n)} = (M n).X i`, differential of bidegree `(1, 0)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §13.4.1, unnumbered.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.1, unnumbered.
Catalogue: rt-def-shift-grading-functor-rep, rt-con-grading-shift-automorphism-rep. -/
abbrev GmCochain : Type (u + 1) :=
  ℤ → CochainComplex (ModuleCat.{u} k) ℤ

/-- The shift of grading `M ↦ M^shift` on `Rep(𝔾_m)`: `(M^shift)_{(i,n)} = M_{(i+2n,n)}`, the
weight-`n` piece shifted by `2n` (Mathlib's `⟦2n⟧`, no sign since `2n` is even).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §13.4.1, unnumbered.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.1, unnumbered.
Catalogue: rt-def-shift-grading-functor-rep, rt-con-grading-shift-automorphism-rep. -/
noncomputable def gradingShift : GmCochain k ≌ GmCochain k :=
  Equivalence.pi fun n => shiftEquiv (CochainComplex (ModuleCat.{u} k) ℤ) (2 * n)

end Rep

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- A *graded category*, a module category over `Rep(𝔾_m)`: a `k`-linear category with the
action of the lines `k(n)[m] ∈ Rep(𝔾_m)`, `(m, n) ∈ ℤ × ℤ`, by `k`-linear autoequivalences,
`(m, 0)` the action of `k[m]` and `(0, n)` the twist by weight `n`. Nothing identifies the action
of `k[m]` with a cohomological shift of the carrier, which has no triangulated structure here.
Convention: `k(n)[m]` is `k` in cohomological degree `-m` and `𝔾_m`-weight `+n`. The formula
(A.4) of `shift` depends on this weight sign, which Mathlib's shift convention does not fix.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.3.1, unnumbered.
Catalogue: rt-def-graded-category. -/
structure GmGradedCategory (k : Type w) [Field k] where
  /-- The underlying category. -/
  carrier : Type u
  [isCategory : Category.{v} carrier]
  [isPreadditive : Preadditive carrier]
  [isLinear : Linear k carrier]
  /-- The action `(m, n) ↦ k(n)[m] ⊗ -`. -/
  [hasShift : HasShift carrier (ℤ × ℤ)]
  [shift_additive (a : ℤ × ℤ) : (shiftFunctor carrier a).Additive]
  [shift_linear (a : ℤ × ℤ) : (shiftFunctor carrier a).Linear k]

namespace GmGradedCategory

attribute [instance] isCategory isPreadditive isLinear hasShift shift_additive shift_linear

variable {k : Type w} [Field k]

/-- The underlying category of a graded category.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.3.1, unnumbered.
Catalogue: rt-def-graded-category. -/
instance : CoeSort (GmGradedCategory.{w, v, u} k) (Type u) :=
  ⟨carrier⟩

/-- The grading shift on the lines of `Rep(𝔾_m)`: `k(n)[m]^shift = k(n)[m + 2n]`, i.e.
`(m, n) ↦ (m + 2n, n)`, with inverse `(m, n) ↦ (m - 2n, n)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.1, unnumbered.
Catalogue: rt-con-grading-shift-automorphism-rep. -/
def gradingShiftAddEquiv : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun a := (a.1 + 2 * a.2, a.2)
  invFun a := (a.1 - 2 * a.2, a.2)
  left_inv a := Prod.ext (add_sub_cancel_right a.1 (2 * a.2)) rfl
  right_inv a := Prod.ext (sub_add_cancel a.1 (2 * a.2)) rfl
  map_add' a b := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The grading shift on lines, evaluated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.1, unnumbered.
Catalogue: rt-con-grading-shift-automorphism-rep. -/
@[simp]
lemma gradingShiftAddEquiv_apply (a : ℤ × ℤ) :
    gradingShiftAddEquiv a = (a.1 + 2 * a.2, a.2) :=
  rfl

/-- The auto-equivalence (A.4) of `Rep(𝔾_m)-mod`, `C̃ ↦ C̃^shift`: the same `k`-linear category
(it commutes with the forgetful functor to DG categories), with `M ∈ Rep(𝔾_m)` acting as
`M^shift` acted on `C̃`, so `k(n)[m]` acts as `k(n)[m + 2n]`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.1, unnumbered.
Catalogue: rt-con-grading-shift-automorphism-rep. -/
def shift (C : GmGradedCategory.{w, v, u} k) : GmGradedCategory.{w, v, u} k where
  carrier := PullbackShift C.carrier gradingShiftAddEquiv.toAddMonoidHom
  isLinear := inferInstanceAs (Linear k C.carrier)
  shift_linear a := by exact C.shift_linear (gradingShiftAddEquiv.toAddMonoidHom a)

/-- The inverse of the auto-equivalence (A.4), on objects: the same `k`-linear category, with
`k(n)[m]` acting as `k(n)[m - 2n]` acted on `C̃`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.1, unnumbered.
Catalogue: rt-con-grading-shift-automorphism-rep. -/
def unshift (C : GmGradedCategory.{w, v, u} k) : GmGradedCategory.{w, v, u} k where
  carrier := PullbackShift C.carrier gradingShiftAddEquiv.symm.toAddMonoidHom
  isLinear := inferInstanceAs (Linear k C.carrier)
  shift_linear a := by exact C.shift_linear (gradingShiftAddEquiv.symm.toAddMonoidHom a)

end GmGradedCategory

end CategoryTheory

namespace SSet

open MonoidalData Simplicial

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- A DG category `C` is dualizable when it has a duality datum. A pair
`(O, C)` of `DGCat^{Mon+Mod}_cont` (`C` a left `O`-module) or of `DGCat^{Mon^op+Mod}_cont` (a right
`O`-module) lies in the full subcategory `(DGCat^{Mon+Mod}_cont)^{dualizable}`, resp.
`(DGCat^{Mon^op+Mod}_cont)^{dualizable}`, exactly when `C.IsDualizable`; on left-module pairs
this is `MonoidalDGCat.ModuleCategory.IsDualizable`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.4.2, unnumbered
(printed p. 246).
Catalogue: rt-def-dualizable-full-subcategories-dgcat-mon-mod-cont-dgcat-mon-o. -/
def DGCat.IsDualizable (C : DGCat.{w} V μ) : Prop :=
  Nonempty C.DualityDatum

/-- The full subcategory `(DGCat^{Mon+Mod}_cont)^{dualizable}`: a pair `(O, M)`, `M` a left
`O`-module category, lies in it when the underlying DG category of `M` is dualizable.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.4.2, unnumbered
(printed p. 246).
Catalogue: rt-def-dualizable-full-subcategories-dgcat-mon-mod-cont-dgcat-mon-o. -/
def MonoidalDGCat.ModuleCategory.IsDualizable {O : MonoidalDGCat.{w} V μ}
    (M : O.ModuleCategory) : Prop :=
  M.cat.IsDualizable

/-- A unit morphism `u : V → C` of a DG category `C` over `V` (for `C_{Σ^I}`, `V = SHV(Σ^I)`
and `u = u_{Σ^I}`): a functor that is `V`-linear, `u(v) ≃ v · u(𝟙_V)` naturally.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.1.2, unnumbered.
Catalogue: rt-con-internal-endomorphism-algebra-i-end-unit-object. -/
structure DGCat.UnitDatum (C : DGCat.{w} V μ) where
  /-- The unit morphism `u : V → C`. -/
  functor : V ⟶ C.carrier
  linear : ∃ H : Homotopy functor (C.action.actOn (functor.app _ μ.unit)),
    H.ComponentwiseInvertible

/-- The unit object `ω_C := u(ω)`, the image of the unit `ω` of `V` (the dualizing sheaf).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.1.2, unnumbered.
Catalogue: rt-con-internal-endomorphism-algebra-i-end-unit-object. -/
abbrev DGCat.UnitDatum.unitObject {C : DGCat.{w} V μ} (u : C.UnitDatum) : C.carrier _⦋0⦌ :=
  u.functor.app _ μ.unit

/-- The internal endomorphism algebra of the unit object `ω_C`, relative to the `V`-action:
an E1-algebra of `V` acting on `ω_C` through which every `v · ω_C → ω_C` factors;
its object is `u^R u(ω)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.1.2, unnumbered.
Catalogue: rt-con-internal-endomorphism-algebra-i-end-unit-object. -/
abbrev DGCat.UnitDatum.EndAlgebra {C : DGCat.{w} V μ} (u : C.UnitDatum) (σ : μ.SymmetricData) :
    Type _ :=
  EndomorphismAlgebra σ C u.unitObject

end SSet
