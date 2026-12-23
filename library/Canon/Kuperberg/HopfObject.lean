/-
Kuperberg's rule for a Hopf object of a symmetric monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Kuperberg's rule for Hopf objects

Kuperberg states his invariant of framed 3-manifolds for a Hopf object `H` of a symmetric
monoidal category: an object with a product `μ`, a unit `η`, a coproduct `Δ`, a counit `ε` and an
antipode `𝒮` (Mathlib's `CategoryTheory.HopfObj`). The vectors of `H` are the morphisms
`𝟙_ C ⟶ H`, the linear forms on `H` the morphisms `H ⟶ 𝟙_ C`.

This file carries the algebra of the rule to that setting.

* `Kuperberg.Integrals H` is a system of a right and a left integral on `H` and of a right and a
  left cointegral in `H`, with the three normalisations of the source.
* From the right integral `μ_R` and the right cointegral `e_R` come the phase element
  `a = (id ⊗ μ_R) ∘ Δ ∘ e_R`, the dual phase element `α = μ_R ∘ μ ∘ (id ⊗ e_R)`, the twisted
  integrals `μ_R ∘ μ ∘ (id ⊗ aᵐ)`, the twisted cointegrals `(id ⊗ αᵐ) ∘ Δ ∘ e_R` and the tilt
  `T = 𝒮⁻² ∘ Ad*_α`.
* `Kuperberg.Integrals.IsDiagramValue.contraction P lower upper n t` is the endomorphism of the
  unit object which the rule attaches to the code of a framed Heegaard diagram: a twisted
  cointegral followed by an iterated coproduct for every lower circle, `𝒮ⁿ ∘ Tᵗ` for every
  crossing, an iterated product followed by a twisted integral for every upper circle, all
  composed along the crossings, with the symmetry of the category wherever two tensor factors
  change places. The scalar of a framed diagram (`Kuperberg.Integrals.IsDiagramValue`) is read
  from it.

The composite runs from the unit object through a tensor power of `H` and back. No duals are
needed for it: the lower circles only emit factors of `H` and the upper circles only absorb
them.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section TensorPowers

/-- The `n`-th tensor power `H ⊗ (H ⊗ (⋯ ⊗ (H ⊗ 𝟙_ C)))` of the object `H`, bracketed to the
right and ending in the unit object; the power `0` is the unit object. -/
def tensorPow (H : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => H ⊗ tensorPow H n

/-- The `n`-fold coproduct `H ⟶ H ⊗ (H ⊗ ⋯)` of a comonoid object: the counit for `n = 0`, and
for `n + 1` the coproduct followed by the `n`-fold coproduct of the second factor. In Sweedler
notation it sends `x` to `x₁ ⊗ x₂ ⊗ ⋯ ⊗ xₙ`. -/
def comulPow (H : C) [ComonObj H] : (n : ℕ) → (H ⟶ tensorPow H n)
  | 0 => ε
  | n + 1 => Δ ≫ H ◁ comulPow H n

/-- The `n`-fold product `H ⊗ (H ⊗ ⋯) ⟶ H` of a monoid object: the unit for `n = 0`, and for
`n + 1` the product of the first factor with the `n`-fold product of the others. It sends
`x₁ ⊗ x₂ ⊗ ⋯ ⊗ xₙ` to `x₁ x₂ ⋯ xₙ`. -/
def mulPow (H : C) [MonObj H] : (n : ℕ) → (tensorPow H n ⟶ H)
  | 0 => η
  | n + 1 => H ◁ mulPow H n ≫ μ

/-- The tensor product `f x₁ ⊗ f x₂ ⊗ ⋯` of the endomorphisms attached to the entries of a
list, on the tensor power of `H` with one factor for each entry. -/
def tensorMap {X : Type w} (H : C) (f : X → (H ⟶ H)) :
    (l : List X) → (tensorPow H l.length ⟶ tensorPow H l.length)
  | [] => 𝟙 _
  | x :: l => f x ⊗ₘ tensorMap H f l

/-- The isomorphism which joins two tensor powers of `H`, with one factor for each entry of the
lists `l₁` and `l₂`, to the tensor power with one factor for each entry of `l₁ ++ l₂`; it only
moves brackets and unit objects. -/
def tensorPowAppend {X : Type w} (H : C) : (l₁ l₂ : List X) →
    (tensorPow H l₁.length ⊗ tensorPow H l₂.length ≅ tensorPow H (l₁ ++ l₂).length)
  | [], l₂ => λ_ (tensorPow H l₂.length)
  | _ :: l₁, l₂ =>
    α_ H (tensorPow H l₁.length) (tensorPow H l₂.length) ≪≫
      whiskerLeftIso H (tensorPowAppend H l₁ l₂)

variable [SymmetricCategory C]

/-- The symmetry of the category on the factors `i` and `i + 1` of the `n`-th tensor power of
`H`, the factors being counted from `0`; the identity when the power has no factor `i + 1`. -/
def swap (H : C) : (n i : ℕ) → (tensorPow H n ⟶ tensorPow H n)
  | n + 2, 0 =>
    (α_ H H (tensorPow H n)).inv ≫ (β_ H H).hom ▷ tensorPow H n ≫ (α_ H H (tensorPow H n)).hom
  | n + 1, i + 1 => H ◁ swap H n i
  | _, _ => 𝟙 _

/-- The composite of the symmetries `swap H n i` for the entries `i` of a list, the first entry
acting first. -/
def swapWord (H : C) (n : ℕ) : List ℕ → (tensorPow H n ⟶ tensorPow H n)
  | [] => 𝟙 _
  | i :: w => swap H n i ≫ swapWord H n w

/-- A list of exchanges of neighbours which rearranges the list `cur` into the list `target`,
when `cur` occupies the places `j, j + 1, …` of a longer list: for the first entry `y` of
`target`, standing at the place `i` of `cur`, the exchanges at `j + i - 1, …, j + 1, j` bring
`y` to the front of `cur`; the rest of `cur`, in its old order, is then rearranged into the
rest of `target` in the same way. -/
def sortWord {X : Type w} [DecidableEq X] : List X → List X → ℕ → List ℕ
  | _, [], _ => []
  | cur, y :: target, j =>
    ((List.range (cur.idxOf y)).reverse.map (· + j)) ++ sortWord (cur.erase y) target (j + 1)

end TensorPowers

section Elements

/-- The `n`-th power `x ⋯ x` of a vector `x : 𝟙_ C ⟶ H` of a monoid object; the power `0` is
the unit. -/
def elementPow {H : C} [MonObj H] (x : 𝟙_ C ⟶ H) : ℕ → (𝟙_ C ⟶ H)
  | 0 => η
  | n + 1 => (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ elementPow x n) ≫ μ

/-- The `n`-th convolution power of a form `f : H ⟶ 𝟙_ C` on a comonoid object, which sends
`x` to `f(x₁) f(x₂) ⋯ f(xₙ)`; the power `0` is the counit. -/
def formPow {H : C} [ComonObj H] (f : H ⟶ 𝟙_ C) : ℕ → (H ⟶ 𝟙_ C)
  | 0 => ε
  | n + 1 => Δ ≫ (f ⊗ₘ formPow f n) ≫ (λ_ (𝟙_ C)).hom

/-- The endomorphism `x ↦ f(x₁) x₂ g(x₃)` of a comonoid object attached to two forms `f` and
`g`. For a form `f` which respects products and its convolution inverse `g = f ∘ 𝒮` this is the
coadjoint action `Ad*_f`. -/
def coadjointEnd {H : C} [ComonObj H] (f g : H ⟶ 𝟙_ C) : End H :=
  Δ ≫ H ◁ g ≫ (ρ_ H).hom ≫ Δ ≫ f ▷ H ≫ (λ_ H).hom

/-- The integer powers of an endomorphism `f` in a preadditive category: `fⁿ` for `n ≥ 0`, and
for `n < 0` the power `-n` of the inverse of `f`, which is replaced by `0` when `f` is not
invertible. -/
noncomputable def endZPow [Preadditive C] {Y : C} (f : End Y) : ℤ → End Y
  | Int.ofNat n => f ^ n
  | Int.negSucc n => Ring.inverse f ^ (n + 1)

end Elements

variable [SymmetricCategory C]

/-- A *system of integrals* of the Hopf object `H`, as Kuperberg's rule takes it: a right
integral `μ_R` and a left integral `μ_L` on `H`, which are morphisms `H ⟶ 𝟙_ C`, and a right
cointegral `e_R` and a left cointegral `e_L` in `H`, which are morphisms `𝟙_ C ⟶ H`, such that
`μ_R ∘ e_R`, `μ_R ∘ e_L` and `μ_L ∘ e_R` are the identity of the unit object.

In Sweedler notation the four laws read `μ_R(x₁) x₂ = μ_R(x) 1`, `x₁ μ_L(x₂) = μ_L(x) 1`,
`e_R x = ε(x) e_R` and `x e_L = ε(x) e_L`, as for Hopf algebras in `Hopf.IsRightIntegralOn` and
`Hopf.IsRightIntegral`.

The category `C` is symmetric monoidal. The source's standing setting also gives it duals and a
pivotal isomorphism (p. 17), and the same page admits categories without them for acyclic
diagrams, as all seven equations here are. So that hypothesis is dropped: on a pivotal symmetric
category this is the source's notion, and there `μ_R ∘ e_R = 1` says that the endomorphism
`e_R ∘ μ_R` of `H` has the trace `1` (`Kuperberg.Integrals.leftTrace_rightIntegral_comp`).

See more: kuperberg-noninvolutory-hopf p.20
See more: kuperberg-noninvolutory-hopf p.30
See more: kuperberg-noninvolutory-hopf p.17
Convention: the pivotal hypothesis on the symmetric category is dropped, a generalisation which p.17 allows for acyclic equations; integrals go from `H` to the unit object, cointegrals back; a right integral absorbs the first factor of the coproduct, a right cointegral a factor on its right. -/
structure Integrals (H : C) [HopfObj H] where
  /-- The right integral `μ_R` on `H`. -/
  rightIntegral : H ⟶ 𝟙_ C
  /-- The left integral `μ_L` on `H`. -/
  leftIntegral : H ⟶ 𝟙_ C
  /-- The right cointegral `e_R` in `H`. -/
  rightCointegral : 𝟙_ C ⟶ H
  /-- The left cointegral `e_L` in `H`. -/
  leftCointegral : 𝟙_ C ⟶ H
  /-- `μ_R` is a right integral: `(μ_R ⊗ id) ∘ Δ = η ∘ μ_R`. -/
  comul_rightIntegral : Δ ≫ rightIntegral ▷ H ≫ (λ_ H).hom = rightIntegral ≫ η
  /-- `μ_L` is a left integral: `(id ⊗ μ_L) ∘ Δ = η ∘ μ_L`. -/
  comul_leftIntegral : Δ ≫ H ◁ leftIntegral ≫ (ρ_ H).hom = leftIntegral ≫ η
  /-- `e_R` is a right cointegral: `μ ∘ (e_R ⊗ id) = e_R ∘ ε`. -/
  rightCointegral_mul : (λ_ H).inv ≫ rightCointegral ▷ H ≫ μ = ε ≫ rightCointegral
  /-- `e_L` is a left cointegral: `μ ∘ (id ⊗ e_L) = e_L ∘ ε`. -/
  leftCointegral_mul : (ρ_ H).inv ≫ H ◁ leftCointegral ≫ μ = ε ≫ leftCointegral
  /-- The normalisation `μ_R ∘ e_R = 1`. -/
  rightCointegral_rightIntegral : rightCointegral ≫ rightIntegral = 𝟙 (𝟙_ C)
  /-- The normalisation `μ_R ∘ e_L = 1`. -/
  leftCointegral_rightIntegral : leftCointegral ≫ rightIntegral = 𝟙 (𝟙_ C)
  /-- The normalisation `μ_L ∘ e_R = 1`. -/
  rightCointegral_leftIntegral : rightCointegral ≫ leftIntegral = 𝟙 (𝟙_ C)

namespace Integrals

variable {H : C} [HopfObj H] (P : Integrals H)

/-- The phase element `a = (id ⊗ μ_R) ∘ Δ ∘ e_R` of a Hopf object with a system of integrals:
in Sweedler notation, `a = e₁ μ_R(e₂)` for `e = e_R`. -/
def phase : 𝟙_ C ⟶ H :=
  P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral ≫ (ρ_ H).hom

/-- The dual phase element `α = μ_R ∘ μ ∘ (id ⊗ e_R)` of a Hopf object with a system of
integrals: the form `x ↦ μ_R(x e_R)`. -/
def dualPhase : H ⟶ 𝟙_ C :=
  (ρ_ H).inv ≫ H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral

/-- The integer powers of the phase element `a`: `aᵐ` for `m ≥ 0` and the power `-m` of
`𝒮 ∘ a` for `m < 0`. -/
def phasePow : ℤ → (𝟙_ C ⟶ H)
  | Int.ofNat m => elementPow P.phase m
  | Int.negSucc m => elementPow (P.phase ≫ 𝒮) (m + 1)

/-- The integer convolution powers of the dual phase element `α`: the `m`-th power of `α` for
`m ≥ 0` and the power `-m` of `α ∘ 𝒮` for `m < 0`. -/
def dualPhasePow : ℤ → (H ⟶ 𝟙_ C)
  | Int.ofNat m => formPow P.dualPhase m
  | Int.negSucc m => formPow (𝒮 ≫ P.dualPhase) (m + 1)

/-- The twisted integral `x ↦ μ_R(x aᵐ)`, which the source writes `μ_{m - 1/2}`: the right
integral for `m = 0`. -/
def twistedIntegral (m : ℤ) : H ⟶ 𝟙_ C :=
  (ρ_ H).inv ≫ H ◁ P.phasePow m ≫ μ ≫ P.rightIntegral

/-- The twisted cointegral `e₁ αᵐ(e₂)` for `e = e_R`, which the source writes `e_{m - 1/2}`: the
right cointegral for `m = 0`. -/
def twistedCointegral (m : ℤ) : 𝟙_ C ⟶ H :=
  P.rightCointegral ≫ Δ ≫ H ◁ P.dualPhasePow m ≫ (ρ_ H).hom

variable [Preadditive C]

/-- The tilt `T = 𝒮⁻² ∘ Ad*_α` of a Hopf object with a system of integrals, where
`Ad*_α x = α(x₁) x₂ α(𝒮 x₃)`. The inverse of the antipode is taken in the ring of endomorphisms
of `H` and is `0` when the antipode is not invertible. -/
noncomputable def tilt : End H :=
  endZPow 𝒮 (-2) * coadjointEnd P.dualPhase (𝒮 ≫ P.dualPhase)

/-- The endomorphism `𝒮ⁿ ∘ Tᵗ` of a crossing, for integers `n` and `t`: the power `t` of the
tilt followed by the power `n` of the antipode. -/
noncomputable def crossing (n t : ℤ) : End H :=
  endZPow 𝒮 n * endZPow P.tilt t

/-- The morphism of the lower circles: for every circle `(m, l)` of the list the twisted
cointegral of index `m`, followed by the coproduct with one factor for each crossing of `l` and
by the endomorphism `f x` on the factor of the crossing `x`; the circles stand side by side in
the order of the list. The target is the tensor power of `H` with one factor for each crossing,
in the order in which the lists of the circles are read one after the other. -/
def lowerHom {X : Type w} (f : X → (H ⟶ H)) : (lower : List (ℤ × List X)) →
    (𝟙_ C ⟶ tensorPow H (lower.flatMap Prod.snd).length)
  | [] => 𝟙 _
  | c :: cs =>
    (λ_ (𝟙_ C)).inv ≫
      ((P.twistedCointegral c.1 ≫ comulPow H c.2.length ≫ tensorMap H f c.2) ⊗ₘ lowerHom f cs) ≫
      (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).hom

/-- The morphism of the upper circles: for every circle `(m, l)` of the list the product of the
factors of the crossings of `l`, in the order of `l`, followed by the twisted integral of index
`m`; the circles stand side by side in the order of the list. The source is the tensor power of
`H` with one factor for each crossing, in the order in which the lists of the circles are read
one after the other. -/
def upperHom {X : Type w} : (upper : List (ℤ × List X)) →
    (tensorPow H (upper.flatMap Prod.snd).length ⟶ 𝟙_ C)
  | [] => 𝟙 _
  | c :: cs =>
    (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).inv ≫
      ((mulPow H c.2.length ≫ P.twistedIntegral c.1) ⊗ₘ upperHom cs) ≫ (λ_ (𝟙_ C)).hom

/-- Kuperberg's contraction `#(D, H)` for a Hopf object `H` of a symmetric monoidal preadditive
category with a system of integrals `P`, as an endomorphism of the unit object. The framed
Heegaard diagram `D` enters through its code.

Every lower circle is a pair `(m, l)` of an integer and the list of the crossings on the circle;
it gives the twisted cointegral `e₁ αᵐ(e₂)`, the source's `e_{m - 1/2}`, followed by the
coproduct with one factor for each crossing, in the order of `l`. Every crossing `x` gives
`𝒮ⁿ ∘ Tᵗ` on its factor, with `n = n x`, `t = t x` and `T` the tilt. Every upper circle is a
pair `(m, l)`; it gives the product of the factors of its crossings, in the order of `l`,
followed by the twisted integral `x ↦ μ_R(x aᵐ)`, the source's `μ_{m - 1/2}`. The factor of
each crossing is led from its lower circle to its upper circle; where two factors change
places, the symmetry of the category is applied.

The result is an endomorphism of the unit object. It is `0` unless the lower and the upper
circles list the same crossings equally often, as the circles of a diagram do. The integer of a
circle is the half-integer of the source plus `1/2`. The integrals and cointegrals are morphisms
to and from the unit object, so the order of the circles does not enter with a sign.

In the composite, the lower circles stand side by side in the order of the list `lower`, and so
do the upper circles; the factors are rearranged between the two by exchanges of neighbours
(`Kuperberg.sortWord`), each of which is the symmetry of the category. When no crossing stands
twice on the lower circles, the result does not depend on the order of the two lists
(`Kuperberg.Integrals.contraction_perm`). -/
noncomputable def IsDiagramValue.contraction {X : Type w} [DecidableEq X]
    (lower upper : List (ℤ × List X)) (n t : X → ℤ) : End (𝟙_ C) :=
  if h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd) then
    P.lowerHom (fun x => P.crossing (n x) (t x)) lower ≫
      swapWord H _ (sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0) ≫
      eqToHom (congrArg (tensorPow H) h.length_eq) ≫ P.upperHom upper
  else 0

end Integrals

end Kuperberg
