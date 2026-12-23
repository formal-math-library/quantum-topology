import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

namespace GammaSegalFiniteExample

open CategoryTheory Limits Opposite Simplicial CategoryTheory.FinPointed

/-- The pushforward `f_* : (ZMod 2)^m → (ZMod 2)^n` along a pointed map `f : ⟨m⟩ → ⟨n⟩`:
`(f_* x)_j` is the sum of the `x_i` with `f(i) = j`; points sent to the basepoint are forgotten.

See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def push {a b : FinPointed} (f : a ⟶ b) (x : Fin a → ZMod 2) : Fin b → ZMod 2 :=
  fun j => ∑ i, if f.hom.toFun (some i) = some j then x i else 0

/-- The pushforward along the identity is the identity.

See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem push_id (a : FinPointed) (x : Fin a → ZMod 2) : push (𝟙 a) x = x := by
  funext j
  change (∑ i, if some i = some j then x i else 0) = x j
  simp only [Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The pushforward is functorial: `(g ∘ f)_* = g_* ∘ f_*`.

See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem push_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (x : Fin a → ZMod 2) :
    push (f ≫ g) x = push g (push f x) := by
  funext k
  change (∑ i, if g.hom.toFun (f.hom.toFun (some i)) = some k then x i else 0) =
    ∑ j, if g.hom.toFun (some j) = some k then
      (∑ i, if f.hom.toFun (some i) = some j then x i else 0) else 0
  have h1 : ∀ j : Fin b, (if g.hom.toFun (some j) = some k then
      (∑ i, if f.hom.toFun (some i) = some j then x i else 0) else 0) =
      ∑ i, (if g.hom.toFun (some j) = some k then
        (if f.hom.toFun (some i) = some j then x i else 0) else 0) := by
    intro j
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hf : f.hom.toFun (some i) with _ | j0
  · have hg : g.hom.toFun none = none := g.hom.map_point
    simp [hg]
  · rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

/-- The Γ-set of the finite commutative monoid `ZMod 2`, valued in finite types:
`⟨n⟩ ↦ (ZMod 2)ⁿ`, a pointed map acting by `push`. A Γ-object in `FintypeCat`, not in `sSet`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def zmodGammaSet : GammaObject FintypeCat.{0} where
  obj n := FintypeCat.of (Fin n → ZMod 2)
  map f := FintypeCat.homMk (push f)
  map_id a := FintypeCat.hom_ext _ _ fun x => push_id a x
  map_comp f g := FintypeCat.hom_ext _ _ fun x => push_comp f g x

/-- The multiplication of the Γ-set of `ZMod 2` adds: `(1, 1, 1) ↦ 1`, in `FintypeCat`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem zmodGammaSet_multiplication_three :
    zmodGammaSet.multiplication 3 (![1, 1, 1] : Fin 3 → ZMod 2) = (![1] : Fin 1 → ZMod 2) := by
  funext j
  fin_cases j
  change push (fold 3) ![1, 1, 1] 0 = 1
  simp only [push, fold, ofPartial, InducedCategory.homMk_hom, Option.bind_some,
    Fin.sum_univ_three, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  decide

/-- The multiplication of the Γ-set of `ZMod 2` sends `(1, 1)` to `0`: the monoid is not `ℕ`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem zmodGammaSet_multiplication_two :
    zmodGammaSet.multiplication 2 (![1, 1] : Fin 2 → ZMod 2) = (![0] : Fin 1 → ZMod 2) := by
  funext j
  fin_cases j
  change push (fold 2) ![1, 1] 0 = 0
  simp only [push, fold, ofPartial, InducedCategory.homMk_hom, Option.bind_some,
    Fin.sum_univ_two, if_true, Matrix.cons_val_zero, Matrix.cons_val_one]
  decide

/-- The `i`-th component of the Segal map `δ_⟨3⟩` of the Γ-set of `ZMod 2`, in the finite
product of `FintypeCat`, picks the `i`-th entry: on `(0, 1, 1)` the components `0` and `1` are
`0` and `1`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem zmodGammaSet_segalMap_three :
    (zmodGammaSet.segalMap 3 ≫ Pi.π _ 0) (![0, 1, 1] : Fin 3 → ZMod 2) =
        (![0] : Fin 1 → ZMod 2) ∧
      (zmodGammaSet.segalMap 3 ≫ Pi.π _ 1) (![0, 1, 1] : Fin 3 → ZMod 2) =
        (![1] : Fin 1 → ZMod 2) := by
  simp only [GammaObject.segalMap, Pi.lift_π]
  constructor
  · funext j
    fin_cases j
    change push (proj 3 0) ![0, 1, 1] 0 = 0
    simp only [push, proj, ofPartial, InducedCategory.homMk_hom, Option.bind_some,
      Fin.sum_univ_three]
    decide
  · funext j
    fin_cases j
    change push (proj 3 1) ![0, 1, 1] 0 = 1
    simp only [push, proj, ofPartial, InducedCategory.homMk_hom, Option.bind_some,
      Fin.sum_univ_three]
    decide

/-- The zigzag of the Γ-set of `ZMod 2` is a span in `FintypeCat` whose right leg is the
multiplication and whose left leg is the Segal map.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem zmodGammaSet_multiplicativeZigzag_legs (l : ℕ) :
    (zmodGammaSet.multiplicativeZigzag l).map WalkingSpan.Hom.snd =
        zmodGammaSet.multiplication l ∧
      (zmodGammaSet.multiplicativeZigzag l).map WalkingSpan.Hom.fst =
        zmodGammaSet.segalMap l :=
  ⟨rfl, rfl⟩

/-- The discrete simplicial set on `ℕ` has infinitely many vertices, so infinitely many maps
from `Δ[0]`.

See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem infinite_hom_stdSimplex_const :
    Infinite (Δ[0] ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj ℕ : SSet.{0})) :=
  Infinite.of_injective (fun n : ℕ => (SSet.yonedaEquiv
      (X := (Functor.const SimplexCategoryᵒᵖ).obj ℕ) (n := ⦋0⦌)).symm n)
    (SSet.yonedaEquiv (X := (Functor.const SimplexCategoryᵒᵖ).obj ℕ) (n := ⦋0⦌)).symm.injective

/-- The category `FintypeCat` of the instance is not `sSet`, not even up to equivalence: the
assumption of the source that the Γ-object takes values in simplicial sets fails. Every hom-set
of `FintypeCat` is finite, while `Δ[0] ⟶ ℕ` (discrete) is infinite in `sSet`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem not_nonempty_equivalence_sSet : ¬ Nonempty (FintypeCat.{0} ≌ SSet.{0}) := by
  rintro ⟨e⟩
  have : Infinite (Δ[0] ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj ℕ : SSet.{0})) :=
    infinite_hom_stdSimplex_const
  have : Finite (Δ[0] ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj ℕ : SSet.{0})) :=
    Finite.of_injective _ e.inverse.map_injective
  exact not_finite (Δ[0] ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj ℕ : SSet.{0}))

/-- The printed case given back: the Γ-set of `ZMod 2` made a levelwise discrete Γ-space.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def zmodGammaSpace : GammaObject SSet.{0} :=
  zmodGammaSet ⋙ FintypeCat.incl ⋙ Functor.const SimplexCategoryᵒᵖ

/-- In the printed regime (values in `sSet`), the multiplication of the discrete Γ-space of
`ZMod 2` still sends `(1, 1, 1)` to `1`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2, pdf p. 7.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
theorem zmodGammaSpace_multiplication_three :
    (zmodGammaSpace.multiplication 3).app (op ⦋0⦌) (![1, 1, 1] : Fin 3 → ZMod 2) =
      (![1] : Fin 1 → ZMod 2) :=
  zmodGammaSet_multiplication_three

end GammaSegalFiniteExample
