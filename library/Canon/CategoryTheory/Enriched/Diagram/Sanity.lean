import Canon.CategoryTheory.Enriched.Diagram
import Canon.Lemmas.CategoryTheory.MonoidTopEnriched
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for `TopEnrichedDiagram`

The running example is the one of the source: a continuous action of a topological monoid `M`
on a space is an enriched diagram over the one-object topological category of `M`.
-/

namespace CategoryTheory.TopEnrichedDiagram

universe v u

open MonoidalCategory

section General

variable {I : Type u} [EnrichedCategory TopCat.{v} I] (D : TopEnrichedDiagram I)

/-- The identity of `i` acts as the identity of `X i`, on points. -/
theorem act_eId_apply (i : I) (x : D.obj i) :
    (D.act i i).hom ((eId TopCat i).hom PUnit.unit, x) = x :=
  congrArg (fun φ => φ.hom (PUnit.unit, x)) (D.act_id i)

/-- Acting by the composite of `g : i → j` and `f : j → k` is acting by `g`, then by `f`, on
points. -/
theorem act_eComp_apply (i j k : I) (g : (i ⟶[TopCat.{v}] j : TopCat.{v}))
    (f : (j ⟶[TopCat.{v}] k : TopCat.{v})) (x : D.obj i) :
    (D.act i k).hom ((eComp TopCat i j k).hom (g, f), x) =
      (D.act j k).hom (f, (D.act i j).hom (g, x)) :=
  congrArg (fun φ => φ.hom ((g, f), x)) (D.act_comp i j k)

/-- The structure maps in the form of the source: for objects `i`, `j` a continuous map from
the space of morphisms `I(i, j)` to the space of continuous maps `X i → X j` with the
compact-open topology. -/
def curried (i j : I) : C((i ⟶[TopCat.{v}] j : TopCat.{v}), C(D.obj i, D.obj j)) :=
  (D.act i j).hom.curry

/-- The curried structure map sends the identity of `i` to the identity map of `X i`. -/
theorem curried_eId (i : I) :
    D.curried i i ((eId TopCat i).hom PUnit.unit) = ContinuousMap.id (D.obj i) :=
  ContinuousMap.ext fun x => D.act_eId_apply i x

/-- The curried structure maps respect composition: the composite of `g : i → j` and
`f : j → k` goes to the composite of the maps of `g` and of `f`. -/
theorem curried_eComp (i j k : I) (g : (i ⟶[TopCat.{v}] j : TopCat.{v}))
    (f : (j ⟶[TopCat.{v}] k : TopCat.{v})) :
    D.curried i k ((eComp TopCat i j k).hom (g, f)) = (D.curried j k f).comp (D.curried i j g) :=
  ContinuousMap.ext fun x => D.act_eComp_apply i j k g f x

end General

section Monoid

variable (M : Type v) [Monoid M] [TopologicalSpace M] [ContinuousMul M]

/-- A continuous action of a topological monoid `M` on a space `X` is an enriched diagram over
the one-object topological category of `M`, with value `X` and structure map `(m, x) ↦ m • x`. -/
def ofMulAction (X : Type v) [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] :
    TopEnrichedDiagram (TopSingleObj M) :=
  { obj := fun _ => TopCat.of X
    act := fun _ _ => TopCat.ofHom ⟨fun p => (p.1 : M) • (p.2 : X), by fun_prop⟩
    act_id := fun _ => by
      ext ⟨_, (x : X)⟩
      exact one_smul M x
    act_comp := fun _ _ _ => by
      ext ⟨⟨(g : M), (f : M)⟩, (x : X)⟩
      exact mul_smul f g x }

/-- The structure map of the diagram of an action is the action. -/
theorem ofMulAction_act_apply (X : Type v) [TopologicalSpace X] [MulAction M X]
    [ContinuousSMul M X] (m : M) (x : X) :
    ((ofMulAction M X).act TopSingleObj.star TopSingleObj.star).hom (m, x) = m • x :=
  rfl

variable {M}

/-- In an enriched diagram over the one-object topological category of `M`, the unit of `M`
acts as the identity. -/
theorem act_one (D : TopEnrichedDiagram (TopSingleObj M))
    (x : D.obj TopSingleObj.star) : (D.act TopSingleObj.star TopSingleObj.star).hom ((1 : M), x) = x :=
  D.act_eId_apply TopSingleObj.star x

/-- In an enriched diagram over the one-object topological category of `M`, a product `m * n`
acts as `n` followed by `m`. -/
theorem act_mul (D : TopEnrichedDiagram (TopSingleObj M)) (m n : M)
    (x : D.obj TopSingleObj.star) :
    (D.act TopSingleObj.star TopSingleObj.star).hom ((m * n : M), x) =
      (D.act TopSingleObj.star TopSingleObj.star).hom (m, (D.act TopSingleObj.star TopSingleObj.star).hom (n, x)) :=
  D.act_eComp_apply TopSingleObj.star TopSingleObj.star TopSingleObj.star n m x

/-- In an enriched diagram over the one-object topological category of `M`, the structure map
is jointly continuous on `M × X`. -/
theorem continuous_act (D : TopEnrichedDiagram (TopSingleObj M)) :
    Continuous fun p : M × D.obj TopSingleObj.star => (D.act TopSingleObj.star TopSingleObj.star).hom p :=
  (D.act TopSingleObj.star TopSingleObj.star).hom.continuous

end Monoid

/-- The multiplicative monoid of the real numbers acts on the real line by multiplication; in
this diagram `2` sends `3` to `6`. -/
theorem ofMulAction_real_two_three :
    @Eq ℝ (((ofMulAction ℝ ℝ).act TopSingleObj.star TopSingleObj.star).hom ((2 : ℝ), (3 : ℝ)))
      6 := by
  show (2 : ℝ) • (3 : ℝ) = 6
  norm_num

/-- The rule "`0` acts as the zero map and every other real number as the identity" is an action
of the multiplicative monoid of the real numbers on the real line by continuous maps, but it is
not jointly continuous: no enriched diagram over the one-object topological category of `ℝ` has
the real line as its value and this rule as its structure map. -/
theorem not_exists_act_eq_ite :
    ¬ ∃ (D : TopEnrichedDiagram (TopSingleObj ℝ))
        (h : D.obj TopSingleObj.star ≃ₜ ℝ), ∀ m x : ℝ,
          h ((D.act TopSingleObj.star TopSingleObj.star).hom (m, h.symm x)) = if m = 0 then 0 else x := by
  rintro ⟨D, h, hD⟩
  have hc : Continuous fun m : ℝ => h ((D.act TopSingleObj.star TopSingleObj.star).hom (m, h.symm 1)) :=
    h.continuous.comp ((continuous_act D).comp (Continuous.prodMk continuous_id continuous_const))
  have hf : (fun m : ℝ => h ((D.act TopSingleObj.star TopSingleObj.star).hom (m, h.symm 1))) =
      fun m : ℝ => if m = 0 then (0 : ℝ) else 1 := funext fun m => hD m 1
  rw [hf] at hc
  have h1 : IsOpen ((fun m : ℝ => if m = 0 then (0 : ℝ) else 1) ⁻¹' Set.Iio (1 / 2)) :=
    hc.isOpen_preimage _ isOpen_Iio
  have h2 : (fun m : ℝ => if m = 0 then (0 : ℝ) else 1) ⁻¹' Set.Iio (1 / 2) = {0} := by
    ext m
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, if_false, iff_false, not_lt]
      norm_num
  rw [h2] at h1
  have h3 : (0 : ℝ) ∈ interior ({0} : Set ℝ) := by rw [h1.interior_eq]; rfl
  rw [interior_singleton] at h3
  exact h3

end CategoryTheory.TopEnrichedDiagram
