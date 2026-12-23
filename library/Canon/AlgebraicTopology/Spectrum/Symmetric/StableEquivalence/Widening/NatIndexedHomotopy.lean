import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Mathlib.Analysis.InnerProductSpace.Basic

open CategoryTheory

namespace CategoryTheory.NatTrans.Widening

/-- The constant `ℕ`-diagram of spaces on the unit interval.

Catalogue: ht-def-homotopy-of-maps. -/
abbrev intervalDiagram : ℕ ⥤ TopCat.{0} := (Functor.const ℕ).obj (TopCat.of unitInterval)

/-- The endomorphism of `intervalDiagram` that is constant at `0 ∈ [0, 1]` in every degree.

Catalogue: ht-def-homotopy-of-maps. -/
def toZero : intervalDiagram ⟶ intervalDiagram :=
  (Functor.const ℕ).map (TopCat.ofHom (ContinuousMap.const _ 0))

/-- The contraction `(t, x) ↦ (1 - t) x` of `[0, 1]` to `0`, a homotopy of continuous maps from
the identity to the constant map at `0`.

Catalogue: ht-def-homotopy-of-maps. -/
def intervalHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id unitInterval) (ContinuousMap.const _ 0) where
  toFun p := ⟨(unitInterval.symm p.1 : ℝ) * p.2,
    unitInterval.mul_mem (unitInterval.symm p.1).2 p.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp

/-- The instance: the contraction of `[0, 1]`, degreewise, as a homotopy of morphisms of the
constant `ℕ`-diagram on `[0, 1]`, from the identity to the constant morphism at `0`. The index
category is `ℕ`, not `L`.
See more: Schwede, Global homotopy theory, §1.1, unnumbered (p. 11, prose, before
Definition 1.1.8).
Catalogue: ht-def-homotopy-of-maps. -/
def intervalContraction : NatTrans.Homotopy (𝟙 intervalDiagram) toZero where
  app _ := intervalHomotopy
  naturality _ _ _ _ _ := rfl

/-- The homotopy of `intervalContraction` is genuine: at time `1/2` it sends `1` to `1/2` (in degree
`0`), and its
two ends differ (the identity and the constant morphism at `0` disagree at `1`).
See more: Schwede, Global homotopy theory, §1.1, unnumbered (p. 11, prose, before
Definition 1.1.8).
Catalogue: ht-def-homotopy-of-maps. -/
theorem intervalContraction_half_one :
    (show unitInterval from intervalContraction.app 0 (⟨1 / 2, by norm_num, by norm_num⟩,
        show intervalDiagram.obj 0 from (1 : unitInterval))).1 = 1 / 2 ∧
      (𝟙 intervalDiagram : intervalDiagram ⟶ intervalDiagram) ≠ toZero := by
  refine ⟨?_, fun h => ?_⟩
  · change (1 - (1 / 2 : ℝ)) * 1 = 1 / 2
    norm_num
  · have h1 := congrArg (fun g : intervalDiagram ⟶ intervalDiagram =>
      (show unitInterval from
        (g.app 0).hom (show intervalDiagram.obj 0 from (1 : unitInterval))).1) h
    change (1 : ℝ) = 0 at h1
    norm_num at h1

/-- The assumption dropped, negated at the instance: the index category `ℕ` of
`intervalContraction` is not Schwede's `L`. Every morphism set of `ℕ` has at most one element,
while in `L` the endomorphisms of the inner product space `ℝ`, its linear isometric embeddings
into itself, are not a subsingleton (the identity and `-1` differ).
See more: Schwede, Global homotopy theory, §1.1, unnumbered (p. 11, prose, before
Definition 1.1.8).
Catalogue: ht-def-homotopy-of-maps. -/
theorem nat_index_not_L :
    (∀ m n : ℕ, Subsingleton (m ⟶ n)) ∧ ¬ Subsingleton (ℝ →ₗᵢ[ℝ] ℝ) := by
  refine ⟨fun _ _ => inferInstance, fun hs => ?_⟩
  have h := congrArg (fun g : ℝ →ₗᵢ[ℝ] ℝ => g 1)
    (hs.elim (LinearIsometry.id) (LinearIsometryEquiv.neg ℝ).toLinearIsometry)
  norm_num at h

end CategoryTheory.NatTrans.Widening
