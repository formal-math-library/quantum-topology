/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.ChernSimons.CircleLevel.WindingCocycle

/-!
# The class of the winding cocycle

The square of the winding cocycle of a bundle of circles is the cup square of a class of degree two.

## Main results

* `CircleLevel.exists_mk_windingSquare_eq_cup`: the class.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial

noncomputable section

namespace CircleLevel

variable {B : Type} [TopologicalSpace B] {EG : Type} [TopologicalSpace EG] [MulAction Circle EG]
  [ContinuousSMul Circle EG] {q : EG → B}

/-- The operators of a simplicial set of singular simplices are composites with maps of vertices. -/
theorem map_eq_restrictSimplex {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) :
    (TopCat.toSSet.obj (TopCat.of B)).map θ.op σ = restrictSimplex θ.toOrderHom σ := by
  apply ((TopCat.of B).toSSetObjEquiv (op ⦋m⦌)).injective
  rw [restrictSimplex, Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun x => rfl

/-- The square of the winding cocycle is the cup square of a class of degree two. -/
theorem exists_mk_windingSquare_eq_cup (hq : IsPrincipalBundle Circle q) :
    ∃ w : singularCohomologyB ℤ B ℤ 2,
      (Submodule.Quotient.mk (windingSquare hq) : singularCohomologyB ℤ B ℤ 4) =
        cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) w w := by
  have hw : windingNumber hq ∈ singularCocyclesB ℤ B ℤ 2 := by
    rw [singularCocyclesB, LinearMap.mem_ker]
    funext σ
    show ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) • windingNumber hq
      ((TopCat.toSSet.obj (TopCat.of B)).δ i σ) = 0
    simpa only [δ_eq_restrictSimplex, smul_eq_mul] using sum_windingNumber_eq_zero hq σ
  refine ⟨Submodule.Quotient.mk ⟨windingNumber hq, hw⟩, congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun σ => ?_))⟩
  exact congrArg₂ (· * ·)
    (congrArg (windingNumber hq) ((map_eq_restrictSimplex (frontFace 2 4) σ).trans
      (congrArg (restrictSimplex · σ) (by decide))).symm)
    (congrArg (windingNumber hq) ((map_eq_restrictSimplex (backFace 2 4) σ).trans
      (congrArg (restrictSimplex · σ) (by decide))).symm)

end CircleLevel
