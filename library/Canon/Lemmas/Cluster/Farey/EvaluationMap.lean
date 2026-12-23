/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Variable

/-!
# Evaluations in a larger field

An evaluation of a chart followed by a homomorphism of fields is an evaluation, and its
normalised values and variables are the images of the old ones.

## Main definitions

* `Cluster.Farey.Chart.Evaluation.mapField`: the evaluation in the larger field.
-/

namespace Cluster.Farey.Chart.Evaluation

variable {D L : Type*} [Field L] {C : Chart D L} {P F F' : Type*}
  [ClusterAlgebra.CoefficientSemifield P] [Field F] [Field F'] (E : C.Evaluation P F) (φ : F →+* F')

/-- An evaluation followed by a homomorphism of fields. -/
def mapField : C.Evaluation P F' where
  coeff := (φ : F →* F').comp E.coeff
  toP := E.toP
  toF a := φ (E.toF a)
  toP_add := E.toP_add
  toP_mul := E.toP_mul
  toF_add ha hb := by rw [E.toF_add ha hb, map_add]
  toF_mul ha hb := by rw [E.toF_mul ha hb, map_mul]
  toF_ne_zero ha := (map_ne_zero φ).2 (E.toF_ne_zero ha)
  toF_mono hm := by simp [E.toF_mono hm]
  toP_x := E.toP_x

/-- The normalised values are the images. -/
@[simp]
theorem normalized_mapField (a : L) : (E.mapField φ).normalized a = φ (E.normalized a) :=
  (map_div₀ φ _ _).symm

/-- The variables are the images. -/
@[simp]
theorem clusterVar_mapField (d : D) (p q : Tagged) :
    (E.mapField φ).clusterVar d p q = φ (E.clusterVar d p q) :=
  E.normalized_mapField φ _

end Cluster.Farey.Chart.Evaluation
