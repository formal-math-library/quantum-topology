/-
The half-planes and the quadrant are homeomorphic to the closed half-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The orthants of the plane

The subset of the plane `ℝ²` where the coordinates in a set `σ` are nonnegative is homeomorphic
to the plane when `σ` is empty and to the closed half-space `EuclideanHalfSpace 2` otherwise:
for the quadrant, by the fold `(x, y) ↦ (min x y, x - y)`.  It is also one of the models
`ℝ≥0^k × ℝ^l` with `k + l = 2` of the surfaces with corners.
-/

open Set Topology
open scoped NNReal

namespace FactorizationHomology

/-- The two coordinates of the plane `ℝ²`. -/
noncomputable def euclideanTwoHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans (Homeomorph.piFinTwo fun _ => ℝ)

/-- The homeomorphism `euclideanTwoHomeo` sends a point `y` of the plane to the pair `(y 0, y 1)` of
its coordinates. -/
theorem euclideanTwoHomeo_apply (y : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoHomeo y = (y 0, y 1) :=
  rfl

/-- The fold of the quadrant onto the half-plane: `(x, y) ↦ (min x y, x - y)`, with inverse
`(u, v) ↦ (u + max v 0, u + max (-v) 0)`. -/
noncomputable def quadrantFold :
    {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2} ≃ₜ {p : ℝ × ℝ // 0 ≤ p.1} where
  toFun p := ⟨(min p.1.1 p.1.2, p.1.1 - p.1.2), le_min p.2.1 p.2.2⟩
  invFun q := ⟨(q.1.1 + max q.1.2 0, q.1.1 + max (-q.1.2) 0),
    add_nonneg q.2 (le_max_right _ _), add_nonneg q.2 (le_max_right _ _)⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, hx, hy⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change min x y + max (x - y) 0 = x
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_left (by linarith)]
        ring
    · change min x y + max (-(x - y)) 0 = y
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
        ring
  right_inv := by
    rintro ⟨⟨u, v⟩, hu⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change min (u + max v 0) (u + max (-v) 0) = u
      rcases le_total v 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
    · change u + max v 0 - (u + max (-v) 0) = v
      rcases le_total v 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The closed half-space of the plane in the two coordinates: the first is nonnegative. -/
noncomputable def euclideanHalfSpaceTwoHomeo : EuclideanHalfSpace 2 ≃ₜ {p : ℝ × ℝ // 0 ≤ p.1} :=
  euclideanTwoHomeo.subtype fun _ => Iff.rfl

/-- The subset of the plane where the coordinates in a set `σ` are nonnegative is homeomorphic
to the plane, when `σ` is empty, or to the closed half-space. -/
theorem nonempty_orthant_homeomorph (σ : Finset (Fin 2)) :
    Nonempty ({y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i} ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
      Nonempty ({y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i} ≃ₜ EuclideanHalfSpace 2) := by
  have h : σ = ∅ ∨ σ = {0} ∨ σ = {1} ∨ σ = {0, 1} := by
    revert σ
    decide
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨(Homeomorph.setCongr (eq_univ_of_forall fun y i hi =>
      absurd hi (Finset.notMem_empty i))).trans (Homeomorph.Set.univ _)⟩
  · exact Or.inr ⟨(Homeomorph.refl (EuclideanSpace ℝ (Fin 2))).subtype fun y => by simp⟩
  · refine Or.inr ⟨((euclideanTwoHomeo.trans (Homeomorph.prodComm ℝ ℝ)).subtype
      (q := fun p : ℝ × ℝ => 0 ≤ p.1) fun y => ?_).trans euclideanHalfSpaceTwoHomeo.symm⟩
    simp [euclideanTwoHomeo_apply]
  · refine Or.inr ⟨((euclideanTwoHomeo.subtype
      (q := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ 0 ≤ p.2) fun y => ?_).trans quadrantFold).trans
        euclideanHalfSpaceTwoHomeo.symm⟩
    simp [euclideanTwoHomeo_apply]

/-- The closed half-plane of the pairs with nonnegative first coordinate is `ℝ≥0 × ℝ`. -/
noncomputable def halfPlaneHomeo : {p : ℝ × ℝ // 0 ≤ p.1} ≃ₜ ℝ≥0 × ℝ where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) _

/-- The closed quadrant of the pairs with nonnegative coordinates is `ℝ≥0 × ℝ≥0`. -/
noncomputable def quadrantHomeo : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2} ≃ₜ ℝ≥0 × ℝ≥0 where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun q := ⟨(q.1, q.2), q.1.2, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) _

/-- The subset of the plane where the coordinates in a set `σ` are nonnegative is homeomorphic
to a model `ℝ≥0^k × ℝ^l` with `k + l = 2`: the plane, the half-plane or the quadrant. -/
theorem exists_orthant_homeomorph_model (σ : Finset (Fin 2)) :
    ∃ k l : ℕ, k + l = 2 ∧ Nonempty ({y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i} ≃ₜ
      (Fin k → ℝ≥0) × (Fin l → ℝ)) := by
  have h : σ = ∅ ∨ σ = {0} ∨ σ = {1} ∨ σ = {0, 1} := by
    revert σ
    decide
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0, 2, rfl, ⟨((Homeomorph.setCongr (eq_univ_of_forall fun y i hi =>
      absurd hi (Finset.notMem_empty i))).trans (Homeomorph.Set.univ _)).trans
        ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
          (Homeomorph.uniqueProd (Fin 0 → ℝ≥0) (Fin 2 → ℝ)).symm)⟩⟩
  · refine ⟨1, 1, rfl, ⟨((euclideanTwoHomeo.subtype
      (q := fun p : ℝ × ℝ => 0 ≤ p.1) fun y => ?_).trans halfPlaneHomeo).trans
        ((Homeomorph.funUnique (Fin 1) ℝ≥0).symm.prodCongr (Homeomorph.funUnique (Fin 1) ℝ).symm)⟩⟩
    simp [euclideanTwoHomeo_apply]
  · refine ⟨1, 1, rfl, ⟨(((euclideanTwoHomeo.trans (Homeomorph.prodComm ℝ ℝ)).subtype
      (q := fun p : ℝ × ℝ => 0 ≤ p.1) fun y => ?_).trans halfPlaneHomeo).trans
        ((Homeomorph.funUnique (Fin 1) ℝ≥0).symm.prodCongr (Homeomorph.funUnique (Fin 1) ℝ).symm)⟩⟩
    simp [euclideanTwoHomeo_apply]
  · refine ⟨2, 0, rfl, ⟨((euclideanTwoHomeo.subtype
      (q := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ 0 ≤ p.2) fun y => ?_).trans quadrantHomeo).trans
        ((Homeomorph.piFinTwo fun _ => ℝ≥0).symm.trans
          (Homeomorph.prodUnique (Fin 2 → ℝ≥0) (Fin 0 → ℝ)).symm)⟩⟩
    simp [euclideanTwoHomeo_apply]

end FactorizationHomology
