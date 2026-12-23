/-
Tests for L-spaces.
-/
import Canon.HeegaardFloer.LSpace
import Canon.HeegaardFloer.Hat.Sanity
import Canon.Manifold3.RationalHomologySphere.Sanity

/-!
# Tests for `HeegaardFloer.IsLSpace`

* Examples and values: the three-sphere, with one generator, and real projective three-space,
  where the dimension and the order of the first homology are both two, so an L-space need not
  have Floer homology of dimension one.
* Non-examples: the product of the circle and the two-sphere, whose first homology is infinite;
  the real line, which has no Heegaard diagram; a space all of whose Floer groups are larger
  than its first homology.
* With an atlas an L-space is a rational homology sphere, and its Floer homology is not zero.
* Being an L-space is invariant under homeomorphisms.
-/

namespace HeegaardFloer

open scoped Manifold Quaternion
open Metric

universe u

/-- The three-sphere is an L-space. -/
theorem isLSpace_sphere : IsLSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h := Manifold3.RationalHomologySphereSanity.firstHomologyOrder_of_simplyConnectedSpace
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  exact ⟨by omega, ZMod 2, inferInstance, inferInstance, isHatHomology_sphere,
    by rw [h, Module.finrank_self]⟩

section Projective

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Real projective three-space, the lens space `L(2, 1)`, is an L-space: its Floer homology has
dimension two, the order of its first homology. -/
theorem isLSpace_projectiveSpace :
    IsLSpace (Manifold3.SphereQuotient Quaternion.signSubgroup) ∧
      Manifold3.firstHomologyOrder (Manifold3.SphereQuotient Quaternion.signSubgroup) = 2 := by
  have h := Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_projectiveSpace.2.1
  exact ⟨⟨by omega, Fin 2 → ZMod 2, inferInstance, inferInstance, isHatHomology_projectiveSpace,
    by rw [h, Module.finrank_fin_fun]⟩, h⟩

end Projective

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- The product of the circle and the two-sphere is not an L-space: its first homology is
infinite. -/
theorem not_isLSpace_circle_prod_sphere :
    ¬ IsLSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h => by
  have := h.1
  rw [Manifold3.RationalHomologySphereSanity.not_isRationalHomologySphere_circle_prod_sphere.1] at this
  exact lt_irrefl 0 this

/-- The real line is not an L-space: it has no Heegaard diagram. -/
theorem not_isLSpace_real : ¬ IsLSpace ℝ := by
  rintro ⟨-, V, _, _, hV, -⟩
  exact not_isHatHomology_real hV

/-- A space all of whose Floer groups have dimension larger than the order of its first homology
is not an L-space. -/
theorem not_isLSpace_of_forall_lt
    (h : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V], IsHatHomology Y V →
      Manifold3.firstHomologyOrder Y < Module.finrank (ZMod 2) V) : ¬ IsLSpace Y := by
  rintro ⟨-, V, _, _, hV, heq⟩
  exact absurd heq (h V hV).ne'

/-- The Floer homology of an L-space is not zero: some nice diagram of it gives a group of
positive dimension. -/
theorem IsLSpace.exists_nontrivial (h : IsLSpace Y) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      IsHatHomology Y V ∧ Nontrivial V := by
  obtain ⟨hpos, V, iV, mV, hV, heq⟩ := h
  exact ⟨V, iV, mV, hV, Module.nontrivial_of_finrank_pos (R := ZMod 2) (heq ▸ hpos)⟩

/-- An L-space with an atlas is a rational homology sphere. -/
theorem IsLSpace.isRationalHomologySphere [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (h : IsLSpace Y) : Manifold3.IsRationalHomologySphere (𝓡 3) Y := by
  obtain ⟨hpos, V, _, _, hV, -⟩ := h
  exact ⟨by simp, inferInstance, hV.compactSpace, inferInstance, hV.connectedSpace,
    Nat.finite_of_card_ne_zero hpos.ne'⟩

/-- For a closed connected three-manifold with an atlas, L-spaces are the rational homology
spheres whose hat Floer homology has dimension equal to the order of the first homology. -/
theorem isLSpace_iff_isRationalHomologySphere [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] :
    IsLSpace Y ↔ Manifold3.IsRationalHomologySphere (𝓡 3) Y ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
        IsHatHomology Y V ∧ Module.finrank (ZMod 2) V = Manifold3.firstHomologyOrder Y :=
  ⟨fun h => ⟨h.isRationalHomologySphere, h.2⟩,
    fun h => ⟨Manifold3.RationalHomologySphereSanity.firstHomologyOrder_pos h.1, h.2⟩⟩

/-- L-spaces are preserved by homeomorphisms. -/
theorem IsLSpace.of_homeomorph {Z : Type u} [TopologicalSpace Z] [T2Space Z] (h : IsLSpace Y)
    (e : Y ≃ₜ Z) : IsLSpace Z := by
  obtain ⟨hpos, V, iV, mV, hV, heq⟩ := h
  rw [Manifold3.RationalHomologySphereSanity.firstHomologyOrder_eq_of_homeomorph e] at hpos heq
  exact ⟨hpos, V, iV, mV, hV.of_homeomorph e, heq⟩

end HeegaardFloer
