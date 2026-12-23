import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson

open Set Metric

noncomputable section

namespace SmallClusterWidening

/-- The south pole `(0, …, 0, -1)` of `S^4`, a point other than `∞`.

Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
def southPole : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  ⟨-EuclideanSpace.single (Fin.last 4) 1, by
    simp only [mem_sphere_iff_norm, sub_zero, norm_neg, PiLp.norm_single, norm_one]⟩

/-- The south pole is not the point `∞`.

Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem southPole_ne_northPole : southPole ≠ EuclideanSpace.northPole 4 := by
  intro h
  have h' := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 =>
    (x : EuclideanSpace ℝ (Fin 5)) (Fin.last 4)) h
  simp [southPole, EuclideanSpace.northPole] at h'
  norm_num at h'

/-- The configuration of `C_1(S^4, ∞)` with its one point at the south pole.

Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
def southConfiguration : SphereConfigurationSpace 4 1 :=
  ⟨fun _ => ⟨southPole, southPole_ne_northPole⟩, fun a b _ => Subsingleton.elim a b⟩

/-- The interior point of `C̄_1(S^4, ∞)` of the south configuration.

Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
def interiorPoint : SphereConfigurationSpace.FultonMacPherson 4 1 :=
  ⟨SphereConfigurationSpace.fmCoord (SphereConfigurationSpace.withInfty southConfiguration),
    subset_closure ⟨southConfiguration, rfl⟩⟩

/-- At `n = 1` positions `(x_1, ∞)` that do not collide meet the condition of the anomalous face
`∂_{1}`: the block `{1}` has one element, so the condition is injectivity.

Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem anomalous_condition_of_injective {X : Type*} {x : Option (Fin 1) → X}
    (hx : Function.Injective x) (i j : Option (Fin 1)) :
    x i = x j ↔ i = j ∨ (i ∈ Finset.univ.map Function.Embedding.some ∧
      j ∈ Finset.univ.map Function.Embedding.some) := by
  refine ⟨fun h => Or.inl (hx h), ?_⟩
  rintro (rfl | ⟨hi, hj⟩)
  · rfl
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.some_apply] at hi hj
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := hj
    rw [Subsingleton.elim a b]

/-- The interior point lies off the boundary: its positions `(x_1, ∞)` are distinct.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.4, equation (2.2), pdf p. 9.
Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem interiorPoint_not_mem_boundary :
    interiorPoint ∉ SphereConfigurationSpace.FultonMacPherson.boundary := by
  intro h
  apply h
  rintro (_ | a) (_ | b) hab
  · rfl
  · exact absurd hab.symm southPole_ne_northPole
  · exact absurd hab southPole_ne_northPole
  · rw [Subsingleton.elim a b]

/-- At `n = 1` the anomalous face holds the interior point.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.4, equation (2.2), pdf p. 9.
Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem interiorPoint_mem_anomalousFace :
    interiorPoint ∈ SphereConfigurationSpace.FultonMacPherson.anomalousFace 4 1 := by
  refine subset_closure fun i j => anomalous_condition_of_injective ?_ i j
  by_contra h
  exact interiorPoint_not_mem_boundary h

/-- At `n = 1` the anomalous face is all of `C̄_1(S^d, ∞)`, for every `d`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.4, equation (2.2), pdf p. 9.
Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem anomalousFace_one_eq_univ (d : ℕ) :
    SphereConfigurationSpace.FultonMacPherson.anomalousFace d 1 = univ := by
  refine dense_iff_closure_eq.1 (Subtype.dense_iff.2 ?_)
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨c, rfl⟩
  refine subset_closure ⟨⟨_, subset_closure ⟨c, rfl⟩⟩, fun i j =>
    anomalous_condition_of_injective ?_ i j, rfl⟩
  rintro (_ | a) (_ | b) hab
  · rfl
  · exact absurd hab.symm (c.1 b).2
  · exact absurd hab (c.1 a).2
  · exact congrArg some (c.2 (Subtype.ext hab))

/-- The source's hypothesis `n ≥ 2` fails at `n = 1`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.4, equation (2.2), pdf p. 9.
Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem one_fails_assumption : ¬ (2 ≤ (1 : ℕ)) := by
  decide

/-- The two facts at `n = 1`: the anomalous face of `C̄_1(S^4, ∞)` holds a point off the
boundary, and `n = 1` is outside the source's `n ≥ 2`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.4, equation (2.2), pdf p. 9.
Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem widening_anomalousFace :
    (interiorPoint ∈ SphereConfigurationSpace.FultonMacPherson.anomalousFace 4 1 ∧
      interiorPoint ∉ SphereConfigurationSpace.FultonMacPherson.boundary) ∧ ¬ (2 ≤ (1 : ℕ)) :=
  ⟨⟨interiorPoint_mem_anomalousFace, interiorPoint_not_mem_boundary⟩, one_fails_assumption⟩

/-- The planar pair `y = (0, e_1)` of `S_2(ℝ^2)`: `y_1 = 0`, `|y_2|² = 1`, `y_1 ≠ y_2`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.4, equation (2.2), pdf p. 9.
Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
def planarPair : NormalizedConfigurationSpace 2 2 :=
  ⟨⟨![0, EuclideanSpace.single 0 1], by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
        simp at h'
      · have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
        simp at h'
      · rfl⟩,
    fun i hi => by
      have : i = 0 := Fin.ext hi
      subst this
      rfl,
    by simp [Fin.sum_univ_two]⟩

/-- The facts at `d = 2`: the second point of the planar pair is `e_1`, `S_2(ℝ^2)` is inhabited, and
`d = 2` is not the source's `d = 4`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.4, equation (2.2), pdf p. 9.
Catalogue: ht-con-normalized-configuration-space-s-n-r-4-and-its-closure. -/
theorem widening_dimension :
    (planarPair.1.1 1 = EuclideanSpace.single 0 1 ∧ Nonempty (NormalizedConfigurationSpace 2 2))
      ∧ (2 : ℕ) ≠ 4 :=
  ⟨⟨rfl, ⟨planarPair⟩⟩, by decide⟩

end SmallClusterWidening
