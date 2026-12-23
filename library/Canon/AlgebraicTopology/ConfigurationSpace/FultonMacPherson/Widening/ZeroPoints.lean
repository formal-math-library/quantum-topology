import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson

open Metric

noncomputable section

namespace ZeroPointsWidening

/-- The empty configuration, the point of `C_0(S^4, ∞)` (degenerate: there is nothing to place).
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.2, unnumbered, pdf p. 6.
Catalogue: ht-def-configuration-space-of-ordered-points. -/
def emptyConfiguration : SphereConfigurationSpace 4 0 :=
  ⟨Fin.elim0, fun a => Fin.elim0 a⟩

/-- `C_0(S^4, ∞)` is the one-point space: every configuration of no points is the empty one.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.2, unnumbered, pdf p. 6.
Catalogue: ht-def-configuration-space-of-ordered-points. -/
theorem eq_emptyConfiguration (c : SphereConfigurationSpace 4 0) : c = emptyConfiguration :=
  Subtype.ext (funext fun a => Fin.elim0 a)

/-- The source's standing assumption `n ≥ 1` fails at `n = 0`, where the declaration lives.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.2, unnumbered, pdf p. 6.
Catalogue: ht-def-configuration-space-of-ordered-points. -/
theorem zero_fails_assumption : ¬ (1 ≤ (0 : ℕ)) := by
  decide

/-- The two facts together: `C_0(S^4, ∞)` is inhabited with a single point, and `n = 0` is
outside the source's `n ≥ 1`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.2, unnumbered, pdf p. 6.
Catalogue: ht-def-configuration-space-of-ordered-points. -/
theorem widening :
    (∀ c : SphereConfigurationSpace 4 0, c = emptyConfiguration) ∧ ¬ (1 ≤ (0 : ℕ)) :=
  ⟨eq_emptyConfiguration, zero_fails_assumption⟩

/-- The south pole `(0, …, 0, -1)` of `S^4`, a point other than `∞`.

Catalogue: ht-def-configuration-space-of-ordered-points. -/
def southPole : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  ⟨-EuclideanSpace.single (Fin.last 4) 1, by
    simp only [mem_sphere_iff_norm, sub_zero, norm_neg, PiLp.norm_single, norm_one]⟩

/-- The south pole is not the point `∞`.

Catalogue: ht-def-configuration-space-of-ordered-points. -/
theorem southPole_ne_northPole : southPole ≠ EuclideanSpace.northPole 4 := by
  intro h
  have h' := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 =>
    (x : EuclideanSpace ℝ (Fin 5)) (Fin.last 4)) h
  simp [southPole, EuclideanSpace.northPole] at h'
  norm_num at h'

/-- The printed case back: at `n = 1 ≥ 1` the space `C_1(S^4, ∞)` is inhabited.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.2, unnumbered, pdf p. 6.
Catalogue: ht-def-configuration-space-of-ordered-points. -/
theorem printed_case_one : Nonempty (SphereConfigurationSpace 4 1) ∧ 1 ≤ (1 : ℕ) :=
  ⟨⟨⟨fun _ => ⟨southPole, southPole_ne_northPole⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
    le_refl 1⟩

end ZeroPointsWidening
