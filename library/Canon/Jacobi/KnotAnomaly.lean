/-
The Bott–Taubes anomaly.
-/
import Canon.Jacobi.KnotSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Bott–Taubes anomaly

The anomaly is the series of the configuration space integrals of the Jacobi diagrams on a
straight oriented line, the line running through all directions.  For a diagram with legs
`0 < 1 < ⋯ < m + 1` along the line, a configuration modulo translations along the line and
positive homotheties has a unique representative with first leg at `0` and last leg at `1`.  If
`a`, `b` are the parameters of these two legs, `d a ∧ d b` is the area form of the translations and
of the logarithm of the ratio of homothety, so the orientation of the bundle over the sphere of
directions, base first and then fibre, is the one in which two tangent vectors of the base take
the places of the half-edges of these two legs.

The sphere of directions is parametrised by `(θ, φ) ↦ (sin θ cos φ, sin θ sin φ, cos θ)`, which
is positively oriented on `(0, π) × (0, 2π)` and misses a null set.

## Main definitions

* `Jacobi.Diagram.anomalyIntegral`: the number `I(Γ)` of a diagram on the line.
* `Jacobi.bottTaubesAnomaly`: the series `α`, read in `A(S¹)` by closing the line.
-/

open MeasureTheory

noncomputable section

namespace Jacobi

namespace Diagram

variable {t m : ℕ}

/-- The unit vector with spherical coordinates `q = (θ, φ)`. -/
def lineDirection (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin q.1 * Real.cos q.2, Real.sin q.1 * Real.sin q.2, Real.cos q.1]

/-- The derivative of `lineDirection` in `θ`. -/
def lineDirectionTheta (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos q.1 * Real.cos q.2, Real.cos q.1 * Real.sin q.2, -Real.sin q.1]

/-- The derivative of `lineDirection` in `φ`. -/
def lineDirectionPhi (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(Real.sin q.1 * Real.sin q.2), Real.sin q.1 * Real.cos q.2, 0]

/-- The parameters of the legs on the line: the first at `0`, the last at `1`, the others `v`. -/
def lineParameter (v : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc v 1)

/-- The points of the vertices in the representative `(v, y)` of a configuration over the
direction with coordinates `c.1`. -/
def linePosition (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    Fin t ⊕ Fin (m + 2) → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim c.2.2 fun l => lineParameter c.2.1 l • lineDirection c.1

/-- The frame of the bundle, by half-edges: the slot `(v, i)` moves the vertex `v` with the
`i`-th basis vector, an inner leg moves along the line, and the places of the first and of the
last leg are taken by the motions in which the line turns in `θ` and in `φ`, each leg `u` times
the derivative of the direction and the trivalent vertices fixed. -/
def lineFrame (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    HalfEdge (Fin t) (Fin (m + 2)) → Fin t ⊕ Fin (m + 2) → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun a => Pi.single (Sum.inl a.1) (EuclideanSpace.single a.2 1)) fun l =>
    if l = 0 then Sum.elim 0 fun u => lineParameter c.2.1 u • lineDirectionTheta c.1
    else if l = Fin.last (m + 1) then
      Sum.elim 0 fun u => lineParameter c.2.1 u • lineDirectionPhi c.1
    else Pi.single (Sum.inr l) (lineDirection c.1)

/-- The bundle `Ĉ(Γ)` of configurations on lines through the origin modulo translations and
homotheties, by representatives: a direction, increasing parameters of the legs from `0` to `1`,
points of the trivalent vertices, all the points of the vertices distinct.

See more: ohtsuki-problems-invariants p.59
Convention: the first leg is at parameter `0` and the last at `1`; the directions are given by spherical coordinates, which miss a null set. -/
def anomalyDomain (_D : Diagram (Fin t) (Fin (m + 2))) :
    Set ((ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :=
  {c | c.1 ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi) ∧ StrictMono (lineParameter c.2.1) ∧
    Function.Injective (linePosition c)}

/-- The form `Ψ*(∧_E ω)` on the bundle `Ĉ(Γ)` of configurations on lines, in the coordinates of
the representatives, which are oriented base first.

See more: ohtsuki-problems-invariants p.59
Convention: the fibre is oriented so that (translation, ratio of homothety) before it gives the orientation of the configurations by half-edges, each tail first; reversing an edge does not matter. -/
def anomalyDensity (D : Diagram (Fin t) (Fin (m + 2)))
    (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) : ℝ :=
  D.directionFormValue D.edgeTails (linePosition c) (lineFrame c)

/-- The integral `I(Γ) = ∫_{Ĉ(Γ)} Ψ*(∧_E ω)` of a diagram on an oriented line with at least two
univalent vertices, named `0, …, m + 1` in their order: `Ĉ(Γ)` is the bundle over the sphere of
directions `x` whose fibre is the space of configurations on the line `ℝ x`, of distinct points,
modulo translations along it and positive homotheties, and it is oriented base first, a fibre
being oriented so that (translation, ratio of homothety) followed by it orients the
configurations by their half-edges.

See more: ohtsuki-problems-invariants p.59
Convention: the classes are represented by first leg `0`, last leg `1`; the sphere by spherical coordinates away from a null set; the integral is read as zero where it does not converge absolutely, which does not happen for diagrams without small loop. -/
def anomalyIntegral (D : Diagram (Fin t) (Fin (m + 2))) : ℝ :=
  ∫ c in D.anomalyDomain, D.anomalyDensity c

end Diagram

variable (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]

/-- The number `t! 6^t` of namings of the trivalent vertices and their slots of a diagram on the
line, whose legs are named by their order. -/
def Diagram.lineNamingCount (t : ℕ) : ℕ :=
  t.factorial * 6 ^ t

/-- Over the named diagrams on the line with `t` trivalent vertices, `m + 2` legs and no small
loop, the sum of integral times class, divided by the number of namings. -/
def anomalyPart (t m : ℕ) : ClosedSpace k :=
  (Diagram.lineNamingCount t : k)⁻¹ •
    ∑ᶠ D ∈ {D : Diagram (Fin t) (Fin (m + 2)) | D.IsLoopFree},
      algebraMap ℝ k D.anomalyIntegral • D.closedClass k

/-- The term of degree `n` of the anomaly: the parts with `2 n` vertices. -/
def bottTaubesAnomalyTerm (n : ℕ) : ClosedSpace k :=
  ∑ m ∈ Finset.range (2 * n - 1), anomalyPart k (2 * n - (m + 2)) m

theorem bottTaubesAnomalyTerm_mem_degreePart (n : ℕ) :
    bottTaubesAnomalyTerm k n ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n := by
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  refine finsum_mem_induction _ (Submodule.zero_mem _)
    (fun _ _ ha hb => Submodule.add_mem _ ha hb) fun D _ => Submodule.smul_mem _ _ ?_
  refine D.closedClass_mem_degreePart k ?_
  rw [Finset.mem_range] at hm
  omega

/-- The **Bott–Taubes anomaly** `α = Σ_Γ I(Γ)/#Aut Γ [Γ]`, the sum over the isomorphism classes
of non-empty Jacobi diagrams on the oriented line without small loop and without vertex
orientation, `#Aut Γ` counting the automorphisms that fix the order of the univalent vertices,
in the completion of `A([0,1]; k)`, which closing the line identifies with that of `A(S¹; k)`.

See more: ohtsuki-problems-invariants p.59
Convention: the line is closed to a circle, so classes are in `A(S¹; k)`; a diagram with one univalent vertex is left out: its directions depend only on differences of positions, so its integral is zero; `k` is a field of characteristic zero that is a real algebra, the source's being `ℝ`. -/
def bottTaubesAnomaly :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) :=
  ⟨PowerSeries.mk (bottTaubesAnomalyTerm k), fun n => by
    rw [PowerSeries.coeff_mk]
    exact bottTaubesAnomalyTerm_mem_degreePart k n⟩

end Jacobi
