import Canon.Algebra.Vertex.FreeBoson.Prym
import Canon.Algebra.Vertex.FreeBoson.ZTwoOrbifold

open Complex Set Matrix MeasureTheory TopologicalRecursion RiemannSurface
open scoped Real ContDiff Manifold Topology

noncomputable section

variable {g k : ℕ}

namespace FreeBoson

section Winding
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The field with `(1,0)`-coefficient `dφ` winds `w` times around `z`: `(2π)⁻¹ ∮ dφ = w` on every
small circle about `z` in the chart at `z`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.44), p. 127.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
def HasWindingAt (dφ : X → ℂ) (z : X) (w : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), (circleIntegral (chartCoeff dφ z) (extChartAt 𝓘(ℂ) z z) r).re / π = w

/-- The insertion realising `V_{q,q̄}(z)` on a configuration: `exp[½i(q + q̄)φ(z)]` if `φ` winds
`q - q̄` times around `z`, and `0` otherwise (`field` a branch of `φ`, `dφ` its `(1,0)`-part). The
field is that of `compactify`, counted modulo `2πR`, and for `(q, q̄)` in the momentum lattice `Γ_R`
the value does not depend on the branch. The exponent recorded for (7.44) is `iπ(q + q̄)φ`: it is
the same number for the field divided by `2π`, which is counted modulo `R`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.44), p. 127.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
def windingVertex {C : Type} (field : C → X → ℝ) (dφ : C → X → ℂ) (q : ℝ × ℝ) (z : X) :
    C → ℂ :=
  {φ | HasWindingAt (dφ φ) z (q.1 - q.2)}.indicator
    fun φ => cexp (I / 2 * (q.1 + q.2) * field φ z)

/-- The path integral of a real field with the vertex operators inserted through winding
sectors, so `nPointFunction` integrates `∏_i exp[½i(q_i + q̄_i)φ(z_i)]` over the configurations
winding `q_i - q̄_i` times around each `z_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.44), p. 127.
Catalogue: qt-con-path-integral-insertion-of-vertex-operators-via-winding-numb. -/
def windingPathIntegral {C : Type} [MeasurableSpace C] (μ : Measure C) (field : C → X → ℝ)
    (dφ : C → X → ℂ) : ConformalFieldTheory.PathIntegral (ℝ × ℝ) X :=
  ⟨C, μ, windingVertex field dφ⟩

end Winding

/-- The twisted amplitude `A_t` on the double cover `Σ̃` (sheet interchange `t`): each
`V_{q_i}(z_i)` is inserted at a lift `x_i` with momentum `q_i` and at `t x_i` with `-q_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 128, prose and Fig. 15.
Catalogue: qt-con-computing-twisted-vertex-operator-correlators-via-the-double. -/
def coverCorrelator {Y : Type*} (P : ConformalFieldTheory.PathIntegral (ℝ × ℝ) Y) (t : Y → Y)
    {n : ℕ} (q : Fin n → ℝ × ℝ) (x : Fin n → Y) : ℂ :=
  ConformalFieldTheory.nPointFunction P (Fin.append q (-q)) (Fin.append x (t ∘ x))

/-- The Euclidean path integral of the `ℤ₂` orbifold on `X`: a measure on configurations, each
carrying a twist label at every point, `twistAt φ x = some i` read as a `σ_{i+1}` at `x` and
`none` as no twist field at `x`. The labels are data: no field values are attached to them.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.60), p. 132.
Catalogue: qt-not-correlation-function-of-orbifold-twist-operators. -/
structure OrbifoldPathIntegral (X : Type*) where
  /-- The field configurations. -/ Config : Type
  /-- Their measurable structure. -/ [measurableSpace : MeasurableSpace Config]
  /-- The unnormalised measure `e^{-S[φ]} Dφ`. -/ measure : Measure Config
  /-- The twist label of `φ` at each point: `some i` is `σ_{i+1}`, `none` untwisted. -/
  twistAt : Config → X → Option (Fin 2)

attribute [instance] OrbifoldPathIntegral.measurableSpace

/-- `⟨∏_k σ_{i_k + 1}(z_k, z̄_k)⟩`: the (unnormalised) mass of the configurations twisted at `z_k`
with label `i_k` and untwisted everywhere else; `m = 0` gives the untwisted partition function.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.60), p. 132.
Catalogue: qt-not-correlation-function-of-orbifold-twist-operators. -/
def twistCorrelator {X : Type*} (P : OrbifoldPathIntegral X) {m : ℕ} (i : Fin m → Fin 2)
    (z : Fin m → X) : ℝ :=
  P.measure.real
    {φ | (∀ j, P.twistAt φ (z j) = some (i j)) ∧ ∀ x, (∀ j, z j ≠ x) → P.twistAt φ x = none}

/-- `A(z_k, z̄_k) = ⟨∏_{k ≤ n₁} σ₁(z_k, z̄_k) ∏_{k ≤ n₂} σ₂(w_k, w̄_k)⟩`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.65), p. 133.
Catalogue: qt-not-pure-twist-correlation-function-a-z-k-z-bar-k. -/
def pureTwistCorrelator {X : Type*} (P : OrbifoldPathIntegral X) {n₁ n₂ : ℕ} (z : Fin n₁ → X)
    (w : Fin n₂ → X) : ℝ :=
  twistCorrelator P (Fin.append (fun _ => 0) fun _ => 1) (Fin.append z w)

/-- The `ℤ₂` charge `Q(C) = #σ₁ (mod 2)` of a cycle whose projection encloses the insertions `S`
(labels `i`, `σ_{i+1}`); the charges `a_λ, b_λ` are those of `A_λ, B_λ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.63)-(7.64), p. 133.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
def z2Charge {m : ℕ} (i : Fin m → Fin 2) (S : Finset (Fin m)) : ZMod 2 :=
  ((S.filter fun j => i j = 0).card : ZMod 2)

/-- The winding `(2π)⁻¹ ∮_C dφ = π⁻¹ Re ∮_C ∂φ dz` of `φ` along `C`, in units of `2π`; no
radius enters. `HasChargeMonodromy` applies it with `dφ` the coefficient of `φ/R`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.63)-(7.64), p. 133.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
def fieldWinding {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (dφ : Y → ℂ)
    (C : ℝ → Y) : ℝ :=
  (integralAlong dφ C).re / π

/-- The monodromy condition (7.63): the winding of `φ` along `C` is an integer `≡ Q (mod 2)`.
No radius enters: here `dφ` must be read as the `(1,0)`-coefficient of `φ/R`, not of `φ` itself
as in the module docstring and `fieldWinding`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.63)-(7.64), p. 133.
Catalogue: qt-def-z-2-charge-of-a-cycle-on-the-double-cover-from-the-monodromy. -/
def HasChargeMonodromy {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (dφ : Y → ℂ)
    (C : ℝ → Y) (Q : ZMod 2) : Prop :=
  ∃ w : ℤ, fieldWinding dφ C = w ∧ (w : ZMod 2) = Q

/-- The labels `(m, n)` of the classical configurations of the branched cover, for the `ℤ₂`
charges `a_λ, b_λ` of the extra cycles: `m_i, n_i ∈ ℤ`, `m_λ ∈ ℤ + ½ b_λ`, `n_λ ∈ 2ℤ + a_λ`.
These are the labels of Eq. (7.66), p. 134; the `ℤ₂` charges are those defined on p. 133.
The windings `m` are rational, so that a half-integer can be given, and their clauses are
written out: each `m_i` is an integer, and each `m_λ` is an integer plus `(b λ).val / 2`, where
`(b λ).val` is the representative `0` or `1` of the charge `b_λ` (the set `ℤ + ½ b_λ` does not
depend on the representative: two representatives differ by an even integer). The windings `n`
are integers with `n_λ ≡ a_λ (mod 2)`; `n_i` carries no clause. Coordinates: the handles `i`
first (`Fin.castAdd`), then the extra cycles `λ` (`Fin.natAdd`).
See more: Dijkgraaf, *A Geometrical Approach to Two-Dimensional Conformal Field Theory* (thesis),
Eq. (7.66), p. 134.
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
def classicalLabels (g : ℕ) (a b : Fin k → ZMod 2) :
    Set ((Fin (g + k) → ℚ) × (Fin (g + k) → ℤ)) :=
  {mn | (∀ i : Fin g, ∃ c : ℤ, mn.1 (Fin.castAdd k i) = c) ∧
    (∀ l : Fin k, ∃ c : ℤ, mn.1 (Fin.natAdd g l) = c + ((b l).val : ℚ) / 2) ∧
    ∀ l : Fin k, (mn.2 (Fin.natAdd g l) : ZMod 2) = a l}

/-- The classical configuration `φ_cl` of label `(m, n)`: the soliton of `Prym` built from the
`(g + k) × (g + k)` Prym period matrix `Π` and an Abel–Prym map `u` of the branched cover, at the
windings `m` (rational: integers on the handles, in `ℤ + ½ b_λ` on the extra cycles) and `n`
(integers) of a label of `classicalLabels g a b`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.66), p. 134.
Catalogue: qt-con-classical-field-configurations-for-the-n-branch-point-double. -/
def branchedClassicalField {Y : Type*} (R : ℝ) (P : Matrix (Fin (g + k)) (Fin (g + k)) ℂ)
    (u : Y → Fin (g + k) → ℂ) (a b : Fin k → ZMod 2) (mn : classicalLabels g a b) : Y → ℝ :=
  classicalSoliton R P u mn.1.1 mn.1.2

end FreeBoson

namespace RiemannSurface

/-- The family `A_i, B_i, tA_i, tB_i (i < g), A_λ, B_λ (λ < k)` in `H₁(Σ̃)`, as one indexed family;
in a branched homology basis it is a `ℤ`-basis (the symplectic condition of
`IsBranchedHomologyBasis` orders it as `A`-side `A_i, tA_i, A_λ`, `B`-side `B_i, tB_i, B_λ`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 133, prose.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
def branchedFamily {H' : Type*} [AddCommGroup H'] (tStar : H' →+ H') (A' B' : Fin g → H')
    (AL BL : Fin k → H') : ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) ⊕ (Fin k ⊕ Fin k) → H' :=
  Sum.elim (Sum.elim (Sum.elim A' B') (Sum.elim (tStar ∘ A') (tStar ∘ B'))) (Sum.elim AL BL)

/-- A homology basis of the cover `Σ̃` branched at `2(k + 1)` twist fields (`π_*`, `t_*`): the
family is a `ℤ`-basis of `H₁(Σ̃)`, `A_i, B_i` lift the base cycles, and `A_λ, B_λ` project to loops
that are trivial in the homology of the base, so `π_*` kills them and `t_*` reverses them.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 133, prose.
Catalogue: qt-con-homology-basis-of-the-double-cover-branched-at-2n-twist-fiel. -/
structure IsBranchedHomologyBasis {H H' : Type*} [AddCommGroup H] [AddCommGroup H']
    (piStar : H' →+ H) (tStar : H' →+ H') (ω' : H' →+ H' →+ ℤ) (A B : Fin g → H)
    (A' B' : Fin g → H') (AL BL : Fin k → H') : Prop where
  /-- The family is a canonical (symplectic) basis of `H'` for `ω'`. -/ isSymplecticBasis :
    IsSymplecticBasis ω' (Fin.append (Fin.append A' (tStar ∘ A')) AL)
      (Fin.append (Fin.append B' (tStar ∘ B')) BL)
  /-- `π_* A'_i = A_i`. -/ piStar_A : ∀ i, piStar (A' i) = A i
  /-- `π_* B'_i = B_i`. -/ piStar_B : ∀ i, piStar (B' i) = B i
  /-- `π_* A_λ = 0`. -/ piStar_AL : ∀ l, piStar (AL l) = 0
  /-- `π_* B_λ = 0`. -/ piStar_BL : ∀ l, piStar (BL l) = 0
  /-- `t_* A_λ = -A_λ`. -/ tStar_AL : ∀ l, tStar (AL l) = -AL l
  /-- `t_* B_λ = -B_λ`. -/ tStar_BL : ∀ l, tStar (BL l) = -BL l

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The `g + k` Prym differentials `v_i, v_λ` of the branched cover: a Prym basis for `t`
normalized on the `A_i` and the `A_λ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 133, prose.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
def IsBranchedPrymBasis (t : Y → Y) (A' : Fin g → ℝ → Y) (AL : Fin k → ℝ → Y)
    (v : Fin (g + k) → Y → ℂ) : Prop :=
  IsPrymBasis t (Fin.append A' AL) v

/-- The `(g + k) × (g + k)` Prym period matrix `Π = P_B P_A⁻¹` of the branched cover. The rows of
`P_A` are the Prym periods `∮_C v_j - ∮_{tC} v_j` around `C = A_i` and `C = A_λ`, the first rows of
`P_B` those around `B_i`. The sheet interchange reverses `B_λ`, so that the Prym period around it
would count one cycle twice; the last rows of `P_B` are the periods `∮_{B_λ} v_j`, half of it. So
counted the matrix is symmetric.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 133, prose.
Catalogue: qt-con-prym-differentials-and-their-period-matrix-for-the-n-branch. -/
def branchedPrymPeriodMatrix (t : Y → Y) (A' B' : Fin g → ℝ → Y) (AL BL : Fin k → ℝ → Y)
    (v : Fin (g + k) → Y → ℂ) : Matrix (Fin (g + k)) (Fin (g + k)) ℂ :=
  of (fun i j => Fin.append (prymPeriod t (v j) ∘ B') (integralAlong (v j) ∘ BL) i) *
    (of fun i j => prymPeriod t (v j) (Fin.append A' AL i))⁻¹

end RiemannSurface
