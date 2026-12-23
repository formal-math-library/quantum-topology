/-
Floer's equation for Lagrangian submanifolds of Kähler submanifolds of a Hermitian vector space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Floer's equation

Let two Lagrangian submanifolds of a closed complex submanifold of a Hermitian vector space meet
transversely.  Floer's equation is the equation of holomorphic strips between them for a path of
compatible almost complex structures, equal to the complex structure outside a compact set.  The
path is regular if all strips are cut out transversally; those of index one are rigid.

The strips are the Whitney disks of `Canon.HeegaardFloer.Holomorphic`: with the time `τ` in
`[0, 1]` of Floer's equation `∂u/∂σ + J_τ ∂u/∂τ = 0`, their coordinate `s` is `1 - τ` and their
coordinate `t` is `σ`, so the first Lagrangian lies over the arc of non-negative real part.

## Main definitions

* `EmbeddedKahler.IsKahlerEmbedding ι`: a closed Kähler submanifold.
* `EmbeddedKahler.IsFloerPath ι J`: an admissible path of almost complex structures.
* `EmbeddedKahler.IsCutOutWithIndex J φ u n`, `EmbeddedKahler.rigidStrips`: strips cut out
  transversally, and those of index one.
* `EmbeddedKahler.IsRegularPath ι J L₀ L₁`: all strips are cut out transversally.
-/

open Set HeegaardFloer Manifold
open scoped ContDiff InnerProductSpace

noncomputable section

namespace EmbeddedKahler

section Paths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The differential of `ι` at `p`, as a map of vector spaces. -/
def differentialAt (ι : M → E) (p : M) : (Fin d → ℂ) →L[ℝ] E :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι p

/-- The map `ι` exhibits `M` as a closed Kähler submanifold of the Hermitian space: it is a smooth
embedding with closed image whose differential commutes with multiplication by `i`.  A complex
manifold `M` in a space of finite dimension is then Stein and its Kähler form is exact: `‖ι‖² / 4`
is an exhausting potential (`EmbeddedKahler.IsKahlerEmbedding.tendsto_potential_and_ddc_eq`).  The
exact form of any other Kähler potential of the vector space is allowed in
`KahlerPotential.FloerData`.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: the special setting of the source's fibres: a Stein manifold is one with a closed holomorphic embedding in some `ℂ^N`, and the exact Kähler form is the flat one restricted, with the Kähler potential `‖y‖² / 4`; the ambient space is not asked to be finite-dimensional. -/
def IsKahlerEmbedding (ι : M → E) : Prop :=
  IsSmoothEmbedding 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι ∧ IsClosed (range ι) ∧
    ∀ (p : M) (v : Fin d → ℂ),
      differentialAt ι p (Complex.I • v) = Complex.I • differentialAt ι p v

/-- The Kähler form that `ι` induces on `M`, at a point, on vectors of the model space. -/
def inducedForm (ι : M → E) (p : M) (v w : Fin d → ℂ) : ℝ :=
  symplecticForm (differentialAt ι p v) (differentialAt ι p w)

/-- The path `J` is admissible for Floer's equation in the closed Kähler submanifold `ι` of the
Hermitian space: a smooth path of almost complex structures on `M`, compatible with the Kähler
form, all equal outside one compact set to the complex structure of the submanifold, which the
differential of `ι` carries to multiplication by `i`. These are exactly the smooth paths that are
compatible with the Kähler form and agree with the complex structure of `M` outside a compact set
(`EmbeddedKahler.isFloerPath_iff`). For compact Lagrangian submanifolds all solutions of Floer's
equation lie in one compact set: `EmbeddedKahler.IsFloerPath.exists_isCompact_forall_isFloerStrip`.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: these are the paths that Floer's equation admits; that one is generic among them is `IsRegularPath`. -/
def IsFloerPath (ι : M → E) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) : Prop :=
  IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (v w : Fin d → ℂ),
      inducedForm ι p (J s p v) (J s p w) = inducedForm ι p v w ∧
        (v ≠ 0 → 0 < inducedForm ι p v (J s p v))) ∧
    (∃ K : Set M, IsCompact K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, ∀ v : Fin d → ℂ,
      differentialAt ι p (J s p v) = Complex.I • differentialAt ι p v) ∧
    IsKahlerEmbedding (d := d) ι

/-- The disk `u` in the class `φ` is cut out transversally with index `n`: in a frame along it
with smooth limits at the ends, the linearised operator is surjective and its kernel has
dimension `n`, which is said by a framing with no added unknown and `n` equations: that this is the
same, in every frame, is `EmbeddedKahler.isCutOutWithIndex_iff`.  Between Lagrangian submanifolds it
says the same of the operator from the sections of class `W^{1,p}` to `L^p`, for every `2 < p < ∞`:
`EmbeddedKahler.isCutOutWithIndex_iff_sobolev`.  The index is determined by `u`:
`EmbeddedKahler.IsCutOutWithIndex.index_eq`.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: said of solutions `u` of Floer's equation, as in both uses here; for other disks the operator depends on the charts. Sections decay exponentially at both ends, where the operator is Fredholm as the intersection is transverse. -/
def IsCutOutWithIndex (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) {Tα Tβ : Set M} {x y : M}
    (φ : WhitneyClass Tα Tβ x y) (u : C(Metric.closedBall (0 : ℂ) 1, M)) (n : ℕ) : Prop :=
  ∃ (r : StripRep d M) (b : StripBorder d),
    r.IsOver φ ∧
      (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧ r.IsLinearization J ∧
      b.m = 0 ∧ b.n = n ∧
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)

/-- The rigid strips from `x` at `-∞` to `y` at `+∞`, up to translation: the orbits of disks that
are cut out transversally with index one. Read on the strip they are the solutions `v` of Floer's
equation `∂v/∂σ + I_τ ∂v/∂τ = 0`, `I_τ = J_{1-τ}`, that are cut out transversally with index one, up
to translations of `σ` (`EmbeddedKahler.mem_rigidStrips_iff`). For a regular path they are the
solutions that are isolated up to translation (`SeidelSmith.mem_rigidStrips_iff_isOpen`).

See more: seidel-smith-link-invariant-symplectic p.30
Convention: the disks' strip has coordinates `s + i t`; `Tα` lies over `s = 1` and `x` at `t = -∞`. These are Floer's strips for the time `1 - s` and `σ = t`: `J s` is the source's `J_{1-s}`, and `Tα` its `L` at time `0`. -/
def rigidStrips (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (Tα Tβ : Set M) (x y : M) :
    Set (Set C(Metric.closedBall (0 : ℂ) 1, M)) :=
  {O | ∃ φ : WhitneyClass Tα Tβ x y,
    O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ ∧
      ∃ u ∈ O, IsCutOutWithIndex J φ u 1}

/-- The admissible path `J` is regular for the Lagrangian submanifolds `L₀`, `L₁`: they meet
transversally, and every holomorphic strip between two of their common points is cut out
transversally.  That is, the linearised equation at the strip has a solution of class `W^{1,p}` for
every right-hand side in `L^p`, `2 < p < ∞`: `EmbeddedKahler.isRegularPath_iff_sobolev`.  Each
solution of Floer's equation between common points is the strip of exactly one such disk:
`EmbeddedKahler.IsRegularPath.existsUnique_isCutOutWithIndex`.  Compact graded exact Lagrangian
submanifolds that meet transversally have a regular path (`SeidelSmith.exists_isRegularPath`).

See more: seidel-smith-link-invariant-symplectic p.30
Convention: regularity is the meaning of generic data: transversality of the intersection and of all strips, finiteness not being part of it. In the disks' coordinate `s` Floer's time is `1 - s`: `L₀`, the source's `L` at time `0`, lies over `s = 1`, and `J s` is the source's `J_{1-s}`. -/
def IsRegularPath (ι : M → E) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (L₀ L₁ : Set E) : Prop :=
  IsFloerPath ι J ∧ (∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) ∧
    ∀ x ∈ ι ⁻¹' (L₀ ∩ L₁), ∀ y ∈ ι ⁻¹' (L₀ ∩ L₁),
      ∀ φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y,
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ,
          ∃ n : ℕ, IsCutOutWithIndex J φ u n

end Paths

/-- The set `L` with the function `θ` is a graded exact Lagrangian submanifold of the
`d`-dimensional complex submanifold `Y` with the volume forms `η`: a real `d`-dimensional
submanifold in `Y` on whose tangent planes the symplectic form vanishes, such that near `L` the
Liouville form restricts to it as the differential of a function, with a grading `θ` by `η`. -/
def IsGradedLagrangian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L : Set E) (θ : E → ℝ) : Prop :=
  L ⊆ Y ∧ HigherBord.IsSubmanifold d L ∧
    (∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0) ∧
    (∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ L ⊆ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ f y v = liouvilleForm y v) ∧
    IsGrading η L θ

/-- The family `η` trivialises the canonical bundle of `Y`: on tuples of tangent vectors of `Y`
it is continuous, and at each point of `Y` it is not zero on some of them. -/
def IsVolumeFormOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) : Prop :=
  ContinuousOn (fun p : E × (Fin d → E) => η p.1 p.2)
      {p | p.1 ∈ Y ∧ ∀ i, p.2 i ∈ tangent Y p.1} ∧
    ∀ y ∈ Y, ∃ v : Fin d → E, (∀ i, v i ∈ tangent Y y) ∧ η y v ≠ 0

end EmbeddedKahler
