/-
The Hermitian line of a connection on a closed oriented surface.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.FiniteGauge.HermitianSpace
import Canon.Lemmas.ChernSimons.LineOperations

/-!
# The Chern–Simons line as a Hermitian line

Two elements `ρ` and `σ` of the Chern–Simons line of a connection on a closed oriented surface
change by the same phases of modulus one from one classifying map and fundamental cycle to another.
So `conj (ρ(F, y)) σ(F, y)` is one number for all of them, and this number is the inner product of
the line.

## Main definition

* `FurtherNotions.ClassicalLine.hermitianLine`: the Chern–Simons line with its inner product.
-/

open ChernSimons FiniteGauge
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.ClassicalLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The product `conj (ρ(F, y)) σ(F, y)` of the values of two elements of the Chern–Simons line is
the same for all classifying maps `F` and fundamental cycles `y`. -/
theorem existsUnique_inner (S : SurfaceField I G)
    (ρ σ : D.line S.surface.orientation S.connection) :
    ∃! z : ℂ, ∀ F y, conj (ρ.1 F y) * σ.1 F y = z := by
  obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle D S
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D S
  obtain ⟨a, rfl⟩ := hspan ρ
  obtain ⟨b, rfl⟩ := hspan σ
  have h : ∀ F y, conj ((a • u).1 F y) * (b • u).1 F y = conj a * b := fun F y => by
    show conj (a * u.1 F y) * (b * u.1 F y) = _
    rw [map_mul]
    linear_combination conj a * b * mul_conj_eq_one (hu F y)
  exact ⟨conj a * b, h, fun z hz => (hz F₀ y₀).symm.trans (h F₀ y₀)⟩

/-- The number `conj (ρ(F, y)) σ(F, y)`, for all classifying maps `F` and fundamental cycles `y`. -/
def lineInner (S : SurfaceField I G) (ρ σ : D.line S.surface.orientation S.connection) : ℂ :=
  (existsUnique_inner D S ρ σ).choose

theorem lineInner_eq (S : SurfaceField I G) (ρ σ : D.line S.surface.orientation S.connection)
    (F y) : lineInner D S ρ σ = conj (ρ.1 F y) * σ.1 F y :=
  ((existsUnique_inner D S ρ σ).choose_spec.1 F y).symm

/-- The inner product of the Chern–Simons line. -/
@[instance_reducible]
def lineCore (S : SurfaceField I G) :
    InnerProductSpace.Core ℂ (D.line S.surface.orientation S.connection) where
  inner := lineInner D S
  conj_inner_symm ρ σ := by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    rw [lineInner_eq D S _ _ F y, lineInner_eq D S _ _ F y, map_mul, Complex.conj_conj, mul_comm]
  re_inner_nonneg ρ := by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    rw [lineInner_eq D S _ _ F y, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.normSq_nonneg _
  add_left ρ ρ' σ := by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    rw [lineInner_eq D S _ _ F y, lineInner_eq D S _ _ F y, lineInner_eq D S _ _ F y]
    show conj (ρ.1 F y + ρ'.1 F y) * σ.1 F y = _
    rw [map_add, add_mul]
  smul_left ρ σ a := by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    rw [lineInner_eq D S _ _ F y, lineInner_eq D S _ _ F y]
    show conj (a * ρ.1 F y) * σ.1 F y = _
    rw [map_mul, mul_assoc]
  definite ρ h := by
    refine Subtype.ext (funext fun F => funext fun y => ?_)
    rw [lineInner_eq D S _ _ F y, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero,
      map_eq_zero] at h
    exact h

/-- The Hermitian line of a connection `A` on a bundle over a closed oriented surface `Y` in the
classical Chern–Simons theory of a level.  For a finite group, where `A` is no datum, it is Freed
and Quinn's metrized line of the cocycle that the cochain of the universal data gives modulo the
integers (`FurtherNotions.ClassicalLine.exists_isometry_metrizedLine`); for a compact simply connected
group it is Freed's line of functions of the sections of the bundle
(`FurtherNotions.ClassicalLine.exists_hermitianLine_sections`).

Its elements are those of the Chern–Simons line of `A`, with the inner product
`⟨ρ, σ⟩ = conj (ρ(F, y)) σ(F, y)` for all classifying maps `F` of `A` and all fundamental cycles `y`
of `Y`.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.17
Convention: the group is any compact Lie group, with connections and the universal data of a level; the sources have a finite and a simply connected group, whose lines are special cases; the inner product is conjugate linear in its first argument. -/
def hermitianLine (S : SurfaceField I G) : HermitianSpace.{0} :=
  @HermitianSpace.mk (D.line S.surface.orientation S.connection)
    (lineCore D S).toNormedAddCommGroup (InnerProductSpace.ofCore (lineCore D S).toCore)

end FurtherNotions.ClassicalLine
