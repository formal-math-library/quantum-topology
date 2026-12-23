import Canon.AlgebraicGeometry.Curve.FiniteField
import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.Data.Real.Basic

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace MonoidHom

variable {G : Type*} [Group G]

/-- `G_i`: the conjugacy classes of `G` of degree `i` for `deg : G → ℤ` (a class function).
See more: Deligne, *La conjecture de Weil. II*, (3.5.1), p. 210.
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
def conjClassesOfDegree (deg : G →* Multiplicative ℤ) (i : ℤ) : Set (ConjClasses G) :=
  ConjClasses.mk '' (deg ⁻¹' {Multiplicative.ofAdd i})

variable {K : Type*} [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] {P : Type*} [Group P]

/-- A morphism from `0 → π₁(X, x) → W(X₀, x) → ℤ → 0` (`P` for `π₁(X₀, x)`, `ρ` to `Gal(F̄_q/F_q)`)
to `0 → G° → G → ℤ → 0`: `deg_G ∘ φ` is Deligne's degree; `π₁(X, x)` lands in `G° = ker deg_G`.
See more: Deligne, *La conjecture de Weil. II*, (3.5.1), p. 210.
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
structure WeilMonodromy (ρ : P →* Gal(Ω/K)) (G : Type*) [Group G] where
  /-- The degree `G → ℤ`. -/
  deg : G →* Multiplicative ℤ
  /-- `G → ℤ → 0` is exact. -/
  surjective_deg : Function.Surjective deg
  /-- The map `φ : W(X₀, x) → G`. -/
  toHom : ρ.weilGroup →* G
  /-- `φ` commutes with the degrees (geometric Frobenius of degree `1`). -/
  deg_comp : deg.comp toHom = ρ.weilDegree

end MonoidHom

/-- The data (2.1.1) for `Γ ≅ ℤ`: `G` an extension of `ℤ` by a compact open `G° = ker deg`,
`ω₁ = q^{-deg}` with `q > 1`, a countably infinite `S` and conjugacy classes `x_v` of `G`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.1), p. 187.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
structure EquidistributionDatum (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    where
  /-- The degree `G → Γ = ℤ`. -/
  deg : G →* Multiplicative ℤ
  /-- `G → ℤ → 0` is exact. -/
  surjective_deg : Function.Surjective deg
  /-- `G° = ker deg` is open (the degree is continuous to discrete `ℤ`). -/
  isOpen_ker : IsOpen (deg.ker : Set G)
  /-- `G°` is compact. -/
  isCompact_ker : IsCompact (deg.ker : Set G)
  /-- The base `q` of `ω₁ = q^{-deg}`. -/
  q : ℝ
  /-- `ω₁` is nontrivial and `< 1` in degree `1`. -/
  one_lt_q : 1 < q
  /-- The index set `S`. -/
  S : Type v
  /-- `S` is countable. -/
  countable_S : Countable S
  /-- `S` is infinite. -/
  infinite_S : Infinite S
  /-- The conjugacy classes `x_v`. -/
  x : S → ConjClasses G

namespace EquidistributionDatum

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The quasi-character `ω₁ = q^{-deg} : G → ℝ_{>0}` of (2.1.1).
See more: Deligne, *La conjecture de Weil. II*, (2.1.1), p. 187.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
def omega₁ (D : EquidistributionDatum.{u, v} G) (g : G) : ℝ :=
  D.q ^ (-Multiplicative.toAdd (D.deg g))

/-- The instance (2.2.7) for `X₀` of finite type over `k = F_q`: `S = |X₀|` (closed
points), `q = |k|`, `ω₁ = q^{-deg}`, `x_v` the class of `(ιF_v)_s` in `G = G_R`, given in
`G_{deg v}` (`deg v = [κ(v) : k] ≥ 1`, so `N_v = q^{deg v} > 1`).
See more: Deligne, *La conjecture de Weil. II*, (2.2.7), p. 194.
Catalogue: rt-con-instantiation-abstract-2-1-data. -/
def ofScheme {k : Type u} [Field k] [Fintype k] {X₀ : Scheme.{u}} (s : X₀ ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [Countable (closedPoints X₀)]
    [Infinite (closedPoints X₀)]
    (deg : G →* Multiplicative ℤ) (h₁ : Function.Surjective deg) (h₂ : IsOpen (deg.ker : Set G))
    (h₃ : IsCompact (deg.ker : Set G))
    (x : ∀ v : closedPoints X₀, deg.conjClassesOfDegree (s.residueDegree v)) :
    EquidistributionDatum.{u, u} G where
  deg := deg
  surjective_deg := h₁
  isOpen_ker := h₂
  isCompact_ker := h₃
  q := Fintype.card k
  one_lt_q := by exact_mod_cast Fintype.one_lt_card
  S := closedPoints X₀
  countable_S := inferInstance
  infinite_S := inferInstance
  x v := (x v).1

end EquidistributionDatum
