import Canon.AlgebraicGeometry.Stack.BunG.Higgs
import Mathlib.CategoryTheory.Skeletal
import Mathlib.Data.Real.ENatENNReal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory MeasureTheory
open scoped ENNReal

namespace CategoryTheory

variable (C : Type v) [Category.{w} C]

/-- The isomorphism classes of a category carry the discrete σ-algebra (every set measurable).
See more: fgkv-geometric-whittaker, §1.7, prose.
Catalogue: rt-con-canonical-counting-measure. -/
instance Skeleton.instMeasurableSpace : MeasurableSpace (Skeleton C) := ⊤

/-- The σ-algebra on `Skeleton C` is discrete.
See more: fgkv-geometric-whittaker, §1.7, prose.
Catalogue: rt-con-canonical-counting-measure. -/
instance Skeleton.instDiscreteMeasurableSpace : DiscreteMeasurableSpace (Skeleton C) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The canonical (groupoid-cardinality) measure on the isomorphism classes of a groupoid `C`:
`µ = Σ_{[v]} |Aut v|⁻¹ δ_{[v]}`, so `µ([v]) = 1/|Aut v|` (`0` if `Aut v` is infinite). For
`C = 𝒳(F_q)` the groupoid of `F_q`-points of a stack, `π.Fiber (Spec F_q)`, it is the canonical
measure on `𝒳(F_q)`: `µ(v) = 1` when `𝒳` is a scheme, and the one-object groupoid of `G` has mass
`|G|⁻¹`.
See more: fgkv-geometric-whittaker, §1.7, prose.
Catalogue: rt-con-canonical-counting-measure. -/
def groupoidMeasure : Measure (Skeleton C) :=
  Measure.sum fun x => (ENat.card (Aut ((fromSkeleton C).obj x)) : ℝ≥0∞)⁻¹ • Measure.dirac x

end CategoryTheory

namespace AlgebraicGeometry

/-- A geometric point: a scheme isomorphic to `Spec K` for an algebraically closed field `K`.
See more: glc-v-multiplicity-one, §4.3.4, unnumbered.
Catalogue: rt-def-stable-bundle. -/
def Scheme.IsGeometricPoint (T : Scheme.{u}) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K), Nonempty (T ≅ Spec (.of K))

attribute [local instance] Over.grpObjMkPullbackSnd

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (q : X ⟶ Spec R) (𝒢 : Over X) [GrpObj 𝒢]

/-- A stability datum for `𝒢`-bundles on `X → Spec R`: proper subgroup schemes `P_j ↪ 𝒢` over
`X` (meant to be the proper, or maximal, parabolics), characters `P_j → 𝔾_m` (meant to be
`2ρ_{P_j}`, the determinant of the adjoint action of `P_j` on `Lie 𝔫_{P_j}`), and an integer
`deg` on line bundles (`𝔾_m`-torsors), invariant under extension of the algebraically closed
field at geometric fibres `X_K` and `0` on a line bundle with a section there. Stability is
relative to the datum supplied: that the `P_j` are parabolic, that the characters are
`2ρ_{P_j} = det Ad` on `Lie 𝔫_{P_j}`, and that `deg` is the degree on a smooth projective curve
are not checked.
See more: glc-v-multiplicity-one, §4.3.4, unnumbered.
Catalogue: rt-def-stable-bundle. -/
structure Bun.StabilityDatum where
  /-- The index set of the parabolics. -/
  Idx : Type u
  /-- The subgroup schemes `P_j` over `X` (meant to be parabolic; not checked). -/
  parabolic : Idx → Over X
  [grpObj : ∀ j, GrpObj (parabolic j)]
  /-- The inclusions `P_j ↪ 𝒢`. -/
  incl : ∀ j, parabolic j ⟶ 𝒢
  [isMonHom_incl : ∀ j, IsMonHom (incl j)]
  mono_incl : ∀ j, Mono (incl j)
  not_isIso_incl : ∀ j, ¬ IsIso (incl j)
  /-- A character `P_j → 𝔾_m` (meant to be `2ρ_{P_j} = det Ad` on `Lie 𝔫_{P_j}`; not checked). -/
  twoRho : ∀ j, parabolic j ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q)
  [isMonHom_twoRho : ∀ j, IsMonHom (twoRho j)]
  /-- An integer attached to a line bundle, read at geometric fibres `X_K` (meant to be the
  degree on a smooth projective curve; not checked beyond the two laws below). -/
  deg : Pic q → ℤ
  deg_map : ∀ {a b : Pic q}, (b ⟶ a) → a.base.left.IsGeometricPoint →
    b.base.left.IsGeometricPoint → deg b = deg a
  /-- A line bundle on a geometric fibre `X_K` with a section (the trivial `𝔾_m`-torsor) has
  degree `0`. -/
  deg_eq_zero_of_section : ∀ (a : Pic q), a.base.left.IsGeometricPoint →
    ∀ s : (Over.pullback q).obj a.base ⟶ a.torsor.tot, s ≫ a.torsor.proj = 𝟙 _ → deg a = 0 := by
    intros; rfl

attribute [instance] Bun.StabilityDatum.grpObj Bun.StabilityDatum.isMonHom_incl
  Bun.StabilityDatum.isMonHom_twoRho

namespace Bun.StabilityDatum

variable {q 𝒢} (D : Bun.StabilityDatum q 𝒢)

/-- `E` has a reduction `E_P` to some `P_j` with `⟨2ρ_P, deg E_P⟩ ≥ n`: a change of group
`E_P → E` along `P_j ↪ 𝒢` and a line bundle `L` induced from `E_P` along `2ρ_{P_j}` with
`deg L ≥ n`.
See more: glc-v-multiplicity-one, §4.3.4, unnumbered.
Catalogue: rt-def-stable-bundle. -/
def HasReductionOfDegreeGE (a : Bun q 𝒢) (n : ℤ) : Prop :=
  ∃ (j : D.Idx) (r : Bun.Induction q (D.incl j)) (l : Bun.Induction q (D.twoRho j)),
    Nonempty ((⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ a) ∧
    Nonempty ((⟨l.base, l.torsor⟩ : Bun q (D.parabolic j)) ≅ ⟨r.base, r.torsor⟩) ∧
    n ≤ D.deg ⟨l.base, l.induced⟩

/-- A family `(T, E)` of `𝒢`-bundles is stable relative to the datum `D` if no geometric point
`E_K` of it admits a reduction to some `P_j` of `D` whose line bundle induced along the
character of `D` has `deg ≥ 0`. It is the source's `⟨2ρ_P, deg E_P⟩ ≥ 0` condition only for the
genuine datum; that the `P_j` are parabolic, the characters are `2ρ_P = det Ad` on `Lie 𝔫_P` and
`deg` is the degree on a smooth projective curve are not checked. The stable locus
`Bun^stbl_G` is the full subcategory `ObjectProperty.FullSubcategory D.IsStable`.
See more: glc-v-multiplicity-one, §4.3.4, unnumbered.
Catalogue: rt-def-stable-bundle. -/
def IsStable (a : Bun q 𝒢) : Prop :=
  ∀ (b : Bun q 𝒢) (_ : b ⟶ a), b.base.left.IsGeometricPoint → ¬ D.HasReductionOfDegreeGE b 0

/-- A family `(T, E)` of `𝒢`-bundles is semistable relative to the datum `D` if no geometric
point `E_K` of it admits a reduction to some `P_j` of `D` whose induced line bundle has
`deg > 0`. As for `IsStable`, parabolicity of `P_j`, `2ρ_P = det Ad` on `Lie 𝔫_P` and `deg`
being the degree on a smooth projective curve are not checked.
See more: glc-v-multiplicity-one, §4.3.4, unnumbered.
Catalogue: rt-def-stable-bundle. -/
def IsSemistable (a : Bun q 𝒢) : Prop :=
  ∀ (b : Bun q 𝒢) (_ : b ⟶ a), b.base.left.IsGeometricPoint → ¬ D.HasReductionOfDegreeGE b 1

/-- The unstable locus `Bun^unstbl_G` relative to the datum `D` (unstable = not stable): the
families all of whose geometric points have a reduction to some `P_j` of `D` whose induced line
bundle has `deg ≥ 0`. Membership is relative to `D`: parabolicity of `P_j`, `2ρ_P = det Ad` on
`Lie 𝔫_P` and `deg` being the degree on a smooth projective curve are not checked.
See more: glc-v-multiplicity-one, §7.2.1, unnumbered.
Catalogue: rt-def-unstable-locus-bun-g. -/
def unstableLocus : ObjectProperty (Bun q 𝒢) := fun a =>
  ∀ (b : Bun q 𝒢) (_ : b ⟶ a), b.base.left.IsGeometricPoint → D.HasReductionOfDegreeGE b 0

end Bun.StabilityDatum

end AlgebraicGeometry
