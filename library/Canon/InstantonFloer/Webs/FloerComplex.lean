/-
The instanton complex with F₂ coefficients of a marked 3-dimensional bifold.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointAtlas

/-!
# The instanton homology of a marked bifold

For a closed oriented Riemannian 3-dimensional bifold with marking data, the critical points of
the perturbed Chern-Simons functional on marked connections are the solutions of `*F + V = 0`, and
its downward gradient lines the paths with `dB/dt + *F_B + V(B) = 0`, the perturbed anti-self-dual
connections on the product with `ℝ` in temporal gauge.  For a good perturbation the complex is
spanned over `ZMod 2` by the classes of critical points, and the differential counts modulo two
the trajectories of index one up to translation.

## Main definitions

* `InstantonWeb.criticalSet`, `InstantonWeb.extendedHessian`, `InstantonWeb.IsNondegenerate`.
* `InstantonWeb.IsFlowLine`, `InstantonWeb.HasIndex`, `InstantonWeb.IsGoodUpTo`.
* `InstantonWeb.FloerData`, `InstantonWeb.FloerData.CriticalClass`.
* `InstantonWeb.FloerData.differential`, `InstantonWeb.FloerData.homology`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The changes of charts preserve orientation. -/
def BifoldAtlas.IsOriented {n : ℕ} (A : BifoldAtlas n I M S) : Prop :=
  ∀ i j V ψ, A.IsLift i j V ψ → ∀ r ∈ V, 0 < (jacobian ψ r).det

/-- The Hodge star of a 2-form in oriented charts. -/
def starTwo (g : BifoldMetric A) (β : FrameTwoForm A) : FrameOneForm A :=
  fun i x μ => (Real.sqrt (g.gram i x).det)⁻¹ • ∑ d, g.gram i x μ d • β i x (d + 1) (d + 2)

/-- The curvature `dB + B ∧ B`. -/
def curvature {n : ℕ} {A : BifoldAtlas n I M S} (B : FrameOneForm A) : FrameTwoForm A :=
  fun i x μ ν => pderiv μ (fun y => B i y ν) x - pderiv ν (fun y => B i y μ) x +
    (B i x μ * B i x ν - B i x ν * B i x μ)

/-- The covariant derivative of a section. -/
def covDeriv {n : ℕ} {A : BifoldAtlas n I M S} (B : FrameOneForm A) (γ : FrameZeroForm A) :
    FrameOneForm A :=
  fun i x μ => pderiv μ (γ i) x + (B i x μ * γ i x - γ i x * B i x μ)

/-- The covariant exterior derivative of a 1-form. -/
def covCurl {n : ℕ} {A : BifoldAtlas n I M S} (B b : FrameOneForm A) : FrameTwoForm A :=
  fun i x μ ν => pderiv μ (fun y => b i y ν) x - pderiv ν (fun y => b i y μ) x +
    (B i x μ * b i x ν - b i x ν * B i x μ) - (B i x ν * b i x μ - b i x μ * B i x ν)

/-- The raised and densitised components `√g g^{μν} b_ν` of a 1-form. -/
def raised {n : ℕ} {A : BifoldAtlas n I M S} (g : BifoldMetric A) (b : FrameOneForm A)
    (i : A.Index) (μ : Fin n) (x : Coord n) : End3 :=
  Real.sqrt (g.gram i x).det • ∑ ν, (g.gram i x)⁻¹ μ ν • b i x ν

/-- The formal adjoint of the covariant derivative. -/
def covAdjoint {n : ℕ} {A : BifoldAtlas n I M S} (g : BifoldMetric A) (B b : FrameOneForm A) :
    FrameZeroForm A :=
  fun i x => -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ,
    (pderiv μ (raised g b i μ) x + (B i x μ * raised g b i μ x - raised g b i μ x * B i x μ)))

variable (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle A}
  (L : SpinLift P (U \ (S ∪ w)))

/-- The vector field `*F_B + V(B)`: the gradient of the perturbed Chern-Simons functional. -/
def vectorField (B : FrameOneForm A) : FrameOneForm A :=
  starTwo g (curvature B) + π.gradient g L B

/-- The connections of a marked bundle at which the gradient of the perturbed Chern-Simons
functional vanishes: those with `*F_B + V(B) = 0`. -/
def criticalForms : Set (FrameOneForm A) :=
  {B | P.IsConnection B ∧ ∀ i, ∀ x ∈ A.domain i, vectorField g π L B i x = 0}

/-- The critical set of the perturbed Chern-Simons functional on the space of marked connections up
to isomorphism: the classes of the marked connections with `*F_B + V(B) = 0`. These are the marked
connections at which the derivative of the functional vanishes, by the theorem
`InstantonWeb.exists_surjective_criticalSet`. On a closed connected bifold these are also the
critical points on the completion `A₀ + L²_k` of the space of marked connections, for each `k ≥ 3`,
up to isomorphisms of class `L²_(k + 1)`: `InstantonWeb.exists_equiv_sobolevCriticalSet`.

See more: kronheimer-mrowka-tait-colorings-instanton p.18
Convention: classes of smooth marked connections, not of a Sobolev completion; atlases are meant oriented, with convex charts, as the data of the complex require: the star follows the order of the coordinates, and every bundle has a frame on each chart; on the others the same formula is the stated default. -/
def criticalSet : Type _ :=
  Quot fun c c' : {c : MarkedConnection A U w // c.form ∈ criticalForms g π c.spin} =>
    ∃ τ, c.1.IsIso c'.1 τ

/-- Pairs of a section and a 1-form. -/
abbrev FramePair (A : BifoldAtlas 3 I M S) : Type := FrameZeroForm A × FrameOneForm A

/-- The extended Hessian `(γ, b) ↦ (-d_B^* b, *d_B b + DV(b) - d_B γ)`. On 1-forms its second
component is the derivative of the perturbed gradient vector field along the line `B + s b`:
`InstantonWeb.hasDerivAt_vectorField_add_smul`. On a closed oriented bifold a connection is
non-degenerate exactly if the extension of this operator to Sobolev completions is injective:
`InstantonWeb.exists_isNondegenerate_iff_injective`.

See more: kronheimer-mrowka-tait-colorings-instanton p.13
Convention: the linearised perturbation is added to the block on 1-forms; the operator is written on components in the frames of all charts, and used only on pairs of a section and a 1-form of the adjoint bundle, as in the source; star in coordinate order: atlases meant oriented, else a default. -/
def extendedHessian (B : FrameOneForm A) (u : FramePair A) : FramePair A :=
  (-covAdjoint g B u.2,
    starTwo g (covCurl B u.2) + π.gradientDeriv g L B u.2 - covDeriv B u.1)

/-- A critical point is non-degenerate: the extended Hessian has no kernel among the smooth
sections. On a closed oriented bifold it has none on the Sobolev completions either:
`InstantonWeb.exists_isNondegenerate_iff_injective`. There a critical point is non-degenerate
exactly when no section is parallel and the Hessian has no kernel among the one-forms in Coulomb
gauge: `InstantonWeb.isNondegenerate_iff_coulomb`. With strong marking no section is parallel, so
that a critical point is non-degenerate exactly when the Hessian has no kernel among these
one-forms: `InstantonWeb.MarkedConnection.isNondegenerate_iff`.

See more: kronheimer-mrowka-tait-colorings-instanton p.18 -/
def IsNondegenerate (B : FrameOneForm A) : Prop :=
  ∀ u : FramePair A, P.IsZeroForm u.1 → P.IsOneForm u.2 →
    (∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B u).1 i x = 0 ∧
      (extendedHessian g π L B u).2 i x = 0) → u = 0

/-- A path of pairs is exponentially small for the times in `T`, with all derivatives, uniformly
on each compact set of each chart. -/
def IsExpSmall (T : Set ℝ) (u : ℝ → FramePair A) : Prop :=
  ∃ δ > 0, ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A.domain i → ∀ k : ℕ, ∃ c : ℝ,
    ∀ t ∈ T, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
          c * Real.exp (-δ * |t|) ∧
        ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
          c * Real.exp (-δ * |t|)

variable (P) in
/-- The smooth decaying sections over the cylinder. -/
def cylinderSections : Set (ℝ → FramePair A) :=
  {u | (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i)) ∧
    IsExpSmall univ u}

/-- The path `B` is a trajectory from `α` to `β`: a smooth path of connections on the marked
bundle with `dB/dt + *F_B + V(B) = 0` that approaches its ends exponentially. Between non-degenerate
critical points of a closed bifold these are all the smooth gradient lines that tend to `α` and `β`:
`InstantonWeb.isFlowLine_iff_tendsto`. On the product `ℝ × Y` they are the solutions of the
perturbed anti-self-duality equation: `InstantonWeb.isFlowLine_iff_selfDualPart_eq_zero`.

See more: kronheimer-mrowka-tait-colorings-instanton p.18
Convention: the downward gradient flow of `CS + f`, with `*F` the gradient of `CS`; exponential convergence, automatic at non-degenerate ends, is part of the notion. -/
def IsFlowLine (α β : FrameOneForm A) (B : ℝ → FrameOneForm A) : Prop :=
  (∀ t, P.IsConnection (B t)) ∧
    (∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) ∧
    (∀ t i μ, ∀ x ∈ A.domain i,
      deriv (fun s => B s i x μ) t + vectorField g π L (B t) i x μ = 0) ∧
    IsExpSmall (Iic 0) (fun t => ((0 : FrameZeroForm A), B t - α)) ∧
    IsExpSmall (Ici 0) (fun t => ((0 : FrameZeroForm A), B t - β))

/-- The linearised operator `d/dt + D_{B t}`: the linearised equation with gauge fixing. -/
def linearizedOperator (B : ℝ → FrameOneForm A) (u : ℝ → FramePair A) : ℝ → FramePair A :=
  fun t =>
    (fun i x => deriv (fun s => (u s).1 i x) t, fun i x μ => deriv (fun s => (u s).2 i x μ) t) +
      extendedHessian g π L (B t) (u t)

/-- Two paths of pairs agree on the charts. -/
def AgreeOnCharts (u v : ℝ → FramePair A) : Prop :=
  ∀ t i, ∀ x ∈ A.domain i, (u t).1 i x = (v t).1 i x ∧ (u t).2 i x = (v t).2 i x

/-- The linearised operator along `B` is onto. -/
def IsRegular (B : ℝ → FrameOneForm A) : Prop :=
  ∀ v ∈ cylinderSections P, ∃ u ∈ cylinderSections P,
    AgreeOnCharts (linearizedOperator g π L B u) v

/-- The linearised operator along `B` has index `d`: the difference of the dimensions of its kernel
and of its cokernel, which are finite.  Along a trajectory between non-degenerate critical points of
a closed bifold it is the Fredholm index of `d/dt + D_B` from the Sobolev completion `L²_1` to `L²`:
`InstantonWeb.exists_isFredholm_hasIndex_iff`.  It is also the spectral flow of the operators `D_B`,
the extended Hessians: `InstantonWeb.hasIndex_iff_isSpectralFlow`.

See more: kronheimer-mrowka-tait-colorings-instanton p.18
Convention: the Fredholm index on smooth exponentially decaying sections, which at non-degenerate ends is that of the Sobolev completions and equals the spectral flow. -/
def HasIndex (B : ℝ → FrameOneForm A) (d : ℤ) : Prop :=
  ∃ (k m : ℕ) (v : Fin k → ℝ → FramePair A) (z : Fin m → ℝ → FramePair A),
    (k : ℤ) - m = d ∧ LinearIndependent ℝ v ∧
      (∀ j, v j ∈ cylinderSections P ∧ AgreeOnCharts (linearizedOperator g π L B (v j)) 0) ∧
      (∀ u ∈ cylinderSections P, AgreeOnCharts (linearizedOperator g π L B u) 0 →
        u ∈ Submodule.span ℝ (range v)) ∧
      (∀ j, z j ∈ cylinderSections P) ∧
      ∀ y ∈ cylinderSections P, ∃! c : Fin m → ℝ, ∃ u ∈ cylinderSections P,
        AgreeOnCharts (linearizedOperator g π L B u + ∑ j, c j • z j) y

/-- A solution with the index given by `hasIndex` is regular if that index is at most `k`: the
regularity that a `k`-good perturbation asks of each solution. -/
def RegularUpTo (k : ℤ) (hasIndex : ℤ → Prop) (regular : Prop) : Prop :=
  ∀ d ≤ k, hasIndex d → regular

/-- The same data of a cylinder function for another atlas of the bifold: they name no chart. -/
def CylinderDatum.onAtlas {n : ℕ} {A : BifoldAtlas n I M S} (D : CylinderDatum A U w)
    (B : BifoldAtlas n I M S) : CylinderDatum B U w :=
  { D with }

/-- The same perturbation for another atlas of the bifold. -/
def Perturbation.onAtlas {n : ℕ} {A : BifoldAtlas n I M S} (π : Perturbation A U w)
    (B : BifoldAtlas n I M S) : Perturbation B U w :=
  List.map (fun t : ℝ × CylinderDatum A U w => (t.1, t.2.onAtlas B)) π

/-- The perturbation is `k`-good: every critical point is non-degenerate, and every trajectory of
index at most `k` is regular.  This is asked on every bifold bundle.  A bundle has frames over small
charts and need not have them over the given ones, so the marked connections are those over all
atlases `B` whose charts are restrictions of the given charts.  On a closed oriented bifold with
convex charts this is the condition on Sobolev completions: along every trajectory of index at most
`k` the operator `d/dt + D_B` maps `L²_1` onto `L²` (`InstantonWeb.isGoodUpTo_iff_surjective`).

See more: kronheimer-mrowka-tait-colorings-instanton p.18
Convention: the bundles are framed over the charts of any atlas of restrictions of the given charts, so every bifold bundle counts; the dimension of a component of trajectories is its index; as on the page, non-degeneracy of the critical set is part of the notion. -/
def IsGoodUpTo (k : ℤ) : Prop :=
  ∀ (B : BifoldAtlas 3 I M S) (f : B.Index → A.Index) (h : BifoldMetric B), B.IsRestriction A f →
    (∀ j, EqOn (h.gram j) (g.gram (f j)) (B.domain j)) →
    ∀ c : MarkedConnection B U w, c.form ∈ criticalForms h (π.onAtlas B) c.spin →
      IsNondegenerate h (π.onAtlas B) c.spin c.form ∧
        ∀ β ∈ criticalForms h (π.onAtlas B) c.spin, ∀ b : ℝ → FrameOneForm B,
          IsFlowLine h (π.onAtlas B) c.spin c.form β b →
            RegularUpTo k (HasIndex h (π.onAtlas B) c.spin b) (IsRegular h (π.onAtlas B) c.spin b)

/-- Auxiliary data for the instanton homology of a marked 3-dimensional bifold: an oriented atlas
with convex charts, a bifold metric and a perturbation, a finite sum of cylinder functions, which is
2-good.  Every bifold has an atlas with convex charts
(`InstantonWeb.BifoldAtlas.exists_convex_domain`), and over convex charts every bifold bundle has a
frame on each (`InstantonWeb.BifoldAtlas.IsRestriction.exists_isBundleIso`).  Data over two atlases
of one marked bifold, with the same metric and perturbation, have isomorphic homology
(`InstantonWeb.FloerData.nonempty_homology_equiv`).  Such data exist for every web
(`FurtherProofs.WebHomology.nonempty_sharpData`), and for every metric on a closed connected
bifold whose flat marked connections are irreducible over a connected part of the marked region
(`FurtherProofs.Orbifold.Official.exists_isGoodUpTo`).

See more: kronheimer-mrowka-tait-colorings-instanton p.19
Convention: the bifold structure and orientation come with the atlas, whose charts are convex; only 2-goodness of the finite sum is asked, which good perturbations have and which suffices for the complex; any bifold and marking are admitted, closed bifolds with strong marking being the source's case. -/
structure FloerData (I : ModelWithCorners ℝ E H) (S U w : Set M) where
  /-- The bifold structure. -/
  atlas : BifoldAtlas 3 I M S
  /-- It is oriented. -/
  isOriented : atlas.IsOriented
  /-- The charts are convex, so that every bundle has a frame on each. -/
  convex_domain : ∀ i, Convex ℝ (atlas.domain i)
  /-- The metric. -/
  metric : BifoldMetric atlas
  /-- The perturbation. -/
  perturbation : Perturbation atlas U w
  /-- The perturbation is good. -/
  isGood : IsGoodUpTo metric perturbation 2

namespace FloerData

variable (a : FloerData I S U w)

/-- A critical marked connection. -/
abbrev CriticalPoint : Type _ :=
  {c : MarkedConnection a.atlas U w // c.form ∈ criticalForms a.metric a.perturbation c.spin}

/-- The critical points up to isomorphism of marked connections: the generators of the complex.
Every bifold bundle occurs, since the charts of the data are convex. At these classes the derivative
of the perturbed Chern-Simons functional vanishes: `InstantonWeb.exists_surjective_criticalSet`.
Over two atlases the same data have the same classes:
`InstantonWeb.FloerData.exists_criticalClass_equiv`. On a closed connected bifold these are also the
classes of the critical points of class `L²_k`, for each `k ≥ 3`:
`InstantonWeb.FloerData.exists_equiv_sobolevCriticalSet`.

See more: kronheimer-mrowka-tait-colorings-instanton p.18
Convention: the bundle varies with the connection; classes are formed on any bifold and marking, and are finitely many in the source's case of a closed bifold with strong marking. -/
def CriticalClass : Type _ := criticalSet a.metric a.perturbation

/-- A trajectory of index one between two classes, on some marked bundle. -/
def Trajectory (x y : a.CriticalClass) : Type _ :=
  {T : MarkedConnection a.atlas U w × (ℝ → FrameOneForm a.atlas) //
    ∃ (hx : T.1.form ∈ criticalForms a.metric a.perturbation T.1.spin) (β : FrameOneForm a.atlas)
      (hy : β ∈ criticalForms a.metric a.perturbation T.1.spin),
      IsFlowLine a.metric a.perturbation T.1.spin T.1.form β T.2 ∧
        HasIndex a.metric a.perturbation T.1.spin T.2 1 ∧ Quot.mk _ ⟨T.1, hx⟩ = x ∧
          Quot.mk _ ⟨⟨T.1.bundle, β, hy.1, T.1.spin, T.1.isMarking⟩, hy⟩ = y}

/-- The trajectories of index one between two classes, up to isomorphism and translation in
time. -/
def UnparametrisedTrajectory (x y : a.CriticalClass) : Type _ :=
  Quot fun T T' : a.Trajectory x y => ∃ (τ : FrameZeroForm a.atlas) (s : ℝ),
    T.1.1.bundle.IsBundleIso T'.1.1.bundle τ ∧
      T.1.1.spin.IsCompatible T'.1.1.spin (U \ (S ∪ w)) τ ∧
        ∀ t, Carries τ (T.1.2 (t + s)) (T'.1.2 t)

/-- The chain group: the vector space over `ZMod 2` on the classes of critical points. -/
abbrev Chain : Type _ := a.CriticalClass →₀ ZMod 2

/-- The differential: the entry from `x` to `y` is the number of trajectories of index one from
`x` to `y` up to translation, modulo two. Its square is zero on every closed connected bifold with
strong marking (`InstantonWeb.FloerData.differential_comp_self`), so for every web
(`InstantonWeb.SharpData.differential_comp_self`). It does not depend on the atlas, by
`InstantonWeb.FloerData.exists_differential_eq`. On a closed connected bifold these numbers are
finite and are the entries of the differential, so that no default value is met
(`InstantonWeb.FloerData.differential_single_apply`).

See more: kronheimer-mrowka-tait-colorings-instanton p.19
Convention: trajectories are taken on any bundle up to isomorphism; by default an infinite count is zero, and so is the image of a generator whose row has infinitely many non-zero entries; 2-good data on a closed bifold with strong marking, the source's case, meet neither default. -/
def differential : a.Chain →ₗ[ZMod 2] a.Chain :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ᶠ y, Finsupp.single y ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2)

/-- The cycles of the complex. -/
def cycles : Submodule (ZMod 2) a.Chain := LinearMap.ker a.differential

/-- The boundaries among the cycles. -/
def boundaries : Submodule (ZMod 2) a.cycles :=
  (LinearMap.range a.differential).comap a.cycles.subtype

/-- The instanton homology of the marked bifold with coefficients in `ZMod 2`, formed with given
auxiliary data: the cycles modulo those of them that are boundaries. On a closed connected bifold
with strong marking this is the homology of a complex, since the square of the differential is zero:
`InstantonWeb.FloerData.differential_comp_self`. For the data of a web the group does not depend on
them: `InstantonWeb.SharpData.exists_homology_equiv`.

See more: kronheimer-mrowka-tait-colorings-instanton p.17
Convention: the group of given data, which need only be 2-good and may lie on any bifold and marking; that the square of the differential is zero and that the group is independent of the data are theorems for closed bifolds with strong marking, and neither is built in. -/
def homology : Type _ :=
  a.cycles ⧸ a.boundaries

instance : AddCommGroup a.homology :=
  inferInstanceAs (AddCommGroup (a.cycles ⧸ a.boundaries))

instance : Module (ZMod 2) a.homology :=
  inferInstanceAs (Module (ZMod 2) (a.cycles ⧸ a.boundaries))

end FloerData

end InstantonWeb
