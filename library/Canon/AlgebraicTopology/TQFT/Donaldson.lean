/-
Donaldson's polynomial invariants of a closed oriented four-manifold.
-/
import Canon.Bordism.FundamentalClass
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.InstantonFloer.Framing
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Donaldson invariants

Let `P` be an `SU(2)`-bundle over a closed oriented Riemannian four-manifold `X`.  For a generic
metric the anti-self-dual connections on `P` modulo gauge form an oriented manifold, of an even
dimension `2d` if `b₁(X) + b⁺(X)` is odd.  A closed oriented surface in `X` gives a complex line
bundle over the connections, the Chern–Simons line bundle of the surface, and a generic section of
it vanishes on a submanifold of codimension two.  So `d` surfaces cut the moduli space down to
finitely many points, which are counted with signs.  In the stable range the number depends only on
the classes of the surfaces, and it is a polynomial of degree `d` on the second homology of `X`.

The instanton homology of three-manifolds is `InstantonFloer.Closed.homology`.

## Main definitions

* `ComplementaryLemmas.Donaldson.LineSection S`: sections of the Chern–Simons line bundle of a surface.
* `PrincipalBundle.DonaldsonData P o`: a metric and an orientation of the moduli space.
* `PrincipalBundle.DonaldsonData.Cut D`: surfaces that cut the moduli space down.
* `PrincipalBundle.DonaldsonData.IsInvariant D q`: the form `q` is the Donaldson invariant.
-/

open AlgebraicTopology CategoryTheory Gauge Matrix Set
open SingularInstanton (Border TransportSign)
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

universe w

namespace ComplementaryLemmas.Donaldson

section Surface

variable (S : BordismB.ClosedOrientedManifold 2)

/-- The forms of degree `k` on the surface `S` with values in the complex two-by-two matrices. -/
abbrev SurfaceForm (k : ℕ) : Type :=
  (p : S.carrier) → TangentSpace (𝓡 2) p [⋀^Fin k]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ

variable {S} in
/-- The number `∫ tr (ξ da)` for a one-form `a` and a function `ξ` on a surface. -/
def anomaly (a : SurfaceForm S 1) (ξ : SurfaceForm S 0) : ℝ :=
  Manifold.integral (𝓡 2) S.orientation fun p =>
    ((Complex.reCLM ∘L LinearMap.toContinuousLinearMap (traceLinearMap (Fin 2) ℝ ℂ)) ∘L
      ContinuousLinearMap.mul ℝ _ (ξ p ![])).compContinuousAlternatingMap
        (Manifold.extDeriv (𝓡 2) a p)

/-- A smooth section of the Chern–Simons line bundle over the connections of the trivial
`SU(2)`-bundle on the surface `S`: a function `s` of the connection form, smooth along smooth
families, which changes under an infinitesimal gauge transformation `ξ` by the rule
`ds (d_a ξ) = (i / 4π) (∫ tr (ξ da)) s (a)`.  So gauge transformations change `s` by phases and keep
its zeros.  On the quotient by gauge transformations `s` is a section of the line bundle whose
first Chern class is the slant product `μ(S)` of the second Chern class with `S`.

See more: standard notion (Chern–Simons line bundle of a surface)
Convention: level one; the rule is infinitesimal, which is enough because the gauge group of the trivial bundle on a surface is connected. -/
structure LineSection where
  /-- The function; its values on forms that are not connections are not used. -/
  toFun : SurfaceForm S 1 → ℂ
  /-- The rule of change under infinitesimal gauge transformations. -/
  hasDerivAt : ∀ a : Connection (𝓡 2) S.carrier (specialUnitaryGroup (Fin 2) ℂ),
    ∀ ξ ∈ lieAlgebraForms (𝓡 2) S.carrier (specialUnitaryGroup (Fin 2) ℂ) 0,
      HasDerivAt (fun t : ℝ => toFun (a.toFun + t • a.covariantExtDeriv ξ))
        (Complex.I / (4 * Real.pi) * anomaly a.toFun ξ * toFun a.toFun) 0
  /-- It is smooth along smooth families of connections. -/
  contDiff_comp : ∀ c : ℝ → Connection (𝓡 2) S.carrier (specialUnitaryGroup (Fin 2) ℂ),
    (∀ x₀, ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      Manifold.formInChartB (𝓡 2) x₀ (c z.1).toFun z.2) (univ ×ˢ (extChartAt (𝓡 2) x₀).target)) →
    ContDiff ℝ ∞ fun t => toFun (c t).toFun

end Surface

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The second homology group of `M` with integer coefficients. -/
abbrev SecondHomology : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of M)

variable {M} [IsManifold (𝓡 4) ∞ M]
  (P : MatrixBundle.{w} (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ))

/-- The families of forms of degree `k`, one for each member of the cover of `P`, with values in the
complex two-by-two matrices. -/
abbrev LocalForm (k : ℕ) : Type w :=
  P.ι → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ

/-- A trivialisation of the pull-back of the bundle `P` to the surface `S` by the map `f`: a section
`σ (p) = s i (f p) * τ i p` in terms of the local sections `s i` of `P`.

See more: standard textbooks
Convention: the function `τ i` is used only over the `i`-th member of the cover. -/
structure Trivialisation {S : BordismB.ClosedOrientedManifold 2} (f : S.carrier → M) where
  /-- The functions `τ i`. -/
  toFun : P.ι → S.carrier → Matrix (Fin 2) (Fin 2) ℂ
  /-- They are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (toFun i)
    (f ⁻¹' P.baseSet i)
  /-- Their values lie in the group. -/
  mem : ∀ i, ∀ p ∈ f ⁻¹' P.baseSet i, toFun i p ∈ specialUnitaryGroup (Fin 2) ℂ
  /-- They give one section. -/
  compatible : ∀ i j, ∀ p ∈ f ⁻¹' (P.baseSet i ∩ P.baseSet j),
    toFun i p = P.transition i j (f p) * toFun j p

variable {P}

/-- The connection form `τ⁻¹ f^*A τ + τ⁻¹ dτ` on the surface of a connection on `P`, given by its
local forms, in the trivialisation `τ`. -/
def Trivialisation.restrict {S : BordismB.ClosedOrientedManifold 2} {f : S.carrier → M}
    (τ : Trivialisation P f) (A : LocalForm P 1) : SurfaceForm S 1 := fun p =>
  let i := (P.exists_mem (f p)).choose
  (ContinuousLinearMap.mul ℝ _ (star (τ.toFun i p)) ∘L
      (ContinuousLinearMap.mul ℝ _).flip (τ.toFun i p)).compContinuousAlternatingMap
    (Manifold.pullback (𝓡 2) (𝓡 4) f (A i) p) +
  ContinuousAlternatingMap.ofSubsingleton ℝ _ (Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (star (τ.toFun i p))).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun i) p))

variable (P) in
/-- A closed oriented surface `S` with a smooth map to the four-manifold, a section of its
Chern–Simons line bundle and a trivialisation of the pull-back of the bundle `P`.  The connections
on `P` at which the section vanishes are the divisor. -/
abbrev Divisor : Type (max 1 w) :=
  Σ (S : BordismB.ClosedOrientedManifold 2) (f : ContMDiffMap (𝓡 2) (𝓡 4) S.carrier M ∞),
    LineSection S × Trivialisation P f

/-- The homology class of the surface. -/
def Divisor.homologyClass (V : Divisor P) : SecondHomology M :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom ⟨V.2.1, V.2.1.contMDiff.continuous⟩)).hom V.1.fundamentalClass

/-- The value of the section at a connection on `P`, given by its local forms. -/
def Divisor.value (V : Divisor P) (A : LocalForm P 1) : ℂ :=
  V.2.2.1.toFun (V.2.2.2.restrict A)

/-- The operator `a ↦ (d_A^* a, d_A^+ a)` on one-forms with values in the adjoint bundle, where
`d_A^* = -⋆d_A⋆` and `d_A^+` is the self-dual part of `d_A`.  At an anti-self-dual connection its
kernel is the tangent space of the moduli space, if the operator is surjective. -/
def deformationOperator
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M) (A : P.Connection)
    (a : LocalForm P 1) : LocalForm P 0 × LocalForm P 2 :=
  (fun i => -Manifold.hodgeStar g o 0
      (A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 (a j)) i),
    fun i => Manifold.selfDualPart g o (A.covariantExtDeriv a i))

/-- The pairs of a function and a self-dual two-form with values in the adjoint bundle. -/
def selfDualPairs
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M) :
    Set (LocalForm P 0 × LocalForm P 2) :=
  {t | t.1 ∈ P.adjointForms 0 ∧ t.2 ∈ P.adjointForms 2 ∧ ∀ i, Manifold.IsSelfDual g o (t.2 i)}

variable (P) in
/-- The functions of a one-form with values in the adjoint bundle that are continuous along smooth
curves of such forms. -/
def continuousForms : Set (LocalForm P 1 → ℝ) :=
  {q | ∀ c : ℝ → P.adjointForms 1,
    (∀ i x₀, ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Manifold.formInChartB (𝓡 4) x₀ ((c z.1).1 i) z.2) (univ ×ˢ P.chartDomain i x₀)) →
    Continuous fun t => q (c t).1}

/-- The border `b` is a framing of the operator `d_A^* + d_A^+`: with the unknowns and equations of
`b` it becomes bijective on smooth forms. -/
def IsFraming (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M) (A : P.Connection)
    (b : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2)) : Prop :=
  b.IsFraming (deformationOperator g o A) (P.adjointForms 1) (selfDualPairs g o)
    (continuousForms P)

/-- The connections `A` and `B` on `P` are gauge equivalent. -/
def GaugeEquivalent (A B : P.Connection) : Prop :=
  ∃ h : P.IsomorphismOn P univ, ∀ i, ∀ x ∈ P.baseSet i, B.form i x = h.pullbackForm A i i x

end ComplementaryLemmas.Donaldson

namespace PrincipalBundle

open ComplementaryLemmas.Donaldson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] (P : MatrixBundle.{w} (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ))
  (o : Manifold.Orientation (𝓡 4) M)

/-- The choices on which the Donaldson invariant of an `SU(2)`-bundle `P` over a closed oriented
four-manifold depends: a Riemannian metric and an orientation of the moduli space of anti-self-dual
connections.  The orientation is one of the determinant line of the operator `d_A^* + d_A^+` at
one connection `A`, given by a framing of the operator; it is carried to the other connections along
paths.  The index of the operator is the dimension of the moduli space for a generic metric; it has
to be an even number `2d`.

See more: atiyah-tqft-1988 p.12 ; standard
Convention: bundles are given by transition functions; by the index theorem `2d = 8 c₂ - 3 (1 - b₁ + b⁺)`; an orientation of the sum of `H¹` and `H⁺` fixes one of the two orientations of the moduli space. -/
structure DonaldsonData where
  /-- The Riemannian metric. -/
  metric : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)
  /-- A connection, not necessarily anti-self-dual. -/
  base : P.Connection
  /-- An orientation of the determinant line of the operator of this connection. -/
  framing : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2)
  /-- It is a framing. -/
  isFraming : IsFraming metric o base framing
  /-- Half of the dimension of the moduli space. -/
  degree : ℕ
  /-- The dimension is the index of the operator. -/
  index_eq : framing.n = framing.m + 2 * degree

namespace DonaldsonData

variable {P o} (D : DonaldsonData P o)

/-- Closed oriented surfaces in the four-manifold, `d` in number, with sections of their line
bundles, which cut the moduli space, of dimension `2d`, down to points. -/
abbrev Cut : Type (max 1 w) :=
  Fin D.degree → Divisor P

namespace Cut

variable {D} (C : D.Cut)

/-- The anti-self-dual connections at which all sections vanish. -/
def points : Set P.Connection :=
  {A | A.IsAntiSelfDual D.metric o ∧ ∀ i, (C i).value A.form = 0}

/-- The border of the derivatives of the sections at `A`, complex linear forms in number `d`. -/
def border (A : P.Connection) : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2) :=
  .ofComplex id 0 D.degree Fin.elim0
    (fun a i => deriv (fun t : ℝ => (C i).value (A.form + t • a)) 0) 0

/-- The sign `σ` compares the orientation of the moduli space at `A`, carried from the base
connection along the straight path, with the complex orientation of the values of the sections. -/
def HasSign (A : P.Connection) (σ : ℤ) : Prop :=
  ∃ c : ℝ → P.Connection, (∀ t, (c t).form = (1 - t) • D.base.form + t • A.form) ∧
    TransportSign (fun t => deformationOperator D.metric o (c t)) (P.adjointForms 1)
      (selfDualPairs D.metric o) (continuousForms P) D.framing (C.border A) σ

variable [T2Space M] [CompactSpace M]

/-- The cut is regular: the moduli space is smooth at every point of the cut and the sections are
transverse there, and no sequence of points runs off to an ideal connection, made of an
anti-self-dual connection `A'` on a bundle with smaller second Chern number and of points `x` at
which the rest of the curvature is concentrated.  So the cut has finitely many points. -/
def IsRegular : Prop :=
  (∀ A ∈ C.points, IsFraming D.metric o A (C.border A)) ∧
    ∀ (k : ℤ) (x : Multiset M) (P' : MatrixBundle.{0} (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ))
      (A' : P'.Connection), x ≠ 0 → P.HasSecondChernNumber o k →
        P'.HasSecondChernNumber o (k - x.card) → A'.IsAntiSelfDual D.metric o →
          ∃ i, (∀ y ∈ x, y ∉ range (C i).2.1) ∧ ∀ τ : Trivialisation P' (C i).2.1,
            (C i).2.2.1.toFun (τ.restrict A'.form) ≠ 0

/-- The cut is regular and `n` is the number of its points, up to gauge equivalence and counted with
signs. -/
def IsCount (n : ℤ) : Prop :=
  C.IsRegular ∧ ∃ (m : ℕ) (A : Fin m → P.Connection) (σ : Fin m → ℤ),
    (∀ j, A j ∈ C.points ∧ C.HasSign (A j) (σ j)) ∧
      (∀ B ∈ C.points, ∃! j, GaugeEquivalent (A j) B) ∧ n = ∑ j, σ j

end Cut

variable [T2Space M] [CompactSpace M]

/-- The form `q` of degree `d` on the second homology is the **Donaldson invariant** of the bundle
`P` over the closed oriented four-manifold.  Its value on the classes of `d` closed oriented
surfaces is the number of anti-self-dual connections, up to gauge equivalence and counted with
signs, at which transverse sections of the line bundles of the surfaces vanish: the value of the
product of the classes `μ(S)` of the surfaces on the moduli space.
The two orientations of the moduli space give opposite values, and if `b⁺ > 1` the invariant does
not depend on the metric.

See more: atiyah-tqft-1988 p.12 ; standard
Convention: a polynomial is given by its polar form, with integer values; `μ(S)` is the slant product of `c₂` with `S`; by Donaldson's theorems the form exists for a generic metric in the stable range; where the count depends on the surfaces or no regular surfaces exist, no form is the invariant. -/
def IsInvariant (q : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ) : Prop :=
  (∀ (C : D.Cut) (n : ℤ), C.IsCount n → q (fun i => (C i).homologyClass) = n) ∧
    ∀ v, ∃ (C : D.Cut) (n : ℤ), C.IsCount n ∧ (fun i => (C i).homologyClass) = v

end DonaldsonData

end PrincipalBundle
