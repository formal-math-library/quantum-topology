/-
The axioms of a conformal net.
-/
import Canon.ConformalNet.Net
import Canon.Subfactor.GeneratedAlgebra
import Canon.VonNeumann.SpatialTensor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Conformal nets

A conformal net is an isotonic net that is continuous and satisfies locality, strong additivity,
the split property, inner covariance and the vacuum sector axiom.

## Main definitions

* `ConformalNet.Net.SatisfiesAxioms`: the axioms, on spaces of any size.
* `ConformalNet.Net.IsConformal`: the axioms on separable spaces.
-/

open Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Interval

variable {I J : Interval}

/-- A sequence of embeddings converges in the smooth topology: extensions to the line converge
uniformly on the interval with all derivatives. -/
def Emb.TendstoSmooth (f : ℕ → Emb I J) (g : Emb I J) : Prop :=
  ∃ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, ContDiff ℝ ∞ (F n)) ∧ ContDiff ℝ ∞ G ∧
    (∀ n (x : I.carrier), F n x = f n x) ∧ (∀ x : I.carrier, G x = g x) ∧
    ∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k G) atTop
      I.carrier

/-- The interval `[lo, m]` with its left end `lo` shared with `I`. -/
def initial (I : Interval) {m : ℝ} (h : I.lo < m) : Interval := ⟨I.lo, m, h⟩

/-- The interval `[m, hi]` with its right end `hi` shared with `I`. -/
def final (I : Interval) {m : ℝ} (h : m < I.hi) : Interval := ⟨m, I.hi, h⟩

/-- The double of an interval across its left end. -/
def doubleLo (J : Interval) : Interval :=
  ⟨2 * J.lo - J.hi, J.hi, by linarith [J.lt]⟩

/-- The double of an interval across its right end. -/
def doubleHi (J : Interval) : Interval :=
  ⟨J.lo, 2 * J.hi - J.lo, by linarith [J.lt]⟩

/-- The reflected copy of an interval in its double across the left end. -/
def reflectLo (J : Interval) : Emb J J.doubleLo :=
  ⟨fun x => ⟨2 * J.lo - x, by obtain ⟨a, b⟩ := x.2; constructor <;> simp only [doubleLo] <;> linarith⟩,
    fun x => 2 * J.lo - x, contDiff_const.sub contDiff_id, fun x => ⟨rfl, by simp⟩⟩

/-- The reflected copy of an interval in its double across the right end. -/
def reflectHi (J : Interval) : Emb J J.doubleHi :=
  ⟨fun x => ⟨2 * J.hi - x, by obtain ⟨a, b⟩ := x.2; constructor <;> simp only [doubleHi] <;> linarith⟩,
    fun x => 2 * J.hi - x, contDiff_const.sub contDiff_id, fun x => ⟨rfl, by simp⟩⟩

end Interval

namespace Net

/-- For the net `A`, the two actions of an interval `J` on the standard form of an algebra `M`,
from the left along `j` and from the right along its mirror image, extend to a normal
representation of the algebra of the double `D`, into which `σ` embeds `J` and `τ` its mirror
image. -/
def ExtendsToDouble (A : Net) {J D : Interval} (M : VonNeumannAlgCat.{0})
    (j : (A.alg J).Elements → M.Elements) (σ τ : Interval.Emb J D) : Prop :=
  ∃ (S : StandardForm M.alg)
    (Φ : (A.alg D).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)),
    IsNormalMap (fun z => Φ z) ∧ (∀ x, Φ (A.map σ x) = S.rep (j x)) ∧
      ∀ x, Φ (A.map τ x) = (S.right (j x)).unop

/-- The conditions that define a conformal net, on spaces of any size: continuity, locality,
strong additivity, the split property, inner covariance and the vacuum sector axiom at both ends.

See more: bdh-conformal-nets-iv p.7
See more: standard notion (Bartels, Douglas, Henriques, Conformal nets I, Definition 1.1)
Convention: the axioms of a conformal net on spaces of any size: separability, standing in the source, is added in `IsConformal`; continuity is from the smooth topology on embeddings to the pointwise norm topology on preduals, tested on sequences and vector functionals. -/
structure SatisfiesAxioms (A : Net) : Prop where
  /-- Continuity in the embedding. -/
  continuous : ∀ {I J : Interval} (f : ℕ → Interval.Emb I J) (g : Interval.Emb I J),
    Interval.Emb.TendstoSmooth f g → ∀ ξ η : (A.alg J).space, ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ x : (A.alg I).Elements, ‖x.1‖ ≤ 1 →
        ‖⟪ξ, (A.map (f n) x).1 η⟫_ℂ - ⟪ξ, (A.map g x).1 η⟫_ℂ‖ ≤ ε
  /-- Locality. -/
  locality : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
    Disjoint (interior f.range) (interior g.range) →
      ∀ x y, A.map f x * A.map g y = A.map g y * A.map f x
  /-- Strong additivity. -/
  strongAdditivity : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
    f.range ∪ g.range = K.carrier →
      (A.alg K).alg.IsGeneratedBy
        (Set.range (fun x => (A.map f x).1) ∪ Set.range (fun y => (A.map g y).1))
  /-- The split property. -/
  split : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
    f.IsPreserving → g.IsPreserving → Disjoint f.range g.range →
      ∃ Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (A.alg J).alg) (A.alg K).alg,
        (∀ x, Φ (leftFactor _ x) = A.map f x) ∧ ∀ y, Φ (rightFactor _ y) = A.map g y
  /-- Inner covariance. -/
  innerCovariance : ∀ {I : Interval} (f : Interval.Emb I I), f.range = I.carrier →
    (∃ ε > (0 : ℝ), ∀ x : I.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f x = x) →
    ∃ u ∈ unitary (A.alg I).Elements, ∀ x, A.map f x = u * x * star u
  /-- The vacuum sector axiom at a left end. -/
  vacuumSectorLo : ∀ (I : Interval) {m : ℝ} (h : I.lo < m) (h' : m < I.hi),
    A.ExtendsToDouble (A.alg I)
      (A.map (Interval.Emb.incl (I := I.initial h) (J := I) (le_refl I.lo) h'.le))
      (Interval.Emb.incl (J := (I.initial h).doubleLo)
        (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
      (I.initial h).reflectLo
  /-- The vacuum sector axiom at a right end. -/
  vacuumSectorHi : ∀ (I : Interval) {m : ℝ} (h : m < I.hi) (h' : I.lo < m),
    A.ExtendsToDouble (A.alg I)
      (A.map (Interval.Emb.incl (I := I.final h) (J := I) h'.le (le_refl I.hi)))
      (Interval.Emb.incl (J := (I.final h).doubleHi) (le_refl m)
        (by simp only [Interval.doubleHi, Interval.final]; linarith))
      (I.final h).reflectHi

/-- An isotonic net on separable spaces is a conformal net when it is continuous and has the following
properties:
algebras of subintervals with disjoint interiors commute; the algebras of two subintervals that
cover an interval generate its algebra; for disjoint subintervals the product extends to the
spatial tensor product; a diffeomorphism that is the identity near the ends acts by an inner
automorphism; and for a proper subinterval sharing an end with `I` the left and right actions on
the standard form of `A(I)` extend to the interval glued from it and its mirror image at that end.
Separability is the standing hypothesis on the spaces and is kept apart from these conditions.

See more: bdh-conformal-nets-iv p.7
See more: standard notion (Bartels, Douglas, Henriques, Conformal nets I, Definition 1.1)
Convention: the spaces are separable, as standing in the source; continuity is from the smooth topology on embeddings to the pointwise norm topology on preduals, tested on sequences and vector functionals; the vacuum sector axiom is asked of some standard form, all of which are isomorphic. -/
structure IsConformal (A : Net) : Prop extends A.SatisfiesAxioms where
  /-- The spaces are separable. -/
  separable : ∀ I, TopologicalSpace.SeparableSpace (A.alg I).space

end Net

end ConformalNet
