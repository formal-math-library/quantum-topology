/-
Intersection Floer homology of decorated curves in the punctured torus.
-/
import Canon.BorderedFloer.DecoratedCurve
import Canon.Lemmas.BorderedFloer.TransverseFinite
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Intersection Floer homology of decorated curves

Two collections of decorated curves in the punctured torus in admissible position have a complex:
its basis is made of the crossings of a curve of the first with a curve of the second, tensored
with the two local systems, and its differential counts immersed bigons that
avoid the puncture, with the transport of the local systems along their sides.  All is said in
terms of lifts of the curves to the plane.

## Main definitions

* `BorderedFloer.DecoratedCurve.IsImage`: the image of a decorated curve under a map of the torus.
* `BorderedFloer.IsBigon`: immersed bigons between two curves.
* `BorderedFloer.BoundsImmersedAnnulus`: immersed annuli between two curves.
* `BorderedFloer.IsAdmissiblePair`: admissible positions.
* `BorderedFloer.bigonHomology`: the homology of the complex in any admissible position.
* `BorderedFloer.floerHomology`: the same for pulled tight positions, the Floer homology.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer

/-- The map of the plane is a lift of a homeomorphism of the punctured torus: a homeomorphism that
takes the lattice to itself and commutes with it up to an automorphism of the lattice. -/
def IsTorusLift (K : ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsHomeomorph K ∧ ∃ (A : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (p : ℤ × ℤ), K 0 = latticePoint p ∧
    ∀ x q, K (x + latticePoint q) = K x + latticePoint (A q)

/-- The identity is a lift of the identity. -/
theorem isTorusLift_id : IsTorusLift id :=
  ⟨IsHomeomorph.id, AddEquiv.refl _, 0, by simp [latticePoint, Prod.ext_iff], fun _ _ => rfl⟩

/-- The decorated curve `c'` is a pulled tight position of the image of `c` under the homeomorphism
of the punctured torus with the lift `K`: the curve of `c'` is essential and pulled tight, the image
of the curve of `c` is freely homotopic to it, possibly reversed, and the automorphisms are
conjugate, one of them inverted when its curve is reversed.

With the identity as `K` this says that `c'` is a pulled tight position of `c`, the same up to free
homotopy.  Self-intersections are pairs of parameters, so neither triple points nor overlapping
strands save any; the position of minimal length would depend on a metric and a peg radius.

See more: hrw-bordered-floer-homology p.4 ; hrw-bordered-floer-homology p.54
Convention: a homeomorphism of the punctured torus is a lift; c' is the same up to free homotopy, so with K = id a tight position of c; periodic stays so, same local system; pulled tight = essential, fewest self-intersections as parameter pairs among homotopic immersed curves, not p.71's metric peg-board form. -/
def DecoratedCurve.IsImage (K : ℝ × ℝ → ℝ × ℝ) (c c' : DecoratedCurve) : Prop :=
  c'.IsPulledTight ∧ IsTorusLift K ∧
    ∃ e : (Fin c.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c'.rank → ZMod 2),
    (IsFreelyHomotopic (fun t => K (c.curve t)) c'.curve ∧ ∀ v,
        e ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec v) =
          (c'.monodromy : Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)).mulVec (e v)) ∨
      (IsFreelyHomotopic (fun t => K (c.curve t)) (fun t => c'.curve (-t)) ∧ ∀ v,
        e ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec v) =
          ((c'.monodromy⁻¹ : GL (Fin c'.rank) (ZMod 2)) :
            Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)).mulVec (e v))

/-- The determinant of two vectors of the plane. -/
def cross (v w : ℝ × ℝ) : ℝ :=
  v.1 * w.2 - v.2 * w.1

/-- The curves cross transversely wherever their images in the torus meet. -/
def IsTransverse (γ γ' : ℝ → ℝ × ℝ) : Prop :=
  ∀ s t p, γ s = γ' t + latticePoint p → cross (deriv γ s) (deriv γ' t) ≠ 0

/-- The pairs of parameters in one period at which the two curves meet in the torus. -/
def intersectionParameters (γ γ' : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ico 0 1 ∧ x.2 ∈ Ico 0 1 ∧ ∃ p, γ x.1 = γ' x.2 + latticePoint p}

/-- Transverse immersed closed curves have finitely many pairs of parameters at which they meet in
one period. -/
theorem finite_intersectionParameters {γ γ' : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ)
    (hγ' : IsImmersedCurve γ') (h : IsTransverse γ γ') : (intersectionParameters γ γ').Finite :=
  (finite_crossings_of_transverse hγ hγ' h).subset fun _ ⟨hs, ht, hp⟩ =>
    ⟨⟨hs.1, by linarith [hs.2]⟩, ⟨ht.1, by linarith [ht.2]⟩, hp⟩

/-- The height of the sides of the model bigon. -/
def lensHeight (u : ℝ) : ℝ :=
  (1 - u ^ 2) / 2

/-- The model bigon: two parabolic sides meeting at right angles at `(-1, 0)` and `(1, 0)`. -/
def lens : Set (ℝ × ℝ) :=
  {z | |z.2| ≤ lensHeight z.1}

/-- There is an immersed bigon in the punctured torus from the crossing with the parameters
`(s, t)` to that with the parameters `(s', t')`: an orientation preserving immersion of the model
bigon in the plane without the lattice that takes the two corners to the two crossings, the lower
side along `γ` from `s` to `s'` and the upper side along a translate of `γ'` from `t` to `t'`.
So the bigon lies on the left of `γ` and on the right of `γ'` when both are followed from the
first crossing to the second.

See more: hrw-bordered-floer-homology p.17 ; hrw-bordered-floer-homology p.30
Convention: the parameters are those of lifts, so `s'` and `t'` range over all real numbers and, with `s` and `t`, determine the bigon up to homotopy; the orientation is that of the plane. -/
def IsBigon (γ γ' : ℝ → ℝ × ℝ) (s s' t t' : ℝ) : Prop :=
  ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ) (p : ℤ × ℤ),
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
    φ (-1) = s ∧ φ 1 = s' ∧ ψ (-1) = t ∧ ψ 1 = t' ∧
    (∀ z ∈ lens, 0 < cross (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)) ∧
      ∀ q, f z ≠ latticePoint q) ∧
    ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -lensHeight u) = γ (φ u) ∧
      f (u, lensHeight u) = γ' (ψ u) + latticePoint p

/-- The two curves cobound an immersed annulus in the punctured torus: an immersion of the strip
in the plane without the lattice, periodic up to a translation of the lattice, whose two sides
run along the two curves, each covering its curve a nonzero number of times, in either direction.

See more: hrw-bordered-floer-homology p.30
Convention: curves are lifts with period one, as in `IsClosedCurve`; for two curves that are not periodic both sides then cover once up to sign and a common multiple. -/
def BoundsImmersedAnnulus (γ γ' : ℝ → ℝ × ℝ) : Prop :=
  ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ) (p q : ℤ × ℤ) (e e' : ℤ),
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ e ≠ 0 ∧ e' ≠ 0 ∧
    (∀ x u, f (x + 1, u) = f (x, u) + latticePoint q ∧ φ (x + 1) = φ x + e ∧
      ψ (x + 1) = ψ x + e') ∧
    (∀ x, ∀ u ∈ Icc (0 : ℝ) 1, cross (fderiv ℝ f (x, u) (1, 0)) (fderiv ℝ f (x, u) (0, 1)) ≠ 0 ∧
      ∀ k, f (x, u) ≠ latticePoint k) ∧
    ∀ x, f (x, 0) = γ (φ x) ∧ f (x, 1) = γ' (ψ x) + latticePoint p

variable {r r' : ℕ}

/-- A transverse admissible position of two collections: every component of the first crosses
every component of the second transversely, and no two of them cobound an immersed annulus, so
that homotopic components are not apart, as a finger move achieves.

In such a position the crossings form a basis of the complex; by `finite_intersectionParameters`
they are finite in number.

See more: hrw-bordered-floer-homology p.30
See more: hrw-bordered-floer-homology p.54
See more: hrw-bordered-floer-homology p.72
Convention: both collections lie in one torus; the train tracks of p.30 cross transversely by construction, so for curves in any position transversality is written out (finiteness of crossings follows), and for transverse pairs the condition is the absence of annuli alone; tightness is asked in `IsImage`. -/
def IsAdmissiblePair (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve) : Prop :=
  ∀ c d, IsTransverse (C c).curve (C' d).curve ∧
    ¬ BoundsImmersedAnnulus (C c).curve (C' d).curve

/-- The basis of the complex: a crossing of two components with a basis vector of each of their two
local systems, the one of the second component written first. -/
abbrev FloerBasis (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve) : Type :=
  (i : Fin r × Fin r') × (intersectionParameters (C i.1).curve (C' i.2).curve ×
    (Fin (C' i.2).rank × Fin (C i.1).rank))

open Classical in
/-- The coefficient of the second basis element in the differential of the first, for two fixed
components: both sides of a bigon run from the first crossing to the second, so one whose sides
pass the parameter `0` of their circles `i` and `j` times sends `v ⊗ v'` to `Φⁱ v ⊗ Φ'ʲ v'`. -/
def bigonMatrix (c c' : DecoratedCurve) :
    Matrix (intersectionParameters c.curve c'.curve × (Fin c'.rank × Fin c.rank))
      (intersectionParameters c.curve c'.curve × (Fin c'.rank × Fin c.rank)) (ZMod 2) :=
  fun x y => ∑ᶠ n : ℤ × ℤ,
    if IsBigon c.curve c'.curve (x.1 : ℝ × ℝ).1 ((y.1 : ℝ × ℝ).1 + n.1) (x.1 : ℝ × ℝ).2
        ((y.1 : ℝ × ℝ).2 + n.2) then
      ((c'.monodromy ^ n.2 : GL (Fin c'.rank) (ZMod 2)) :
          Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)) y.2.1 x.2.1 *
        ((c.monodromy ^ n.1 : GL (Fin c.rank) (ZMod 2)) :
          Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)) y.2.2 x.2.2
    else 0

/-- The differential of the complex of two collections in admissible position. -/
def floerDifferential (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve)
    (h : IsAdmissiblePair C C') :
    (FloerBasis C C' → ZMod 2) →ₗ[ZMod 2] (FloerBasis C C' → ZMod 2) :=
  letI : ∀ i : Fin r × Fin r', Fintype (intersectionParameters (C i.1).curve (C' i.2).curve) :=
    fun i => (finite_intersectionParameters (C i.1).isImmersed (C' i.2).isImmersed
      (h i.1 i.2).1).fintype
  (Matrix.blockDiagonal' fun i : Fin r × Fin r' => bigonMatrix (C i.1) (C' i.2)).vecMulLinear

/-- The homology of the complex of two collections in admissible position, in any position of the
components: the kernel of the differential modulo the boundaries that lie in it, so that it needs
neither finitely many bigons nor a differential of square zero. -/
def bigonHomology (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve)
    (h : IsAdmissiblePair C C') : Type :=
  LinearMap.ker (floerDifferential C C' h) ⧸
    (LinearMap.range (floerDifferential C C' h)).submoduleOf
      (LinearMap.ker (floerDifferential C C' h))

instance (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve)
    (h : IsAdmissiblePair C C') : AddCommGroup (bigonHomology C C' h) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (floerDifferential C C' h) ⧸
    (LinearMap.range (floerDifferential C C' h)).submoduleOf
      (LinearMap.ker (floerDifferential C C' h))))

instance (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve)
    (h : IsAdmissiblePair C C') : Module (ZMod 2) (bigonHomology C C' h) :=
  inferInstanceAs (Module (ZMod 2) (LinearMap.ker (floerDifferential C C' h) ⧸
    (LinearMap.range (floerDifferential C C' h)).submoduleOf
      (LinearMap.ker (floerDifferential C C' h))))

/-- The intersection Floer homology of two collections of decorated curves, given by pulled tight
positions `C`, `C'` of them (or of their images) that form an admissible pair: the homology of the
complex spanned by the crossings tensored with the two local systems, whose differential counts
immersed bigons that do not cover the puncture, weighted by the transport along each side in its
direction from the first crossing to the second.

See more: hrw-bordered-floer-homology p.52 ; hrw-bordered-floer-homology p.17 ; hrw-bordered-floer-homology p.4
See more: hrw-bordered-floer-homology p.53
Convention: HF of classes by the bigon complex at pulled tight admissible C, C', images of any C₀, C₀' (finger moves give p.52's n-term); k copies = k-dim local system, A₁⊗A₂, first to second corner; F₂, ungraded; ker d mod boundaries in it, infinite sums 0: finite bigons, d²=0, independence are theorems. -/
def floerHomology (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve)
    (h : IsAdmissiblePair C C')
    {K K' : ℝ × ℝ → ℝ × ℝ} {C₀ : Fin r → DecoratedCurve} {C₀' : Fin r' → DecoratedCurve}
    (_hC : ∀ c, (C₀ c).IsImage K (C c)) (_hC' : ∀ d, (C₀' d).IsImage K' (C' d)) :
    ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2) (bigonHomology C C' h)

end BorderedFloer
