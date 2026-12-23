/-
The Hennings invariant and the invariant of integral homology spheres given by full twist forms:
statement.
-/
import Canon.Diagram.BottomClosure
import Canon.Hennings.BottomTangle
import Canon.Hennings.Invariant
import Canon.Hopf.Clasp
import Canon.Hopf.Integral
import Canon.Hopf.Ribbon
import Canon.Kirby.Surgery
import Canon.Manifold3.HomologySphere

/-!
# The Hennings invariant of integral homology spheres through full twist forms

Let `A` be a finite-dimensional factorizable ribbon Hopf algebra over a field `k`, with universal
R-matrix `R`, ribbon element `v` and a non-zero left integral `λ` on `A`.  The clasp element `c`
of `R` is non-degenerate, so there is a unique clasp form `L`, and the forms `T₊ = L(v, ·)` and
`T₋ = L(v⁻¹, ·)` are full twist forms, the only ones.  They define an invariant of integral
homology spheres: if `M` is obtained by surgery on the 3-sphere along the closure of an
algebraically split `0`-framed bottom tangle `T` with the framings changed to signs `εᵢ`, its
value is
`(T_ε₁ ⊗ ⋯ ⊗ T_εₙ)(J_T)`.  The statement says that this invariant is the Hennings invariant.

The Hennings invariant of a closed oriented 3-manifold is what the Hennings algorithm gives for
`A` and `λ`: the legs of the R-matrix are put as beads on the crossings of a diagram of a surgery
link and collected on each component, `λ` is applied to the products, and the sum is normalised
by the signature of the linking matrix (`Hennings.IsValue`).  The statement also gives the formula
for it in terms of the universal invariant of a bottom tangle whose closure is the surgery link
(`Hennings.IsBottomTangleInvariant`).  Both are relations between manifolds and scalars, and the
statement says that each manifold is in relation with one scalar.  The value of the invariant of
full twist forms on one presentation is `Hopf.twistFormInvariant`.  A bottom tangle is given by a
sliced diagram `w`.
-/

open scoped Manifold ContDiff
open TensorProduct

universe u₁ u₂ u₃

namespace Hennings

/-- The invariant of integral homology spheres given by the full twist forms of a factorizable
ribbon Hopf algebra is the Hennings invariant.

Let `A` be a finite-dimensional Hopf algebra over a field `k` with a universal R-matrix `R` and a
ribbon element `v`, factorizable, and let `λ` be a non-zero left integral on `A`.  Then:

* `λ(v)` and `λ(v⁻¹)` are not zero;
* with the clasp element `c` of `R`, the map `f ↦ (f ⊗ id)(c)` from the dual of `A` to `A` is
  bijective;
* the balancing element `u v⁻¹` is invertible; let `G` be this unit.  With it the Hennings
  algorithm for `A` and `λ` gives exactly one scalar `τ(M)` to every closed connected oriented
  3-manifold `(M, o)`, the Hennings invariant of `M`, whatever surgery link, diagram and base
  points are used;
* the Hennings invariant is given by the formula
  `τ(M) = λ(v⁻¹)^(-σ₊) λ(v)^(-σ₋) (λ ⊗ ⋯ ⊗ λ)((v^(-f₁) ⊗ ⋯ ⊗ v^(-fₘ)) J_T)`, on every way of
  obtaining `(M, o)` by surgery along the closure of a `0`-framed bottom tangle `T` with `m`
  components, the framings being changed to integers `fᵢ`;
* the Hennings invariant of the 3-sphere, oriented as the boundary of the 4-ball, is `1`;
* there is exactly one clasp form `L`, and it is ad-invariant;
* the forms `T₊ = L(v, ·)` and `T₋ = L(v⁻¹, ·)` are full twist forms, and every pair of full
  twist forms is this pair;
* every smooth integral homology sphere `M` with an orientation `o` is obtained by surgery on the
  3-sphere along the closure `K` of a bottom tangle with zero linking matrix, drawn by a sliced
  word `w` with `n` components, the framing of the `i`-th component of `K` being changed to a
  sign `εᵢ`;
* the number `(T_ε₁ ⊗ ⋯ ⊗ T_εₙ)(J_T)` is the same for all such ways of obtaining `(M, o)`;
* this number is the Hennings invariant `τ(M)`.

The Hennings algorithm is that of `Hennings.IsValue`, which takes a right integral and puts the
inverse of its R-matrix on the positive crossings.  For the left integral `λ` and `R` on the
positive crossings it is applied to the right integral `λ ∘ S` and to the ribbon structure
`(R₂₁⁻¹, v⁻¹)` of `A`, where `R⁻¹ = ∑ j, s j ⊗ t j`.

Convention: `Hennings.IsValue` takes a right integral and the inverse R-matrix on positive crossings, so it is applied to `λ ∘ S`, `R₂₁⁻¹`, `v⁻¹`; a positive full twist gives `v⁻¹`. An invariant is a relation satisfied by one scalar; that of twist forms is a number shared by all presentations.
Catalogue: qt-prop-hennings-invariant
First proved or stated (we believe): Habiro, Le (2016), Unified quantum invariants for integral homology spheres associated with simple Lie algebras [full twist forms, comparison stated]; Habiro (2005), Bottom tangles and universal invariants [bottom tangle formula for closed 3-manifolds]; Hennings (1996), Invariants of links and 3-manifolds obtained from Hopf algebras [the invariant]. -/
theorem twistFormInvariant_eq_bottomTangleValue
    (k : Type*) [Field k] (A : Type*) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (R : A ⊗[k] A) (v : A) (hv : Hopf.IsRibbonElement k R v) (hR : Hopf.IsFactorizable k R)
    {m : ℕ} (s t : Fin m → A) (hst : Ring.inverse R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : A →ₗ[k] k) (hlam : Hopf.IsLeftIntegralOn k lam) (hlam0 : lam ≠ 0) :
    lam v ≠ 0 ∧ lam (Ring.inverse v) ≠ 0 ∧
      Function.Bijective (fun f : Module.Dual k A =>
        TensorProduct.lid k A (f.rTensor A (Hopf.claspElement k R))) ∧
      ∃ G : Aˣ, (G : A) = Hopf.balancingElement k R v ∧
        (∀ {E : Type u₁} {H : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E]
          [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u₃) [TopologicalSpace M]
          [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
          [BoundarylessManifold I M] (o : Manifold.Orientation I M), Module.finrank ℝ E = 3 →
          (∃! x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v) M o x) ∧
            ∀ x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v) M o x ↔
              IsBottomTangleInvariant k R v lam M o x) ∧
        (∀ x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) x ↔
            x = 1) ∧
        ∃ L : A →ₗ[k] A →ₗ[k] k,
          (∀ L' : A →ₗ[k] A →ₗ[k] k, Hopf.IsClaspForm k R L' ↔ L' = L) ∧
          Hopf.IsAdInvariant₂ k L ∧
          Hopf.IsFullTwistForms k R v (L v) (L (Ring.inverse v)) ∧
          (∀ Tp Tm : A →ₗ[k] k, Hopf.IsFullTwistForms k R v Tp Tm →
            Tp = L v ∧ Tm = L (Ring.inverse v)) ∧
          ∀ {E : Type u₁} {H : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u₃) [TopologicalSpace M]
            [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M),
            Manifold3.IsIntegralHomologySphere I M →
            (∃ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
                (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
              Diagram.Sliced.IsBottomTangle w n ∧
              Diagram.Sliced.bottomLinkingMatrix w n = 0 ∧
              Diagram.Sliced.IsClosureLink w n K ∧
              Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o) ∧
            ∀ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
              (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
              Diagram.Sliced.IsBottomTangle w n →
              Diagram.Sliced.bottomLinkingMatrix w n = 0 →
              Diagram.Sliced.IsClosureLink w n K →
              Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o →
              (∀ (n' : ℕ) (w' : List (List Diagram.Elementary)) (ε' : Fin n' → ℤˣ)
                (K' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
                  n'),
                Diagram.Sliced.IsBottomTangle w' n' →
                Diagram.Sliced.bottomLinkingMatrix w' n' = 0 →
                Diagram.Sliced.IsClosureLink w' n' K' →
                Kirby.IsSurgery { toLink := K'.toLink, framing := fun i => (ε' i : ℤ) } M o →
                Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w ε =
                  Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w' ε') ∧
              ∀ x : k, IsValue (lam ∘ₗ HopfAlgebra.antipode k) G t s (Ring.inverse v) M o x ↔
                x = Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w ε :=
  sorry

end Hennings
