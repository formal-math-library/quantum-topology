/-
The knots of the 3-sphere that Berge enumerated.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.LensSpace
import Canon.Manifold3.SurgeryMap
import Canon.FurtherTheorems.BergePair

/-!
# The Berge knots

A doubly primitive knot lies on a Heegaard surface of genus two of the 3-sphere, and the surgery on
it with the framing of the surface is a lens space.  The core of the new solid torus is a knot in
this lens space, the dual knot.  Berge enumerated doubly primitive knots; his list names each of
them by the homology class of the dual knot.

## Main definitions

* `FurtherTheorems.BergeKnots.IsDualKnot T K'`: the knot `K'` is the core of the new solid torus of the
  surgery with the framing of the tube `T`.
* `FurtherTheorems.BergeKnots.HasCoreClass γ k`: the loop `γ` of a lens space is homologous to `k`
  times the core of a solid torus of its splitting of genus one.
* `FurtherTheorems.BergeKnots.IsBergeClass p q k`: the class `k` of the lens space `L(p, q)` is on
  Berge's list.
* `FurtherTheorems.BergeKnots.IsBergeKnot K`: the knot `K` is on Berge's list.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- Let `T` be a tube of the knot `K` of the 3-sphere.  The knot `K'` of the 3-manifold `M` is the
**dual knot** of the surgery on `K` framed by the parallel of `T`: `M` is the result of this
surgery, and `K'` runs along the core of the new solid torus, the part of `M` that does not come
from the complement of `K`.

See more: greene-lens-space-realization p.2
Convention: any knot and any integral framing, the source's case being a surgery that gives a lens space; the framing is that of a tube, which preserves the orientation of the sphere. -/
def IsDualKnot {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (K' : Knot.Link (𝓡 3) M 1) : Prop :=
  ∃ (oM : Manifold.Orientation (𝓡 3) M) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T ![0] ![1] oM g ∧
      K'.carrier = (g '' K.carrierᶜ)ᶜ

/-- The point `(0, exp (i t))` of the unit sphere of `ℂ²`. -/
def corePoint (t : ℝ) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[0, Complex.exp (t * Complex.I)], by
    simp [EuclideanSpace.norm_eq, Complex.norm_exp_ofReal_mul_I]⟩

/-- The loop `γ`, of period `2π`, in the lens space `L(p, q)` is **homologous to `k` times the
core** `b`, the image of the circle `z = 0` of `S³ ⊂ ℂ²` run through once: it is freely homotopic to
the loop that runs `k` times along `b`.  As the fundamental group is abelian, homologous loops are
freely homotopic.

See more: greene-lens-space-realization p.3 ; greene-lens-space-realization p.11
Convention: the core is the circle `z = 0`, for which the source's rule `q = -k²` modulo `p` holds; the other core, `w = 0`, has class `q`.  In the intended use `p` is positive and prime to `q`; then every loop has a class, unique modulo `p`. -/
def HasCoreClass {p : ℕ} {q : ℤ} (γ : ℝ → Manifold3.LensSpace p q) (k : ℤ) : Prop :=
  ∃ F : C(I × ℝ, Manifold3.LensSpace p q), (∀ t, F (0, t) = γ t) ∧
    (∀ t, F (1, t) = Manifold3.LensSpace.mk p q (corePoint (k * t / p))) ∧
    ∀ s t, F (s, t + 2 * Real.pi) = F (s, t)

/-- The homology class `k` of the lens space `L(p, q)` is that of a knot on Berge's list: the pair
`(p, k)` is in the table, and `q` is `-k²` modulo `p`. -/
def IsBergeClass (p : ℕ) (q k : ℤ) : Prop :=
  IsBergePair p k ∧ (p : ℤ) ∣ q + k ^ 2

/-- The knot `K` of the 3-sphere is a **Berge knot**, one of the doubly primitive knots that Berge
enumerated: it is isotopic, up to reversal, to a knot `k` on a Heegaard surface of genus two which
is primitive in both handlebodies, and the surgery on `k` with the framing of the surface is a lens
space in which the class of the dual knot is on Berge's list.

See more: greene-lens-space-realization p.1 ; greene-lens-space-realization p.3
Convention: the surgery slope may have either sign, so that the mirror image of a Berge knot is one, and the dual knot may be oriented in either way. -/
def IsBergeKnot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (k : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube k),
    Manifold3.IsSmoothHeegaardSplitting 2 H₁ H₂ ∧ K.UnorientedEquivalent k ∧
      Manifold3.IsPrimitiveCurve H₁ k ∧ Manifold3.IsPrimitiveCurve H₂ k ∧
      (∀ t s : ℝ, T 0 (t, s) ∈ H₁ ∩ H₂) ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (K' : Knot.Link (𝓡 3) M 1) (p : ℕ) (q c : ℤ)
        (h : M ≃ₜ Manifold3.LensSpace p q),
        IsDualKnot T K' ∧ HasCoreClass (fun t => h (K' 0 t)) c ∧ IsBergeClass p q c

end FurtherTheorems.BergeKnots
