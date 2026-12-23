/-
Pseudoholomorphic discs and spheres and their homology classes.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Pseudoholomorphic discs and spheres

A map of the closed unit disc is given by a function on the plane of which only the values on the
disc matter; a map of the sphere by a function on `ℂ ∪ {∞}`.

## Main definitions

* `JHolomorphic.IsHolomorphicOn J u S`: the equation `du ∘ i = J ∘ du` on a part of the plane.
* `JHolomorphic.IsDisc J L u`: discs with boundary on `L`.
* `JHolomorphic.IsSphere J v`: spheres.
* `JHolomorphic.discClass L u`, `JHolomorphic.sphereClass v`: the images of the positive
  generators of `H_2(D, ∂D; ℤ)` and `H_2(S²; ℤ)`.
-/

open Set Metric AlgebraicTopology
open Canon.Models.RiemannSphereOnePoint (sphereInv)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace JHolomorphic

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map `u` is **`J`-holomorphic on `S`**, an open set of the plane or one with its boundary such
as the closed disc: it is smooth on `S`, its derivative intertwines multiplication by `i` with `J`,
`du(i w) = J(du(w))` for every `w`, and derivatives within `S` are unique, so that the equation has a
meaning at every point of `S`.  When `J² = -1` it is `∂_s u + J(u) ∂_t u = 0` at `s + i t`.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139, §1.1 and §1.2; Viaclovsky, Topics in Differential Geometry, Definition
2.6; Wendl, Lectures on Symplectic Field Theory, arXiv:1612.01009
Convention: smooth means smooth up to the boundary of `S`, and the derivative is taken within `S`, which has to make it unique, as an open set and a disc do; as `J² = -1` is not asked, the equation is asked on every vector. -/
def IsHolomorphicOn (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (u : ℂ → M)
    (S : Set ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u S ∧
    (∀ z ∈ S, ∀ w : ℂ, mfderivWithin 𝓘(ℝ, ℂ) I u S z (Complex.I * w) =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z w)) ∧
    UniqueDiffOn ℝ S

variable {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {u : ℂ → M} {S : Set ℂ}

omit [IsManifold I ∞ M] in
/-- The equation of a holomorphic map on the vector `1`. -/
theorem IsHolomorphicOn.apply_one (h : IsHolomorphicOn J u S) {z : ℂ} (hz : z ∈ S) :
    mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ)) := by
  simpa using h.2.1 z hz 1

omit [IsManifold I ∞ M] in
/-- For a structure of square `-1` the equation on the vector `1` is enough. -/
theorem isHolomorphicOn_of_apply_one (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u S) (hS : UniqueDiffOn ℝ S)
    (h : ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) : IsHolomorphicOn J u S := by
  refine ⟨hu, fun z hz w => ?_, hS⟩
  have key : ∀ T : ℂ →ₗ[ℝ] TangentSpace I (u z), T Complex.I = J (u z) (T 1) →
      T (Complex.I * w) = J (u z) (T w) := fun T hT => by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
    have hIw : Complex.I * w = w.re • Complex.I + (-w.im) • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [hIw]
    nth_rewrite 3 [hw]
    simp only [map_add, map_smul, hT, hJ, neg_smul, smul_neg, map_neg]
  exact key (mfderivWithin 𝓘(ℝ, ℂ) I u S z).toLinearMap (h z hz)

/-- The map `u` is a **`J`-holomorphic disc** with boundary on `L`: it is `J`-holomorphic on the
closed unit disc, smooth up to the boundary, and sends the unit circle into `L`.

Original citation: Frauenfelder, Gromov convergence of pseudoholomorphic disks.
See more: Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139, §1.1 (after Frauenfelder, 2008) -/
def IsDisc (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (L : Set M) (u : ℂ → M) :
    Prop :=
  IsHolomorphicOn J u (closedBall 0 1) ∧ MapsTo u (sphere 0 1) L

/-- The map `v` of the Riemann sphere `ℂ ∪ {∞}` is a **`J`-holomorphic sphere**: it is
`J`-holomorphic in the coordinate `z` and in the coordinate `1 / z`.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139, §1.1 and §1.2; Viaclovsky, Topics in Differential Geometry, Definition
2.6; Wendl, Lectures on Symplectic Field Theory, arXiv:1612.01009 -/
def IsSphere (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (v : OnePoint ℂ → M) :
    Prop :=
  IsHolomorphicOn J (fun z : ℂ => v z) univ ∧
    IsHolomorphicOn J (fun z : ℂ => v (sphereInv (z : OnePoint ℂ))) univ

end Equation

/-- The map of the standard 2-simplex onto the closed unit disc: the affine map onto the triangle
with vertices `1, e^{2πi/3}, e^{4πi/3}`, followed by the radial stretching of the triangle onto
the disc.  It sends the boundary of the simplex onto the circle and is orientation preserving. -/
def discSimplex (t : stdSimplex ℝ (Fin 3)) : ℂ :=
  let p : ℂ := ∑ k : Fin 3,
    (t.1 k : ℂ) * Complex.exp (2 * Real.pi * ((k : ℕ) : ℂ) / 3 * Complex.I)
  ((1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2))) / ‖p‖) • p

/-- The map of the closed disc onto the sphere that collapses the boundary circle to `∞` and is
`z ↦ z / (1 - |z|)` inside, preserving orientation. -/
def discCollapse (z : ℂ) : OnePoint ℂ :=
  if ‖z‖ < 1 then ((z / (1 - ‖z‖ : ℝ) : ℂ) : OnePoint ℂ) else OnePoint.infty

variable {M : Type u} [TopologicalSpace M]

open Classical in
/-- The **class of a disc** `u` with boundary in `L` in `H_2(M, L; ℤ)`: the image `u_*[D, ∂D]` of
the fundamental class of the disc with its complex orientation, given by one singular simplex
which runs once positively over the disc with its faces in the circle. The disc has one class
`[D, ∂D]` whose boundary is the circle run once counterclockwise, and the class of `u` is its image,
by `JHolomorphic.exists_fundamentalClass`.

See more: standard textbooks
Convention: the value is `0` when `u` is not continuous on the disc or does not send the circle into `L`. -/
def discClass (L : Set M) (u : ℂ → M) :
    relativeHomology ℤ (univ : Set M) L (subset_univ L) 2 :=
  if h : Continuous (fun t => u (discSimplex t)) ∧ MapsTo u (sphere 0 1) L then
    relativeHomology.ofSimplex ℤ univ L (subset_univ L) 2 ⟨_, h.1⟩
  else 0

open Classical in
/-- The **class of a sphere** `v` in `H_2(M; ℤ)`: the image `v_*[S²]` of the fundamental class of
the Riemann sphere with its complex orientation, given by a simplex which runs once positively
over the sphere with its boundary at `∞`, less the constant simplex at the image of `∞`. The class
is that of the image of any fundamental cycle of the sphere:
`Checks.SphereClass.sphereClass_eq_push_fundamentalCycle`.

See more: standard textbooks
Convention: `H_2(M; ℤ)` is the homology of the pair `(M, ∅)`; the value is `0` when `v` is not continuous. -/
def sphereClass (v : OnePoint ℂ → M) :
    relativeHomology ℤ (univ : Set M) ∅ (subset_univ ∅) 2 :=
  if h : Continuous (fun t => v (discCollapse (discSimplex t))) then
    cycleClass ℤ (relativeChainComplex ℤ (univ : Set M) ∅ (subset_univ ∅)) 2
      (((toRelativeChainComplex ℤ (univ : Set M) ∅ (subset_univ ∅)).f 2).hom
        (singularChainComplexB.ofSimplex ℤ 2 ⟨fun t => ⟨v (discCollapse (discSimplex t)), mem_univ _⟩,
            h.subtype_mk _⟩ -
          singularChainComplexB.ofSimplex ℤ 2 (ContinuousMap.const _ ⟨v OnePoint.infty, mem_univ _⟩)))
  else 0

end JHolomorphic
