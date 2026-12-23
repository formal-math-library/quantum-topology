/-
Tubular neighbourhoods of links in 3-manifolds, link exteriors, meridians and parallels.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.ProductCurve

/-!
# Tubular neighbourhoods and exteriors of links

A tubular neighbourhood of a link `L` in a 3-manifold `M` is an embedding of solid tori
`S¹ × D²`, one for each component, whose cores `S¹ × {0}` are the components of `L`.  Here it is
data: a tube `T : Knot.Tube L` parametrizes the `i`-th solid torus by a smooth map of `ℝ × ℂ`,
`2π`-periodic in the first variable, and the solid torus is the image of the points `(t, w)` with
`‖w‖ ≤ 1`.

## Main definitions

* `Knot.Tube L`: tubular neighbourhoods of the link `L`.
* `Knot.Tube.exterior`: the link exterior, the complement of the open neighbourhood.
* `Knot.Tube.boundaryTorus`: the boundary tori.
* `Knot.Tube.openTube`, `Knot.Tube.closedTube`: the open and the closed neighbourhood.
* `Knot.Tube.meridian`, `Knot.Tube.parallel`: the meridian and the parallel (push-off) of a
  component, as knots on the boundary torus.
-/

open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A tubular neighbourhood of the link `L` in the 3-manifold `M`: for each component an
embedding of the solid torus `S¹ × D²` whose core `S¹ × {0}` is that component, the solid tori of
distinct components being disjoint.  The `i`-th solid torus is parametrized by
`toFun i : ℝ × ℂ → M`, a smooth map with injective differential that is `2π`-periodic in the first
variable and otherwise injective; the disc `D²` is the closed unit disc of `ℂ`, and the map embeds
all of `S¹ × ℂ`, so that the solid torus comes with a collar.

See more: purcell-hyperbolic-knot-theory p.14
Convention: a tubular neighbourhood as in differential topology: a smooth embedding of the plane bundle S¹ × ℂ over each component, whose closed unit disc bundle is the source's solid torus S¹ × D²; S¹ is ℝ modulo 2π, as for links; any number of components, any 3-manifold. -/
structure Tube (L : Link (𝓡 3) M n) where
  /-- The parametrization of the `i`-th solid torus. -/
  toFun (i : Fin n) : ℝ × ℂ → M
  /-- Each parametrization is smooth. -/
  contMDiff' (i : Fin n) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (toFun i)
  /-- Each parametrization has period `2π` in the first variable. -/
  periodic' (i : Fin n) (t : ℝ) (w : ℂ) : toFun i (t + 2 * Real.pi, w) = toFun i (t, w)
  /-- The differential of each parametrization is injective. -/
  mfderiv_injective' (i : Fin n) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (toFun i) p)
  /-- Distinct points of the solid tori have distinct images. -/
  injective' (i j : Fin n) (s t : ℝ) (w w' : ℂ) (h : toFun i (s, w) = toFun j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- The core of the `i`-th solid torus is the `i`-th component of the link. -/
  core' (i : Fin n) (t : ℝ) : toFun i (t, 0) = L i t

namespace Tube

variable {L : Link (𝓡 3) M n}

instance : CoeFun (Tube L) (fun _ => Fin n → ℝ × ℂ → M) := ⟨toFun⟩

/-- Each parametrization of a tube is smooth. -/
theorem contMDiff (T : Tube L) (i : Fin n) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) := T.contMDiff' i

/-- Each parametrization of a tube has period `2π` in the first variable. -/
theorem periodic (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T i (t + 2 * Real.pi, w) = T i (t, w) := T.periodic' i t w

/-- The differential of each parametrization of a tube is injective. -/
theorem mfderiv_injective (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) :=
  T.mfderiv_injective' i p

/-- Two points of the solid tori with the same image lie in the same solid torus, have the same
disc coordinate, and their circle coordinates differ by a multiple of the period. -/
theorem injective (T : Tube L) {i j : Fin n} {s t : ℝ} {w w' : ℂ}
    (h : T i (s, w) = T j (t, w')) : i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  T.injective' i j s t w w' h

/-- Two points of one solid torus with the same image have the same disc coordinate. -/
theorem disc_eq_of_apply_eq (T : Tube L) {i : Fin n} {s t : ℝ} {w w' : ℂ}
    (h : T i (s, w) = T i (t, w')) : w = w' :=
  (T.injective h).2.1

/-- The circle coordinates of two points of one solid torus with the same image differ by a
multiple of the period. -/
theorem exists_int_of_apply_eq (T : Tube L) {i : Fin n} {s t : ℝ} {w w' : ℂ}
    (h : T i (s, w) = T i (t, w')) : ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  (T.injective h).2.2

/-- The core of the `i`-th solid torus of a tube is the `i`-th component of the link. -/
theorem core (T : Tube L) (i : Fin n) (t : ℝ) : T i (t, 0) = L i t := T.core' i t

/-- The open tubular neighbourhood `N(L)` given by a tube: the union of the open solid tori,
the images of the points `(t, w)` with `‖w‖ < 1`. -/
def openTube (T : Tube L) : Set M := ⋃ i, T i '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)

/-- The closed tubular neighbourhood given by a tube: the union of the solid tori, the images of
the points `(t, w)` with `‖w‖ ≤ 1`. -/
def closedTube (T : Tube L) : Set M := ⋃ i, T i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1)

/-- The exterior of the link with respect to a tube: the complement `M − N(L)` of the open
tubular neighbourhood, which contains the boundary tori.

See more: purcell-hyperbolic-knot-theory p.14
See more: gukov-a-polynomial p.13
Convention: the open neighbourhood removed is that of a given tube, the image of the open unit discs, as the sources' N(K) is a chosen regular neighbourhood; the ambient space is any 3-manifold, the sources' case being the 3-sphere. -/
def exterior (T : Tube L) : Set M := T.openTubeᶜ

/-- The `i`-th boundary torus of a tube: the image of the points `(t, w)` with `‖w‖ = 1`, the
common boundary of the `i`-th solid torus and of the exterior.

See more: le-tran-aj-conjecture p.4
See more: gukov-a-polynomial p.13
Convention: the boundary of the solid torus around the i-th component, for a given tube, as a subset of the ambient 3-manifold; for a knot it is the boundary torus of the exterior. -/
def boundaryTorus (T : Tube L) (i : Fin n) : Set M :=
  T i '' (Set.univ ×ˢ Metric.sphere (0 : ℂ) 1)

/-- The meridian of the `i`-th component with respect to a tube: the knot `θ ↦ T i (0, e^{iθ})`
on the `i`-th boundary torus, the boundary of the disc `T i ({0} × D²)` of the solid torus over
the parameter `0` of the component, run through counterclockwise in the disc coordinate. -/
noncomputable def meridian (T : Tube L) (i : Fin n) : Link (𝓡 3) M 1 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun _ θ := T i (0, Complex.exp (θ * Complex.I))
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff i) contDiff_const contDiff_cexp_mul_I
  periodic' _ θ := by
    have h : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [h]
  mfderiv_ne_zero' _ θ := by
    refine mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_const θ (0 : ℝ))
      (hasDerivAt_cexp_mul_I θ) (Or.inr ?_) (T.mfderiv_injective i _)
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  injective' _ _ s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have h1 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) :=
      T.disc_eq_of_apply_eq h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    have h2 : ((s - t : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

/-- The parallel (push-off) of the `i`-th component with respect to a tube: the knot
`t ↦ T i (t, 1)` on the `i`-th boundary torus, running alongside the component in the same
direction.  It is the longitude of the solid torus given by the product structure of the tube;
which longitude this is, in particular its linking number with the component, depends on the
tube. -/
def parallel (T : Tube L) (i : Fin n) : Link (𝓡 3) M 1 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun _ t := T i (t, 1)
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
  periodic' _ t := T.periodic i t 1
  mfderiv_ne_zero' _ t :=
    mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t) (hasDerivAt_const t (1 : ℂ))
      (Or.inl one_ne_zero) (T.mfderiv_injective i _)
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, T.exists_int_of_apply_eq h⟩

end Tube

end Knot
