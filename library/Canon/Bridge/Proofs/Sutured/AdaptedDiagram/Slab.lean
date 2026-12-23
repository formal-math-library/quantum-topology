/-
A height and a field in normal form on a slab about a decomposing surface.
-/
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.Diagram

/-!
# Slabs

On the slab `|s| ≤ c` about a decomposing surface the field is a field along the slices plus
`a x * speed c s` in the fibres, with `speed c s = (c² - s²) / (2 c)`.  So the slices `s = ± c`
are invariant.  The zeros lie over finitely many saddles `z` of a height `h` on the surface,
where `a = 1` and the height is `h x + profile c s`: they have index one on `s = -c` and two
on `s = c`.  Near the ends of the axes of a saddle `|h|` exceeds the change of the profile, so an
orbit joins a lower zero to an upper one only straight along a fibre.

## Main definitions

* `Sutured.Slab.speed`, `Sutured.Slab.profile`
* `Sutured.DecomposingSurface.IsSaddleBox`
* `Sutured.DecomposingSurface.IsSlab`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

namespace Slab

/-- The speed along the fibres, zero at `∓c` with slopes `± 1`. -/
def speed (c s : ℝ) : ℝ := (c ^ 2 - s ^ 2) / (2 * c)

/-- The height along the fibres, with derivative `2 speed c s / c`. -/
def profile (c s : ℝ) : ℝ := s - s ^ 3 / (3 * c ^ 2)

end Slab

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ) (c : ℝ) (g : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q)
  (V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p) (a h : S.Surface → ℝ)
  (X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x)

/-- The chart `e` at the saddle `z` makes the field linear and the box of size `r` lies in it:
over it the pair is a product, and at the ends of its axes the height is beyond `4 c`. -/
structure IsSaddleBox (z : S.Surface)
    (e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)) (r : ℝ) : Prop where
  /-- The chart is smooth. -/
  mem_atlas : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.Surface
  /-- It is a chart at the saddle. -/
  mem_source : z ∈ e.source
  /-- It lies in the interior. -/
  source_subset : e.source ⊆ (𝓡∂ 2).interior S.Surface
  /-- The box has a size. -/
  pos : 0 < r
  /-- The closed box lies in the chart. -/
  box_subset : ∀ u : EuclideanHalfSpace 2, (∀ i, |u.1 i - (e z).1 i| ≤ r) → u ∈ e.target
  /-- The saddle is at height zero. -/
  height_eq : h z = 0
  /-- The field is linear in the chart. -/
  linear : ∀ x ∈ e.source, (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) x (X x)) =
    WithLp.toLp 2 fun i : Fin 2 => (if (i : ℕ) < 1 then -1 else 1) * ((e x).1 i - (e z).1 i)
  /-- The height increases along the field elsewhere in the chart. -/
  increases : ∀ x ∈ e.source, x ≠ z →
    0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x (X x))
  /-- Over the chart the fibre speed is full. -/
  speed_eq : ∀ x ∈ e.source, a x = 1
  /-- Over the chart the field is a product. -/
  field_eq : ∀ x ∈ e.source, ∀ s, |s| ≤ 2 * c →
    (show EuclideanSpace ℝ (Fin 2) × ℝ from V (x, s)) = (X x, Slab.speed c s)
  /-- Over the chart the height is a sum. -/
  height_add : ∀ x ∈ e.source, ∀ s, |s| ≤ 2 * c → g (S.tube (x, s)) = h x + Slab.profile c s
  /-- At the ends of the stable axis the height is low. -/
  stable_low : ∀ x ∈ e.source, |(e x).1 0 - (e z).1 0| = r → (e x).1 1 = (e z).1 1 →
    h x < -(4 * c)
  /-- At the ends of the unstable axis the height is high. -/
  unstable_high : ∀ x ∈ e.source, |(e x).1 1 - (e z).1 1| = r → (e x).1 0 = (e z).1 0 →
    4 * c < h x

/-- The pair `(g, w)` has normal form on the slab of width `c` about the surface and the boundary
behaviour of a balanced diagram on the open set `U`, which contains both. -/
structure IsSlab (U : Set M) (Z : Set S.Surface) : Prop where
  /-- The slab has a width. -/
  pos : 0 < c
  /-- It lies within width one. -/
  lt_half : c < 1 / 4
  /-- It is thin against a cutoff of the fibres inside width one. -/
  exists_cutoff : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, |t| ≤ 2 * c → ψ t = 1) ∧
    (∀ t, 1 / 2 ≤ |t| → ψ t = 0) ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧ ∀ t, |deriv ψ t| * c ≤ 1 / 4
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- It contains the boundary. -/
  boundary_subset : (𝓡∂ 3).boundary M ⊆ U
  /-- It contains the slab, with a margin. -/
  slab_subset : ∀ p : S.Surface × ℝ, |p.2| < 3 / 2 * c → S.tube p ∈ U
  /-- The height is low on `R₋`. -/
  eq_rMinus : ∀ q ∈ γ.rMinus, g q = -1
  /-- The height is high on `R₊`. -/
  eq_rPlus : ∀ q ∈ γ.rPlus, g q = 1
  /-- The height vanishes on the sutures. -/
  eq_suture : ∀ i z, g (γ.suture i z) = 0
  /-- The height is between the ends. -/
  mem_Icc : ∀ q, g q ∈ Icc (-1 : ℝ) 1
  /-- The height is strictly between them inside. -/
  mem_Ioo : ∀ q ∈ (𝓡∂ 3).interior M, g q ∈ Ioo (-1 : ℝ) 1
  /-- The field has the boundary behaviour. -/
  isBoundaryVector : ∀ q, γ.IsBoundaryVector q (w q)
  /-- The height is regular off the zeros. -/
  mfderiv_ne_zero : ∀ q ∈ U, w q ≠ 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q ≠ 0
  /-- The height increases along the field off the edges. -/
  increases : ∀ q ∈ U, q ∉ γ.edges → w q ≠ 0 →
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w q))
  /-- The field on the slab. -/
  field_eq : ∀ p : S.Surface × ℝ, |p.2| ≤ 2 * c →
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p (V p) = w (S.tube p)
  /-- Its component along the fibres. -/
  field_snd : ∀ p : S.Surface × ℝ, |p.2| ≤ 2 * c →
    (show EuclideanSpace ℝ (Fin 2) × ℝ from V p).2 = a p.1 * Slab.speed c p.2
  /-- The factor is smooth. -/
  contMDiff_factor : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a
  /-- The factor is not negative. -/
  factor_nonneg : ∀ x, 0 ≤ a x
  /-- The factor vanishes on the boundary. -/
  factor_boundary : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, a x = 0
  /-- The height is almost constant along the fibres. -/
  fibre_bound : ∀ p : S.Surface × ℝ, |p.2| ≤ 2 * c →
    |(show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (g ∘ S.tube) p
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))| * c ≤ 1 / 4
  /-- There are finitely many saddles. -/
  finite : Z.Finite
  /-- The zeros are over the saddles, on the two sides of the slab. -/
  zero_iff : ∀ q ∈ U, w q = 0 ↔ ∃ z ∈ Z, ∃ s, |s| = c ∧ S.tube (z, s) = q
  /-- Each saddle has a box. -/
  exists_box : ∀ z ∈ Z, ∃ e r, S.IsSaddleBox c g V a h X z e r

end DecomposingSurface

end Sutured
