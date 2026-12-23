/-
Lemmas only: smoothings of the nodes of curves with boundary on a threefold.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Hits

/-!
# Smoothings of nodes

While a curve with boundary on a threefold moves, two points of its boundary may meet, or an
interior point may pass the threefold.  At this moment a family of curves branches off: a band joins
the two points, or a hole opens at the interior point.  In suitable coordinates the band is a part
of the hyperbola `x * y = -r`, and the hole is bounded by a round circle.

## Main definitions

* `BareCurves.IsFlatChart`: coordinates in which the threefold is `ℝ³`.
* `BareCurves.Band`: the curves with a band at two boundary points.
* `BareCurves.Hole`: the curves with a hole at an interior point.
* `BareCurves.HasBandSign`, `BareCurves.HasHoleSign`: the signs of the two nodes.
* `BareCurves.IsCurveValue`: the functions of curves that satisfy the relations at the nodes.

The definitions of this file are for lemmas only.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]

/-- In the coordinates `φ s`, which are holomorphic for `J₀ s` and move smoothly with `s`, the
threefold `i` is `ℝ³`. -/
structure IsFlatChart (J₀ : ℝ → EndoField E X) (i : M → X) (φ : ℝ → X → Fin 3 → ℂ)
    (U : Set (ℝ × X)) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞
    (fun q : ℝ × X => φ q.1 q.2) U
  injOn : ∀ s, InjOn (φ s) {x | (s, x) ∈ U}
  mem_range_iff : ∀ q ∈ U, q.2 ∈ range i ↔ ∀ j, (φ q.1 q.2 j).im = 0
  injective_mfderiv : ∀ q ∈ U,
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2)
  mfderiv_structure : ∀ q ∈ U, ∀ v,
    (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2 (J₀ q.1 q.2 v)) =
      Complex.I • (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2 v)

/-- The map `e` of surfaces is a diffeomorphism that preserves the orientation. -/
def IsOrientedDiffeo [BorderedRiemannSurface S] [BorderedRiemannSurface S'] (e : S → S') : Prop :=
  (∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', ⇑Φ = e) ∧
    (BorderedRiemannSurface.orientation S).Preserves (BorderedRiemannSurface.orientation S') e

/-- The map `u` of a surface is smooth, and holomorphic for `J` at the boundary. -/
def IsEdgeHolomorphic (J : EndoField E X) (u : S → X) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u ∧ ∀ p ∈ (𝓡∂ 2).boundary S,
    (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))

/-- The upper half of the disc of radius `ρ`. -/
def halfDisc (ρ : ℝ) : Set ℂ := {a | 0 ≤ a.im ∧ ‖a‖ < ρ}

/-- The map `α` parametrises a neighbourhood of a boundary point by a half disc. -/
structure IsEdgeDisc (ρ : ℝ) (α : ℂ → S) : Prop where
  isOpenEmbedding : IsOpenEmbedding fun a : halfDisc ρ => α a
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ α (halfDisc ρ)
  mem_boundary_iff : ∀ a ∈ halfDisc ρ, α a ∈ (𝓡∂ 2).boundary S ↔ a.im = 0

/-- The surface without two closed half discs, which for `ρ * ρ = r` have the radius `ρ`. -/
def offDiscs (ρ r : ℝ) (α β : ℂ → S) : Set S :=
  {x | ∀ a ∈ halfDisc ρ, ρ * ‖a‖ ≤ r → x ≠ α a ∧ x ≠ β a}

/-- **A band** at the boundary points `left 0` and `right 0` of the curve `u`, where it has one
value.  For small `r > 0` the domain of `curve r` is made of the domain of `u` by gluing the points
`left a` and `right b` with `a * b = -r`.  Near the node this curve is `(a, b, 0)`, and away from
the node the curves tend smoothly to `u`. -/
structure Band (J₀ : ℝ → EndoField E X) (i : M → X) (t₀ : ℝ) (u : BareMap (range i)) where
  /-- The times of the curves. -/
  time : ℝ → ℝ
  /-- The curves. -/
  curve : ℝ → BareMap (range i)
  /-- The coordinates near the node. -/
  chart : ℝ → X → Fin 3 → ℂ
  /-- The domain of the coordinates. -/
  region : Set (ℝ × X)
  /-- The radius of the half discs. -/
  radius : ℝ
  /-- The half disc at the first point. -/
  left : ℂ → u.carrier
  /-- The half disc at the second point. -/
  right : ℂ → u.carrier
  /-- The curves as maps of the domain of `u`. -/
  path : ℝ → u.carrier → X
  /-- The domain of `u` off the node as a part of the domains of the curves. -/
  map : ∀ r, u.carrier → (curve r).carrier
  radius_pos : 0 < radius
  time_zero : time 0 = t₀
  contDiffOn_time : ContDiffOn ℝ ∞ time (ball 0 (radius ^ 2))
  isFlatChart : IsFlatChart (fun r => J₀ (time r)) i chart region
  isEdgeDisc_left : IsEdgeDisc radius left
  isEdgeDisc_right : IsEdgeDisc radius right
  disjoint : Disjoint (left '' halfDisc radius) (right '' halfDisc radius)
  path_zero : path 0 = u.toFun
  eventually_contMDiffAt_path : ∀ x, x ≠ left 0 → x ≠ right 0 → ∀ᶠ q in 𝓝 (0, x),
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => path q.1 q.2) q
  path_left : ∀ r ∈ ball 0 (radius ^ 2), ∀ a ∈ halfDisc radius, |r| ≤ radius * ‖a‖ →
    (r, path r (left a)) ∈ region ∧ chart r (path r (left a)) = ![a, -r / a, 0]
  path_right : ∀ r ∈ ball 0 (radius ^ 2), ∀ b ∈ halfDisc radius, |r| ≤ radius * ‖b‖ →
    (r, path r (right b)) ∈ region ∧ chart r (path r (right b)) = ![-r / b, b, 0]
  isClean : ∀ r ∈ Ioo 0 (radius ^ 2), IsClean E (curve r)
  isEdgeHolomorphic : ∀ r ∈ Ioo 0 (radius ^ 2), IsEdgeHolomorphic (J₀ (time r)) (curve r).toFun
  contMDiffOn_map : ∀ r ∈ Ioo 0 (radius ^ 2),
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (map r) (offDiscs radius r left right)
  preservesAt_map : ∀ r ∈ Ioo 0 (radius ^ 2), ∀ x ∈ offDiscs radius r left right,
    (BorderedRiemannSurface.orientation u.carrier).PreservesAt
      (BorderedRiemannSurface.orientation (curve r).carrier) (map r) x
  map_mem_boundary_iff : ∀ r ∈ Ioo 0 (radius ^ 2), ∀ x ∈ offDiscs radius r left right,
    map r x ∈ (𝓡∂ 2).boundary (curve r).carrier ↔ x ∈ (𝓡∂ 2).boundary u.carrier
  curve_map : ∀ r ∈ Ioo 0 (radius ^ 2), ∀ x ∈ offDiscs radius r left right,
    (curve r).toFun (map r x) = path r x
  surjOn_map : ∀ r ∈ Ioo 0 (radius ^ 2), SurjOn (map r) (offDiscs radius r left right) univ
  map_eq_map_iff : ∀ r ∈ Ioo 0 (radius ^ 2), ∀ x ∈ offDiscs radius r left right,
    ∀ y ∈ offDiscs radius r left right, map r x = map r y ↔
      x = y ∨ ∃ a ∈ halfDisc radius, ∃ b ∈ halfDisc radius, a * b = -r ∧
        s(x, y) = s(left a, right b)

/-- **A hole** at the interior point `disc 0` of the curve `u`, which lies on the threefold.  For
small `r > 0` the domain of `curve r` is the domain of `u` without the points `disc a` with
`‖a‖² < r`.  Near the node this curve is `(a + b, -i (a - b), 0)` with `a * b = r`, and away from
the node the curves tend smoothly to `u`. -/
structure Hole (J₀ : ℝ → EndoField E X) (i : M → X) (t₀ : ℝ) (u : BareMap (range i)) where
  /-- The times of the curves. -/
  time : ℝ → ℝ
  /-- The curves. -/
  curve : ℝ → BareMap (range i)
  /-- The coordinates near the node. -/
  chart : ℝ → X → Fin 3 → ℂ
  /-- The domain of the coordinates. -/
  region : Set (ℝ × X)
  /-- The radius of the disc. -/
  radius : ℝ
  /-- The disc at the interior point. -/
  disc : ℂ → u.carrier
  /-- The curves as maps of the domain of `u`. -/
  path : ℝ → u.carrier → X
  /-- The domain of `u` off the node as the domains of the curves. -/
  map : ∀ r, u.carrier → (curve r).carrier
  radius_pos : 0 < radius
  time_zero : time 0 = t₀
  contDiffOn_time : ContDiffOn ℝ ∞ time (ball 0 (radius ^ 2))
  isFlatChart : IsFlatChart (fun r => J₀ (time r)) i chart region
  isOpenEmbedding_disc : IsOpenEmbedding fun a : ball (0 : ℂ) radius => disc a
  contMDiffOn_disc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ disc (ball 0 radius)
  disc_mem_interior : ∀ a ∈ ball 0 radius, disc a ∈ (𝓡∂ 2).interior u.carrier
  path_zero : path 0 = u.toFun
  eventually_contMDiffAt_path : ∀ x, x ≠ disc 0 → ∀ᶠ q in 𝓝 (0, x),
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => path q.1 q.2) q
  path_disc : ∀ r ∈ ball 0 (radius ^ 2), ∀ a ∈ ball 0 radius, |r| ≤ radius * ‖a‖ →
    (r, path r (disc a)) ∈ region ∧
      chart r (path r (disc a)) = ![a + r / a, -Complex.I * (a - r / a), 0]
  isClean : ∀ r ∈ Ioo 0 (radius ^ 2), IsClean E (curve r)
  isEdgeHolomorphic : ∀ r ∈ Ioo 0 (radius ^ 2), IsEdgeHolomorphic (J₀ (time r)) (curve r).toFun
  contMDiffOn_map : ∀ r ∈ Ioo 0 (radius ^ 2),
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (map r) (disc '' {a | ‖a‖ ^ 2 < r})ᶜ
  preservesAt_map : ∀ r ∈ Ioo 0 (radius ^ 2), ∀ x ∉ disc '' {a | ‖a‖ ^ 2 ≤ r},
    (BorderedRiemannSurface.orientation u.carrier).PreservesAt
      (BorderedRiemannSurface.orientation (curve r).carrier) (map r) x
  map_mem_boundary_iff : ∀ r ∈ Ioo 0 (radius ^ 2), ∀ x ∉ disc '' {a | ‖a‖ ^ 2 < r},
    map r x ∈ (𝓡∂ 2).boundary (curve r).carrier ↔
      x ∈ (𝓡∂ 2).boundary u.carrier ∪ disc '' {a | ‖a‖ ^ 2 = r}
  curve_map : ∀ r ∈ Ioo 0 (radius ^ 2), ∀ x ∉ disc '' {a | ‖a‖ ^ 2 < r},
    (curve r).toFun (map r x) = path r x
  bijOn_map : ∀ r ∈ Ioo 0 (radius ^ 2), BijOn (map r) (disc '' {a | ‖a‖ ^ 2 < r})ᶜ univ

section Path

variable {J₀ : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : BareMap (range i)}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]

theorem Band.contMDiffAt_path (B : Band J₀ i t₀ u) (x : u.carrier) (hx : x ≠ B.left 0)
    (hx' : x ≠ B.right 0) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => B.path q.1 q.2) (0, x) :=
  (B.eventually_contMDiffAt_path x hx hx').self_of_nhds

theorem Hole.contMDiffAt_path (B : Hole J₀ i t₀ u) (x : u.carrier) (hx : x ≠ B.disc 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => B.path q.1 q.2) (0, x) :=
  (B.eventually_contMDiffAt_path x hx).self_of_nhds

end Path

/-- The vectors `x`, `y`, `z` are a frame of the oriented threefold with the sign `c`. -/
def HasFrameSign (o : Manifold.Orientation (𝓡 3) M) (m : M) (x y z : R3) (c : ℤˣ) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℝ R3)) ℝ R3, b.orientation = o.toFun m ∧
    0 < (c : ℝ) * b.det (![x, y, z] ∘ finCongr finrank_euclideanSpace_fin)

variable (E) in
/-- Two boundary points of `u`, which moves by `w`, pass each other at the time `t₀` with the sign
`c`: the tangents of the boundary at both points and the difference of their velocities are a frame
of this sign. -/
def HasBandSign (i : M → X) (o : Manifold.Orientation (𝓡 3) M) (t₀ : ℝ) (u : BareMap (range i))
    (w : ℝ → u.carrier → X) (c : ℤˣ) : Prop :=
  ∃ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ q ∈ (𝓡∂ 2).boundary u.carrier, p ≠ q ∧
    ∃ (m : M) (x y z : R3), i m = u.toFun p ∧ i m = u.toFun q ∧
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) =
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) ∧
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m y) =
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))) ∧
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m z) =
        velocity E (fun t => w t p) t₀ - velocity E (fun t => w t q) t₀ ∧
      HasFrameSign o m x y z c

/-- The sign `(-1) ^ (g - 1)` of the component of `p`, if this is a closed surface of genus `g`; for
a component with boundary it is `1`. -/
def closedSign (p : S) : ℤˣ := by
  classical exact if (connectedComponent p ∩ (𝓡∂ 2).boundary S).Nonempty then 1 else
    (-1) ^ (eulerCharacteristic (connectedComponent p) / 2)

/-- An interior point `p` of `u`, which moves by `w`, passes the threefold at the time `t₀` with the
sign `c`: if a tangent vector of `u` is `x + J y` and the velocity is `x' + J z`, then `x`, `y`, `z`
are a frame of the sign `c`, times `closedSign p`. -/
def HasHoleSign (J : EndoField E X) (i : M → X) (o : Manifold.Orientation (𝓡 3) M) (t₀ : ℝ)
    (u : BareMap (range i)) (w : ℝ → u.carrier → X) (c : ℤˣ) : Prop :=
  ∃ p ∈ (𝓡∂ 2).interior u.carrier, ∃ (m : M) (x y x' z : R3), i m = u.toFun p ∧
    (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) =
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) +
        (show E from J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m y)) ∧
    velocity E (fun t => w t p) t₀ = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x') +
      (show E from J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m z)) ∧
    HasFrameSign o m x y z (closedSign p * c)

/-- The maps `w t` deform `u` at times near `t₀`, holomorphic for `J₀ t` at the boundary. -/
def IsEdgeMotion (J₀ : ℝ → EndoField E X) (t₀ : ℝ) {L : Set X} (u : BareMap L)
    (w : ℝ → u.carrier → X) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => w q.1 q.2) ∧
    w t₀ = u.toFun ∧ (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) ∧
    ∀ᶠ t in 𝓝 t₀, ∃ (v : BareMap L) (e : u.carrier → v.carrier),
      IsEdgeHolomorphic (J₀ t) v.toFun ∧ IsOrientedDiffeo e ∧ v.toFun ∘ e = w t

/-- **A value of curves**: a function `T` of the time and the curve that is constant near clean
curves.  When `u` moves through a node of the sign `c`, its value grows by `c` times the value of
the curves with a band, or with a hole, at the node; for this the structures may be changed off the
threefold. -/
structure IsCurveValue {V : Type*} [AddCommGroup V] (J₀ : ℝ → EndoField E X) (i : M → X)
    (o : Manifold.Orientation (𝓡 3) M) (T : ℝ × BareMap (range i) → V) : Prop where
  clean : ∀ (t : ℝ) (u : BareMap (range i)), IsClean E u → IsEdgeHolomorphic (J₀ t) u.toFun →
    ∀ l : Filter (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier), Tendsto Prod.fst l (𝓝 t) →
      (∀ᶠ q in l, IsEdgeHolomorphic (J₀ q.1) q.2.1.toFun ∧ IsOrientedDiffeo q.2.2) →
      TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l (fun q => q.2.1.toFun ∘ q.2.2) u.toFun univ →
        ∀ᶠ q in l, T (q.1, q.2.1) = T (t, u)
  band : ∀ (t₀ : ℝ) (u : BareMap (range i)) (w : ℝ → u.carrier → X) (c : ℤˣ),
    IsEdgeMotion J₀ t₀ u w → IsHyperbolic E t₀ u w → HasBandSign E i o t₀ u w c →
      ∃ y, ∀ J₁ : ℝ → EndoField E X, (∀ t m, J₁ t (i m) = J₀ t (i m)) → ∀ B : Band J₁ i t₀ u,
        ∃ x, (∀ᶠ r in 𝓝[>] 0, T (B.time r, B.curve r) = x) ∧
        ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
          IsEdgeHolomorphic (J₀ t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
            T (t, v) = if t < t₀ then y else y + c • x
  hole : ∀ (t₀ : ℝ) (u : BareMap (range i)) (w : ℝ → u.carrier → X) (c : ℤˣ),
    IsEdgeMotion J₀ t₀ u w → IsElliptic E t₀ u w → HasHoleSign (J₀ t₀) i o t₀ u w c →
      ∃ y, ∀ J₁ : ℝ → EndoField E X, (∀ t m, J₁ t (i m) = J₀ t (i m)) → ∀ B : Hole J₁ i t₀ u,
        ∃ x, (∀ᶠ r in 𝓝[>] 0, T (B.time r, B.curve r) = x) ∧
        ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
          IsEdgeHolomorphic (J₀ t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
            T (t, v) = if t < t₀ then y else y + c • x

section Congr

variable {i : M → X} {J₀ J₁ : ℝ → EndoField E X} (hJ : ∀ t m, J₁ t (i m) = J₀ t (i m))
include hJ

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] in
/-- Holomorphic at the boundary for structures that are equal on the threefold. -/
theorem isEdgeHolomorphic_congr (t : ℝ) (u : BareMap (range i)) :
    IsEdgeHolomorphic (J₁ t) u.toFun ↔ IsEdgeHolomorphic (J₀ t) u.toFun := by
  refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
  obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
  rw [← hm, hJ]

/-- **Values of curves** depend on the structures on the threefold only. -/
theorem IsCurveValue.congr {V : Type*} [AddCommGroup V] {o : Manifold.Orientation (𝓡 3) M}
    {T : ℝ × BareMap (range i) → V} (hT : IsCurveValue J₀ i o T) : IsCurveValue J₁ i o T := by
  have h1 {t₀ : ℝ} {u : BareMap (range i)} {w : ℝ → u.carrier → X} (h : IsEdgeMotion J₁ t₀ u w) :
      IsEdgeMotion J₀ t₀ u w := by
    simpa only [IsEdgeMotion, isEdgeHolomorphic_congr hJ] using h
  refine ⟨fun t u hu hu' l hl hl' => ?_, fun t₀ u w c hw hh hc => ?_, fun t₀ u w c hw hh hc => ?_⟩
  · simp only [isEdgeHolomorphic_congr hJ] at hu' hl'
    exact hT.clean t u hu hu' l hl hl'
  · obtain ⟨y, hy⟩ := hT.band t₀ u w c (h1 hw) hh hc
    refine ⟨y, fun J₂ hJ₂ B => ?_⟩
    simpa only [isEdgeHolomorphic_congr hJ] using hy J₂ (fun t m => (hJ₂ t m).trans (hJ t m)) B
  · obtain ⟨y, hy⟩ := hT.hole t₀ u w c (h1 hw) hh (by simpa only [HasHoleSign, hJ] using hc)
    refine ⟨y, fun J₂ hJ₂ B => ?_⟩
    simpa only [isEdgeHolomorphic_congr hJ] using hy J₂ (fun t m => (hJ₂ t m).trans (hJ t m)) B

end Congr

end BareCurves
