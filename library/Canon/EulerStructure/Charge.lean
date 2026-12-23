/-
Charges on a framed link of the 3-sphere and the smooth Euler structures that they present on the
manifold obtained by surgery (Turaev).
-/
import Canon.EulerStructure.Smooth
import Canon.Knot.LinkingNumber
import Canon.Manifold3.SurgeryMap
import Canon.Manifold.Orientation.Sphere

/-!
# Surgery presentations of Euler structures by charges

Let `L` be an oriented framed link in the 3-sphere, `E` its exterior and `M` the closed
3-manifold obtained by surgery on `L`: it is `E` with solid tori `Z_1, …, Z_m` glued in.  Turaev
presents the smooth Euler structures of `M`, the classes of nonsingular vector fields, by
charges on `L`:

* an Euler structure `e` of a compact 3-manifold bounded by tori has an opposite `e⁻¹`, and the
  Chern class `c(e) = e / e⁻¹` in the first homology group, the class `h` with `e = h e⁻¹` for
  the action of the first homology group on Euler structures;
* a charge on `L` is a family `k` of integers, and `e_k` is the Euler structure of `E` whose
  Chern class is `∏ t_j ^ (k j)`, where `t_j` is the class of a meridian of the `j`-th component;
* a solid torus with a directed core has a distinguished Euler structure, the one with Chern
  class the inverse of the class of the core, which is the class of the core run backwards, and
  the solid torus `Z_j` is directed by the positive meridian of `L_j`;
* `e^M_k` is obtained by gluing `e_k` with the distinguished Euler structures of `Z_1, …, Z_m`.

All this is written with vector fields.  A compact region of a 3-manifold bounded by tori is
given as a set `R` with a set `C` of collar charts `c : ℝ × ℝ × ℝ → Y`: the point `c (x, y, s)`
runs through a collar `∂R × [0, 1]` of a boundary torus, `s = 0` on the boundary, and the curves
`x ↦ c (x, y, s)` are circles on the tori parallel to the boundary.

## Main definitions

* `Manifold3.IsChargeStructure o Tb φ k σ`: the smooth Euler structure `σ` of the manifold
  obtained by surgery is `e^M_k`.

The notions that it is made of are in the namespace `Manifold3.IsChargeStructure`:

* `IsRelativeOn C R u`, `HomologousOn C R u v`: relative vector fields on the region `R` and the
  relation of being homologous.
* `IsOppositeOn C R u ū`: the field `ū` is the opposite of the field `u`.
* `IsTwistOn R V u v`: the field `v` is the field `u` twisted along a knot.
* `HasChernClassOn C R V u`: the Chern class `[u] / [u]⁻¹` is the class of the knot of the tube
  `V`.
* `IsCharge L k`: the integers `k` are a charge on the link `L` of the 3-sphere.
* `HasLinkingVector L l k`: the knot `l` links the `j`-th component of `L` with the number `k j`,
  so that it has the class `∏ t_j ^ (k j)` in the first homology group of the complement.
* `IsChargeField Tb k u`: the field `u` represents the Euler structure `e_k` of the exterior of
  the tube `Tb` of a link of the 3-sphere.
* `IsDistinguishedField Tb i z`: the field `z` represents the distinguished Euler structure of
  the `i`-th solid torus of `Tb`, directed by its core.
* `IsDirectedTube Tb φ Tb'`: the tube `Tb'` parametrizes the solid tori glued in by the surgery,
  each directed by the positive meridian of the component.
* `IsGluedField Tb u₀ u₁ G`: the field `G` is the gluing of the field `u₀` on the exterior with
  the field `u₁` on the solid tori.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.IsChargeStructure

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- On the set `A`, the vector field `u` has no zeros and is directed outside along the collar
charts in `C`: at a point `c (x, y, 0)` of `A`, for `c` in `C`, the field is the image under the
differential of `c` of a vector whose third coordinate is negative.  The third coordinate of a
collar chart is `0` on the boundary and grows inwards. -/
def IsOutwardOn (C : Set (ℝ × ℝ × ℝ → Y)) (A : Set Y) (u : ∀ x : Y, TangentSpace (𝓡 3) x) :
    Prop :=
  (∀ x ∈ A, u x ≠ 0) ∧
    ∀ c ∈ C, ∀ p : ℝ × ℝ × ℝ, p.2.2 = 0 → c p ∈ A →
      ∃ v : ℝ × ℝ × ℝ, u (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p v ∧ v.2.2 < 0

/-- The vector field `u` is a relative vector field on the region `R` with the collar charts `C`:
on `R` it is continuous, has no zeros, and on the boundary of `R` it is directed outside. -/
def IsRelativeOn (C : Set (ℝ × ℝ × ℝ → Y)) (R : Set Y) (u : ∀ x : Y, TangentSpace (𝓡 3) x) :
    Prop :=
  ContinuousOn (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) R ∧ IsOutwardOn C R u

/-- The relative vector fields `u` and `v` on the region `R` with the collar charts `C` are
homologous: for every point `x` of `R`, writing `R₀` for the connected component of `x` in `R`,
the restrictions of `u` and `v` to `R₀ ∖ {x}` are joined by a homotopy `F t`, `0 ≤ t ≤ 1`, of
vector fields on `R₀ ∖ {x}` without zeros and directed outside on the boundary. -/
def HomologousOn (C : Set (ℝ × ℝ × ℝ → Y)) (R : Set Y) (u v : ∀ x : Y, TangentSpace (𝓡 3) x) :
    Prop :=
  IsRelativeOn C R u ∧ IsRelativeOn C R v ∧
    ∀ x ∈ R, ∃ F : ℝ → ∀ y : Y, TangentSpace (𝓡 3) y,
      ContinuousOn (fun p : ℝ × Y => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) Y))
        (Icc 0 1 ×ˢ (connectedComponentIn R x \ {x})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsOutwardOn C (connectedComponentIn R x \ {x}) (F t)) ∧
      ∀ y ∈ connectedComponentIn R x \ {x}, F 0 y = u y ∧ F 1 y = v y

/-- The vector field `ū` is the opposite of the vector field `u` on the region `R` with the
collar charts `C`.  On every collar the field `u` is tangent to the lines `s ↦ c (x, y, s)` and
directed towards the boundary, `u = -∂/∂s`; there `ū = cos (πs) u + sin (πs) w`, where
`w = ∂/∂x` is the field on the tori whose flow lines are the circles `x ↦ c (x, y, s)`; and
`ū = -u` on the rest of `R`.  So `ū` is `u` on the boundary, `-u` away from it, and turns through
the canonical field of the boundary tori in between. -/
def IsOppositeOn (C : Set (ℝ × ℝ × ℝ → Y)) (R : Set Y)
    (u ū : ∀ x : Y, TangentSpace (𝓡 3) x) : Prop :=
  (∀ c ∈ C, ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 →
      u (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p (0, 0, -1) ∧
      ū (c p) = Real.cos (Real.pi * p.2.2) • u (c p) +
        Real.sin (Real.pi * p.2.2) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p (1, 0, 0)) ∧
    ∀ x ∈ R, (∀ c ∈ C, ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ c p) → ū x = -u x

/-- The vector field `v` is the vector field `u` twisted along the knot `l` with the tube `V`,
inside the region `R`: the solid torus of `V` lies in the interior of `R`; on it, with `θ` the
coordinate along `l` and `r` the radial coordinate of the discs, of norm `1` on the boundary,
`u = -∂/∂θ` and `v = cos (π|r|) ∂/∂θ + sin (π|r|) ∂/∂r`; and `v = u` on the rest of `R`.  This is
the action of the class of the oriented knot `l` on the class of `u`. -/
def IsTwistOn (R : Set Y) {l : Knot.Link (𝓡 3) Y 1} (V : Knot.Tube l)
    (u v : ∀ x : Y, TangentSpace (𝓡 3) x) : Prop :=
  V.closedTube ⊆ interior R ∧
    (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      u (V 0 (t, w)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w) (-1, 0) ∧
      v (V 0 (t, w)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w)
        (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)) ∧
    ∀ x ∈ R, x ∉ V.closedTube → v x = u x

/-- The relative vector field `ū` represents the opposite `[u]⁻¹` of the class of the relative
vector field `u` on the region `R`: it is the opposite of a field homologous to `u` which is in
normal form on the collars. -/
def IsOppositeClassOn (C : Set (ℝ × ℝ × ℝ → Y)) (R : Set Y)
    (u ū : ∀ x : Y, TangentSpace (𝓡 3) x) : Prop :=
  ∃ u' : ∀ x : Y, TangentSpace (𝓡 3) x, HomologousOn C R u u' ∧ IsOppositeOn C R u' ū

/-- The class of the relative vector field `v` on the region `R` is the class of the relative
vector field `u` acted on by the class `h` of the oriented knot `l` with the tube `V`,
`[v] = h [u]`: the field `v` is homologous to the twist along `l` of a field homologous to `u`
which is `-∂/∂θ` on the solid torus of `V`. -/
def IsTwistClassOn (C : Set (ℝ × ℝ × ℝ → Y)) (R : Set Y) {l : Knot.Link (𝓡 3) Y 1}
    (V : Knot.Tube l) (u v : ∀ x : Y, TangentSpace (𝓡 3) x) : Prop :=
  ∃ u' v' : ∀ x : Y, TangentSpace (𝓡 3) x,
    HomologousOn C R u u' ∧ IsTwistOn R V u' v' ∧ HomologousOn C R v' v

/-- The Chern class `c(e) = e / e⁻¹` of the class `e` of the relative vector field `u` on the
region `R` is the class `h` of the oriented knot `l` with the tube `V`: a field representing the
opposite `e⁻¹`, twisted along `l`, represents `e`, that is `e = h e⁻¹`. -/
def HasChernClassOn (C : Set (ℝ × ℝ × ℝ → Y)) (R : Set Y) {l : Knot.Link (𝓡 3) Y 1}
    (V : Knot.Tube l) (u : ∀ x : Y, TangentSpace (𝓡 3) x) : Prop :=
  ∃ ū : ∀ x : Y, TangentSpace (𝓡 3) x, IsOppositeClassOn C R u ū ∧ IsTwistClassOn C R V ū u

variable {n : ℕ} {L : Knot.Link (𝓡 3) Y n}

/-- The collar chart of the `i`-th boundary torus of a tube, on the side `ε`: the point
`(x, y, s)` goes to the point of the tube with the circle coordinate `x` and the disc coordinate
of modulus `1 + ε s / 2` and argument `y`.  For `ε = 1` and `0 ≤ s ≤ 1` this is a collar of the
torus in the exterior of the tube; for `ε = -1` it is a collar in the solid torus. -/
def collar (Tb : Knot.Tube L) (i : Fin n) (ε : ℝ) (p : ℝ × ℝ × ℝ) : Y :=
  Tb i (p.1, ((1 + ε * p.2.2 / 2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I))

/-- The chart across the `i`-th boundary torus of a tube: the point `(x, y, t)` goes to the
point of the tube with the circle coordinate `x` and the disc coordinate of modulus `3 / 2 - t`
and argument `y`.  For `0 ≤ t ≤ 1 / 2` the point lies in the exterior, for `t = 1 / 2` on the
torus, and for `1 / 2 ≤ t ≤ 1` in the solid torus. -/
def seam (Tb : Knot.Tube L) (i : Fin n) (p : ℝ × ℝ × ℝ) : Y :=
  Tb i (p.1, ((3 / 2 - p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I))

/-- The `i`-th solid torus of a tube: the image of the points `(t, w)` with `‖w‖ ≤ 1`. -/
def solidTorus (Tb : Knot.Tube L) (i : Fin n) : Set Y :=
  Tb i '' (univ ×ˢ closedBall (0 : ℂ) 1)

/-- The collar chart of the `i`-th solid torus of a tube: the collar chart of its boundary torus
on the side `-1`, whose points `(x, y, s)` with `0 ≤ s ≤ 1` lie in the solid torus, at the
modulus `1 - s / 2` of the disc coordinate. -/
def innerCollar (Tb : Knot.Tube L) (i : Fin n) : ℝ × ℝ × ℝ → Y :=
  collar Tb i (-1)

/-- The vector field `z` represents the distinguished Euler structure of the `i`-th solid torus
`Z` of the tube `Tb`, directed by its core, the `i`-th component of the link: `z` is a relative
vector field on `Z` and the Chern class of its class `e` is the inverse `h_Z⁻¹` of the class
`h_Z` of the core, `c(e) = e / e⁻¹ = h_Z⁻¹`.  The inverse is the class of the core run backwards,
`t ↦ L i (-t)`, twisted along with a tube around it of some radius, `(t, w) ↦ Tb i (-t, c w̄)`,
which lies in the interior of `Z`. -/
def IsDistinguishedField (Tb : Knot.Tube L) (i : Fin n) (z : ∀ x : Y, TangentSpace (𝓡 3) x) :
    Prop :=
  ∃ (c : ℝ) (l : Knot.Link (𝓡 3) Y 1) (V : Knot.Tube l),
    (∀ (t : ℝ) (w : ℂ), V 0 (t, w) = Tb i (-t, (c : ℂ) * starRingEnd ℂ w)) ∧
      HasChernClassOn {innerCollar Tb i} (solidTorus Tb i) V z

/-- The vector field `G` is the gluing `u₀ ∪ u₁` of the vector field `u₀` on the exterior of the
tube `Tb` with the vector field `u₁` on its solid tori.  Across the `i`-th boundary torus take
the coordinates `(x, y, t)` of `seam Tb i`, with `0 ≤ t ≤ 1` and the torus at `t = 1 / 2`:

* for `0 ≤ t ≤ 1 / 2`, in the exterior, `u₀` is tangent to the lines `t ↦ (x, y, t)` and directed
  towards the torus, `u₀ = ∂/∂t`, and `G = cos (πt) u₀ + sin (πt) w`;
* for `1 / 2 ≤ t ≤ 1`, in the solid torus, `u₁` is tangent to these lines and directed towards
  the torus, `u₁ = -∂/∂t`, and `G = -cos (πt) u₁ + sin (πt) w`;

where `w = ∂/∂x` is the field on the tori whose flow lines are the circles `x ↦ (x, y, t)`.
Elsewhere `G = u₀` on the exterior and `G = u₁` on the solid tori. -/
def IsGluedField (Tb : Knot.Tube L) (u₀ u₁ G : ∀ x : Y, TangentSpace (𝓡 3) x) : Prop :=
  (∀ (i : Fin n) (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) (1 / 2) →
      u₀ (seam Tb i p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam Tb i) p (0, 0, 1) ∧
      G (seam Tb i p) = Real.cos (Real.pi * p.2.2) • u₀ (seam Tb i p) +
        Real.sin (Real.pi * p.2.2) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam Tb i) p (1, 0, 0)) ∧
    (∀ (i : Fin n) (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (1 / 2 : ℝ) 1 →
      u₁ (seam Tb i p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam Tb i) p (0, 0, -1) ∧
      G (seam Tb i p) = -Real.cos (Real.pi * p.2.2) • u₁ (seam Tb i p) +
        Real.sin (Real.pi * p.2.2) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam Tb i) p (1, 0, 0)) ∧
    ∀ x : Y, (∀ (i : Fin n) (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ seam Tb i p) →
      (x ∈ Tb.exterior → G x = u₀ x) ∧ (x ∈ Tb.closedTube → G x = u₁ x)

/-- The integers `k` are a charge on the oriented link `L` of the 3-sphere: for every component
`j`, `k j` has the parity of `1` plus the sum of the linking numbers of the component with the
other components (a component has linking number `0` with itself). -/
def IsCharge (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (k : Fin n → ℤ) : Prop :=
  ∀ j, (2 : ℤ) ∣ k j - 1 - ∑ i, L.sphereLinkingNumber j i

/-- The oriented knot `l` of the 3-sphere misses the link `L` and has linking number `k j` with
its `j`-th component for every `j`.  In the first homology group of the complement of `L`, which
is free on the classes `t_j` of the meridians with linking number `1`, its class is then
`∏ t_j ^ (k j)`. -/
def HasLinkingVector (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (l : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : Fin n → ℤ) : Prop :=
  ∀ j, ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
    (∀ t, P 0 t = l 0 t) ∧ (∀ t, P 1 t = L j t) ∧ P.sphereLinkingNumber 0 1 = k j

/-- The vector field `u` on the 3-sphere represents the Euler structure `e_k` of the exterior
`E` of the tube `Tb` of the link `L`, for the family `k` of integers: `u` is a relative vector
field on `E` and the Chern class of its class `e` is `c(e) = e / e⁻¹ = ∏ t_j ^ (k j)`, where
`t_j` is the class of a meridian of the `j`-th component: it is the class of an oriented knot `l`
in the interior of `E` with the linking numbers `k`. -/
def IsChargeField {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (Tb : Knot.Tube L) (k : Fin n → ℤ)
    (u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x) : Prop :=
  ∃ (l : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (V : Knot.Tube l),
    HasChernClassOn (range fun i => collar Tb i 1) Tb.exterior V u ∧ HasLinkingVector L l k

/-- The tube `Tb'` parametrizes the solid tori which the surgery map `φ` glues to the exterior
of the tube `Tb` of a link of the 3-sphere: for some integers `s j`, the point
`(t, exp (a + θ i))` of its `j`-th solid torus is the image of the point
`(-θ - s j t, exp (a + t i))` of `Tb`.  So the core of that solid torus runs as the meridian of
the `j`-th component, counterclockwise in the disc coordinate of `Tb`, which has linking number
`+1` with the component.  The integers `s j` only say which parallel of that core the tube
takes: with a tube every twist of it qualifies. -/
def IsDirectedTube {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y)
    {K : Knot.Link (𝓡 3) Y n} (Tb' : Knot.Tube K) : Prop :=
  ∃ s : Fin n → ℤ, ∀ (j : Fin n) (t a θ : ℝ),
    Tb' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (Tb j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))

end Manifold3.IsChargeStructure

namespace Manifold3

open SmoothEulerStructure IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The smooth Euler structure `σ` of the oriented 3-manifold `(M, o)` is the Euler structure
`e^M_k` presented by the family `k` of integers, a charge, on the framed oriented link `L` of the
3-sphere, where `M` is obtained by surgery on `L` through the map `φ` of the 3-sphere: `L` is
framed by the parallels of its tube `Tb`.  In the source `M = S³(L)` is a surgery presentation
and the charges `k_j` are the data that identify the complex spin structure `σ`, an Euler
structure; the construction of `e^M_k` is Turaev's.

Let `E` be the exterior of `Tb` and `k` a charge
(`Manifold3.IsChargeStructure.IsCharge`).  The manifold `M` is the image of `E` with solid tori
`Z_1, …, Z_n` glued in; the core of `Z_j` is directed as the meridian of `L_j` whose linking
number with `L_j` is `+1`.  Then `e^M_k` is the gluing of

* the Euler structure `e_k` of `E` with the Chern class `c(e_k) = ∏ t_j ^ (k j)`, where `t_j` is
  the class of that meridian of `L_j` and `c(e) = e / e⁻¹`
  (`Manifold3.IsChargeStructure.IsChargeField`), with
* the distinguished Euler structures of the directed solid tori `Z_j`, those with the Chern
  class `h_j⁻¹`, where `h_j` is the class of the core
  (`Manifold3.IsChargeStructure.IsDistinguishedField`).

In detail: `φ` is a surgery map for the coefficients `0 / 1` (`Manifold3.IsSurgeryMap`); the new
solid tori are those of a tube `Tb'` of a link `K` of `M`, directed along the meridians
(`Manifold3.IsChargeStructure.IsDirectedTube`); a field `u` on the 3-sphere represents `e_k`, and
`u₀` is its image under `φ` on the image of `E`; a field `u₁` on `M` represents the distinguished
Euler structures of the solid tori of `Tb'`; and `σ` is the class of a nonsingular field `G`
which is the gluing of `u₀` and `u₁` (`Manifold3.IsChargeStructure.IsGluedField`).

See more: bcgp-non-semisimple-tqft p.53
See more: turaev-surgery-formula-torsions-sw p.5
See more: turaev-surgery-formula-torsions-sw p.8
Convention: a relation; integral surgery on a framed link of the 3-sphere along the framing of its tube, written with vector fields in tube coordinates; the sign is Turaev's, the Chern class of the distinguished structure being `h_j⁻¹` for the core directed as the positive meridian. -/
def IsChargeStructure (o : Manifold.Orientation (𝓡 3) M) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (k : Fin n → ℤ)
    (σ : SmoothEulerStructure (𝓡 3) M) : Prop :=
  IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ ∧ IsCharge L k ∧
    ∃ (u : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
      (K : Knot.Link (𝓡 3) M n) (Tb' : Knot.Tube K)
      (u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
      IsChargeField Tb k u ∧ IsDirectedTube Tb φ Tb' ∧
        (∀ y ∈ Tb.exterior, u₀ (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (u y)) ∧
        (∀ j, IsDistinguishedField Tb' j u₁) ∧
        IsGluedField Tb' u₀ u₁ G ∧ SmoothEulerStructure.mk G hG = σ

end Manifold3
