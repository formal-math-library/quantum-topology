import Canon.Knot.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.UnitInterval

open Metric Set unitInterval

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "𝕍" => (Metric.closedBall (0 : ℂ) 1 × Circle)

namespace EllipticOrbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *orbit space* `S/G` of a set `S` under a set `G` of linear isometries: the quotient of `S`
by `x ∼ g x`, with the quotient topology.
See more: Thurston, The geometry and topology of three-manifolds, §13.5, prose, p. 324.
Catalogue: qt-con-cone-on-a-spherical-elliptic-orbifold. -/
abbrev orbitSpace (G : Set (E ≃ₗᵢ[ℝ] E)) (S : Set E) : Type _ :=
  Quot fun x y : S => ∃ g ∈ G, g x = y

variable {n : ℕ} (Γ : Subgroup (𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1]))

/-- The *elliptic orbifold* `Sⁿ/Γ`, `Γ ⊂ O(n + 1)` finite: the orbit space of the unit sphere.
See more: Thurston, The geometry and topology of three-manifolds, §13.5, prose, p. 324.
Catalogue: qt-con-cone-on-a-spherical-elliptic-orbifold. -/
abbrev sphereQuotient [Finite Γ] : Type :=
  orbitSpace (Γ : Set (𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1])) (sphere 0 1)

/-- The *cone* on the elliptic orbifold `Sⁿ/Γ`: `Dⁿ⁺¹/Γ`, the metric cone on `Sⁿ` (the closed
unit ball) modulo `Γ`, an elliptic `(n + 1)`-orbifold with boundary `Sⁿ/Γ` and cone point `[0]`.
See more: Thurston, The geometry and topology of three-manifolds, §13.5, prose, p. 324.
Catalogue: qt-con-cone-on-a-spherical-elliptic-orbifold. -/
abbrev cone [Finite Γ] : Type :=
  orbitSpace (Γ : Set (𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1])) (closedBall 0 1)

/-- The inclusion `Sⁿ/Γ → Dⁿ⁺¹/Γ` of the elliptic orbifold as the boundary of its cone.
See more: Thurston, The geometry and topology of three-manifolds, §13.5, prose, p. 324.
Catalogue: qt-con-cone-on-a-spherical-elliptic-orbifold. -/
def coneBoundary [Finite Γ] : sphereQuotient Γ → cone Γ :=
  Quot.map (Set.inclusion sphere_subset_closedBall) fun _ _ h => h

/-- The *cone point* `[0]` of the cone `Dⁿ⁺¹/Γ` on `Sⁿ/Γ`, the apex of the metric cone.
See more: Thurston, The geometry and topology of three-manifolds, §13.5, prose, p. 324.
Catalogue: qt-con-cone-on-a-spherical-elliptic-orbifold. -/
def conePoint [Finite Γ] : cone Γ :=
  Quot.mk _ ⟨0, mem_closedBall_self zero_le_one⟩

/-- The canonical inclusion `O(n + 1) ⊂ O(n + 2)`, `g ↦ g ⊕ id` on `ℝⁿ⁺² = ℝⁿ⁺¹ ⊕ ℝ`, the
splitting being the isometric form of `EuclideanSpace.finAddEquivProd` (`ℝⁿ⁺² ≃ ℝⁿ⁺¹ × ℝ¹`).
See more: Thurston, The geometry and topology of three-manifolds, proof of Proposition 13.5.1
(marginal 13.37), p. 325.
Catalogue: qt-con-suspension-of-a-spherical-elliptic-orbifold. -/
noncomputable def suspensionHom :
    (𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1]) →* (𝔼[n + 2] ≃ₗᵢ[ℝ] 𝔼[n + 2]) where
  toFun g := ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ) :
        𝔼[n + 1 + 1] ≃ₗᵢ[ℝ] WithLp 2 (𝔼[n + 1] × 𝔼[1])).trans
    ((g.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ 𝔼[1])).trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
        (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ) :
          𝔼[n + 1 + 1] ≃ₗᵢ[ℝ] WithLp 2 (𝔼[n + 1] × 𝔼[1])).symm)
  map_one' := LinearIsometryEquiv.ext fun x => by
    generalize ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ) :
        𝔼[n + 1 + 1] ≃ₗᵢ[ℝ] WithLp 2 (𝔼[n + 1] × 𝔼[1])) = e
    exact e.symm_apply_apply x
  map_mul' g h := LinearIsometryEquiv.ext fun x => by
    generalize ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ) :
        𝔼[n + 1 + 1] ≃ₗᵢ[ℝ] WithLp 2 (𝔼[n + 1] × 𝔼[1])) = e
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.withLpProdCongr_apply,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq,
      LinearIsometryEquiv.coe_trans, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst,
      WithLp.toLp_snd]

/-- The *suspension* `Sⁿ⁺¹/Γ` of the elliptic orbifold `Sⁿ/Γ`: the finite subgroup `Γ ⊂ O(n + 2)`
acting through `O(n + 1) ⊂ O(n + 2)` and fixing the suspension points `±e_{n+1}`; the suspended
orbifold is `sphereQuotient (suspension Γ)`.
See more: Thurston, The geometry and topology of three-manifolds, proof of Proposition 13.5.1
(marginal 13.37), p. 325.
Catalogue: qt-con-suspension-of-a-spherical-elliptic-orbifold. -/
noncomputable abbrev suspension [Finite Γ] : Subgroup (𝔼[n + 2] ≃ₗᵢ[ℝ] 𝔼[n + 2]) :=
  Γ.map suspensionHom

/-- The suspension of a finite group is finite (the image of `Γ`).
See more: Thurston, The geometry and topology of three-manifolds, proof of Proposition 13.5.1
(marginal 13.37), p. 325.
Catalogue: qt-con-suspension-of-a-spherical-elliptic-orbifold. -/
instance suspension.finite [Finite Γ] : Finite (suspension Γ) :=
  Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ Γ)

end EllipticOrbifold

/-- The point at parameter `s` on side `e` of the square `[0, 1]²`: the bottom `(s, 0)`, the right
side `(1, s)`, the top `(s, 1)` and the left side `(0, s)`; the open side is `0 < s < 1`.
See more: Thurston, The geometry and topology of three-manifolds, §6.8, unnumbered (remark
following Example 6.8.6), p. 150.
Catalogue: qt-con-hyperbolic-chains-from-face-identifications-of-a-rectangle-t. -/
def RectangleGluing.sidePt (e : Fin 4) (s : I) : I × I :=
  ![(s, 0), (1, s), (s, 1), (0, s)] e

/-- A *rectangle gluing* of the solid torus `D² × S¹`: a cell division of its boundary torus by
rectangles `[0, 1]²` whose faces are paired by a fixed-point-free involution `σ` and
homeomorphisms `φᵢ` of the square permuting the corners. Each face is injective on the open
square and on each open side; open faces are disjoint from all other face points; two open sides
have equal images, through a homeomorphism of the open sides, or disjoint ones. The `φᵢ` agree along
the edges: going round an edge by them leads back to the same point, and so the points of the glued
space are closed.
This is the library's own formalisation of the source's informal remark, which defines no tile.
Its choices: the tiling is edge-to-edge (field `corner_of_face_eq`: corners meet only corners);
no face is paired with itself (field `pair_ne`: faces are glued in distinct pairs); the gluing
maps permute the corners, and orientation reversal is not imposed.
See more: Thurston, The geometry and topology of three-manifolds, §6.8, unnumbered (remark
following Example 6.8.6), p. 150.
Catalogue: qt-con-hyperbolic-chains-from-face-identifications-of-a-rectangle-t. -/
structure RectangleGluing (ι : Type*) [Finite ι] where
  /-- The face maps `[0, 1]² → ∂(D² × S¹)`. -/
  face : ι → I × I → 𝕍
  /-- Each face map is continuous. -/
  continuous_face : ∀ i, Continuous (face i)
  /-- The faces lie on the boundary torus. -/
  norm_face : ∀ i p, ‖((face i p).1 : ℂ)‖ = 1
  /-- The faces cover the boundary torus. -/
  exists_face : ∀ x : 𝕍, ‖(x.1 : ℂ)‖ = 1 → ∃ i p, face i p = x
  /-- A point of an open face is the image of that point only. -/
  face_inj : ∀ i j p q, (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) →
    face i p = face j q → i = j ∧ p = q
  /-- The tiling is a cell division (edge-to-edge): a face point at a vertex, the image of a
  corner, is a corner of that face. -/
  corner_of_face_eq : ∀ i j p q, ((q.1 = 0 ∨ q.1 = 1) ∧ (q.2 = 0 ∨ q.2 = 1)) →
    face i p = face j q → (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)
  /-- The images of two open sides coincide, through a homeomorphism of the open sides, or are
  disjoint. -/
  side_eq_or_disjoint : ∀ i e j e',
    (∃ h : Ioo (0 : I) 1 ≃ₜ Ioo (0 : I) 1, ∀ s : Ioo (0 : I) 1,
      face j (RectangleGluing.sidePt e' (h s)) = face i (RectangleGluing.sidePt e s)) ∨
    Disjoint ((fun s => face i (RectangleGluing.sidePt e s)) '' Ioo 0 1)
      ((fun s => face j (RectangleGluing.sidePt e' s)) '' Ioo 0 1)
  /-- The face pairing `σ`. -/
  pair : ι → ι
  /-- `σ` is an involution. -/
  pair_pair : ∀ i, pair (pair i) = i
  /-- `σ` has no fixed face: the faces are identified in pairs. -/
  pair_ne : ∀ i, pair i ≠ i
  /-- The identification `φᵢ` of face `i` with face `σ i`. -/
  glue : ι → (I × I) ≃ₜ (I × I)
  /-- `φᵢ` permutes the corners of the square. -/
  glue_corner : ∀ i p, (((glue i p).1 = 0 ∨ (glue i p).1 = 1) ∧
    ((glue i p).2 = 0 ∨ (glue i p).2 = 1)) ↔ ((p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1))
  /-- `φ_{σ i} ∘ φᵢ = id`. -/
  glue_pair : ∀ i p, glue (pair i) (glue i p) = p
  /-- The identifications agree along the edges: two points of an open side that are one point of the
  torus, or are identified by some of the `φᵢ` one after the other, are equal. -/
  eq_of_eqvGen : ∀ i e, ∀ s ∈ Ioo (0 : I) 1, ∀ t ∈ Ioo (0 : I) 1,
    Relation.EqvGen (fun x y => ∃ j p, face j p = x ∧ face (pair j) (glue j p) = y)
      (face i (RectangleGluing.sidePt e s)) (face i (RectangleGluing.sidePt e t)) → s = t

namespace RectangleGluing

variable {ι : Type*} [Finite ι] (T : RectangleGluing ι)

/-- The *vertices* of the tiling, the images of the corners (they go to the link).
See more: Thurston, The geometry and topology of three-manifolds, §6.8, unnumbered (remark
following Example 6.8.6), p. 150.
Catalogue: qt-con-hyperbolic-chains-from-face-identifications-of-a-rectangle-t. -/
def vertices : Set 𝕍 :=
  {x | ∃ i p, ((p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)) ∧ T.face i p = x}

/-- The *glued space*: the solid torus minus the vertices, modulo `face i p ∼ face (σ i) (φᵢ p)`,
with the quotient topology. For the gluings of the source it is the complement of a chain link; for
others it need not be the complement of a link in the sphere.
See more: Thurston, The geometry and topology of three-manifolds, §6.8, unnumbered (remark
following Example 6.8.6), p. 150.
Catalogue: qt-con-hyperbolic-chains-from-face-identifications-of-a-rectangle-t. -/
abbrev Space : Type :=
  Quot fun x y : ↥T.verticesᶜ => ∃ i p, T.face i p = x ∧ T.face (T.pair i) (T.glue i p) = y

end RectangleGluing

namespace SpanningDisk

open scoped Manifold ContDiff

/-- `IsProfile φ`: the function `φ` is smooth and nondecreasing on `[0, 1]`, equal to `0` near
`0` and to `1` near `1`.  It is given on all of `ℝ`; only its values on `[0, 1]` matter. -/
def IsProfile (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ φ (Icc 0 1) ∧ MonotoneOn φ (Icc 0 1) ∧
    (∃ ε > 0, ∀ t ∈ Icc 0 ε, φ t = 0) ∧ ∃ ε > 0, ∀ t ∈ Icc (1 - ε) 1, φ t = 1

/-- `IsSmoothEmbeddingOn f s`: the map `f` into `S³` is a smooth embedding on the set `s`: it is
smooth on `s`, its derivative within `s` is injective at every point of `s`, and it is a
homeomorphism of `s` onto its image. -/
def IsSmoothEmbeddingOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → 𝕊³)
    (s : Set E) : Prop :=
  ContDiffOn ℝ ∞ (fun p => (f p : 𝔼[4])) s ∧
    (∀ p ∈ s, Function.Injective (fderivWithin ℝ (fun p => (f p : 𝔼[4])) s p)) ∧
    Topology.IsEmbedding fun p : ↥s => f p

variable {k : ℕ}

/-- `IsWedge C i c`: the map `c : D × [0, 1] → S³`, `D` the closed unit disk of `ℂ`, is a wedge
along a disk spanning the `i`-th component `K` of the link `C`.  The map `x ↦ c (x, 0)` is a
smoothly embedded disk with boundary circle `K`, crossed transversally by the other components at
finitely many points.  The map `c` is continuous, a smooth embedding on `(int D) × [0, 1]` and
constant in `t` on the boundary circle; it carries `(int D) × (0, 1)` onto an open set, so that
its image is a neighbourhood of the disk on one side; and the other components meet the image
exactly in the arcs `c ({p} × [0, 1])` over the points `p` where they cross the disk.  The map is
given on all of `ℂ × ℝ`; only its values on `D × [0, 1]` matter. -/
def IsWedge (C : Knot.Link (𝓡 3) 𝕊³ k) (i : Fin k) (c : ℂ × ℝ → 𝕊³) : Prop :=
  ContinuousOn c (closedBall 0 1 ×ˢ Icc 0 1) ∧
    IsSmoothEmbeddingOn c (ball 0 1 ×ˢ Icc 0 1) ∧
    IsSmoothEmbeddingOn (fun x => c (x, 0)) (closedBall 0 1) ∧
    (fun x => c (x, 0)) '' sphere 0 1 = range (C i) ∧
    (∀ x ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) = c (x, 0)) ∧
    IsOpen (c '' (ball 0 1 ×ˢ Ioo 0 1)) ∧
    (∀ j, j ≠ i → ∀ s : ℝ, ∀ x ∈ closedBall (0 : ℂ) 1, c (x, 0) = C j s →
      deriv (fun s => (C j s : 𝔼[4])) s ∉
        range (fderivWithin ℝ (fun x => (c (x, 0) : 𝔼[4])) (closedBall 0 1) x)) ∧
    {x ∈ closedBall (0 : ℂ) 1 | c (x, 0) ∈ C.carrier \ range (C i)}.Finite ∧
    ∀ x ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (c (x, t) ∈ C.carrier \ range (C i) ↔ c (x, 0) ∈ C.carrier \ range (C i))

/-- The *twisting operation* `τ` along the disk of the wedge `c`, with profile `φ` and twist
number `n`: `τ (c (x, t)) = c (e^{2πinφ(t)} x, t)` for `x ∈ int D` and `t ∈ [0, 1]`, and `τ` is
the identity at every other point of `S³`. -/
noncomputable def twistMap (c : ℂ × ℝ → 𝕊³) (φ : ℝ → ℝ) (n : ℤ) (y : 𝕊³) : 𝕊³ :=
  open Classical in
  if y ∈ c '' (ball 0 1 ×ˢ Icc 0 1) then
    c (Complex.exp (2 * Real.pi * n * φ (Function.invFunOn c (ball 0 1 ×ˢ Icc 0 1) y).2 *
        Complex.I) * (Function.invFunOn c (ball 0 1 ×ˢ Icc 0 1) y).1,
      (Function.invFunOn c (ball 0 1 ×ˢ Icc 0 1) y).2)
  else y

/-- The link `L = K ∪ τ (C ∖ K)` that arises from the link `C` by *twisting `n` times along the
disk* `x ↦ c (x, 0)`, a disk spanning the component `K` of `C` with wedge `c`; here `τ` is the
twisting operation `twistMap c φ n`, which turns the strands that pass through the disk `n` full
times inside the wedge.  The restriction of `τ` is a homeomorphism of `S³ ∖ C` onto `S³ ∖ L`.

See more: thurston-gt3m-notes p.162; thurston-gt3m-notes p.162
Convention: the chain link `C_k` may be any link `C` in the unit sphere of `ℝ⁴`; `c` and `φ` are given on `ℂ × ℝ` and `ℝ` but only their values on `D × [0, 1]` and `[0, 1]` matter; `τ` is extended to `S³` by the identity on `K`. -/
def twistLink (C : Knot.Link (𝓡 3) 𝕊³ k) (i : Fin k) (c : ℂ × ℝ → 𝕊³) (_hc : IsWedge C i c)
    (φ : ℝ → ℝ) (_hφ : IsProfile φ) (n : ℤ) : Set 𝕊³ :=
  range (C i) ∪ twistMap c φ n '' (C.carrier \ range (C i))

end SpanningDisk
