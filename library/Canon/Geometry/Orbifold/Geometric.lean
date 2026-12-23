import Canon.Geometry.Orbifold.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Dynamics.Flow
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.IsLocalHomeomorph

open Set Topology Filter
open scoped ContDiff Manifold
universe u v w

variable {H : Type w} [TopologicalSpace H] {P : StructureGroupoid H} {X : Type u}
  [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `γ` is a *geodesic* of the metric field `g` near time `0`: `C²`, solving the Euler–Lagrange
equation of the energy `½ g(γ', γ')`: `(g_γ(γ', w))' = ½ (D_w g)_γ(γ', γ')` for all `w`.
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 321.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.2, unnumbered.
Catalogue: qt-def-geodesic-flow. -/
def IsLocalGeodesic (g : E → E →L[ℝ] E →L[ℝ] ℝ) (γ : ℝ → E) : Prop :=
  ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 γ t ∧ ∀ w, deriv (fun s => g (γ s) (deriv γ s) w) t =
    1 / 2 * fderiv ℝ g (γ t) w (deriv γ t) (deriv γ t)

/-- `Γ` is a *reflection group*: isomorphic to the orbifold fundamental group of a good smooth
3-orbifold (atlases in the smooth groupoid of `ℝ³`) whose underlying space is homeomorphic to the
disc `D³` by `e` and whose singular locus is the boundary: `x` has nontrivial isotropy group
exactly when `e x` lies on the unit sphere.
See more: Thurston, The geometry and topology of three-manifolds, §13.5, p. 323, prose.
Catalogue: qt-def-reflection-group. -/
def IsReflectionGroup (Γ : Type*) [Group Γ] : Prop :=
  ∃ (X₀ Y₀ : Type) (_ : TopologicalSpace X₀) (_ : TopologicalSpace Y₀) (_ : ConnectedSpace X₀)
    (_ : ConnectedSpace Y₀) (e : X₀ ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) Y₀)
    (B : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) X₀) (p : Y₀ → X₀)
    (h : A.IsUniversalCovering B p), B.IsGood ∧
    (∀ x, B.isotropyGroup x ≠ ⊥ ↔ (e x : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1) ∧
    Nonempty (Γ ≃* OrbifoldAtlas.fundamentalGroup h)

namespace OrbifoldAtlas

/-- `A` is a *(G,H)-orbifold*: `G` acts on the model `H` by homeomorphisms, and each element of a
local group of an atlas chart, and each chart embedding between atlas charts, is near every point
the action of one element of `G`.
See more: Thurston, The geometry and topology of three-manifolds, §13.3, unnumbered, p. 309.
Catalogue: qt-con-developing-map-of-a-g-x-orbifold. -/
def IsGX (G : Type*) [Group G] [MulAction G H] (A : OrbifoldAtlas P X) : Prop :=
  (∀ g : G, Continuous fun y : H => g • y) ∧
  (∀ c ∈ A.atlas, ∀ γ ∈ c.group, ∀ x : c.source, ∃ g : G,
    ∀ᶠ y in 𝓝 x, (γ y : H) = g • (y : H)) ∧
  ∀ c ∈ A.atlas, ∀ d ∈ A.atlas, ∀ f : c.Hom id d, ∀ x : c.source, ∃ g : G,
    ∀ᶠ y in 𝓝 x, (f.toFun y : H) = g • (y : H)

/-- Auxiliary: `D : M → H` is a *developing map* of the (G,H)-orbifold `A` (`IsGX G A`) along an
arbitrary `p : M → X` (the local compatibility only; nothing ties `p` to a covering of `A`):
a local homeomorphism which near each `m`, for each chart `Ũ/Γ` at `p m`, is a lift of `p` to `Ũ`
followed by one element of `G` (the composite of transition functions along a path in the nerve).
See more: Thurston, The geometry and topology of three-manifolds, §13.3, unnumbered, pp. 309-310
(auxiliary; the printed notion is `IsDevelopingMapOnCover`).
Catalogue: qt-con-developing-map-of-a-g-x-orbifold. -/
def IsDevelopingMap (G : Type*) [Group G] [MulAction G H] {M : Type*} [TopologicalSpace M]
    (A : OrbifoldAtlas P X) (p : M → X) (D : M → H) : Prop :=
  A.IsGX G ∧ IsLocalHomeomorph D ∧ ∀ m, ∀ c ∈ A.atlas, p m ∈ range c.proj → ∃ g : G,
    ∀ᶠ m' in 𝓝 m, ∃ x : c.source, c.proj x = p m' ∧ D m' = g • (x : H)

/-- The gluing of the sheets of Thurston's covering `Õ`.  A sheet `(ϕ, ϕŨ) ⊆ G × H` is a copy of
the open set `Ũ ⊆ H` of a chart `Ũ/Γ` of the atlas, one for each `ϕ ∈ G`; its point `x̃` stands
for the point `(ϕ, ϕ x̃)`.  The inclusion `(ϕ, ϕŨ_i) → (ψ, ψŨ_j)` carries the point `u` of the first
sheet to the point `v` of the second: for an embedding `ϕ̃ : Ũ_i → Ũ_j` of charts and a `γ ∈ Γ_j`
the transition function `ψ⁻¹ ∘ ϕ` is `γ ∘ ϕ̃`, and `γ ∘ ϕ̃` takes `u` to `v`.  The equation
`ψ⁻¹ ∘ ϕ = γ ∘ ϕ̃` is asked on the connected component of `u` in `Ũ_i`, which is all of `Ũ_i` when
`Ũ_i` is connected; the pieces of an `Ũ_i` that is not connected are separate sheets.
See more: Thurston, The geometry and topology of three-manifolds, §13.3, unnumbered, p. 309. -/
def developingGlue (G : Type*) [Group G] [MulAction G H] (A : OrbifoldAtlas P X)
    (u v : Σ a : A.atlas × G, a.1.1.source) : Prop :=
  ∃ f : u.1.1.1.Hom id v.1.1.1, ∃ γ ∈ v.1.1.1.group,
    (∀ z ∈ connectedComponent u.2, (v.1.2⁻¹ * u.1.2) • (z : H) = (γ (f.toFun z) : H)) ∧
      γ (f.toFun u.2) = v.2

/-- One step of a chain of charts, from a point `u` of a sheet to a point `v` of a sheet: either `v`
lies in the same connected piece of the same sheet, or one of the two sheets is included in the
other by an inclusion that joins the two points (`developingGlue`, Thurston's arrows
`Ũ_{i₀} ← Ũ_{i₁}` and `Ũ_{i₁} → Ũ_{i₂}`).
See more: Thurston, The geometry and topology of three-manifolds, §13.3, unnumbered, p. 309. -/
def developingStep (G : Type*) [Group G] [MulAction G H] (A : OrbifoldAtlas P X)
    (u v : Σ a : A.atlas × G, a.1.1.source) : Prop :=
  v ∈ connectedComponent u ∨ A.developingGlue G u v ∨ A.developingGlue G v u

/-- Thurston's covering space `Õ` of the (G,H)-orbifold `A`, built from the point `x₀` of the base
chart `c₀`: the points of the sheets `(ϕ, ϕŨ) ⊆ G × H` that are reached from the point `x₀` of the
sheet `(1, Ũ₀)` by a chain of charts (`developingStep`), glued by the inclusions of the sheets in
one another (`developingGlue`), with the quotient topology.  When the sets `Ũ` of the atlas are
connected, these are the sheets of the isometries `ϕ` that Thurston obtains along the chains of
charts from `Ũ₀`, and the choice of `x₀` in `Ũ₀` does not matter.

As in the source, `G` is meant to act by real-analytic maps of a connected manifold `H`, so that an
element is determined by its restriction to any nonempty open set; the construction is written for
every action, but without this property `Õ` need not be a covering.
See more: Thurston, The geometry and topology of three-manifolds, §13.3, unnumbered, p. 309.
See more: thurston-gt3m-notes p.327 -/
abbrev DevelopingCover (G : Type*) [Group G] [MulAction G H] (A : OrbifoldAtlas P X)
    (c₀ : A.atlas) (x₀ : c₀.1.source) : Type _ :=
  Quot fun u v : {u : Σ a : A.atlas × G, a.1.1.source //
      Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u} => A.developingGlue G u.1 v.1

/-- The projection `Õ → X_O`, `[(c, ϕ), x̃] ↦ π_c(x̃)` (well defined: the gluing maps are chart
embeddings over the identity of `X_O`, followed by elements of local groups).
See more: Thurston, The geometry and topology of three-manifolds, §13.3, unnumbered, p. 309. -/
def DevelopingCover.proj (G : Type*) [Group G] [MulAction G H] (A : OrbifoldAtlas P X)
    (c₀ : A.atlas) (x₀ : c₀.1.source) (q : A.DevelopingCover G c₀ x₀) : X :=
  Quot.lift (fun u => u.1.1.1.1.proj u.1.2) (fun u v ⟨f, γ, hγ, _, hx⟩ =>
    ((f.proj_apply u.1.2).symm.trans ((v.1.1.1.1.proj_eq_proj_iff _ _).2 ⟨γ, hγ, rfl⟩)).trans
      (congrArg v.1.1.1.1.proj hx)) q

/-- `D : M → H` is a *developing map* of the (G,H)-orbifold `A` on its covering space: `p : M → X`
is Thurston's covering `Õ → O` glued in `G × H` from the point `x₀` of the base chart `c₀`
(`DevelopingCover`: `M` is homeomorphic to `Õ` over `X_O`), and `D` is a developing map of `A`
along `p`.
See more: Thurston, The geometry and topology of three-manifolds, §13.3, unnumbered, pp. 309-310.
See more: thurston-gt3m-notes p.327 -/
def IsDevelopingMapOnCover (G : Type*) [Group G] [MulAction G H] {M : Type*}
    [TopologicalSpace M] (A : OrbifoldAtlas P X) (c₀ : A.atlas) (x₀ : c₀.1.source) (p : M → X)
    (D : M → H) : Prop :=
  (∃ e : M ≃ₜ A.DevelopingCover G c₀ x₀, ∀ m, DevelopingCover.proj G A c₀ x₀ (e m) = p m) ∧
    A.IsDevelopingMap G p D

/-- The *Euler number* `χ(O) = Σ_c (−1)^{dim c} / |Γ(c)|` over the cells of a CW structure on
`X_O`, `Γ(c)` the isotropy group at the centre of the open cell `c`. It is Thurston's number when
each open cell lies in one stratum and the cells are finite (else the `finsum` is `0`).
See more: Thurston, The geometry and topology of three-manifolds, Definition 13.3.3, p. 311.
Catalogue: qt-def-orbifold-euler-characteristic. -/
noncomputable def eulerChar (A : OrbifoldAtlas P X) [CWComplex (univ : Set X)] : ℚ :=
  ∑ᶠ c : Σ n, RelCWComplex.cell (univ : Set X) n,
    (-1) ^ c.1 / Nat.card (A.isotropyGroup (RelCWComplex.map c.1 c.2 0))

/-- A *fibration* with generic fibre `F` over the orbifold `B`: an orbifold `A` with a continuous
projection `proj : Y → X` of the underlying spaces, such that each `x` has a chart `U = Ũ/Γ` and an
action `ρ` of `Γ` on `F` with `proj⁻¹(U) = (Ũ × F)/Γ` (diagonal action) over `U`.  This is an
equality of orbifolds: near every point `a` of `Ũ × F` the quotient map to `proj⁻¹(U)`, read in the
product chart of `Ũ × F` at `a`, is the projection of a chart of `A`.
See more: Thurston, The geometry and topology of three-manifolds, Definition 13.4.1, p. 318.
Catalogue: qt-def-orbifold-fibration. -/
structure Fibration {H' : Type*} [TopologicalSpace H'] {Q : StructureGroupoid (ModelProd H H')}
    {Y : Type*} [TopologicalSpace Y] (B : OrbifoldAtlas P X) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H' F] (A : OrbifoldAtlas Q Y) where
  /-- The projection `p : X_E → X_O`. -/
  proj : Y → X
  /-- The projection is continuous. -/
  continuous_proj : Continuous proj
  /-- Over a chart `h` identifies the orbifold `(Ũ × F)/Γ` with `proj⁻¹(Ũ/Γ)`, compatibly with the
  projections to the base. -/
  localTriv : ∀ x, ∃ c, B.IsChart c ∧ x ∈ range c.proj ∧ ∃ ρ : c.group →* (F ≃ₜ F),
    ∃ h : Quot (fun a b : c.source × F =>
        ∃ g : c.group, ((g : c.source ≃ₜ c.source) a.1, ρ g a.2) = b) ≃ₜ proj ⁻¹' range c.proj,
      (∀ a, proj (h (Quot.mk _ a)) = c.proj a.1) ∧
      ∀ a, ∃ d, A.IsChart d ∧ chartAt (ModelProd H H') a a ∈ d.source ∧ ∀ z : d.source,
        (z : ModelProd H H') ∈ (chartAt (ModelProd H H') a).target ∧
          d.proj z = h (Quot.mk _ ((chartAt (ModelProd H H') a).symm z))

/-- The gluing relation of `T(O)`: `(Ũ_c, x, v) ~ (Ũ_d, φ̃ x, dφ̃_x v)` for each embedding
`φ̃ : Ũ_c → Ũ_d` of atlas charts (elements of `Γ` included), `e` a smooth extension of `φ̃`.
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 318.
Catalogue: qt-def-tangent-space-of-an-orbifold. -/
def tangentRel (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) X)
    (a b : Σ c : A.atlas, c.1.source × E) : Prop :=
  ∃ f : a.1.1.Hom id b.1.1, ∃ e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E),
    (∀ x : a.1.1.source, e x = f.toFun x) ∧ f.toFun a.2.1 = b.2.1 ∧ fderiv ℝ e a.2.1 a.2.2 = b.2.2

/-- Thurston's *tangent space* `T(O)` of a smooth orbifold, a total space (Mathlib's
`TangentBundle`, not the fibre `TangentSpace`): chart tangent bundles `Ũ × E` glued by
`tangentRel` (quotient topology). The fibre over `x̃` is `E / Γ_x̃`; for a manifold it is `TM`.
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 318.
Catalogue: qt-def-tangent-space-of-an-orbifold. -/
abbrev TangentBundle (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) X) : Type _ :=
  Quot A.tangentRel

/-- The projection `T(O) → X_O`, `[Ũ_c, x̃, v] ↦ π_c(x̃)` (well defined: chart embeddings cover
the identity of `X_O`).
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 318.
Catalogue: qt-def-tangent-space-of-an-orbifold. -/
def TangentBundle.proj (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) X)
    (q : A.TangentBundle) : X :=
  Quot.lift (fun a => a.1.1.proj a.2.1) (fun _ _ ⟨f, _, _, _, hx, _⟩ => by
    rw [← hx, f.proj_apply]; rfl) q

/-- The *tangent sphere bundle* `TS(O)`: nonzero chart tangent vectors modulo `tangentRel` and
positive scalars, the fibre at `x` the sphere of rays in `T_x`. For a Riemannian orbifold it is
the unit tangent bundle `T₁(O)`.
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 319.
Catalogue: qt-def-tangent-sphere-bundle. -/
abbrev TangentSphereBundle (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) X) : Type _ :=
  Quot fun a b : Σ c : A.atlas, c.1.source × {v : E // v ≠ 0} =>
    A.tangentRel ⟨a.1, a.2.1, a.2.2⟩ ⟨b.1, b.2.1, b.2.2⟩ ∨
      ∃ (t : ℝ) (ht : 0 < t), b = ⟨a.1, a.2.1, t • a.2.2.1, smul_ne_zero ht.ne' a.2.2.2⟩

/-- The projection `TS(O) → X_O`, `[Ũ_c, x̃, v] ↦ π_c(x̃)`, the base point of a ray.
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 319.
Catalogue: qt-def-tangent-sphere-bundle. -/
def TangentSphereBundle.proj (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) X)
    (q : A.TangentSphereBundle) : X :=
  Quot.lift (fun a => a.1.1.proj a.2.1) (fun a _ h => h.elim
    (fun ⟨f, _, _, _, hx, _⟩ => by rw [← hx, f.proj_apply]; rfl)
    (fun ⟨_, _, hb⟩ => by rw [hb])) q

/-- A *Riemannian metric* on a smooth orbifold: on each chart a smooth field `g_c` of positive
definite symmetric forms, preserved by the derivatives of the chart embeddings (so Γ-invariant).
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 321.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.2, unnumbered.
Catalogue: qt-def-geodesic-flow. -/
structure RiemannianMetric (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) X) where
  /-- The form `g_c(x)` on the chart `c`. -/
  toFun : A.atlas → E → E →L[ℝ] E →L[ℝ] ℝ
  /-- Smooth on the chart. -/
  contDiffOn : ∀ c, ContDiffOn ℝ ∞ (toFun c) c.1.source
  /-- Symmetric. -/
  symm : ∀ c x v w, toFun c x v w = toFun c x w v
  /-- Positive definite on the chart. -/
  pos : ∀ c (x : c.1.source) (v : E), v ≠ 0 → 0 < toFun c x v v
  /-- Chart embeddings are isometries. -/
  isometry : ∀ a b, A.tangentRel a b → toFun b.1 b.2.1 b.2.2 b.2.2 = toFun a.1 a.2.1 a.2.2 a.2.2

/-- The *geodesic flow* of a Riemannian orbifold, on `T₁(O) = TS(O)`: read in any chart from the
ray of `v` at `x`, it follows the chart geodesic `γ` with `γ(0) = x` and `γ'(0)` the unit vector
on that ray (on a polygon orbifold: straight lines bouncing off the mirrors).
See more: Thurston, The geometry and topology of three-manifolds, §13.4, unnumbered, p. 321.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §5.1.2, unnumbered.
Catalogue: qt-def-geodesic-flow. -/
structure GeodesicFlow (A : OrbifoldAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) X)
    (g : A.RiemannianMetric) extends Flow ℝ A.TangentSphereBundle where
  /-- Near time `0` flow lines are unit-speed chart geodesics. -/
  geodesic : ∀ (c : A.atlas) (x : c.1.source) (v : E) (hv : v ≠ 0), ∃ γ : ℝ → E,
    IsLocalGeodesic (g.toFun c) γ ∧ γ 0 = x ∧ g.toFun c x (deriv γ 0) (deriv γ 0) = 1 ∧
      (∃ s : ℝ, 0 < s ∧ deriv γ 0 = s • v) ∧ ∀ᶠ t in 𝓝 0, ∃ (hγ : γ t ∈ c.1.source)
        (hγ' : deriv γ t ≠ 0), toFun t (Quot.mk _ ⟨c, x, v, hv⟩) =
          Quot.mk _ ⟨c, ⟨γ t, hγ⟩, deriv γ t, hγ'⟩

end OrbifoldAtlas
