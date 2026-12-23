import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Canon.Geometry.Manifold.Chain.Intersection
import Canon.Geometry.Manifold.HomotopySphere
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson
import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.TrivalentDiagram
import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Admissible
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TotalSpace
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Matrix


open Set Function Metric Manifold
open scoped ContDiff Topology Classical unitInterval

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝓠" n:max => modelWithCornersEuclideanQuadrant n

universe u

def NormalizedConfigurationSpace.bundle {d : ℕ} {X : Type*} (g : X → 𝔼 d ≃L[ℝ] 𝔼 d) (n : ℕ) :
    Set (X × (Fin n → 𝔼 d)) :=
  {p | Injective p.2 ∧ (∀ i : Fin n, (i : ℕ) = 0 → p.2 i = 0) ∧ ∑ i, ‖g p.1 (p.2 i)‖ ^ 2 = 1}

namespace NormalizedConfigurationSpace

variable {d n : ℕ}

def isometryAct (g : 𝔼 d ≃ₗᵢ[ℝ] 𝔼 d) (y : NormalizedConfigurationSpace d n) :
    NormalizedConfigurationSpace d n :=
  ⟨⟨g ∘ y.1.1, g.injective.comp y.1.2⟩, fun i hi ↦ by simp only [comp_apply, y.2.1 i hi, map_zero],
    by simpa only [comp_apply, LinearIsometryEquiv.norm_map] using y.2.2⟩

def edgeMap {X : Type*} (g : X → 𝔼 d ≃L[ℝ] 𝔼 d) (τ : Fin 2 ↪ Fin n) (p : bundle g n) :
    bundle g 2 :=
  ⟨(p.1.1, ![0, ‖g p.1.1 (p.1.2 (τ 1) - p.1.2 (τ 0))‖⁻¹ • (p.1.2 (τ 1) - p.1.2 (τ 0))]), by
    have hw : g p.1.1 (p.1.2 (τ 1) - p.1.2 (τ 0)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (g p.1.1).injective, sub_eq_zero]
      exact p.2.1.ne (τ.injective.ne (by decide))
    have hw' : p.1.2 (τ 1) - p.1.2 (τ 0) ≠ 0 := fun h ↦ hw (by rw [h, map_zero])
    refine ⟨fun i j h ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp_all only [Fin.isValue, map_sub, ne_eq, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm (a := (0 : 𝔼 d)),
          isUnit_iff_ne_zero, inv_eq_zero, norm_eq_zero, not_false_eq_true, IsUnit.smul_eq_zero]
    · obtain rfl : i = 0 := Fin.ext hi; rfl
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_zero, norm_zero, map_smul, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]; norm_num⟩

end NormalizedConfigurationSpace

def SphereConfigurationSpace.FultonMacPherson.infiniteFace (d n j : ℕ) :
    Set (SphereConfigurationSpace.FultonMacPherson d n) :=
  face (insert none ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j).map Embedding.some))

namespace ComplementaryLemmas

variable {EB HB EB' HB' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB'] {J : ModelWithCorners ℝ EB HB}
  {J' : ModelWithCorners ℝ EB' HB'} {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [ChartedSpace HB B] [ChartedSpace HB' B'] {d : ℕ}

/-- `Φ : E → E'` is a map of `(D^d, ∂)`-bundles over `φ : B → B'`: it is smooth on the total spaces
and lies over `φ`, and on every fibre it is an element of `Diff(D^d, ∂)`, a diffeomorphism of the
disk that is the identity near the boundary.

See more: watanabe-smale-conjecture-disproof p.5 -/
structure IsDiskBundleMap (Z : DiskBundle J B d) (Z' : DiskBundle J' B' d) (φ : B → B')
    (Φ : Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace) : Prop where
  contMDiff : ContMDiff (J.prod 𝓘(ℝ, 𝔼 d)) (J'.prod 𝓘(ℝ, 𝔼 d)) ∞ Φ
  proj : ∀ x, (Φ x).proj = φ x.proj
  fibre : ∀ b, ∃ g : diffDiskBoundary d, ∀ v, (Φ ⟨b, v⟩).2 = (g : Equiv.Perm (𝔼 d)) v

/-- `τ` is a smooth trivialisation of the tangent bundle `T^vE` along the fibres of a disk bundle.
In the local trivialisation chosen at `w` the vertical tangent vectors at `w` have coordinates
`(0, ξ)`, and the trivialisation takes them to `τ w ξ`. It is smooth on `T^vE`, also where the
chosen local trivialisation changes.

See more: watanabe-smale-conjecture-disproof p.8 -/
def IsVerticalFraming [IsManifold J ∞ B] (Z : DiskBundle J B d)
    (τ : Z.toFiberBundleCore.TotalSpace → 𝔼 d ≃L[ℝ] 𝔼 d) : Prop :=
  ContMDiffOn (J.prod 𝓘(ℝ, 𝔼 d)).tangent 𝓘(ℝ, 𝔼 d) ∞
    (fun w : TangentBundle (J.prod 𝓘(ℝ, 𝔼 d)) Z.toFiberBundleCore.TotalSpace ↦ τ w.proj w.2.2)
    (verticalTangentBundle (J.prod 𝓘(ℝ, 𝔼 d)) Z.toFiberBundleCore.TotalSpace J fun x ↦ x.proj)

/-- A metric on a disk bundle `E`: a Riemannian metric on the total space whose restriction to the
fibres is the standard metric of the disk near the boundary of the fibres.

See more: watanabe-smale-conjecture-disproof p.5 -/
structure DiskBundleMetric [IsManifold J ∞ B] (Z : DiskBundle J B d) extends
    Bundle.ContMDiffRiemannianMetric (J.prod 𝓘(ℝ, 𝔼 d)) ∞ (EB × 𝔼 d)
      fun w : Z.toFiberBundleCore.TotalSpace ↦ TangentSpace (J.prod 𝓘(ℝ, 𝔼 d)) w where
  eventually_eq : ∀ b (u : 𝔼 d), ‖u‖ = 1 → ∀ᶠ w in 𝓝 (⟨b, u⟩ : Z.toFiberBundleCore.TotalSpace),
    ∀ ξ : 𝔼 d, inner w (0, ξ) (0, ξ) = ‖ξ‖ ^ 2

end ComplementaryLemmas

namespace DiskBundle

open ComplementaryLemmas

/-- The number `N_k = m(Θ^{k+4}) m(π_{k+4} SO₄) m(π_{k+3} SO₄)`, where `m` is the exponent of a
group and `Θ^n` the group of homotopy `n`-spheres.

See more: watanabe-smale-conjecture-disproof p.8 -/
def iterationOrder (k : ℕ) : ℕ :=
  AddMonoid.exponent (HomotopySphereGroup (k + 4)) *
    Monoid.exponent (π_ (k + 4) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) *
    Monoid.exponent (π_ (k + 3) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1)

/-- The number `N_k' = m(Θ^{k+5}) N_k`, where `m` is the exponent of a group and `Θ^n` the group of
homotopy `n`-spheres.

See more: watanabe-smale-conjecture-disproof p.8 -/
def cobordismOrder (k : ℕ) : ℕ :=
  AddMonoid.exponent (HomotopySphereGroup (k + 5)) * iterationOrder k

/-- The cube as the `j`-th of `N` slabs of equal width, side by side in the first direction. -/
def cubeSlab {k : ℕ} [NeZero k] (N : ℕ) (j : Fin N) (t : I^(Fin k)) : I^(Fin k) :=
  update t 0 (projIcc 0 1 zero_le_one ((((j : ℕ) : ℝ) + t 0) / N))

variable {k d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]

/-- The bundle is standard over `A`: the local trivialisations chosen at the points of `A` agree
over `A`, so that together they trivialise the bundle there.

See more: watanabe-smale-conjecture-disproof p.8 -/
def IsStandardOn (Z : DiskBundle (𝓠 k) B d) (A : Set B) : Prop :=
  ∀ b ∈ A, ∀ b' ∈ A, b ∈ Z.baseSet (Z.indexAt b') →
    Z.coordChange (Z.indexAt b) (Z.indexAt b') b = 1

variable [NeZero k]

section Iterate

variable (cube : B ≃ₘ^∞⟮𝓠 k, ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1⟯ (I^(Fin k)))

/-- The maps `Φ 0, …, Φ (N - 1)` put the bundle `E'` over the cube together from `N` copies of `E`.
Both bundles are standard over the boundary of the cube, and `Φ j` is a map of disk bundles onto the
part of `E'` over the `j`-th slab. The copies are glued where `N` cubes stacked in the first direction
meet, by the trivialisation of `E` over the boundary, which is also that of `E'`.

See more: watanabe-smale-conjecture-disproof p.8 -/
structure _root_.ComplementaryLemmas.IsIteration (N : ℕ) (Z Z' : DiskBundle (𝓠 k) B d)
    (Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace) : Prop where
  isStandardOn : Z.IsStandardOn (cube ⁻¹' Cube.boundary (Fin k))
  isStandardOn_iterate : Z'.IsStandardOn (cube ⁻¹' Cube.boundary (Fin k))
  isDiskBundleMap : ∀ j, IsDiskBundleMap Z Z' (fun b ↦ cube.symm (cubeSlab N j (cube b))) (Φ j)
  exists_eq : ∀ y, ∃ j x, Φ j x = y
  boundary : ∀ j b v, cube (Φ j ⟨b, v⟩).proj ∈ Cube.boundary (Fin k) → (Φ j ⟨b, v⟩).2 = v
  eq_iff : ∀ (j j' : Fin N) (b b' : B) (v v' : 𝔼 d), Φ j ⟨b, v⟩ = Φ j' ⟨b', v'⟩ ↔ v = v' ∧
    ((j : ℕ) + cube b 0 : ℝ) = (j' : ℕ) + cube b' 0 ∧ ∀ i, i ≠ 0 → cube b i = cube b' i

/-- The bundle `Z'` over the cube is the `N`-fold iterate of `Z`: it represents `N` times the class
of `Z` in the homotopy group `π_k BDiff(D^d, ∂)`.

See more: watanabe-smale-conjecture-disproof p.8 -/
def IsIterate (N : ℕ) (Z Z' : DiskBundle (𝓠 k) B d) : Prop :=
  ∃ Φ, IsIteration cube N Z Z' Φ

variable [IsManifold (𝓠 k) ∞ B]

/-- A bundle `E` over the cube together with a diffeomorphism `ι : D^d × I^k → E` and a
trivialisation of `T^vE`. Both are the standard ones over the boundary of `D^d × I^k`. As with
`Diff(D^d, ∂)`, the diffeomorphism is extended by the identity outside the disk.

See more: watanabe-smale-conjecture-disproof p.8 -/
structure _root_.ComplementaryLemmas.FramedTrivialization (Z : DiskBundle (𝓠 k) B d) where
  iota : 𝔼 d × B → Z.toFiberBundleCore.TotalSpace
  isDiffeomorph : ∃ e : (𝔼 d × B) ≃ₘ^∞⟮𝓘(ℝ, 𝔼 d).prod (𝓠 k), (𝓠 k).prod 𝓘(ℝ, 𝔼 d)⟯
    Z.toFiberBundleCore.TotalSpace, ⇑e = iota
  iota_rel : ∀ u b, (1 ≤ ‖u‖ ∨ cube b ∈ Cube.boundary (Fin k)) → iota (u, b) = ⟨b, u⟩
  frame : Z.toFiberBundleCore.TotalSpace → 𝔼 d ≃L[ℝ] 𝔼 d
  isVerticalFraming : IsVerticalFraming Z frame
  frame_rel : ∀ u b, (1 ≤ ‖u‖ ∨ cube b ∈ Cube.boundary (Fin k)) →
    frame ⟨b, u⟩ = ContinuousLinearEquiv.refl ℝ (𝔼 d)

omit [NeZero k] in
/-- The copies of the trivialisation `τ` of `T^vE` fit together to the trivialisation `τ'` of
`T^vE'` under the maps `Φ j : E → E'`.

See more: watanabe-smale-conjecture-disproof p.9 -/
def _root_.ComplementaryLemmas.IsIteratedFraming {N : ℕ} {Z Z' : DiskBundle (𝓠 k) B d}
    (Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace)
    (τ : Z.toFiberBundleCore.TotalSpace → 𝔼 d ≃L[ℝ] 𝔼 d)
    (τ' : Z'.toFiberBundleCore.TotalSpace → 𝔼 d ≃L[ℝ] 𝔼 d) : Prop :=
  ∀ j w (ξ : 𝔼 d), τ' (Φ j w)
    (mfderiv ((𝓠 k).prod 𝓘(ℝ, 𝔼 d)) ((𝓠 k).prod 𝓘(ℝ, 𝔼 d)) (Φ j) w (0, ξ)).2 = τ w ξ

/-- The cobordism `W = D^d × I^k × I` from `D^d × I^k`, at height `0`, to a bundle `E` over the
cube, which `ι` glues on at height `1`. The trivial bundle `T^vW = W × ℝ^d` extends `T^vE` by the
trivialisation `frame`. Its metric, in which `ξ` has length `‖gauge w ξ‖` at `w`, extends the given
one of `E` at height `1` and the standard one at height `0`. Over the boundary of `D^d`, where both
are standard, it is standard at every height.

See more: watanabe-smale-conjecture-disproof p.9 -/
structure _root_.ComplementaryLemmas.FramedCobordism (Z : DiskBundle (𝓠 k) B d)
    (metric : DiskBundleMetric Z) extends FramedTrivialization cube Z where
  gauge : closedBall (0 : 𝔼 d) 1 × B × Icc (0 : ℝ) 1 → 𝔼 d ≃L[ℝ] 𝔼 d
  contMDiff_gauge : ∃ G : 𝔼 d × B × Icc (0 : ℝ) 1 → 𝔼 d →L[ℝ] 𝔼 d,
    ContMDiff (𝓘(ℝ, 𝔼 d).prod ((𝓠 k).prod (𝓡∂ 1))) 𝓘(ℝ, 𝔼 d →L[ℝ] 𝔼 d) ∞ G ∧
      ∀ w, (gauge w : 𝔼 d →L[ℝ] 𝔼 d) = G (w.1, w.2)
  gauge_bottom : ∀ u b, gauge (u, b, ⊥) = ContinuousLinearEquiv.refl ℝ (𝔼 d)
  gauge_top : ∀ u b (ξ : 𝔼 d), ‖gauge (u, b, ⊤) (frame (iota ((u : 𝔼 d), b)) ξ)‖ ^ 2 =
    metric.inner (iota ((u : 𝔼 d), b)) (0, ξ) (0, ξ)
  gauge_side : ∀ w : closedBall (0 : 𝔼 d) 1 × B × Icc (0 : ℝ) 1, ‖(w.1 : 𝔼 d)‖ = 1 →
    ∀ ξ, ‖gauge w ξ‖ = ‖ξ‖

/-- The cobordism `W` from `D^d × I^k` to an iterate of the disk bundle `E` over the cube, which is
reached in three stages. The vertical tangent bundle of the `l`-fold iterate `block` of `E` has a
trivialisation `τ`. The `m`-fold iterate `inner` of `block` carries the iterate of `τ` and a
diffeomorphism `ι` from `D^d × I^k`. Copies of both make up those of `iterate`, the `n`-fold iterate
of `inner`, and `W` is glued to it by them.

See more: watanabe-smale-conjecture-disproof p.8 ; watanabe-smale-conjecture-disproof p.9 -/
structure _root_.ComplementaryLemmas.IteratedCobordism (l m n : ℕ) (Z : DiskBundle (𝓠 k) B d) where
  block : DiskBundle (𝓠 k) B d
  isIterate_block : IsIterate cube l Z block
  inner : DiskBundle (𝓠 k) B d
  trivialization : FramedTrivialization cube inner
  isIteration_inner : ∃ Φ τ, IsIteration cube m block inner Φ ∧
    IsIteratedFraming Φ τ trivialization.frame
  iterate : DiskBundle (𝓠 k) B d
  metric : DiskBundleMetric iterate
  cobordism : FramedCobordism cube iterate metric
  isIteration : ∃ Φ, IsIteration cube n inner iterate Φ ∧
    (∀ j u b, cobordism.iota (u, cube.symm (cubeSlab n j (cube b))) =
      Φ j (trivialization.iota (u, b))) ∧
    IsIteratedFraming Φ trivialization.frame cobordism.frame

/-- The cobordism `W` between `D⁴ × I^k` and the iterate `N_k'E` of a `(D⁴, ∂)`-bundle `E` over the
cube. With `m` for the exponent of a group, the three stages are the iterations by
`m(Θ^{k+4}) m(π_{k+3} SO₄)`, by `m(π_{k+4} SO₄)`, which leads to `N_kE`, and by `m(Θ^{k+5})`.

See more: watanabe-smale-conjecture-disproof p.8 ; watanabe-smale-conjecture-disproof p.9 -/
abbrev TrivializingCobordism (Z : DiskBundle (𝓠 k) B 4) :=
  IteratedCobordism cube (AddMonoid.exponent (HomotopySphereGroup (k + 4)) *
      Monoid.exponent (π_ (k + 3) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1))
    (Monoid.exponent (π_ (k + 4) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1))
    (AddMonoid.exponent (HomotopySphereGroup (k + 5))) Z

end Iterate

variable {Z : DiskBundle (𝓠 k) B 4}

section Gauge

variable (cube : B ≃ₜ I^(Fin k))
  (g : closedBall (0 : 𝔼 4) 1 × B × Icc (0 : ℝ) 1 → 𝔼 4 ≃L[ℝ] 𝔼 4) {m : ℕ}
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY (NormalizedConfigurationSpace.bundle g 2)]

open NormalizedConfigurationSpace in
def IsAdapted {C : Type*}
    (hswap : ContMDiff IY IY ∞ (edgeMap g (Equiv.swap (0 : Fin 2) 1).toEmbedding))
    (bd : GeometricChain.{u} IY (bundle g 2) (m + 1) →+ GeometricChain.{u} IY (bundle g 2) m)
    (top : C → GeometricChain.{u} IY (bundle g 2) m)
    (v : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) m) (θ : Fin (3 * k) → C)
    (η : Fin (3 * k) → GeometricChain.{u} IY (bundle g 2) (m + 1)) : Prop :=
  ∀ i, (∀ s ∈ (top (θ i)).support, ∀ p, (s.toFun p).1.1.2.2 = ⊤) ∧
    (∀ s ∈ (v i).support, ∀ p, (s.toFun p).1.1.2.2 = ⊥) ∧ (v i).IsInvariant _ hswap ∧
    (η i).IsInvariant _ hswap ∧ ∃ c, bd (η i) = top (θ i) - v i + c ∧
    ∀ s ∈ c.support, ∀ p,
      ‖((s.toFun p).1.1.1 : 𝔼 4)‖ = 1 ∨ cube (s.toFun p).1.1.2.1 ∈ Cube.boundary (Fin k)

variable {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HX)
  [ChartedSpace HX (NormalizedConfigurationSpace.bundle g (2 * k))]
  (oX : NormalizedConfigurationSpace.bundle g (2 * k) →
    Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oY : NormalizedConfigurationSpace.bundle g 2 → Orientation ℝ EY (Fin (m + 3)))
  (η : Fin (3 * k) → GeometricChain.{u} IY (NormalizedConfigurationSpace.bundle g 2) m)

def correctionIntegral (Γ : LabelledTrivalentGraph k) : ℚ :=
  if h : ∀ e, (Γ.1.ends e).out.1 ≠ (Γ.1.ends e).out.2 then
    GeometricChain.pullbackIntersection IX oX oY (fun e ↦ NormalizedConfigurationSpace.edgeMap
      g ⟨![(Γ.1.ends e).out.1, (Γ.1.ends e).out.2], Fin.cons_injective_iff.2
        ⟨by simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.mem_singleton_iff]; exact h e, injective_of_subsingleton _⟩⟩) η
  else 0

def correctionTerm : TrivalentDiagramSpace k :=
  (cobordismOrder k : ℚ)⁻¹ •
    TrivalentDiagramSpace.normalizedGraphSum k (correctionIntegral g IX oX oY η)

variable (F : Z.FultonMacPhersonBundleCore (2 * k)) (F₂ : Z.FultonMacPhersonBundleCore 2)
  {HE : Type*} [TopologicalSpace HE] (IE : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HE)
  [ChartedSpace HE F.TotalSpace] {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [ChartedSpace HF F₂.TotalSpace] {m' : ℕ}
  (oE : F.TotalSpace → Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oF : F₂.TotalSpace → Orientation ℝ EF (Fin (m' + 3)))
  (θ : Fin (3 * k) → GeometricChain.{u} IF F₂.TotalSpace m')

def correctedZ : TrivalentDiagramSpace k :=
  F.admissibleZ F₂ IE oE oF θ - correctionTerm g IX oX oY η

end Gauge

variable [IsManifold (𝓠 k) ∞ B]
  {cube : B ≃ₘ^∞⟮𝓠 k, ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1⟯ (I^(Fin k))}
  (W : TrivializingCobordism cube Z)

/-- The metric of the trivial bundle `T^vW`.

See more: watanabe-smale-conjecture-disproof p.9 -/
abbrev TrivializingCobordism.gauge :
    closedBall (0 : 𝔼 4) 1 × B × Icc (0 : ℝ) 1 → 𝔼 4 ≃L[ℝ] 𝔼 4 :=
  W.cobordism.gauge

variable {m : ℕ} {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY (NormalizedConfigurationSpace.bundle W.gauge 2)]

open NormalizedConfigurationSpace in
abbrev TrivializingCobordism.IsAdapted {C : Type*}
    (hswap : ContMDiff IY IY ∞ (edgeMap W.gauge (Equiv.swap (0 : Fin 2) 1).toEmbedding))
    (bd : GeometricChain.{u} IY (bundle W.gauge 2) (m + 1) →+
      GeometricChain.{u} IY (bundle W.gauge 2) m)
    (top : C → GeometricChain.{u} IY (bundle W.gauge 2) m)
    (v : Fin (3 * k) → GeometricChain.{u} IY (bundle W.gauge 2) m) (θ : Fin (3 * k) → C)
    (η : Fin (3 * k) → GeometricChain.{u} IY (bundle W.gauge 2) (m + 1)) : Prop :=
  DiskBundle.IsAdapted cube.toHomeomorph W.gauge hswap bd top v θ η

variable {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HX)
  [ChartedSpace HX (NormalizedConfigurationSpace.bundle W.gauge (2 * k))]
  (oX : NormalizedConfigurationSpace.bundle W.gauge (2 * k) →
    Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oY : NormalizedConfigurationSpace.bundle W.gauge 2 → Orientation ℝ EY (Fin (m + 3)))
  (η : Fin (3 * k) → GeometricChain.{u} IY (NormalizedConfigurationSpace.bundle W.gauge 2) m)

abbrev TrivializingCobordism.correctionIntegral (Γ : LabelledTrivalentGraph k) : ℚ :=
  DiskBundle.correctionIntegral W.gauge IX oX oY η Γ

abbrev TrivializingCobordism.correctionTerm : TrivalentDiagramSpace k :=
  DiskBundle.correctionTerm W.gauge IX oX oY η

variable (F : Z.FultonMacPhersonBundleCore (2 * k)) (F₂ : Z.FultonMacPhersonBundleCore 2)
  {HE : Type*} [TopologicalSpace HE] (IE : ModelWithCorners ℝ (𝔼 (3 * k * 3)) HE)
  [ChartedSpace HE F.TotalSpace] {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [ChartedSpace HF F₂.TotalSpace] {m' : ℕ}
  (oE : F.TotalSpace → Orientation ℝ (𝔼 (3 * k * 3)) (Fin (3 * k * 3)))
  (oF : F₂.TotalSpace → Orientation ℝ EF (Fin (m' + 3)))
  (θ : Fin (3 * k) → GeometricChain.{u} IF F₂.TotalSpace m')

abbrev TrivializingCobordism.correctedZ : TrivalentDiagramSpace k :=
  DiskBundle.correctedZ W.gauge IX oX oY η F F₂ IE oE oF θ

end DiskBundle
