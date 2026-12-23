/-
Orbifold bundles with connection on a 4-manifold with cone angle `π` along a surface, and their
smooth orbifold forms.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orbifold `SO(3)`-bundles with connection along a surface of cone angle `π`

A closed oriented smooth 4-manifold `X` with an embedded surface `S` is given by an oriented
atlas of charts in which `S` is the plane `y₂ = y₃ = 0`.  In such a chart the branched double
cover is `(x₀, x₁, w) ↦ (x₀, x₁, w²)`; the upper copies of the coordinate space are the orbifold
charts of `X̌`.  An orbifold metric, an orbifold `SO(3)`-bundle and a connection on it are given
there, by Gram matrices, by transition functions and by the components of the connection.  The
adjoint bundle has the fibre `ℝ³` with the cross product as bracket.

## Main definitions

* `InstantonFloer.ConeBundle X S`: the orbifold `X̌` with its metric `ǧ`, the bundle `P̌` and the
  connection `Ǎ₁`.
* `InstantonFloer.ConeBundle.forms B p`: the smooth orbifold `p`-forms with values in the adjoint
  bundle.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace InstantonFloer

/-- Points of the coordinate space `ℝ⁴`. -/
abbrev Coord : Type := Fin 4 → ℝ

/-- A field of covariant `p`-tensors on the coordinate space with values in the Lie algebra `ℝ³`
of `SO(3)`: its components on the coordinate vectors. -/
abbrev TensorField (p : ℕ) : Type := Coord → (Fin p → Fin 4) → Fin 3 → ℝ

/-- The branched double cover `(x₀, x₁, w) ↦ (x₀, x₁, w²)` of the coordinate space, with
`w = x₂ + i x₃`. -/
def branchedCover (x : Coord) : Coord :=
  ![x 0, x 1, x 2 ^ 2 - x 3 ^ 2, 2 * x 2 * x 3]

/-- The covering involution `(x₀, x₁, w) ↦ (x₀, x₁, -w)`. -/
def coverInvolution (x : Coord) : Coord :=
  ![x 0, x 1, -x 2, -x 3]

/-- The Jacobian matrix of a map of the coordinate space: the entry `(ν, μ)` is the derivative of
the component `ν` along the coordinate vector `μ`. -/
def jacobian (φ : Coord → Coord) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ν μ => fderiv ℝ φ x (Pi.single μ 1) ν

/-- The derivative of a vector valued function along the coordinate vector `μ`. -/
def partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 4) (f : Coord → F)
    (x : Coord) : F :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The orbifold `X̌` of a closed pair `(X, S)` with an orbifold metric of cone angle `π` along
`S`, an orbifold `SO(3)`-bundle on it with holonomy of order two around `S`, and a smooth
orbifold connection on this bundle.

* The charts `chart i`, defined on the open sets `domain i` of `ℝ⁴`, are an oriented smooth atlas
  of the compact Hausdorff space `X` in which `S` is the plane `y₂ = y₃ = 0`.
* The orbifold charts are the composites `chart i ∘ branchedCover`.  Any two points of orbifold
  charts over one point of `X` are matched by a smooth orientation preserving local map `φ` over
  `X`, which carries the one Gram matrix of the metric to the other and, with a smooth change of
  frames `h`, the one connection to the other.
* `transition i j x y` is the change of frames from the point `x` of the orbifold chart `i` to the
  point `y` of the orbifold chart `j` over the same point of `X ∖ S`; it obeys the cocycle law,
  and from `x` to its partner `coverInvolution x` it is the rotation `reflection i`, which is
  not the identity when the chart meets `S`.

See more: kronheimer-mrowka-unknot-detector p.20; kronheimer-mrowka-unknot-detector p.20
Convention: smooth structure, orientation of `X` are the atlas's; `P̌` is given by its cocycle, `Ǎ₁` by components in orbifold frames; `Ǎ₁` may be any smooth orbifold connection, wider than extending a model connection, one reducible near `S` with holonomy parameter `1/4`; `SO(3)` acts on `ℝ³`, its Lie algebra. -/
structure ConeBundle (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] (S : Set X)
    where
  /-- The index set of the atlas. -/
  Index : Type
  /-- The domains of the charts. -/
  domain : Index → Set Coord
  /-- The charts of `X`, as parametrisations. -/
  chart : Index → Coord → X
  continuousOn_chart : ∀ i, ContinuousOn (chart i) (domain i)
  injOn_chart : ∀ i, Set.InjOn (chart i) (domain i)
  isOpen_image : ∀ i U, IsOpen U → U ⊆ domain i → IsOpen (chart i '' U)
  exists_chart : ∀ x, ∃ i, x ∈ chart i '' domain i
  chart_mem_iff : ∀ i, ∀ y ∈ domain i, chart i y ∈ S ↔ y 2 = 0 ∧ y 3 = 0
  exists_change : ∀ i j, ∀ y ∈ domain i, ∀ z ∈ domain j, chart i y = chart j z →
    ∃ (U : Set Coord) (χ : Coord → Coord), IsOpen U ∧ y ∈ U ∧ U ⊆ domain i ∧ χ y = z ∧
      Set.MapsTo χ U (domain j) ∧ ContDiffOn ℝ ∞ χ U ∧
      ∀ r ∈ U, chart j (χ r) = chart i r ∧ 0 < (jacobian χ r).det
  /-- The Gram matrices of the orbifold metric in the orbifold charts. -/
  metric : Index → Coord → Matrix (Fin 4) (Fin 4) ℝ
  contDiffOn_metric : ∀ i μ ν,
    ContDiffOn ℝ ∞ (fun x => metric i x μ ν) (branchedCover ⁻¹' domain i)
  posDef_metric : ∀ i, ∀ x ∈ branchedCover ⁻¹' domain i, (metric i x).PosDef
  /-- The components of the connection in the orbifold frames. -/
  connection : Index → Coord → Fin 4 → Fin 3 → ℝ
  contDiffOn_connection : ∀ i μ a,
    ContDiffOn ℝ ∞ (fun x => connection i x μ a) (branchedCover ⁻¹' domain i)
  /-- The action of the covering involution on the fibre. -/
  reflection : Index → Matrix (Fin 3) (Fin 3) ℝ
  reflection_ne_one : ∀ i, (∃ y ∈ domain i, y 2 = 0 ∧ y 3 = 0) → reflection i ≠ 1
  /-- The changes of frames between points of orbifold charts over one point of `X ∖ S`. -/
  transition : Index → Index → Coord → Coord → Matrix (Fin 3) (Fin 3) ℝ
  transition_mem : ∀ i j, ∀ x ∈ branchedCover ⁻¹' domain i, ∀ y ∈ branchedCover ⁻¹' domain j,
    chart i (branchedCover x) = chart j (branchedCover y) → chart i (branchedCover x) ∉ S →
      transition i j x y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  transition_self : ∀ i, ∀ x ∈ branchedCover ⁻¹' domain i, chart i (branchedCover x) ∉ S →
    transition i i x x = 1 ∧ transition i i x (coverInvolution x) = reflection i
  transition_comp : ∀ i j l, ∀ x ∈ branchedCover ⁻¹' domain i,
    ∀ y ∈ branchedCover ⁻¹' domain j, ∀ z ∈ branchedCover ⁻¹' domain l,
    chart i (branchedCover x) = chart j (branchedCover y) →
    chart j (branchedCover y) = chart l (branchedCover z) → chart i (branchedCover x) ∉ S →
      transition j l y z * transition i j x y = transition i l x z
  exists_lift : ∀ i j, ∀ x ∈ branchedCover ⁻¹' domain i, ∀ y ∈ branchedCover ⁻¹' domain j,
    chart i (branchedCover x) = chart j (branchedCover y) →
    ∃ (U : Set Coord) (φ : Coord → Coord) (h : Coord → Matrix (Fin 3) (Fin 3) ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ branchedCover ⁻¹' domain i ∧ φ x = y ∧
      Set.MapsTo φ U (branchedCover ⁻¹' domain j) ∧ ContDiffOn ℝ ∞ φ U ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun r => h r a b) U) ∧
      ∀ r ∈ U, chart j (branchedCover (φ r)) = chart i (branchedCover r) ∧
        0 < (jacobian φ r).det ∧
        (chart i (branchedCover r) ∉ S → h r = transition i j r (φ r)) ∧
        (jacobian φ r)ᵀ * metric j (φ r) * jacobian φ r = metric i r ∧
        ∀ (μ : Fin 4) (v : Fin 3 → ℝ),
          crossProduct (∑ ν, jacobian φ r ν μ • connection j (φ r) ν) (h r *ᵥ v) =
            h r *ᵥ crossProduct (connection i r μ) v -
              partialDeriv μ (fun s => h s *ᵥ v) r

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

theorem isOpen_domain (i : B.Index) : IsOpen (B.domain i) :=
  isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨U, -, hU, hyU, hUd, -⟩ := B.exists_change i i y hy y hy rfl
    exact Filter.mem_of_superset (hU.mem_nhds hyU) hUd

/-- The domain of the orbifold chart `i`. -/
def coverDomain (i : B.Index) : Set Coord := branchedCover ⁻¹' B.domain i

/-- The orbifold chart `i`. -/
def coverChart (i : B.Index) (x : Coord) : X := B.chart i (branchedCover x)

/-- A family of `p`-tensor fields, one in each orbifold chart, is a smooth orbifold `p`-form with
values in the adjoint bundle: its components are smooth on the chart and zero outside it, they
are alternating in the `p` indices, and wherever a smooth map `φ` between orbifold charts lies
over the identity of `X` the pullback of the one component tensor by `φ` is the change of frames
applied to the other, off `S`. -/
def IsForm (p : ℕ) (a : B.Index → TensorField p) : Prop :=
  (∀ i idx b, ContDiffOn ℝ ∞ (fun x => a i x idx b) (B.coverDomain i)) ∧
    (∀ i, ∀ x ∉ B.coverDomain i, a i x = 0) ∧
    (∀ i x idx (σ : Equiv.Perm (Fin p)),
      a i x (idx ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • a i x idx) ∧
    ∀ i j (U : Set Coord) (φ : Coord → Coord), IsOpen U → U ⊆ B.coverDomain i →
      Set.MapsTo φ U (B.coverDomain j) → ContDiffOn ℝ ∞ φ U →
      (∀ r ∈ U, B.coverChart j (φ r) = B.coverChart i r) →
      ∀ r ∈ U, B.coverChart i r ∉ S → ∀ idx : Fin p → Fin 4,
        ∑ idx' : Fin p → Fin 4, (∏ s, jacobian φ r (idx' s) (idx s)) • a j (φ r) idx' =
          B.transition i j r (φ r) *ᵥ a i r idx

/-- The space `Ω^p(X̌; g_P̌)` of smooth orbifold `p`-forms with values in the adjoint bundle. -/
def forms (p : ℕ) : Submodule ℝ (B.Index → TensorField p) where
  carrier := {a | B.IsForm p a}
  zero_mem' := ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ _ _ => (smul_zero _).symm, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      simp⟩
  add_mem' := by
    rintro a b ⟨ha, ha0, has, hat⟩ ⟨hb, hb0, hbs, hbt⟩
    refine ⟨fun i idx c => ContDiffOn.add (ha i idx c) (hb i idx c), fun i x hx => ?_,
      fun i x idx σ => ?_, fun i j U φ hU hUi hm hφ hl r hr hS idx => ?_⟩
    · simp [ha0 i x hx, hb0 i x hx]
    · simp only [Pi.add_apply, has i x idx σ, hbs i x idx σ, smul_add]
    · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Matrix.mulVec_add,
        hat i j U φ hU hUi hm hφ hl r hr hS idx, hbt i j U φ hU hUi hm hφ hl r hr hS idx]
  smul_mem' := by
    rintro c a ⟨ha, ha0, has, hat⟩
    refine ⟨fun i idx b => ContDiffOn.const_smul c (ha i idx b), fun i x hx => ?_,
      fun i x idx σ => ?_, fun i j U φ hU hUi hm hφ hl r hr hS idx => ?_⟩
    · simp [ha0 i x hx]
    · simp only [Pi.smul_apply, has i x idx σ]
      rw [smul_comm]
    · simp only [Pi.smul_apply, Matrix.mulVec_smul, ← hat i j U φ hU hUi hm hφ hl r hr hS idx,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end ConeBundle

end InstantonFloer
