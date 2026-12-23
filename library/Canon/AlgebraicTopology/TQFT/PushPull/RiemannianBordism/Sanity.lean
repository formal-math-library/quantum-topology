import Canon.AlgebraicTopology.TQFT.PushPull.RiemannianBordism
import Canon.Lemmas.Manifold.CylinderMaps.Orientation
import Canon.Lemmas.Manifold.CylinderMaps.Speed
import Canon.Lemmas.Manifold.FlatCylinderMaps
import Canon.Lemmas.Manifold.FlatCylinderWarpedMetric
import Canon.Lemmas.Manifold.ScaledMetric
import Canon.Lemmas.Manifold.WarpedCylinderCollar
import Canon.Lemmas.Manifold.ZeroMetric

/-!
# Tests for the Riemannian bordism category

Objects: the flat torus `ℝᵈ / ℤᵈ` (the positively oriented point for `d = 0`, the circle of
length `1` for `d = 1`), the same point with the negative orientation, a torus with a scaled
metric, two positive points with the zero metric, and the empty manifold of each dimension.
The metric of an object pairs smooth vector fields to a smooth function, it is symmetric and
positive definite, and the zero form is no metric in positive dimension.

Bordisms: the flat cylinder of length `τ` over the flat torus, which for `d = 0` is the
Riemannian interval of length `τ` from the positive point to itself, and the empty bordism. The
inclusions of the ends of a Riemannian bordism are isometric, so the flat cylinder is no bordism
between scaled tori. Isometric ends are not enough: the warped cylinder `(1 + t)² g + dt²` over
the circle has isometric ends and is no Riemannian bordism, having no product collar. Gluing the
cylinder of length `τ₁` to the cylinder of length `τ₂` gives the cylinder of length `τ₁ + τ₂`,
and for intervals no other length.
-/

namespace RiemannianClosedManifold

open Set Topology ClosedOrientedManifold Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

/-- The flat torus `ℝᵈ / ℤᵈ` with its standard orientation and its flat metric. For `d = 0` it is
the positively oriented point, for `d = 1` the circle of length `1`. -/
def flatTorus (d : ℕ) : RiemannianClosedManifold.{0} d :=
  ⟨FlatTorus.closedOriented d, (FlatTorus.metric d).toRiemannianMetric,
    (FlatTorus.metric d).contMDiff⟩

/-- The metric of the flat torus is the Euclidean inner product on every tangent space. -/
theorem flatTorus_metric_inner (d : ℕ) (y : (flatTorus d).carrier)
    (v w : EuclideanSpace ℝ (Fin d)) : (flatTorus d).metric.inner y v w = inner ℝ v w :=
  rfl

/-- The flat torus of dimension `0` is a single point. -/
theorem card_flatTorus_zero : Nat.card (flatTorus 0).carrier = 1 :=
  have : Unique (flatTorus 0).carrier := inferInstanceAs (Unique (Fin 0 → AddCircle (1 : ℝ)))
  Nat.card_unique

/-- The point `flatTorus 0` is positively oriented. -/
theorem flatTorus_zero_orientation (y : (flatTorus 0).carrier) :
    (flatTorus 0).orientation.toFun y = positiveOrientation :=
  Module.Basis.orientation_isEmpty _

/-- The manifold `Y` with its orientation reversed and the same metric. -/
def reverse {n : ℕ} (Y : RiemannianClosedManifold.{u} n) : RiemannianClosedManifold.{u} n :=
  ⟨⟨Y.carrier, Y.orientation.neg⟩, Y.metric, Y.contMDiff_metric⟩

/-- The reverse of the positively oriented point is the negatively oriented point. -/
theorem reverse_flatTorus_zero_orientation (y : (flatTorus 0).carrier) :
    (reverse (flatTorus 0)).orientation.toFun y = -positiveOrientation :=
  congrArg Neg.neg (flatTorus_zero_orientation y)

/-- The torus `ℝᵈ / ℤᵈ` with `c` times its flat metric, for `c ≥ 1`: lengths are multiplied by
`√c`. -/
def scaledTorus (d : ℕ) (c : ℝ) (hc : 1 ≤ c) : RiemannianClosedManifold.{0} d :=
  ⟨FlatTorus.closedOriented d, (scaledMetric (FlatTorus.metric d) c hc).toRiemannianMetric,
    (scaledMetric (FlatTorus.metric d) c hc).contMDiff⟩

/-- The metric of the scaled torus is `c` times the Euclidean inner product. -/
theorem scaledTorus_metric_inner (d : ℕ) (c : ℝ) (hc : 1 ≤ c) (y : (scaledTorus d c hc).carrier)
    (v w : EuclideanSpace ℝ (Fin d)) :
    (scaledTorus d c hc).metric.inner y v w = c * inner ℝ v w :=
  rfl

/-- Two positively oriented points, with the zero metric. -/
def twoPoints : RiemannianClosedManifold.{0} 0 where
  carrier := FlatTorus 0 ⊕ FlatTorus 0
  orientation := ⟨fun _ => positiveOrientation, IntervalOverPoint.exists_frame_of_dim_zero _⟩
  metric := (zeroMetric fun _ => IntervalOverPoint.subsingleton_euclidean_zero).toRiemannianMetric
  contMDiff_metric := (zeroMetric fun _ => IntervalOverPoint.subsingleton_euclidean_zero).contMDiff

/-- The manifold `twoPoints` has two points. -/
theorem card_twoPoints : Nat.card twoPoints.carrier = 2 := by
  have : Unique (FlatTorus 0) := inferInstanceAs (Unique (Fin 0 → AddCircle (1 : ℝ)))
  change Nat.card (FlatTorus 0 ⊕ FlatTorus 0) = 2
  rw [Nat.card_sum, Nat.card_unique]

/-- Both points of `twoPoints` are positively oriented. -/
theorem twoPoints_orientation (y : twoPoints.carrier) :
    twoPoints.orientation.toFun y = positiveOrientation :=
  rfl

/-- The metric of `twoPoints` is zero. -/
theorem twoPoints_metric_inner (y : twoPoints.carrier) (v w : EuclideanSpace ℝ (Fin 0)) :
    twoPoints.metric.inner y v w = 0 :=
  rfl

/-- The empty manifold of dimension `n`, an object of the bordism category. -/
def empty (n : ℕ) : RiemannianClosedManifold.{0} n :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) Empty := ChartedSpace.empty _ _
  ⟨⟨Empty, ⟨fun x => x.elim, fun x => x.elim⟩⟩,
    (zeroMetric fun x : Empty => x.elim).toRiemannianMetric,
    (zeroMetric fun x : Empty => x.elim).contMDiff⟩

/-- The empty object has no point. -/
theorem isEmpty_empty (n : ℕ) : IsEmpty (empty n).carrier :=
  inferInstanceAs (IsEmpty Empty)

/-- The metric of a closed Riemannian manifold as a smooth Riemannian metric on its tangent
bundle, in the sense of Mathlib. -/
def tangentMetric {n : ℕ} (Y : RiemannianClosedManifold.{u} n) :
    Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : Y.carrier => TangentSpace (𝓡 n) y) :=
  { Y.metric with contMDiff := Y.contMDiff_metric }

/-- A closed oriented manifold with a smooth Riemannian metric on its tangent bundle is a closed
Riemannian manifold, with that metric. -/
theorem tangentMetric_mk {n : ℕ} (M : ClosedOrientedManifold.{u} n)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : M.carrier => TangentSpace (𝓡 n) y)) :
    (⟨M, g.toRiemannianMetric, g.contMDiff⟩ :
      RiemannianClosedManifold.{u} n).tangentMetric = g :=
  rfl

/-- The metric of a closed Riemannian manifold pairs two smooth vector fields to a smooth
function. -/
theorem contMDiff_inner {n : ℕ} (Y : RiemannianClosedManifold.{u} n)
    (V W : ∀ y : Y.carrier, TangentSpace (𝓡 n) y)
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun y : Y.carrier => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (V y) :
        TangentBundle (𝓡 n) Y.carrier)))
    (hW : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun y : Y.carrier => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (W y) :
        TangentBundle (𝓡 n) Y.carrier))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun y : Y.carrier => Y.metric.inner y (V y) (W y)) := by
  have h : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ (fun y : Y.carrier =>
      Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial Y.carrier ℝ) y
        (Y.metric.inner y (V y) (W y))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin n))
      (F₂ := EuclideanSpace ℝ (Fin n)) Y.contMDiff_metric hV hW
  intro x
  have hx := h x
  simp only [Bundle.contMDiffAt_totalSpace] at hx
  exact hx.2

/-- The metric of a closed Riemannian manifold is positive definite: a tangent vector other than
zero has positive square length. -/
theorem inner_self_pos {n : ℕ} (Y : RiemannianClosedManifold.{u} n) (y : Y.carrier)
    (v : TangentSpace (𝓡 n) y) (hv : v ≠ 0) : 0 < Y.metric.inner y v v :=
  Y.metric.pos y v hv

/-- The metric of a closed Riemannian manifold is symmetric. -/
theorem inner_comm {n : ℕ} (Y : RiemannianClosedManifold.{u} n) (y : Y.carrier)
    (v w : TangentSpace (𝓡 n) y) : Y.metric.inner y v w = Y.metric.inner y w v :=
  Y.metric.symm y v w

/-- The zero form is not a Riemannian metric on a nonempty manifold of positive dimension. -/
theorem not_forall_inner_self_eq_zero {n : ℕ} (Y : RiemannianClosedManifold.{u} (n + 1))
    [Nonempty Y.carrier] :
    ¬ ∀ (y : Y.carrier) (v : TangentSpace (𝓡 (n + 1)) y), Y.metric.inner y v v = 0 := by
  intro h
  have hne : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ≠ 0 := by
    simp
  exact (Y.metric.pos (Classical.arbitrary Y.carrier) _ hne).ne' (h _ _)

end

end RiemannianClosedManifold

namespace RiemannianCobordism

open Set Topology ClosedOrientedManifold Manifold RiemannianClosedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ} {Y₀ Y₁ Y₂ : RiemannianClosedManifold.{u} n}

/-- The inclusion of the incoming end of a Riemannian bordism is isometric: the metric of the
bordism restricts along it to the metric of the end. -/
theorem isometry_in (W : RiemannianCobordism Y₀ Y₁) (y : Y₀.carrier)
    (v w : TangentSpace (𝓡 n) y) :
    W.metric.inner (W.inclIn y) (mfderiv (𝓡 n) (𝓑 n) W.inclIn y v)
      (mfderiv (𝓡 n) (𝓑 n) W.inclIn y w) = Y₀.metric.inner y v w := by
  obtain ⟨ε, hε, c₀, c₁, h₀, h₁, -, hc₀, -⟩ := W.exists_collar
  obtain ⟨hs, hm⟩ := hc₀ (y, 0) hε
  have hincl : W.inclIn = c₀ ∘ fun y => (y, (0 : EuclideanHalfSpace 1)) :=
    funext fun y => (h₀ y).symm
  have hd : ∀ u : TangentSpace (𝓡 n) y, mfderiv (𝓡 n) (𝓑 n) (c₀ ∘ fun y => (y, 0)) y u =
      mfderiv (𝓑 n) (𝓑 n) c₀ (y, 0) (u, 0) := fun u =>
    (congrArg (fun L => L u) (mfderiv_comp y (hs.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const))).trans
      (congrArg (mfderiv (𝓑 n) (𝓑 n) c₀ (y, 0)) (congrArg (fun L => L u) mfderiv_prod_left))
  have hm' := hm (v, 0) (w, 0)
  rw [hincl]
  simp only [Function.comp_apply]
  rw [hd v, hd w]
  simpa using hm'

/-- The inclusion of the outgoing end of a Riemannian bordism is isometric. -/
theorem isometry_out (W : RiemannianCobordism Y₀ Y₁) (y : Y₁.carrier)
    (v w : TangentSpace (𝓡 n) y) :
    W.metric.inner (W.inclOut y) (mfderiv (𝓡 n) (𝓑 n) W.inclOut y v)
      (mfderiv (𝓡 n) (𝓑 n) W.inclOut y w) = Y₁.metric.inner y v w := by
  obtain ⟨ε, hε, c₀, c₁, h₀, h₁, -, -, hc₁⟩ := W.exists_collar
  obtain ⟨hs, hm⟩ := hc₁ (y, 0) hε
  have hincl : W.inclOut = c₁ ∘ fun y => (y, (0 : EuclideanHalfSpace 1)) :=
    funext fun y => (h₁ y).symm
  have hd : ∀ u : TangentSpace (𝓡 n) y, mfderiv (𝓡 n) (𝓑 n) (c₁ ∘ fun y => (y, 0)) y u =
      mfderiv (𝓑 n) (𝓑 n) c₁ (y, 0) (u, 0) := fun u =>
    (congrArg (fun L => L u) (mfderiv_comp y (hs.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const))).trans
      (congrArg (mfderiv (𝓑 n) (𝓑 n) c₁ (y, 0)) (congrArg (fun L => L u) mfderiv_prod_left))
  have hm' := hm (v, 0) (w, 0)
  rw [hincl]
  simp only [Function.comp_apply]
  rw [hd v, hd w]
  simpa using hm'

/-- The metric of a Riemannian bordism as a smooth Riemannian metric on its tangent bundle, in
the sense of Mathlib. -/
def bordismMetric (W : RiemannianCobordism Y₀ Y₁) :
    Bundle.ContMDiffRiemannianMetric (𝓑 n) ∞
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (fun x : W.W => TangentSpace (𝓑 n) x) :=
  { W.metric with contMDiff := W.contMDiff_metric }

/-- The metric of a Riemannian bordism pairs two smooth vector fields to a smooth function. -/
theorem contMDiff_inner_bordism (W : RiemannianCobordism Y₀ Y₁)
    (V V' : ∀ x : W.W, TangentSpace (𝓑 n) x)
    (hV : ContMDiff (𝓑 n)
      ((𝓑 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))) ∞
      (fun x : W.W => (Bundle.TotalSpace.mk'
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) x (V x) :
          TangentBundle (𝓑 n) W.W)))
    (hV' : ContMDiff (𝓑 n)
      ((𝓑 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))) ∞
      (fun x : W.W => (Bundle.TotalSpace.mk'
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) x (V' x) :
          TangentBundle (𝓑 n) W.W))) :
    ContMDiff (𝓑 n) 𝓘(ℝ) ∞ (fun x : W.W => W.metric.inner x (V x) (V' x)) := by
  have h : ContMDiff (𝓑 n) ((𝓑 n).prod 𝓘(ℝ)) ∞ (fun x : W.W =>
      Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial W.W ℝ) x (W.metric.inner x (V x) (V' x))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (F₂ := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) W.contMDiff_metric hV hV'
  intro x
  have hx := h x
  simp only [Bundle.contMDiffAt_totalSpace] at hx
  exact hx.2

/-- The flat cylinder of length `τ` over the flat torus, a Riemannian bordism from the flat torus
to itself: the product `FlatTorus d × [0, 1]` with the metric `g + τ² dt²`. For `d = 0` it is the
Riemannian interval of length `τ`, from the positively oriented point to itself. -/
def flatCylinder (d : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    RiemannianCobordism (flatTorus d) (flatTorus d) where
  toCobordism := FlatTorus.cylinder d
  metric := (FlatTorus.cylinderMetric d τ hτ).toRiemannianMetric
  contMDiff_metric := (FlatTorus.cylinderMetric d τ hτ).contMDiff
  exists_collar := FlatTorus.exists_collar_cylinderMetric d hτ

/-- The cylinder over the flat torus carries, for each length `τ > 0`, the structure of a
Riemannian bordism with the metric `g + τ² dt²`. -/
theorem exists_flatCylinder (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : RiemannianCobordism (flatTorus d) (flatTorus d),
      W.toCobordism = FlatTorus.cylinder d ∧
        ∀ (x : W.W) (v w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)),
          W.metric.inner x v w = inner ℝ v.1 w.1 + τ ^ 2 * inner ℝ v.2 w.2 :=
  ⟨flatCylinder d τ hτ, rfl, FlatTorus.cylinderMetric_inner d τ hτ⟩

/-- The flat cylinder is not a Riemannian bordism between scaled tori: the inclusions of its
ends would not be isometric. -/
theorem not_exists_flatCylinder_scaledTorus (d : ℕ) {c τ : ℝ} (hc : 1 < c) :
    ¬ ∃ W : RiemannianCobordism (scaledTorus (d + 1) c hc.le) (scaledTorus (d + 1) c hc.le),
      W.toCobordism = FlatTorus.cylinder (d + 1) ∧
        ∀ (x : W.W) (v w : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1)),
          W.metric.inner x v w = inner ℝ v.1 w.1 + τ ^ 2 * inner ℝ v.2 w.2 := by
  rintro ⟨⟨Wc, g, hs, hcol⟩, hW, hg⟩
  dsimp only at hW
  subst hW
  have h := isometry_in (Y₀ := scaledTorus (d + 1) c hc.le) (Y₁ := scaledTorus (d + 1) c hc.le)
    ⟨FlatTorus.cylinder (d + 1), g, hs, hcol⟩ (0 : FlatTorus (d + 1))
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have hD := BordismConstruction.cylOr_mfderiv_end (Y := FlatTorus.closedOriented (d + 1)) ⊥
    (0 : FlatTorus (d + 1)) (EuclideanSpace.single 0 1)
  have h2 := hg ((0 : FlatTorus (d + 1)), ⊥) (EuclideanSpace.single 0 1, 0)
    (EuclideanSpace.single 0 1, 0)
  have h3 : c * inner ℝ (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) =
      inner ℝ (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) +
        τ ^ 2 * inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
    (h.symm.trans (congrArg (fun u : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1) =>
      g.inner ((0 : FlatTorus (d + 1)), (⊥ : Icc (0 : ℝ) 1)) u u) hD)).trans h2
  simp at h3
  linarith

/-- The warped metric `(1 + t)² g + dt²` of the cylinder over the circle, at height `t`, is a
smooth Riemannian metric for which the inclusions of the two ends are isometric, as
`isometry_in` and `isometry_out` ask of a Riemannian bordism: it restricts to the metric `g` of
the circle on the incoming end and to `4 g` on the outgoing end. -/
theorem exists_warpedMetric_isometry_ends :
    ∃ g : Bundle.ContMDiffRiemannianMetric (𝓑 1) ∞
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 => TangentSpace (𝓑 1) x),
      (∀ (x : FlatTorus 1 × Icc (0 : ℝ) 1)
        (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
          g.inner x v w = (1 + (x.2 : ℝ)) ^ 2 * inner ℝ v.1 w.1 + inner ℝ v.2 w.2) ∧
      (∀ (y : FlatTorus 1) (v w : EuclideanSpace ℝ (Fin 1)),
        g.inner ((FlatTorus.cylinder 1).inclIn y)
          (mfderiv (𝓡 1) (𝓑 1) (FlatTorus.cylinder 1).inclIn y v)
          (mfderiv (𝓡 1) (𝓑 1) (FlatTorus.cylinder 1).inclIn y w) =
            (flatTorus 1).metric.inner y v w) ∧
      ∀ (y : FlatTorus 1) (v w : EuclideanSpace ℝ (Fin 1)),
        g.inner ((FlatTorus.cylinder 1).inclOut y)
          (mfderiv (𝓡 1) (𝓑 1) (FlatTorus.cylinder 1).inclOut y v)
          (mfderiv (𝓡 1) (𝓑 1) (FlatTorus.cylinder 1).inclOut y w) =
            (scaledTorus 1 4 (by norm_num)).metric.inner y v w := by
  refine ⟨FlatTorus.warpedCylinderMetric, FlatTorus.warpedCylinderMetric_inner,
    fun y v w => ?_, fun y v w => ?_⟩
  · have hD := fun u => BordismConstruction.cylOr_mfderiv_end (Y := FlatTorus.closedOriented 1)
      ⊥ y u
    refine (congrArg₂ (fun a b => FlatTorus.warpedCylinderMetric.inner (y, ⊥) a b)
      (hD v) (hD w)).trans ?_
    refine (FlatTorus.warpedCylinderMetric_inner ((y : FlatTorus 1), ⊥) (v, 0) (w, 0)).trans ?_
    change (1 + (0 : ℝ)) ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v w +
      inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) 0 = @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v w
    simp
  · have hD := fun u => BordismConstruction.cylOr_mfderiv_end (Y := FlatTorus.closedOriented 1)
      ⊤ y u
    refine (congrArg₂ (fun a b => FlatTorus.warpedCylinderMetric.inner (y, ⊤) a b)
      (hD v) (hD w)).trans ?_
    refine (FlatTorus.warpedCylinderMetric_inner ((y : FlatTorus 1), ⊤) (v, 0) (w, 0)).trans ?_
    change (1 + (1 : ℝ)) ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v w +
      inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) 0 = 4 * @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v w
    norm_num

/-- Something that fails it, although the inclusions of its two ends are isometric
(`exists_warpedMetric_isometry_ends`): the warped cylinder over the circle, with the metric
`(1 + t)² g + dt²` at height `t`. This metric is not a product near the incoming end, so the
cylinder with this metric is no Riemannian bordism from the circle to the circle with the metric
`4 g`: the product collar is not a consequence of the other laws. -/
theorem not_exists_warpedCylinder :
    ¬ ∃ (g : Bundle.RiemannianMetric fun x : FlatTorus 1 × Icc (0 : ℝ) 1 =>
        TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x)
      (W : RiemannianCobordism (flatTorus 1) (scaledTorus 1 4 (by norm_num))),
      (∀ (x : FlatTorus 1 × Icc (0 : ℝ) 1)
        (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
          g.inner x v w = (1 + (x.2 : ℝ)) ^ 2 * inner ℝ v.1 w.1 + inner ℝ v.2 w.2) ∧
        W.toCobordism = FlatTorus.cylinder 1 ∧ W.metric ≍ g := by
  rintro ⟨g, ⟨Wc, g', hs, hcol⟩, hg, hW, hgg⟩
  dsimp only at hW hgg
  subst hW
  obtain rfl := eq_of_heq hgg
  obtain ⟨ε, hε, c₀, c₁, h₀, -, -, hc₀, -⟩ := hcol
  refine FlatTorus.not_exists_collar_warped ⟨ε, hε, c₀, h₀, fun p hp => ?_⟩
  obtain ⟨hsm, hm⟩ := hc₀ p hp
  exact ⟨hsm, fun v w => (hg _ _ _).symm.trans (hm v w)⟩

/-- The semigroup law of flat cylinders: gluing the cylinder of length `τ₁` to the cylinder of
length `τ₂` gives the cylinder of length `τ₁ + τ₂`. For `d = 0` these are the Riemannian
intervals. -/
theorem flatCylinder_isGluing (d : ℕ) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    (flatCylinder d τ₁ h₁).IsGluing (flatCylinder d τ₂ h₂)
      (flatCylinder d (τ₁ + τ₂) (add_pos h₁ h₂)) := by
  have h₃ : 0 < τ₁ + τ₂ := add_pos h₁ h₂
  have hρ0 : 0 < τ₁ / (τ₁ + τ₂) := div_pos h₁ h₃
  have hρ1 : τ₁ / (τ₁ + τ₂) < 1 := (div_lt_one h₃).2 (by linarith)
  have hl := Cylinder.lower_mem hρ0.le hρ1.le
  have hu := Cylinder.upper_mem hρ0.le hρ1.le
  have hc₁ : (τ₁ / (τ₁ + τ₂)) ^ 2 * (τ₁ + τ₂) ^ 2 = τ₁ ^ 2 := by
    field_simp
  have hc₂ : (1 - τ₁ / (τ₁ + τ₂)) ^ 2 * (τ₁ + τ₂) ^ 2 = τ₂ ^ 2 := by
    field_simp
    ring
  refine ⟨Cylinder.affine 0 (τ₁ / (τ₁ + τ₂)),
    Cylinder.affine (τ₁ / (τ₁ + τ₂)) (1 - τ₁ / (τ₁ + τ₂)), Cylinder.contMDiff_affine hl,
    Cylinder.isClosedEmbedding_affine hρ0.ne' hl,
    FlatTorus.cylinderMetric_affine d h₁ h₃ hc₁ hl, Cylinder.contMDiff_affine hu,
    Cylinder.isClosedEmbedding_affine (sub_pos.2 hρ1).ne' hu,
    FlatTorus.cylinderMetric_affine d h₂ h₃ hc₂ hu,
    Cylinder.isPreservedBy_affine (FlatTorus.closedOriented d) hρ0 hl,
    Cylinder.isPreservedBy_affine (FlatTorus.closedOriented d) (sub_pos.2 hρ1) hu,
    Cylinder.range_lower_union_range_upper hρ0 hρ1,
    Cylinder.range_lower_inter_range_upper hρ0 hρ1, funext fun y => ?_, funext fun y => ?_,
    funext fun y => ?_⟩
  · change Cylinder.affine 0 (τ₁ / (τ₁ + τ₂)) (y, ⊤) =
      Cylinder.affine (τ₁ / (τ₁ + τ₂)) (1 - τ₁ / (τ₁ + τ₂)) (y, ⊥)
    rw [Cylinder.affine_top ⟨by linarith, by linarith⟩, Cylinder.affine_bot ⟨hρ0.le, hρ1.le⟩]
    exact Prod.ext rfl (Subtype.ext (zero_add _))
  · exact Cylinder.affine_bot ⟨le_rfl, zero_le_one⟩ y
  · change Cylinder.affine (τ₁ / (τ₁ + τ₂)) (1 - τ₁ / (τ₁ + τ₂)) (y, ⊤) = (y, ⊤)
    rw [Cylinder.affine_top ⟨by linarith, by linarith⟩]
    exact Prod.ext rfl (Subtype.ext (add_sub_cancel _ _))

/-- Gluing the Riemannian interval of length `τ₁` to the interval of length `τ₂` gives no
interval but the one of length `τ₁ + τ₂`. -/
theorem eq_add_of_isGluing_flatCylinder {τ₁ τ₂ τ₃ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (h₃ : 0 < τ₃)
    (h : (flatCylinder 0 τ₁ h₁).IsGluing (flatCylinder 0 τ₂ h₂) (flatCylinder 0 τ₃ h₃)) :
    τ₃ = τ₁ + τ₂ := by
  obtain ⟨j₁, j₂, hs₁, -, hi₁, hs₂, -, hi₂, -, -, -, -, hmid, hin, hout⟩ := h
  have hsub := IntervalOverPoint.subsingleton_euclidean_zero
  have speed : ∀ (j : FlatTorus 0 × Icc (0 : ℝ) 1 → FlatTorus 0 × Icc (0 : ℝ) 1) (τ : ℝ)
      (hτ : 0 < τ), (∀ x (v w : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)),
        (FlatTorus.cylinderMetric 0 τ₃ h₃).inner (j x) (mfderiv (𝓑 0) (𝓑 0) j x v)
          (mfderiv (𝓑 0) (𝓑 0) j x w) = (FlatTorus.cylinderMetric 0 τ hτ).inner x v w) →
      ∀ x, ‖(mfderiv (𝓑 0) (𝓑 0) j x ((0, EuclideanSpace.single 0 1) :
        EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))).2‖ = τ / τ₃ := by
    intro j τ hτ hi x
    have h := (FlatTorus.cylinderMetric_inner 0 τ₃ h₃ (j x) _ _).symm.trans
      ((hi x (0, EuclideanSpace.single 0 1) (0, EuclideanSpace.single 0 1)).trans
        (FlatTorus.cylinderMetric_inner 0 τ hτ x _ _))
    rw [Subsingleton.elim (mfderiv (𝓑 0) (𝓑 0) j x ((0, EuclideanSpace.single 0 1) :
      EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))).1 0] at h
    simp only [inner_zero_left, zero_add, real_inner_self_eq_norm_sq, PiLp.norm_single,
      norm_one, one_pow, mul_one] at h
    rw [eq_div_iff h₃.ne']
    exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) h₃.le) hτ.le).1 (by rw [mul_pow]; linarith)
  have e₁ := Cylinder.abs_height_top_sub_height_bot (hs₁.of_le (by simp)) (0 : FlatTorus 0)
    fun s => speed j₁ τ₁ h₁ hi₁ (0, s)
  have e₂ := Cylinder.abs_height_top_sub_height_bot (hs₂.of_le (by simp)) (0 : FlatTorus 0)
    fun s => speed j₂ τ₂ h₂ hi₂ (0, s)
  have hb : j₁ ((0 : FlatTorus 0), ⊥) = ((0 : FlatTorus 0), ⊥) := congrFun hin (0 : FlatTorus 0)
  have ht : j₂ ((0 : FlatTorus 0), ⊤) = ((0 : FlatTorus 0), ⊤) := congrFun hout (0 : FlatTorus 0)
  have hm : j₁ ((0 : FlatTorus 0), ⊤) = j₂ ((0 : FlatTorus 0), ⊥) := congrFun hmid (0 : FlatTorus 0)
  rw [hb, hm] at e₁
  rw [ht] at e₂
  have h0 := (j₂ ((0 : FlatTorus 0), ⊥)).2.2.1
  have h1 := (j₂ ((0 : FlatTorus 0), ⊥)).2.2.2
  have e₁' : ((j₂ ((0 : FlatTorus 0), ⊥)).2 : ℝ) = τ₁ / τ₃ := by
    have : |((j₂ ((0 : FlatTorus 0), ⊥)).2 : ℝ) - 0| = τ₁ / τ₃ := e₁
    rwa [sub_zero, abs_of_nonneg h0] at this
  have e₂' : 1 - ((j₂ ((0 : FlatTorus 0), ⊥)).2 : ℝ) = τ₂ / τ₃ := by
    have : |(1 : ℝ) - ((j₂ ((0 : FlatTorus 0), ⊥)).2 : ℝ)| = τ₂ / τ₃ := e₂
    rwa [abs_of_nonneg (by linarith)] at this
  rw [e₁'] at e₂'
  field_simp at e₂'
  linarith

/-- Gluing Riemannian bordisms glues the underlying cobordisms: an isometric map has injective
derivative. -/
theorem IsGluing.toCobordism {W₁ : RiemannianCobordism Y₀ Y₁} {W₂ : RiemannianCobordism Y₁ Y₂}
    {W : RiemannianCobordism Y₀ Y₂} (h : W₁.IsGluing W₂ W) :
    W₁.toCobordism.IsGluing W₂.toCobordism W.toCobordism := by
  obtain ⟨j₁, j₂, hs₁, he₁, hi₁, hs₂, he₂, hi₂, rest⟩ := h
  refine ⟨j₁, j₂, hs₁, he₁, fun x => ?_, hs₂, he₂, fun x => ?_, rest⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have h := hi₁ x v v
    rw [hv] at h
    simp only [map_zero] at h
    exact (W₁.metric.pos x v hne).ne h
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have h := hi₂ x v v
    rw [hv] at h
    simp only [map_zero] at h
    exact (W₂.metric.pos x v hne).ne h

/-- The empty manifold of dimension `n + 1`, a Riemannian bordism from the empty object to
itself. -/
def emptyBordism (n : ℕ) :
    RiemannianCobordism (RiemannianClosedManifold.empty n) (RiemannianClosedManifold.empty n) :=
  haveI : IsEmpty (RiemannianClosedManifold.empty n).toClosedOrientedManifold :=
    RiemannianClosedManifold.isEmpty_empty n
  { toCobordism := BordismConstruction.empty_empty _
    metric := Bundle.ContMDiffRiemannianMetric.toRiemannianMetric (zeroMetric fun x => x.elim)
    contMDiff_metric := Bundle.ContMDiffRiemannianMetric.contMDiff (zeroMetric fun x => x.elim)
    exists_collar := ⟨1, one_pos, fun p => isEmptyElim p.1, fun p => isEmptyElim p.1,
      fun y => isEmptyElim y, fun y => isEmptyElim y, .of_isEmpty _, fun p => isEmptyElim p.1,
      fun p => isEmptyElim p.1⟩ }

/-- The empty bordism has no point. -/
theorem isEmpty_emptyBordism (n : ℕ) : IsEmpty (emptyBordism n).W :=
  inferInstanceAs (IsEmpty PEmpty)

end

end RiemannianCobordism
