/-
A model of the unit ball, and the ribbon graph of the unit ball in it.
-/
import Canon.Lemmas.CGP.UnitBall.Ball

/-!
# Models of the unit ball

* `CGP.UnitBall.Model`: a model of the unit ball: a bordism `W` from the empty surface to the
  sphere, with a map `ι` of `W` onto the closed unit ball of space, which is radial on the collar,
  and its inverse `σ`, smooth and orientation-preserving in the open ball.
* `CGP.UnitBall.Model.ι_σ`: the map `ι` undoes `σ` on the closed ball.
* `CGP.UnitBall.Model.ι_outEnd`: the map `ι` sends the outgoing end to the unit sphere, by the
  identity.
* `CGP.UnitBall.Model.isOpen_openBall`: the open unit ball of space is open.
* `CGP.UnitBall.Model.convex_closedBall`: the closed unit ball of space is convex.
* `CGP.UnitBall.Model.connectedSpace`: the manifold of a model of the ball is connected.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP.UnitBall

variable {r : ℕ} [NeZero r]

/-- A model of the unit ball: a bordism `W` from the empty surface to the sphere, with a map `ι`
of `W` onto the closed unit ball of space, which is radial on the collar, and its inverse `σ`,
smooth and orientation-preserving in the open ball. -/
structure Model where
  /-- The bordism. -/
  W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)
  /-- The map onto the closed unit ball. -/
  ι : W.carrier → ℝ × ℝ × ℝ
  /-- The inverse of `ι`. -/
  σ : ℝ × ℝ × ℝ → W.carrier
  /-- The map `ι` is smooth and injective, its image is the closed unit ball, and it carries
  the orientation of `W` to the standard orientation of space. -/
  isSpaceModel : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧
    range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} ∧
    W.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι
  /-- The collar is radial: the point at depth `u` under the point `x` of the sphere. -/
  ι_outCollar : ∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 8 →
    ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      ι (W.outCollar (u, x)) = ((1 - u.1 0) * x.1 0, (1 - u.1 0) * x.1 1, (1 - u.1 0) * x.1 2)
  σ_ι : ∀ w, σ (ι w) = w
  contMDiffOn_σ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ
    {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1}
  preservesAt_σ : ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 →
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation σ p

/-- There is a model of the unit ball. -/
theorem nonempty_model : Nonempty Model := by
  obtain ⟨W, ι, σ, h1, h2, h3, h4, h5⟩ := exists_ballBordism
  exact ⟨⟨W, ι, σ, h1, h2, h3, h4, h5⟩⟩

namespace Model

variable (B : Model)

/-! ### The embedding of the tube -/

/-- The map `ι` undoes `σ` on the closed ball. -/
theorem ι_σ {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) : B.ι (B.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hp' : p ∈ range B.ι := by
    rw [hrange]
    exact hp
  obtain ⟨w, rfl⟩ := hp'
  rw [B.σ_ι]

/-- The map `ι` sends the outgoing end to the unit sphere, by the identity. -/
theorem ι_outEnd (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.ι (B.W.outEnd x) = (x.1 0, x.1 1, x.1 2) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h := B.ι_outCollar (Manifold.halfLineMk 0) (by rw [h0]; norm_num) x
  change B.ι (B.W.outCollar (Manifold.halfLineMk 0, x)) = _
  rw [h, h0]
  simp

/-- The open unit ball of space is open. -/
theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The closed unit ball of space is convex. -/
theorem convex_closedBall :
    Convex ℝ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have hx' : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 ≤ 1 := hx
  have hy' : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ 1 := hy
  obtain rfl : b = 1 - a := eq_sub_iff_add_eq'.2 hab
  change (a • x + (1 - a) • y).1 ^ 2 + (a • x + (1 - a) • y).2.1 ^ 2 +
    (a • x + (1 - a) • y).2.2 ^ 2 ≤ 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.1 - y.2.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.2 - y.2.2)),
    mul_nonneg ha (sub_nonneg.2 hx'), mul_nonneg hb (sub_nonneg.2 hy')]

/-- The manifold of a model of the ball is connected. -/
theorem connectedSpace : ConnectedSpace B.W.carrier := by
  obtain ⟨hsmooth, hinj, hrange, -⟩ := B.isSpaceModel
  have hemb : Topology.IsClosedEmbedding B.ι := hsmooth.continuous.isClosedEmbedding hinj
  have hpre : IsPreconnected (univ : Set B.W.carrier) := by
    rw [← hemb.isInducing.isPreconnected_image, image_univ, hrange]
    exact convex_closedBall.isPreconnected
  exact { isPreconnected_univ := hpre, toNonempty := ⟨B.σ 0⟩ }

end Model

end CGP.UnitBall
