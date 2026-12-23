/-
The decorated balls dual to the two sides of a Pachner move.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Decorated
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.CutOut
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.SphereCollar
import Canon.Lemmas.DefectTQFT.SmoothBord.Category
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.SphereRadialMap

/-!
# The decorated balls of a Pachner move

Let `m + 3` points of `ℝ^(m + 1)` be in general position. The duals of their two triangulations, the
two sides of a Pachner move, are decorated balls with the same boundary sphere.

## Main definitions

* `DefectTQFT.dualSphere`: the decorated sphere.
* `DefectTQFT.dualBall`: the decorated balls, as bordisms from the empty manifold to the sphere.
* `DefectTQFT.DualLabels.IsInvariant`: a functor takes one value on the two balls of each move.
-/

open Set Filter Topology Metric SignedModel MaximalAtlas OrientedStratified CategoryTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

universe u v w

namespace DefectTQFT

/-- Polar coordinates with a function `g` of the logarithm of the distance. -/
theorem isOpenEmbedding_exp_comp_smul {n : ℕ} {g : ℝ → ℝ} (hg : IsOpenEmbedding g) :
    IsOpenEmbedding fun q : UnitSphere n × ℝ => Real.exp (g q.2) • (q.1 : Euc (n + 1)) :=
  isOpen_ne.isOpenEmbedding_subtypeVal.comp
    (Manifold.SphereRadial.polarHomeomorph.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hg))

theorem isOpenEmbedding_shrink {δ : ℝ} (hδ : 0 < δ) : IsOpenEmbedding (SmoothReparam.shrink δ) :=
  .of_continuous_injective_isOpenMap (SmoothReparam.contDiff_shrink δ).continuous
    (SmoothReparam.strictMono_shrink hδ).injective (isOpenMap_of_hasStrictDerivAt (fun t =>
      (SmoothReparam.contDiff_shrink δ).contDiffAt.hasStrictDerivAt (by simp)) fun t =>
        (SmoothReparam.deriv_shrink_pos hδ t).ne')

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} (hA : A.HasDualModels F)
  {p : Fin (m + 3) → Euc (m + 1)}
  (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (m + 3) // w ≠ v} => p w)

/-- The unit sphere with the strata of the largest ones among the functions `⟪p v, x⟫`, decorated
by `A`. -/
def dualSphere : DecoratedClosed F :=
  .ofLargest hA (roundSphere m) (sphereFunctions p) (isTransverseAt_roundSphere hp)

/-- The collar of the unit sphere in the ball. -/
def ballCollar (q : UnitSphere m × (Ici 0 : Set ℝ)) : closedBall (0 : Euc (m + 1)) 1 :=
  ⟨Real.exp (-SmoothReparam.shrink (1 / 3) q.2) • (q.1 : Euc (m + 1)), by
    have h0 : 0 ≤ SmoothReparam.shrink (1 / 3) (q.2 : ℝ) :=
      SmoothReparam.shrink_nonneg (by norm_num) q.2.2
    simpa [norm_smul] using h0⟩

theorem norm_ballCollar (q : UnitSphere m × (Ici 0 : Set ℝ)) :
    ‖(ballCollar q : Euc (m + 1))‖ = Real.exp (-SmoothReparam.shrink (1 / 3) q.2) := by
  simp [ballCollar, norm_smul]

theorem isOpenEmbedding_ballCollar : IsOpenEmbedding (ballCollar (m := m)) :=
  isOpenEmbedding_half (isOpenEmbedding_exp_comp_smul ((Homeomorph.neg ℝ).isOpenEmbedding.comp
    (isOpenEmbedding_shrink (δ := 1 / 3) (by norm_num)))) fun q => by
      have h1 := (SmoothReparam.strictMono_shrink (δ := 1 / 3) (by norm_num)).le_iff_le
        (a := 0) (b := q.2)
      rw [SmoothReparam.shrink_zero (by norm_num)] at h1
      simp [norm_smul, h1, -one_div]

/-- The collar without its end lies in the open ball. -/
theorem ballCollar_mem_ball_iff (q : UnitSphere m × (Ici 0 : Set ℝ)) :
    (ballCollar q : Euc (m + 1)) ∈ ball (0 : Euc (m + 1)) 1 ↔ 0 < (q.2 : ℝ) := by
  have h1 := (SmoothReparam.strictMono_shrink (δ := 1 / 3) (by norm_num)).lt_iff_lt
    (a := 0) (b := (q.2 : ℝ))
  rw [SmoothReparam.shrink_zero (by norm_num)] at h1
  rw [mem_ball_zero_iff, norm_ballCollar, Real.exp_lt_one_iff, neg_lt_zero, h1]

theorem exists_ballCollar_eq {x : closedBall (0 : Euc (m + 1)) 1}
    (hx : (x : Euc (m + 1)) ∉ ball (0 : Euc (m + 1)) 1) :
    ∃ y : UnitSphere m, ballCollar (y, halfLineZero) = x := by
  have h1 : ‖(x : Euc (m + 1))‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 x.2)
    (not_lt.1 fun h => hx (mem_ball_zero_iff.2 h))
  refine ⟨⟨x, mem_sphere_zero_iff_norm.2 h1⟩, Subtype.ext ?_⟩
  simp [ballCollar, halfLineZero, SmoothReparam.shrink_zero (δ := 1 / 3) (by norm_num), -one_div]

theorem lt_norm_ballCollar (q : UnitSphere m × (Ici 0 : Set ℝ)) :
    2 / 3 < ‖(ballCollar q : Euc (m + 1))‖ := by
  rw [norm_ballCollar]
  have h1 := SmoothReparam.shrink_lt (δ := 1 / 3) (by norm_num) (q.2 : ℝ)
  have h2 := Real.add_one_le_exp (-SmoothReparam.shrink (1 / 3) (q.2 : ℝ))
  linarith

variable {h : Fin (m + 3) → ℝ}
  (hE : ∀ x, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (m + 1)))
    (raisedFunctions p h) x)

/-- The smooth structure of the open unit ball. -/
def ballAtlas (m : ℕ) : MaximalAtlas (smoothGroupoid (fullSpace (m + 1)))
    (ball (0 : Euc (m + 1)) 1) :=
  (ofOrientation (Manifold.Orientation.euclidean (m + 1))).comap Subtype.val
    isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph

include hE in
theorem isTransverseAt_ballAtlas (x : ball (0 : Euc (m + 1)) 1) :
    IsTransverseAt (ballAtlas m) (raisedFunctions p h ∘ Subtype.val) x :=
  (hE x).comp (isIsoAt_comap _ _ _ x)

theorem isOpenEmbedding_inclusion_ball : IsOpenEmbedding
    (inclusion (ball_subset_closedBall (x := (0 : Euc (m + 1))) (ε := 1))) :=
  ⟨.inclusion _, by
    rw [range_inclusion]
    exact isOpen_ball.preimage continuous_subtype_val⟩

theorem isCollared_closedBall : IsCollared (M := (DecoratedClosed.empty F).toClosed)
    (N := (dualSphere hA hp).toClosed)
    (.ofLargest ((-1) ^ m) (ballAtlas m) (raisedFunctions p h ∘ Subtype.val)
      (isTransverseAt_ballAtlas hE))
    (inclusion ball_subset_closedBall) (fun q => q.1.elim) ballCollar where
  isOpenEmbedding := isOpenEmbedding_inclusion_ball
  isOpenEmbedding_in := .of_isEmpty _
  isOpenEmbedding_out := isOpenEmbedding_ballCollar
  disjoint_range := disjoint_left.2 fun _ ⟨q, _⟩ => q.1.elim
  compl_range := by
    ext x
    rw [range_inclusion]
    constructor
    · exact fun hx => .inr (exists_ballCollar_eq hx)
    · rintro (⟨y, -⟩ | ⟨y, rfl⟩)
      · exact y.elim
      · exact fun h => lt_irrefl (0 : ℝ) ((ballCollar_mem_ball_iff _).1 h)
  exists_in p := p.1.elim
  exists_out q hq := by
    have h1 := isOrientedIsoAt_innerCollar (s := (-1) ^ m) (isTransverseAt_roundSphere hp) hE hq
      (.of_forall fun _ => (SmoothReparam.contDiff_shrink (1 / 3)).neg.contDiffAt)
      (deriv.fun_neg.trans_lt (neg_lt_zero.2 (SmoothReparam.deriv_shrink_pos (by norm_num) _)))
      ((lt_norm_ballCollar q).trans_eq (norm_ballCollar q))
    have h2 := (isOrientedIsoAt_ofLargest_comp (s := (-1) ^ m) (isTransverseAt_ballAtlas hE) hE
      (isIsoAt_comap _ _ _ ⟨ballCollar q, (ballCollar_mem_ball_iff q).2 hq⟩)).toHalf
    obtain ⟨φ, hφ, hφq⟩ := h1.exists_lift h2 rfl
    exact ⟨φ, hφ, hφq.mono fun r hr => Subtype.ext hr⟩

include hp in
theorem isFrontierFinite_ball :
    (Stratification.ofLargest ((-1) ^ m) (ballAtlas m) (raisedFunctions p h ∘ Subtype.val)
      (isTransverseAt_ballAtlas hE)).IsFrontierFinite univ := by
  refine isFrontierFinite_ofLargest_of_isOpenEmbedding isOpenEmbedding_inclusion_ball
    (fun w hw => ?_) _
  rw [range_inclusion] at hw
  obtain ⟨y, rfl⟩ := exists_ballCollar_eq hw
  refine exists_mem_nhds_of_collar (isTransverseAt_roundSphere hp y) isOpenEmbedding_ballCollar
    (.inclusion _) (fun q => ?_) Function.injective_id one_pos fun x q hx _ => ?_
  · rw [range_inclusion]
    exact ballCollar_mem_ball_iff q
  · have h1 : (x : Euc (m + 1)) = ballCollar q := congrArg Subtype.val hx
    have h2 (v) : raisedFunctions p h x v =
        Real.exp (-SmoothReparam.shrink (1 / 3) q.2) * sphereFunctions p q.1 v := by
      rw [raisedFunctions, h1, (ballBump (m + 1)).zero_of_le_dist (by
        rw [dist_zero_right]
        exact (lt_norm_ballCollar q).le), zero_mul, add_zero]
      exact inner_smul_right _ _ _
    ext v
    simp only [mem_largest, Function.comp_apply, h2, mul_le_mul_iff_right₀ (Real.exp_pos _), id]

/-- The unit ball with the strata of the largest ones among the functions `⟪p v, x⟫`, raised by
`h v` near the centre, decorated by `A`. -/
def dualBall : DecoratedBord (.empty F) (dualSphere hA hp) :=
  .ofLargest hA (fun x => x.elim) (fun _ => rfl) _ (isCollared_closedBall hA hp hE)
    (isFrontierFinite_ball hp hE)

/-- **Invariance under Pachner moves**: let `m + 3` points of `ℝ^(m + 1)` be in general position,
with the affine relation `c`. The functor takes one value on the decorated balls that are dual to
their two triangulations. -/
def DualLabels.IsInvariant {C : Type v} [Category.{w} C] (Z : DecoratedClosed F ⥤ C) : Prop :=
  ∀ (p : Fin (m + 3) → Euc (m + 1)) (c : Fin (m + 3) → ℝ)
    (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (m + 3) // w ≠ v} => p w), c ≠ 0 →
    ∑ v, c v = 0 → ∑ v, c v • p v = 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ hE hE',
      Z.map (dualBall hA hp (h := s • c) hE).toHom = Z.map (dualBall hA hp (h := -s • c) hE').toHom

end DefectTQFT

end
