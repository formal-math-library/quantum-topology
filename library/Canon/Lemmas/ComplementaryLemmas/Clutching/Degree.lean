import Canon.Lemmas.ComplementaryLemmas.Clutching.Loops
import Canon.Lemmas.ComplementaryLemmas.Clutching.Points
import Canon.Lemmas.Topology.CircleDegree

/-!
# The total curvature of a circle bundle over the two-sphere times points

A circle bundle over the product of the two-sphere with a finite set `M` of oriented points that is
glued along loops in the circle has as total curvature minus the sum of the degrees of the loops,
counted with the signs of the points.
-/

open Set MulOpposite CategoryTheory Simplicial AlgebraicTopology Manifold CircleLevel
  FurtherTheory.FirstChernClass
open scoped Real ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The turn along the boundary of the image of a chain. -/
theorem linearCombination_turn_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (g : Y → Circle) (d : singularChain X 2) :
    Finsupp.linearCombination ℤ (turn g) (singularChainBoundary Y 2 (singularChainPush 2 φ d)) =
      Finsupp.linearCombination ℤ (turn (g ∘ φ)) (singularChainBoundary X 2 d) := by
  rw [singularChainBoundary_singularChainPush]
  exact Finsupp.linearCombination_mapDomain ℤ _ _

variable {M : Type} [TopologicalSpace M]

/-- The copies of a sum of chains. -/
theorem copies_add {S : Type} [TopologicalSpace S] {n : ℕ} (c d : singularChain S n)
    (y : singularChain M 0) : copies (c + d) y = copies c y + copies d y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, map_add, map_add, hu, hv]
    abel
  | single σ k => rw [copies_single, copies_single, copies_single, map_add, smul_add]

/-- The copies of a chain carried by a set. -/
theorem copies_mem {S : Type} [TopologicalSpace S] {n : ℕ} {c : singularChain S n} {B : Set S}
    {B' : Set (S × M)} (h : ∀ x ∈ B, ∀ m, (x, m) ∈ B') (hc : c ∈ singularChainsIn S B n)
    (y : singularChain M 0) : copies c y ∈ singularChainsIn (S × M) B' n :=
  Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _
    (singularChainPush_mem_singularChainsIn n (slice S (pointOf σ)) (fun x hx => h x hx _) hc)

/-- The turn along the boundary of the copies of the lower face. -/
theorem linearCombination_turn_copies (f : C(M, basedLoops Circle)) (y : singularChain M 0) :
    Finsupp.linearCombination ℤ
      (turn fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M =>
        (f p.2).1 (direction (horizontal p.1.1)))
      (singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) 2
        (copies (Finsupp.single (face 0) 1) y)) =
      -(2 * π) * y.sum fun σ k => k * (Circle.degree (f (pointOf σ)).1 : ℝ) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, map_add, map_add, hu, hv, Finsupp.sum_add_index' (by simp)
      (fun σ a b => by push_cast; ring)]
    ring
  | single σ k =>
    obtain ⟨θ, hθ⟩ := Circle.exists_lift (f (pointOf σ)).1
    have h1 := linearCombination_turn_face θ.continuous hθ
    have h2 := Circle.lift_add_two_pi θ.continuous hθ (-(2 * π))
    rw [copies_single, map_smul, map_smul, linearCombination_turn_push, Finsupp.sum_single_index
      (by simp)]
    refine (congrArg (k • ·) h1).trans ?_
    rw [neg_add_cancel] at h2
    rw [h2, zsmul_eq_mul]
    ring

/-- **The total curvature is minus the sum of the degrees.** -/
theorem chainIntegral_eq_sum_degree {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Subsingleton F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [J.Boundaryless] [ChartedSpace G M] [IsManifold J ∞ M] [CompactSpace M] [T2Space M]
    {o : Orientation J M} {f : C(M, basedLoops Circle)} {EQ HQ : Type} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
    {Q : PrincipalBundle.{0} Circle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M)}
    [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth ((𝓡 2).prod J) (𝓡 1) IQ}
    {Θ : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra (𝓡 1) Circle} (h : IsGluedAlong f Q)
    (hΘ : Q.IsConnection (𝓡 1) IQ hQ Θ)
    {Ω : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) →
      TangentSpace ((𝓡 2).prod J) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ : pullback IQ ((𝓡 2).prod J) Q.proj Ω =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) IQ chernForm Θ)
    {z : SmoothSimplex ((𝓡 2).prod J) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) 2 →₀ ℤ}
    (hz : IsFundamentalCycle ((sphereOrientation 2).prod o) (toSingularChain 2 z))
    {y : singularChain M 0} (hy : IsFundamentalCycle o y) :
    chainIntegral ((𝓡 2).prod J) Ω z =
      -y.sum fun σ k => k * (Circle.degree (f (pointOf σ)).1 : ℝ) := by
  classical
  obtain ⟨s, t, hs, hqs, ht, hqt, hst⟩ := h
  set g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M → Circle :=
    fun p => (f p.2).1 (direction (horizontal p.1.1)) with hg
  have hx2 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M => p.1.1 2 := by
    fun_prop
  have hst' (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) (hp : p.1.1 2 = 0) :
      t p = op (g p) • s p := hst p _ (coe_direction_horizontal hp)
  obtain ⟨w, hw⟩ := (isFundamentalCycle_copies isFundamentalCycle_face hy).exists_boundary_eq_sub hz
  rw [add_comm (Finsupp.single (face 0) (1 : ℤ)), copies_add] at hw
  have key := chainIntegral_eq_turn hΘ hΩ (A := {p | horizontal p.1.1 = 0 → 0 < p.1.1 2})
    (A' := {p | p.1.1 2 ≤ 0}) (s := fun x => if 0 ≤ x.1.1 2 then s x else op (g x)⁻¹ • t x) ?_ ?_
    ht hqt (g := g) ?_ (chainBoundary_eq_zero hz.boundary_eq_zero) ?_ ?_ hw
  · rw [linearCombination_turn_copies, neg_mul, ← mul_neg] at key
    exact mul_left_cancel₀ (by positivity) key
  · refine ContinuousOn.if (fun x hx => ?_) (hs.mono fun x hx => ?_) ?_
    · have h : x.1.1 2 = 0 := (frontier_le_subset_eq continuous_const hx2 hx.2).symm
      rw [hst' x h, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
    · exact (isClosed_le continuous_const hx2).closure_eq ▸ hx.2
    · have hsub (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M)
          (hx : x ∈ {x | horizontal x.1.1 = 0 → 0 < x.1.1 2} ∩ closure {x | ¬(0 ≤ x.1.1 2)}) :
            x.1.1 2 ≤ 0 ∧ horizontal x.1.1 ≠ 0 := by
        have h : x.1.1 2 ≤ 0 := closure_minimal (fun y hy => (not_le.1 hy).le)
          (isClosed_le hx2 continuous_const) hx.2
        exact ⟨h, fun h0 => (hx.1 h0).not_ge h⟩
      refine ContinuousOn.smul (continuous_op.comp_continuousOn (ContinuousOn.inv ?_))
        (ht.mono fun x hx => (hsub x hx).1)
      exact ((continuous_subtype_val.comp (f.continuous.comp continuous_snd)).continuousOn).eval
        (continuousOn_direction.comp continuous_horizontal.continuousOn fun x hx => (hsub x hx).2)
  · intro x hx
    dsimp only
    split_ifs with h
    · exact hqs x h
    · rw [Q.proj_smul, hqt x (not_le.1 h).le]
  · intro x hx
    dsimp only
    split_ifs with h
    · exact hst' x (le_antisymm hx.2 h)
    · rw [smul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]
  · refine copies_mem (B := {x | horizontal x.1 = 0 → 0 < x.1 2}) (fun x hx m => hx)
      (Submodule.sum_mem _ fun j _ => ?_) y
    exact single_mem_singularChainsIn_of_forall_mem _ (face_succ_mem j) _
  · exact copies_mem (B := {x | x.1 2 ≤ 0}) (fun x hx m => hx)
      (single_mem_singularChainsIn_of_forall_mem _ face_zero_mem _) y

end ComplementaryLemmas.Clutching
