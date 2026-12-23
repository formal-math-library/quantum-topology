/-
The domain of a Whitney triangle: constant on the regions, with the jumps of the three edges.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.HS.PolygonJump
import Canon.Lemmas.FloerAnalysis.TRI.DomainLocallyConstant
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FloerAnalysis.MOV.DomainJump

/-!
# The domain of a triangle

The windings of a Whitney triangle about the divisors of the points off the three families of
curves form a function that is constant on the regions and jumps across each family, off the two
others, by the passages of the edge of that family between its two vertices.

## Main results

* `FloerAnalysis.HS.HasEdgeJumps`, `FloerAnalysis.HS.IsTriangleDomain`: the bookkeeping.
* `FloerAnalysis.HS.exists_isTriangleDomain`: every Whitney triangle has such a function.
* `FloerAnalysis.HS.exists_eventually_eq_of_hasJump_zero`: one value near a curve without jump.
* `FloerAnalysis.HS.eq_zero_of_hasJump_zero`: a function without jumps that vanishes somewhere is
  zero.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Across the family `c`, at the points off `C`, the function `f` jumps by the passages of an
edge from `x` to `x'`. -/
def HasEdgeJumps (f : S → ℤ) (c : Fin d → Circle → S) (C : Set S)
    (x x' : SymmetricProductSpace S d) : Prop :=
  ∃ s t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x ∧
    SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = x' ∧
    ∀ k θ, c k (Circle.exp θ) ∉ C → HasJump f (c k) θ (crossCount θ (s k) (t k))

/-- The function `f` is constant on the regions of the three families and jumps across them by
the passages of the edges of a triangle connecting `x`, `y` and `v`. -/
structure IsTriangleDomain (a b c : Fin d → Circle → S) (x y v : SymmetricProductSpace S d)
    (f : S → ℤ) : Prop where
  /-- It is constant on the regions. -/
  const : ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
    ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u, f u' = f u
  /-- The jumps across the first family are those of its edge, from `x` to `v`. -/
  lower : HasEdgeJumps f a (circleSet b ∪ circleSet c) x v
  /-- The jumps across the second family are those of its edge, from `y` to `x`. -/
  upper : HasEdgeJumps f b (circleSet a ∪ circleSet c) y x
  /-- The jumps across the third family are those of its edge, from `v` to `y`. -/
  third : HasEdgeJumps f c (circleSet a ∪ circleSet b) v y

variable [RiemannSurface S] [Nonempty S] {a b c : Fin d → Circle → S}
  {x y v : SymmetricProductSpace S d}

/-- Every Whitney triangle has its windings as a domain. -/
theorem exists_isTriangleDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) :
    ∃ f : S → ℤ, (∀ w, w ∉ circleSet a → w ∉ circleSet b → w ∉ circleSet c →
      HasWindingAt w u (f w)) ∧ IsTriangleDomain a b c x y v f := by
  classical
  obtain ⟨hvert, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle hu
  set C : ℕ → Fin d → Circle → S := Polygon.triangleFamilies a b c with hC
  have hfam : ∀ i < 3, IsCurveFamily (C i) := by
    intro i hi
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  choose V hV using fun i (hi : i < 3) =>
    exists_isBoundaryLift (hfam i hi) (t₀ := Polygon.triangleTimes i)
      (t₁ := Polygon.triangleTimes (i + 1)) fun t ht => hedge i hi t ht
  set v' : ℕ → Fin d → ℝ → ℝ := fun i => if h : i < 3 then V i h else fun _ _ => 0 with hv'
  have hlift : ∀ i < 3, IsBoundaryLift (C i) u (Polygon.triangleTimes i)
      (Polygon.triangleTimes (i + 1)) (v' i) := fun i hi => by
    simp only [hv', dif_pos hi]
    exact hV i hi
  -- the boundary avoids the divisors of the points off the curves
  have hoff : ∀ w, w ∉ circleSet a → w ∉ circleSet b → w ∉ circleSet c →
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
        ∀ k, P k ≠ w := by
    intro w hwa hwb hwc z hz P hP k hk
    obtain ⟨i, hi, s, hs, rfl⟩ :=
      exists_mem_arc Polygon.triangleTimes_three z (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨e, he⟩ := (mk_fibres _ _).1 (((hlift i hi).2 s hs).trans hP.symm)
    rw [← hk, show P k = _ from congrFun he k] at hwa hwb hwc
    match i, hi with
    | 0, _ => exact hwa (mem_iUnion.2 ⟨e k, mem_range_self _⟩)
    | 1, _ => exact hwc (mem_iUnion.2 ⟨e k, mem_range_self _⟩)
    | 2, _ => exact hwb (mem_iUnion.2 ⟨e k, mem_range_self _⟩)
  obtain ⟨f, hf⟩ : ∃ f : S → ℤ, ∀ w, w ∉ circleSet a → w ∉ circleSet b → w ∉ circleSet c →
      HasWindingAt w u (f w) := by
    refine ⟨fun w => if h : ∃ n, HasWindingAt w u n then h.choose else 0, fun w h₁ h₂ h₃ => ?_⟩
    have h := exists_hasWindingAt fun z hz => hoff w h₁ h₂ h₃ z (mem_sphere_zero_iff_norm.2 hz)
    simp only [dif_pos h]
    exact h.choose_spec
  have hf' : ∀ w, (∀ i < 3, ∀ k, w ∉ range (C i k)) → HasWindingAt w u (f w) := fun w hw =>
    hf w (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 0 (by omega) k hk)
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 2 (by omega) k hk)
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 1 (by omega) k hk)
  have hends : ∀ i < 3,
      SymmetricProductSpace.mk (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes i)))) =
          Polygon.triangleVertices x y v i ∧
        SymmetricProductSpace.mk
            (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes (i + 1))))) =
          Polygon.triangleVertices x y v (i + 1) := fun i hi =>
    ⟨((hlift i hi).2 _ (left_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans (hvert i hi.le),
      ((hlift i hi).2 _ (right_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans
        (hvert (i + 1) hi)⟩
  have hjump : ∀ i₀ < 3, ∀ k θ,
      (∀ i < 3, i ≠ i₀ → C i₀ k (Circle.exp θ) ∉ circleSet (C i)) →
      HasJump f (C i₀ k) θ (crossCount θ (v' i₀ k (Polygon.triangleTimes i₀))
        (v' i₀ k (Polygon.triangleTimes (i₀ + 1)))) := fun i₀ hi₀ k θ hp =>
    hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le Polygon.triangleTimes_three
      hfam hlift hf' hi₀ k θ fun i hi hne j hj => hp i hi hne (mem_iUnion.2 ⟨j, hj⟩)
  refine ⟨f, hf, ?_, ⟨_, _, (hends 0 (by omega)).1, (hends 0 (by omega)).2, fun k θ hp => ?_⟩,
    ⟨_, _, (hends 2 (by omega)).1, (hends 2 (by omega)).2, fun k θ hp => ?_⟩,
    ⟨_, _, (hends 1 (by omega)).1, (hends 1 (by omega)).2, fun k θ hp => ?_⟩⟩
  · intro w hw w' hw'
    have hmem : ∀ z ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) w,
        z ∉ circleSet a ∧ z ∉ circleSet b ∧ z ∉ circleSet c := fun z hz => by
      have hz' := connectedComponentIn_subset _ _ hz
      exact ⟨fun h => hz'.1.2 (Or.inl h), fun h => hz'.1.2 (Or.inr h), hz'.2⟩
    obtain ⟨h₁, h₂, h₃⟩ := hmem w (mem_connectedComponentIn hw)
    obtain ⟨h₁', h₂', h₃'⟩ := hmem w' hw'
    exact (hf w' h₁' h₂' h₃').unique (HasDiscWinding.of_isPreconnected
      SymmetricProductSpace.isQuotientMap_mk mk_fibres
      (MultiplicityUnique.continuousOn_diskExtension u) isPreconnected_connectedComponentIn
      (fun z hz => hoff z (hmem z hz).1 (hmem z hz).2.1 (hmem z hz).2.2)
      (mem_connectedComponentIn hw) hw' (hf w h₁ h₂ h₃))
  · refine hjump 0 (by omega) k θ fun i hi hne => ?_
    match i, hi, hne with
    | 0, _, h => exact absurd rfl h
    | 1, _, _ => exact fun h => hp (Or.inr h)
    | 2, _, _ => exact fun h => hp (Or.inl h)
  · refine hjump 2 (by omega) k θ fun i hi hne => ?_
    match i, hi, hne with
    | 0, _, _ => exact fun h => hp (Or.inl h)
    | 1, _, _ => exact fun h => hp (Or.inr h)
    | 2, _, h => exact absurd rfl h
  · refine hjump 1 (by omega) k θ fun i hi hne => ?_
    match i, hi, hne with
    | 0, _, _ => exact fun h => hp (Or.inl h)
    | 1, _, h => exact absurd rfl h
    | 2, _, _ => exact fun h => hp (Or.inr h)

omit [Nonempty S] in
/-- At a point of the family `c` off the other curves `C'` across which a function constant on the
regions does not jump, it has one value at the nearby points off all curves, and there are such
points. -/
theorem exists_eventually_eq_of_hasJump_zero {C C' : Set S} (hC : IsClosed C) {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u) (hc : IsCurveFamily c)
    (hC' : IsClosed C') (hcC : circleSet c ⊆ C) (hCC' : C ⊆ circleSet c ∪ C') {k : Fin d} {θ : ℝ}
    (hp : c k (Circle.exp θ) ∉ C') (hjump : HasJump g (c k) θ 0) :
    c k (Circle.exp θ) ∈ closure Cᶜ ∧
      ∃ l, ∀ᶠ y in 𝓝 (c k (Circle.exp θ)), y ∉ C → g y = l := by
  obtain ⟨r, Ψ, hr, -, hΨ, hΨW, hΨc, hax⟩ := exists_straightening_arc (n := 1) one_ne_zero hc
    hc.contMDiff k θ (hC'.isOpen_compl.mem_nhds hp)
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm z ∈ C ↔ z.im = 0 := by
    intro z hz
    have hzt : z ∈ Ψ.target := hΨ.target_eq ▸ hz
    have h := hax _ (Ψ.map_target hzt)
    rw [Ψ.right_inv hzt] at h
    exact ⟨fun hzC => h.1 ((hCC' hzC).resolve_right (hΨW (Ψ.map_target hzt))),
      fun h0 => hcC (h.2 h0)⟩
  have hhalf : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ z ∈ ball (0 : ℂ) 1, 0 < e * z.im →
      g (Ψ.symm z) = g (Ψ.symm ((e / 2 : ℝ) * Complex.I)) := by
    intro e he z hz hpos
    set H := ball (0 : ℂ) 1 ∩ {w | 0 < e * w.im}
    have hH : IsPreconnected H := ((convex_ball 0 1).inter
      (convex_halfSpace_gt (e • Complex.imLm).isLinear 0)).isPreconnected
    have hsub : Ψ.symm '' H ⊆ Cᶜ := by
      rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩ h
      rw [mem_ofPred_eq, (hmem w hw).1 h, mul_zero] at hw0
      exact lt_irrefl _ hw0
    have hm : ((e / 2 : ℝ) : ℂ) * Complex.I ∈ H := by
      refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩ <;> rcases he with rfl | rfl <;> simp <;> norm_num
    exact hg _ (hsub (mem_image_of_mem _ hm)) _
      ((hH.image _ (Ψ.continuousOn_symm.mono fun w hw => hΨ.target_eq ▸ hw.1))
        |>.subset_connectedComponentIn (mem_image_of_mem _ hm) hsub
          (mem_image_of_mem _ ⟨hz, hpos⟩))
  have hsame : g (Ψ.symm ((1 / 2 : ℝ) * Complex.I)) =
      g (Ψ.symm ((-1 / 2 : ℝ) * Complex.I)) := by
    have h := sub_eq_of_vertical hC hg (hc.injective k) (hc.contMDiff k) (hc.velocity_ne_zero k)
      one_ne_zero hΨ hr hΨc (x := 0) (τ := 1 / 2) (by norm_num) (by norm_num)
      (show HasJump g (c k) (θ + r * 0) 0 by simpa using hjump) ?_ ?_
    · rw [← sub_eq_zero, ← h]
      norm_num
    · rw [hΨc 0 (by norm_num), mul_zero, add_zero]
      obtain ⟨V, hV, hxV, hVc⟩ := exists_isOpen_arc hc k θ (A := univ) univ_mem
      filter_upwards [hV.mem_nhds hxV, hC'.isOpen_compl.mem_nhds hp] with z hzV hzW hz
      obtain ⟨k', u, rfl⟩ := mem_iUnion.1 ((hCC' hz).resolve_right hzW)
      exact ⟨u, by rw [(hVc k' u hzV).1]⟩
    · intro t ht ht0 hmemC
      have hb : ((0 : ℝ) : ℂ) + t * Complex.I ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by
        simpa using (abs_le.2 ht).trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
      exact ht0 (by simpa using (hmem _ hb).1 hmemC)
  have hp0 : Ψ (c k (Circle.exp θ)) = 0 := hΨ.map_self
  refine ⟨?_, g (Ψ.symm ((1 / 2 : ℝ) * Complex.I)), ?_⟩
  · have hcl : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1 ∩ {z | z.im ≠ 0}) := by
      refine isOpen_ball.inter_closure ⟨mem_ball_self one_pos, ?_⟩
      refine mem_closure_of_tendsto (f := fun t : ℝ => (t : ℂ) * Complex.I) (b := 𝓝[>] 0) ?_ ?_
      · refine (Continuous.tendsto' ?_ 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        fun_prop
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp [ne_of_gt (show (0 : ℝ) < t from ht)]
    have hcont : ContinuousWithinAt Ψ.symm (ball (0 : ℂ) 1 ∩ {z | z.im ≠ 0}) 0 :=
      (Ψ.continuousAt_symm (by simp [hΨ.target_eq])).continuousWithinAt
    refine closure_mono ?_ ((show Ψ.symm 0 = c k (Circle.exp θ) by
      rw [← hp0, Ψ.left_inv hΨ.mem_source]) ▸ hcont.mem_closure_image hcl)
    rintro _ ⟨z, ⟨hz, him⟩, rfl⟩ h
    exact him ((hmem z hz).1 h)
  · filter_upwards [Ψ.open_source.mem_nhds hΨ.mem_source] with y hy hyC
    have hz : Ψ y ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hy
    have him : (Ψ y).im ≠ 0 := fun h => by
      have := (hmem _ hz).2 h
      rw [Ψ.left_inv hy] at this
      exact hyC this
    rw [← Ψ.left_inv hy]
    rcases lt_or_gt_of_ne him with h | h
    · rw [hhalf (-1) (Or.inr rfl) _ hz (by linarith), hsame]
    · exact hhalf 1 (Or.inl rfl) _ hz (by linarith)

omit [Nonempty S] in
/-- On a connected surface let `g` be constant on the regions of finitely many families of curves,
any two of which meet in points of the finite set `Z`.  If it jumps nowhere off `Z` and vanishes
at one point off the curves, it vanishes at all of them. -/
theorem eq_zero_of_hasJump_zero [PreconnectedSpace S] {ι : Type*} [Finite ι]
    {C : ι → Fin d → Circle → S} (hC : ∀ i, IsCurveFamily (C i)) {Z : Set S} (hZ : Z.Finite)
    (hCZ : ∀ i i', i ≠ i' → circleSet (C i) ∩ circleSet (C i') ⊆ Z) {g : S → ℤ}
    (hg : ∀ u ∈ (⋃ i, circleSet (C i))ᶜ,
      ∀ u' ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ u, g u' = g u)
    (hjump : ∀ i k θ, C i k (Circle.exp θ) ∉ Z → HasJump g (C i k) θ 0) {y₀ : S}
    (hy₀ : y₀ ∉ ⋃ i, circleSet (C i)) (hy₀Z : y₀ ∉ Z) (h₀ : g y₀ = 0) :
    ∀ y ∉ (⋃ i, circleSet (C i)) ∪ Z, g y = 0 := by
  set U := ⋃ i, circleSet (C i) with hU
  have hclosed : ∀ i, IsClosed (circleSet (C i)) := fun i =>
    isClosed_iUnion_of_finite fun k => (isCompact_range ((hC i).continuous k)).isClosed
  have hUc : IsClosed U := isClosed_iUnion_of_finite hclosed
  have hK : IsPreconnected (univ \ Z) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; norm_num)
      isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint' x) hZ
  -- near every point outside `Z` one value, and points off the curves
  have key : ∀ x ∈ univ \ Z, x ∈ closure Uᶜ ∧ ∃ V ∈ 𝓝 x, ∃ l, ∀ y ∈ V ∩ Uᶜ, g y = l := by
    intro x hx
    by_cases hxU : x ∈ U
    swap
    · exact ⟨subset_closure hxU, _, eventually_eq_of_components hUc hg hxU, g x,
        fun y hy => hy.1⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hxi
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have hW : IsClosed (Z ∪ ⋃ (i' : ι) (_ : i' ≠ i), circleSet (C i')) :=
      hZ.isClosed.union (isClosed_iUnion_of_finite fun i' =>
        isClosed_iUnion_of_finite fun _ => hclosed i')
    have hxW : C i k (Circle.exp θ) ∉ Z ∪ ⋃ (i' : ι) (_ : i' ≠ i), circleSet (C i') := by
      rintro (h | h)
      · exact hx.2 h
      · obtain ⟨i', hne, h'⟩ := mem_iUnion₂.1 h
        exact hx.2 (hCZ i i' hne.symm ⟨hxi, h'⟩)
    have hUW : U ⊆ circleSet (C i) ∪ (Z ∪ ⋃ (i' : ι) (_ : i' ≠ i), circleSet (C i')) := by
      intro z hz
      obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
      by_cases hne : i' = i
      · exact Or.inl (hne ▸ hi')
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i', hne, hi'⟩))
    obtain ⟨hcl, l, hl⟩ := exists_eventually_eq_of_hasJump_zero hUc hg (hC i) hW
      (subset_iUnion (fun i => circleSet (C i)) i) hUW hxW (hjump i k θ hx.2)
    exact ⟨hcl, _, hl, l, fun y hy => hy.1 hy.2⟩
  intro y hy
  rw [← h₀]
  exact eq_of_forall_exists_nhds_eq hK (fun x hx => (key x hx).1) (fun x hx => (key x hx).2)
    ⟨⟨mem_univ _, fun h => hy (Or.inr h)⟩, fun h => hy (Or.inl h)⟩ ⟨⟨mem_univ _, hy₀Z⟩, hy₀⟩

end FloerAnalysis.HS
