/-
The multiplicity of a product of triangle regions inside a region.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RotatedTranslateCount

/-!
# The multiplicity of a product of regions

The product of the inverse maps of disjoint triangle regions passes once, positively, a point
inside one of them.  So a triangle of the regions of small translates has the multiplicity one at
every point of a region off the three families, also when it is read from another side.

## Main results

* `FloerAnalysis.IsTriangleRegion.hasMultiplicity_product`: one passage.
* `FloerAnalysis.HS.IsTranslateRegion.norm_lt_one`: off the strands a point is inside.
* `FloerAnalysis.HS.isTriangleMultiplicity_rotatedRegion`: the value one in a region.
-/

noncomputable section

open Set Metric Function Filter Topology Complex HeegaardFloer HeegaardFloer.CurveFamily
open Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis

/-- **One passage.**  The product of the inverse maps of disjoint regions has the multiplicity
one at a point inside one of them. -/
theorem IsTriangleRegion.hasMultiplicity_product {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {K A B : Fin d → Set S} {Φ : Fin d → S → ℂ}
    {Ψ : Fin d → ℂ → S} (hR : ∀ k, IsTriangleRegion (K k) (A k) (B k) (Φ k) (Ψ k))
    (hdisj : Pairwise (onFun Disjoint K))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) {k : Fin d} {p : S} (hp : p ∈ K k)
    (hlt : ‖Φ k p‖ < 1) : HasMultiplicity SymmetricProductSpace.mk p u 1 := by
  classical
  set z₀ := Φ k p with hz₀
  have hzb : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hlt.le
  have hzo : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
  have hΨ : Ψ k z₀ = p := (hR k).left_inv p hp
  have honly : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → ∀ m, Ψ m z = p → m = k ∧ z = z₀ := by
    intro z hz m he
    obtain rfl : m = k := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (he ▸ (hR m).inv_mapsTo hz) hp
    exact ⟨rfl, by rw [hz₀, ← he, (hR m).right_inv z hz]⟩
  have hext : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → diskExtension u z = SymmetricProductSpace.mk fun m => Ψ m z :=
    fun {z} hz => by simp [diskExtension, hz, hu]
  -- the point is interior
  have hint : p ∈ interior (K k) := by
    rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (hR k).inv_mdifferentiable with ⟨a, ha⟩ | ho
    · exfalso
      obtain ⟨z, hz, hne⟩ : ∃ z ∈ ball (0 : ℂ) 1, z ≠ z₀ := by
        rcases eq_or_ne z₀ 0 with h | h
        · exact ⟨1 / 2, by simp; norm_num, by rw [h]; norm_num⟩
        · exact ⟨0, by simp, h.symm⟩
      exact hne (honly (ball_subset_closedBall hz) k ((ha _ hz).trans ((ha _ hzo).symm.trans hΨ))).2
    · exact interior_maximal
        (by rintro _ ⟨v, hv, rfl⟩; exact (hR k).inv_mapsTo (ball_subset_closedBall hv))
        (ho _ Subset.rfl isOpen_ball) ⟨z₀, hzo, hΨ⟩
  -- the derivative in the chart
  set c := chartAt ℂ p
  have hd : DifferentiableAt ℂ (fun w => c (Ψ k w)) z₀ :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p) (hΨ.symm ▸ mem_chart_source ℂ p)).comp z₀
        ((hR k).inv_mdifferentiable z₀ hzo))
  have hne : deriv (fun w => c (Ψ k w)) z₀ ≠ 0 := by
    intro h0
    have hg : DifferentiableAt ℂ (fun w => Φ k (c.symm w)) (c (Ψ k z₀)) := by
      rw [hΨ]
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Φ k) (c.symm (c p)) := by
        rw [c.left_inv (mem_chart_source ℂ p)]
        exact (hR k).mdifferentiable p hint
      exact mdifferentiableAt_iff_differentiableAt.1 (h1.comp (c p)
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) (c.map_source (mem_chart_source ℂ p))))
    have hid : (fun w => Φ k (c.symm (c (Ψ k w)))) =ᶠ[𝓝 z₀] id := by
      filter_upwards [isOpen_ball.mem_nhds hzo, ((hR k).inv_mdifferentiable z₀ hzo).continuousAt
        (c.open_source.mem_nhds (hΨ.symm ▸ mem_chart_source ℂ p))] with w hw hws
      rw [c.left_inv hws, (hR k).right_inv w (ball_subset_closedBall hw), id_eq]
    have h1 := (hg.hasDerivAt.comp (h := fun w => c (Ψ k w)) z₀ hd.hasDerivAt).congr_of_eventuallyEq
      hid.symm
    rw [h0, mul_zero] at h1
    exact zero_ne_one (h1.unique (hasDerivAt_id z₀))
  refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, m, hm⟩
      rw [hext hz] at hr
      obtain ⟨π', hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r _).1 hr
      exact (honly hz (π'.symm m)
        (by simpa using (congrFun hπ (π'.symm m)).trans (by simp [hm]))).2
    · rintro rfl
      exact ⟨_, (hext hzb).symm, k, hΨ⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨hlt, fun r hr => ?_, Ψ k,
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun w => c (Ψ k w)) z₀)).restrictScalars ℝ,
      hΨ, ((hR k).inv_mdifferentiable z₀ hzo).continuousAt, ?_, ?_, Or.inl rfl, ?_⟩
    · rw [hext hzb] at hr
      obtain ⟨π', hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r _).1 hr
      refine ⟨π' k, by simpa using (congrFun hπ k).symm.trans hΨ, fun m hm => ?_⟩
      have hm' : Ψ (π'.symm m) z₀ = p := by simpa [hm] using congrFun hπ (π'.symm m)
      rw [← (honly hzb _ hm').1, π'.apply_symm_apply]
    · filter_upwards [isOpen_ball.mem_nhds hzo] with w hw
      exact ⟨_, (hext (ball_subset_closedBall hw)).symm, k, rfl⟩
    · exact hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
      exact Complex.normSq_pos.2 hne

namespace HS

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- **Off the strands a point of a region is inside.** -/
theorem IsTranslateRegion.norm_lt_one {C : Set S} {α β γ : Circle → S} {K E : Set S}
    {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (h : IsTranslateRegion C α β γ K E Φ Ψ φ) {p : S} (hp : p ∈ K) (hα : p ∉ range α)
    (hβ : p ∉ range β) (hγ : p ∉ range γ) : ‖Φ p‖ < 1 := by
  obtain ⟨σa, σb, σc, _, _, _, ha, hc, hb, -⟩ := h.directions
  refine (mem_closedBall_zero_iff.1 (h.region.mapsTo hp)).lt_of_ne fun hn => ?_
  have hz : Ψ (exp ((Φ p).arg * I)) = p := by
    have := norm_mul_exp_arg_mul_I (Φ p)
    rw [hn, ofReal_one, one_mul] at this
    rw [this, h.region.left_inv p hp]
  have hπ := Real.pi_pos
  rcases le_or_gt (Φ p).arg (π / 2) with h1 | h1
  · rcases le_or_gt (-(π / 2)) (Φ p).arg with h2 | h2
    · exact hα ⟨_, (ha _ ⟨h2, h1⟩).trans hz⟩
    · refine hβ ⟨_, (hb ((Φ p).arg + 2 * π) ⟨by linarith [neg_pi_lt_arg (Φ p)],
        by linarith⟩).trans ?_⟩
      rw [show (((Φ p).arg + 2 * π : ℝ) : ℂ) * I = (Φ p).arg * I + 2 * π * I by push_cast; ring,
        Complex.exp_add, exp_two_pi_mul_I, mul_one, hz]
  · exact hγ ⟨_, (hc _ ⟨h1.le, arg_le_pi _⟩).trans hz⟩

variable [RiemannSurface S] [Nonempty S] {a b c : Fin d → Circle → S}

/-- **The value one in a region** of the triangle of the regions, read from another side. -/
theorem isTriangleMultiplicity_rotatedRegion {K E : Fin d → Set S} {Φ : Fin d → S → ℂ}
    {Ψ : Fin d → ℂ → S} {φ : Fin d → OpenPartialHomeomorph S ℂ}
    (hreg : ∀ k, IsTranslateRegion (circleSet c) (c k) (a k) (b k) (K k) (E k) (Φ k) (Ψ k) (φ k))
    (hdisj : Pairwise (onFun Disjoint K)) {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (h : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu : ∀ z : closedBall (0 : ℂ) 1, u z = SymmetricProductSpace.mk fun k => Ψ k (vertexShiftFun (vertexShiftFun z)))
    {k : Fin d} {p : S} (hp : p ∈ K k) (ha : p ∉ circleSet a) (hb : p ∉ circleSet b)
    (hc : p ∉ circleSet c) :
    IsTriangleMultiplicity p (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) x y v) 1 := by
  refine ⟨u, h, rfl, ?_⟩
  set v₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => SymmetricProductSpace.mk fun m => Ψ m z, (SymmetricProductSpace.mk).continuous.comp (continuous_pi fun m =>
      (hreg m).region.inv_continuousOn.comp_continuous continuous_subtype_val fun z => z.2)⟩
  have e : u = rotateTriangle (rotateTriangle v₁) := ContinuousMap.ext fun z => by
    rw [hu, rotateTriangle_apply, rotateTriangle_apply]
    simp [v₁, coe_vertexShift]
  rw [e]
  refine hasMultiplicity_rotateTriangle (hasMultiplicity_rotateTriangle
    (IsTriangleRegion.hasMultiplicity_product (fun m => (hreg m).region) hdisj (fun _ => rfl) hp
      ((hreg k).norm_lt_one hp ?_ ?_ ?_)))
  all_goals exact fun hm => by first
    | exact hc (mem_iUnion.2 ⟨k, hm⟩)
    | exact ha (mem_iUnion.2 ⟨k, hm⟩)
    | exact hb (mem_iUnion.2 ⟨k, hm⟩)

end HS

end FloerAnalysis

end
