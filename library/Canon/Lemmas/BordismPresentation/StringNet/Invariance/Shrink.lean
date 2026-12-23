import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Isotopy

/-!
# Shrinking the inside of a disc towards a point

A move of the disc that is the shrinking towards a point on an inner square is linked with the
identity, when the point sees no puncture behind a vertex.

## Main results

* `BordismPresentation.StringNets.exists_linked_shrink`: the shrinking move.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold NNReal

universe w s v u

/-- The square with the margin `η` taken off. -/
abbrev innerSquare (η : ℝ) : Set ℂ :=
  Icc η (1 - η) ×ℂ Icc η (1 - η)

theorem innerSquare_subset {η : ℝ} (hη : 0 ≤ η) : innerSquare η ⊆ unitSquare := fun _ hx =>
  ⟨⟨hη.trans hx.1.1, hx.1.2.trans (by linarith)⟩, hη.trans hx.2.1, hx.2.2.trans (by linarith)⟩

theorem convex_innerSquare (η : ℝ) : Convex ℝ (innerSquare η) :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

/-- One step towards `q`, exact on an inner square. -/
theorem exists_shrinkStep (q : ℂ) {η c : ℝ} (hq : q ∈ innerSquare η) (hc : 0 < c)
    (hcη : c ≤ η / 4) (hη1 : η ≤ 1) :
    ∃ f g : ℂ → ℝ, IsTameFun (1 / 4) f ∧ IsTameFun (1 / 4) g ∧
      (∀ x, x ∉ openUnitSquare → f x = 0) ∧ (∀ x, x ∉ openUnitSquare → g x = 0) ∧
      (∀ x ∈ innerSquare η, disp f g x = x + c • (q - x)) ∧
      ∀ x ∈ innerSquare η, max |f x| |g x| ≤ c := by
  have hlin : ∀ (p : ℂ → ℝ), IsTameFun 1 p → IsTameFun (1 / 4) fun x => -c * p x := fun p hp =>
    hp.const_mul (by rw [abs_neg, abs_of_pos hc]; simp; linarith)
  have hT : IsTameFun (1 / 4) fun x => 1 / 4 * rimDist x :=
    isTameFun_rimDist.const_mul (by norm_num)
  refine ⟨fun x => clampTo (1 / 4 * rimDist x) (c * q.re + -c * x.re),
    fun x => clampTo (1 / 4 * rimDist x) (c * q.im + -c * x.im),
    ((hlin _ isTameFun_re).const_add _).clamp hT, ((hlin _ isTameFun_im).const_add _).clamp hT,
    fun x hx => by simp [rimDist_eq_zero_of_notMem hx, clampTo_zero_left],
    fun x hx => by simp [rimDist_eq_zero_of_notMem hx, clampTo_zero_left], fun x hx => ?_,
    fun x hx => ?_⟩ <;>
  · have hr := le_rimDist_of_mem ⟨hx.1, hx.2⟩
    have h1 : |c * q.re + -c * x.re| ≤ c := by
      rw [show c * q.re + -c * x.re = c * (q.re - x.re) by ring, abs_mul, abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le
        (abs_le.2 ⟨by linarith [hx.1.2, hq.1.1], by linarith [hx.1.1, hq.1.2]⟩)
    have h2 : |c * q.im + -c * x.im| ≤ c := by
      rw [show c * q.im + -c * x.im = c * (q.im - x.im) by ring, abs_mul, abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le
        (abs_le.2 ⟨by linarith [hx.2.2, hq.2.1], by linarith [hx.2.1, hq.2.2]⟩)
    have e1 := clampTo_of_abs_le (T := 1 / 4 * rimDist x) (h1.trans (by linarith))
    have e2 := clampTo_of_abs_le (T := 1 / 4 * rimDist x) (h2.trans (by linarith))
    first
      | exact max_le (by dsimp only; rw [e1]; exact h1) (by dsimp only; rw [e2]; exact h2)
      | (simp only [disp, e1, e2]; apply Complex.ext <;> simp <;> ring)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [T2Space S] {σ : SurfaceOrientation S} {M : Type w} {P : Set S} {h : ℂ → S}

/-- **Shrinking towards a point is linked with the identity**, by one move for finitely many
graphs. -/
theorem exists_linked_shrink (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    {s : ColouredGraph C σ Pᶜ → M} (hinv : IsMoveInvariant σ P h s) {ι : Type*} [Finite ι]
    (G : ι → ColouredGraph C σ Pᶜ) {η : ℝ} (hη : 0 < η) {q : ℂ} (hq : q ∈ innerSquare η)
    (hin : ∀ i v, ∀ x ∈ unitSquare, (G i).vertex v = h x → x ∈ innerSquare η)
    (hsee : ∀ i v, ∀ x ∈ unitSquare, (G i).vertex v = h x →
      ∀ p ∈ punctures h P, p ∉ segment ℝ x q) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc (0 : ℝ) c₀, ∀ n : ℕ, ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧
      (∀ i, Linked s h (G i) (Homeomorph.refl ℂ) F) ∧
      ∀ x ∈ innerSquare η, F x = q + (1 - c) ^ n • (x - q) := by
  have hη1 : η ≤ 1 := hq.1.1.trans (hq.1.2.trans (by linarith))
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > (0 : ℝ), ∀ i v, ∀ x ∈ unitSquare, (G i).vertex v = h x →
      ∀ p ∈ punctures h P, ∀ y ∈ segment ℝ x q, δ ≤ boxDist p y := by
    have hY : (unitSquare ∩ h ⁻¹' ⋃ i, range (G i).vertex).Finite :=
      ((finite_iUnion fun i => finite_range (G i).vertex).image (invFunOn h unitSquare)).subset
        fun x hx =>
        ⟨h x, hx.2, invFunOn_disc_eq hd hx.1⟩
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_of_finite (hY.prod (finite_punctures hd hP))
      (φ := fun y => Metric.infDist y.2 (segment ℝ y.1 q)) fun y ⟨⟨hx, hxv⟩, hp⟩ =>
        ((IsClosed.notMem_iff_infDist_pos (segment_eq_image_lineMap ℝ y.1 q ▸
          (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed))
              ⟨q, right_mem_segment ℝ _ _⟩).1
          (by
            obtain ⟨i, v, hv⟩ := mem_iUnion.1 hxv
            exact hsee i v y.1 hx hv y.2 hp)
    refine ⟨δ / 2, half_pos hδ, fun i v x hx hv p hp y hy => ?_⟩
    have h1 := (hsep (x, p) ⟨⟨hx, mem_iUnion.2 ⟨i, v, hv⟩⟩, hp⟩).trans
        (Metric.infDist_le_dist_of_mem hy)
    linarith [dist_le_two_mul_boxDist p y, dist_comm y p]
  refine ⟨min (η / 4) (δ / 2), lt_min (by positivity) (half_pos hδ), fun c hc n => ?_⟩
  have hcη : c ≤ η / 4 := hc.2.trans (min_le_left _ _)
  have hcδ : c ≤ δ / 2 := hc.2.trans (min_le_right _ _)
  have hpow : ∀ n : ℕ, (1 - c) ^ n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨pow_nonneg (by linarith) n, pow_le_one₀ (by linarith) (by linarith [hc.1])⟩
  have hseg : ∀ x ∈ innerSquare η, ∀ t ∈ Icc (0 : ℝ) 1, q + t • (x - q) ∈ segment ℝ x q :=
    fun x _ t ht => by
      rw [segment_symm, segment_eq_image']
      exact ⟨t, ht, rfl⟩
  obtain ⟨f, g, hf, hg, hf0, hg0, hfg, hbound⟩ := exists_shrinkStep q hq hc.1 hcη hη1
  obtain ⟨D, hD, hDd, -⟩ := exists_isPlaneAut_disp hf hg hf0 hg0
  induction n with
  | zero => exact ⟨Homeomorph.refl ℂ, IsPlaneAut.refl, fun i => Linked.refl s h (G i) _,
    fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨F, hF, hlink, hFe⟩ := ih
    have hmem : ∀ x ∈ innerSquare η, F x ∈ innerSquare η := fun x hx => by
      rw [hFe x hx]
      exact (convex_innerSquare η).segment_subset hx hq (hseg x hx _ (hpow n))
    refine ⟨F.trans D, hF.trans hD, fun i => (hlink i).trans hd hP hF
      (linked_of_displacement hd hP hinv (G i) hF hf hg hf0 hg0 (fun v y hy hv p hp => ?_) hDd),
      fun x hx => ?_⟩
    · by_cases hq' : (G i).vertex v ∈ h '' unitSquare
      · obtain ⟨x, hx, hxv⟩ := hq'
        have hxi := hin i v x hx hxv.symm
        rw [← hxv, discMap_apply hd _ hx] at hv
        obtain rfl := hd.injOn (hF.mapsTo_unitSquare hx) hy hv
        refine (hbound _ (hmem x hxi)).trans_lt ?_
        have := hsep i v x hx hxv.symm p hp _ (hseg x hxi _ (hpow n))
        rw [← hFe x hxi] at this
        linarith
      · rw [discMap_of_notMem hq'] at hv
        exact absurd ⟨y, hy, hv.symm⟩ hq'
    · rw [Homeomorph.trans_apply, hDd, hfg _ (hmem x hx), hFe x hx, pow_succ]
      module

end BordismPresentation.StringNets
