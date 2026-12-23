import Canon.Lemmas.CassonGordon.SliceExterior.TubePhase
import Canon.Lemmas.CassonGordon.ZeroSurgery.BranchSet
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology
import Canon.Lemmas.Topology.CircleMaps

/-!
# The blown-up tube of the lift over the sphere

Let `g` cut out the knot in the sphere and `ξ` be an `n`-th root of its composite with a cyclic
branched cover that tells the sheets apart.  Then `(p, ξ)` is onto the roots off the knot, and a
blown-up tube of the lift is embedded, by the projection and the direction of `ξ`, in the product
of the sphere and the circle, covering all the directions of roots near the knot.

## Main results

* `CassonGordon.exists_root_preimage`: surjectivity.
* `CassonGordon.exists_blowUp`: the embedding of the blown-up tube.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric Complex
open AlgebraicTopology SingularHomology
open Knot.IsZeroSurgeryOfLift

noncomputable section

namespace CassonGordon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞} {n : ℕ}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} {ξ : C(M, ℂ)}

/-- **The roots off the knot are all met.** -/
theorem exists_root_preimage (hn : n ≠ 0) (hc : Knot.IsSmoothCyclicBranchedCover n K o p)
    (hξ : ∀ x, ξ x ^ n = g (p x)) (hinj : Function.Injective fun x => (p x, ξ x))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∉ K.carrier) {w : ℂ}
    (hw : w ^ n = g y) : ∃ x, p x = y ∧ ξ x = w := by
  have := hc.1.compactSpace
  have hp := hc.1.continuous
  -- a point over `y`
  obtain ⟨x₀, hx₀⟩ : y ∈ range p := by
    have : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
    have hcl : IsClopen {z : ↥K.carrierᶜ | (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        range p} := by
      refine ⟨(isCompact_range hp).isClosed.preimage continuous_subtype_val, ?_⟩
      rw [isOpen_iff_mem_nhds]
      rintro ⟨z, hz⟩ ⟨x, hx⟩
      subst hx
      refine continuous_subtype_val.continuousAt.preimage_mem_nhds ?_
      rw [← hc.1.isCoveringMapOn.isLocalHomeomorphOn.map_nhds_eq hz]
      exact range_mem_map
    obtain ⟨x₁, hx₁⟩ := hc.1.isConnected_preimage_compl.nonempty
    have h := hcl.eq_univ ⟨⟨p x₁, hx₁⟩, x₁, rfl⟩
    exact (eq_univ_iff_forall.1 h ⟨y, hy⟩ :)
  subst hx₀
  -- the fibre takes all the roots
  have hF := hc.ncard_fiber (x := x₀) hy
  classical
  have hR : {w : ℂ | w ^ n = g (p x₀)} = ↑(Polynomial.nthRoots n (g (p x₀))).toFinset := by
    ext a
    simp [Polynomial.mem_nthRoots hn.bot_lt]
  have hsub : ξ '' (p ⁻¹' {p x₀}) ⊆ {w : ℂ | w ^ n = g (p x₀)} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hξ x).trans (congrArg g hx)
  have hinjF : InjOn ξ (p ⁻¹' {p x₀}) := fun a ha b hb h =>
    hinj (Prod.ext ((show p a = p x₀ from ha).trans (show p b = p x₀ from hb).symm) h)
  have heq : ξ '' (p ⁻¹' {p x₀}) = {w : ℂ | w ^ n = g (p x₀)} := by
    refine eq_of_subset_of_ncard_le hsub ?_ (by rw [hR]; exact Finset.finite_toSet _)
    rw [hinjF.ncard_image, hF, hR, ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n _)
  obtain ⟨x, hx, hxw⟩ := heq.symm.subset (show w ∈ {w : ℂ | w ^ n = g (p x₀)} from hw)
  exact ⟨x, hx, hxw⟩

/-- A self-map of the circle that kills first homology has degree zero. -/
theorem degree_eq_zero_of_map_circleGenerator_eq_zero {γ : C(Circle, Circle)}
    (h : integralH1.map γ integralH1.circleGenerator = 0) : Circle.degree γ = 0 := by
  have h1 := congrArg (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)) h
  rw [integralH1.map_circleGenerator, map_zero] at h1
  have h2 := (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) (γ 1) _).symm.trans h1
  rw [Circle.fundamentalGroupEquiv_circleClass] at h2
  exact h2

/-- **The blown-up tube over the sphere.** -/
theorem exists_blowUp (hn : n ≠ 0) (hc : Knot.IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hg0 : ∀ y, g y = 0 ↔ y ∈ K.carrier)
    (hgd : ∀ y ∈ K.carrier, Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y))
    (hξ : ∀ x, ξ x ^ n = g (p x)) (hinj : Function.Injective fun x => (p x, ξ x)) :
    ∃ (Ψ : C(Circle × I × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Circle))
      (O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ℓ : C(Circle, ℝ)),
      Topology.IsClosedEmbedding Ψ ∧ IsOpen O ∧ K.carrier ⊆ O ∧
      (∀ (u : Circle) (r : I) (v : Circle), 0 < (r : ℝ) → Ψ (u, r, v) =
        (p (ν (u, ((r : ℝ) / 2) • (v : ℂ))), circleArg (ξ (ν (u, ((r : ℝ) / 2) • (v : ℂ)))))) ∧
      (∀ u v, (Ψ (u, 0, v)).1 = p (ν (u, 0))) ∧
      (∀ u, Circle.exp (ℓ u) = (Ψ (u, 0, 1)).2) ∧
      ∀ y ∈ O, ∀ a : Circle, (g y = 0 ∨ a ^ n = circleArg (g y)) → (y, a) ∈ range Ψ := by
  have := hc.1.compactSpace
  have := hc.1.t2Space
  obtain ⟨Θ, hΘ, hΘi⟩ := exists_tubePhase hn hc hν hg hg0 hgd hξ hinj
  have hsrc : ∀ q : Circle × I × Circle, (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)) ∈ ν.source :=
    fun q => hν.1.symm.subset ⟨mem_univ _, mem_ball_zero_iff.2 (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [q.2.1.2.1])]
      linarith [q.2.1.2.2])⟩
  have hcur : Continuous fun q : Circle × I × Circle => (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)) := by
    fun_prop
  let Ψ : C(Circle × I × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Circle) :=
    ⟨fun q => (p (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))), Θ q),
      (hc.1.continuous.comp
        (ν.contMDiffOn_toFun.continuousOn.comp_continuous hcur hsrc)).prodMk Θ.continuous⟩
  have hcore : ∀ (u v : Circle),
      ν (u, (((0 : I) : ℝ) / 2) • (v : ℂ)) = ν (u, 0) := fun u v => by simp
  have hmem0 : ∀ u : Circle, ((u, (0 : ℂ)) : Circle × ℂ) ∈ ν.source := fun u =>
    hν.1.symm.subset ⟨mem_univ _, mem_ball_self one_pos⟩
  have hK0 : ∀ u : Circle, p (ν (u, 0)) ∈ K.carrier := fun u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hν.2.1 s]
    exact mem_iUnion.2 ⟨0, s, rfl⟩
  have hoff : ∀ (u : Circle) (r : I) (v : Circle), 0 < (r : ℝ) →
      p (ν (u, ((r : ℝ) / 2) • (v : ℂ))) ∉ K.carrier := fun u r v hr =>
    hν.2.2.2.1 _ (hsrc (u, r, v)) (smul_ne_zero (half_pos hr).ne' (Circle.coe_ne_zero v))
  have hΨ : Function.Injective Ψ := by
    rintro ⟨u, r, v⟩ ⟨u', r', v'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change p (ν (u, _)) = p (ν (u', _)) at h1
    change Θ _ = Θ _ at h2
    rcases eq_or_lt_of_le r.2.1 with hr | hr <;> rcases eq_or_lt_of_le r'.2.1 with hr' | hr'
    · obtain rfl : r = 0 := Subtype.ext hr.symm
      obtain rfl : r' = 0 := Subtype.ext hr'.symm
      rw [hcore, hcore] at h1
      obtain rfl := (Prod.ext_iff.1 (ν.injOn (hmem0 u) (hmem0 u')
        (hc.injOn_preimage_carrier (hK0 u) (hK0 u') h1))).1
      rw [hΘi u h2]
    · obtain rfl : r = 0 := Subtype.ext hr.symm
      rw [hcore] at h1
      exact absurd (h1 ▸ hK0 u) (hoff u' r' v' hr')
    · obtain rfl : r' = 0 := Subtype.ext hr'.symm
      rw [hcore] at h1
      exact absurd (h1.symm ▸ hK0 u') (hoff u r v hr)
    · rw [hΘ u r v hr, hΘ u' r' v' hr'] at h2
      have hn1 : ‖ξ (ν (u, ((r : ℝ) / 2) • (v : ℂ)))‖ = ‖ξ (ν (u', ((r' : ℝ) / 2) • (v' : ℂ)))‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).1
          (by rw [← norm_pow, ← norm_pow, hξ, hξ, h1])
      have hx : ν (u, ((r : ℝ) / 2) • (v : ℂ)) = ν (u', ((r' : ℝ) / 2) • (v' : ℂ)) :=
        hinj (Prod.ext h1 (by
          change ξ _ = ξ _
          rw [← norm_mul_circleArg (ξ (ν (u, _))), hn1, h2, norm_mul_circleArg]))
      obtain ⟨hu, hz⟩ := Prod.ext_iff.1 (ν.injOn (hsrc (u, r, v)) (hsrc (u', r', v')) hx)
      have hrr : r = r' := by
        have h := congrArg norm hz
        rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe,
          Real.norm_of_nonneg (half_pos hr).le, Real.norm_of_nonneg (half_pos hr').le] at h
        exact Subtype.ext (by linarith)
      subst hrr
      exact Prod.ext hu (Prod.ext rfl
        (Circle.coe_injective (smul_right_injective ℂ (half_pos hr).ne' hz)))
  -- the directions along the longitude have degree zero
  let side : C(Circle, Circle) := ⟨fun u => Θ (u, 1, 1), by fun_prop⟩
  let β : C(Circle, Circle) := ⟨fun u => Θ (u, 0, 1), by fun_prop⟩
  have hside : Circle.degree side = 0 := by
    obtain ⟨γ, c, hγ, hc'⟩ := hν.2.2.2.2
    refine degree_eq_zero_of_map_circleGenerator_eq_zero ?_
    have h0 : integralH1.map γ integralH1.circleGenerator = 0 := by
      rw [← integralH1.chainClass_circleSimplex, ← hc']
      exact (congrArg (cycleClass ℤ (singularChainComplexB ℤ _) 1)
        (singularChainLinearEquivFinsupp_symm_singularChainBoundary 1 c)).trans
          (cycleClass_d ℤ 1 _)
    have hne : ∀ x : ↥((p ⁻¹' K.carrier)ᶜ), ξ x ≠ 0 := fun x h =>
      x.2 ((hg0 _).1 (by rw [← hξ x, h, zero_pow hn]))
    let A : C(↥((p ⁻¹' K.carrier)ᶜ), Circle) := ⟨fun x => circleArg (ξ x),
      continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := circleArg)
        (f := fun x : ↥((p ⁻¹' K.carrier)ᶜ) => ξ x) (continuousAt_circleArg (hne x)) (by fun_prop)⟩
    have e : side = A.comp γ := by
      refine ContinuousMap.ext fun u => ?_
      change Θ (u, 1, 1) = circleArg (ξ (γ u : M))
      rw [hΘ u 1 1 (by norm_num), hγ]
      simp [Complex.real_smul]
    rw [e, integralH1.map_comp_apply, h0, map_zero]
  obtain ⟨ℓ, hℓc, hℓ⟩ : ∃ l : Circle → ℝ, Continuous l ∧ ∀ u, Circle.exp (l u) = β u := by
    have hβ : Circle.degree β = 0 :=
      (Circle.degree_eq_of_homotopic ⟨⟨⟨fun q : I × Circle => Θ (q.2, q.1, 1), by fun_prop⟩,
        fun u => rfl, fun u => rfl⟩⟩).trans hside
    obtain ⟨θ, hθ⟩ := Circle.exists_lift_of_nullhomotopic β
      (Circle.degree_eq_zero_iff_nullhomotopic.1 hβ)
    exact ⟨θ, θ.continuous, hθ⟩
  -- points over the knot's neighbourhood lie in the tube
  let T : Set M := ν '' (univ ×ˢ ball (0 : ℂ) 2⁻¹)
  have hTo : IsOpen T := by
    refine ν.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_ball) ?_
    exact (prod_mono_right (ball_subset_ball (by norm_num))).trans hν.1.symm.subset
  refine ⟨Ψ, (p '' Tᶜ)ᶜ, ⟨ℓ, hℓc⟩, Ψ.continuous.isClosedEmbedding hΨ,
    (hTo.isClosed_compl.isCompact.image hc.1.continuous).isClosed.isOpen_compl, ?_,
    fun u r v hr => Prod.ext rfl (hΘ u r v hr), fun u v => congrArg p (hcore u v), hℓ, ?_⟩
  · rintro y hy ⟨x, hx, rfl⟩
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [← hν.2.1 s] at hs
    have e := hc.injOn_preimage_carrier (hK0 _) (show p x ∈ K.carrier from hy) hs
    exact hx ⟨(Circle.exp s, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, e⟩
  · intro y hy a hya
    by_cases hyK : y ∈ K.carrier
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hyK
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨v, hv⟩ := Circle.surjective_of_continuous_of_injective
        (g := fun v => Θ (Circle.exp s, 0, v)) (by fun_prop) (hΘi _) a
      refine ⟨(Circle.exp s, 0, v), Prod.ext ?_ hv⟩
      exact ((congrArg p (hcore _ v)).trans (hν.2.1 s)).trans hs
    · have hgy : g y ≠ 0 := fun h => hyK ((hg0 y).1 h)
      have hya' := hya.resolve_left hgy
      set w : ℂ := ((‖g y‖ ^ (n⁻¹ : ℝ) : ℝ) : ℂ) * a with hw
      have hwn : w ^ n = g y := by
        rw [hw, mul_pow, ← ofReal_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hn,
          ← Circle.coe_pow, hya', norm_mul_circleArg]
      obtain ⟨x, hxy, hxw⟩ := exists_root_preimage hn hc hξ hinj hyK hwn
      obtain ⟨⟨u, z⟩, ⟨-, hz⟩, hx⟩ : x ∈ T := not_not.1 fun h => hy ⟨x, h, hxy⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact hyK (by rw [← hxy, ← hx]; exact hK0 u)
      rw [mem_ball_zero_iff] at hz
      let r : I := ⟨2 * ‖z‖, by positivity, by linarith⟩
      have hr : 0 < (r : ℝ) := mul_pos two_pos (norm_pos_iff.2 hz0)
      have hrz : ((r : ℝ) / 2) • (circleArg z : ℂ) = z := by
        rw [real_smul, show (r : ℝ) / 2 = ‖z‖ by simp [r], norm_mul_circleArg]
      refine ⟨(u, r, circleArg z), Prod.ext ?_ ((hΘ u r _ hr).trans ?_)⟩
      · change p (ν (u, ((r : ℝ) / 2) • (circleArg z : ℂ))) = y
        rw [hrz, hx, hxy]
      · rw [hrz, hx, hxw, hw,
          circleArg_ofReal_mul_coe (Real.rpow_pos_of_pos (norm_pos_iff.2 hgy) _)]

end CassonGordon
