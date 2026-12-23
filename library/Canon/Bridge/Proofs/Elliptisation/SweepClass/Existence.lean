/-
Maps of the three-sphere of non-zero degree into manifolds with finite fundamental group.
-/
import Canon.Bridge.Proofs.Elliptisation.CoverTopology.Basic
import Canon.Bridge.Proofs.Elliptisation.SweepClass.Degree
import Canon.Bridge.Proofs.Elliptisation.SweepClass.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClopenParts
import Canon.Lemmas.Topology.SimplexBall

/-!
# Maps of the three-sphere of non-zero degree

In a closed simply connected 3-manifold `π₁` and `π₂` vanish, so a fundamental cycle is homologous
to a combination of simplices with constant boundary, that is of maps of the 3-sphere; hence one of
these maps carries a class.  If the manifold covers an oriented manifold, the deck maps preserve
the orientation, so the transfer multiplies this class by their number and the image in the base
carries a class too.  So a closed orientable 3-manifold with finite fundamental group has a map of
the 3-sphere of non-zero degree: the sweep-out class of the extinction argument.

## Main results

* `Elliptisation.exists_zsmul_class_of_simplyConnected`: the simply connected case.
* `Elliptisation.exists_carriesClass`: the general case.
-/

noncomputable section

open Set Topology Module Canon
open scoped Manifold ContDiff

namespace Elliptisation

/-- The vector of `ℝ⁴` over a point of the closed unit ball of `ℝ³` on the unit sphere: the first
coordinate is `2 ‖x‖² - 1`, the others are `2 √(1 - ‖x‖²) x`. -/
def raise (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  SphereCollapse.vec (2 * ‖x‖ ^ 2 - 1) fun i => 2 * Real.sqrt (1 - ‖x‖ ^ 2) * x i

/-- The raised point of a point of the ball lies on the sphere. -/
theorem norm_raise {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) : ‖raise x‖ = 1 := by
  have h : ‖raise x‖ ^ 2 = 1 := by
    rw [raise, SphereCollapse.norm_sq_vec]
    simp only [mul_pow]
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by
      nlinarith [norm_nonneg x])]
    ring
  nlinarith [norm_nonneg (raise x)]

/-- Two points of the ball with the same raised point are equal or both on the boundary. -/
theorem eq_or_of_raise_eq {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : raise x = raise y) : x = y ∨ ‖x‖ = 1 ∧ ‖y‖ = 1 := by
  have h0 : 2 * ‖x‖ ^ 2 - 1 = 2 * ‖y‖ ^ 2 - 1 := congrArg (fun v => v 0) h
  have hn : ‖x‖ = ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
  rcases hx.eq_or_lt with hx1 | hx1
  · exact Or.inr ⟨hx1, hn ▸ hx1⟩
  · refine Or.inl (PiLp.ext fun i => ?_)
    have hi : 2 * Real.sqrt (1 - ‖x‖ ^ 2) * x i = 2 * Real.sqrt (1 - ‖y‖ ^ 2) * y i := by
      have := congrArg (fun v => v i.succ) h
      simpa [raise] using this
    rw [← hn] at hi
    have hs : 0 < Real.sqrt (1 - ‖x‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg x])
    exact mul_left_cancel₀ (by positivity) hi

/-- The raised points cover the sphere. -/
theorem exists_raise_eq {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    ∃ x, ‖x‖ ≤ 1 ∧ raise x = v := by
  set a := v 0 with ha
  set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => v i.succ with hu
  have hsq : a ^ 2 + ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, show (1 : ℝ) = ‖v‖ ^ 2 by rw [hv]; norm_num,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ (fun i => v i ^ 2)]
  have ha1 : -1 ≤ a ∧ a ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
    (by nlinarith [norm_nonneg u]))
  rcases ha1.2.eq_or_lt with h1 | h1
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    have hu0 : u = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg u])
    have hui : ∀ i : Fin 3, v i.succ = 0 := fun i => by
      simpa [hu] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) hu0
    refine (congrArg₂ SphereCollapse.vec ?_ ?_).trans (SphereCollapse.vec_eta v)
    · simp only [EuclideanSpace.norm_single, norm_one, ← ha, h1]
      norm_num
    · funext i
      simp [hui i]
  · set s := Real.sqrt (2 * (1 - a)) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = 2 * (1 - a) := Real.sq_sqrt (by linarith)
    have hx2 : ‖s⁻¹ • u‖ ^ 2 = (1 + a) / 2 := by
      rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, hs2,
        show ‖u‖ ^ 2 = (1 - a) * (1 + a) by linarith [hsq]]
      field_simp
    refine ⟨s⁻¹ • u, by nlinarith [norm_nonneg (s⁻¹ • u)], ?_⟩
    refine (congrArg₂ SphereCollapse.vec ?_ ?_).trans (SphereCollapse.vec_eta v)
    · rw [hx2, ← ha]
      ring
    · funext i
      have h2 : 2 * Real.sqrt (1 - ‖s⁻¹ • u‖ ^ 2) = s := by
        rw [hx2, hs, show (2 : ℝ) * (1 - a) = 2 ^ 2 * (1 - (1 + a) / 2) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h2, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]

/-- A map from the 3-simplex onto the 3-sphere that collapses exactly the boundary to a point. -/
theorem exists_simplexCollapse : ∃ q : C(ClosedSimplex 3, (Metric.sphere (0 : EuclideanSpace ℝ (Fin
    4)) 1)), Function.Surjective q ∧
    (∀ t t', q t = q t' → t = t' ∨ (∃ i, t i = 0) ∧ ∃ i, t' i = 0) ∧
    ∃ N : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ t, (∃ i, t i = 0) → q t = N := by
  obtain ⟨φ, hc, hi, hr, hb⟩ := SimplexBall.exists_map_closedBall 3
  have hle : ∀ t, ‖φ t‖ ≤ 1 := fun t =>
    mem_closedBall_zero_iff.1 (hr ▸ mem_range_self t)
  have hcr : Continuous raise := SphereCollapse.continuous_vec (by fun_prop) (by fun_prop)
  refine ⟨⟨fun t => ⟨raise (φ t), mem_sphere_zero_iff_norm.2 (norm_raise (hle t))⟩,
    (hcr.comp hc).subtype_mk _⟩, fun v => ?_, fun t t' h => ?_,
    ⟨EuclideanSpace.single 0 1, by simp⟩, fun t ht => Subtype.ext ?_⟩
  · obtain ⟨x, hx, hxv⟩ := exists_raise_eq (mem_sphere_zero_iff_norm.1 v.2)
    obtain ⟨t, rfl⟩ := hr.symm ▸ mem_closedBall_zero_iff.2 hx
    exact ⟨t, Subtype.ext hxv⟩
  · rcases eq_or_of_raise_eq (hle t) (hle t') (congrArg Subtype.val h) with he | ⟨h1, h2⟩
    · exact Or.inl (hi he)
    · exact Or.inr ⟨(hb t).1 h1, (hb t').1 h2⟩
  · show raise (φ t) = EuclideanSpace.single 0 1
    rw [raise, (hb t).2 ht, ← SphereCollapse.vec_one_zero]
    refine congrArg₂ _ (by norm_num) (funext fun i => by simp)

/-- **The spherical class of a simply connected manifold.** In a closed simply connected oriented
3-manifold some map of the 3-sphere carries a non-zero multiple of the local class of a
fundamental cycle. -/
theorem exists_zsmul_class_of_simplyConnected {E : Type} [TopologicalSpace E] [T2Space E]
    [CompactSpace E] [SimplyConnectedSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E]
    [IsManifold (𝓡 3) 1 E] (o : Manifold.Orientation (𝓡 3) E) (e : E)
    {z : singularChains E 3} (hz : IsFundamentalCycle o.toOther z) :
    ∃ g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, E), ∃ w : singularChains (Metric.sphere
        (0 : EuclideanSpace ℝ (Fin 4)) 1) 3, singularBoundary (Metric.sphere (0 : EuclideanSpace ℝ
        (Fin 4)) 1) 2 w = 0 ∧
      ∃ k : ℤ, k ≠ 0 ∧ IsNullAway {e} (pushChain g 3 w - k • z) := by
  have hcl : HasLocalOrientationClass o.toOther e z := hz.hasLocalOrientationClass (m := 2) e
  have hz0 : ¬ IsNullAway {e} z := fun h => by
    obtain ⟨σ, s, hσ, hs⟩ := hcl
    have hs0 : s ≠ 0 := by
      obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> decide
    refine hσ.not_isNullAway_zsmul hs0 ?_
    have := h.sub hs
    rwa [sub_sub_cancel] at this
  have hπ : ∀ p, 0 < p → p < 3 → Subsingleton (π_ p E e) := fun p hp hp' => by
    interval_cases p
    exacts [subsingleton_piOne e, subsingleton_piTwo_of_simplyConnected o e]
  obtain ⟨G, hG, hGn⟩ := exists_skeletal_deformation e (N := 3) hπ 3
  obtain ⟨a, ha⟩ := exists_boundary_eq_evalChain_end_sub (G 3) (G 2)
    (fun σ => (hG 3 le_rfl σ).1) (hGn 2 (by norm_num)) (c := z) hz.isSingularCycle
  obtain ⟨q, hqs, hqi, N, hqN⟩ := exists_simplexCollapse
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hqs
  have hbd : ∀ σ t, (∃ i, (t : ClosedSimplex 3) i = 0) → endSimplex (G 3 σ) t = e :=
    fun σ t ⟨i, hi⟩ => (hG 3 le_rfl σ).2 t (ncard_support_le t.1 hi)
  have hfac : ∀ σ, Function.FactorsThrough (endSimplex (G 3 σ)) q := fun σ t t' h => by
    rcases hqi t t' h with rfl | ⟨ht, ht'⟩
    · rfl
    · rw [hbd σ t ht, hbd σ t' ht']
  let g : SingularSimplex E 3 → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, E) := fun σ =>
      hq.lift (endSimplex (G 3 σ)) (hfac σ)
  have hg : ∀ σ t, g σ (q t) = endSimplex (G 3 σ) t := fun σ t =>
    congrArg (fun f : C(_, E) => f t) (hq.lift_comp (endSimplex (G 3 σ)) (hfac σ))
  let kN : SingularSimplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 := ContinuousMap.const
      _ N
  set w : singularChains (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
      SingularSimplex.toChain q - kN.toChain
  have hw : singularBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 w = 0 := by
    rw [map_sub, singularBoundary_toChain, singularBoundary_toChain, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg SingularSimplex.toChain
      (ContinuousMap.ext fun t => hqN _ ⟨i, facetInclusion_apply_self i t⟩))
  -- the fundamental cycle is a combination of spherical cycles
  by_contra! hall
  refine hz0 ?_
  have hσ : ∀ σ, IsNullAway {e} (pushChain (g σ) 3 w) := fun σ => by
    obtain ⟨k, hk⟩ := hcl.exists_zsmul_isNullAway_sub (w := pushChain (g σ) 3 w)
      (by rw [isCycleAway_succ]
          rw [show singularBoundary E 2 z = 0 from hz.isSingularCycle]
          exact zero_mem _)
      (by rw [isCycleAway_succ, ← pushChain_singularBoundary, hw, map_zero]
          exact zero_mem _)
    rcases eq_or_ne k 0 with rfl | hk0
    · rwa [zero_smul, sub_zero] at hk
    · exact absurd hk (hall (g σ) w hw k hk0)
  have hpush : ∀ σ, pushChain (g σ) 3 w =
      (endSimplex (G 3 σ)).toChain - SingularSimplex.toChain (ContinuousMap.const _ e) :=
    fun σ => by
      rw [map_sub, pushChain_toChain, pushChain_toChain,
        show (g σ).comp q = endSimplex (G 3 σ) from ContinuousMap.ext (hg σ),
        show (g σ).comp kN = ContinuousMap.const _ e from ContinuousMap.ext fun _ => by
          show g σ N = e
          have h0 : simplexVertex (0 : Fin 4) 1 = 0 := by simp [simplexVertex]
          rw [← hqN _ ⟨1, h0⟩, hg, hbd σ _ ⟨1, h0⟩]]
  obtain ⟨b, hb⟩ := exists_boundary_eq_pushChain_const e z
  have hsum : evalChain (fun σ => (endSimplex (G 3 σ)).toChain) z -
      pushChain (ContinuousMap.const E e) 3 z ∈ nullAwaySubgroup 3 e := by
    rw [← AddMonoidHom.sub_apply, ← QuotientAddGroup.eq_zero_iff]
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := (QuotientAddGroup.mk' (nullAwaySubgroup 3 e)).comp
        (evalChain (fun σ => (endSimplex (G 3 σ)).toChain) -
          pushChain (ContinuousMap.const E e) 3)) (g := 0) fun σ => ?_) z
    rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, evalChain_toChain, pushChain_toChain]
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    have := hσ σ
    rw [hpush] at this
    exact this
  have h1 : IsNullAway {e} (evalChain (fun σ => (endSimplex (G 3 σ)).toChain) z) := by
    have := IsNullAway.add hsum (hb ▸ isNullAway_boundary b)
    rwa [sub_add_cancel] at this
  have := h1.sub (ha ▸ isNullAway_boundary a)
  rwa [sub_sub_cancel] at this

/-- **The sweep-out class.** A closed orientable 3-manifold with finite fundamental group has a
map of the 3-sphere that carries a class at every point. -/
theorem exists_carriesClass {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) {x : M} (hx : Finite (FundamentalGroup M x)) (y : M) :
    ∃ g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, M), CarriesClass g y := by
  obtain ⟨E, _, _, _, _, _, _, p, hpd, hp, hsurj, -⟩ := exists_universalCover hM hx
  obtain ⟨o⟩ := hM
  have : IsManifold (𝓡 3) 1 E := .of_le (n := ∞) (by decide)
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by decide)
  have : LocallyPathConnectedSpace E :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) E
  let pc : C(E, M) := ⟨p, hp.continuous⟩
  have hbij : ∀ z, Function.Bijective (differential (𝓡 3) (𝓡 3) p z) := fun z =>
    (hpd.mfderivToContinuousLinearEquiv (by simp) z).bijective
  let oE := o.toOther.comap p (hpd.contMDiff.of_le (by decide)) hbij
  have hpo : IsOrientationPreserving oE o.toOther p :=
    o.toOther.isOrientationPreserving_comap p _ hbij
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle (m := 2) oE
  have hz' : IsFundamentalCycle (Manifold.Orientation.ofOther oE).toOther z := by exact hz
  obtain ⟨e, he⟩ := hsurj y
  obtain ⟨g, w, hw, k, hk, hgw⟩ := exists_zsmul_class_of_simplyConnected _ e hz'
  -- finitely many deck maps
  have : Finite (Deck pc) := by
    have hfib : (p ⁻¹' {p e}).Finite :=
      ((isClosed_singleton.preimage hp.continuous).isCompact).finite
        (isDiscrete_iff_discreteTopology.2 (hp _).discreteTopology_fiber)
    have := hfib.to_subtype
    exact Finite.of_injective _ (bijective_deckEval (p := pc) hp e).1
  let _ := Fintype.ofFinite (Deck pc)
  refine ⟨pc.comp g, w, hw, fun hnull => ?_⟩
  rw [pushChain_comp] at hnull
  have h1 := (isNullAway_transfer (p := pc) hp hsurj hnull).mono
    (singleton_subset_iff.2 (show e ∈ pc ⁻¹' {y} from he))
  rw [transfer_pushChain] at h1
  -- every deck map keeps the class
  have hd : ∀ γ : Deck pc, IsNullAway {e} (pushChain γ.1 3 (pushChain g 3 w) - k • z) := by
    intro γ
    obtain ⟨x₀, hx₀⟩ := (bijective_deck (p := pc) hp γ).2 e
    have hγp : ∀ x, p (γ.1 x) = p x := DFunLike.congr_fun γ.2
    have hev : γ.1 =ᶠ[𝓝 x₀] (hpd (γ.1 x₀)).localInverse ∘ p := by
      filter_upwards [γ.1.continuous.continuousAt.preimage_mem_nhds
        ((hpd (γ.1 x₀)).localInverse.open_target.mem_nhds
          (hpd (γ.1 x₀)).localInverse_mem_target)] with x hx
      rw [Function.comp_apply, ← hγp x]
      exact ((hpd (γ.1 x₀)).localInverse_left_inv hx).symm
    have hγd : MDifferentiableAt (𝓡 3) (𝓡 3) γ.1 x₀ := by
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
      refine MDifferentiableAt.comp x₀ ?_ ((hpd x₀).mdifferentiableAt (by simp))
      rw [← hγp x₀]
      exact (hpd (γ.1 x₀)).localInverse_mdifferentiableAt (by simp)
    have hγo : PreservesOrientation (differential (𝓡 3) (𝓡 3) γ.1 x₀).toLinearMap
        (oE.orient x₀) (oE.orient (γ.1 x₀)) := by
      refine (hpo (γ.1 x₀)).of_comp_left ?_
      have h2 : differential (𝓡 3) (𝓡 3) p x₀ = (differential (𝓡 3) (𝓡 3) p (γ.1 x₀)).comp
          (differential (𝓡 3) (𝓡 3) γ.1 x₀) := by
        have := mfderiv_comp x₀ ((hpd (γ.1 x₀)).mdifferentiableAt (by simp)) hγd
        rwa [show p ∘ γ.1 = p from funext hγp] at this
      have h3 := hpo x₀
      rw [h2, ← hγp x₀] at h3
      exact h3
    have hzc : HasLocalOrientationClass oE e (pushChain γ.1 3 z) := by
      have := (hz.hasLocalOrientationClass (m := 2) x₀).pushChain (o' := oE)
        finrank_euclideanSpace_fin BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint hγd hγo
        fun x hx => (bijective_deck (p := pc) hp γ).1 hx
      rwa [hx₀] at this
    -- the class of the spherical cycle at `x₀` is the one at `e`
    have hcyc : IsSingularCycle (pushChain g 3 w - k • z) := by
      refine isSingularCycle_succ.2 ?_
      rw [map_sub, map_zsmul, ← pushChain_singularBoundary, hw, map_zero,
        show singularBoundary E 2 z = 0 from hz.isSingularCycle]
      exact (sub_eq_zero.2 (zsmul_zero k).symm)
    have hat : IsNullAway {x₀} (pushChain g 3 w - k • z) :=
      IsNullAway.of_preconnected (m := 2) hcyc hgw x₀
    have hpush := hat.pushChain γ.1 (B := {e}) fun x hx (hx' : γ.1 x = e) =>
      hx ((bijective_deck (p := pc) hp γ).1 (hx'.trans hx₀.symm))
    rw [map_sub, map_zsmul] at hpush
    have hzz := (hzc.isNullAway_sub BoundarylessManifold.isInteriorPoint
      (hz.hasLocalOrientationClass (m := 2) e)).zsmul k
    rw [zsmul_sub] at hzz
    have := hpush.add hzz
    rwa [sub_add_sub_cancel] at this
  -- so a non-zero multiple of the fundamental cycle is null at `e`
  have hsum : IsNullAway {e} ((Fintype.card (Deck pc) : ℤ) • (k • z)) := by
    have h2 : IsNullAway {e} (∑ γ : Deck pc, (pushChain γ.1 3 (pushChain g 3 w) - k • z)) :=
      sum_mem (S := nullAwaySubgroup 3 e) fun γ _ => hd γ
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul] at h2
    have := h1.sub h2
    rwa [sub_sub_cancel] at this
  have : Nonempty (Deck pc) := ⟨⟨ContinuousMap.id E, pc.comp_id⟩⟩
  have hcard : (Fintype.card (Deck pc) : ℤ) * k ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.2 Fintype.card_ne_zero) hk
  obtain ⟨σ, s, hσ, hs⟩ := hz.hasLocalOrientationClass (m := 2) e
  have hs0 : s ≠ 0 := by
    obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> decide
  refine hσ.not_isNullAway_zsmul (mul_ne_zero hcard hs0) ?_
  have h3 := hsum.sub (hs.zsmul ((Fintype.card (Deck pc) : ℤ) * k))
  rw [zsmul_sub, ← mul_smul, ← mul_smul, sub_sub_cancel] at h3
  exact h3

end Elliptisation

end
