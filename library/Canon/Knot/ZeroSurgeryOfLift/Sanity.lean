/-
Tests for the zero surgery along the lift of a knot.
-/
import Canon.Knot.ZeroSurgeryOfLift
import Canon.Knot.SmoothCyclicBranchedCover.Sanity
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.FundamentalGroup.SolidTorusFilling
import Canon.Lemmas.Knot.TubeCoreComplement
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CassonGordon.ZeroSurgery.BranchSet
import Canon.Lemmas.CassonGordon.ZeroSurgery.Uniqueness
import Canon.Lemmas.Knot.SphereSqSurgery
import Canon.Lemmas.Knot.UnknotBoundingPair
import Canon.Lemmas.Knot.UnknotLiftSurgery
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# Tests for the zero surgery along the lift of a knot

* `S¹ × S²` is the zero surgery of the 3-sphere along the great circle, and the meridian has
  degree one around the circle factor.
* The surgered manifold is compact and Hausdorff, the complement of the lift is openly embedded
  in it preserving orientation, and what is left over is a circle.
* The inclusion of the complement determines the meridian, and along the great circle its degree
  is one, never minus one: the positive side of the lift is fixed by the orientation.
* A manifold is not a zero surgery of itself by the inclusion of the complement, and a map
  missing the knot has no zero surgery.
* The longitude bounds a disc in the surgered manifold, and the lift is null-homologous.
* The framing is zero: no surgery of the sphere along the great circle is simply connected, so
  none of them is the sphere again.
* The smooth double cover branched along the great circle has `S¹ × S²` as surgery.
* A manifold is a zero surgery exactly when it has a meridian of the lift, and the degree of the
  cover is positive.
* The lift is the whole preimage of the knot, one circle over it, and a map that is no branched
  cover has no zero surgery along a lift, even where the surgery could be performed.
-/

namespace Knot

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set Filter
open IsZeroSurgeryOfLift (chainImage chainClass circleSimplex)

noncomputable section

namespace IsZeroSurgeryOfLift

theorem exists_greatCircle :
    ∃ oN : Manifold.Orientation (𝓡 3) UnknotSurgery.Carrier,
      IsLiftMeridian SphereTube.greatCircle (Manifold.sphereOrientation 3) id oN
        UnknotSurgery.inclusion
        (chainClass (chainImage UnknotSurgery.inclusion
          (Finsupp.single (circleSimplex UnknotSurgery.meridian) 1))) :=
  UnknotSurgery.exists_isLiftMeridian isSmoothCyclicBranchedCover_one_id

theorem exists_degree_one_greatCircle :
    ∃ (oN : Manifold.Orientation (𝓡 3) UnknotSurgery.Carrier)
      (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of UnknotSurgery.Carrier)),
      IsLiftMeridian SphereTube.greatCircle (Manifold.sphereOrientation 3) id oN
          UnknotSurgery.inclusion μ ∧
        singularCohomologyB.kronecker ℤ UnknotSurgery.Carrier ℤ 1
          (Submodule.Quotient.mk UnknotSurgery.angleCocycle) μ = 1 := by
  obtain ⟨oN, h⟩ := exists_greatCircle
  refine ⟨oN, _, h, ?_⟩
  rw [chainImage, Finsupp.mapDomain_single]
  refine (kronecker_mk_cycleClass_symm UnknotSurgery.angleCocycle
    (Finsupp.single (circleSimplex (UnknotSurgery.inclusion.comp UnknotSurgery.meridian)) 1)
    (UnknotSurgery.singularChainBoundary_single_of_loop
      (UnknotSurgery.inclusion.comp UnknotSurgery.meridian) _ fun _ => rfl)).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]
  exact UnknotSurgery.circleCochain_angle_meridian _ fun _ => rfl

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)}
  {μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of N)}

/-- The inclusion of the complement determines the meridian: the tube that gives it may vary,
the class does not. -/
theorem meridian_unique {oN' : Manifold.Orientation (𝓡 3) N}
    {μ' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of N)}
    (h : IsLiftMeridian K o p oN f μ) (h' : IsLiftMeridian K o p oN' f μ') : μ = μ' := by
  obtain ⟨⟨q, -, hq⟩, ν, ψ, γ, hν, -, -, hγ, hμ⟩ := id h
  obtain ⟨H, -, hH, hHμ⟩ := hq.exists_diffeomorph_zeroSurgery h h'
  rw [hμ, hν.chainClass_chainImage_eq f hγ, hH] at hHμ
  rw [hμ, hν.chainClass_chainImage_eq f hγ]
  exact hHμ

/-- The side of the meridian is positive: whatever tube gives it, the meridian of the great
circle has degree one around the circle factor. -/
theorem kronecker_meridian_greatCircle :
    ∀ (oN : Manifold.Orientation (𝓡 3) UnknotSurgery.Carrier)
      (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of UnknotSurgery.Carrier)),
      IsLiftMeridian SphereTube.greatCircle (Manifold.sphereOrientation 3) id oN
          UnknotSurgery.inclusion μ →
        singularCohomologyB.kronecker ℤ UnknotSurgery.Carrier ℤ 1
          (Submodule.Quotient.mk UnknotSurgery.angleCocycle) μ = 1 := by
  intro oN μ h
  obtain ⟨oN₀, μ₀, h₀, hdeg⟩ := exists_degree_one_greatCircle
  exact meridian_unique h h₀ ▸ hdeg

/-- A manifold is the zero surgery exactly when some class is the meridian in it: the surgery
comes with the inclusion of the complement of the lift, and the meridian lies there. -/
theorem iff_exists_meridian :
    IsZeroSurgeryOfLift K o p oN ↔ ∃ (f : C(↥((p ⁻¹' K.carrier)ᶜ), N))
      (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)), IsLiftMeridian K o p oN f μ := by
  refine ⟨fun ⟨hq, ν, ψ, hν, hψ⟩ => ?_,
    fun ⟨f, μ, hq, ν, ψ, γ, hν, hψ, _⟩ => ⟨hq, ν, ψ, hν, hψ⟩⟩
  have hsrc : ∀ x : ↥((p ⁻¹' K.carrier)ᶜ), (x : M) ∈ ψ.source :=
    fun x => hψ.2.2.1.symm ▸ x.2
  let f : C(↥((p ⁻¹' K.carrier)ᶜ), N) := ⟨fun x => ψ x,
    ψ.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val hsrc⟩
  have hmem : ∀ v : Circle, ((1, (2 : ℂ)⁻¹ * v) : Circle × ℂ) ∈ ν.source := fun v => by
    simp [hν.1, Circle.norm_coe]
    norm_num
  let γ : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ)) := ⟨fun v =>
    ⟨ν (1, (2 : ℂ)⁻¹ * v), hν.2.2.2.1 _ (hmem v) (mul_ne_zero (by norm_num) v.coe_ne_zero)⟩,
    (ν.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) hmem).subtype_mk _⟩
  exact ⟨f, _, hq, ν, ψ, γ, hν, hψ, fun _ => rfl, fun _ => rfl, rfl⟩

/-- The degree of the cover is positive. -/
theorem degree_pos (h : IsZeroSurgeryOfLift K o p oN) :
    ∃ q, 0 < q ∧ IsSmoothCyclicBranchedCover q K o p :=
  h.1

/-- The map `p` fixes the degree: it is the number of points over a point off the knot, so the
`q` of the cover is no free choice. -/
theorem degree_unique {q q' : ℕ} (h : IsSmoothCyclicBranchedCover q K o p)
    (h' : IsSmoothCyclicBranchedCover q' K o p) : q = q' := by
  obtain ⟨x, hx⟩ := h.1.isConnected_preimage_compl.nonempty
  exact (h.ncard_fiber hx).symm.trans (h'.ncard_fiber hx)

/-- The surgered manifold is compact and Hausdorff. -/
theorem compact_and_t2 (h : IsZeroSurgeryOfLift K o p oN) : CompactSpace N ∧ T2Space N := by
  obtain ⟨-, ν, ψ, -, hT, hC, -⟩ := h
  exact ⟨hC, hT⟩

/-- The empty manifold is no zero surgery. -/
theorem not_of_isEmpty [IsEmpty N] : ¬ IsZeroSurgeryOfLift K o p oN := fun h => by
  obtain ⟨f, μ, -, ν, ψ, γ, -⟩ := iff_exists_meridian.1 h
  exact isEmptyElim (f (γ 1))

/-- `S¹ × S²` is the zero surgery of the sphere along the great circle. -/
theorem exists_greatCircle_surgery :
    ∃ oN : Manifold.Orientation (𝓡 3) UnknotSurgery.Carrier,
      IsZeroSurgeryOfLift SphereTube.greatCircle (Manifold.sphereOrientation 3) id oN := by
  obtain ⟨oN, h⟩ := exists_greatCircle
  exact ⟨oN, iff_exists_meridian.2 ⟨_, _, h⟩⟩

/-- `S¹ × S²` is the zero surgery of the double cover branched along the great circle. -/
theorem exists_double_cover_surgery :
    ∃ oN : Manifold.Orientation (𝓡 3) UnknotSurgery.Carrier,
      IsZeroSurgeryOfLift SphereTube.greatCircle (Manifold.sphereOrientation 3)
        BranchedCover.sphereSq oN := by
  obtain ⟨oN, h⟩ :=
    UnknotSurgery.exists_isLiftMeridian_sphereSq isSmoothCyclicBranchedCover_two_sphereSq
  exact ⟨oN, iff_exists_meridian.2 ⟨_, _, h⟩⟩

theorem exists_over_knot {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}
    (h : IsZeroFramedTube K o p ν) (s : ℝ) : ∃ x, p x = K 0 s :=
  ⟨_, h.2.1 s⟩

theorem not_of_misses (hp : ∀ x, p x ∉ K.carrier) :
    ¬ IsZeroSurgeryOfLift K o p oN := fun ⟨_, ν, ψ, hν, _⟩ => by
  obtain ⟨x, hx⟩ := exists_over_knot hν 0
  exact hp x (mem_iUnion.2 ⟨0, 0, hx.symm⟩)

theorem f_injective (h : IsLiftMeridian K o p oN f μ) : Function.Injective f := by
  obtain ⟨-, ν, ψ, γ, -, ⟨-, -, hsrc, -⟩, hf, -⟩ := h
  intro x y hxy
  rw [hf, hf] at hxy
  have hx : (x : M) ∈ ψ.source := by rw [hsrc]; exact x.2
  have hy : (y : M) ∈ ψ.source := by rw [hsrc]; exact y.2
  exact Subtype.ext (ψ.injOn hx hy hxy)

theorem range_isOpen (h : IsLiftMeridian K o p oN f μ) : IsOpen (range f) := by
  obtain ⟨-, ν, ψ, γ, -, ⟨-, -, hsrc, -⟩, hf, -⟩ := h
  have : range f = ψ.target := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩
      rw [hf]
      exact ψ.map_source' (by rw [hsrc]; exact x.2)
    · have hx : ψ.invFun y ∈ (p ⁻¹' K.carrier)ᶜ := by rw [← hsrc]; exact ψ.map_target' hy
      exact ⟨⟨_, hx⟩, (hf _).trans (ψ.right_inv' hy)⟩
  exact this ▸ ψ.open_target

theorem compl_range_circle (h : IsLiftMeridian K o p oN f μ) :
    ∃ c : C(Circle, N), Function.Injective c ∧ range c = (range f)ᶜ := by
  obtain ⟨-, ν, ψ, γ, -, ⟨-, -, hsrc, ν', hν', htgt, -⟩, hf, -⟩ := h
  have hr : range f = ψ.target := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩
      rw [hf]
      exact ψ.map_source' (by rw [hsrc]; exact x.2)
    · have hx : ψ.invFun y ∈ (p ⁻¹' K.carrier)ᶜ := by rw [← hsrc]; exact ψ.map_target' hy
      exact ⟨⟨_, hx⟩, (hf _).trans (ψ.right_inv' hy)⟩
  have hmem : ∀ v : Circle, ((0 : ℂ), v) ∈ ν'.source := fun v => by simp [hν']
  refine ⟨⟨fun v => ν' (0, v), ν'.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) hmem⟩, fun v w hvw =>
      (Prod.ext_iff.1 (ν'.injOn (hmem v) (hmem w) hvw)).2, ?_⟩
  rw [hr, htgt, compl_compl]
  ext y
  simp

theorem preservesAt_inclusion (h : IsLiftMeridian K o p oN f μ) :
    ∃ ψ : M → N, ∀ x : ↥((p ⁻¹' K.carrier)ᶜ), f x = ψ x ∧ o.PreservesAt oN ψ x ∧
      ¬ o.PreservesAt (-oN) ψ x := by
  obtain ⟨-, ν, ψ, γ, -, ⟨-, -, hsrc, ν', -, -, hpres, -⟩, hf, -⟩ := h
  refine ⟨ψ, fun x => ?_⟩
  have hx : (x : M) ∈ ψ.source := by rw [hsrc]; exact x.2
  exact ⟨hf x, hpres x hx, (hpres x hx).not_neg⟩

/-- The 3-sphere is not a zero surgery of itself by the inclusion of the knot complement. -/
theorem not_sphere {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o₁ o₂ : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))} :
    ¬ IsLiftMeridian L o₁ id o₂ ⟨Subtype.val, continuous_subtype_val⟩ ν₀ := by
  rintro ⟨-, ν, ψ, γ, ⟨hν, hp, -⟩, ⟨-, -, hsrc, ν', hν', -, -, hglue⟩, hf, -⟩
  have hmem : ∀ (u : Circle) (s : ℝ), s ∈ Ioo (-1 : ℝ) 1 →
      ((u, (s : ℂ)) : Circle × ℂ) ∈ ν.source :=
    fun u s hs => by simp [hν, abs_lt.2 hs]
  have hlim : ∀ u : Circle, ν (u, 0) = ν' (0, 1) := by
    intro u
    have h1 : Tendsto (fun s : ℝ => ν (u, (s : ℂ))) (𝓝[>] 0) (𝓝 (ν (u, 0))) := by
      have h := (ν.contMDiffOn_toFun.continuousOn.continuousAt
        (ν.open_source.mem_nhds (hmem u 0 (by norm_num)))).tendsto.comp
          ((Continuous.prodMk (continuous_const (y := u)) Complex.continuous_ofReal).tendsto 0)
      simp only [Complex.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => ν' ((s : ℂ) * u, 1)) (𝓝[>] 0) (𝓝 (ν' (0, 1))) := by
      have h := (ν'.contMDiffOn_toFun.continuousOn.continuousAt
        (ν'.open_source.mem_nhds (show ((0 : ℂ), (1 : Circle)) ∈ ν'.source by simp [hν']))).tendsto
      refine h.comp ?_
      have hc : Continuous fun s : ℝ => ((s : ℂ) * u, (1 : Circle)) := by fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
    have hev : (fun s : ℝ => ν (u, (s : ℂ))) =ᶠ[𝓝[>] 0] fun s => ν' ((s : ℂ) * u, 1) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have h := hglue u 1 s hs
      have hx : ν (u, (s : ℂ)) ∈ (id ⁻¹' L.carrier)ᶜ := by
        intro hc
        simp only [preimage_id, Link.carrier, mem_iUnion, mem_range] at hc
        obtain ⟨i, t, ht⟩ := hc
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [← hp t] at ht
        have hinj := ν.injOn (hmem (Circle.exp t) 0 (by norm_num)) (hmem u s hs')
          (by simpa using ht)
        exact hs.1.ne
          (Complex.ofReal_inj.1 (by simpa using congrArg (fun q : Circle × ℂ => q.2) hinj))
      have := hf ⟨_, hx⟩
      simp only [ContinuousMap.coe_mk, Circle.coe_one, Complex.real_smul, mul_one] at this h
      exact this.trans h
    exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  have h0 := (hlim (1 : Circle)).trans (hlim (Circle.exp Real.pi)).symm
  have h1 := (Prod.ext_iff.1 (ν.injOn (hmem 1 0 (by norm_num)) (hmem (Circle.exp Real.pi) 0
    (by norm_num)) (by simpa using h0))).1
  have h2 : (1 : ℂ) = -1 := by simpa using congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at h2

/-- The lift is all of the preimage of the knot: one circle, traversed as the knot. -/
theorem lift_eq_preimage (h : IsZeroSurgeryOfLift K o p oN) :
    ∃ δ : C(Circle, M), Function.Injective δ ∧ range δ = p ⁻¹' K.carrier ∧
      ∀ s : ℝ, p (δ (Circle.exp s)) = K 0 s := by
  obtain ⟨⟨q, -, hq⟩, ν, ψ, ⟨hν, hcore, -⟩, -⟩ := h
  have hmem : ∀ u : Circle, ((u, 0) : Circle × ℂ) ∈ ν.source := fun u => by simp [hν]
  refine ⟨⟨fun u => ν (u, 0), ν.contMDiffOn_toFun.continuousOn.comp_continuous
    (by fun_prop) hmem⟩, fun u v huv => (Prod.ext_iff.1 (ν.injOn (hmem u) (hmem v) huv)).1,
    ?_, hcore⟩
  have hmemK : ∀ u : Circle, ν (u, 0) ∈ p ⁻¹' K.carrier := fun u => by
    refine mem_iUnion.2 ⟨0, (u : ℂ).arg, ?_⟩
    rw [← hcore, Circle.exp_arg]
  refine (range_subset_iff.2 hmemK).antisymm fun x hx => ?_
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact ⟨Circle.exp s, hq.injOn_preimage_carrier (hmemK _) hx ((hcore s).trans hs)⟩

/-- A map that only fixes the great circle and throws everything else onto one point has the
circle as preimage of the knot, but it is no branched cover, so there is no surgery along it. -/
theorem not_collapse
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : q ∉ SphereTube.greatCircle.carrier)
    [DecidablePred (· ∈ SphereTube.greatCircle.carrier)]
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) UnknotSurgery.Carrier} :
    ¬ IsZeroSurgeryOfLift SphereTube.greatCircle o
      (SphereTube.greatCircle.carrier.piecewise id (fun _ => q)) oN := by
  rintro ⟨⟨n, -, h⟩, -⟩
  have hx : SphereTube.greatCircle 0 0 ∈ SphereTube.greatCircle.carrier :=
    mem_iUnion.2 ⟨0, 0, rfl⟩
  have hsub : SphereTube.greatCircle.carrier.piecewise id (fun _ => q) ⁻¹'
      SphereTube.greatCircle.carrierᶜ ⊆
        SphereTube.greatCircle.carrier.piecewise id (fun _ => q) ⁻¹' {q} := fun y hy => by
    by_cases hyK : y ∈ SphereTube.greatCircle.carrier
    · exact absurd hyK (by simpa [Set.piecewise_eq_of_mem _ _ _ hyK] using hy)
    · simp [Set.piecewise_eq_of_notMem _ _ _ hyK]
  have := (isClosed_singleton.preimage h.1.continuous).closure_subset_iff.2 hsub
    (mem_closure_preimage_compl h (SphereTube.greatCircle 0 0))
  rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hx, mem_singleton_iff] at this
  exact hq (this ▸ hx)

/-- The longitude bounds a disc in the surgered manifold. -/
theorem longitude_bounds_disc (h : IsLiftMeridian K o p oN f μ) :
    ∃ (γ : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ))) (c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 2)
      (D : C(closedBall (0 : ℂ) 1, N)),
      singularChainBoundary _ 2 c = Finsupp.single (circleSimplex γ) 1 ∧
        ∀ u : Circle, D ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ = f (γ u) := by
  obtain ⟨-, ν, ψ, γm, ⟨-, -, -, -, γ, c, hγ, hc⟩, ⟨-, -, -, ν', hν', -, -, hglue⟩, hf, -⟩ := h
  have hmem : ∀ z : closedBall (0 : ℂ) 1, (((2⁻¹ : ℝ) : ℂ) * z, (1 : Circle)) ∈ ν'.source :=
    fun z => by
      have := mem_closedBall_zero_iff.1 z.2
      simp [hν']
      linarith
  refine ⟨γ, c, ⟨fun z => ν' (((2⁻¹ : ℝ) : ℂ) * z, 1),
    ν'.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) hmem⟩, hc, fun u => ?_⟩
  have h := hglue u 1 2⁻¹ (by norm_num)
  simp only [Complex.real_smul, Circle.coe_one, mul_one] at h
  rw [hf, hγ]
  simpa using h.symm

/-- The smooth double cover of the sphere branched along the great circle has `S¹ × S²` as zero
surgery along the lift, with meridian of degree one. -/
theorem exists_double_cover :
    ∃ (oN : Manifold.Orientation (𝓡 3) UnknotSurgery.Carrier)
      (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of UnknotSurgery.Carrier)),
      IsSmoothCyclicBranchedCover 2 SphereTube.greatCircle (Manifold.sphereOrientation 3)
          BranchedCover.sphereSq ∧
        IsLiftMeridian SphereTube.greatCircle (Manifold.sphereOrientation 3)
          BranchedCover.sphereSq oN (UnknotSurgery.inclusion.comp UnknotSurgery.sphereSqSame) μ ∧
        windingNumber UnknotSurgery.angle μ = 1 := by
  obtain ⟨oN, h⟩ :=
    UnknotSurgery.exists_isLiftMeridian_sphereSq isSmoothCyclicBranchedCover_two_sphereSq
  exact ⟨oN, _, isSmoothCyclicBranchedCover_two_sphereSq, h,
    UnknotSurgery.windingNumber_angle_meridian⟩

/-- The framing needs the lift to be null-homologous: every cocycle of `M` vanishes on it. -/
theorem lift_null_homologous {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}
    (h : IsZeroFramedTube K o p ν) :
    ∃ δ : C(Circle, M), (∀ s : ℝ, p (δ (Circle.exp s)) = K 0 s) ∧
      ∀ θ ∈ singularCocyclesB ℤ M ℤ 1, θ (circleSimplex δ) = 0 := by
  obtain ⟨hν, hcore, -, -, γ, c, hγ, hc⟩ := h
  have hmem : ∀ q : unitInterval × Circle,
      ((q.2, (q.1 : ℂ) * (2 : ℂ)⁻¹) : Circle × ℂ) ∈ ν.source := fun q => by
    rw [hν]
    refine ⟨mem_univ _, ?_⟩
    simp [abs_of_nonneg q.1.2.1]
    linarith [q.1.2.2]
  let H : C(unitInterval × Circle, M) :=
    ⟨fun q => ν (q.2, (q.1 : ℂ) * (2 : ℂ)⁻¹),
      ν.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) hmem⟩
  refine ⟨homotopySlice H 0, fun s => ?_, fun θ hθ => ?_⟩
  · simpa [homotopySlice, H] using hcore s
  let σ := circleSimplex (ContinuousMap.id Circle)
  have hθ0 : ∀ w : singularChain M 2,
      Finsupp.linearCombination ℤ θ (singularChainBoundary M 2 w) = 0 := fun w => by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ) 1 θ w, mem_singularCocycles.1 hθ]
    simp
  have hslice : ∀ t, singularChainPush 1 (homotopySlice H t) (Finsupp.single σ 1) =
      Finsupp.single (circleSimplex (homotopySlice H t)) 1 := fun t =>
    (singularChainPush_single _ _ _ _).trans rfl
  have h1 : Finsupp.linearCombination ℤ θ
      (singularChainPush 1 (homotopySlice H 1) (Finsupp.single σ 1)) = 0 := by
    have e : singularChainPush 1 (homotopySlice H 1) (Finsupp.single σ 1) =
        singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
          (singularChainBoundary _ 2 c) := by
      rw [hc, hslice, singularChainPush_single, show homotopySlice H 1 =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)).comp γ from
          ContinuousMap.ext fun u => by simpa [homotopySlice, H] using (hγ u).symm]
      rfl
    rw [e]
    erw [← singularChainBoundary_singularChainPush, hθ0]
  have hp := congrArg (Finsupp.linearCombination ℤ θ)
    (singularChainBoundary_prismOperator_succ H 0 (Finsupp.single σ 1))
  rw [hθ0, UnknotSurgery.singularChainBoundary_single_of_loop (ContinuousMap.id Circle) σ
    fun _ => rfl, map_zero, sub_zero, map_sub, h1, zero_sub, eq_comm, neg_eq_zero, hslice,
    Finsupp.linearCombination_single, one_smul] at hp
  exact hp


/-- **The framing is zero**: the zero surgery of the sphere along the great circle is never
simply connected, whatever tube and regluing are taken.  A framing `±1` would give the sphere. -/
theorem not_simplyConnected_greatCircle {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsZeroSurgeryOfLift SphereTube.greatCircle o id oN) : ¬ SimplyConnectedSpace N := by
  intro hN
  obtain ⟨-, ν, ψ, ⟨hν, -, -, hνoff, γ, c, hγ, hc⟩,
    hT2, -, hsrc, ν', hν', htgt, -, hglue⟩ := h
  have := hT2
  let C0 : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (id ⁻¹' SphereTube.greatCircle.carrier)ᶜ
  have hne : ∀ x : C0, UnknotSurgery.secondCoord x.1.1 ≠ 0 := fun x h0 => by
    have hx := (UnknotSurgery.mem_compl_carrier x.1).1 x.2
    have h2 : x.1.1 2 = 0 := congrArg Complex.re h0
    have h3 : x.1.1 3 = 0 := congrArg Complex.im h0
    rw [h2, h3] at hx
    norm_num at hx
  -- the angle around the great circle
  let θ : C(C0, Circle) := ⟨fun x => UnknotSurgery.unitOf (UnknotSurgery.secondCoord x.1.1),
    UnknotSurgery.contMDiffOn_unitOf.continuousOn.comp_continuous
      (UnknotSurgery.contDiff_secondCoord.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) hne⟩
  -- the new solid torus, as a periodic tube
  let T : ℝ × ℂ → N := fun q => ν' (TubeCore.discSqueeze q.2, Circle.exp q.1)
  have hmem : ∀ q : ℝ × ℂ, (TubeCore.discSqueeze q.2, Circle.exp q.1) ∈ ν'.source := fun q => by
    rw [hν']
    exact ⟨mem_ball_zero_iff.2 (TubeCore.norm_discSqueeze_lt_one _), mem_univ _⟩
  have hTc : Continuous T := ν'.contMDiffOn_toFun.continuousOn.comp_continuous
    ((TubeCore.continuous_discSqueeze.comp continuous_snd).prodMk
      (Circle.exp.continuous.comp continuous_fst)) hmem
  let sq : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := TubeCore.discSqueeze
      invFun := fun v => (1 - ‖v‖)⁻¹ • v
      source := univ
      target := ball 0 1
      map_source' := fun w _ => mem_ball_zero_iff.2 (TubeCore.norm_discSqueeze_lt_one w)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun w _ => TubeCore.discSqueeze_injective
        (TubeCore.discSqueeze_inv_smul (TubeCore.norm_discSqueeze_lt_one w))
      right_inv' := fun v hv => TubeCore.discSqueeze_inv_smul (mem_ball_zero_iff.1 hv)
      open_source := isOpen_univ
      open_target := isOpen_ball
      continuousOn_toFun := TubeCore.continuous_discSqueeze.continuousOn
      continuousOn_invFun := ((continuousOn_const.sub continuous_norm.continuousOn).inv₀
        fun v hv => (sub_pos.2 (mem_ball_zero_iff.1 hv)).ne').smul continuousOn_id }
  have hTo : IsOpenMap T := by
    intro S hS
    have h1 : IsOpen ((fun q : ℝ × ℂ => (TubeCore.discSqueeze q.2, Circle.exp q.1)) '' S) := by
      have hsq : IsOpenMap sq := fun V hV => sq.isOpen_image_of_subset_source hV (subset_univ _)
      exact ((hsq.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
        (Homeomorph.prodComm ℝ ℂ).isOpenMap) S hS
    rw [show T '' S = ν' '' ((fun q : ℝ × ℂ => (TubeCore.discSqueeze q.2, Circle.exp q.1)) '' S)
      from by rw [image_image]]
    exact ν'.toOpenPartialHomeomorph.isOpen_image_of_subset_source h1
      (image_subset_iff.2 fun q _ => hmem q)
  have hper : ∀ s w, T (s + 2 * Real.pi, w) = T (s, w) := fun s w => by simp [T]
  have hinj : ∀ s s' w w', T (s, w) = T (s', w') →
      w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi) := by
    intro s s' w w' he
    have he' := Prod.ext_iff.1 (ν'.injOn (hmem (s, w)) (hmem (s', w')) he)
    refine ⟨TubeCore.discSqueeze_injective he'.1, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he'.2
    exact ⟨k, by simp only at hk; linarith⟩
  have hcore : (range fun s : ℝ => T (s, 0))ᶜ = ψ.target := by
    rw [htgt]
    congr 1
    ext q
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(0, Circle.exp s), ⟨rfl, mem_univ _⟩, by simp [T, TubeCore.discSqueeze]⟩
    · rintro ⟨⟨w, v⟩, ⟨hw, -⟩, rfl⟩
      rw [mem_singleton_iff] at hw
      subst hw
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      exact ⟨s, by simp [T, TubeCore.discSqueeze]⟩
  have hcl : IsClosed (range fun s : ℝ => T (s, 0)) := by
    rw [← isOpen_compl_iff, hcore]
    exact ψ.open_target
  have hC0 : IsPathConnected C0 := by
    have he : C0 = Sphere3.greatCircleᶜ := by
      ext x
      refine (UnknotSurgery.mem_compl_carrier x).trans ⟨fun hx h0 => ?_,
        fun hx => Sphere3.sq_add_sq_pos_of_notMem hx⟩
      rw [h0.1, h0.2] at hx
      norm_num at hx
    rw [he]
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hpc : IsPathConnected (range fun s : ℝ => T (s, 0))ᶜ := by
    rw [hcore, ← ψ.toPartialEquiv.image_source_eq_target]
    have hC0' : IsPathConnected ψ.source := by rw [hsrc]; exact hC0
    exact hC0'.image' ψ.contMDiffOn_toFun.continuousOn
  let A : Set N := (range fun s : ℝ => T (s, 0))ᶜ
  have hAt : ∀ y : A, y.1 ∈ ψ.target := fun y => hcore.subset y.2
  let back : C(A, C0) := ⟨fun y => ⟨ψ.symm y.1, hsrc.subset (ψ.map_target (hAt y))⟩,
    (ψ.symm.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      hAt).subtype_mk _⟩
  have hlong : ∀ u : Circle, T (0, u) = ψ (γ u).1 := fun u => by
    have hg := hglue u 1 2⁻¹ (by norm_num)
    simp only [T, Circle.exp_zero]
    rw [hγ]
    simp only [Complex.real_smul, Circle.coe_one, mul_one] at hg
    push_cast at hg
    rw [hg, TubeCore.discSqueeze, Circle.norm_coe, Complex.real_smul]
    norm_num
  have hA : ∀ u : Circle, T (0, u) ∈ A := fun u => by
    change _ ∈ (range fun s : ℝ => T (s, 0))ᶜ
    rw [hcore, hlong]
    exact ψ.map_source (hsrc.symm ▸ (γ u).2)
  let loopA : C(Circle, A) := ⟨fun u => ⟨T (0, u), hA u⟩,
    (hTc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let lp : Path (loopA 1) (loopA 1) :=
    { toFun := fun t => loopA (Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let θA : C(A, Circle) := θ.comp back
  let φ : FundamentalGroup A (loopA 1) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (θA (loopA 1))).toMonoidHom.comp
      (FundamentalGroup.map θA (loopA 1))
  have hθγ : ∀ u, θA (loopA u) = θ (γ u) := fun u => by
    refine congrArg θ (Subtype.ext ?_)
    change ψ.symm (T (0, u)) = _
    rw [hlong]
    exact ψ.left_inv (hsrc.symm ▸ (γ u).2)
  have hφ : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) = 1 := by
    change Circle.fundamentalGroupEquiv _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lp.map θA.continuous))) = 1
    have hval : circleCochain ℤ 1 (SingularSimplex.ofPath (lp.map θA.continuous)) = 0 := by
      have hw := linearCombination_singularCoboundary_eq (R := ℤ) (A := ℤ) 1
        (circleCochain ℤ 1) (singularChainPush 2 θ c)
      rw [mem_singularCocycles.1 (show circleCochain ℤ 1 ∈ singularCocyclesB ℤ Circle ℤ 1 by
        rw [singularCocycles_one_eq]; exact circleCochain_mem_oneCocycles ℤ 1),
        singularChainBoundary_singularChainPush, hc, singularChainPush_single,
        Finsupp.linearCombination_single, one_smul] at hw
      rw [show SingularSimplex.ofPath (lp.map θA.continuous) =
          singularSimplexMap 1 θ (circleSimplex γ) from SingularSimplex.ext_toMap fun s => by
        rw [SingularSimplex.toMap_ofPath, toMap_singularSimplexMap]
        exact hθγ _, ← hw]
      simp
    rw [circleCochain_ofPath, smul_eq_mul, mul_one] at hval
    exact Multiplicative.toAdd.injective hval
  obtain ⟨Ψ, hΨ⟩ := FundamentalGroup.exists_monoidHom_comp_map_eq_of_tube hTc hTo hper hinj hcl
    hpc lp (fun t => by
      change T (0, _) = T (0, _)
      simp [Circle.coe_exp]) φ hφ
  have htriv : ∀ α, FundamentalGroup.map θA (loopA 1) α = 1 := fun α => by
    refine (MulEquiv.map_eq_one_iff (Circle.fundamentalGroupEquiv (θA (loopA 1)))).1 ?_
    have h' := DFunLike.congr_fun hΨ α
    rw [MonoidHom.comp_apply, Subsingleton.elim (FundamentalGroup.map _ _ α) 1, map_one] at h'
    exact h'.symm
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1 hpc
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyPathConnectedSpace A :=
    (show IsOpen A from isOpen_compl_iff.2 hcl).locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one θA (loopA 1) htriv
  -- the meridian winds once, so no such lift exists
  have hmer : ∀ v : Circle, ψ (UnknotSurgery.meridian v).1 ∈ A := fun v => by
    change _ ∈ (range fun s : ℝ => T (s, 0))ᶜ
    rw [hcore]
    exact ψ.map_source (hsrc.symm ▸ (UnknotSurgery.meridian v).2)
  have hθm : ∀ v, θ (UnknotSurgery.meridian v) = v := fun v => by
    change UnknotSurgery.unitOf (UnknotSurgery.secondCoord
      (Surgery.Unknot.tubeFun 1 ((2 : ℂ)⁻¹ * v)).1) = v
    apply Circle.ext
    have hp := inv_pos.2 (Surgery.Unknot.hyp_pos ((2 : ℂ)⁻¹ * v))
    rw [(UnknotSurgery.coords_tubeFun 1 _).2,
      UnknotSurgery.coe_unitOf (mul_ne_zero (Complex.ofReal_ne_zero.2 hp.ne')
        (mul_ne_zero (by norm_num) (Circle.coe_ne_zero v)))]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_two,
      Circle.norm_coe, abs_of_pos (Surgery.Unknot.hyp_pos _)]
    push_cast
    field_simp
    exact div_self (Complex.ofReal_ne_zero.2 (Surgery.Unknot.hyp_pos _).ne')
  let G : C(Circle, ℝ) := F.comp ⟨fun v => ⟨_, hmer v⟩,
    (ψ.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_subtype_val.comp UnknotSurgery.meridian.continuous)
      fun v => hsrc.symm ▸ (UnknotSurgery.meridian v).2).subtype_mk _⟩
  have hG : ∀ v, Circle.exp (G v) = v := fun v => by
    refine (hF _).trans ?_
    refine (congrArg θ (Subtype.ext ?_)).trans (hθm v)
    exact ψ.left_inv (hsrc.symm ▸ (UnknotSurgery.meridian v).2)
  have hone := Circle.map_eq_one_of_lift (ContinuousMap.id Circle) G hG (Circle.exp 0)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))
  have h1 := Circle.fundamentalGroupEquiv_loop 0 1
  have hid : FundamentalGroup.map (ContinuousMap.id Circle) (Circle.exp 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) := rfl
  rw [hid] at hone
  have h2 : Multiplicative.ofAdd (1 : ℤ) = 1 := h1.symm.trans
    ((congrArg (Circle.fundamentalGroupEquiv (Circle.exp 0)) hone).trans (MulEquiv.map_one _))
  exact one_ne_zero (ofAdd_eq_one.1 h2)

/-- The sphere is no zero surgery along the great circle, by any tube and regluing. -/
theorem not_sphere_greatCircle
    {o o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    ¬ IsZeroSurgeryOfLift SphereTube.greatCircle o id o' := fun h =>
  not_simplyConnected_greatCircle h
    (EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num))

end IsZeroSurgeryOfLift

end

end Knot
