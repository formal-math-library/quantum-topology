/-
The arcs and the loops of a smooth curve in the disc.
-/
import Canon.Lemmas.BarNatan.Underlying.Extension
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation
import Canon.Lemmas.Topology.CircleReflection
import Mathlib.Topology.Separation.Connected

/-!
# Arcs and loops in the disc

A connected compact smooth curve in the closed unit disc, transverse to the circle, is an arc with
two ends on the circle or a closed loop off the circle.  The curve is continued beyond the disc;
two copies of its part in the disc of radius `2`, glued along their ends, are a closed curve, so a
circle, and exchanging the copies is a reflection of this circle.

## Main results

* `BarNatan.Underlying.exists_ends`: an arc has two ends and is contractible.
* `BarNatan.Underlying.nonempty_homeomorph_circle_of_disjoint`: the other curves are circles.
-/

open Set Metric Topology Function Module
open scoped ContDiff Manifold

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

/-- A compact connected submersive level set of dimension one is a circle. -/
theorem nonempty_homeomorph_circle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set E} {G : E → F} (h : Manifold.IsSubmersiveLevelSet S G)
    (hE : finrank ℝ E = 1 + finrank ℝ F) (hc : IsCompact S) (hS : IsConnected S) :
    Nonempty (Circle ≃ₜ S) := by
  let _ := h.chartedSpace hE
  have := h.isManifold hE
  have := isCompact_iff_compactSpace.1 hc
  have := isConnected_iff_connectedSpace.1 hS
  have : IsManifold (𝓡 1) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := h.nonempty_orientation hE
  obtain ⟨φ, -⟩ := Manifold.exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin o
  exact ⟨φ.toHomeomorph⟩

variable {S : Set ℂ}

/-- Two copies of the part of the continued curve in the disc of radius `2`, glued along the
ends. -/
def double (S : Set ℂ) : Set (ℂ × ℝ) := {p | shrink p.1 ∈ S ∧ ‖p.1‖ ^ 2 + p.2 ^ 2 = 4}

/-- The double of a smooth curve is a smooth closed curve. -/
theorem exists_isSubmersiveLevelSet_double (hS : IsNeatCurve S) (hc : IsClosed S) :
    ∃ G : ℂ × ℝ → ℝ × ℝ, Manifold.IsSubmersiveLevelSet (double S) G := by
  obtain ⟨g, hg⟩ := (isHypersurface_preimage_shrink hS).exists_isSubmersiveLevelSet
    (hc.preimage contDiff_shrink.continuous)
  refine ⟨fun p => (g p.1, ‖p.1‖ ^ 2 + p.2 ^ 2 - 4), fun p => ?_, ?_, fun p hp => ?_⟩
  · rw [Prod.mk_eq_zero, ← hg.mem_iff, sub_eq_zero]
    exact Iff.rfl
  · exact (hg.contDiff.comp contDiff_fst).prodMk
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2)).sub contDiff_const)
  have d1 : HasFDerivAt g (fderiv ℝ g p.1) p.1 :=
    (hg.contDiff.differentiable (by simp) _).hasFDerivAt
  have hd : HasFDerivAt (fun p : ℂ × ℝ => (g p.1, ‖p.1‖ ^ 2 + p.2 ^ 2 - 4)) _ p :=
    (d1.comp p hasFDerivAt_fst).prodMk
    ((((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst).add
      (hasFDerivAt_snd.pow 2)).sub_const 4)
  -- at the ends the curve goes on along a ray
  have h0 : p.2 = 0 → fderiv ℝ g p.1 p.1 = 0 := fun h => by
    have hn : ‖p.1‖ = 2 := by
      have h1 := hp.2
      rw [h] at h1
      nlinarith [norm_nonneg p.1]
    have h1 : HasDerivAt (fun s : ℝ => g (s • p.1)) (fderiv ℝ g p.1 p.1) 1 := by
      have h2 : HasDerivAt (fun s : ℝ => s • p.1) p.1 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const p.1
      exact HasFDerivAt.comp_hasDerivAt (x := (1 : ℝ)) (l := g) (l' := fderiv ℝ g p.1)
        (f := fun s : ℝ => s • p.1) (by simpa using d1) h2
    refine (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ h1.hasDerivWithinAt
      ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr_of_mem (fun s hs => ?_) self_mem_Ici)
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have h3 : ‖s • p.1‖ = s * 2 := by rw [norm_smul, hn, Real.norm_of_nonneg hs0.le]
    refine (hg.mem_iff _).1 (mem_preimage.2 (mem_of_eq_of_mem ?_ hp.1))
    rw [shrink_of_ge (by rw [h3]; linarith [mem_Ici.1 hs]), shrink_of_ge hn.ge, h3, hn, smul_smul]
    congr 1
    field_simp
  rw [hd.fderiv]
  rintro ⟨a, b⟩
  obtain ⟨u, hu⟩ := hg.surjective_fderiv p.1 hp.1 a
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_apply, innerSL_apply_apply, Prod.mk.injEq, nsmul_eq_mul, smul_eq_mul]
  by_cases h : p.2 = 0
  · have h1 : ‖p.1‖ ^ 2 = 4 := by
      have h1 := hp.2
      rw [h] at h1
      linarith
    refine ⟨(u + ((b - 2 * inner ℝ p.1 u) / 8) • p.1, 0), ?_, ?_⟩
    · rw [map_add, map_smul, h0 h, smul_zero, add_zero, hu]
    · rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h1]
      push_cast
      ring
  · refine ⟨(u, (b - 2 * inner ℝ p.1 u) / (2 * p.2)), hu, ?_⟩
    push_cast
    field_simp
    ring

/-- **An arc has two ends**, and it is mapped injectively into the line. -/
theorem exists_ends_injective_real {K : Set ℂ} (hn : IsNeatCurve K) (hc : IsCompact K)
    (hK : IsConnected K) (hb : K ⊆ closedBall 0 1) (hf : (K ∩ sphere 0 1).Finite)
    (hne : (K ∩ sphere 0 1).Nonempty) :
    (∃ p q, p ≠ q ∧ K ∩ sphere 0 1 = {p, q}) ∧ ∃ θ : C(K, ℝ), Injective θ := by
  obtain ⟨s, hs, hsf⟩ := isCollapse_shrink.exists_section
  rw [range_shrink] at hs
  have hsK : ∀ y ∈ K, ‖s y‖ ≤ 2 ∧ shrink (s y) = y := fun y hy => by
    obtain ⟨z, -, rfl⟩ := exists_shrink_eq (mem_closedBall_zero_iff.1 (hb hy))
    exact ⟨mem_closedBall_zero_iff.1 (hsf z).1, (hsf z).2⟩
  have hsz : ∀ z, ‖z‖ ≤ 2 → s (shrink z) = z := fun z hz =>
    shrink_injOn (hsf z).1 (mem_closedBall_zero_iff.2 hz) (hsf z).2
  have h2 : ∀ z, ‖z‖ ≤ 2 → (‖shrink z‖ = 1 ↔ ‖z‖ = 2) := fun z hz =>
    ⟨fun h => hz.eq_of_not_lt fun h' => (norm_shrink_lt_one h').ne h, fun h => by
      rw [norm_shrink, radialStep_of_ge h.ge]
      ring⟩
  -- the two copies of the curve
  let e : ℝ → ℂ → ℂ × ℝ := fun c y => (s y, c * √(4 - ‖s y‖ ^ 2))
  have hec : ∀ c, ContinuousOn (e c) K := fun c => by
    have := hs.mono hb
    fun_prop
  have he : ∀ c, c ^ 2 = 1 → ∀ y ∈ K, e c y ∈ double K := fun c h y hy => by
    refine ⟨mem_of_eq_of_mem (hsK y hy).2 hy, ?_⟩
    have : ‖s y‖ ^ 2 ≤ 4 := by nlinarith [(hsK y hy).1, norm_nonneg (s y)]
    rw [mul_pow, h, one_mul, Real.sq_sqrt (by linarith)]
    ring
  have hD : double K = e 1 '' K ∪ e (-1) '' K := by
    refine Subset.antisymm (fun q hq => ?_) (union_subset ?_ ?_)
    · have hq2 : ‖q.1‖ ≤ 2 := by nlinarith [hq.2, sq_nonneg q.2, norm_nonneg q.1]
      have h4 : 4 - ‖q.1‖ ^ 2 = q.2 ^ 2 := by linarith [hq.2]
      rcases le_total 0 q.2 with h | h
      · refine Or.inl ⟨_, hq.1, Prod.ext (hsz _ hq2) ?_⟩
        simp [e, hsz _ hq2, h4, Real.sqrt_sq_eq_abs, abs_of_nonneg h]
      · refine Or.inr ⟨_, hq.1, Prod.ext (hsz _ hq2) ?_⟩
        simp [e, hsz _ hq2, h4, Real.sqrt_sq_eq_abs, abs_of_nonpos h]
    · rintro _ ⟨y, hy, rfl⟩
      exact he _ (by norm_num) y hy
    · rintro _ ⟨y, hy, rfl⟩
      exact he _ (by norm_num) y hy
  have he0 : ∀ c, ∀ y ∈ K, ‖y‖ = 1 → e c y = (s y, 0) := fun c y hy h => by
    have : ‖s y‖ = 2 := (h2 _ (hsK y hy).1).1 (by rwa [(hsK y hy).2])
    norm_num [e, this]
  obtain ⟨p, hpK, hp⟩ := hne
  rw [mem_sphere_zero_iff_norm] at hp
  have hDc : IsConnected (double K) := by
    rw [hD]
    refine IsConnected.union ⟨(s p, 0), ⟨p, hpK, he0 _ p hpK hp⟩, p, hpK, he0 _ p hpK hp⟩
      (hK.image _ (hec _)) (hK.image _ (hec _))
  have hDk : IsCompact (double K) := by
    rw [hD]
    exact (hc.image_of_continuousOn (hec _)).union (hc.image_of_continuousOn (hec _))
  obtain ⟨G, hG⟩ := exists_isSubmersiveLevelSet_double hn hc.isClosed
  obtain ⟨φ⟩ := nonempty_homeomorph_circle hG (by simp) hDk hDc
  have hle : ∀ z, ‖(φ z : ℂ × ℝ).1‖ ≤ 2 := fun z => by
    nlinarith [(φ z).2.2, sq_nonneg (φ z : ℂ × ℝ).2, norm_nonneg (φ z : ℂ × ℝ).1]
  have h0 : ∀ z, (φ z : ℂ × ℝ).2 = 0 → ‖(φ z : ℂ × ℝ).1‖ = 2 := fun z h => by
    have h1 := (φ z).2.2
    rw [h] at h1
    nlinarith [norm_nonneg (φ z : ℂ × ℝ).1]
  -- the copies are exchanged
  have hm : ∀ z, ((φ z : ℂ × ℝ).1, -(φ z : ℂ × ℝ).2) ∈ double K := fun z =>
    ⟨(φ z).2.1, (congrArg (_ + ·) (neg_sq _)).trans (φ z).2.2⟩
  let σ : Circle → Circle := fun z => φ.symm ⟨_, hm z⟩
  have hσ : ∀ z, (φ (σ z) : ℂ × ℝ) = ((φ z : ℂ × ℝ).1, -(φ z : ℂ × ℝ).2) := fun z =>
    congrArg Subtype.val (φ.apply_symm_apply _)
  have hfix : ∀ z, σ z = z ↔ (φ z : ℂ × ℝ).2 = 0 := fun z => by
    rw [← φ.injective.eq_iff, Subtype.ext_iff, hσ, Prod.ext_iff, and_iff_right rfl]
    exact neg_eq_iff_add_eq_zero.trans (by rw [← two_mul, mul_eq_zero_iff_left two_ne_zero])
  have hi : Involutive σ := fun z => φ.injective (Subtype.ext (by simp [hσ]))
  have hσc : Continuous σ := φ.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hend : ∀ z, (φ z : ℂ × ℝ).2 = 0 → shrink (φ z : ℂ × ℝ).1 ∈ K ∩ sphere 0 1 := fun z h =>
    ⟨(φ z).2.1, mem_sphere_zero_iff_norm.2 ((h2 _ (hle z)).2 (h0 z h))⟩
  have hinj : ∀ z w, (φ z : ℂ × ℝ).2 = (φ w : ℂ × ℝ).2 →
      shrink (φ z : ℂ × ℝ).1 = shrink (φ w : ℂ × ℝ).1 → z = w := fun z w h h' =>
    φ.injective (Subtype.ext (Prod.ext (shrink_injOn (mem_closedBall_zero_iff.2 (hle z))
      (mem_closedBall_zero_iff.2 (hle w)) h') h))
  have hpre : ∀ r ∈ K, ‖r‖ = 1 → ∃ z, (φ z : ℂ × ℝ) = (s r, 0) := fun r hr h =>
    ⟨φ.symm ⟨(s r, 0), he0 1 r hr h ▸ he 1 (by norm_num) r hr⟩,
      congrArg Subtype.val (φ.apply_symm_apply _)⟩
  obtain ⟨a, ha⟩ := hpre p hpK hp
  obtain ⟨b, hb0⟩ : ∃ b, (φ b : ℂ × ℝ).2 ≠ 0 := by
    by_contra! h
    have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at h'⟩
    have : Infinite Circle := PreconnectedSpace.infinite
    have := hf.to_subtype
    exact not_injective_infinite_finite
      (fun z => (⟨shrink (φ z : ℂ × ℝ).1, hend z (h z)⟩ : ↥(K ∩ sphere 0 1)))
      fun z w h' => hinj z w ((h z).trans (h w).symm) (congrArg Subtype.val h')
  obtain ⟨c, hca, hfx⟩ := Circle.exists_fixed_pair hσc hi ((hfix a).2 (by rw [ha]))
    (mt (hfix b).1 hb0)
  have hc0 := (hfix c).1 ((hfx c).2 (Or.inr rfl))
  have hsp : shrink (φ a : ℂ × ℝ).1 = p := by rw [ha, (hsK p hpK).2]
  constructor
  · refine ⟨p, shrink (φ c : ℂ × ℝ).1, fun h => hca (hinj c a (by rw [hc0, ha]) (by rw [hsp, h])),
      Subset.antisymm (fun r hr => ?_) (insert_subset ⟨hpK, by simpa⟩
        (singleton_subset_iff.2 (hend c hc0)))⟩
    obtain ⟨z, hz⟩ := hpre r hr.1 (mem_sphere_zero_iff_norm.1 hr.2)
    have hzr : shrink (φ z : ℂ × ℝ).1 = r := by rw [hz, (hsK r hr.1).2]
    rcases (hfx z).1 ((hfix z).2 (by rw [hz])) with rfl | rfl
    · exact Or.inl (hzr.symm.trans hsp)
    · exact Or.inr hzr.symm
  -- one copy is a proper part of the circle
  obtain ⟨b, hb0⟩ : ∃ b, (φ b : ℂ × ℝ).2 < 0 := by
    rcases hb0.lt_or_gt with h | h
    · exact ⟨b, h⟩
    · exact ⟨σ b, by rw [hσ]; exact neg_lt_zero.2 h⟩
  let γ : C(K, Circle) := ⟨fun y => φ.symm ⟨e 1 y, he 1 (by norm_num) y y.2⟩,
    φ.symm.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 (hec 1)).subtype_mk _)⟩
  have hγ : ∀ y, (φ (γ y) : ℂ × ℝ) = e 1 y := fun y => congrArg Subtype.val (φ.apply_symm_apply _)
  refine Circle.exists_injective_real (γ := γ) (fun y y' h => Subtype.ext ?_) (a := b) fun y h => ?_
  · have h1 := congrArg Prod.fst ((hγ y).symm.trans ((congrArg (fun z => (φ z : ℂ × ℝ)) h).trans
      (hγ y')))
    rw [← (hsK y y.2).2, ← (hsK y' y'.2).2]
    exact congrArg shrink h1
  · have h1 := congrArg Prod.snd (hγ y)
    rw [h] at h1
    have h3 : 0 ≤ 1 * √(4 - ‖s y‖ ^ 2) := by positivity
    exact hb0.not_ge (h1.symm ▸ h3)

/-- **An arc has two ends**, and it is contractible. -/
theorem exists_ends {K : Set ℂ} (hn : IsNeatCurve K) (hc : IsCompact K) (hK : IsConnected K)
    (hb : K ⊆ closedBall 0 1) (hf : (K ∩ sphere 0 1).Finite) (hne : (K ∩ sphere 0 1).Nonempty) :
    (∃ p q, p ≠ q ∧ K ∩ sphere 0 1 = {p, q}) ∧ ContractibleSpace K := by
  obtain ⟨h, θ, hθ⟩ := exists_ends_injective_real hn hc hK hb hf hne
  have := isCompact_iff_compactSpace.1 hc
  have := isConnected_iff_connectedSpace.1 hK
  exact ⟨h, Circle.contractibleSpace_of_injective hθ⟩

/-- A curve off the circle is a circle. -/
theorem nonempty_homeomorph_circle_of_disjoint {K : Set ℂ} (hn : IsNeatCurve K) (hc : IsCompact K)
    (hK : IsConnected K) (hb : K ⊆ closedBall 0 1) (hd : Disjoint K (sphere 0 1)) :
    Nonempty (Circle ≃ₜ ↥(shrink ⁻¹' K)) := by
  have h2 : shrink ⁻¹' K ⊆ closedBall 0 2 := fun z hz => mem_closedBall_zero_iff.2 <|
    le_of_not_gt fun h => disjoint_left.1 hd hz (mem_sphere_zero_iff_norm.2 (by
      rw [norm_shrink, radialStep_of_ge h.le]
      ring))
  have hcl := hc.isClosed.preimage contDiff_shrink.continuous
  obtain ⟨g, hg⟩ := (isHypersurface_preimage_shrink hn).exists_isSubmersiveLevelSet hcl
  rw [← range_shrink] at hb
  have h3 := isCollapse_shrink.isPreconnected_preimage_inter convex_univ (subset_univ _) hb
    hK.isPreconnected
  refine nonempty_homeomorph_circle hg (by simp) ((isCompact_closedBall _ _).of_isClosed_subset
    hcl h2) ⟨?_, by rwa [inter_univ] at h3⟩
  obtain ⟨y, hy⟩ := hK.nonempty
  obtain ⟨z, rfl⟩ := hb hy
  exact ⟨z, hy⟩

end BarNatan.Underlying

end
