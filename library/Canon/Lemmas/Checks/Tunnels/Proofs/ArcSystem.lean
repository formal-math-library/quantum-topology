/-
Smooth arcs attached to a knot, possibly tangent to it at their ends.
-/
import Canon.Lemmas.Checks.Tunnels.Proofs.TangentCurve

/-!
# Smooth arcs which are tangent to a knot

The ends of smooth arcs attached to a knot are made transverse to it one after the other, by
homeomorphisms which fix the knot and are smooth off it.

## Main definitions and results

* `Checks.Tunnels.IsTransverseAt K f b`: the arc `f` is not tangent to the knot at its end `b`.
* `Checks.Tunnels.IsArcSystem.exists_isSmoothSystem`: the homeomorphism that makes all arcs
  transverse to the knot.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace Checks.Tunnels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The parameter of an arc, counted from one of its ends. -/
def fromEnd (b : Bool) (u : ℝ) : ℝ := if b then 1 - u else u

/-- It is an involution. -/
theorem fromEnd_fromEnd (b : Bool) (u : ℝ) : fromEnd b (fromEnd b u) = u := by
  cases b <;> simp [fromEnd]

/-- It is smooth. -/
theorem contDiff_fromEnd (b : Bool) : ContDiff ℝ ∞ (fromEnd b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The velocity of a curve, counted from one of the ends of the interval. -/
theorem mfderivWithin_apply_one_of_eventuallyEq {f F : ℝ → M} {b : Bool} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hF : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) F (fromEnd b s))
    (h : f =ᶠ[𝓝[Icc 0 1] s] F ∘ fromEnd b) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) f (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      (if b then -1 else 1 : ℝ) •
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) F (fromEnd b s) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  have h1 : HasDerivAt (fromEnd b) (if b then -1 else 1) s := by
    cases b
    · exact hasDerivAt_id s
    · exact (hasDerivAt_id s).const_sub 1
  have h2 := (hF.hasMFDerivAt.comp s h1.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
    (s := Icc 0 1) |>.congr_of_eventuallyEq h (h.self_of_nhdsWithin hs)
  rw [h2.mfderivWithin (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt]
  have h3 := (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) F (fromEnd b s)).map_smul (if b then -1 else 1 : ℝ) (1 : ℝ)
  refine Eq.trans ?_ h3
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) F (fromEnd b s)) (mul_comm (1 : ℝ) _)

/-- The ends lie in the interval. -/
theorem fromEnd_zero_mem (b : Bool) : fromEnd b 0 ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [fromEnd]

/-- Every end of the interval is the parameter zero, counted from it. -/
theorem exists_eq_fromEnd {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) : ∃ b, s = fromEnd b 0 := by
  rcases hs with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, (sub_zero 1).symm⟩

variable {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {τ : Fin t → ℝ → M}

/-- The arc `f` is not tangent to the knot `K` at its end `b`. -/
def IsTransverseAt (K : Knot.Link (𝓡 3) M 1) (f : ℝ → M) (b : Bool) : Prop :=
  ∀ a c : ℝ, K 0 a = f (fromEnd b 0) →
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) f (Icc 0 1) (fromEnd b 0) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- Tangency in terms of a smooth extension of the arc. -/
theorem isTransverseAt_iff {f F : ℝ → M} {b : Bool} (hF : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) F 0)
    (h : f =ᶠ[𝓝[Icc 0 1] (fromEnd b 0)] F ∘ fromEnd b) :
    IsTransverseAt K f b ↔ ∀ a c : ℝ, K 0 a = F 0 →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
        c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  have h0 : fromEnd b (fromEnd b 0) = 0 := fromEnd_fromEnd b 0
  have h1 : f (fromEnd b 0) = F 0 := by
    rw [h.self_of_nhdsWithin (fromEnd_zero_mem b), comp_apply, h0]
  have h2 := mfderivWithin_apply_one_of_eventuallyEq (fromEnd_zero_mem b) (h0.symm ▸ hF) h
  rw [h0] at h2
  have h3 : (if b then -1 else 1 : ℝ) * (if b then -1 else 1) = 1 := by cases b <;> norm_num
  have h4 : ∀ (u v w : EuclideanSpace ℝ (Fin 3)) (ε c : ℝ), ε * ε = 1 → u = ε • v →
      (v = c • w → u = (ε * c) • w) ∧ (u = c • w → v = (ε * c) • w) := fun u v w ε c hε h =>
    ⟨fun h' => by rw [h, h', smul_smul],
      fun h' => by rw [mul_smul, ← h', h, smul_smul, hε, one_smul]⟩
  exact forall_congr' fun a => ⟨fun h c ha hc => h _ (ha.trans h1.symm) ((h4 _ _ _ _ c h3 h2).1 hc),
    fun h c ha hc => h _ (ha.trans h1) ((h4 _ _ _ _ c h3 h2).2 hc)⟩

/-- Arcs which are moved by a homeomorphism that is smooth off the knot. -/
theorem IsArcSystem.comp (h : IsArcSystem K τ) (g : M ≃ₜ M) (hgK : ∀ s, g (K 0 s) = K 0 s)
    (hg : ∀ x ∉ range (K 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (hend : ∀ k : Fin t × Bool, ∃ F : ℝ → M, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ F 0 ∧
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
        g ∘ τ k.1 =ᶠ[𝓝[Icc 0 1] (fromEnd k.2 0)] F ∘ fromEnd k.2) :
    IsArcSystem K fun i => g ∘ τ i := by
  have hpre : g ⁻¹' range (K 0) = range (K 0) := by
    ext x
    refine ⟨fun ⟨s, hs⟩ => ⟨s, g.injective ((hgK s).trans hs)⟩, ?_⟩
    rintro ⟨s, rfl⟩
    exact ⟨s, (hgK s).symm⟩
  have key : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g ∘ τ i) (Icc 0 1) s ∧
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (g ∘ τ i) (Icc 0 1) s ≠ 0 := fun i s hs => by
    by_cases hK : τ i s ∈ range (K 0)
    · obtain ⟨b, rfl⟩ := exists_eq_fromEnd (s := s) (h.inter_preimage_eq i ▸ ⟨hs, hK⟩)
      obtain ⟨F, hF, hF', hFg⟩ := hend (i, b)
      have h0 : fromEnd b (fromEnd b 0) = 0 := fromEnd_fromEnd b 0
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (F ∘ fromEnd b) (fromEnd b 0) :=
        ContMDiffAt.comp _ (h0.symm ▸ hF) (contDiff_fromEnd b).contMDiff.contMDiffAt
      refine ⟨h1.contMDiffWithinAt.congr_of_eventuallyEq hFg (hFg.self_of_nhdsWithin hs),
        fun h2 => hF' ?_⟩
      have h3 := mfderivWithin_apply_one_of_eventuallyEq hs
        (h0.symm ▸ hF.mdifferentiableAt (by simp)) hFg
      rw [h0] at h3
      have h4 := (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h2).symm.trans h3
      exact (smul_eq_zero.1 h4.symm).resolve_left (by cases b <;> norm_num)
    · refine ⟨(hg _ hK).contMDiffAt.comp_contMDiffWithinAt s (h.contMDiffOn i s hs),
        fun h1 => h.velocity_ne_zero i s hs ?_⟩
      rw [mfderiv_comp_mfderivWithin s ((hg _ hK).mdifferentiableAt (by simp))
        ((h.contMDiffOn i s hs).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt] at h1
      refine ContinuousLinearMap.ext fun v => ?_
      exact ((hg _ hK).mfderivToContinuousLinearEquiv (by simp)).injective
        ((DFunLike.congr_fun h1 v).trans (map_zero _).symm)
  exact ⟨fun i s hs => (key i s hs).1, fun i s hs => (key i s hs).2,
    fun i => g.injective.comp_injOn (h.injOn i), fun i => by
      rw [preimage_comp, hpre, h.inter_preimage_eq],
    fun i j hij => by
      simp only [image_comp]
      exact disjoint_image_of_injective g.injective (h.disjoint hij)⟩

/-- The direction of a knot at a point does not depend on the parameter. -/
theorem mfderiv_apply_one_eq_of_apply_eq (K : Knot.Link (𝓡 3) M 1) {a a' : ℝ}
    (h : K 0 a' = K 0 a) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a' (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨-, m, hm⟩ := K.injective' 0 0 _ _ h
  obtain rfl : a' = a + m * (2 * Real.pi) := by linarith
  exact (mfderiv_apply_one_of_eventuallyEq (κ := fun u => u + m * (2 * Real.pi))
    ((K.contMDiff' 0).mdifferentiableAt (by simp)) ((hasDerivAt_id a).add_const _)
    (Eventually.of_forall fun u => ((K.periodic' 0).int_mul m u).symm)).symm

/-- One end of an arc is made transverse to the knot. -/
theorem IsArcSystem.exists_transverse [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (h : IsArcSystem K τ) (T : Knot.Tube K) (k : Fin t × Bool) :
    ∃ g : M ≃ₜ M, (∀ s, g (K 0 s) = K 0 s) ∧
      (∀ x ∉ range (K 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) ∧
      IsArcSystem K (fun i => g ∘ τ i) ∧ IsTransverseAt K (g ∘ τ k.1) k.2 ∧
      ∀ j : Fin t × Bool, IsTransverseAt K (τ j.1) j.2 → IsTransverseAt K (g ∘ τ j.1) j.2 := by
  by_cases hk : IsTransverseAt K (τ k.1) k.2
  · exact ⟨Homeomorph.refl M, fun _ => rfl,
      fun x _ => (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x, h, hk, fun _ hj => hj⟩
  choose σ hσ hστ using fun i =>
    Published2.Links.SkeinCategory.exists_contMDiff_eqOn_Icc (h.contMDiffOn i)
  set γ : Fin t × Bool → ℝ → M := fun j => σ j.1 ∘ fromEnd j.2
  have hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ j) := fun j => (hσ j.1).comp (contDiff_fromEnd j.2).contMDiff
  have hγτ : ∀ j, EqOn (τ j.1) (γ j ∘ fromEnd j.2) (Icc 0 1) := fun j s hs => by
    simp only [γ, comp_apply, fromEnd_fromEnd]
    exact (hστ j.1 hs).symm
  have hγτ' : ∀ j, τ j.1 =ᶠ[𝓝[Icc 0 1] (fromEnd j.2 0)] γ j ∘ fromEnd j.2 := fun j =>
    (hγτ j).eventuallyEq_nhdsWithin
  rw [isTransverseAt_iff ((hγ k).mdifferentiableAt (by simp)) (hγτ' k)] at hk
  push Not at hk
  obtain ⟨a, c, ha, hac⟩ := hk
  have h0 : ∀ b, fromEnd b (fromEnd b 0) = 0 := fun b => fromEnd_fromEnd b 0
  have hγ0 : ∀ j, γ j 0 = τ j.1 (fromEnd j.2 0) := fun j => by
    rw [hγτ j (fromEnd_zero_mem j.2), comp_apply, h0]
  have hvel : ∀ j, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ j) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    fun j h1 => by
      have h2 := mfderivWithin_apply_one_of_eventuallyEq (fromEnd_zero_mem j.2)
        ((hγ j).mdifferentiableAt (by simp)) (hγτ' j)
      rw [h0] at h2
      refine h.velocity_ne_zero j.1 _ (fromEnd_zero_mem j.2) (ContinuousLinearMap.ext_ring ?_)
      rw [h1] at h2
      exact h2.trans (smul_zero (A := EuclideanSpace ℝ (Fin 3)) _)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hvel k (hac.trans (zero_smul ℝ _))
  have hinj : Injective fun j => γ j 0 := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ hj
    simp only [hγ0] at hj
    obtain rfl : i = i' := by
      by_contra hii
      exact disjoint_left.1 (h.disjoint hii) (mem_image_of_mem _ (fromEnd_zero_mem b))
        (hj ▸ mem_image_of_mem _ (fromEnd_zero_mem b'))
    have h1 := h.injOn i (fromEnd_zero_mem b) (fromEnd_zero_mem b') hj
    cases b <;> cases b' <;> simp_all [fromEnd]
  have hK : ∀ u ∈ Ioo (0 : ℝ) 1, γ k u ∉ range (K 0) := fun u hu hK => by
    have h1 : fromEnd k.2 u ∈ Ioo (0 : ℝ) 1 := by
      cases k.2
      · exact hu
      · exact ⟨sub_pos.2 hu.2, sub_lt_self 1 hu.1⟩
    have h2 : fromEnd k.2 u ∈ ({0, 1} : Set ℝ) := by
      rw [← h.inter_preimage_eq k.1]
      refine ⟨Ioo_subset_Icc_self h1, ?_⟩
      rwa [mem_preimage, hγτ k (Ioo_subset_Icc_self h1), comp_apply, fromEnd_fromEnd]
    rcases h2 with h2 | h2
    · exact h1.1.ne' h2
    · exact h1.2.ne h2
  have hO : ((fun j => γ j 0) '' {k}ᶜ)ᶜ ∈ 𝓝 (γ k 0) :=
    (toFinite _).isClosed.isOpen_compl.mem_nhds fun ⟨j, hj, hjk⟩ => hj (hinj hjk)
  obtain ⟨g, γ', hgK, hg, hgO, hγ', hγ's, htr⟩ :=
    exists_homeomorph_straight T (hγ k) ha.symm hc hac one_pos hK hO
  have hgk : g ∘ τ k.1 =ᶠ[𝓝[Icc 0 1] (fromEnd k.2 0)] γ' ∘ fromEnd k.2 := by
    have h1 : Tendsto (fromEnd k.2) (𝓝[Icc 0 1] (fromEnd k.2 0)) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := (contDiff_fromEnd k.2).continuous.continuousWithinAt (s := Icc 0 1)
          (x := fromEnd k.2 0)
        rwa [ContinuousWithinAt, h0] at h2
      · filter_upwards [self_mem_nhdsWithin] with s hs
        cases k.2
        · exact hs.1
        · exact sub_nonneg.2 hs.2
    filter_upwards [h1.eventually hγ', hγτ' k] with s h2 h3
    rw [comp_apply, h3]
    exact h2
  have hgj : ∀ j ≠ k, g ∘ τ j.1 =ᶠ[𝓝[Icc 0 1] (fromEnd j.2 0)] γ j ∘ fromEnd j.2 := fun j hj => by
    have h1 : ContinuousWithinAt (τ j.1) (Icc 0 1) (fromEnd j.2 0) :=
      (h.contMDiffOn j.1).continuousOn _ (fromEnd_zero_mem j.2)
    filter_upwards [h1.eventually (hgO (τ j.1 (fromEnd j.2 0)) fun h2 => h2 ⟨j, hj, hγ0 j⟩), hγτ' j]
      with s h2 h3
    exact h2.trans h3
  have htr' : IsTransverseAt K (g ∘ τ k.1) k.2 := by
    refine (isTransverseAt_iff (hγ's.mdifferentiableAt (by simp)) hgk).2 fun a' c' ha' h1 => ?_
    have h2 : K 0 a' = K 0 a := by
      rw [ha', ← hγ'.self_of_nhdsWithin self_mem_Ici, ← ha, hgK]
    exact htr c' (h1.trans (congrArg (c' • ·) (mfderiv_apply_one_eq_of_apply_eq K h2)))
  refine ⟨g, hgK, hg, h.comp g hgK hg fun j => ?_, htr', fun j hj => ?_⟩
  · by_cases hj : j = k
    · subst hj
      exact ⟨γ', hγ's, fun h1 => htr 0 (h1.trans (zero_smul ℝ _).symm), hgk⟩
    · exact ⟨γ j, (hγ j) 0, hvel j, hgj j hj⟩
  · by_cases hjk : j = k
    · exact hjk ▸ htr'
    · exact (isTransverseAt_iff ((hγ j).mdifferentiableAt (by simp)) (hgj j hjk)).2
        ((isTransverseAt_iff ((hγ j).mdifferentiableAt (by simp)) (hγτ' j)).1 hj)

/-- **Arcs tangent to a knot.**  Smooth arcs attached to a knot in a closed three-manifold are made
transverse to it by a homeomorphism that fixes the knot and is a local diffeomorphism off it. -/
theorem IsArcSystem.exists_isSmoothSystem [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (h : IsArcSystem K τ) (T : Knot.Tube K) :
    ∃ g : M ≃ₜ M, (∀ s, g (K 0 s) = K 0 s) ∧
      (∀ x ∉ range (K 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) ∧
      IsSmoothSystem K fun i => g ∘ τ i := by
  obtain ⟨g, hgK, hg, hτ, htr⟩ : ∃ g : M ≃ₜ M, (∀ s, g (K 0 s) = K 0 s) ∧
      (∀ x ∉ range (K 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) ∧
      IsArcSystem K (fun i => g ∘ τ i) ∧
      ∀ j ∈ (Finset.univ : Finset (Fin t × Bool)), IsTransverseAt K (g ∘ τ j.1) j.2 := by
    induction (Finset.univ : Finset (Fin t × Bool)) using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl M, fun _ => rfl,
        fun x _ => (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x, h, by simp⟩
    | insert k S hk ih =>
      obtain ⟨g, hgK, hg, hτ, htr⟩ := ih
      obtain ⟨g', hgK', hg', hτ', htr', hj⟩ := hτ.exists_transverse T k
      refine ⟨g.trans g', fun s => (congrArg g' (hgK s)).trans (hgK' s), fun x hx =>
        (hg x hx).comp _ _ (hg' _ fun ⟨s, hs⟩ => hx ⟨s, g.injective ((hgK s).trans hs)⟩), hτ',
        fun j hjS => ?_⟩
      rcases Finset.mem_insert.1 hjS with rfl | hjS
      · exact htr'
      · exact hj j (htr j hjS)
  refine ⟨g, hgK, hg, hτ, fun i s hs => ?_⟩
  obtain ⟨b, rfl⟩ := exists_eq_fromEnd hs
  exact htr (i, b) (Finset.mem_univ _)

end Checks.Tunnels
