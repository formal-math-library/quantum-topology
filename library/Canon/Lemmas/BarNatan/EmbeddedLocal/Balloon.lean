/-
A sphere joined by a tube to the rest of a surface.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.BalloonModel
import Canon.Lemmas.BarNatan.EmbeddedLocal.Implants
import Canon.Lemmas.Manifold.WindowsAlike

/-!
# Balloons

Let a surface in a connected open set consist of a small sphere and of other points.  Then the
sphere may be joined by a tube to the rest, and the result is isotopic to the surface without the
sphere.  For, the region of the sphere borders on the rest.  So the sphere can be moved next to it,
where both look like a plane and a round sphere beside it.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_balloon`: the tube.
-/

open Set Function Filter Topology Manifold FurtherNotions.AnnularCobordism
open Metric hiding sphere
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The unit sphere lies in the unit ball of the maximum norm. -/
theorem unitSphere_subset_closedBall : sphere ⊆ closedBall (0 : ℂ × ℝ) 1 := fun q hq => by
  have hq : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg q.2]) zero_le_one).2
    (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖q.1‖]) zero_le_one)

theorem isCompact_unitSphere : IsCompact (sphere : Set (ℂ × ℝ)) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const)
    unitSphere_subset_closedBall

/-- **A balloon.**  A small sphere can be joined by a tube to the rest of a surface, in such a way
that the result is isotopic to the surface without the sphere. -/
theorem exists_balloon {Ω U : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (hΩ : IsOpen Ω)
    (hc : IsPreconnected Ω) (hU : IsClosed U) (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p)
    (he : IsWindow Ω e) (hes : e ⁻¹' U = sphere) (hne : ((U \ range e) ∩ Ω).Nonempty) :
    ∃ f, IsWindow Ω f ∧ f ⁻¹' U = planes 2 ∧ f (1, 0) ∈ U \ range e ∧ f (2, 0) ∈ e '' sphere ∧
      IsotopicIn Ω (implant f U tube) (U \ range e) := by
  set U₀ := U \ range e with hU₀
  have hU₀c : IsClosed U₀ := hU.sdiff he.isOpenEmbedding.isOpen_range
  have hUr : e '' sphere = U ∩ range e := by rw [← hes, image_preimage_eq_inter_range]
  have hUU : U = U₀ ∪ e '' sphere := by rw [hUr, hU₀, sdiff_union_inter]
  have hsph : IsClosed (e '' sphere) :=
    (isCompact_unitSphere.image he.contDiff.continuous).isClosed
  -- the region of the sphere
  have hO : IsOpen (Ω \ U₀) := hΩ.sdiff hU₀c
  set O := connectedComponentIn (Ω \ U₀) (e 0) with hOdef
  have hOo : IsOpen O := hO.connectedComponentIn
  have heO : range e ⊆ O :=
    (isPreconnected_range he.contDiff.continuous).subset_connectedComponentIn (mem_range_self 0)
      fun x hx => ⟨he.range_subset hx, fun h => h.2 hx⟩
  have hOU : ∀ x ∈ O, x ∉ U₀ := fun x hx => (connectedComponentIn_subset _ _ hx).2
  have hOΩ : O ⊆ Ω := fun x hx => (connectedComponentIn_subset _ _ hx).1
  -- a point of the rest next to it
  obtain ⟨z, hz, hzΩ, hzO⟩ : ∃ z ∈ U₀, z ∈ Ω ∧ z ∈ closure O := by
    by_contra! h
    obtain ⟨y, hy, hyΩ⟩ := hne
    refine hOU y (hc.subset_of_closure_inter_subset hOo
      ⟨e 0, he.range_subset ⟨0, rfl⟩, heO ⟨0, rfl⟩⟩ (fun x hx => ?_) hyΩ) hy
    have hx' : x ∈ Ω \ U₀ := ⟨hx.2, fun h' => h x h' hx.2 hx.1⟩
    obtain ⟨w, hw, hwO⟩ := mem_closure_iff.1 hx.1 _ (hO.connectedComponentIn (x := x))
      (mem_connectedComponentIn hx')
    rw [hOdef, connectedComponentIn_eq hwO, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hx'
  -- a window there, whose upper half lies in the region
  obtain ⟨k, hk, hkU, hkO⟩ : ∃ k, IsWindow Ω k ∧ (∀ q, k q ∈ U₀ ↔ q.2 = 1) ∧
      ∀ q : ℂ × ℝ, 1 < q.2 → k q ∈ O := by
    have hzs : IsSurfaceAt U₀ z := by
      refine (hs z ⟨hz.1, hzΩ⟩).congr hsph.isOpen_compl (fun h => ?_) fun x hx => ?_
      · exact hz.2 (image_subset_range _ _ h)
      · rw [hUU]
        exact (or_iff_left hx).symm
    obtain ⟨k, hk, hkz, hkU⟩ := ComparisonTheorems.WehrliEmbedded.exists_planeWindow hzs hz hΩ hzΩ
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hzO _ hk.isOpenEmbedding.isOpen_range ⟨0, hkz⟩
    have hq0 : q.2 ≠ 0 := fun h => hOU _ hq ((hkU q).2 h)
    obtain ⟨ε, hε, hεq⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * q.2 := by
      rcases hq0.lt_or_gt with h | h
      exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
    refine ⟨k ∘ fun q => (q.1, ε * (q.2 - 1)), hk.comp_of_inverse (g := fun q => (q.1, ε * q.2 + 1))
      (by fun_prop) (by fun_prop) (fun q => Prod.ext rfl ?_) (fun q => Prod.ext rfl ?_),
      fun q => ?_, fun p hp => ?_⟩
    · show ε * (ε * (q.2 - 1)) + 1 = q.2
      linear_combination (q.2 - 1) * hε
    · show ε * (ε * q.2 + 1 - 1) = q.2
      linear_combination q.2 * hε
    · rw [comp_apply, hkU]
      simp [hε0, sub_eq_zero]
    · -- the upper half is connected
      have h1 : IsPreconnected {q : ℂ × ℝ | 0 < ε * q.2} :=
        (convex_halfSpace_gt (ε • LinearMap.snd ℝ ℂ ℝ).isLinear 0).isPreconnected
      have h2 := (h1.image k hk.contDiff.continuous.continuousOn).subset_connectedComponentIn
        (F := Ω \ U₀) ⟨q, hεq, rfl⟩ (by
          rintro _ ⟨w, hw, rfl⟩
          refine ⟨hk.range_subset ⟨w, rfl⟩, fun h => ?_⟩
          have hw : 0 < ε * w.2 := hw
          simp [(hkU w).1 h] at hw)
      rw [← connectedComponentIn_eq hq] at h2
      refine h2 ⟨_, ?_, rfl⟩
      show 0 < ε * (ε * (p.2 - 1))
      rw [← mul_assoc, hε]
      linarith
  obtain ⟨g, f₀, hg, hf₀, hfX, hf1, hf2, hiso⟩ := exists_balloonWindow
  have hkg : IsWindow O (k ∘ g) := hg.comp hk.contDiff hk.injective hk.bijective_fderiv hkO
  -- the sphere is moved to the standard place
  obtain ⟨Θ, hΘ, hΘs⟩ : ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily O Θ ∧
      Θ 1 '' (e '' sphere) = (k ∘ g) '' sphere := by
    have key : ∀ e' : ℂ × ℝ → ℂ × ℝ, IsWindow O e' → e' '' sphere = e '' sphere →
        0 < (fderiv ℝ e' 0).det * (fderiv ℝ (k ∘ g) 0).det →
        ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily O Θ ∧
          Θ 1 '' (e '' sphere) = (k ∘ g) '' sphere := fun e' h1 h2 h3 => by
      obtain ⟨Θ, hΘ, h4⟩ := exists_isSupportedFamily_eqOn_closedBall hOo
        isPreconnected_connectedComponentIn h1.contDiff h1.injective h1.bijective_fderiv
        h1.range_subset hkg.contDiff hkg.injective hkg.bijective_fderiv hkg.range_subset h3 1
      refine ⟨Θ, hΘ, ?_⟩
      rw [← h2, image_image]
      exact image_congr fun q hq => h4 q (unitSphere_subset_closedBall hq)
    have h0 : ∀ {f : ℂ × ℝ → ℂ × ℝ}, IsWindow O f → (fderiv ℝ f 0).det ≠ 0 := fun {f} hf =>
      (LinearEquiv.ofBijective (fderiv ℝ f 0 : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ)
        (hf.bijective_fderiv 0)).isUnit_det'.ne_zero
    have heO' : IsWindow O e := ⟨he.contDiff, he.injective, he.bijective_fderiv, heO⟩
    rcases (mul_ne_zero (h0 heO') (h0 hkg)).lt_or_gt with h1 | h1
    · refine key (e ∘ Neg.neg)
        (heO'.comp_of_inverse contDiff_neg contDiff_neg neg_neg neg_neg) ?_ ?_
      · rw [image_comp]
        congr 1
        ext q
        simp [sphere]
      · have h2 : e ∘ Neg.neg = fun q => e ((-1 : ℝ) • q) := by
          ext q <;> simp
        have h3 : Module.finrank ℝ (ℂ × ℝ) = 3 := by
          rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
        have h4 : (fderiv ℝ (e ∘ Neg.neg) 0).det = -(fderiv ℝ e 0).det := by
          rw [h2, fderiv_comp_smul, smul_zero, ContinuousLinearMap.det,
            ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, h3]
          norm_num
        rw [h4]
        linarith
    · exact key e heO' rfl h1
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  -- the surface after this motion
  set V := U₀ ∪ (k ∘ g) '' sphere with hV
  have hΘU : ∀ x, Θ 1 x ∈ U₀ ↔ x ∈ U₀ := fun x => by
    by_cases hx : x ∈ O
    · exact iff_of_false (hOU _ (hΘ.mapsTo 1 hx)) (hOU _ hx)
    · rw [hΘ.eq_of_notMem 1 hx]
  have hΘS : ∀ x, Θ 1 x ∈ (k ∘ g) '' sphere ↔ x ∈ e '' sphere := fun x => by
    rw [← hΘs, (hΘ.bijective 1).1.mem_set_image]
  have hΘV : ∀ x, Θ 1 x ∈ V ↔ x ∈ U := fun x => by
    rw [hUU, hV, mem_union, mem_union, hΘU, hΘS]
  have hkV : ∀ q, k q ∈ V ↔ q ∈ {q | q.2 = 1} ∪ g '' sphere := fun q => by
    rw [hV, mem_union, hkU, image_comp, hk.injective.mem_set_image]
    rfl
  have hkf : IsWindow Ω (k ∘ f₀) := hf₀.comp hk.contDiff hk.injective hk.bijective_fderiv
    fun q _ => hk.range_subset (mem_range_self q)
  have hf : IsWindow Ω (Θ' 1 ∘ k ∘ f₀) := hkf.comp (hΘ'.contDiff 1) (hΘ'.bijective 1).1
    (hΘ'.bijective_fderiv 1) ((hΘ'.mono hOΩ).mapsTo 1)
  have hΘf : ∀ q, Θ 1 ((Θ' 1 ∘ k ∘ f₀) q) = k (f₀ q) := fun q => (hinv 1 _).2
  refine ⟨Θ' 1 ∘ k ∘ f₀, hf, ?_, ?_, ?_, ?_⟩
  · ext q
    rw [mem_preimage, ← hΘV, hΘf, hkV, ← hfX, mem_preimage]
  · rw [← hΘU, hΘf, hkU, hf1]
  · rw [← hΘS, hΘf, image_comp]
    exact mem_image_of_mem k hf2
  · have h1 : IsotopicIn Ω (implant (Θ' 1 ∘ k ∘ f₀) U tube) (implant (k ∘ f₀) V tube) :=
      ⟨Θ, hΘ.mono hOΩ, fun x => by
        by_cases hx : x ∈ range (Θ' 1 ∘ k ∘ f₀)
        · obtain ⟨q, rfl⟩ := hx
          rw [hΘf, mem_implant hf.injective]
          exact mem_implant hkf.injective
        · rw [mem_implant_of_notMem hx, mem_implant_of_notMem, hΘV]
          rintro ⟨q, hq⟩
          exact hx ⟨q, (hΘ.bijective 1).1 ((hΘf q).trans hq)⟩⟩
    have h2 : implant (k ∘ f₀) V tube =
        implant k V (implant f₀ ({q | q.2 = 1} ∪ g '' sphere) tube) := by
      rw [implant_comp hk.injective hf₀.injective, show k ⁻¹' V = _ from ext hkV]
    have h3 : implant k V {q | q.2 = 1} = U₀ := by
      ext p
      by_cases hp : p ∈ range k
      · obtain ⟨q, rfl⟩ := hp
        rw [mem_implant hk.injective, hkU]
        rfl
      · rw [mem_implant_of_notMem hp]
        exact or_iff_left fun h => hp (range_comp_subset_range g k (image_subset_range _ _ h))
    rw [h2] at h1
    exact h3 ▸ h1.trans (hiso.implant hk)

end RefinedNotions.EmbeddedLocal
