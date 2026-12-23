/-
The plane in which a disc fills in the boundary of a bordered pointed Heegaard diagram.
-/
import Canon.Lemmas.BorderedFloer.PointedDiagram.Angles
import Canon.Lemmas.BorderedFloer.PointedDiagram.Basic
import Canon.Lemmas.BorderedFloer.PointedDiagram.Closing
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Surface.TypeBoundary

/-!
# A disc filled into a bordered pointed Heegaard diagram

## Main results

* `BorderedFloer.IsBorderedPointedDiagram.exists_plane`
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BorderedFloer

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X] {g : ℕ}

/-- A surface with one boundary circle is what is left of a closed surface without a disc. -/
theorem exists_outside (hF : Surface.IsOfType F g 1 0) (θ : X ≃ₜ Surface.standard g) :
    ∃ (D : ℂ → X) (j : F → X), IsOpenEmbedding D ∧ IsEmbedding j ∧ range j = (D '' ball 0 1)ᶜ ∧
      ∀ x, x ∈ TopManifold.boundary 2 F ↔ j x ∈ D '' sphere 0 1 := by
  obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨k⟩⟩ := hF
  rw [Finset.card_eq_zero] at hP
  subst hP
  let E : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hun : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), ⋃ j, D j '' s = D 0 '' s := fun s => by
    ext x
    simp [Fin.exists_fin_one]
  have hball : ∀ s : Set ℂ, (θ.symm ∘ D 0 ∘ E) '' s = θ.symm '' (D 0 '' (E '' s)) := fun s => by
    rw [image_comp, image_comp]
  have hset : ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (Surface.standard g)) : Set _))ᶜ =
      (D 0 '' ball 0 1)ᶜ := by rw [hun, Finset.coe_empty, union_empty]
  refine ⟨θ.symm ∘ D 0 ∘ E, fun x => θ.symm (k x),
    θ.symm.isOpenEmbedding.comp ((hD 0).comp E.toHomeomorph.isOpenEmbedding),
    θ.symm.isEmbedding.comp (IsEmbedding.subtypeVal.comp k.isEmbedding), ?_, fun x => ?_⟩
  · rw [hball, E.image_ball, map_zero, ← image_compl_eq θ.symm.bijective]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, hset.subset (k y).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨k.symm ⟨y, hset.symm.subset hy⟩, by simp⟩
  · have hX : ∀ y : Surface.standard g, Surface.IsPlanarAt y := Surface.StandardModel.exists_chart g
    have h := Surface.mem_boundary_compl_discs_iff D _ hX hD hdisj (Finset.finite_toSet ∅) hDP (k x)
    rw [hun (sphere 0 1)] at h
    rw [← TopManifold.preimage_boundary k, mem_preimage, h, hball, E.image_sphere, map_zero,
      θ.symm.injective.mem_set_image]

theorem injective_ends : Function.Injective (![0, 1] : Fin 2 → I) := fun i i' h => by
  fin_cases i <;> fin_cases i' <;> simp at h ⊢

theorem coe_exp_inv (k : ℕ) :
    (((Circle.exp (k * (Real.pi / 2)))⁻¹ : Circle) : ℂ) = (-Complex.I) ^ k := by
  rw [← Circle.exp_neg, Circle.coe_exp, ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

variable {a : Fin g → Circle → F} {b : Fin (g + 1) → Circle → F} {c : Fin 2 → I → F}
  {u : Circle → F}

/-- **A disc filled in.**  The surface of a bordered pointed Heegaard diagram lies in a closed
surface as the outside of the unit disc of a plane `E`.  The ends of the arcs are at the ends of the
axes, which they follow away from the disc, and the circles miss the plane. -/
theorem IsBorderedPointedDiagram.exists_plane (h : IsBorderedPointedDiagram a b c u)
    (θ : X ≃ₜ Surface.standard (g + 1)) :
    ∃ (E : ℂ → X) (j : F → X) (ψ : Circle ≃ₜ Circle) (τ : Fin 4 ≃ Fin 2 × Fin 2),
      IsOpenEmbedding E ∧ IsEmbedding j ∧ range j = (E '' ball 0 1)ᶜ ∧ Jordan.IsTurn ψ ∧
      ψ 1 = Circle.exp (-(Real.pi / 4)) ∧ (∀ w, j (u w) = E ((ψ w)⁻¹ : Circle)) ∧
      (∀ k, j (c (τ k).1 ((![0, 1] : Fin 2 → I) (τ k).2)) = E ((-Complex.I) ^ (k : ℕ))) ∧
      (∀ s z, 1 ≤ ‖z‖ → (E z ∈ j '' range (c s) ↔
        ∃ k, (τ k).1 = s ∧ z = ‖z‖ * (-Complex.I) ^ (k : ℕ))) ∧
      ∀ z, E z ∉ j '' ((⋃ i, range (a i)) ∪ ⋃ i, range (b i)) := by
  obtain ⟨D, j, hD, hj, hjr, hjb⟩ := exists_outside h.isOfType θ
  have := θ.symm.t2Space
  have := hj.t2Space
  -- the ends of the arcs
  let tip : Fin 2 → I := ![0, 1]
  have htip : ∀ t : I, t = 0 ∨ t = 1 ↔ ∃ i, t = tip i := fun t => by simp [tip, Fin.exists_fin_two]
  have hex : ∀ q : Fin 2 × Fin 2, ∃ w, u w = c q.1 (tip q.2) := fun q =>
    ((h.arcs.1 q.1).2.1 _).2 ((htip _).2 ⟨_, rfl⟩)
  choose p hp using hex
  have harc : ∀ {s s' x}, x ∈ range (c s) → x ∈ range (c s') → s = s' := fun {s s' x} hx hx' => by
    have hd := disjoint_left.1 h.arcs.2
    fin_cases s <;> fin_cases s'
    exacts [rfl, absurd hx' (hd hx), absurd hx (hd hx'), rfl]
  have hpi : Function.Injective p := fun q q' hq => by
    have hc : c q.1 (tip q.2) = c q'.1 (tip q'.2) := by rw [← hp, ← hp, hq]
    have h1 : q.1 = q'.1 := harc ⟨_, rfl⟩ ⟨_, hc.symm⟩
    rw [h1] at hc
    have h2 := (h.arcs.1 q'.1).1.injective hc
    refine Prod.ext h1 ?_
    exact injective_ends h2
  have hp1 : ∀ q, p q ≠ 1 := fun q hq => h.basepoint q.1 ⟨tip q.2, by rw [← hp, hq]⟩
  obtain ⟨ψ, τ, hψ, hψ1, hψτ⟩ := exists_turn hpi hp1
  -- a collar that the circles miss
  obtain ⟨κ, hκ, hκ0, hκc⟩ := h.collar
  have hρ : ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (w : Circle) (r : Ico (0 : ℝ) 1), r ≤ ρ →
      κ (w, r) ∉ (⋃ i, range (a i)) ∪ ⋃ i, range (b i) := by
    have hK : IsClosed ((⋃ i, range (a i)) ∪ ⋃ i, range (b i)) :=
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (h.lower.1 i).1.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (h.upper.1 i).1.continuous).isClosed)
    have hKu : ∀ w, u w ∉ (⋃ i, range (a i)) ∪ ⋃ i, range (b i) := by
      rintro w (hw | hw) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exacts [disjoint_left.1 (h.lower.1 i).2 hi ⟨w, rfl⟩,
        disjoint_left.1 (h.upper.1 i).2 hi ⟨w, rfl⟩]
    obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : Ico (0 : ℝ) 1))) (hK.isOpen_compl.preimage hκ.continuous)
      (by rintro ⟨w, r⟩ ⟨-, rfl⟩; rw [mem_preimage, hκ0]; exact hKu w)
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    refine ⟨min (ε / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun w r hr => hUV ⟨hU (mem_univ w), hεV ?_⟩⟩
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have : (r : ℝ) ≤ ε / 2 := hr.trans (min_le_left _ _)
    rw [show ((0 : Ico (0 : ℝ) 1) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg r.2.1]
    linarith
  obtain ⟨ρ, hρ, hρκ⟩ := hρ
  have hR : ∀ z : ℂ, 0 ≤ 1 - 1 / max 1 ‖z‖ ∧ 1 - 1 / max 1 ‖z‖ < 1 := fun z => by
    have h1 : 1 ≤ max 1 ‖z‖ := le_max_left _ _
    have h2 : 1 / max 1 ‖z‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    have h3 : 0 < 1 / max 1 ‖z‖ := by positivity
    constructor <;> linarith
  let R : ℂ → Ico (0 : ℝ) 1 := fun z => ⟨ρ * (1 - 1 / max 1 ‖z‖), mul_nonneg hρ.1.le (hR z).1, by
    nlinarith [hR z, hρ.1, hρ.2]⟩
  have hRc : Continuous R := by
    refine Continuous.subtype_mk (continuous_const.mul (continuous_const.sub
      (continuous_const.div (by fun_prop) fun z => ?_))) _
    exact (one_pos.trans_le (le_max_left _ _)).ne'
  have hR1 : ∀ z : ℂ, ‖z‖ = 1 → R z = 0 := fun z hz => Subtype.ext (by simp [R, hz])
  let G : ℂ → X := fun z => j (κ (ψ.symm (Jordan.dir z)⁻¹, R z))
  have h0 : ∀ z : ℂ, 1 ≤ ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.1 (one_pos.trans_le hz)
  have hu : ∀ w, G ((ψ w)⁻¹ : Circle) = j (u w) := fun w => by
    have h1 := Jordan.dir_ofReal_mul one_pos (ψ w)⁻¹
    rw [Complex.ofReal_one, one_mul] at h1
    simp only [G]
    rw [h1, inv_inv, ψ.symm_apply_apply, hR1 _ (Circle.norm_coe _), hκ0]
  have hGc : ContinuousOn G {z | 1 ≤ ‖z‖} := by
    have h1 : ContinuousOn Jordan.dir {z | 1 ≤ ‖z‖} := Jordan.continuousOn_dir.mono h0
    exact hj.continuous.comp_continuousOn (hκ.continuous.comp_continuousOn
      ((ψ.symm.continuous.comp_continuousOn h1.inv).prodMk hRc.continuousOn))
  have hGi : InjOn G {z | 1 ≤ ‖z‖} := fun z hz z' hz' he => by
    have h1 := hκ.injective (hj.injective he)
    rw [Prod.mk.injEq] at h1
    have h2 : Jordan.dir z = Jordan.dir z' := inv_injective (ψ.symm.injective h1.1)
    have h3 : ρ * (1 - 1 / max 1 ‖z‖) = ρ * (1 - 1 / max 1 ‖z'‖) := congrArg Subtype.val h1.2
    have h4 : 1 / max 1 ‖z‖ = 1 / max 1 ‖z'‖ := by
      have := mul_left_cancel₀ hρ.1.ne' h3
      linarith
    rw [max_eq_right hz, max_eq_right hz', one_div, one_div, inv_inj] at h4
    rw [← Jordan.norm_mul_dir (h0 z hz), ← Jordan.norm_mul_dir (h0 z' hz'), h2, h4]
  have hGs : G '' sphere 0 1 = D '' sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine (hjb _).1 (h.boundary.2.subset ⟨ψ.symm (Jordan.dir z)⁻¹, ?_⟩)
      rw [hR1 z (mem_sphere_zero_iff_norm.1 hz), hκ0]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy⟩ := hjr.symm.subset (show D z ∈ (D '' ball 0 1)ᶜ from fun ⟨w, hw, hwz⟩ => by
        rw [hD.injective hwz, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at hw
        exact lt_irrefl _ hw)
      obtain ⟨w, rfl⟩ := h.boundary.2.symm.subset ((hjb y).2 (hy ▸ ⟨z, hz, rfl⟩))
      exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), (hu w).trans hy⟩
  have hX : ∀ x : X, Surface.IsPlanarAt x := fun x =>
    (Surface.isPlanarAt_homeomorph_iff θ).1 (Surface.StandardModel.exists_chart (g + 1) _)
  obtain ⟨E, hE, hEb, hEG⟩ := exists_isOpenEmbedding_extension hX hD hGc hGi hGs
    fun z _ hz => hjr.subset ⟨_, rfl⟩ hz
  refine ⟨E, j, ψ, τ, hE, hj, hEb ▸ hjr, hψ, hψ1, fun w => ?_, fun k => ?_, fun s z hz => ?_,
    fun z => ?_⟩
  · rw [hEG _ (Circle.norm_coe _).ge, hu]
  · rw [← coe_exp_inv, hEG _ (Circle.norm_coe _).ge, ← hψτ, hu, hp]
  · rw [hEG z hz, hj.injective.mem_set_image, hκc]
    have hz1 := Jordan.norm_mul_dir (h0 z hz)
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨i, rfl⟩ := (htip t).1 (((h.arcs.1 s).2.1 t).1 ⟨_, ht.symm⟩)
      obtain ⟨k, hk⟩ := τ.surjective (s, i)
      refine ⟨k, by rw [hk], ?_⟩
      have hw : ψ.symm (Jordan.dir z)⁻¹ = p (τ k) := h.boundary.1.injective (by rw [hp, hk, ht])
      rw [← coe_exp_inv, ← hψτ, ← hw, ψ.apply_symm_apply, inv_inv, hz1]
    · rintro ⟨k, rfl, hk⟩
      have hw : Jordan.dir z = (ψ (p (τ k)))⁻¹ := Circle.ext (by
        refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z hz))) ?_
        rw [hz1, hψτ, coe_exp_inv, ← hk])
      rw [hw, inv_inv, ψ.symm_apply_apply, hp]
      exact ⟨_, rfl⟩
  · rcases lt_or_ge ‖z‖ 1 with hz | hz
    · exact fun hx => hjr.subset (image_subset_range _ _ hx)
        (hEb ▸ ⟨z, mem_ball_zero_iff.2 hz, rfl⟩)
    · rw [hEG z hz, hj.injective.mem_set_image]
      exact hρκ _ _ (mul_le_of_le_one_right hρ.1.le (hR z).2.le)

end BorderedFloer
