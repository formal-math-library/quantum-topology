/-
Every disc beside a strand is seen through a window.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Neck
import Canon.Lemmas.Jordan.DiscMove
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# The neck relation for every circle beside a strand

## Main results

* `BarNatan.DiskCob3.AddsDisc.exists_isWindow`
-/

open Set Metric Topology CategoryTheory
open TopManifold (HasFlatChartAt coordPlane)

namespace BarNatan.DiskCob3

/-- Near a point of a locally flat plane curve there are coordinates in which the curve is the real
axis. -/
theorem exists_coordinates {S U : Set ℂ} {p : ℂ} (h : HasFlatChartAt 2 1 S p) (hp : p ∈ S)
    (hU : IsOpen U) (hpU : p ∈ U) : ∃ ρ : ℂ → ℂ, IsOpenEmbedding ρ ∧ range ρ ⊆ U ∧ ρ 0 = p ∧
      ∀ z, ρ z ∈ S ↔ z.im = 0 := by
  have hf : IsOpenEmbedding (Subtype.val : U → ℂ) := hU.isOpenEmbedding_subtypeVal
  have h1 : HasFlatChartAt 2 1 (Subtype.val ⁻¹' S : Set U) ⟨p, hpU⟩ := by
    refine HasFlatChartAt.of_image_of_isOpenEmbedding hf ?_
    refine h.of_inter_eq hU hpU ?_
    rw [Subtype.image_preimage_coe, inter_comm U S, inter_assoc, inter_self]
  obtain ⟨V, hpV, hV, e, he, heS⟩ := h1.exists_homeomorph_euclideanSpace hp
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨fun z => (e.symm (L z) : U), ?_, ?_, ?_, fun z => ?_⟩
  · exact hf.comp (hV.isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp
      L.isOpenEmbedding))
  · rintro _ ⟨z, rfl⟩
    exact (e.symm (L z) : U).2
  · have h2 : e.symm (L 0) = ⟨⟨p, hpU⟩, hpV⟩ := by
      rw [e.symm_apply_eq, he]
      exact map_zero Complex.orthonormalBasisOneI.repr
    exact congrArg (fun y : V => ((y : U) : ℂ)) h2
  · refine (heS (e.symm (L z))).trans ?_
    rw [e.apply_symm_apply]
    have h2 : L z 1 = z.im := by
      change Complex.orthonormalBasisOneI.repr z 1 = z.im
      rw [Complex.orthonormalBasisOneI_repr_apply]
      rfl
    rw [← h2]
    refine ⟨fun h3 => h3 1 le_rfl, fun h3 i hi => ?_⟩
    obtain rfl : i = 1 := by omega
    exact h3

/-- The plane, bent so that two parallel lines come to lie on one line. -/
theorem exists_bend_plane : ∃ φ : ℂ → ℂ, IsOpenEmbedding φ ∧ (∀ z, (φ z).im = 0 ↔ |z.re| = 2) ∧
    ∀ z, |z.re| < 2 → 0 < (φ z).im := by
  let h : ℂ → ℂ := fun z => ⟨z.im, 2 * Real.arctan (z.re / 2)⟩
  have hπ : ∀ z, -Real.pi < (h z).im ∧ (h z).im < Real.pi := fun z =>
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (z.re / 2)],
      by linarith [Real.arctan_lt_pi_div_two (z.re / 2)]⟩
  have him : ∀ z, (Complex.I * Complex.exp (h z)).im =
      Real.exp z.im * (2 / (1 + (z.re / 2) ^ 2) - 1) := fun z => by
    have h1 : (Complex.I * Complex.exp (h z)).im = (Complex.exp (h z)).re := by simp
    rw [h1, Complex.exp_re]
    change Real.exp z.im * Real.cos (2 * Real.arctan (z.re / 2)) = _
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    ring
  have hh : Continuous h := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (z.im, 2 * Real.arctan (z.re / 2))) (by fun_prop)
  have hc : Continuous fun z => Complex.I * Complex.exp (h z) :=
    continuous_const.mul (Complex.continuous_exp.comp hh)
  have hinj : Function.Injective fun z => Complex.I * Complex.exp (h z) := by
    intro z w hzw
    have h1 : h z = h w := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hπ z).1 (hπ z).2.le (hπ w).1
      (hπ w).2.le (mul_left_cancel₀ Complex.I_ne_zero hzw)
    have h2 : 2 * Real.arctan (z.re / 2) = 2 * Real.arctan (w.re / 2) := congrArg Complex.im h1
    refine Complex.ext ?_ (congrArg Complex.re h1)
    have h3 := Real.arctan_injective (mul_left_cancel₀ two_ne_zero h2)
    linarith
  refine ⟨_, .of_continuous_injective_isOpenMap hc hinj fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hc.continuousOn hinj.injOn, fun z => ?_,
    fun z hz => ?_⟩
  · rw [him, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sub_eq_zero,
      div_eq_one_iff_eq (by positivity), ← abs_of_pos (two_pos (α := ℝ)),
      ← sq_eq_sq_iff_abs_eq_abs]
    constructor <;> intro h1 <;> linarith
  · have h1 : z.re ^ 2 < 2 ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 hz).1]) (abs_lt.1 hz).2
    rw [him]
    refine mul_pos (Real.exp_pos _) (sub_pos.2 ((one_lt_div (by positivity)).2 ?_))
    linarith

/-- The square with the corners `± 1 ± i` is a disc. -/
theorem exists_image_closedBall_eq_square : ∃ q : ℂ ≃ₜ ℂ, q '' closedBall 0 1 = square := by
  have hsq : interior square = Ioo (-1) 1 ×ℂ Ioo (-1) 1 := by
    rw [square, Complex.interior_reProdIm, interior_Icc]
  obtain ⟨h, -, hh, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := square) (((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm))
    ⟨0, by rw [hsq]; constructor <;> simp⟩
    (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  refine ⟨h.symm, ?_⟩
  rw [← hh, ← image_comp, h.symm_comp_self, image_id]
  exact (isClosed_Icc.reProdIm isClosed_Icc).closure_eq

variable {B : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ}

/-- A smoothing which is not empty has points in the open disc. -/
theorem inter_ball_nonempty (hS : S.curve.Nonempty) : (S.curve ∩ ball 0 1).Nonempty := by
  obtain ⟨z, hz⟩ := hS
  rcases (mem_closedBall_zero_iff.1 (S.subset_closedBall hz)).lt_or_eq with h | h
  · exact ⟨z, hz, mem_ball_zero_iff.2 h⟩
  have hz1 := mem_sphere_zero_iff_norm.2 h
  have hzB : z ∈ B := by
    have := S.isRadial.self_of_nhdsWithin self_mem_Iic z hz1
    rw [one_smul] at this
    exact this.1 hz
  obtain ⟨r, hr, hr'⟩ := ((S.isRadial.filter_mono (nhdsWithin_mono 1 Iio_subset_Iic_self)).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨r • z, (hr z hz1).2 hzB, mem_ball_zero_iff.2 ?_⟩
  rw [norm_smul, h, mul_one, Real.norm_of_nonneg hr'.1.le]
  exact hr'.2

/-- Every disc off a smoothing which is not empty is seen through a window beside a strand. -/
theorem AddsDisc.exists_isWindow (h : AddsDisc S T D) (hS : S.curve.Nonempty) :
    ∃ φ, IsWindow S.curve D φ := by
  obtain ⟨g, hg⟩ := h.isDisc
  set W : Set ℂ := ball 0 1 \ S.curve with hW_def
  have hW : IsOpen W := isOpen_ball.sdiff S.isCompact.isClosed
  have hDW : D ⊆ W := fun z hz => ⟨h.subset hz, fun hz' => disjoint_left.1 h.disjoint hz' hz⟩
  have hgD : g 0 ∈ D := hg ▸ mem_image_of_mem g (mem_closedBall_self zero_le_one)
  set U := connectedComponentIn W (g 0) with hU_def
  have hU : IsOpen U := hW.connectedComponentIn
  have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hUW : U ⊆ W := connectedComponentIn_subset _ _
  have hDU : D ⊆ U := by
    refine IsPreconnected.subset_connectedComponentIn ?_ hgD hDW
    rw [← hg]
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image g g.continuous.continuousOn
  -- a point of the curve at the component
  obtain ⟨p, hp, hpS, hpU⟩ : ∃ p ∈ ball (0 : ℂ) 1, p ∈ S.curve ∧ p ∈ closure U := by
    by_contra hcon
    push Not at hcon
    have h1 : ball (0 : ℂ) 1 ⊆ U := by
      refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hU
        ⟨g 0, h.subset hgD, hDU hgD⟩ ?_
      rintro z ⟨hz, hz'⟩
      have hzW : z ∈ W := ⟨hz', fun hzS => hcon z hz' hzS hz⟩
      have h2 : IsPreconnected (insert z U) := hUc.subset_closure (subset_insert z U)
        (insert_subset hz subset_closure)
      exact h2.subset_connectedComponentIn (mem_insert_of_mem z (hDU hgD))
        (insert_subset hzW hUW) (mem_insert z U)
    obtain ⟨z, hz, hz'⟩ := inter_ball_nonempty hS
    exact (hUW (h1 hz')).2 hz
  -- coordinates in which the component is above the curve
  obtain ⟨ρ, hρ, hρb, hρS, w, hw, hwU⟩ : ∃ ρ : ℂ → ℂ, IsOpenEmbedding ρ ∧ range ρ ⊆ ball 0 1 ∧
      (∀ z, ρ z ∈ S.curve ↔ z.im = 0) ∧ ∃ w : ℂ, 0 < w.im ∧ ρ w ∈ U := by
    obtain ⟨ρ, hρ, hρb, hρ0, hρS⟩ :=
      exists_coordinates (S.isFlat p hpS (mem_ball_zero_iff.1 hp)) hpS isOpen_ball hp
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := mem_closure_iff.1 hpU _ hρ.isOpen_range ⟨0, hρ0⟩
    have hw0 : w.im ≠ 0 := fun h1 => (hUW hw).2 ((hρS w).2 h1)
    rcases hw0.lt_or_gt with h1 | h1
    · have him : ∀ z, (Complex.conjCLE z).im = -z.im := fun z => Complex.conj_im z
      refine ⟨ρ ∘ Complex.conjCLE, hρ.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding,
        (range_comp_subset_range _ _).trans hρb, fun z => ?_, Complex.conjCLE w, ?_, ?_⟩
      · rw [Function.comp_apply, hρS, him, neg_eq_zero]
      · rw [him]
        linarith
      · have h2 : Complex.conjCLE (Complex.conjCLE w) = w := Complex.conj_conj w
        rwa [Function.comp_apply, h2]
    · exact ⟨ρ, hρ, hρb, hρS, w, h1, hw⟩
  have hup : ∀ z : ℂ, 0 < z.im → ρ z ∈ U := by
    have h1 : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
    have h2 : ρ '' {z : ℂ | 0 < z.im} ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hρb ⟨z, rfl⟩, fun h3 => (ne_of_gt hz) ((hρS z).1 h3)⟩
    have h3 := (h1.image ρ hρ.continuous.continuousOn).subset_connectedComponentIn ⟨w, hw, rfl⟩ h2
    rw [← connectedComponentIn_eq hwU] at h3
    exact fun z hz => h3 ⟨z, hz, rfl⟩
  -- the disc is moved to the square
  obtain ⟨β, hβ, hβ2, hβ0⟩ := exists_bend_plane
  obtain ⟨q, hq⟩ := exists_image_closedBall_eq_square
  have hsq : (ρ ∘ β ∘ q) '' closedBall 0 1 = (ρ ∘ β) '' square := by
    rw [← hq, ← image_comp]
    rfl
  have hsqU : (ρ ∘ β) '' square ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z.re ∈ Icc (-1 : ℝ) 1 := hz.1
    exact hup _ (hβ0 z (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩))
  obtain ⟨k, hk, hkD⟩ := Jordan.exists_homeomorph_image_disc_eq hU hUc
    g.continuous.continuousOn g.injective.injOn (hg.trans_subset hDU)
    (hρ.continuous.comp (hβ.continuous.comp q.continuous)).continuousOn
    (hρ.injective.comp (hβ.injective.comp q.injective)).injOn (hsq.trans_subset hsqU)
  rw [hg, hsq] at hkD
  have hk' : ∀ z ∉ U, k.symm z = z := fun z hz => by rw [k.symm_apply_eq, hk z hz]
  refine ⟨k.symm ∘ ρ ∘ β, k.symm.isOpenEmbedding.comp (hρ.comp hβ), ?_, ?_, fun z => ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_contra h1
    have h2 := hk _ fun h3 => h1 (hUW h3).1
    rw [Function.comp_apply, k.apply_symm_apply] at h2
    refine h1 ?_
    rw [Function.comp_apply, ← h2]
    exact hρb ⟨β z, rfl⟩
  · rw [image_comp, ← hkD, ← image_comp, k.symm_comp_self, image_id]
  · have h1 : ∀ v, k.symm v ∈ S.curve ↔ v ∈ S.curve := fun v => by
      constructor
      · intro h2
        have h3 := hk _ fun h3 => (hUW h3).2 h2
        rw [k.apply_symm_apply] at h3
        rwa [h3]
      · intro h2
        rwa [hk' v fun h3 => (hUW h3).2 h2]
    rw [Function.comp_apply, h1, Function.comp_apply, hρS, hβ2]

/-- **The neck relation**: the identity of a smoothing with a circle, and with at least one other
strand or circle, is the sum of a morphism that ends with the birth of the circle and of a morphism
that begins with its death. -/
theorem AddsDisc.id_eq_add (h : AddsDisc S T D) (hS : S.curve.Nonempty) :
    ∃ (f : (DiskCob3l.proj B).obj T ⟶ (DiskCob3l.proj B).obj S)
      (g : (DiskCob3l.proj B).obj S ⟶ (DiskCob3l.proj B).obj T),
      𝟙 ((DiskCob3l.proj B).obj T) =
        f ≫ (DiskCob3l.proj B).map h.birth + (DiskCob3l.proj B).map h.death ≫ g := by
  obtain ⟨φ, hφ⟩ := h.exists_isWindow hS
  have key := h.neck hφ
  simp only [Functor.map_comp] at key
  refine ⟨(DiskCob3l.proj B).map (h.merge hφ), (DiskCob3l.proj B).map (h.split hφ) -
    (DiskCob3l.proj B).map (h.tube hφ) ≫ (DiskCob3l.proj B).map h.birth, ?_⟩
  rw [Preadditive.comp_sub, ← add_sub_assoc]
  exact eq_sub_of_add_eq key

end BarNatan.DiskCob3
