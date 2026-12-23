/-
A surface is glued from an open disc and the complement of a point.
-/
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Surface.Basic
import Canon.HomologyTheories.Proofs.Surface.GoodCover
import Canon.HomologyTheories.Proofs.Surface.Planar
import Canon.Lemmas.Surface.GenusReduction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Filling a puncture

An open embedding of the plane in a surface `X` gives a height that is `-1` on the closed unit
disc, `1` off the open disc of radius two and the rescaled norm in between.  It is a collar-gluing
of `X` from an open disc and the complement of a closed disc, a copy of `X` without the centre,
along an annulus.

## Main results

* `HomologyTheories.exists_isCollarGluing_puncture`
* `HomologyTheories.IsBuiltFromDisks.of_puncture`: a surface is built from disks if it is after
  the removal of one point.
-/

universe u

open Set Metric Topology FactorizationHomology

namespace HomologyTheories

/-- The open annulus between the circles of radius one and two is the product of the interval
`(-1, 1)` with the circle, the first coordinate being the rescaled norm. -/
theorem exists_annulus_homeomorph :
    ∃ τ : ({z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} : Set ℂ) ≃ₜ Ioo (-1 : ℝ) 1 × Circle,
      ∀ z, ((τ z).1 : ℝ) = 2 * ‖(z : ℂ)‖ - 3 := by
  have hn : ∀ z : ({z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} : Set ℂ), (z : ℂ) ≠ 0 := fun z h => by
    have := z.2.1
    rw [h, norm_zero] at this
    linarith
  have hmem : ∀ p : Ioo (-1 : ℝ) 1 × Circle,
      ((((p.1 : ℝ) + 3) / 2 : ℝ) : ℂ) * (p.2 : ℂ) ∈ ({z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} : Set ℂ) ∧
        ‖((((p.1 : ℝ) + 3) / 2 : ℝ) : ℂ) * (p.2 : ℂ)‖ = ((p.1 : ℝ) + 3) / 2 := by
    intro p
    obtain ⟨h₁, h₂⟩ := p.1.2
    have e : ‖((((p.1 : ℝ) + 3) / 2 : ℝ) : ℂ) * (p.2 : ℂ)‖ = ((p.1 : ℝ) + 3) / 2 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [mem_ofPred_eq, e]; constructor <;> linarith, e⟩
  refine ⟨{
    toFun := fun z => (⟨2 * ‖(z : ℂ)‖ - 3, by linarith [z.2.1], by linarith [z.2.2]⟩,
      ⟨(‖(z : ℂ)‖⁻¹ : ℝ) * (z : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hn z))])⟩)
    invFun := fun p => ⟨_, (hmem p).1⟩
    left_inv := fun z => Subtype.ext ?_
    right_inv := fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun z => rfl⟩
  · change (((2 * ‖(z : ℂ)‖ - 3 + 3) / 2 : ℝ) : ℂ) * (((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (z : ℂ)) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hn z)), Complex.ofReal_one, one_mul]
  · change 2 * ‖((((p.1 : ℝ) + 3) / 2 : ℝ) : ℂ) * (p.2 : ℂ)‖ - 3 = p.1
    rw [(hmem p).2]
    ring
  · change ((‖((((p.1 : ℝ) + 3) / 2 : ℝ) : ℂ) * (p.2 : ℂ)‖⁻¹ : ℝ) : ℂ) *
      (((((p.1 : ℝ) + 3) / 2 : ℝ) : ℂ) * (p.2 : ℂ)) = p.2
    rw [(hmem p).2, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by linarith [p.1.2.1]), Complex.ofReal_one, one_mul]
  · refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (Continuous.subtype_mk ?_ _)
    exact (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_subtype_val).inv₀
      fun z => norm_ne_zero_iff.2 (hn z))).mul continuous_subtype_val
  · fun_prop

variable {X : Type*} [TopologicalSpace X]

/-- An open embedding of the plane in a surface gives a collar-gluing of the surface from an open
disc and a copy of the complement of the centre, along an annulus. -/
theorem exists_isCollarGluing_puncture (hX : IsCollarGluing.IsManifold 2 X) {φ : ℂ → X}
    (hφ : IsOpenEmbedding φ) :
    ∃ f : C(X, ℝ), IsCollarGluing 2 f ∧
      Nonempty (f ⁻¹' Ico (-1 : ℝ) 1 ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      Nonempty (f ⁻¹' Ioc (-1 : ℝ) 1 ≃ₜ ({φ 0}ᶜ : Set X)) ∧
      Nonempty ((f ⁻¹' {(0 : ℝ)}) × ℝ ≃ₜ Circle × ℝ) := by
  have : T2Space X := hX.1
  let h : ℂ → ℝ := fun z => max (-1) (min (2 * ‖z‖ - 3) 1)
  have hfar : ∀ z : ℂ, 2 ≤ ‖z‖ → h z = 1 := fun z hz => by
    change max (-1 : ℝ) (min (2 * ‖z‖ - 3) 1) = 1
    rw [min_eq_right (by linarith)]
    norm_num
  let g : X → ℝ := Function.extend φ h fun _ => 1
  have hgφ : ∀ z, g (φ z) = h z := fun z => hφ.injective.extend_apply _ _ _
  have hgout : ∀ x, x ∉ range φ → g x = 1 := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hx ⟨z, hz⟩
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hx
      refine hφ.continuousAt_iff.1 ?_
      rw [show g ∘ φ = h from funext hgφ]
      exact (by fun_prop : Continuous h).continuousAt
    · have hK : IsClosed (φ '' closedBall 0 2) :=
        ((isCompact_closedBall _ _).image hφ.continuous).isClosed
      refine (continuousAt_const (y := (1 : ℝ))).congr
        (Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds
          fun h' => hx (image_subset_range _ _ h')) fun y hy => ?_)
      by_cases hy' : y ∈ range φ
      · obtain ⟨z, rfl⟩ := hy'
        rw [hgφ, hfar z]
        by_contra h'
        exact hy ⟨z, mem_closedBall_zero_iff.2 (le_of_not_ge h'), rfl⟩
      · exact (hgout y hy').symm
  let f : C(X, ℝ) := ⟨g, hg⟩
  have hIcc : ∀ x, f x ∈ Icc (-1 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hx
      change g (φ z) ∈ Icc (-1 : ℝ) 1
      rw [hgφ]
      exact clamp_mem_Icc _
    · change g x ∈ Icc (-1 : ℝ) 1
      rw [hgout x hx]
      norm_num
  have himage : ∀ S : Set ℝ, (1 : ℝ) ∉ S → f ⁻¹' S = φ '' (h ⁻¹' S) := fun S hS => by
    ext x
    by_cases hx : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hx
      rw [hφ.injective.mem_set_image, mem_preimage, mem_preimage]
      exact iff_of_eq (congrArg (· ∈ S) (hgφ z))
    · refine iff_of_false (fun h' => hS ?_) fun h' => hx (image_subset_range _ _ h')
      rw [← hgout x hx]
      exact h'
  let σ (S : Set ℝ) (hS : (1 : ℝ) ∉ S) : f ⁻¹' S ≃ₜ h ⁻¹' S :=
    (Homeomorph.setCongr (himage S hS)).trans (hφ.isEmbedding.homeomorphImage _).symm
  have hIoo : h ⁻¹' Ioo (-1 : ℝ) 1 = {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} := by
    ext z
    rw [mem_preimage, clamp_mem_Ioo_iff, mem_Ioo, mem_ofPred_eq]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  obtain ⟨τ, hτ⟩ := exists_annulus_homeomorph
  let T := (σ (Ioo (-1 : ℝ) 1) (by simp)).trans ((Homeomorph.setCongr hIoo).trans τ)
  have hT : ∀ x : f ⁻¹' Ioo (-1 : ℝ) 1, ((T x).1 : ℝ) = f x := fun x => by
    have h₁ : φ ((σ (Ioo (-1 : ℝ) 1) (by simp) x : ℂ)) = (x : X) :=
      congrArg Subtype.val ((hφ.isEmbedding.homeomorphImage _).apply_symm_apply
        (Homeomorph.setCongr (himage _ (by simp)) x))
    have h₂ : 1 < ‖(σ (Ioo (-1 : ℝ) 1) (by simp) x : ℂ)‖ ∧
        ‖(σ (Ioo (-1 : ℝ) 1) (by simp) x : ℂ)‖ < 2 :=
      hIoo.subset (σ (Ioo (-1 : ℝ) 1) (by simp) x).2
    have h₃ : ((T x).1 : ℝ) = 2 * ‖(σ (Ioo (-1 : ℝ) 1) (by simp) x : ℂ)‖ - 3 := hτ _
    rw [h₃, ← h₁]
    exact ((hgφ _).trans (clamp_eq_self ⟨by linarith [h₂.1], by linarith [h₂.2]⟩)).symm
  have hcirc : IsCollarGluing.IsManifold 1 Circle :=
    IsCollarGluing.isManifold_addCircle.of_homeomorph (AddCircle.homeomorphCircle one_ne_zero)
  have hf : IsCollarGluing 2 f :=
    isCollarGluing_of_trivialization f hX hIcc hcirc fun t =>
      ⟨trivializationOfHomeomorph _ T fun z => Subtype.ext (hT z), mem_univ _⟩
  have hIco : h ⁻¹' Ico (-1 : ℝ) 1 = ball 0 2 := by
    ext z
    have : -1 ≤ max (-1 : ℝ) (min (2 * ‖z‖ - 3) 1) := le_max_left _ _
    simp only [h, mem_preimage, mem_Ico, this, true_and, mem_ball_zero_iff, max_lt_iff,
      min_lt_iff, lt_self_iff_false, or_false]
    constructor
    · intro h'; linarith [h'.2]
    · intro h'; exact ⟨by norm_num, by linarith⟩
  have hIoc : f ⁻¹' Ioc (-1 : ℝ) 1 = (φ '' closedBall 0 1 ∪ ∅)ᶜ := by
    ext x
    by_cases hx : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hx
      rw [union_empty, mem_compl_iff, hφ.injective.mem_set_image, mem_closedBall_zero_iff, not_le,
        mem_preimage, mem_Ioc]
      change -1 < g (φ z) ∧ g (φ z) ≤ 1 ↔ _
      rw [hgφ]
      simp only [h, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff, max_le_iff, min_le_iff,
        le_refl, or_true, and_true]
      constructor
      · intro h'; linarith [h'.1.1]
      · intro h'; exact ⟨⟨by linarith, by norm_num⟩, by norm_num⟩
    · refine iff_of_true ?_ ?_
      · change g x ∈ Ioc (-1 : ℝ) 1
        rw [hgout x hx]
        norm_num
      · rintro (h' | h')
        exacts [hx (image_subset_range _ _ h'), h']
  refine ⟨f, hf, ⟨?_⟩, ?_, ?_⟩
  · exact (σ _ (by simp)).trans ((Homeomorph.setCongr hIco).trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (0 : ℂ) two_pos).symm).trans
      ((OpenPartialHomeomorph.univBall (0 : ℂ) 2).toHomeomorphSourceTarget.symm.trans
        ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (0 : ℂ) 2)).trans
          ((Homeomorph.Set.univ ℂ).trans
            Complex.orthonormalBasisOneI.repr.toHomeomorph)))))
  · obtain ⟨e⟩ := RadialCollapse.nonempty_homeomorph_compl_closedBall hφ (C := (∅ : Set X))
      isClosed_empty (disjoint_empty _)
    exact ⟨(Homeomorph.setCongr hIoc).trans (e.trans (Homeomorph.setCongr (by rw [union_empty])))⟩
  · obtain ⟨e⟩ := hf.nonempty_homeomorph_prod_real
    exact ⟨e.symm.trans (T.trans ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr
      ((Homeomorph.setCongr Ioo_eq_ball).trans Homeomorph.unitBall.symm))))⟩

/-- A surface is built from disks as soon as the complement of the centre of an embedded plane is
finitary and built from disks. -/
theorem IsBuiltFromDisks.of_puncture (hX : IsCollarGluing.IsManifold 2 X) {φ : ℂ → X}
    (hφ : IsOpenEmbedding φ) (hF : IsFinitaryManifold 2 ({φ 0}ᶜ : Set X))
    (hB : IsBuiltFromDisks.{u} ({φ 0}ᶜ : Set X)) : IsBuiltFromDisks.{u} X := by
  obtain ⟨f, hf, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := exists_isCollarGluing_puncture hX hφ
  exact of_gluing hf ((isFinitaryManifold_euclidean 2).of_homeomorph a.symm)
    (hF.of_homeomorph b.symm)
    (hasDiskGluing_circle_prod_real.isFinitaryManifold.of_homeomorph c.symm)
    (of_disk (a.trans (Homeomorph.uniqueProd (Fin 1) _).symm))
    (hB.congr b.symm) ((of_hasDiskGluing hasDiskGluing_circle_prod_real).congr c.symm)

end HomologyTheories
