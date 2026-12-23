/-
Reparametrising the values of Morse functions and their parts.
-/
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Bordism.RegularInterval
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Part
import Canon.Lemmas.Manifold.FiberwiseCritical

/-!
# Reparametrised values

An increasing reparametrisation of the values with non-vanishing derivative, which is a
translation near the levels and near the critical values, carries Morse functions to Morse
functions with the same critical points, and parts to parts.  Every orientation-preserving
diffeomorphism is the class of a bordism with a Morse function without critical points.

## Main results

* `BordismPresentation.IsMorseFunctionOn.reparam`: reparametrised Morse functions.
* `BordismPresentation.IsPart.reparam`: reparametrised parts.
* `BordismPresentation.exists_isMorseFunctionOn_ofDiffeo`: Morse functions on cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N A B : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ}
  {φ : ℝ → ℝ}

/-- A function composed with a map of the line with non-vanishing derivative has the same
critical points. -/
theorem isCriticalPoint_reparam_iff (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, deriv φ t ≠ 0) (x : W.carrier) :
    Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (φ ∘ f) x ↔
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x := by
  have hfd : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x :=
    (hf x).mdifferentiableAt (by simp)
  have hφd : DifferentiableAt ℝ φ (f x) := hφ.differentiable (by simp) _
  have h1 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (φ ∘ f) x =
      deriv φ (f x) • mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x := by
    rw [mfderiv_comp x hφd.mdifferentiableAt hfd, mfderiv_eq_fderiv,
      hφd.hasDerivAt.hasFDerivAt.fderiv]
    ext v
    exact mul_comm (G := ℝ) _ _
  constructor
  · rintro ⟨-, h0⟩
    rw [h1] at h0
    exact ⟨hfd, (smul_eq_zero.1 h0).resolve_left (hd _)⟩
  · rintro ⟨-, h0⟩
    refine ⟨hφd.mdifferentiableAt.comp x hfd, ?_⟩
    rw [h1, h0]
    ext v
    exact mul_zero (deriv φ (f x))

/-- Near a value at which the reparametrisation is a translation, a coordinate is translated. -/
theorem exists_forall_abs_lt_eq_add {c : ℝ} (h : φ =ᶠ[𝓝 c] fun t => t + (φ c - c)) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t| < η → φ (c + t) = φ c + t := by
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨η, hη, fun t ht => ?_⟩
  rw [hball (y := c + t) (by rw [Real.dist_eq, add_sub_cancel_left]; exact ht)]
  ring

/-- **Reparametrised Morse functions**: an increasing reparametrisation of the values with
non-vanishing derivative which is a translation near the ends and near the critical values keeps
the function Morse, with the same critical points. -/
theorem IsMorseFunctionOn.reparam {a b : ℝ} (h : IsMorseFunctionOn W f a b)
    (hφ : ContDiff ℝ ∞ φ) (hmono : StrictMono φ) (hd : ∀ t, deriv φ t ≠ 0)
    (ha : φ =ᶠ[𝓝 a] fun t => t + (φ a - a)) (hb : φ =ᶠ[𝓝 b] fun t => t + (φ b - b))
    (hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x →
      φ =ᶠ[𝓝 (f x)] fun t => t + (φ (f x) - f x)) :
    IsMorseFunctionOn W (φ ∘ f) (φ a) (φ b) ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (φ ∘ f) x} =
        {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} := by
  have hiff := isCriticalPoint_reparam_iff (W := W) h.contMDiff hφ hd
  refine ⟨⟨hφ.contMDiff.comp h.contMDiff, hmono h.lt, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩,
    Set.ext hiff⟩
  · obtain ⟨ε, hε, he⟩ := h.inCollar
    obtain ⟨η, hη, hη'⟩ := exists_forall_abs_lt_eq_add ha
    refine ⟨min ε η, lt_min hε hη, fun p hp => ?_⟩
    rw [comp_apply, he p (hp.trans_le (min_le_left _ _)), hη' _ (by
      rw [abs_of_nonneg p.1.2]; exact hp.trans_le (min_le_right _ _))]
  · obtain ⟨ε, hε, he⟩ := h.outCollar
    obtain ⟨η, hη, hη'⟩ := exists_forall_abs_lt_eq_add hb
    refine ⟨min ε η, lt_min hε hη, fun p hp => ?_⟩
    rw [comp_apply, he p (hp.trans_le (min_le_left _ _)), sub_eq_add_neg, hη' _ (by
      rw [abs_neg, abs_of_nonneg p.1.2]; exact hp.trans_le (min_le_right _ _)), ← sub_eq_add_neg]
  · exact ⟨hmono (h.mem_Ioo x hx).1, hmono (h.mem_Ioo x hx).2⟩
  · have hx' := (hiff x).1 hx
    have hev : φ ∘ f =ᶠ[𝓝 x] fun y => f y + (φ (f x) - f x) :=
      h.contMDiff.continuous.continuousAt.eventually (hcrit x hx')
    exact (Manifold.isNondegenerateCriticalPoint_congr_of_eventuallyEq hev).2
      ((Manifold.isNondegenerateCriticalPoint_add_const_iff (I := 𝓡∂ (m + 1)) _).2
        (h.nondegenerate x hx'))

/-- **Reparametrised parts**: a part between two levels near which an increasing
reparametrisation of the values is a translation is a part between the new levels. -/
theorem IsPart.reparam {c d : ℝ} {V : BordismB A B} {j : V.carrier → W.carrier}
    (h : IsPart W f c d V j) (hmono : StrictMono φ)
    (hc : φ =ᶠ[𝓝 c] fun t => t + (φ c - c)) (hd : φ =ᶠ[𝓝 d] fun t => t + (φ d - d)) :
    IsPart W (φ ∘ f) (φ c) (φ d) V j := by
  refine ⟨hmono h.lt, h.contMDiff, h.injective, h.contMDiffOn_invFun, h.isLocalDiffeomorphAt,
    h.preservesAt, ?_, ?_, ?_, fun v hv => ⟨hmono (h.mem_Ioo v hv).1, hmono (h.mem_Ioo v hv).2⟩⟩
  · rw [h.range_eq]
    ext x
    simp only [mem_preimage, comp_apply, mem_Icc, hmono.le_iff_le]
  · obtain ⟨ε, hε, he⟩ := h.inCollar
    obtain ⟨η, hη, hη'⟩ := exists_forall_abs_lt_eq_add hc
    refine ⟨min ε η, lt_min hε hη, fun p hp => ?_⟩
    rw [comp_apply, he p (hp.trans_le (min_le_left _ _)), hη' _ (by
      rw [abs_of_nonneg p.1.2]; exact hp.trans_le (min_le_right _ _))]
  · obtain ⟨ε, hε, he⟩ := h.outCollar
    obtain ⟨η, hη, hη'⟩ := exists_forall_abs_lt_eq_add hd
    refine ⟨min ε η, lt_min hε hη, fun p hp => ?_⟩
    rw [comp_apply, he p (hp.trans_le (min_le_left _ _)), sub_eq_add_neg, hη' _ (by
      rw [abs_neg, abs_of_nonneg p.1.2]; exact hp.trans_le (min_le_right _ _)), ← sub_eq_add_neg]

/-- **Morse functions on cylinders**: the bordism of a diffeomorphism has a Morse function
without critical points on any interval. -/
theorem exists_isMorseFunctionOn_ofDiffeo {a b : ℝ} (hab : a < b)
    (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hg : M.orientation.Preserves N.orientation g) :
    ∃ f : (BordismB.ofDiffeo g hg).carrier → ℝ,
      IsMorseFunctionOn (BordismB.ofDiffeo g hg) f a b ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} = ∅ := by
  obtain ⟨Λ, hΛ, ⟨η₁, hη₁, hΛa⟩, η₂, hη₂, hΛb⟩ := exists_levelReparam hab
  have hΛa0 : Λ a = 0 := by
    have h := hΛa 0 le_rfl hη₁
    rwa [add_zero, collarProfile_zero] at h
  have hΛb1 : Λ b = 1 := by
    have h := hΛb 0 le_rfl hη₂
    rwa [sub_zero, collarProfile_zero, sub_zero] at h
  have hsymm : ∀ t, Λ.symm (Λ t) = t := Λ.symm_apply_apply
  have hmono : StrictMono Λ.symm := fun s t hst => hΛ.lt_iff_lt.1 (by
    rw [Λ.apply_symm_apply, Λ.apply_symm_apply]; exact hst)
  have hderiv : ∀ t, deriv Λ.symm t ≠ 0 := fun t h0 => by
    have h1 : HasDerivAt (Λ ∘ Λ.symm) (deriv Λ (Λ.symm t) * deriv Λ.symm t) t :=
      ((Λ.contMDiff.contDiff.differentiable (by simp)) _).hasDerivAt.comp t
        ((Λ.symm.contMDiff.contDiff.differentiable (by simp)) t).hasDerivAt
    rw [show (Λ ∘ Λ.symm : ℝ → ℝ) = id from funext Λ.apply_symm_apply, h0, mul_zero] at h1
    exact zero_ne_one (h1.unique (hasDerivAt_id t))
  have hnocrit : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1))
      (Λ.symm ∘ cylinderHeight M) x := fun x hx =>
    hderiv _ ((isCriticalPoint_comp_cylinderHeight_iff M x
      ((Λ.symm.contMDiff.contDiff.differentiable (by simp)) _).hasDerivAt).1 hx)
  refine ⟨Λ.symm ∘ cylinderHeight M,
    ⟨Λ.symm.contMDiff.comp (contMDiff_cylinderHeight M), hab, ⟨η₁, hη₁, fun p hp => ?_⟩,
      ⟨η₂, hη₂, fun p hp => ?_⟩, fun x hx => ?_, fun x hx => absurd hx (hnocrit x)⟩,
    eq_empty_of_forall_notMem hnocrit⟩
  · show Λ.symm (cylinderHeight M ((cylinder M).inCollar p)) = _
    rw [cylinderHeight_inCollar, ← hΛa _ (Manifold.halfLineCoord_nonneg p.1) hp, hsymm]
    rfl
  · show Λ.symm (cylinderHeight M ((cylinder M).outCollar (p.1, g.symm p.2))) = _
    rw [cylinderHeight_outCollar, ← hΛb _ (Manifold.halfLineCoord_nonneg p.1) hp, hsymm]
    rfl
  · have h0 : ∀ y : (cylinder M).carrier, cylinderHeight M y = 0 ∨ cylinderHeight M y = 1 →
        y ∈ (𝓡∂ (m + 1)).boundary (cylinder M).carrier := fun y hy => by
      rw [(cylinder M).boundary_eq]
      exact hy.imp (fun hy => (cylinderHeight_preimage_zero M).le hy)
        fun hy => (cylinderHeight_preimage_one M).le hy
    have hI := cylinderHeight_mem_Icc M x
    have ha : a = Λ.symm 0 := by rw [← hΛa0, hsymm]
    have hb : b = Λ.symm 1 := by rw [← hΛb1, hsymm]
    rw [ha, hb]
    exact ⟨hmono (lt_of_le_of_ne hI.1 fun e => hx (h0 x (Or.inl e.symm))),
      hmono (lt_of_le_of_ne hI.2 fun e => hx (h0 x (Or.inr e)))⟩

end BordismPresentation
