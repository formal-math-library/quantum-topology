/-
A homeomorphism of a surface that fixes a puncture acts on the punctured surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.RelatorAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.EuclideanPlane

/-!
# The automorphism of a punctured surface given by a homeomorphism fixing the puncture

A homeomorphism fixing a puncture, of local degree one between two charts at it, takes the small
loop of the one chart to that of the other, so it gives an automorphism of the free group of the
punctured surface with the same effect on the relator.

* `Gauge.SplittingTorsion.exists_relatorAutomorphism_of_chart`.
-/

open Set Filter Topology Metric Module Canon Canon.CassonHeegaard
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace Gauge.SplittingTorsion

/-- A half turn after a map of the plane keeps its local degree. -/
theorem isOrientationPreservingAt_neg_comp {f : EuclideanPlane → EuclideanPlane}
    {v : EuclideanPlane} (hf : IsOrientationPreservingAt f v) :
    IsOrientationPreservingAt (fun w => -f w) v := by
  refine hf.mono fun r ⟨F, hF, hFh⟩ => ?_
  let F' : C(sphere (0 : EuclideanPlane) 1, {w : EuclideanPlane // w ≠ 0}) :=
    ⟨fun u => ⟨-(F u : EuclideanPlane), neg_ne_zero.2 (F u).2⟩, by fun_prop⟩
  refine ⟨F', fun u => ?_, (ContinuousMap.Homotopic.symm ?_).trans hFh⟩
  · show -(F u : EuclideanPlane) = _
    rw [hF u, neg_sub, neg_sub_neg]
  refine homotopic_of_family (fun t u => !₂[Real.cos (Real.pi * t) * (F u : EuclideanPlane) 0 -
      Real.sin (Real.pi * t) * (F u : EuclideanPlane) 1,
      Real.sin (Real.pi * t) * (F u : EuclideanPlane) 0 +
      Real.cos (Real.pi * t) * (F u : EuclideanPlane) 1]) (by fun_prop) (fun t u h => ?_)
    (fun u => ?_) fun u => ?_
  · refine (F u).2 ?_
    have h0 := congrArg (fun w : EuclideanPlane => w 0) h
    have h1 := congrArg (fun w : EuclideanPlane => w 1) h
    simp at h0 h1
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * t)
    ext i
    fin_cases i
    · show (F u : EuclideanPlane) 0 = 0
      linear_combination Real.cos (Real.pi * t) * h0 + Real.sin (Real.pi * t) * h1 -
        (F u : EuclideanPlane) 0 * hcs
    · show (F u : EuclideanPlane) 1 = 0
      linear_combination -Real.sin (Real.pi * t) * h0 + Real.cos (Real.pi * t) * h1 -
        (F u : EuclideanPlane) 1 * hcs
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [F']

variable {S : Type*} [TopologicalSpace S]

/-- A homeomorphism fixing the puncture, of local degree one from the chart `e` to the chart `e₁`,
takes the loop of the first about the puncture to that of the second. -/
theorem exists_relatorAutomorphism_of_chart {ι : Type*} {y : S} {e e₁ : EuclideanPlane → S}
    (he : IsOpenEmbedding e) (he0 : e 0 = y) (he₁ : IsOpenEmbedding e₁) (he₁0 : e₁ 0 = y)
    {x' x'' : ↥({y}ᶜ : Set S)}
    (θ : FreeGroup ι ≃* FundamentalGroup ↥({y}ᶜ : Set S) x') {R : FreeGroup ι} (w : Path x' x'')
    (ℓ ℓ₁ : Path x'' x'')
    (hℓ : ∀ t : I, (ℓ t : S) = e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    (hℓ₁ : ∀ t : I, (ℓ₁ t : S) = e₁ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    (hR : θ R = fromPath (.mk ((w.trans ℓ).trans w.symm))) (f : S ≃ₜ S) (hf : f y = y)
    (hor : IsOrientationPreservingAt
      (fun v => (he₁.toOpenPartialHomeomorph e₁).symm (f (e v))) 0) :
    ∃ (α : FreeGroup ι ≃* FreeGroup ι) (p : Path (f x') (x' : S)),
      θ (α R) = fromPath (.mk ((w.trans ℓ₁).trans w.symm)) ∧
      ∀ z, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set S), S))
          x' (θ (α z)) =
        fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (f : C(S, S)) x'
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set S), S))
            x' (θ z))) := by
  let P := {v : EuclideanPlane // v ≠ 0}
  have hoff : ∀ {e : EuclideanPlane → S}, IsOpenEmbedding e → e 0 = y → ∀ v : P,
      e v ∈ ({y}ᶜ : Set S) := fun he he0 v h =>
    v.2 (he.injective ((mem_singleton_iff.1 h).trans he0.symm))
  let j : C(P, ↥({y}ᶜ : Set S)) := ⟨fun v => ⟨e v, hoff he he0 v⟩,
    (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let j₁ : C(P, ↥({y}ᶜ : Set S)) := ⟨fun v => ⟨e₁ v, hoff he₁ he₁0 v⟩,
    (he₁.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfy : ∀ z : ↥({y}ᶜ : Set S), f z ∈ ({y}ᶜ : Set S) := fun z h =>
    z.2 (f.injective ((mem_singleton_iff.1 h).trans hf.symm))
  let f' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S) :=
    (f.image {y}ᶜ).trans (Homeomorph.setCongr (by rw [f.image_compl, image_singleton, hf]))
  let A : C(sphere (0 : EuclideanPlane) 1, ↥({y}ᶜ : Set S)) :=
    (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S))).comp (j.comp (sphereToPunctured 2))
  set Ψ := fun v => (he₁.toOpenPartialHomeomorph e₁).symm (f (e v)) with hΨ
  have hinv : ∀ v, (he₁.toOpenPartialHomeomorph e₁).symm (e₁ v) = v := fun v =>
    (he₁.toOpenPartialHomeomorph e₁).left_inv (mem_univ v)
  have hrange : ∀ᶠ v in 𝓝 (0 : EuclideanPlane), f (e v) ∈ range e₁ := by
    refine (f.continuous.comp he.continuous).continuousAt.preimage_mem_nhds
      (he₁.isOpen_range.mem_nhds ?_)
    simp [he0, hf]
    exact ⟨0, he₁0⟩
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff.1 hrange
  obtain ⟨r, ⟨F, hF, hFh⟩, hr, hrε⟩ := (hor.and (Ioo_mem_nhdsGT hε)).exists
  have hΨ0 : Ψ 0 = 0 := by
    show (he₁.toOpenPartialHomeomorph e₁).symm (f (e 0)) = 0
    rw [he0, hf, ← he₁0, hinv]
  let sc : C(sphere (0 : EuclideanPlane) 1, P) :=
    ⟨fun u => ⟨r • (u : EuclideanPlane),
      smul_ne_zero hr.ne' (ne_of_mem_sphere u.2 one_ne_zero)⟩, by fun_prop⟩
  have hFA : (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S))).comp (j.comp sc) = j₁.comp F := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show f (e (r • (u : EuclideanPlane))) = e₁ (F u)
    obtain ⟨v, hv⟩ := hεr (y := r • (u : EuclideanPlane)) (by
      rw [dist_zero_right, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
        Real.norm_of_nonneg hr.le]
      exact hrε)
    rw [hF u, zero_add, hΨ0, sub_zero]
    show _ = e₁ ((he₁.toOpenPartialHomeomorph e₁).symm _)
    rw [← hv, hinv]
  have hsc : (sphereToPunctured 2).Homotopic sc := by
    refine homotopic_of_family (fun t u => (1 - t + t * r) • (u : EuclideanPlane))
      (by fun_prop) (fun t u => smul_ne_zero ?_ (ne_of_mem_sphere u.2 one_ne_zero))
      (fun u => by simp [sphereToPunctured]) fun u => by simp [sc]
    nlinarith [t.2.1, t.2.2, hr, mul_nonneg t.2.1 hr.le]
  have hAB : A.Homotopic (j₁.comp (sphereToPunctured 2)) := by
    refine ((ContinuousMap.Homotopic.refl (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S)))).comp
      ((ContinuousMap.Homotopic.refl j).comp hsc)).trans ?_
    rw [hFA]
    exact (ContinuousMap.Homotopic.refl j₁).comp hFh
  obtain ⟨K⟩ := hAB
  have hjℓ : ∀ t, j (sphereToPunctured 2 (boundaryLoop t)) = ℓ t := fun t => Subtype.ext (hℓ t).symm
  have hj₁ℓ : ∀ t, j₁ (sphereToPunctured 2 (boundaryLoop t)) = ℓ₁ t := fun t =>
    Subtype.ext (hℓ₁ t).symm
  let u₀ : sphere (0 : EuclideanPlane) 1 := ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq]⟩
  have hx'' : j (sphereToPunctured 2 u₀) = x'' := by simpa [u₀] using hjℓ 0
  have hx₁ : j₁ (sphereToPunctured 2 u₀) = x'' := by simpa [u₀] using hj₁ℓ 0
  have hAu : A u₀ = f' x'' := congrArg f' hx''
  let τ : Path (f' x'') x'' := (K.evalAt u₀).cast hAu.symm hx₁.symm
  have hτ : ((ℓ.map f'.continuous).trans τ).Homotopic (τ.trans ℓ₁) := by
    have h := (Path.Homotopic.map_trans_evalAt K boundaryLoop).pathCast hAu.symm hx₁.symm
    convert h using 1
    · refine Path.ext (funext fun t => ?_)
      simp only [Path.cast_coe, Path.trans_apply, τ]
      split_ifs
      · exact (congrArg f' (hjℓ _)).symm
      · rfl
    · refine Path.ext (funext fun t => ?_)
      simp only [Path.cast_coe, Path.trans_apply, τ]
      split_ifs
      · rfl
      · exact (hj₁ℓ _).symm
  let p' : Path (f' x') x' := ((w.map f'.continuous).trans τ).trans w.symm
  let Θ := MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph f' x')
  let ρ := Θ.trans (fundamentalGroupMulEquivOfPath p')
  refine ⟨(θ.trans ρ).trans θ.symm, p'.map continuous_subtype_val, ?_, fun z => ?_⟩
  · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hR]
    show (Path.Homotopic.Quotient.mk p').symm.trans
      ((Path.Homotopic.Quotient.mk (((w.trans ℓ).trans w.symm).map f'.continuous)).trans
        (.mk p')) = _
    have hτ' := Path.Homotopic.Quotient.eq.2 hτ
    simp only [p', Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at hτ' ⊢
    simp only [quotient_trans_symm, quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _).symm
      (Path.Homotopic.Quotient.mk (w.map _)), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _).symm
      (Path.Homotopic.Quotient.mk (w.map _)), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (ℓ.map _)), hτ',
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk τ).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, ρ]
    rw [map_equivOfPath]
    refine congrArg _ ?_
    induction θ z using Path.Homotopic.Quotient.ind with | mk γ => rfl

end Gauge.SplittingTorsion
