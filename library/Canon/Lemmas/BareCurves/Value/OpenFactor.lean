/-
Lemmas only: open parts in open parts, and paths of structures there.
-/
import Canon.Lemmas.BareCurves.PhaseSpinTest
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.Value.Local
import Canon.Lemmas.BareCurves.Value.RestrictValue
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Open parts in open parts

An open part of a symplectic manifold that lies in another one is an open part of it.  Curves can
be counted in the nonempty open parts of a manifold in which they can be counted.

## Main results

* `BareCurves.IsOpenPart.exists_factor`, `BareCurves.IsOpenPart.of_comp`: open parts in open parts.
* `BareCurves.IsAdmissiblePath.of_isOpenPart`: paths of structures of an open part.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {i' : M' → X'} {φ : X' → X} {ψ : M' → M}

section Factor

variable {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {X₁ : Type} [TopologicalSpace X₁]
  [ChartedSpace E₁ X₁] [IsManifold 𝓘(ℝ, E₁) ∞ X₁] {M₁ : Type} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁] {o₁ : Orientation (𝓡 3) M₁}
  {closes₁ : C(Circle, OrientedFrameBundle o₁) → Prop} {i₁ : M₁ → X₁} {φ₁ : X₁ → X} {ψ₁ : M₁ → M}
  {φ₂ : X' → X₁} {ψ₂ : M' → M₁} {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : EndoField E' X'}
  {σ₁ : SymplecticForm 𝓘(ℝ, E₁) X₁} {J₁ : EndoField E₁ X₁} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X}

/-- If an open part lies in another one, then its embedding factors. -/
theorem IsOpenPart.exists_factor (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
    (h₁ : IsOpenPart closes₁ σ₁ J₁ i₁ closes σ J i φ₁ ψ₁) (hr : range φ ⊆ range φ₁) :
    ∃ (φ₂ : X' → X₁) (ψ₂ : M' → M₁), φ₁ ∘ φ₂ = φ ∧ ψ₁ ∘ ψ₂ = ψ := by
  choose φ₂ hφ₂ using fun x => hr (mem_range_self x)
  choose ψ₂ _ hψ₂ using fun m => h₁.exists_eq (φ₂ (i' m)) (ψ m) ((hφ₂ _).trans (h.comm m))
  exact ⟨φ₂, ψ₂, funext hφ₂, funext hψ₂⟩

/-- **Open parts in open parts**: if the embedding of an open part factors over another one, then
it is an open part of this one. -/
theorem IsOpenPart.of_comp (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
    (h₁ : IsOpenPart closes₁ σ₁ J₁ i₁ closes σ J i φ₁ ψ₁) (hφ : φ₁ ∘ φ₂ = φ) (hψ : ψ₁ ∘ ψ₂ = ψ) :
    IsOpenPart closes' σ' J' i' closes₁ σ₁ J₁ i₁ φ₂ ψ₂ := by
  subst hφ hψ
  have hφ₂ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E₁) ∞ φ₂ := fun x =>
    isLocalDiffeomorphAt_of_comp_left h₁.injective (h₁.isLocalDiffeomorph _)
      (h.isLocalDiffeomorph x)
  have hψ₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ₁ := h₁.preserves.isLocalDiffeomorph h₁.contMDiff
  have hψ₂ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ₂ := fun m => (isLocalDiffeomorphAt_of_comp_left
    h₁.isEmbedding.injective (hψ₁ _)
      (h.preserves.isLocalDiffeomorph h.contMDiff m)).contMDiffAt
  have ho : o'.Preserves o₁ ψ₂ := fun m => .of_comp_left (h₁.preserves _) (h.preserves m)
    (h₁.contMDiff.mdifferentiableAt (by simp)) (hψ₂.mdifferentiableAt (by simp))
  have hd (x) (v : TangentSpace 𝓘(ℝ, E') x) : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (φ₁ ∘ φ₂) x v =
      mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) φ₁ (φ₂ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E₁) φ₂ x v) :=
    DFunLike.congr_fun (mfderiv_comp x (h₁.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (hφ₂.mdifferentiable (by simp) _)) v
  refine ⟨hφ₂, h.injective.of_comp, hψ₂, .of_comp hψ₂.continuous h₁.contMDiff.continuous
    h.isEmbedding, ho, fun c => ?_, fun x v w => ?_, fun x v => ?_, fun m => ?_, fun x m hx => ?_⟩
  · rw [h.closes_iff, h₁.closes_iff]
    refine iff_of_eq (congrArg closes (ContinuousMap.ext fun z => ?_))
    refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => ?_
    simp only [ContinuousMap.comp_apply, OrientedFrameBundle.vec_pushMap]
    exact DFunLike.congr_fun (mfderiv_comp _ (h₁.contMDiff.mdifferentiableAt (by simp))
      (hψ₂.mdifferentiableAt (by simp))) _
  · rw [h.form_eq, h₁.form_eq, hd, hd]
    rfl
  · refine (h₁.isLocalDiffeomorph.isInvertible_mfderiv (φ₂ x)).injective ?_
    rw [← hd, h.structure_eq, h₁.structure_eq, hd]
    rfl
  · exact h₁.injective ((h.comm m).trans (h₁.comm (ψ₂ m)).symm)
  · obtain ⟨m', rfl, h2⟩ := h.exists_eq x (ψ₁ m) ((congrArg φ₁ hx).trans (h₁.comm m))
    exact ⟨m', rfl, h₁.isEmbedding.injective h2⟩

end Factor

/-- **Curves can be counted in open parts** of a manifold in which they can be counted. -/
theorem IsAdmissiblePath.of_isOpenPart [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [Nonempty X'] {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : ℝ → EndoField E' X'}
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} (h : IsAdmissiblePath closes σ J i)
    (h' : ∀ t, IsOpenPart closes' σ' (J' t) i' closes σ (J t) i φ ψ) :
    IsAdmissiblePath closes' σ' J' i' := by
  have hφ := (h' 0).isLocalDiffeomorph
  have hφe : IsOpenEmbedding φ := hφ.isLocalHomeomorph.isOpenEmbedding_of_injective (h' 0).injective
  have hψ := (h' 0).contMDiff
  have hψd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := (h' 0).preserves.isLocalDiffeomorph hψ
  obtain ⟨hi, hdim, hi0⟩ := h.isLagrangianEmbedding
  have hc : φ ∘ i' = i ∘ ψ := funext (h' 0).comm
  have hi'c : Continuous i' := hφe.isInducing.continuous_iff.2
    (hc ▸ hi.contMDiff.continuous.comp hψ.continuous)
  have hi's : ContMDiff (𝓡 3) 𝓘(ℝ, E') ∞ i' :=
    (hφ.contMDiff_comp_iff_left hi'c).1 (hc ▸ hi.contMDiff.comp hψ)
  have hd (m) (v : TangentSpace (𝓡 3) m) :
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (i' m) (mfderiv (𝓡 3) 𝓘(ℝ, E') i' m v) =
        mfderiv (𝓡 3) 𝓘(ℝ, E) i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m v) := by
    have h1 := mfderiv_comp m (hφ.mdifferentiable (by simp) _) (hi's.mdifferentiableAt (by simp))
    rw [hc, mfderiv_comp m (hi.contMDiff.mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp))] at h1
    exact (DFunLike.congr_fun h1 v).symm
  obtain ⟨V, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  have : T2Space X := hw.isEmbedding.t2Space
  refine ⟨?_, fun t => ?_, fun t => (h' t).isTamed (h.isTamed t), ⟨⟨?_, hi's, fun m v v' hv => ?_⟩,
    ?_, fun m v v' => ?_⟩, ?_, ?_, fun t => ?_, V, inferInstance, inferInstance, inferInstance,
      w ∘ φ, ?_⟩
  · exact (funext fun c => propext ((h' 0).closes_iff c) : closes' = _) ▸
      h.isSpinTest.comp_pushMap hψ (h' 0).preserves
  · obtain ⟨O, hO, h1, h2⟩ := h.isSmoothFamily t
    have h3 (t) : J' t = pullField φ (J t) := funext (h' t).eq_pullField_structure
    refine ⟨interior O, interior_mem_nhds.2 hO, fun e he => ?_, fun q hq => ?_⟩
    · exact h3 e ▸ isAlmostComplexStructure_pullField hφ (h1 e (interior_subset he))
    · simp only [h3]
      refine (StatementNotions.OpenModuli.contMDiffAt_conj_mfderiv (f := fun _ : ℝ × X' => φ)
        (g := Prod.snd) (σ := fun q => J q.1 (φ q.2)) (hφ.contMDiff.comp contMDiff_snd).contMDiffAt
        contMDiffAt_snd (hφ.isInvertible_mfderiv q.2) ?_).contMDiffWithinAt
      exact (h2.contMDiffAt (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hq.1)
        Filter.univ_mem)).comp q (f := fun q : ℝ × X' => (q.1, φ q.2))
          (contMDiffAt_fst.prodMk (hφ.contMDiff.comp contMDiff_snd).contMDiffAt)
  · exact .of_comp hi'c hφe.continuous (hc ▸ hi.isEmbedding.comp (h' 0).isEmbedding)
  · refine (hψd.mfderivToContinuousLinearEquiv (by simp) m).injective (hi.injective_mfderiv _ ?_)
    exact (hd m v).symm.trans ((congrArg _ hv).trans (hd m v'))
  · exact ((hφ.mfderivToContinuousLinearEquiv (by simp)
      (Classical.arbitrary X')).toLinearEquiv.finrank_eq).trans hdim
  · rw [(h' 0).form_eq, hd, hd]
    exact (congrArg (fun x : X => σ.toFun x (![mfderiv (𝓡 3) 𝓘(ℝ, E) i (ψ m)
      (mfderiv (𝓡 3) (𝓡 3) ψ m v), mfderiv (𝓡 3) 𝓘(ℝ, E) i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m v')] :
        Fin 2 → E)) ((h' 0).comm m)).trans (hi0 _ _ _)
  · have h1 : range i' = φ ⁻¹' range i := ext fun x => ((h' 0).mem_range_iff x).symm
    exact h1 ▸ h.isClosed_range.preimage hφ.contMDiff.continuous
  · obtain ⟨d, hd'⟩ := h.exists_isLocalDiffeomorph
    exact ⟨d ∘ ψ, fun m => (hψd m).comp _ _ (hd' _)⟩
  · obtain ⟨Ω, hΩ⟩ := h.exists_isRealVolumeForm t
    refine ⟨fun x => (Ω (φ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x),
      fun a ha => ?_, fun x v => ?_, fun x h1 => ?_, fun m v => ?_⟩
    · exact hΩ.contMDiff_apply hφ.contMDiff fun k =>
        (hφ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp (ha k)
    · have h1 : (fun k => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (update v 0 (J' t x (v 0)) k)) =
          update (fun k => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (v k)) 0
            (J t (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (v 0))) := by
        ext k
        rcases eq_or_ne k 0 with rfl | hk
        · simp [(h' t).structure_eq]
        · simp [hk]
      exact (congrArg (Ω (φ x)) h1).trans (hΩ.map_structure (φ x) _)
    · refine hΩ.ne_zero (φ x) (ContinuousAlternatingMap.ext fun w => ?_)
      choose v hv using fun k => (hφ.isInvertible_mfderiv x).bijective.surjective (w k)
      exact (congrArg (Ω (φ x)) (funext hv)).symm.trans (DFunLike.congr_fun h1 v)
    · have h1 : Ω (φ (i' m)) (fun k => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (i' m)
          (mfderiv (𝓡 3) 𝓘(ℝ, E') i' m (v k))) = Ω (i (ψ m)) fun k =>
            mfderiv (𝓡 3) 𝓘(ℝ, E) i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m (v k)) :=
        (congrArg (Ω (φ (i' m))) (funext fun k => hd m (v k))).trans
          (congrArg (fun x : X => Ω x (fun k => (mfderiv (𝓡 3) 𝓘(ℝ, E) i (ψ m)
            (mfderiv (𝓡 3) (𝓡 3) ψ m (v k)) : E))) ((h' 0).comm m))
      exact (congrArg Complex.im h1).trans (hΩ.im_eq_zero (ψ m) fun k =>
        mfderiv (𝓡 3) (𝓡 3) ψ m (v k))
  · refine ⟨isImmersion_of_injective_mfderiv (by simp) (hw.contMDiff.comp hφ.contMDiff)
      fun x => ?_, hw.isEmbedding.comp hφe.isEmbedding⟩
    rw [mfderiv_comp x (hw.contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiable (by simp) _)]
    exact (hw.isImmersion.injective_mfderiv (by simp) _).comp
      (hφ.isInvertible_mfderiv x).injective

end BareCurves
