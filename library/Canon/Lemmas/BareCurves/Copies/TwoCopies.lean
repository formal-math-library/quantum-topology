/-
Lemmas only: two copies of a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Copies.Family
import Canon.Lemmas.BareCurves.Value.OpenFactor
import Canon.Lemmas.BareCurves.Value.OpenSets
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Two copies of a symplectic manifold

The disjoint union of two copies of a symplectic manifold is a local copy of it, and both parts are
open parts of this union.  If closed curves can be counted in the manifold, then also in the union.

## Main results

* `BareCurves.exists_isLocalCopy`: local diffeomorphisms pull back symplectic forms.
* `BareCurves.IsLocalCopy.isOpenPart`: the images of sections are open parts.
* `BareCurves.IsAdmissiblePath.of_isLocalCopy`: counting curves in local copies.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Both copies of a manifold over it. -/
theorem isLocalDiffeomorph_sumElim_id :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Sum.elim id id : X ⊕ X → X) := fun x =>
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => (contMDiff_id.sumElim contMDiff_id).contMDiffAt) (by
      rcases x with x | x
      · rw [← mfderiv_comp_inl, Sum.elim_comp_inl, mfderiv_id]
        exact bijective_id
      · rw [← mfderiv_comp_inr, Sum.elim_comp_inr, mfderiv_id]
        exact bijective_id)

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace E X'] [IsManifold 𝓘(ℝ, E) ∞ X']
  {φ : X' → X}

omit [FiniteDimensional ℝ E] in
/-- **Local diffeomorphisms pull back** symplectic forms with almost complex structures. -/
theorem exists_isLocalCopy (hφ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) :
    ∃ σ' : SymplecticForm 𝓘(ℝ, E) X', IsLocalCopy σ' (pullField φ J) σ J φ := by
  obtain ⟨hσ, hσ'⟩ := StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ
  have h1 (x : X') (v w : TangentSpace 𝓘(ℝ, E) x) :
      pullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ σ.toFun x ![v, w] = σ.toFun (φ x)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w] := by
    refine congrArg (σ.toFun (φ x)) (funext fun k => ?_)
    fin_cases k <;> rfl
  obtain ⟨σ', h2⟩ := exists_symplecticForm (hσ.pullback hφ.contMDiff)
    (by rw [extDeriv_pullback hσ hφ.contMDiff, hσ']; rfl) fun x v hv =>
      (hφ.isInvertible_mfderiv x).injective ((σ.nondegenerate (φ x) _ fun w => by
        obtain ⟨w, rfl⟩ := (hφ.isInvertible_mfderiv x).bijective.surjective w
        exact (h1 x v w).symm.trans (hv w)).trans (map_zero _).symm)
  exact ⟨σ', hφ, fun x v w => h2 ▸ h1 x v w, mfderiv_pullField hφ J⟩

variable {σ' : SymplecticForm 𝓘(ℝ, E) X'} {J' : EndoField E X'} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsEmpty M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X} {i' : M → X'}

/-- **The image of a section** of a local copy is an open part of it. -/
theorem IsLocalCopy.isOpenPart (h : IsLocalCopy σ' J' σ J φ) {s : X → X'}
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s) (hsφ : φ ∘ s = id) :
    IsOpenPart closes σ J i closes σ' J' i' s id := by
  have h1 (x) (v : TangentSpace 𝓘(ℝ, E) x) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (s x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s x v) = v := by
    have h2 := mfderiv_comp x (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (hs.mdifferentiable (by simp) x)
    rw [hsφ, mfderiv_id] at h2
    exact (DFunLike.congr_fun h2 v).symm
  have h2 (x) : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s x) := LeftInverse.injective (h1 x)
  refine ⟨fun x => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hs.contMDiffAt) ⟨h2 x, ?_⟩,
    LeftInverse.injective (congrFun hsφ), contMDiff_id, .id, fun m => isEmptyElim m,
    fun c => isEmptyElim (c 1).1.1, fun x v w => ?_, fun x v => ?_, fun m => isEmptyElim m,
    fun _ m => isEmptyElim m⟩
  · let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s x
    exact LinearMap.surjective_of_injective (f := A.toLinearMap) (h2 x)
  · rw [h.form_eq, h1, h1]
    exact congrArg (fun y : X => σ.toFun y (![v, w] : Fin 2 → E)) (congrFun hsφ x).symm
  · refine (h.isLocalDiffeomorph.isInvertible_mfderiv (s x)).injective ?_
    rw [h1, h.structure_eq, h1]
    exact congrArg (fun y : X => (J y v : E)) (congrFun hsφ x).symm

/-- **Closed curves can be counted in local copies** that are embedded in a vector space. -/
theorem IsAdmissiblePath.of_isLocalCopy (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (h' : IsLocalCopy σ' J' σ J φ) (hX' : ∃ (V : Type) (_ : NormedAddCommGroup V)
      (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V) (w : X' → V),
        IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) :
    IsAdmissiblePath closes σ' (fun _ => J') i' := by
  obtain ⟨V, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  have : T2Space X := hw.isEmbedding.t2Space
  obtain ⟨Ω, hΩ⟩ := h.exists_isRealVolumeForm 0
  have hφ := h'.isLocalDiffeomorph
  have hσ' := h'.isTamed (h.isTamed 0)
  refine ⟨h.isSpinTest, isSmoothFamily_const hσ'.toIsAlmostComplexStructure, fun _ => hσ',
    ⟨⟨.of_subsingleton _, fun m => isEmptyElim m, fun m => isEmptyElim m⟩,
      h.isLagrangianEmbedding.2.1, fun m => isEmptyElim m⟩, ?_, h.exists_isLocalDiffeomorph,
    fun _ => ⟨fun x => (Ω (φ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x),
      fun a ha => ?_, fun x v => ?_, fun x h1 => ?_, fun m => isEmptyElim m⟩, hX'⟩
  · rw [range_eq_empty]
    exact isClosed_empty
  · exact hΩ.contMDiff_apply hφ.contMDiff fun k =>
      (hφ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp (ha k)
  · have h1 : (fun k => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (update v 0 (J' x (v 0)) k)) =
        update (fun k => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (v k)) 0
          (J (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (v 0))) := by
      ext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [h'.structure_eq]
      · simp [hk]
    exact (congrArg (Ω (φ x)) h1).trans (hΩ.map_structure (φ x) _)
  · refine hΩ.ne_zero (φ x) (ContinuousAlternatingMap.ext fun w => ?_)
    choose v hv using fun k => (hφ.isInvertible_mfderiv x).bijective.surjective (w k)
    exact (congrArg (Ω (φ x)) (funext hv)).symm.trans (DFunLike.congr_fun h1 v)

/-- **Two copies** of an embedded manifold are embedded in a vector space. -/
theorem exists_isSmoothEmbedding_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) :
    ∃ w' : X ⊕ X → V × ℝ, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) ∞ w' := by
  have h1 (c : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) ∞ fun x => (w x, c) :=
    hw.contMDiff.prodMk_space contMDiff_const
  have h2 (c : ℝ) : IsEmbedding fun x => (w x, c) :=
    .of_comp (h1 c).continuous continuous_fst hw.isEmbedding
  have h3 (c : ℝ) : closure (range fun x => (w x, c)) ⊆ {q : V × ℝ | q.2 = c} :=
    closure_minimal (range_subset_iff.2 fun _ => rfl)
      (isClosed_eq continuous_snd continuous_const)
  refine ⟨Sum.elim (fun x => (w x, 0)) fun x => (w x, 1), isImmersion_of_injective_mfderiv (by simp)
    ((h1 0).sumElim (h1 1)) fun x => ?_, (h2 0).sumElim (h2 1) ?_ ?_⟩
  · have h4 := mfderiv_comp x (g := Prod.fst) (I' := 𝓘(ℝ, V × ℝ)) (I'' := 𝓘(ℝ, V))
      (contDiff_fst.contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (((h1 0).sumElim (h1 1)).mdifferentiable (by simp) x)
    have h5 : Prod.fst ∘ Sum.elim (fun x => (w x, (0 : ℝ))) (fun x => (w x, 1)) =
        w ∘ Sum.elim id id := by
      ext (x | x) <;> rfl
    rw [h5, mfderiv_comp x (hw.contMDiff.mdifferentiable (by simp) _)
      (isLocalDiffeomorph_sumElim_id.mdifferentiable (by simp) x)] at h4
    refine Injective.of_comp (f := mfderiv 𝓘(ℝ, V × ℝ) 𝓘(ℝ, V) Prod.fst _) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h4]
    exact (hw.isImmersion.injective_mfderiv (by simp) _).comp
      (isLocalDiffeomorph_sumElim_id.isInvertible_mfderiv x).injective
  · refine disjoint_left.2 fun q hq ⟨x, hx⟩ => ?_
    have h6 := h3 0 hq
    rw [← hx] at h6
    exact one_ne_zero h6
  · refine disjoint_right.2 fun q hq ⟨x, hx⟩ => ?_
    have h6 := h3 1 hq
    rw [← hx] at h6
    exact zero_ne_one h6

end BareCurves
