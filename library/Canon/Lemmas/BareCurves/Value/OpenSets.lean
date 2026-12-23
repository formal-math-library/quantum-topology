/-
Lemmas only: open subsets of a symplectic manifold as open parts.
-/
import Canon.Lemmas.BareCurves.Value.Local
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass

/-!
# Open subsets as open parts

## Main result

* `BareCurves.exists_isOpenPart_of_isOpen`: each open subset of a symplectic manifold is an open
  part.
-/

open Manifold Set SkeinCount TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {i : M → X}

/-- **Each open subset is an open part.** -/
theorem exists_isOpenPart_of_isOpen [FiniteDimensional ℝ E] (h : IsAdmissiblePath closes σ J i)
    {U : Set X} (hU : IsOpen U) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace E X') (_ : IsManifold 𝓘(ℝ, E) ∞ X')
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (o' : Orientation (𝓡 3) M')
      (closes' : C(Circle, OrientedFrameBundle o') → Prop) (σ' : SymplecticForm 𝓘(ℝ, E) X')
      (J' : ℝ → EndoField E X') (i' : M' → X') (φ : X' → X) (ψ : M' → M),
        range φ = U ∧ ∀ t, IsOpenPart closes' σ' (J' t) i' closes σ (J t) i φ ψ := by
  have hi : Continuous i := h.isLagrangianEmbedding.1.contMDiff.continuous
  let X' : Opens X := ⟨U, hU⟩
  let M' : Opens M := ⟨i ⁻¹' U, hU.preimage hi⟩
  have hX (x : X') : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : X' → X) x = .id ℝ E :=
    mfderiv_opens_subtype_val X' x
  obtain ⟨hσ, hσ'⟩ := StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ
  have hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : M' → M) := contMDiff_subtype_val
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : X' → X) := contMDiff_subtype_val
  have h1 (x : X') (v w : TangentSpace 𝓘(ℝ, E) x) :
      pullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : X' → X) σ.toFun x ![v, w] =
        σ.toFun x.1 ![v, w] := by
    refine congrArg (σ.toFun x.1) (funext fun k => ?_)
    fin_cases k
    · exact congrArg (fun L : E →L[ℝ] E => L v) (hX x)
    · exact congrArg (fun L : E →L[ℝ] E => L w) (hX x)
  obtain ⟨σ', hσ''⟩ := exists_symplecticForm (hσ.pullback hφ)
    (by rw [extDeriv_pullback hσ hφ, hσ']; rfl)
    fun x v hv => σ.nondegenerate x.1 v fun w => (h1 x v w).symm.trans (hv w)
  refine ⟨X', _, _, inferInstance, M', _, _, inferInstance, o.restrictOpens M', fun c => closes
    ((OrientedFrameBundle.pushMap (o.restrictOpens_preserves M') (hψ.of_le (by simp)) rfl).comp c),
    σ', fun t x => J t x.1, fun m => ⟨i m.1, m.2⟩, Subtype.val, Subtype.val, Subtype.range_val,
    fun t => ⟨isLocalDiffeomorph_subtype_val _, Subtype.val_injective, hψ, .subtypeVal,
      o.restrictOpens_preserves M', fun _ => Iff.rfl, fun x v w => ?_, fun x v => ?_, fun _ => rfl,
      fun x m hx => ⟨⟨m, show i m ∈ U from hx ▸ x.2⟩, Subtype.ext hx.symm, rfl⟩⟩⟩
  · rw [hσ'', h1, hX]
    rfl
  · rw [hX]
    rfl

end BareCurves
