import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Signs of maps of a vector space into an oriented manifold

A map of a vector space into an oriented manifold that preserves an orientation of the space
changes sign under a map of the space with negative determinant, and two such maps with one value
compare by a map with positive determinant.

## Main results

* `DiscEmbedding.preservesAt_comp_of_det_neg`: the change of sign.
* `DiscEmbedding.det_pos_of_preservesAt`: the comparison.
-/

open Module Manifold
open scoped Manifold Topology

noncomputable section

namespace DiscEmbedding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
  {o : Orientation J M} {ν : _root_.Orientation ℝ V (Fin (finrank ℝ V))}

/-- A map of negative determinant before a map reversing orientations gives one preserving them. -/
theorem preservesAt_comp_of_det_neg {F : V → V} {G : V → M} {p : V}
    (hG : (Orientation.ofModel 𝓘(ℝ, V) ν).PreservesAt (-o) G (F p))
    (hF : LinearMap.det (fderiv ℝ F p : V →ₗ[ℝ] V) < 0) (hFd : DifferentiableAt ℝ F p)
    (hGd : MDifferentiableAt 𝓘(ℝ, V) J G (F p)) :
    (Orientation.ofModel 𝓘(ℝ, V) ν).PreservesAt o (G ∘ F) p := by
  have hG' : (Orientation.ofModel 𝓘(ℝ, V) (-ν)).PreservesAt o G (F p) := by
    obtain ⟨B, hB, hBo⟩ := hG
    exact ⟨B, hB, (Orientation.PreservesAt.reindex_map_neg_eq_iff B B.finrank_eq _ _).2 hBo⟩
  refine Orientation.PreservesAt.comp hG' ?_ hGd hFd.mdifferentiableAt
  let A : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero (fderiv ℝ F p : V →ₗ[ℝ] V) hF.ne
  have hA : (A : V →ₗ[ℝ] V) = (fderiv ℝ F p : V →ₗ[ℝ] V) := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : V →ₗ[ℝ] V => L v) hA
  · exact (Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq ν).2 (hA ▸ hF)

/-- Two maps preserving the orientations with one value differ by a positive determinant. -/
theorem det_pos_of_preservesAt {G₁ G₂ : V → M} {p q : V}
    (h₁ : (Orientation.ofModel 𝓘(ℝ, V) ν).PreservesAt o G₁ p)
    (h₂ : (Orientation.ofModel 𝓘(ℝ, V) ν).PreservesAt o G₂ q) (he : G₁ p = G₂ q)
    {A : V →ₗ[ℝ] V}
    (hA : ∀ v, (show EM from mfderiv 𝓘(ℝ, V) J G₂ q v) = mfderiv 𝓘(ℝ, V) J G₁ p (A v)) :
    0 < LinearMap.det A := by
  obtain ⟨B₁, hB₁, ho₁⟩ := h₁
  obtain ⟨B₂, hB₂, ho₂⟩ := h₂
  have key : ∀ (y : M) (_ : G₂ q = y) (L : V →L[ℝ] EM)
      (_ : (show V →L[ℝ] EM from mfderiv 𝓘(ℝ, V) J G₂ q) = L),
      ∃ B : V ≃ₗ[ℝ] TangentSpace J y, (∀ v, (show EM from B v) = L v) ∧
        _root_.Orientation.reindex ℝ (TangentSpace J y) (finCongr B.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ V)) B ν) = o.toFun y := by
    rintro y rfl L rfl
    exact ⟨B₂, hB₂, ho₂⟩
  obtain ⟨B, hB, ho⟩ := key (G₁ p) he.symm _ rfl
  set T : V ≃ₗ[ℝ] V := B.trans B₁.symm
  have hT : (T : V →ₗ[ℝ] V) = A := by
    refine LinearMap.ext fun v => B₁.injective ?_
    show B₁ (B₁.symm (B v)) = B₁ (A v)
    rw [B₁.apply_symm_apply]
    exact (hB v).trans ((hA v).trans (hB₁ (A v)).symm)
  rw [← hT]
  refine (Orientation.PreservesAt.reindex_map_eq_self_iff T T.finrank_eq ν).1 ?_
  have h := Orientation.PreservesAt.reindex_map_trans T B₁ T.finrank_eq B₁.finrank_eq
    B.finrank_eq ν
  have hTB : T.trans B₁ = B := LinearEquiv.ext fun v => B₁.apply_symm_apply (B v)
  rw [hTB] at h
  have h2 := h.symm.trans (ho.trans ho₁.symm)
  exact (_root_.Orientation.map _ B₁).injective
    ((_root_.Orientation.reindex ℝ _ (finCongr B₁.finrank_eq)).injective h2)

end DiscEmbedding
