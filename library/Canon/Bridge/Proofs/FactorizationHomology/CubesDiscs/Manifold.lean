import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.OpenPiece
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.LocalEquations
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SubmanifoldFamily

/-!
# Framed manifolds as framed submanifolds

A framed manifold is that of a framed submanifold of some `ℝ^r × ℝ^n`.

## Main results

* `FactorizationHomology.FramedManifold.exists_framedSubmanifold`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FactorizationHomology.FramedManifold

open HigherBord (tangentSpace coe_tangentSpace_eq_tangentConeAt)

variable {n : ℕ}

/-- A framed manifold is that of a framed submanifold. -/
theorem exists_framedSubmanifold (G : FramedManifold n) :
    ∃ (r : ℕ) (M : Canon.FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ))),
      M.toFramedManifold (ContinuousLinearMap.id ℝ _) Function.injective_id = G := by
  obtain ⟨r, S, φ, hS, hhom, hG⟩ := G.isFramingGraph
  let h := IsHomeomorph.homeomorph _ hhom
  let vec : S → Fin n → (Fin r → ℝ) × (Fin n → ℝ) := fun p b ↦
    ((φ p).symm (Pi.single b 1) : (Fin r → ℝ) × (Fin n → ℝ))
  have hsymm : ∀ (p : S) (w : Fin n → ℝ),
      (h.symm (p, w)).1.2 = ((φ p).symm w : (Fin r → ℝ) × (Fin n → ℝ)) := fun p w ↦ by
    have e : h.symm (p, w) = ⟨(p, ((φ p).symm w).1), ((φ p).symm w).2⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Prod.ext rfl (((φ p).apply_symm_apply w).symm.trans rfl)
    rw [e]
  have hcont : Continuous vec := continuous_pi fun b ↦ by
    have hc : Continuous fun p : S ↦ (h.symm (p, Pi.single b 1)).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp
        (h.symm.continuous.comp (continuous_id.prodMk continuous_const)))
    simpa only [hsymm] using hc
  let L : ∀ p : S, (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun p ↦
    (tangentSpace S (p : (Fin r → ℝ) × (Fin n → ℝ))).subtype.comp (φ p).symm.toLinearMap
  have hsum : ∀ (p : S) (w : Fin n → ℝ), ∑ b, w b • vec p b = L p w := fun p w ↦ by
    conv_rhs => rw [pi_eq_sum_univ' w]
    simp [L, vec]
  let M : Canon.FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ)) :=
    { carrier := S
      isSubmanifold := HigherBord.isFibrewiseSubmanifold_of_isSubmanifold hS
      vec := vec
      continuous_vec := hcont
      linearIndependent := fun p ↦ Fintype.linearIndependent_iff.2 fun g hg b ↦ by
        rw [hsum] at hg
        have : g = 0 := (φ p).symm.map_eq_zero_iff.1 (Subtype.ext hg)
        exact congrFun this b
      span_eq := fun p ↦ by
        obtain ⟨c, F, -, hF⟩ := hS p.1 p.2
        rw [← coe_tangentSpace_eq_tangentConeAt hF p.2, Submodule.span_eq]
        refine le_antisymm (Submodule.span_le.2 ?_) fun v hv ↦ ?_
        · rintro _ ⟨b, rfl⟩
          exact ((φ p).symm (Pi.single b 1)).2
        · have : v = ∑ b, φ p ⟨v, hv⟩ b • vec p b := by
            rw [hsum]
            exact (congrArg Subtype.val ((φ p).symm_apply_apply ⟨v, hv⟩)).symm
          rw [this]
          exact Submodule.sum_mem _ fun b _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self b)) }
  refine ⟨r, M, FramedManifold.ext ?_⟩
  show M.framingGraph _ = _
  rw [hG]
  have hfr : ∀ (p : S) w, M.frameMap p w = L p w := fun p w ↦
    (M.frameMap_apply p w).trans (hsum p w)
  ext g
  constructor
  · rintro ⟨p, w, rfl⟩
    refine ⟨p, (φ p).symm w, ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun z ↦ (toInf r n (p : (Fin r → ℝ) × (Fin n → ℝ)), toInf r n z, w)) (hfr p w)
  · rintro ⟨p, u, rfl⟩
    refine ⟨p, φ p u, ?_⟩
    have : M.frameMap p (φ p u) = (u : (Fin r → ℝ) × (Fin n → ℝ)) :=
      (hfr p _).trans (congrArg Subtype.val ((φ p).symm_apply_apply u))
    exact congrArg (fun z ↦ (toInf r n (p : (Fin r → ℝ) × (Fin n → ℝ)), toInf r n z, φ p u))
      this.symm

end FactorizationHomology.FramedManifold
