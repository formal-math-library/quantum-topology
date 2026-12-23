import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Intervals
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Model
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedFamily
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedIdentity
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.SmoothingMove

/-!
# Roomy families of structured configurations can be smoothed

A roomy family of configurations, smooth on some faces, deforms first to one with smooth end
points and then, by moving its strata along a banded smoothing with their values, to one whose
members come from a tuple of bordisms.  As families of configurations glue the two deformations
compose.

## Main results

* `CobordismSingularities.Structured.Excision.hasConfigSmoothing`
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

/-- **Roomy families of configurations can be smoothed.** -/
theorem hasConfigSmoothing
    [∀ j : Fin (k + 1), ContinuousSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j)]
    [∀ j : Fin (k + 1), T2Space (X.Frame j)] (hk : k ≤ n) (hX : IsLinkData X)
    (hL : IsLinkFamily X) (hP : HasLinkProjections X) (m : ℕ) (K : Fin n → ℕ) :
    HasConfigSmoothing X m K := by
  intro l F v hv hr hF
  obtain ⟨W₁, hW₁, hW₁0, hr₁, hsmooth, hcod, hW₁F⟩ := exists_configIntervals F v hv hr hF
  let v₁ : ExtSimplex l → ConfigMember X m K := fun s ↦ W₁ (s, 1)
  have hv₁ : IsConfigFamily v₁ := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  have hF₁ : IsSmoothOnFaces n F fun s ↦ (v₁ s).base :=
    hF.congr fun j hj s hs ↦ congrArg FieldMember.base (hW₁F j hj s 1 hs)
  obtain ⟨b, foot, ψ, D, hmove, hfix, htuple, hroomy⟩ :=
    hv₁.exists_configMove hX hk hr₁ hF₁
  have hv' : IsConfigFamily fun q : ExtSimplex l × I ↦ v₁ q.1 :=
    hv₁.comp ⟨Prod.fst, continuous_fst⟩
  let W₂ : ExtSimplex l × I → ConfigMember X m K :=
    movedMember (fun q : ExtSimplex l × I ↦ v₁ q.1) b foot ψ D
  have hW₂ : IsConfigFamily W₂ := hmove.isConfigFamily hv' hk hX hL
  have hkeep : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → W₂ (s, t) = v₁ s := fun s t ht ↦ by
    obtain ⟨hb, hfoot, hψ⟩ := hfix s t ht
    exact hmove.movedMember_eq hv' hk (q := (s, t)) hb hfoot hψ
  obtain ⟨W, hW, hW0, hW1, hWor⟩ := exists_concat
    (IsFam := fun Q _ (w : Q → ConfigMember X m K) ↦ IsConfigFamily w)
    (fun hw φ ↦ hw.comp φ) (fun C hC hcov hw ↦ IsConfigFamily.glue hP C hC hcov hw)
    hW₁ hW₂ fun s ↦ hkeep s 0 (Or.inl rfl)
  have hbase : (fun s ↦ (W (s, 1)).base) = fun s ↦ b (s, 1) := funext fun s ↦ by
    rw [hW1]
    rfl
  have hstrata : ∀ (S : Set (Fin (k + 1))) s t, (∀ s', HasStrataIn S (v s')) →
      HasStrataIn S (W₁ (s, t)) := fun S s t hS e u hu ↦ by
    obtain ⟨j, hj, hju⟩ := hcod (Fin.val '' S) s t (fun e' u' hu' ↦ ⟨u'.1, hS s e' u' hu', rfl⟩)
      e u hu
    rwa [Fin.ext hju] at hj
  refine ⟨W, hW, fun s ↦ (hW0 s).trans (hW₁0 s), ?_, hbase ▸ hroomy, fun S s t hS ↦ ?_,
    fun j hj s t hs ↦ ?_⟩
  · rw [hbase]
    exact htuple hsmooth
  · obtain ⟨t', ht' | ht'⟩ := hWor s t <;> rw [ht']
    · exact hstrata S s t' hS
    · exact fun e u hu ↦
        hmove.hasStrataIn_movedMember hv' (q := (s, t')) (hstrata S s 1 hS) hu
  · obtain ⟨t', ht' | ht'⟩ := hWor s t <;> rw [ht']
    · exact hW₁F j hj s t' hs
    · exact (hkeep s t' (Or.inr ⟨j, hj, hs⟩)).trans (hW₁F j hj s 1 hs)

end CobordismSingularities.Structured.Excision
