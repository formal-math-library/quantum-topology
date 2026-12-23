import Canon.CobordismSingularities.Proofs.Excision.Comparison.AffineTime
import Canon.CobordismSingularities.Proofs.Excision.Comparison.InnerEnds

/-!
# Smoothing the intervals of families of configurations

A roomy family of configurations, smooth on some faces, deforms among families of configurations
with no new labels to one with smooth end points, keeping it over these faces: the outer end points
are moved by affine changes of time, the inner ones inside the box.

## Main definitions

* `CobordismSingularities.Excision.HasLabelsIn S μ`

## Main results

* `CobordismSingularities.Excision.exists_configIntervals`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}

/-- All labels of a member lie in a set of labels of strata. -/
def HasLabelsIn (S : Set (Σ j, X.Label j)) (μ : ConfigMember X m K) : Prop :=
  ∀ e (v : ConfigValue X), μ.value e = some v → v.1.ofTopology ∈ S

/-- A moved member has the labels of the member. -/
theorem HasLabelsIn.affineTime {S : Set (Σ j, X.Label j)} {μ : ConfigMember X m K}
    (h : HasLabelsIn S μ) (a b : Fin n → ℝ) : HasLabelsIn S (configAffineTime a b μ) :=
  fun e v hv ↦ by
    obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv'
    exact h _ v₀ hv₀

/-- A roomy family of configurations, smooth on some faces, deforms to one with smooth end points,
keeping it over the hyperplanes of these faces and adding no label. -/
theorem exists_configIntervals (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → ConfigMember X m K) (hv : IsConfigFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → ConfigMember X m K, IsConfigFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).base.lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).base.hi i j) ∧
      (∀ S s t, HasLabelsIn S (v s) → HasLabelsIn S (W (s, t))) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ :=
    exists_smoothOuterEnds hv.fieldFamily.isMemberFamily hr hF
  let W₁ : ExtSimplex l × I → ConfigMember X m K :=
    fun q ↦ configAffineTime (a q) (b q) (v q.1)
  have hW₁ : IsConfigFamily W₁ := (hv.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
  have h₁0 : ∀ s, W₁ (s, 0) = v s := fun s ↦ by
    show configAffineTime (a (s, 0)) (b (s, 0)) (v s) = v s
    rw [(hab0 s).1, (hab0 s).2, configAffineTime_one]
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ by
      show configAffineTime (a (s, t)) (b (s, t)) (v s) = v s
      rw [(habF j hj s t hs).1, (habF j hj s t hs).2, configAffineTime_one]
  have hv₁ : IsConfigFamily fun s ↦ W₁ (s, 1) := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  obtain ⟨B, hB, hB0, h₂r, h₂s, hpart, hends, hBF⟩ :=
    exists_boxInnerEnds hv₁.fieldFamily.isMemberFamily h₁r
      (hF.congr fun j hj s hs ↦ congrArg FieldMember.base (h₁F j hj s 1 hs)) h₁s
  let W₂ : ExtSimplex l × I → ConfigMember X m K := fun q ↦ ⟨B q, (W₁ (q.1, 1)).value⟩
  have hW₂ : IsConfigFamily W₂ :=
    IsConfigFamily.congr_part (hv₁.comp ⟨Prod.fst, continuous_fst⟩) hB hpart fun q t ht i ↦ by
      have h := ht i
      rw [(hends q i).1, (hends q i).2] at h
      exact h
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ :=
    exists_concat (IsFam := fun Q _ (u : Q → ConfigMember X m K) ↦ IsConfigFamily u)
      (fun h φ ↦ h.comp φ) (fun C hC hcov h ↦ IsConfigFamily.of_closedCover C hC hcov h)
      hW₁ hW₂ fun s ↦ FieldMember.ext (hB0 s) rfl
  refine ⟨W, hW, fun s ↦ (hW0 s).trans (h₁0 s), by simpa only [hW1] using h₂r,
    by simpa only [hW1] using h₂s, fun S s t hS ↦ ?_, fun j hj s t hs ↦ ?_⟩
  · obtain ⟨t', h | h⟩ := hWmem s t
    · exact h ▸ hS.affineTime _ _
    · exact h ▸ hS.affineTime (a (s, 1)) (b (s, 1))
  · obtain ⟨t', h | h⟩ := hWmem s t
    · exact h.trans (h₁F j hj s t' hs)
    · have h₂ : W₂ (s, t') = W₁ (s, 1) := FieldMember.ext (hBF j hj s t' hs) rfl
      exact h.trans (h₂.trans (h₁F j hj s 1 hs))

end CobordismSingularities.Excision
