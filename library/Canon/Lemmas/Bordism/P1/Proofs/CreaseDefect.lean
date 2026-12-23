/-
The defect of tangent data on two glued fillings.
-/
import Canon.Lemmas.Bordism.P1.CreaseCompare
import Canon.Lemmas.Bordism.P1.GluedIntegral
import Canon.Lemmas.Manifold.Pontryagin.FillingDefect
import Canon.Lemmas.Manifold.Pontryagin.Proofs.SignatureTheorem

/-!
# The defect of two glued fillings

Two fillings of the same manifold with tangent data which near the boundary are read in the same way
have the same defect, three times the signature minus the Pontryagin integral.

## Main results

* `BordismB.IsReadNear.three_mul_sub_eq`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [CompactSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oP : Manifold.Orientation I P}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)] [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)]

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
  {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V]
  {cU : EuclideanHalfSpace 1 × Y → U} {cV : EuclideanHalfSpace 1 × Y → V}
  {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V}
  {u : U → P} {v : V → P}
  {θA θB : ℝ × (ℝ × Y) → (ℝ × (ℝ × E') →L[ℝ] G) × (G →L[ℝ] ℝ × (ℝ × E'))}
  {τU : ℝ × U → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)}
  {τV : ℝ × V → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)} {Z₁ Z₂ : Bounding I P oP}
  {p₁ : Z₁.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
    (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)}
  {p₂ : Z₂.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
    (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)} {δ : ℝ}

/-- **The defect of two glued fillings** whose data are read in the same way near the boundary. -/
theorem IsReadNear.three_mul_sub_eq (hP : IsSeamGluing I J cU cV oU oV oP u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV) (hδ : 0 < δ)
    (h₁ : IsReadNear J cU cV u v θA θB τU τV Z₁ p₁ δ)
    (h₂ : IsReadNear J cU cV u v θA θB τU τV Z₂ p₂ δ)
    (hp₁ : ∀ x ∉ ((𝓡∂ 1).prod I).boundary Z₁.carrier, IsDataAt ((𝓡∂ 1).prod I) p₁ x)
    (hp₂ : ∀ x ∉ ((𝓡∂ 1).prod I).boundary Z₂.carrier, IsDataAt ((𝓡∂ 1).prod I) p₂ x)
    {c₁ c₂ : ℝ} (hc₁ : Z₁.HasPushedIntegral p₁ c₁) (hc₂ : Z₂.HasPushedIntegral p₂ c₂) {n₁ n₂ : ℤ}
    (hn₁ : IsSignature 1 Z₁.orientation n₁) (hn₂ : IsSignature 1 Z₂.orientation n₂) :
    3 * (n₁ : ℝ) - c₁ = 3 * (n₂ : ℝ) - c₂ := by
  obtain ⟨δ₁, hδ₁, hc₁⟩ := hc₁
  obtain ⟨δ₂, hδ₂, hc₂⟩ := hc₂
  obtain ⟨ε, hε, hεm⟩ := exists_between (show 0 < min (min δ₁ δ₂) (δ / 2) by positivity)
  obtain ⟨φ₁, D₁, hφ₁, hφ₁', hφ₁0, hφ₁R, hD₁⟩ := Z₁.exists_tangentData_of_interior hp₁ hε
  obtain ⟨φ₂, D₂, hφ₂, hφ₂', hφ₂0, hφ₂R, hD₂⟩ := Z₂.exists_tangentData_of_interior hp₂ hε
  obtain ⟨h0, rfl⟩ := hc₁ ε φ₁ D₁ hε (hεm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hφ₁ hφ₁' hφ₁0 hφ₁R hD₁
  obtain ⟨-, rfl⟩ := hc₂ ε φ₂ D₂ hε (hεm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    hφ₂ hφ₂' hφ₂0 hφ₂R hD₂
  refine TangentData.three_mul_signature_sub_integral_form_eq
    (fun _ => integral_form_eq_three_mul_signature) hn₁ hn₂ D₁ D₂ hε (fun q hq => ?_)
    fun q hq => h0 q (by linarith [show halfLineCoord q.1 < ε from hq])
  have hq' : halfLineCoord q.1 < ε := hq
  have hE : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnn : ∀ φ : ℝ → ℝ, (∀ t, 0 < deriv φ t) → (∀ t, t ≤ ε → φ t = t + ε) →
      ∀ t, 0 ≤ t → 0 ≤ φ t := fun φ hφ h t ht => by
    have h1 := (strictMono_of_deriv_pos hφ).monotone ht
    rw [h 0 hε.le] at h1
    linarith
  have hm : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t, 0 ≤ t → 0 ≤ φ t) →
      MDifferentiableAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I)
        (Prod.map (halfLineMap φ) (id : P → P)) q := fun φ hφ h =>
    ((contMDiff_halfLineMap hφ h).prodMap contMDiff_id).mdifferentiableAt (by simp)
  have key : ∀ (Z : Bounding I P oP) (p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
      (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)) (φ : ℝ → ℝ)
      (D : TangentData ((𝓡∂ 1).prod I) Z.carrier G), ContDiff ℝ ∞ φ → (∀ t, 0 ≤ t → 0 ≤ φ t) →
      (∀ t, 4 * ε ≤ t → φ t = t) →
      (∀ x, PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p (collarTwist Z.collar φ) x
        (D.toPair x)) →
      PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p (Z.collar ∘ Prod.map (halfLineMap φ) id) q
        ((D.comap Z.isLocalDiffeomorph_collar).toPair q) := fun Z p φ D hφ h hR hD => by
    have h1 := (D.pullsBack_comap Z.isLocalDiffeomorph_collar q).comp (hD (Z.collar q))
      ((Z.isLocalDiffeomorph_collar q).mdifferentiableAt (by simp))
      ((contMDiff_collarTwist Z.isLocalDiffeomorph_collar Z.injective_collar hφ h
        hR).mdifferentiableAt (by simp))
    rwa [show collarTwist Z.collar φ ∘ Z.collar = Z.collar ∘ Prod.map (halfLineMap φ) id from
      funext fun r => collarTwist_apply Z.injective_collar φ r] at h1
  have hi : ∀ (Z : Bounding I P oP) (z : EuclideanHalfSpace 1 × P),
      (show EuclideanSpace ℝ (Fin 1) × E →L[ℝ] EuclideanSpace ℝ (Fin 1) × E from
        mfderiv ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) Z.collar z).IsInvertible := fun Z z =>
    isInvertible_mfderiv (Z.isLocalDiffeomorph_collar z)
  have hgerm : Prod.map (halfLineMap φ₂) (id : P → P) =ᶠ[𝓝 q] Prod.map (halfLineMap φ₁) id := by
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hq'] with r hr
    have hr' : halfLineCoord r.1 ≤ ε := le_of_lt hr
    rw [Prod.map, Prod.map, halfLineMap, halfLineMap, hφ₁0 _ hr', hφ₂0 _ hr']
  have h3 := key Z₁ p₁ φ₁ D₁ hφ₁ (hnn φ₁ hφ₁' hφ₁0) hφ₁R hD₁
  have h4 := (key Z₂ p₂ φ₂ D₂ hφ₂ (hnn φ₂ hφ₂' hφ₂0) hφ₂R hD₂).congr
    (hgerm.fun_comp Z₂.collar)
  obtain ⟨b, hb⟩ := exists_pullsBack_of_isInvertible p₁
    (hi Z₁ (Prod.map (halfLineMap φ₁) (id : P → P) q))
  have hb' : PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p₂ Z₂.collar
      (Prod.map (halfLineMap φ₁) (id : P → P) q) b := by
    rw [Prod.map, halfLineMap, hφ₁0 _ hq'.le] at hb ⊢
    exact h₁.pullsBack_collar hP hU hUi hV hVi h₂ hp₁ hp₂
      (by linarith [halfLineCoord_nonneg q.1])
      (by linarith [hεm.trans_le (min_le_right _ _)]) _ hb
  have hm₁ := hm φ₁ hφ₁ (hnn φ₁ hφ₁' hφ₁0)
  have h5 := h3.of_comp hb hm₁ ((Z₁.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
    (hi Z₁ _).injective (p := fun _ => b)
  have h6 := h4.of_comp hb' hm₁ ((Z₂.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
    (hi Z₂ _).injective (p := fun _ => b)
  have h7 := h5.unique h6 (by
    rw [mfderiv_prodMap ((contMDiff_halfLineMap hφ₁ (hnn φ₁ hφ₁' hφ₁0)).mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    exact (injective_mfderiv_halfLineMap hφ₁ (hnn φ₁ hφ₁' hφ₁0) (hφ₁' _).ne').prodMap injective_id)
  exact ⟨congrArg Prod.fst h7, congrArg Prod.snd h7⟩

end BordismB

end
