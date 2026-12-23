/-
Complex lines of tamed structures meet positively.
-/
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# Positivity of intersections

Different complex lines of a tamed structure on the product of a contact three-manifold with the
line meet with the sign one.

## Main result

* `EmbeddedContact.IsTamedStructure.volume_pos`
-/

open FarFloer.Taubes Manifold3 Module
open scoped Manifold ContDiff

noncomputable section

namespace EmbeddedContact

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {J : E →ₗ[ℝ] E} {Ω : E [⋀^Fin 4]→ₗ[ℝ] ℝ}
  {e u v w : E}

/-- The value of a form on two complex lines, from their coordinates. -/
private theorem apply_eq_mul (hE : finrank ℝ E = 4) (hJ : ∀ w, J (J w) = -w)
    (hw : LinearIndependent ℝ ![e, J e, w, J w]) {p q : Fin 4 → ℝ}
    (hu : u = p 0 • e + p 1 • J e + p 2 • w + p 3 • J w)
    (hv : v = q 0 • e + q 1 • J e + q 2 • w + q 3 • J w) :
    Ω ![u, J u, v, J v] = ((p 0 * q 2 - p 1 * q 3 - p 2 * q 0 + p 3 * q 1) ^ 2 +
      (p 0 * q 3 + p 1 * q 2 - p 2 * q 1 - p 3 * q 0) ^ 2) * Ω ![e, J e, w, J w] := by
  let B : Basis (Fin 4) ℝ E := basisOfLinearIndependentOfCardEqFinrank hw (by simp [hE])
  have hB : ⇑B = ![e, J e, w, J w] := by simp [B]
  have h0 : B 0 = e := by rw [hB]; rfl
  have h1 : B 1 = J e := by rw [hB]; rfl
  have h2 : B 2 = w := by rw [hB]; rfl
  have h3 : B 3 = J w := by rw [hB]; rfl
  have h4 : Ω ![u, J u, v, J v] = Ω B * B.det ![u, J u, v, J v] :=
    congrArg (fun f : E [⋀^Fin 4]→ₗ[ℝ] ℝ => f _) (Ω.eq_smul_basis_det B)
  have h5 {u : E} {p : Fin 4 → ℝ} (h : u = p 0 • e + p 1 • J e + p 2 • w + p 3 • J w) :
      J u = (-p 1) • B 0 + p 0 • B 1 + (-p 3) • B 2 + p 2 • B 3 := by
    rw [h, h0, h1, h2, h3]
    simp only [map_add, map_smul, hJ]
    module
  rw [h4, ← hB, h5 hu, h5 hv, hu, hv, ← h1, ← h3, ← h0, ← h2, mul_comm, B.det_apply]
  congr 1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove]
  ring

/-- An alternating form that is positive on a complex line and all others is positive on all pairs
of complex lines. -/
private theorem pos_of_forall_pos (hE : finrank ℝ E = 4) (hJ : ∀ w, J (J w) = -w)
    (h : ∀ w, (∀ a b : ℝ, w ≠ a • e + b • J e) → 0 < Ω ![e, J e, w, J w]) (hu : u ≠ 0)
    (hv : ∀ a b : ℝ, v ≠ a • u + b • J u) : 0 < Ω ![u, J u, v, J v] := by
  have hi {w : E} (hw : ∀ a b : ℝ, w ≠ a • e + b • J e) :
      LinearIndependent ℝ ![e, J e, w, J w] := by
    by_contra hi
    exact (h w hw).ne' (Ω.map_linearDependent _ hi)
  by_cases hue : ∃ a b : ℝ, u = a • e + b • J e
  · obtain ⟨a, b, hab⟩ := hue
    have hn : 0 < a ^ 2 + b ^ 2 := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hu (by simp [hab, hb])
        positivity
      · positivity
    have hve (c d : ℝ) : v ≠ c • e + d • J e := fun hc => by
      refine hv ((a ^ 2 + b ^ 2)⁻¹ * (a * c + b * d)) ((a ^ 2 + b ^ 2)⁻¹ * (a * d - b * c)) ?_
      refine smul_right_injective E hn.ne' ?_
      simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hn.ne']
      simp only [hc, hab, map_add, map_smul, hJ]
      module
    rw [apply_eq_mul (p := ![a, b, 0, 0]) (q := ![0, 0, 1, 0]) hE hJ (hi hve) (by simp [hab])
      (by simp)]
    exact mul_pos (by simpa using hn) (h v hve)
  · push Not at hue
    obtain ⟨p, hp⟩ : ∃ p : Fin 4 → ℝ, ∑ i, p i • (![e, J e, u, J u] : Fin 4 → E) i = v :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (((hi hue).span_eq_top_of_card_eq_finrank (by simp [hE])).ge Submodule.mem_top)
    have hp' : v = p 0 • e + p 1 • J e + p 2 • u + p 3 • J u := by
      simp [← hp, Fin.sum_univ_succ, add_assoc]
    rw [apply_eq_mul (p := ![0, 0, 1, 0]) (q := p) hE hJ (hi hue) (by simp) hp']
    refine mul_pos (lt_of_le_of_ne (by positivity) fun h0 => ?_) (h u hue)
    simp at h0
    have h1 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have h2 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact hv (p 2) (p 3) (by simpa [h1, h2] using hp')

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- **Positivity**: different complex lines of a tamed structure meet with the sign one. -/
theorem IsTamedStructure.volume_pos (hX : IsTamedStructure α X) (x : M)
    {u v : ℝ × Space} (hu : u ≠ 0) (hv : ∀ a b : ℝ, v ≠ a • u + b • X x u) :
    0 < EmbeddedContact.volume α x ![u, X x u, v, X x v] := by
  rw [← volumeForm_apply]
  refine pos_of_forall_pos (J := (X x).toLinearMap) (Ω := (volumeForm α x).toAlternatingMap)
    (e := (1, 0)) (by simp) (hX.apply_apply x) (fun w hw => ?_) hu hv
  obtain ⟨h1, h2⟩ := hX.apply_height x
  have h3 : volumeForm α x ![(1, 0), X x (1, 0), w, X x w] =
      Manifold.extDeriv (𝓡 3) α x ![w.2, (X x w).2] := by
    let η : Space [⋀^Fin 3]→L[ℝ] ℝ := Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x
    have h4 (a b : Space) : η ![0, a, b] = 0 := η.map_coord_zero 0 rfl
    have h5 (i : Fin 4) (a b c d : ℝ × Space) : (fun j => ((![a, b, c, d] : Fin 4 → ℝ × Space)
        (i.succAbove j)).2) = ![![b.2, c.2, d.2], ![a.2, c.2, d.2], ![a.2, b.2, d.2],
          ![a.2, b.2, c.2]] i := by
      funext j
      fin_cases i <;> fin_cases j <;> rfl
    have h6 : η ![(X x (1, 0)).2, w.2, (X x w).2] = _ :=
      Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M) (ContinuousLinearMap.mul ℝ ℝ) α
        (Manifold.extDeriv (𝓡 3) α) x (X x (1, 0)).2 w.2 (X x w).2
    have h7 : α x ![(X x (1, 0)).2] = 1 :=
      (congrArg (α x) (Matrix.vec_single_eq_const _)).trans h2.1
    have h8 (b : Space) : Manifold.extDeriv (𝓡 3) α x ![(X x (1, 0)).2, b] = 0 := h2.2 b
    rw [volumeForm_apply, volume, Fin.sum_univ_four, h5, h5, h5, h5]
    change (-1) ^ 0 * (1 : ℝ) * η ![(X x (1, 0)).2, w.2, (X x w).2] +
      (-1) ^ 1 * (X x (1, 0)).1 * η ![0, w.2, (X x w).2] +
      (-1) ^ 2 * w.1 * η ![0, (X x (1, 0)).2, (X x w).2] +
      (-1) ^ 3 * (X x w).1 * η ![0, (X x (1, 0)).2, w.2] = _
    rw [h4, h4, h4, h6, h7, h8, h8]
    simp
  refine lt_of_lt_of_eq (hX.extDeriv_pos x w fun c hc => hw w.1 c ?_) h3.symm
  exact Prod.ext (by simp [h1]) (by simp [hc])

end EmbeddedContact
