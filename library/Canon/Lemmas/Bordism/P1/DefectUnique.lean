/-
A p₁-structure has at most one Hirzebruch defect when Hirzebruch's formula holds.
-/
import Canon.Lemmas.Bordism.P1.DefectData
import Canon.Lemmas.Manifold.Pontryagin.FillingDefect

/-!
# Uniqueness of the Hirzebruch defect

The integral of the Pontryagin form of adapted data minus three times the signature does not depend
on the filling, by Hirzebruch's formula for closed four-manifolds, which is a hypothesis here.  So a
p₁-structure has at most one Hirzebruch defect, and it can be found from any filling, over any model
of the boundary.

## Main results

* `Manifold.TangentData.IsAdapted.integral_form_sub_eq`: the independence of the filling.
* `BordismB.IsHirzebruchDefect.eq_of_isAdapted`: the defect from adapted data on any filling.
* `BordismB.IsHirzebruchDefect.eq_of_signatureFormula`: uniqueness.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

variable (hH : ∀ (n : ℕ) (V : BordismB.ClosedOrientedManifold 4)
  (D : TangentData (𝓡 4) V.carrier
    ((ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin n → EuclideanSpace ℝ (Fin 4)))),
  integral (𝓡 4) V.orientation D.form = 3 * (BordismPresentation.Signature.signature V : ℝ))
include hH

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace (CollarModel E)] [BorelSpace (CollarModel E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {W : BordismB.Bounding I P o} {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G)} {R : ℝ} {n : ℤ}

/-- **The defect of adapted data** does not depend on the filling and the data, and diffeomorphisms
respect it. -/
theorem Manifold.TangentData.IsAdapted.integral_form_sub_eq
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace (CollarModel E')] [BorelSpace (CollarModel E')]
    {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {P' : Type} [TopologicalSpace P'] [ChartedSpace H' P'] [IsManifold I' ∞ P']
    {o' : Manifold.Orientation I' P'} {W' : BordismB.Bounding I' P' o'} {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
    {D' : TangentData ((𝓡∂ 1).prod I') W'.carrier ((Fin 4 → ℂ) × G')} {β : ℝ → P1Lift o 0}
    {hβ : P1Lift.IsSmoothFamily β} {β' : ℝ → P1Lift o' 0}
    {hβ' : P1Lift.IsSmoothFamily β'} (ψ : P ≃ₘ^∞⟮I, I'⟯ P') (hψ : o.Preserves o' ψ)
    (h : ∀ t < R, ∀ (x : P) (v : TangentSpace I x),
      (β t).toFun x (0, v) = (β' t).toFun (ψ x) (0, mfderiv I I' ψ x v))
    (hR : 0 < R) (hD : D.IsAdapted hβ R) (hD' : D'.IsAdapted hβ' R)
    (hn : IsSignature 1 W.orientation n) {n' : ℤ} (hn' : IsSignature 1 W'.orientation n') :
    integral ((𝓡∂ 1).prod I) W.orientation D.form - 3 * (n : ℝ) =
      integral ((𝓡∂ 1).prod I') W'.orientation D'.form - 3 * (n' : ℝ) := by
  have h₁ := hD.enlarge (ContinuousLinearMap.inl ℝ G G') (ContinuousLinearMap.fst ℝ G G')
    fun _ => rfl
  have h₂ := hD'.enlarge (ContinuousLinearMap.inr ℝ G G') (ContinuousLinearMap.snd ℝ G G')
    fun _ => rfl
  have h₃ := three_mul_signature_sub_integral_form_eq_of_diffeomorph hH ψ hψ hn hn' _ _ hR
    (fun p hp => (h₁ p hp).trans (h₂.agreeAt_comap_of_eq ψ.isLocalDiffeomorph h
      (isLocalDiffeomorph_collar_comp W' ψ) (fun _ => rfl) hp).symm)
    fun p hp => h₁.form_eq_zero hp
  rw [form_enlarge, form_enlarge] at h₃
  linarith

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {q : Manifold.Orientation (𝓡 3) M} {α : P1Lift q 0}
  {s s' : ℝ}

/-- **The Hirzebruch defect from adapted data on any filling**, over any model of the boundary. -/
theorem IsHirzebruchDefect.eq_of_isAdapted (h : IsHirzebruchDefect α s) (ψ : P ≃ₘ^∞⟮I, 𝓡 3⟯ M)
    (hψ : o.Preserves q ψ) {β : P1Lift q 0} (hαβ : α.Homotopic β) (hβ : IsSmoothP1 β)
    {γ : P1Lift o 0} {hγ : P1Lift.IsSmoothFamily fun _ : ℝ => γ}
    (hγβ : ∀ (x : P) (v : TangentSpace I x),
      γ.toFun x (0, v) = β.toFun (ψ x) (0, mfderiv I (𝓡 3) ψ x v))
    (hR : 0 < R) (hD : D.IsAdapted hγ R) (hn : IsSignature 1 W.orientation n) :
    s = integral ((𝓡∂ 1).prod I) W.orientation D.form - 3 * (n : ℝ) := by
  borelize BoundingModel
  obtain ⟨δ, hδ, V, m, k, D', hαδ, hm, hD', rfl⟩ := h.exists_isAdapted
  obtain ⟨k', D'', hD''⟩ := Manifold.exists_isAdapted V (isSmoothFamily_const hβ) R
  rw [hD.integral_form_sub_eq hH ψ hψ (fun _ _ => hγβ) hR hD'' hn hm,
    hD'.integral_form_eq_of_homotopic (P1Lift.homotopic_equivalence.trans
      (P1Lift.homotopic_equivalence.symm hαδ) hαβ) one_pos hR hD'']

/-- **A p₁-structure has at most one Hirzebruch defect**, when the Pontryagin integral of every
closed oriented four-manifold is three times its signature. -/
theorem IsHirzebruchDefect.eq_of_signatureFormula (h : IsHirzebruchDefect α s)
    (h' : IsHirzebruchDefect α s') : s = s' := by
  borelize BoundingModel
  obtain ⟨β, hβ, W, n, k, D, hαβ, hn, hD, rfl⟩ := h'.exists_isAdapted
  exact h.eq_of_isAdapted hH (Diffeomorph.refl (𝓡 3) M ∞) (Manifold.Orientation.Preserves.id q) hαβ
    hβ (fun x v => congrArg (fun u => β.toFun x (0, u))
      (DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) v).symm) one_pos hD hn

end BordismB

end
