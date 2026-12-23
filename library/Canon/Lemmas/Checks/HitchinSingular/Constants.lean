/-
Hitchin's formula with potentials that differ by constants.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.FormulaOperator

/-!
# Potentials that differ by constants

Two families of potentials that differ by constants on the irreducible locus, for every point of
Teichmüller space, give by Hitchin's formula operators that differ by numbers.

## Main result

* `HitchinSingular.exists_eq_add_smul_of_isFormulaFamily`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {k : ℕ+} {F F' : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
  {H : Fin r → irreducibleModuli g n d → ℝ}
  {X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  {u u' : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The derivative along the part of type `(1, 0)` of a tangent vector of functions that differ by
constants. -/
theorem exists_isHolomorphicDerivative_sub {M : Type*} {A A' B B' : ℝ → M → ℝ} {b b' : ℝ → ℝ}
    {f : M → ℂ} {t : ℝ} (hb : ∀ τ m, A' τ m = A τ m + b τ) (hb' : ∀ τ m, B' τ m = B τ m + b' τ)
    (hA : ∀ m, DifferentiableAt ℝ (A · m) t) (hB : ∀ m, DifferentiableAt ℝ (B · m) t)
    (hf : ∀ m, IsHolomorphicDerivative (A' · m) (B' · m) (f m) t) :
    ∃ z : ℂ, ∀ m, IsHolomorphicDerivative (A · m) (B · m) (f m - z) t := by
  refine ⟨(((deriv b t : ℝ) : ℂ) - Complex.I * (deriv b' t : ℝ)) / 2, fun m => ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hf m
  have h1 := (hx.sub (hA m).hasDerivAt).congr_of_eventuallyEq (f₁ := b)
    (.of_forall fun τ => by simp [hb])
  have h2 := (hy.sub (hB m).hasDerivAt).congr_of_eventuallyEq (f₁ := b')
    (.of_forall fun τ => by simp [hb'])
  refine ⟨_, _, (hA m).hasDerivAt, (hB m).hasDerivAt, ?_⟩
  rw [hxy, h1.deriv, h2.deriv]
  push_cast
  ring

/-- **Constants in the potentials** change the operators of Hitchin's formula by numbers. -/
theorem exists_eq_add_smul_of_isFormulaFamily (h : IsFormulaFrame Q C F H X Y W φ ψ)
    (hu : IsFormulaFamily Q k F u) (hu' : IsFormulaFamily Q k F' u')
    (hF : ∀ h, IsTeichmullerPoint h → ∃ b, ∀ m, F' h m = F h m + b)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    ∃ a : ℂ, ∀ s ∈ Q.smoothSections k,
      u' (c t) (markingVelocity c t) s = u (c t) (markingVelocity c t) s + a • s := by
  let := Q.charted
  obtain ⟨G, f, c', hc', hG, hct, hrot, hf, hval⟩ := hu' c hc t
  have hd : ∀ {c}, IsSmoothMarkingCurve c → ∀ m, DifferentiableAt ℝ (fun τ => F (c τ) m) t :=
    fun {c} hc m => by
      have h1 := (hasDerivAt_comp_coord C (contMDiff_iff_contDiff.1 (h.contMDiff.comp
        (contMDiff_id.prodMk (contMDiff_const (c := m))))) hc t).differentiableAt.const_mul 2⁻¹
      refine h1.congr_of_eventuallyEq (.of_forall fun τ => ?_)
      simp [← h.two_mul_eq _ (hc.1 τ)]
  choose b hb using fun τ => hF _ (hc.1 τ)
  choose b' hb' using fun τ => hF _ (hc'.1 τ)
  obtain ⟨z, hz⟩ := exists_isHolomorphicDerivative_sub hb hb' (hd hc) (hd hc') hf
  refine ⟨-(k * z / (k + ricciConstant n d)), fun s hs => ?_⟩
  have h1 := h.eq_sum_of_formula hc hc' hG hct hrot hz (s := s)
    (T := u' (c t) (markingVelocity c t) s + (k * z / (k + ricciConstant n d) : ℂ) • s) hs
    fun p N a H W hW => ?_
  · rw [h.apply_eq_sum hu hc t hs, ← h1, neg_smul, add_neg_cancel_right]
  · have h2 : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ (F (c t)) := by
      refine (contMDiff_const.mul (h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).congr
        (f := fun m => 2⁻¹ * φ (C.coord (c t)) m) fun m => ?_
      rw [← h.two_mul_eq _ (hc.1 t), inv_mul_cancel_left₀ two_ne_zero]
    have h3 : Q.dFunction (F' (c t)) = Q.dFunction (F (c t)) := by
      funext m v
      have h4 := ((h2.mdifferentiableAt (x := m) (by simp)).hasMFDerivAt.add
        (hasMFDerivAt_const (b t) m)).mfderiv
      have h5 : ∀ L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ, L + 0 = L := add_zero
      rw [funext (hb t)]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L v)
        (h4.trans (h5 _))
    have h4 := hval s hs p N a H W hW
    rw [h3] at h4
    have hk : (k : ℂ) + ricciConstant n d ≠ 0 := by
      have := k.pos
      norm_cast
      omega
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
    simp only [hitchinFormulaValue, hitchinCombination]
    field_simp
    ring

end HitchinSingular

end
