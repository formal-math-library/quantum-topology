import Canon.KnotResurgence.OneLoopTorsion.Proofs.CuspLoopConjugate
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.CuspFlag
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.EdgeLoopSpan
import Canon.Lemmas.Hyperbolic.ProjectiveLift

/-!
# The fixed line of a loop with a flag

Where the adjoint holonomy has a unitriangular flag, a loop of non-trivial holonomy fixes only
one line.

## Main results

* `SpineCalculus.exists_eq_smul_of_fixed`: the line.
* `SpineCalculus.OneLoop.exists_eq_smul_of_represents`: curves of non-zero translation.
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus

open Singular Singular.LocalSystem SingularSubdivision

/-- A unitriangular element other than the identity fixes only the multiples of the first basis
vector. -/
theorem eq_zero_of_unitriangular_of_ne_one {a : ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : ∀ i j, j ≤ i →
      (Hyperbolic.adjointPSL a : Matrix (Fin 3) (Fin 3) ℂ) i j = if i = j then 1 else 0)
    (hne : a ≠ 1) {w : Fin 3 → ℂ}
    (hw : (Hyperbolic.adjointPSL a : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w = w) :
    w 1 = 0 ∧ w 2 = 0 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  have hM : ∀ i j, (Hyperbolic.adjointPSL (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 3) (Fin 3) ℂ) i j = Hyperbolic.adjointMatrixHom A i j := fun _ _ => rfl
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := (Matrix.det_fin_two _).symm.trans A.det_coe
  have h10 : A 1 0 = 0 := by
    have := ha 2 0 (by decide)
    simpa [hM, Hyperbolic.adjointMatrixHom] using this
  have h00 : A 0 0 ^ 2 = 1 := by
    have := ha 0 0 le_rfl
    simpa [hM, Hyperbolic.adjointMatrixHom] using this
  rw [h10, mul_zero, sub_zero] at hd
  have h11 : A 1 1 = A 0 0 := by linear_combination A 0 0 * hd - A 1 1 * h00
  have h0 : A 0 0 ≠ 0 := fun h => by simp [h] at h00
  have h01 : A 0 1 ≠ 0 := fun h01 => hne <| by
    rw [← QuotientGroup.mk_one, Hyperbolic.Pleated.coe_eq_coe_iff]
    rcases sq_eq_one_iff.1 h00 with h | h
    · exact Or.inl (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [h, h10, h11, h01])
    · exact Or.inr (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [h, h10, h11, h01])
  have e1 : A 0 0 * A 0 1 * w 2 = 0 := by
    have := congrFun hw 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM, Hyperbolic.adjointMatrixHom, h10,
      h11, ← sq, h00] at this
    rcases this with (h | h) | h <;> simp [h]
  have h2 : w 2 = 0 := (mul_eq_zero.1 e1).resolve_left (mul_ne_zero h0 h01)
  have e0 : A 0 0 * A 0 1 * w 1 = 0 := by
    have := congrFun hw 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM, Hyperbolic.adjointMatrixHom, h2,
      h00] at this
    rcases this with (h | h) | h <;> simp [h]
  exact ⟨(mul_eq_zero.1 e0).resolve_left (mul_ne_zero h0 h01), h2⟩

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {γ : ∀ x, Path.Homotopic.Quotient x₀ x}
  {ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {g : M → ProjectiveSpecialLinearGroup (Fin 2) ℂ} {B : Set M}

/-- **A closed path of non-trivial holonomy fixes only a line** where there is a flag. -/
theorem exists_eq_smul_of_fixed
    (hflag : IsFlagOn (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ))
      (fun x => (Hyperbolic.adjointPSL (g x) : Matrix (Fin 3) (Fin 3) ℂ)) B)
    {b : M} (l : Path b b) (hl : ∀ s, l s ∈ B)
    (hne : ρ (FundamentalGroup.fromPath (((γ b).trans (.mk l)).trans (γ b).symm)) ≠ 1)
    {u w : Fin 3 → ℂ} (hu0 : u ≠ 0)
    (hu : (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)).val (pathEdge l) u = u)
    (hw : (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)).val (pathEdge l) w = w) :
    ∃ c : ℂ, w = c • u := by
  set a := ρ (FundamentalGroup.fromPath (((γ b).trans (.mk l)).trans (γ b).symm))
  have hval : ∀ x, (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)).val (pathEdge l) x =
      (Hyperbolic.adjointPSL a : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x := fun x => by
    show (Hyperbolic.adjointPSL (ρ (loopOf γ ((pathEdge l).comp edgePoint))) :
      Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x = _
    rw [loopOf_eq γ _ l fun t => by simp [pathEdge, edgePoint]]
  rw [hval] at hu hw
  have htri : ∀ i j : Fin 3, j ≤ i →
      (Hyperbolic.adjointPSL ((g b)⁻¹ * a * g b) : Matrix (Fin 3) (Fin 3) ℂ) i j =
        if i = j then 1 else 0 := by
    intro i j hij
    have h := hflag (pathEdge l) (by rintro _ ⟨p, rfl⟩; exact hl _) i j hij
    rw [show pathEdge l (vertices 1 0) = b by simp [pathEdge_apply, vertices],
      show pathEdge l (vertices 1 1) = b by simp [pathEdge_apply, vertices],
      show LinearMap.toMatrix' ((ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)).val
          (pathEdge l)).toLinearMap = (Hyperbolic.adjointPSL a : Matrix (Fin 3) (Fin 3) ℂ) by
        rw [← LinearMap.toMatrix'_toLin' (Hyperbolic.adjointPSL a : Matrix (Fin 3) (Fin 3) ℂ)]
        exact congrArg _ (LinearMap.ext hval),
      ← Matrix.coe_units_inv, ← map_inv, ← Units.val_mul, ← map_mul, ← Units.val_mul,
      ← map_mul] at h
    exact h
  have hne' : (g b)⁻¹ * a * g b ≠ 1 := fun e => hne (by
    rw [mul_assoc, inv_mul_eq_one] at e
    simpa using e)
  -- in the flag a fixed vector is a multiple of the first basis vector
  have key : ∀ {x : Fin 3 → ℂ}, (Hyperbolic.adjointPSL a : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x = x →
      ∃ c : ℂ, x = c • ((Hyperbolic.adjointPSL (g b) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        Pi.single 0 1) := by
    intro x hx
    set x' := (Hyperbolic.adjointPSL (g b)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x with hx'
    have hback : x = (Hyperbolic.adjointPSL (g b) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x' := by
      rw [hx', Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.one_mulVec]
    obtain ⟨h1, h2⟩ := eq_zero_of_unitriangular_of_ne_one htri hne' (w := x') <| by
      rw [map_mul, Units.val_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← hback,
        ← Matrix.mulVec_mulVec, hx]
    refine ⟨x' 0, hback.trans ?_⟩
    rw [← Matrix.mulVec_smul]
    congr 1
    funext i
    fin_cases i <;> simp [h1, h2]
  obtain ⟨c, hc⟩ := key hu
  obtain ⟨d, hd⟩ := key hw
  have hc0 : c ≠ 0 := fun e => hu0 (by rw [hc, e, zero_smul])
  exact ⟨d / c, by rw [hd, hc, smul_smul, div_mul_cancel₀ d hc0]⟩

variable {T : GluedTetrahedra M} {δ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)}
  {V : SpineCalculus.OneLoop.VertexLift T}

open SpineCalculus.OneLoop in
/-- **A curve of non-zero translation fixes only a line** where there is a flag. -/
theorem OneLoop.exists_eq_smul_of_represents
    (hflag : IsFlagOn (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ))
      (fun x => (Hyperbolic.adjointPSL (g x) : Matrix (Fin 3) (Fin 3) ℂ)) B)
    (hρ : ∀ f, (V.mat f : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop δ f))
    {L : T.CuspLoop} {μ : C(Circle, M)} (hμ : ∀ θ, μ θ ∈ B) (hL : L.Represents μ)
    (hτ : V.translation L ≠ 0) {u w : Fin 3 → ℂ} (hu0 : u ≠ 0)
    (hu : (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)).val (pathEdge (circlePath μ)) u = u)
    (hw : (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)).val (pathEdge (circlePath μ)) w = w) :
    ∃ c : ℂ, w = c • u :=
  exists_eq_smul_of_fixed hflag (circlePath μ) (fun _ => hμ _)
    (fun e => hτ ((map_represented_eq_one_iff hρ hL (.refl μ) (γ (μ 1))).1 e)) hu0 hu hw

end SpineCalculus

end
