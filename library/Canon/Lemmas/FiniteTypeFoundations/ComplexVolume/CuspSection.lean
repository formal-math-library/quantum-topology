/-
An equivariant field of vectors along the centres of the cusps.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.EquivariantVectors
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.GaugeCusps

/-!
# An equivariant field near the cusps

A lift of the group to `SL(2, ℂ)` acts on the line of the centre of a cusp by a sign character of
the lattice of the cusp. A unit complex function of the horizontal coordinate with this character
gives an equivariant field on that line in the horoballs, and a cut-off extends it by zero.

## Main definitions and results

* `FiniteTypeFoundations.exists_cuspPhase`: the function with the character.
* `FiniteTypeFoundations.cuspField`: the field.
* `FiniteTypeFoundations.exists_cuspField`: a smooth equivariant field, nonzero deep in the cusps
  and there on the line of the centre.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace DecoratedSimplex
open scoped MatrixGroups ContDiff Real

namespace FiniteTypeFoundations

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {ρ : S.Γ →* SL(2, ℂ)}

/-- The vector of the centre of a coordinate. -/
def centreVector (B : SL(2, ℂ)) : ℂ × ℂ := act B (1, 0)

/-- The centre vector is not zero. -/
theorem centreVector_ne_zero (B : SL(2, ℂ)) : centreVector B ≠ 0 :=
  act_ne_zero B (by simp)

/-- A lift of a translation in a coordinate fixes the centre vector up to sign. -/
theorem exists_sign_act_centreVector {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {B A : SL(2, ℂ)}
    {w : ℂ} (h : ∀ p, γ (B • p) = B • UpperHalfSpace.shift w p) (hA : moebius A = γ) :
    ∃ n : ℤ, act A (centreVector B) = Complex.exp (π * Complex.I * n) • centreVector B := by
  rw [eq_conj_translation h, ← moebius_translationMatrix, ← map_inv, ← map_mul, ← map_mul] at hA
  have hT : act (B * translationMatrix w * B⁻¹) (centreVector B) = centreVector B := by
    rw [centreVector, ← act_mul, inv_mul_cancel_right, act_mul]
    congr 1
    simp [act, translationMatrix]
  rcases eq_or_eq_neg_of_moebius_eq hA with e | e
  · refine ⟨0, ?_⟩
    simp [e, hT]
  · refine ⟨1, ?_⟩
    rw [e, ← neg_one_mul (B * translationMatrix w * B⁻¹), act_mul, hT, act_neg_one]
    simp [Complex.exp_pi_mul_I]

/-- **A function with the character of the lift on the lattice of a cusp.** -/
theorem exists_cuspPhase (h : S.IsCuspCoordinates m l g a b) (i : Fin k)
    (hρ : ∀ γ : S.Γ, moebius (ρ γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ≠ 0) ∧
      ∀ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} →
        ∃ w : ℂ, (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
            g i • UpperHalfSpace.shift w p) ∧
          ∀ z, χ z • act (ρ γ) (centreVector (g i)) = χ (z + w) • centreVector (g i) := by
  obtain ⟨e, he⟩ := exists_sign_act_centreVector (h.shift_meridian i) (hρ (m i))
  obtain ⟨e', he'⟩ := exists_sign_act_centreVector (h.shift_longitude i) (hρ (l i))
  set B := basisOfLinearIndependentOfCardEqFinrank (h.linearIndependent i) (by simp) with hB
  set L : ℂ →ₗ[ℝ] ℝ := (e : ℝ) • B.coord 0 + (e' : ℝ) • B.coord 1
  set χ : ℂ → ℂ := fun z => Complex.exp (π * Complex.I * (L z : ℂ))
  have hadd : ∀ z w, χ (z + w) = χ z * χ w := fun z w => by
    simp only [χ, map_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hgen : ∀ j, B.coord j (![a i, b i] j) = 1 ∧
      ∀ j', j' ≠ j → B.coord j' (![a i, b i] j) = 0 := fun j => by
    have ej : B j = ![a i, b i] j := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
    rw [← ej]
    refine ⟨by simp, fun j' hj => ?_⟩
    simp [Finsupp.single_eq_of_ne hj]
  have ha : χ (a i) = Complex.exp (π * Complex.I * e) := by
    have h0 := (hgen 0).1
    have h1 := (hgen 0).2 1 (by decide)
    simp only [Matrix.cons_val_zero] at h0 h1
    simp [χ, L, h0, h1, -Module.Basis.coord_apply]
  have hb : χ (b i) = Complex.exp (π * Complex.I * e') := by
    have h0 := (hgen 1).1
    have h1 := (hgen 1).2 0 (by decide)
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    simp [χ, L, h0, h1, -Module.Basis.coord_apply]
  refine ⟨χ, ?_, fun z => Complex.exp_ne_zero _, fun γ hγ => ?_⟩
  · exact Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp L.toContinuousLinearMap.contDiff))
  have key : ∀ τ, τ ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} →
      ∃ (hτ : τ ∈ S.Γ) (w : ℂ), (∀ p, τ (g i • p) = g i • UpperHalfSpace.shift w p) ∧
        act (ρ ⟨τ, hτ⟩) (centreVector (g i)) = χ w • centreVector (g i) := by
    intro τ hτ
    induction hτ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨(m i).2, a i, h.shift_meridian i, by rw [ha]; exact he⟩
      · exact ⟨(l i).2, b i, h.shift_longitude i, by rw [hb]; exact he'⟩
    | one =>
      refine ⟨S.Γ.one_mem, 0, fun p => ?_, ?_⟩
      · show g i • p = _
        rw [UpperHalfSpace.shift]
        congr 1
        exact UpperHalfSpace.ext (add_zero _).symm rfl
      · rw [show (⟨1, S.Γ.one_mem⟩ : S.Γ) = 1 from rfl, map_one, act_one]
        simp [χ]
    | mul x y _ _ hx hy =>
      obtain ⟨hx, w, h1, h2⟩ := hx
      obtain ⟨hy, w', h1', h2'⟩ := hy
      refine ⟨S.Γ.mul_mem hx hy, w' + w, fun p => ?_, ?_⟩
      · show x (y (g i • p)) = _
        rw [h1', h1]
        congr 1
        exact UpperHalfSpace.ext (add_assoc _ _ _) rfl
      · rw [show (⟨x * y, S.Γ.mul_mem hx hy⟩ : S.Γ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul,
          act_mul, h2', act_smul, h2, smul_smul, hadd]
    | inv x _ hx =>
      obtain ⟨hx, w, h1, h2⟩ := hx
      refine ⟨S.Γ.inv_mem hx, -w, fun p => ?_, ?_⟩
      · have e0 := h1 (UpperHalfSpace.shift (-w) p)
        rw [show UpperHalfSpace.shift w (UpperHalfSpace.shift (-w) p) = p from
          UpperHalfSpace.ext (neg_add_cancel_right p.z w) rfl] at e0
        rw [← e0]
        exact x.symm_apply_apply _
      · have hw : χ (-w) * χ w = 1 := by rw [← hadd, neg_add_cancel]; simp [χ]
        rw [show (⟨x⁻¹, S.Γ.inv_mem hx⟩ : S.Γ) = (⟨x, hx⟩ : S.Γ)⁻¹ from rfl, map_inv]
        have := congrArg (act (ρ ⟨x, hx⟩)⁻¹) h2
        rw [← act_mul, inv_mul_cancel, act_one, act_smul] at this
        conv_rhs => rw [this, smul_smul, hw, one_smul]
  obtain ⟨hτ, w, h1, h2⟩ := key γ hγ
  refine ⟨w, h1, fun z => ?_⟩
  rw [show γ = ⟨(γ : UpperHalfSpace ≃ᵢ UpperHalfSpace), hτ⟩ from rfl, h2, smul_smul, hadd]

variable (S g ρ)

open Classical in
/-- The field on the lines of the centres in the translates of the horoballs of height one. -/
def cuspField (χ : Fin k → ℂ → ℂ) (x : ℂ × ℝ) : ℂ × ℂ :=
  if h : ∃ (i : Fin k) (γ : S.Γ) (q : UpperHalfSpace), 1 < q.t ∧
      coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q)) = x
  then χ h.choose h.choose_spec.choose_spec.choose.z •
    act (ρ h.choose_spec.choose) (centreVector (g h.choose))
  else 0

variable {S g ρ}

/-- The field in a translate of a horoball. -/
theorem cuspField_coords (h : S.IsCuspCoordinates m l g a b) {χ : Fin k → ℂ → ℂ}
    (hχ : ∀ i, ∀ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} →
      ∃ w : ℂ, (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift w p) ∧
        ∀ z, χ i z • act (ρ γ) (centreVector (g i)) = χ i (z + w) • centreVector (g i))
    (i : Fin k) (γ : S.Γ) {q : UpperHalfSpace} (hq : 1 < q.t) :
    cuspField S g ρ χ (coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q))) =
      χ i q.z • act (ρ γ) (centreVector (g i)) := by
  have he : ∃ (j : Fin k) (δ : S.Γ) (r : UpperHalfSpace), 1 < r.t ∧
      coords ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g j • r)) =
        coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q)) := ⟨i, γ, q, hq, rfl⟩
  rw [cuspField, dif_pos he]
  obtain ⟨hr, e⟩ := he.choose_spec.choose_spec.choose_spec
  generalize he.choose_spec.choose_spec.choose = r at hr e ⊢
  generalize he.choose_spec.choose = δ at e ⊢
  generalize he.choose = j at e ⊢
  replace e := coords_injective e
  have e' : ((γ⁻¹ * δ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g j • r) = g i • q :=
    (congrArg (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm e).trans
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply _)
  obtain ⟨rfl, hmem⟩ := h.eq_of_apply_eq (γ⁻¹ * δ).2 hr hq e'
  obtain ⟨w, hw, hw'⟩ := hχ j _ hmem
  obtain rfl : UpperHalfSpace.shift w r = q := smul_left_cancel (g j) ((hw r).symm.trans e')
  show χ j r.z • act (ρ δ) _ = χ j (r.z + w) • act (ρ γ) _
  rw [← act_smul, ← act_smul, ← hw', act_smul, act_smul, ← act_mul, ← map_mul, mul_inv_cancel_left]

/-- **A cut-off equivariant field along the cusps.** -/
theorem exists_cuspField (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hρ : ∀ γ : S.Γ, moebius (ρ γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    ∃ σ : ℂ × ℝ → ℂ × ℂ, ContDiffOn ℝ ∞ σ {x | 0 < x.2} ∧ IsEquivariantField ρ σ ∧
      ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ → 2 < q.t →
        σ (coords ((A * g i) • q)) ≠ 0 ∧ (act (A * g i)⁻¹ (σ (coords ((A * g i) • q)))).2 = 0 := by
  choose χ hχs hχ0 hχ using fun i => exists_cuspPhase h i hρ
  have hval : ∀ (i : Fin k) (A : SL(2, ℂ)) (hA : moebius A ∈ S.Γ) (q : UpperHalfSpace), 1 < q.t →
      cuspField S g ρ χ (coords ((A * g i) • q)) =
        χ i q.z • act (ρ ⟨moebius A, hA⟩) (centreVector (g i)) := fun i A hA q hq => by
    rw [← cuspField_coords h hχ i ⟨moebius A, hA⟩ hq, mul_smul]
    rfl
  refine ⟨fun x => cuspCutoff S g 2 x • cuspField S g ρ χ x, fun x hx => ?_, fun γ p => ?_,
    fun i A q hA hq => ?_⟩
  · obtain ⟨p, rfl⟩ := exists_coords_eq hx
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hp : ∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
        moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p
    swap
    · refine (contDiffAt_const (c := (0 : ℂ × ℂ))).congr_of_eventuallyEq
        ((eventually_cuspCutoff_eq_zero h hp le_rfl).mono fun y hy => ?_)
      show cuspCutoff S g 2 y • _ = 0
      rw [hy, zero_smul]
    obtain ⟨i, A, q, hA, hq, rfl⟩ := hp
    refine ((contDiffOn_cuspCutoff h le_rfl).contDiffAt (isOpen_halfSpace.mem_nhds hx)).smul ?_
    refine ((((hχs i).contDiffAt.comp _ (contDiffAt_movedZ (g := fun _ => A * g i)
      (contDiffOn_matrixEntries_const _) hx)).smul (contDiffAt_const
        (c := act (ρ ⟨moebius A, hA⟩) (centreVector (g i)))))).congr_of_eventuallyEq
      (eventually_nhds_coords ((eventually_cuspHeight_eq h hA i hq).mono fun r hr => ?_))
    show _ = χ i (movedZ (fun _ => A * g i) (coords r)) •
      act (ρ ⟨moebius A, hA⟩) (centreVector (g i))
    rw [movedZ_coords, movedPoint, ← hval i A hA _ hr.1, smul_inv_smul]
  · show cuspCutoff S g 2 _ • _ = act (ρ γ) (cuspCutoff S g 2 _ • _)
    rw [cuspCutoff_apply hΓ h 2 _ γ.2, act_smul]
    refine congrArg _ ?_
    by_cases hp : ∃ (i : Fin k) (δ : S.Γ) (q : UpperHalfSpace), 1 < q.t ∧
        (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q) = p
    · obtain ⟨i, δ, q, hq, rfl⟩ := hp
      rw [cuspField_coords h hχ i δ hq, show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q)) =
          ((γ * δ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q) from rfl,
        cuspField_coords h hχ i (γ * δ) hq, map_mul, act_mul, act_smul]
    · rw [cuspField, cuspField, dif_neg, dif_neg]
      · simp [act]
        rfl
      · rintro ⟨i, δ, q, hq, e⟩
        exact hp ⟨i, δ, q, hq, coords_injective e⟩
      · rintro ⟨i, δ, q, hq, e⟩
        refine hp ⟨i, γ⁻¹ * δ, q, hq, ?_⟩
        rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, coords_injective e]
        exact (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply p
  · have hq1 : 1 < q.t := one_lt_two.trans hq
    have hs : cuspCutoff S g 2 (coords ((A * g i) • q)) ≠ 0 := by
      rw [cuspCutoff_coords, cuspHeight_eq h hA i hq1]
      exact Complex.ofReal_ne_zero.2 (Real.smoothTransition.pos_of_pos (by linarith)).ne'
    have hne : χ i q.z • act (ρ ⟨moebius A, hA⟩) (centreVector (g i)) ≠ 0 :=
      smul_ne_zero (hχ0 i _) (act_ne_zero _ (centreVector_ne_zero _))
    dsimp only
    rw [hval i A hA q hq1]
    refine ⟨smul_ne_zero hs hne, ?_⟩
    simp only [act_smul, Prod.smul_snd, smul_eq_mul, mul_eq_zero]
    refine Or.inr (Or.inr ?_)
    rw [centreVector, ← act_mul, ← act_mul]
    rcases eq_or_eq_neg_of_moebius_eq (show moebius (ρ ⟨moebius A, hA⟩) = moebius A from hρ _) with
      e | e <;> rw [e]
    · simp [act, _root_.mul_inv_rev, mul_assoc]
    · simp [act]

end FiniteTypeFoundations

end
