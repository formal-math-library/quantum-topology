/-
The eigenvalues of a developing holonomy along the cusps.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.DecorationOfShape
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.CuspLoopChains

/-!
# The product of the shapes along a cusp loop is the square of an eigenvalue

Let shapes develop with the holonomy `ρ`.  If the parameters multiply to `m ^ 2` along a normal loop
of a cusp, then `m` and `m⁻¹`, up to a common sign, are the eigenvalues of the loop under `ρ`
(`Checks.KnotResurgence.exists_lift_of_sq_eq_holonomy`).  For the meridian this is how the deformed
gluing equations of the source see `ρ`.  Carried once around the loop, a vector over its ideal
vertex is multiplied by some number, and the sides of the triangles met, as they appear from the
vertex, by its square.
-/

noncomputable section

open Finset Matrix Equiv Hyperbolic Hyperbolic.Spinor TuraevViro TuraevViro.GluedTetrahedra
open Fin.NatCast
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups

namespace Checks.KnotResurgence

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M} {z : T.Tet → ℂ}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- A product acts on vectors as its factors do in turn. -/
theorem coe_mul_mulVec (B C : SL(2, ℂ)) (w : Fin 2 → ℂ) :
    ((B * C : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w =
      (B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((C : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec]

/-- A matrix of determinant one with an eigenvector of eigenvalue `u` has the trace `u⁻¹ + u`. -/
theorem trace_eq_of_mulVec_eq {A : SL(2, ℂ)} {v : Fin 2 → ℂ} (hv : v ≠ 0) {u : ℂ} (hu : u ≠ 0)
    (h : (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = u • v) :
    (A : Matrix (Fin 2) (Fin 2) ℂ).trace = u⁻¹ + u := by
  have hdet := A.det_coe
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [det_fin_two] at hdet
  have key : u ^ 2 - (A 0 0 + A 1 1) * u + 1 = 0 := by
    by_contra hk
    refine hv (funext (Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 ?_).resolve_left hk,
      (mul_eq_zero.1 ?_).resolve_left hk⟩))
    · linear_combination (A 1 1 - u) * h0 - A 0 1 * h1 - v 0 * hdet
    · linear_combination (A 0 0 - u) * h1 - A 1 0 * h0 - v 1 * hdet
  rw [trace_fin_two]
  field_simp
  linear_combination -key

/-- **The matrices of the sides.** A developing holonomy gives every side a matrix over the
holonomy of the loop through it, which takes vectors over the ideal vertices of the side to
multiples of those over the vertices glued to them. -/
theorem exists_side_matrices (h : T.HasDevelopingHolonomy z ρ) :
    ∃ (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (g : T.Tet → SL(2, ℂ))
      (D : T.Tet → Fin 4 → SL(2, ℂ)), ∀ t b,
        (D t b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.sideLoop γ t b) ∧
        ∀ a ≠ b, ∃ l : ℂ, l ≠ 0 ∧ (D t b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            ((g t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stdSpinor (z t) a) =
          l • ((g (T.neighbourSide t b).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            stdSpinor (z (T.neighbourSide t b).1) (T.gluingPerm t b a)) := by
  obtain ⟨-, γ, g, hA⟩ := h
  choose A hρ hfit using hA
  refine ⟨γ, g, fun t b => if (T.side.symm (t, b)).2 then (A (T.side.symm (t, b)).1)⁻¹
    else A (T.side.symm (t, b)).1, fun t b => ?_⟩
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  have hfit' : ∀ a ≠ (T.side (f, false)).2, ∃ l : ℂ, l ≠ 0 ∧ (A f : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      ((g (T.side (f, false)).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        stdSpinor (z (T.side (f, false)).1) a) =
      l • ((g (T.side (f, true)).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        stdSpinor (z (T.side (f, true)).1) (T.perm f a)) := fun a ha => by
    obtain ⟨l, hl, e⟩ := exists_smul_of_moebiusAtInfinity (hfit f a ha)
    exact ⟨l, hl, (coe_mul_mulVec _ _ _).symm.trans e⟩
  cases i
  · simp only [Prod.mk.eta, Equiv.symm_apply_apply, Bool.false_eq_true, if_false,
      T.sideLoop_side_false, T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact ⟨hρ f, hfit'⟩
  · simp only [Prod.mk.eta, Equiv.symm_apply_apply, if_true, T.sideLoop_side_true,
      T.neighbourSide_side_true, T.gluingPerm_side_true]
    refine ⟨by rw [map_inv, ← hρ f]; rfl, fun a ha => ?_⟩
    obtain ⟨l, hl, e⟩ := hfit' ((T.perm f).symm a) fun h => ha (by
      rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at e
    refine ⟨l⁻¹, inv_ne_zero hl, ?_⟩
    rw [eq_inv_smul_iff₀ hl, ← mulVec_smul, ← e, ← coe_mul_mulVec, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mulVec]

/-- **The deformed completeness equation**: where the parameters multiply to `m ^ 2` along a loop of
a cusp, the holonomy of the loop has the eigenvalues `m` and `m⁻¹`, up to a common sign. -/
theorem exists_lift_of_sq_eq_holonomy (hT : T.IsOrientedIdeal) (h : T.HasDevelopingHolonomy z ρ)
    (L : T.CuspLoop) {x : M} {q : Path x x} (hq : L.IsRealization q)
    (d : Path.Homotopic.Quotient x₀ x) {m : ℂ} (hm : m ^ 2 = L.holonomy z) :
    ∃ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
        ρ (FundamentalGroup.fromPath (d.trans ((Path.Homotopic.Quotient.mk q).trans d.symm))) ∧
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace = m + m⁻¹ := by
  obtain ⟨γ, g, D, hD⟩ := exists_side_matrices h
  choose! l hl hle using fun t b => (hD t b).2
  let t (i : Fin (L.n + 1)) : T.Tet := (L.step i).1
  let π (i : Fin (L.n + 1)) : Perm (Fin 4) := (L.step i).2
  let v (t : T.Tet) (a : Fin 4) : Fin 2 → ℂ :=
    (g t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stdSpinor (z t) a
  have hne (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) : omega (v t a) (v t b) ≠ 0 := by
    rw [omega_mulVec]
    exact omega_stdSpinor_ne_zero (h.1 t).1 (h.1 t).2 hab
  -- the sides of the glued triangles, seen from their vertices
  have hside (t : T.Tet) {b a c e : Fin 4} (ha : a ≠ b) (hc : c ≠ b) (he : e ≠ b) :
      spinorSide (v (T.neighbourSide t b).1) (T.gluingPerm t b a) (T.gluingPerm t b c)
        (T.gluingPerm t b e) = l t b a ^ 2 * spinorSide (v t) a c e := by
    have hw {x y : Fin 4} (hx : x ≠ b) (hy : y ≠ b) : omega (v t x) (v t y) = l t b x * l t b y *
        omega (v (T.neighbourSide t b).1 (T.gluingPerm t b x))
          (v (T.neighbourSide t b).1 (T.gluingPerm t b y)) := by
      rw [← omega_mulVec (D t b), hle t b x hx, hle t b y hy]
      simp only [omega, Pi.smul_apply, smul_eq_mul, v]
      ring
    have := hl t b a ha
    have := hl t b c hc
    have := hl t b e he
    rw [spinorSide, spinorSide, hw ha hc, hw ha he, hw hc he]
    field_simp
  let u (i : Fin (L.n + 1)) : ℂ := l (t i) (π i 3) (π i 0)
  have hu (i) : u i ≠ 0 := hl _ _ _ ((π i).injective.ne (by decide))
  -- the side through which a step is entered
  let F (i : Fin (L.n + 1)) : ℂ :=
    ((Perm.sign (π i) : ℤ) : ℂ) * spinorSide (v (t i)) (π i 0) (π i 1) (π i 3)
  have hF (i) : F (i + 1) = u i ^ 2 *
      edgeParameters (z (t i)) (leadingEdge (π i)).parameterIndex ^ (-(Perm.sign (π i) : ℤ)) *
        F i := by
    have ht : t (i + 1) = (T.neighbourSide (t i) (π i 3)).1 := congrArg Prod.fst (L.tet_step_succ i)
    set σ := T.gluingPerm (t i) (π i 3)
    have hb : π (i + 1) 2 = σ (π i 3) :=
      (congrArg Prod.snd (L.tet_step_succ i)).trans (T.gluingPerm_apply_self _ _).symm
    have ha : π (i + 1) 0 = σ (π i 0) := L.vertex_step_succ i
    have hval (j) : π (i + 1) j = σ (π i (((σ * π i)⁻¹ * π (i + 1)) j)) :=
      ((σ * π i).apply_symm_apply _).symm
    have hsign : Perm.sign (π (i + 1)) =
        Perm.sign σ * Perm.sign (π i) * Perm.sign ((σ * π i)⁻¹ * π (i + 1)) := by
      rw [← Perm.sign_mul, ← Perm.sign_mul, mul_inv_cancel_left]
    have hs := hside (t i) ((π i).injective.ne (by decide : (0 : Fin 4) ≠ 3))
      ((π i).injective.ne (by decide : (1 : Fin 4) ≠ 3))
      ((π i).injective.ne (by decide : (2 : Fin 4) ≠ 3))
    have hp : spinorSide (v (t i)) (π i 0) (π i 1) (π i 2) =
        edgeParameters (z (t i)) (leadingEdge (π i)).parameterIndex ^ (-(Perm.sign (π i) : ℤ)) *
          spinorSide (v (t i)) (π i 0) (π i 1) (π i 3) := by
      simpa only [spinorSide, v, omega_mulVec] using spinorSide_stdSpinor (h.1 _).1 (h.1 _).2 (π i)
    rw [hp] at hs
    have hswap (w : Fin 4 → Fin 2 → ℂ) (a b c) : spinorSide w a c b = -spinorSide w a b c := by
      rw [spinorSide, spinorSide, omega_swap (w b) (w c), mul_comm (omega (w a) (w c)), neg_div]
    simp only [F, ht, ha]
    rcases IdealDeveloping.transition_cases ((σ * π i)⁻¹ * π (i + 1))
      (by rw [Perm.mul_apply, ha]; exact (σ * π i).symm_apply_apply 0)
      (by rw [Perm.mul_apply, hb]; exact (σ * π i).symm_apply_apply 3) with
      ⟨e1, e3, es⟩ | ⟨e1, e3, es⟩
    · rw [hsign, es, hT.sign_gluingPerm, hval 1, hval 3, e1, e3]
      push_cast
      linear_combination ((Perm.sign (π i) : ℤ) : ℂ) * hs
    · rw [hsign, es, hT.sign_gluingPerm, hval 1, hval 3, e1, e3, hswap]
      push_cast
      linear_combination ((Perm.sign (π i) : ℤ) : ℂ) * hs
  -- the loop divides the square of the multiplier
  have hH : (∏ i, u i) ^ 2 * L.holonomy z = 1 := by
    have hF0 : ∏ i, F i ≠ 0 := prod_ne_zero_iff.2 fun i _ => mul_ne_zero
      (Int.cast_ne_zero.2 (Units.ne_zero _)) (div_ne_zero
        (hne _ ((π i).injective.ne (by decide))) (mul_ne_zero
          (hne _ ((π i).injective.ne (by decide))) (hne _ ((π i).injective.ne (by decide)))))
    refine mul_eq_right₀ hF0 |>.1 ?_
    rw [IdealDeveloping.holonomy_eq_prod L (fun t => (h.1 t).1) fun t => (h.1 t).2, ← prod_pow,
      ← prod_mul_distrib, ← prod_mul_distrib]
    exact (prod_congr rfl fun i _ => (hF i).symm).trans (Equiv.prod_comp (Equiv.addRight 1) F)
  -- the vector of the ideal vertex, carried along the loop
  have hiter (k : ℕ) : ∃ G : SL(2, ℂ),
      (G : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (loopElement γ L k) ∧
      (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v (t 0) (π 0 0) =
        (∏ i ∈ range k, u (i : Fin (L.n + 1))) • v (t k) (π k 0) := by
    induction k with
    | zero => exact ⟨1, by rw [loopElement, map_one]; rfl, by simp⟩
    | succ k ih =>
      obtain ⟨G, hG, e⟩ := ih
      refine ⟨D (t k) (π k 3) * G, ?_, ?_⟩
      · rw [loopElement, map_mul, ← hG, ← (hD _ _).1]
        rfl
      · rw [coe_mul_mulVec, e, mulVec_smul, hle _ _ _ ((π k).injective.ne (by decide)), smul_smul,
          prod_range_succ, Nat.cast_succ]
        congr 1
        have ht : t (k + 1) = (T.neighbourSide (t k) (π k 3)).1 :=
          congrArg Prod.fst (L.tet_step_succ k)
        have ha : π (k + 1) 0 = T.gluingPerm (t k) (π k 3) (π k 0) := L.vertex_step_succ k
        rw [ht, ha]
  obtain ⟨G, hG, e⟩ := hiter (L.n + 1)
  rw [Fin.natCast_self, ← Fin.prod_univ_eq_prod_range (fun i => u (i : Fin (L.n + 1)))] at e
  simp only [Fin.cast_val_eq_self] at e
  have htr := trace_eq_of_mulVec_eq (mulVec_ne_zero _ (stdSpinor_ne_zero _ _))
    (prod_ne_zero_iff.2 fun i _ => hu i) e
  -- the sign of the lift
  obtain ⟨B, hB, hBm⟩ : ∃ B : SL(2, ℂ), (B : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = G ∧
      (B : Matrix (Fin 2) (Fin 2) ℂ).trace = m + m⁻¹ := by
    rw [← hm, ← mul_pow, sq] at hH
    rcases mul_self_eq_one_iff.1 hH with h1 | h1
    · exact ⟨G, rfl, by rw [htr, eq_inv_of_mul_eq_one_right h1, inv_inv]⟩
    · refine ⟨-G, (QuotientGroup.eq.2 ?_).symm, ?_⟩
      · rw [mul_neg, inv_mul_cancel]
        exact Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by simp, by
          ext i j
          fin_cases i <;> fin_cases j <;> simp⟩
      · rw [Matrix.SpecialLinearGroup.coe_neg, trace_neg, htr, eq_inv_of_mul_eq_one_left
          ((mul_neg _ m).trans (neg_eq_iff_eq_neg.2 h1)), inv_inv, inv_neg]
        ring
  obtain ⟨p, hp, -, hL⟩ := exists_loopElement_eq γ L hq
  set c := (T.chartClass γ (L.step 0).1 1 p).cast rfl hp.symm
  obtain ⟨E, hE⟩ := QuotientGroup.mk_surjective (ρ (FundamentalGroup.fromPath (d.trans c.symm)))
  refine ⟨E⁻¹ * B * E, ?_, ?_⟩
  · have hd : FundamentalGroup.fromPath (d.trans ((Path.Homotopic.Quotient.mk q).trans d.symm)) =
        (FundamentalGroup.fromPath (d.trans c.symm))⁻¹ * loopElement γ L (L.n + 1) *
          FundamentalGroup.fromPath (d.trans c.symm) := by
      rw [hL, mul_assoc, eq_inv_mul_iff_mul_eq]
      show (d.trans ((Path.Homotopic.Quotient.mk q).trans d.symm)).trans (d.trans c.symm) =
        (d.trans c.symm).trans (c.trans ((Path.Homotopic.Quotient.mk q).trans c.symm))
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc d.symm, Path.Homotopic.Quotient.symm_trans,
        ← Path.Homotopic.Quotient.trans_assoc c.symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.refl_trans]
    rw [hd, map_mul, map_mul, map_inv, ← hE, ← hG, ← hB]
    rfl
  · rw [Matrix.SpecialLinearGroup.coe_mul, trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel_left, hBm]

end Checks.KnotResurgence
