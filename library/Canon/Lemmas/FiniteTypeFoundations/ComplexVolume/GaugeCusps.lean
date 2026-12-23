/-
A gauge deep in the cusps.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CuspHeight
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PrimitiveGeometry
import Canon.Lemmas.Hyperbolic.CuspBound

/-!
# A gauge deep in the cusps

Deep in a cusp the first column of a gauge spans a line that is locally constant, so constant, and
is preserved by a nontrivial translation, so it is the line of the point at infinity of the cusp.
There the form `g⁻¹ dg` is triangular and the height of the cusp has logarithmic differential `ω`.

## Main results

* `FiniteTypeFoundations.exists_forall_lt_t_lower_left_eq_zero`: a gauge deep in the cusps.
* `FiniteTypeFoundations.mcForm_and_gradient_of_triangular`: its frame forms there.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace ComplexConjugate
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {f : UpperHalfSpace → SL(2, ℂ)}

/-- An equivariant map up to sign changes by one of the two lifts. -/
theorem apply_eq_or_eq_neg {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ)
    (hf : ∀ γ ∈ S.Γ, ∀ p, moebius (f (γ p)) = γ * moebius (f p)) (p : UpperHalfSpace) :
    f (A • p) = A * f p ∨ f (A • p) = -(A * f p) :=
  eq_or_eq_neg_of_moebius_eq <| by rw [map_mul]; exact hf _ hA p

/-- The entries of a product. -/
theorem specialLinearGroup_two_mul_apply (A B : SL(2, ℂ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j :=
  (Matrix.mul_apply.trans (Fin.sum_univ_two _) : _)

/-- The first columns of matrices triangular in a common coordinate are proportional. -/
theorem mul_eq_mul_of_lower_left_eq_zero {B C D : SL(2, ℂ)} {P Q : SL(2, ℂ)}
    (hP : B * P = C) (hQ : B * Q = D) (p0 : P 1 0 = 0) (q0 : Q 1 0 = 0) :
    C 0 0 * D 1 0 = C 1 0 * D 0 0 := by
  subst hP hQ
  simp only [specialLinearGroup_two_mul_apply, p0, q0, mul_zero, add_zero]
  ring

/-- **Deep in the cusps a gauge is triangular in their coordinates.** -/
theorem exists_forall_lt_t_lower_left_eq_zero (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → ((A * g i)⁻¹ * f ((A * g i) • q)) 1 0 = 0 := by
  obtain ⟨-, heq, K, hK, hcol⟩ := hf
  obtain ⟨T₀, hT₀, hdis⟩ := h.exists_forall_disjoint_deepCusp (hK.image S.proj_continuous)
  refine ⟨T₀, hT₀, fun i A q hA hq => ?_⟩
  -- it is enough to treat the coordinate itself
  suffices hs : ((g i)⁻¹ * f (g i • q)) 1 0 = 0 by
    rw [mul_smul, _root_.mul_inv_rev, mul_assoc]
    rcases apply_eq_or_eq_neg hA heq (g i • q) with e | e <;> rw [e]
    · rwa [inv_mul_cancel_left]
    · rw [mul_neg, inv_mul_cancel_left, mul_neg]
      exact (neg_eq_zero.2 hs : _)
  set U := (fun p : UpperHalfSpace => g i • p) '' {p | T₀ < p.t}
  set R : UpperHalfSpace → UpperHalfSpace → Prop := fun p r =>
    ((g i)⁻¹ * f p) 0 0 * ((g i)⁻¹ * f r) 1 0 = ((g i)⁻¹ * f p) 1 0 * ((g i)⁻¹ * f r) 0 0
  have hsymm : ∀ {p r}, R p r → R r p := fun {p r} (e : _ = _) => show _ = _ by
    linear_combination -e
  have hloc : ∀ p ∈ U, ∀ᶠ r in 𝓝[U] p, R p r := by
    rintro p ⟨r, hr, rfl⟩
    obtain ⟨B, hB, hB0⟩ := hcol (g i • r) fun γ hγ hmem =>
      (Set.disjoint_left.1 (hdis i)) (show S.proj (g i • r) ∈ S.deepCusp (g i) T₀ from
        ⟨_, ⟨r, hr, rfl⟩, rfl⟩) ⟨_, hmem, S.proj_apply_of_mem hγ _⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_horoball B).mem_nhds hB)] with s hs
    exact mul_eq_mul_of_lower_left_eq_zero (B := (g i)⁻¹ * B)
      (by group) (by group) (hB0 _ hB) (hB0 _ hs)
  have htrans : ∀ p r s, R p r → R r s → R p s := fun p r s (h1 : _ = _) (h2 : _ = _) => by
    show _ = _
    rcases eq_or_ne (((g i)⁻¹ * f r) 0 0) 0 with h0 | h0
    · have h3 : ((g i)⁻¹ * f r) 1 0 ≠ 0 := fun h3 => one_ne_zero (α := ℂ) <| by
        rw [← (Geodesic.det_eq ((g i)⁻¹ * f r)), h0, h3]
        ring
      refine mul_left_cancel₀ h3 ?_
      linear_combination ((g i)⁻¹ * f s) 1 0 * h1 + ((g i)⁻¹ * f p) 1 0 * h2
    · refine mul_left_cancel₀ h0 ?_
      linear_combination ((g i)⁻¹ * f s) 0 0 * h1 + ((g i)⁻¹ * f p) 0 0 * h2
  have hR : R (g i • q) ((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q)) := by
    refine (isPreconnected_image_smul_setOf_lt_t (g i) (zero_le_one.trans hT₀)).induction₂ R hloc
      (fun x y z _ _ _ => htrans x y z) (fun x y _ _ => hsymm) ⟨q, hq, rfl⟩ ?_
    rw [h.shift_meridian]
    exact ⟨UpperHalfSpace.shift (a i) q, hq, rfl⟩
  obtain ⟨M, hM⟩ := hΓ (m i).2
  have hτ : moebius ((g i)⁻¹ * M * g i) = moebius (translationMatrix (a i)) := by
    rw [moebius_translationMatrix]
    refine IsometryEquiv.ext fun p => ?_
    rw [map_mul, map_mul, map_inv, hM, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      show moebius (g i) p = g i • p from rfl, h.shift_meridian]
    exact (moebius (g i)).symm_apply_apply _
  have ha : a i ≠ 0 := by simpa using (h.linearIndependent i).ne_zero 0
  set v := (g i)⁻¹ * f (g i • q)
  have hv : (g i)⁻¹ * f ((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q)) =
      translationMatrix (a i) * v ∨
      (g i)⁻¹ * f ((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q)) =
      -(translationMatrix (a i) * v) := by
    have hsplit : (g i)⁻¹ * (M * f (g i • q)) = (g i)⁻¹ * M * g i * v := by simp [v, mul_assoc]
    rw [← hM]
    rcases apply_eq_or_eq_neg (hM ▸ (m i).2) heq (g i • q) with e | e <;>
      rcases eq_or_eq_neg_of_moebius_eq hτ with e' | e'
    all_goals
      rw [show moebius M (g i • q) = M • (g i • q) from rfl, e]
      simp only [mul_neg, hsplit, e', neg_mul, neg_neg, true_or, or_true]
  have key : a i * v 1 0 ^ 2 = 0 := by
    change ((g i)⁻¹ * f (g i • q)) 0 0 * _ = _ at hR
    rcases hv with e | e <;> rw [e] at hR <;>
      simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, specialLinearGroup_two_mul_apply,
        show translationMatrix (a i) 0 0 = 1 from rfl, show translationMatrix (a i) 0 1 = a i from rfl,
        show translationMatrix (a i) 1 0 = 0 from rfl,
        show translationMatrix (a i) 1 1 = 1 from rfl, v] at hR ⊢
    · linear_combination -hR
    · linear_combination hR
  simpa [ha] using key

/-- **The forms of a map that is triangular in a coordinate.** -/
theorem mcForm_and_gradient_of_triangular (hf : ContDiffOn ℝ ∞ (matrixEntries f) {x | 0 < x.2})
    (B : SL(2, ℂ)) {p : UpperHalfSpace} (h : ∀ᶠ r in 𝓝 p, (B⁻¹ * f r) 1 0 = 0) :
    mcForm f 1 0 (coords p) = 0 ∧
      gradient (movedHeightC fun _ => B) (coords p) =
        movedHeightC (fun _ => B) (coords p) • omegaForm f (coords p) := by
  set x := coords p
  set n : ℂ × ℝ → ℂ := fun y =>
    (B⁻¹ : SL(2, ℂ)) 0 0 * matrixEntries f y 0 0 + (B⁻¹ : SL(2, ℂ)) 0 1 * matrixEntries f y 1 0
  have hd : ∀ i j, DifferentiableAt ℝ (fun y => matrixEntries f y i j) x := fun i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 ((hf.differentiableOn (by simp)).differentiableAt
      (isOpen_halfSpace.mem_nhds p.t_pos)) i) j
  have hn : DifferentiableAt ℝ n x := ((hd 0 0).const_mul _).fun_add ((hd 1 0).const_mul _)
  have hcol : ∀ᶠ y in 𝓝 x, ∀ i, matrixEntries f y i 0 = B i 0 * n y := by
    refine eventually_nhds_coords (h.mono fun r hr i => ?_)
    have e := congrFun (congrFun (congrArg Subtype.val (mul_inv_cancel_left B (f r))) i) 0
    rw [specialLinearGroup_two_mul_apply, hr, mul_zero, add_zero,
      specialLinearGroup_two_mul_apply] at e
    simp only [n, matrixEntries_coords]
    exact e.symm
  have hB : ∀ i, matrixEntries f x i 0 = B i 0 * n x := hcol.self_of_nhds
  have hsum := fun i => sum_matrixEntries_inv_mul (f := f) (x := x) p.t_pos i 0
  simp only [Fin.sum_univ_two, hB] at hsum
  clear hd
  have hn0 : n x ≠ 0 := fun h0 => by simpa [h0] using hsum 0
  have hmc : ∀ i, mcForm f i 0 x = ((1 : Matrix (Fin 2) (Fin 2) ℂ) i 0 * (n x)⁻¹) •
      gradient n x := fun i => by
    have hg : ∀ j, gradient (fun y => matrixEntries f y j 0) x = B j 0 • gradient n x := fun j => by
      rw [gradient_congr (hcol.mono fun y hy => hy j), gradient_const_mul _ hn]
    rw [mcForm, Fin.sum_univ_two, hg, hg, smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [← div_eq_mul_inv, eq_div_iff hn0, ← hsum i]
    ring
  have hc : mcForm f 1 0 x = 0 := by simp [hmc]
  refine ⟨hc, ?_⟩
  have dT : DifferentiableAt ℝ (movedHeightC f) x :=
    (contDiffAt_movedHeightC hf p.t_pos).differentiableAt (by simp)
  have dnc : DifferentiableAt ℝ (fun y => conj (n y)) x :=
    Complex.conjCLE.differentiableAt.comp x hn
  have ht : movedHeightC (fun _ => B) =ᶠ[𝓝 x] fun y => n y * conj (n y) * movedHeightC f y := by
    refine eventually_nhds_coords (h.mono fun r hr => ?_)
    simp only [movedHeightC, movedHeight_coords, movedPoint]
    have e : B⁻¹ • r = (B⁻¹ * f r) • (f r)⁻¹ • r := by rw [smul_smul, mul_inv_cancel_right]
    rw [e, smul_t_of_lower_left_eq_zero _ hr, Complex.mul_conj, ← Complex.ofReal_mul]
    simp [n, matrixEntries_coords, Matrix.mul_apply, Fin.sum_univ_two]
  rw [gradient_congr ht, ht.self_of_nhds, gradient_mul (hn.fun_mul dnc) dT, gradient_mul hn dnc,
    gradient_conj hn]
  funext j
  simp only [omegaForm, diagForm, hc, hmc, smul_zero, sub_zero, Pi.add_apply, Pi.smul_apply,
    Matrix.one_apply_eq, one_mul, conjVec, smul_eq_mul, map_mul, map_inv₀]
  field_simp [movedHeightC_ne_zero f x, hn0, (map_ne_zero (starRingEnd ℂ)).2 hn0]
  ring

end FiniteTypeFoundations

end
