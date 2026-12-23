/-
A weight negative on one moving character does not change the signature of fixed classes.
-/
import Canon.Lemmas.CassonGordon.Signature.CutFixedPart
import Canon.Lemmas.CassonGordon.Signature.EigenSignature
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Weights on the classes fixed by a subgroup

Let a cyclic group act by isometries of a rational symmetric form and let `w` be an even weight,
negative on one pair of conjugate characters and positive on the others.  On an invariant
subspace fixed by a subgroup on which that character is not trivial the weighted form has the
signature of the form: extended to the reals the subspace has no part at that character.  So on
any invariant subspace only the classes moved by the subgroup are seen by the weight.

## Main results

* `LinearMap.BilinForm.exists_realification`: a rational form with isometries, over the reals.
* `LinearMap.BilinForm.signatureOn_weighted_eq_of_le_fixedPart`.
* `LinearMap.BilinForm.signatureOn_weighted_sub_eq_moving`.
-/

open Finset Module MonoidAlgebra TensorProduct

noncomputable section

namespace LinearMap.BilinForm

variable {G : Type*} [CommGroup G] {H : Type*} [AddCommGroup H] [Module ℚ H]
  [FiniteDimensional ℚ H] {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H}

/-- A rational form with isometries extends to the reals with the same weighted signatures. -/
theorem exists_realification (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    ∃ σ : Representation ℝ G (ℝ ⊗[ℚ] H),
      (B.baseChange ℝ).IsSymm ∧
      (∀ g x y, B.baseChange ℝ (σ g x) (σ g y) = B.baseChange ℝ x y) ∧
      (∀ g (r : ℝ) (x : H), σ g (r ⊗ₜ x) = r ⊗ₜ ρ g x) ∧
      ∀ w : ℚ[G], w.mapDomain (·⁻¹) = w →
        (B.weighted ρ w).signatureOn ⊤ =
          signatureOn ((B.baseChange ℝ).compl₂
            (σ.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w))) ⊤ := by
  classical
  let σ : Representation ℝ G (ℝ ⊗[ℚ] H) :=
    { toFun := fun g => LinearMap.baseChange ℝ (ρ g)
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp }
  have hσ : ∀ (g : G) (r : ℝ) (x : H), σ g (r ⊗ₜ x) = r ⊗ₜ ρ g x := fun _ _ _ => rfl
  have hC : ∀ (r s : ℝ) (x y : H),
      B.baseChange ℝ (r ⊗ₜ x) (s ⊗ₜ y) = (B x y : ℝ) * (r * s) := fun r s x y => by
    rw [LinearMap.BilinForm.baseChange_tmul, Rat.smul_def]
  have hsymm : (B.baseChange ℝ).IsSymm := ⟨fun x y => by
    suffices h : LinearMap.flip (B.baseChange ℝ) = B.baseChange ℝ from
      (LinearMap.congr_fun₂ h x y).symm
    ext u v
    simp [hC, hB.eq v u]⟩
  have hinv : ∀ g x y, B.baseChange ℝ (σ g x) (σ g y) = B.baseChange ℝ x y := fun g x y => by
    suffices h : (B.baseChange ℝ).compl₁₂ (σ g) (σ g) = B.baseChange ℝ from
      LinearMap.congr_fun₂ h x y
    ext u v
    simp [hσ, hC, hρ]
  refine ⟨σ, hsymm, hinv, hσ, fun w hw => ?_⟩
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hop : ∀ (r : ℝ) (x : H), σ.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w)
      (r ⊗ₜ x) = r ⊗ₜ ρ.asAlgebraHom w x := fun r x => by
    clear hw
    induction w using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one,
        ρ.asAlgebraHom_single_one, σ.asAlgebraHom_single_one, hσ]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, tmul_add]
    | smul q a ha =>
      rw [show MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (q • a) =
          (q : ℝ) • MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) a from
        MonoidAlgebra.ext (Finsupp.ext fun g => by simp), map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, ha, TensorProduct.smul_tmul', tmul_smul,
        TensorProduct.smul_tmul', smul_eq_mul, Rat.smul_def]
  set C : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] H) := (B.baseChange ℝ).compl₂
    (σ.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w))
  have hCv : ∀ x y : H, C (1 ⊗ₜ x) (1 ⊗ₜ y) = (B.weighted ρ w x y : ℝ) := fun x y => by
    show B.baseChange ℝ (1 ⊗ₜ x) _ = _
    rw [hop, hC, mul_one, mul_one]
    rfl
  have hwR : (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w).mapDomain (·⁻¹) =
      MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w := by
    ext g
    show Finsupp.mapDomain (·⁻¹) _ g = _
    conv_lhs => rw [← inv_inv g]
    rw [Finsupp.mapDomain_apply inv_injective]
    simp only [MonoidAlgebra.coeff_mapRingHom]
    exact congrArg _ (by conv_lhs => rw [← hw]
                         exact Finsupp.mapDomain_apply inv_injective w.coeff g)
  have hBw := weighted_isSymm hB hρ hw
  have hCs : C.IsSymm := ⟨fun x y => by
    show B.baseChange ℝ x (σ.asAlgebraHom _ y) = B.baseChange ℝ y (σ.asAlgebraHom _ x)
    rw [apply_asAlgebraHom_real hinv hwR, hsymm.eq]⟩
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hBw)
  let vR := Algebra.TensorProduct.basis ℝ v
  have hvR : ∀ i, vR i = (1 : ℝ) ⊗ₜ v i := fun i => Algebra.TensorProduct.basis_apply v i
  rw [signatureOn_eq_sum_sign _ hBw (fun i => ⟨v i, Submodule.mem_top⟩)
      (fun i k hik => hv hik) (fun x => ⟨v.repr x.1, Subtype.ext (by simp [v.sum_repr])⟩),
    signatureOn_eq_sum_sign C hCs (fun i => ⟨vR i, Submodule.mem_top⟩) (fun i k hik => by
        show C (vR i) (vR k) = 0
        rw [hvR, hvR, hCv, show B.weighted ρ w (v i) (v k) = 0 from hv hik, Rat.cast_zero])
      (fun x => ⟨vR.repr x.1, Subtype.ext (by simp [vR.sum_repr])⟩)]
  refine sum_congr rfl fun i _ => ?_
  simp only [hvR, hCv]
  exact congrArg _ (StrictMono.sign_comp (f := Rat.castHom ℝ) Rat.cast_strictMono _).symm

/-- On an invariant subspace the weights act through the restricted action. -/
theorem signatureOn_weighted_subrepresentation {A : Submodule ℚ H}
    (hA : ∀ g, A ≤ A.comap (ρ g)) (v : ℚ[G]) :
    (B.weighted ρ v).signatureOn A =
      ((B.restrict A).weighted (ρ.subrepresentation A hA) v).signatureOn ⊤ := by
  have hval : ∀ x : A, ((ρ.subrepresentation A hA).asAlgebraHom v x : H) =
      ρ.asAlgebraHom v x := fun x => by
    induction v using MonoidAlgebra.induction_on with
    | of g => simp [Representation.subrepresentation]
    | add a b ha hb => simp [ha, hb]
    | smul r a ha => simp [ha]
  refine signatureOn_eq_of_pullback _ _ (p := A.subtype) (p' := LinearMap.id) A.range_subtype
    LinearMap.range_id fun x => ?_
  show B (x : H) (ρ.asAlgebraHom v x) = B (x : H) ((ρ.subrepresentation A hA).asAlgebraHom v x : H)
  rw [hval]

variable [Fintype G] (K : Subgroup G) [Fintype K] (χ : G →* Circle)

/-- **A weight negative at one character moved by the subgroup has the signature of the form on
the classes fixed by it.** -/
theorem signatureOn_weighted_eq_of_le_fixedPart (hχ : Function.Injective χ) (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℚ[G]} (hw : w.mapDomain (·⁻¹) = w) {j : ℕ}
    (hj : j < Fintype.card G) (hK : ∃ k ∈ K, (χ k : ℂ) ^ j ≠ 1)
    (hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i < 0)
    (hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i)
    {A : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) (hAK : A ≤ fixedPart K ρ) :
    (B.weighted ρ w).signatureOn A = B.signatureOn A := by
  -- restrict to the subspace
  let ρA : Representation ℚ G A := ρ.subrepresentation A fun g x hx => hA g x hx
  let BA : LinearMap.BilinForm ℚ A := B.restrict A
  have hres : ∀ {v : ℚ[G]}, (B.weighted ρ v).signatureOn A = (BA.weighted ρA v).signatureOn ⊤ :=
    fun {v} => signatureOn_weighted_subrepresentation _ v
  have hBA : BA.IsSymm := ⟨fun x y => hB.eq (x : H) y⟩
  obtain ⟨σ, hCs, hCi, hσt, hsig⟩ := exists_realification (B := BA) (ρ := ρA) hBA
    fun g x y => hρ g x y
  have hone : (1 : ℚ[G]).mapDomain (·⁻¹) = 1 := by simp [MonoidAlgebra.one_def]
  conv_rhs => rw [← weighted_one (B := B) (ρ := ρ)]
  rw [hres, hres, hsig w hw, hsig 1 hone, map_one, map_one,
    show ∀ C : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] A), C.compl₂ (1 : Module.End ℝ _) = C from
      fun C => LinearMap.ext₂ fun x y => rfl]
  -- there is nothing at the character
  have hwR : (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w).mapDomain (·⁻¹) =
      MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w := by
    ext g
    show Finsupp.mapDomain (·⁻¹) _ g = _
    conv_lhs => rw [← inv_inv g]
    rw [Finsupp.mapDomain_apply inv_injective]
    simp only [MonoidAlgebra.coeff_mapRingHom]
    exact congrArg _ (by conv_lhs => rw [← hw]
                         exact Finsupp.mapDomain_apply inv_injective w.coeff g)
  rw [signatureOn_weighted_eq_sub χ hχ hCs hCi hwR hj hneg hpos]
  suffices h0 : eigenPart χ σ j = ⊥ by rw [h0, signatureOn_bot, mul_zero, sub_zero]
  obtain ⟨k, hk, hk1⟩ := hK
  have hfix : σ k = 1 := by
    ext x
    simp [hσt, show ρA k x = x from Subtype.ext (hAK x.2 ⟨k, hk⟩)]
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨y, rfl⟩
  -- the even element `k + k⁻¹` is `2` on the space and less on the idempotent
  set u : ℝ[G] := MonoidAlgebra.single k 1 + MonoidAlgebra.single k⁻¹ 1
  have hu : u.mapDomain (·⁻¹) = u := by
    simp [u, MonoidAlgebra.mapDomain_add, add_comm]
  have hfu : fourierValue χ u j = 2 * ((χ k : ℂ) ^ j).re := by
    simp only [fourierValue, u, coeff_add, coeff_single, Finsupp.add_apply, add_mul,
      sum_add_distrib]
    rw [sum_eq_single k (fun g _ hg => by simp [hg]) (by simp),
      sum_eq_single k⁻¹ (fun g _ hg => by simp [hg]) (by simp), pow_inv_eq_conj, Complex.conj_re]
    simp only [Finsupp.single_eq_same]
    ring
  have hlt : ((χ k : ℂ) ^ j).re < 1 := by
    have hn : Complex.normSq ((χ k : ℂ) ^ j) = 1 := by
      rw [map_pow, Circle.normSq_coe, one_pow]
    rw [Complex.normSq_apply] at hn
    by_contra hc
    refine hk1 (Complex.ext ?_ ?_) <;>
      simp only [Complex.one_re, Complex.one_im] <;> nlinarith [sq_nonneg ((χ k : ℂ) ^ j).im]
  have hkinv : σ k⁻¹ = 1 := by
    rw [← mul_one (σ k⁻¹), ← hfix, ← map_mul, inv_mul_cancel, map_one, hfix]
  have h1 := LinearMap.congr_fun (congrArg σ.asAlgebraHom (mul_eigenIdempotent χ hu j)) y
  rw [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hfu] at h1
  simp only [u, map_add, σ.asAlgebraHom_single_one, hfix, hkinv, LinearMap.add_apply,
    Module.End.one_apply] at h1
  rw [← two_smul ℝ (σ.asAlgebraHom (eigenIdempotent χ j) y), ← sub_eq_zero, ← sub_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (by linarith)

/-- **Only the moving classes see such a weight.** -/
theorem signatureOn_weighted_sub_eq_moving (hχ : Function.Injective χ) (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℚ[G]} (hw : w.mapDomain (·⁻¹) = w) {j : ℕ}
    (hj : j < Fintype.card G) (hK : ∃ k ∈ K, (χ k : ℂ) ^ j ≠ 1)
    (hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i < 0)
    (hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i)
    {A : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) :
    (B.weighted ρ w).signatureOn A - B.signatureOn A =
      (B.weighted ρ w).signatureOn (A ⊓ movingPart K ρ) - B.signatureOn (A ⊓ movingPart K ρ) := by
  have hF : ∀ g, ∀ x ∈ A ⊓ fixedPart K ρ, ρ g x ∈ A ⊓ fixedPart K ρ := fun g x hx =>
    ⟨hA g x hx.1, fun l => by
      show ρ (l : G) (ρ g x) = ρ g x
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
        show ρ (l : G) x = x from hx.2 l]⟩
  have h1 := signatureOn_weighted_eq_of_le_fixedPart K χ hχ hB hρ hw hj hK hneg hpos hF inf_le_right
  have h2 := signatureOn_inf_fixed_add_inf_moving K hB hρ hA
  have h3 : (B.weighted ρ w).signatureOn (A ⊓ fixedPart K ρ) +
      (B.weighted ρ w).signatureOn (A ⊓ movingPart K ρ) = (B.weighted ρ w).signatureOn A := by
    refine signatureOn_inf_fixed_add_inf_moving K (weighted_isSymm hB hρ hw) (fun g x y => ?_) hA
    rw [weighted_apply, weighted_apply, ← Module.End.mul_apply, ← ρ.asAlgebraHom_single_one,
      ← map_mul, mul_comm, map_mul, Module.End.mul_apply, ρ.asAlgebraHom_single_one, hρ]
  linarith

end LinearMap.BilinForm
