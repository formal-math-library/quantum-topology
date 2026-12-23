/-
The weights at one character on the translates of a piece kept by a subgroup.
-/
import Canon.Lemmas.CassonGordon.SliceBound.FixedWeight

/-!
# One character on an induced piece

Let a subspace `A₀` be kept by a subgroup `K` of a cyclic group `G` and be orthogonal to its
translates by the elements off `K`.  The eigenspace of `χ ^ j` and its conjugate in the sum of the
translates is that of the restricted character in `A₀`, taken twice if only the restriction is
real.  So a weight negative on one pair of characters of `G` changes the signature of the
translates as a weight negative on the restricted pair changes that of `A₀`, in the proportion of
the numbers of characters in the two pairs.

## Main results

* `LinearMap.BilinForm.signatureOn_eigenPart_induced`: the real eigenspaces.
* `LinearMap.BilinForm.signatureOn_weighted_sub_induced`: the rational weights.
-/

open Finset Module MonoidAlgebra TensorProduct

noncomputable section

namespace MonoidAlgebra

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle)

omit [CommGroup G] in
/-- A real element as the sum over the group. -/
theorem sum_single_eq_real (v : ℝ[G]) : ∑ g, single g (v.coeff g) = v := by
  classical
  ext x
  simp [coeff_sum, coeff_single]

/-- The product of an idempotent with an element. -/
theorem coeff_eigenIdempotent_mul_single (j : ℕ) (g : G) (r : ℝ) (x : G) :
    (eigenIdempotent χ j * single g r).coeff x =
      r * (eigenMultiplicity χ j / Fintype.card G *
        (((χ x : ℂ) ^ j).re * ((χ g : ℂ) ^ j).re + ((χ x : ℂ) ^ j).im * ((χ g : ℂ) ^ j).im)) := by
  classical
  rw [mul_comm, coeff_mul_eq_sum, Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp),
    coeff_single, Finsupp.single_eq_same, coeff_eigenIdempotent]
  simp only [map_mul, Circle.coe_mul, mul_pow, pow_inv_eq_conj, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- A character stands alone just if it is real. -/
theorem eigenMultiplicity_eq_one_iff (j : ℕ) :
    eigenMultiplicity χ j = 1 ↔ ∀ g, ((χ g : ℂ) ^ j).im = 0 := by
  have h : ∀ g, (χ g : ℂ) ^ (2 * j) = 1 ↔ ((χ g : ℂ) ^ j).im = 0 := fun g => by
    have hn : Complex.normSq ((χ g : ℂ) ^ j) = 1 := by
      rw [map_pow, Circle.normSq_coe, one_pow]
    rw [Complex.normSq_apply] at hn
    rw [two_mul, pow_add, Complex.ext_iff]
    simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
    constructor
    · exact fun e => mul_self_eq_zero.1 (by linarith [e.1])
    · intro e
      rw [e] at hn ⊢
      exact ⟨by linarith, by ring⟩
  unfold eigenMultiplicity
  constructor
  · intro e g
    split_ifs at e with h1
    · exact (h g).1 (h1 g)
    · omega
  · exact fun e => if_pos fun g => (h g).2 (e g)

/-- A pair has two characters. -/
theorem eigenMultiplicity_eq_two {j : ℕ} (h : ∃ g, ((χ g : ℂ) ^ j).im ≠ 0) :
    eigenMultiplicity χ j = 2 := by
  have h1 : eigenMultiplicity χ j ≠ 1 := fun e =>
    h.elim fun g hg => hg ((eigenMultiplicity_eq_one_iff χ j).1 e g)
  unfold eigenMultiplicity at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

/-- The idempotent only depends on the power as a function. -/
theorem eigenIdempotent_mod (j : ℕ) :
    eigenIdempotent χ (j % Fintype.card G) = eigenIdempotent χ j ∧
      eigenMultiplicity χ (j % Fintype.card G) = eigenMultiplicity χ j := by
  have h : ∀ g k, (χ g : ℂ) ^ (k * Fintype.card G) = 1 := fun g k => by
    rw [mul_comm, pow_mul, ← Circle.coe_pow, ← map_pow, pow_card_eq_one, map_one, Circle.coe_one,
      one_pow]
  have h1 : ∀ g, (χ g : ℂ) ^ j = (χ g : ℂ) ^ (j % Fintype.card G) := fun g => by
    conv_lhs => rw [← Nat.mod_add_div' j (Fintype.card G), pow_add, h, mul_one]
  have h2 : eigenMultiplicity χ (j % Fintype.card G) = eigenMultiplicity χ j := by
    simp only [eigenMultiplicity, two_mul, pow_add, ← h1]
  refine ⟨?_, h2⟩
  ext g
  rw [coeff_eigenIdempotent, coeff_eigenIdempotent, h2, ← h1]

end MonoidAlgebra

namespace LinearMap.BilinForm

variable {G : Type*} [CommGroup G] [Fintype G] (K : Subgroup G) [Fintype K] (χ : G →* Circle)

section Real

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup V']
  [Module ℝ V'] [FiniteDimensional ℝ V'] {C : LinearMap.BilinForm ℝ V}
  {C' : LinearMap.BilinForm ℝ V'} {σ : Representation ℝ G V} {τ : Representation ℝ K V'}

/-- **The eigenspaces of an induced space.** -/
theorem signatureOn_eigenPart_induced (hC : C.IsSymm)
    (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y) {f : V' →ₗ[ℝ] V}
    (hf : ∀ (k : K) x, f (τ k x) = σ k (f x)) (hres : ∀ x y, C (f x) (f y) = C' x y)
    (hout : ∀ g ∉ K, ∀ x y, C (f x) (σ g (f y)) = 0)
    (hgen : ⨆ g, LinearMap.range (σ g ∘ₗ f) = ⊤) (j : ℕ) :
    (eigenMultiplicity (χ.comp K.subtype) j : ℤ) * C.signatureOn (eigenPart χ σ j) =
      (eigenMultiplicity χ j : ℤ) * C'.signatureOn (eigenPart (χ.comp K.subtype) τ j) := by
  classical
  have hτ : ∀ g x y, C' (τ g x) (τ g y) = C' x y := fun g x y => by
    rw [← hres, hf, hf, hσ, hres]
  set ψ := χ.comp K.subtype
  set P := eigenIdempotent χ j
  set P' := eigenIdempotent ψ j
  set c : ℝ := (eigenMultiplicity χ j / Fintype.card G) /
    (eigenMultiplicity ψ j / Fintype.card K)
  have hm : ∀ {G₀ : Type _} [CommGroup G₀] [Fintype G₀] (φ : G₀ →* Circle),
      (0 : ℝ) < eigenMultiplicity φ j / Fintype.card G₀ := fun φ =>
    div_pos (Nat.cast_pos.2 (eigenMultiplicity_pos φ j)) (Nat.cast_pos.2 Fintype.card_pos)
  have hc : 0 < c := div_pos (hm χ) (hm ψ)
  have hP : ∀ k : K, P.coeff k = c * P'.coeff k := fun k => by
    have h0 : (eigenMultiplicity ψ j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (eigenMultiplicity_pos ψ j).ne'
    have h1 : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [coeff_eigenIdempotent, coeff_eigenIdempotent,
      show ψ k = χ (k : G) from rfl]
    simp only [c]
    field_simp
  have hK : ∀ (v : ℝ[G]) x y, C (f x) (σ.asAlgebraHom v (f y)) =
      ∑ k : K, v.coeff k * C' x (τ k y) := fun v x y => by
    conv_lhs => rw [← sum_single_eq_real v]
    simp only [map_sum, LinearMap.sum_apply, σ.asAlgebraHom_single, LinearMap.smul_apply,
      map_smul, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (univ.filter (· ∈ K))) fun g _ hg => by
        rw [hout g (by simpa using hg), mul_zero],
      Finset.sum_subtype (p := (· ∈ K)) (univ.filter (· ∈ K)) (by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← hf, hres]
  have hadj : ∀ (v : ℝ[G]) x y,
      C (σ.asAlgebraHom v x) y = C x (σ.asAlgebraHom (v.mapDomain (·⁻¹)) y) := by
    intro v x y
    induction v using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, σ.asAlgebraHom_single_one,
        σ.asAlgebraHom_single_one, ← hσ g⁻¹, σ.inv_self_apply]
    | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
    | smul r a ha => simp [MonoidAlgebra.mapDomain_smul, ha]
  have hPinv : P.mapDomain (·⁻¹) = P := mapDomain_inv_eigenIdempotent χ j
  have hPP : P * P = P := eigenIdempotent_mul_self χ j
  -- the values of the form on the image of `f`
  have hval : ∀ x y, C (σ.asAlgebraHom P (f x)) (σ.asAlgebraHom P (f y)) =
      c * C' (τ.asAlgebraHom P' x) (τ.asAlgebraHom P' y) := fun x y => by
    rw [← apply_asAlgebraHom_real hτ (mapDomain_inv_eigenIdempotent ψ j), ← Module.End.mul_apply,
      ← map_mul, eigenIdempotent_mul_self, hadj, hPinv, ← Module.End.mul_apply, ← map_mul, hPP, hK]
    conv_rhs => rw [← sum_single_eq_real (eigenIdempotent ψ j)]
    simp only [map_sum, LinearMap.sum_apply, τ.asAlgebraHom_single, LinearMap.smul_apply,
      map_smul, smul_eq_mul, Finset.mul_sum, hP, mul_assoc]
    rfl
  have hR : C.signatureOn (LinearMap.range (σ.asAlgebraHom P ∘ₗ f)) =
      C'.signatureOn (eigenPart ψ τ j) := by
    rw [← signatureOn_smul_of_pos C' (eigenPart ψ τ j) hc]
    exact signatureOn_eq_of_pullback C (c • C') (p := σ.asAlgebraHom P ∘ₗ f)
      (p' := τ.asAlgebraHom P') rfl rfl fun x => hval x x
  have hle : ∀ v : ℝ[G], LinearMap.range (σ.asAlgebraHom (P * v) ∘ₗ f) ≤ eigenPart χ σ j :=
    fun v => by
      rintro _ ⟨y, rfl⟩
      exact ⟨σ.asAlgebraHom v (f y), by
        rw [← Module.End.mul_apply, ← map_mul]; rfl⟩
  -- an element acts on the idempotent as a combination of `1` and one element
  have hcomb : ∀ (g g₀ : G) (a b : ℝ),
      a + b * ((χ g₀ : ℂ) ^ j).re = ((χ g : ℂ) ^ j).re →
      b * ((χ g₀ : ℂ) ^ j).im = ((χ g : ℂ) ^ j).im →
      P * MonoidAlgebra.single g 1 =
        P * (MonoidAlgebra.single 1 a + MonoidAlgebra.single g₀ b) := fun g g₀ a b h1 h2 => by
    ext x
    simp only [P, mul_add, coeff_add, Finsupp.add_apply, coeff_eigenIdempotent_mul_single,
      map_one, Circle.coe_one, one_pow, Complex.one_re, Complex.one_im, ← h1, ← h2]
    ring
  have hmap : eigenPart χ σ j = ⨆ g,
      LinearMap.range (σ.asAlgebraHom (P * MonoidAlgebra.single g 1) ∘ₗ f) := by
    rw [eigenPart, LinearMap.range_eq_map, ← hgen, Submodule.map_iSup]
    refine iSup_congr fun g => ?_
    rw [← LinearMap.range_comp, map_mul, σ.asAlgebraHom_single_one]
    rfl
  by_cases hcase : (∀ g, ((χ g : ℂ) ^ j).im = 0) ∨ ∃ k : K, ((χ k : ℂ) ^ j).im ≠ 0
  · -- no more than the image of `f`
    have hmult : eigenMultiplicity ψ j = eigenMultiplicity χ j := by
      rcases hcase with h | ⟨k, hk⟩
      · rw [(eigenMultiplicity_eq_one_iff χ j).2 h,
          (eigenMultiplicity_eq_one_iff ψ j).2 fun k => h k]
      · rw [eigenMultiplicity_eq_two χ ⟨k, hk⟩, eigenMultiplicity_eq_two ψ ⟨k, hk⟩]
    suffices h : eigenPart χ σ j = LinearMap.range (σ.asAlgebraHom P ∘ₗ f) by rw [h, hR, hmult]
    refine le_antisymm ?_ (by simpa using hle 1)
    rw [hmap]
    refine iSup_le fun g => ?_
    obtain ⟨k, a, b, h1, h2⟩ : ∃ (k : K) (a b : ℝ),
        a + b * ((χ k : ℂ) ^ j).re = ((χ g : ℂ) ^ j).re ∧
          b * ((χ k : ℂ) ^ j).im = ((χ g : ℂ) ^ j).im := by
      rcases hcase with h | ⟨k, hk⟩
      · exact ⟨1, _, 0, by rw [zero_mul, add_zero], by rw [h g, zero_mul]⟩
      · exact ⟨k, _, _, sub_add_cancel _ _, div_mul_cancel₀ _ hk⟩
    rintro _ ⟨y, rfl⟩
    rw [hcomb g k a b h1 h2]
    refine ⟨a • y + b • τ k y, ?_⟩
    simp only [mul_add, map_add, LinearMap.comp_apply, LinearMap.add_apply, map_smul, hf]
    rw [show MonoidAlgebra.single (1 : G) a = a • (1 : ℝ[G]) by simp [one_def],
      show MonoidAlgebra.single (k : G) b = b • MonoidAlgebra.single (k : G) (1 : ℝ) by simp,
      mul_smul_comm, mul_smul_comm, mul_one, map_smul, map_smul, map_mul,
      σ.asAlgebraHom_single_one]
    rfl
  · push Not at hcase
    obtain ⟨⟨g₀, hg₀⟩, hKre⟩ := hcase
    rw [eigenMultiplicity_eq_two χ ⟨g₀, hg₀⟩, (eigenMultiplicity_eq_one_iff ψ j).2 fun k => hKre k]
    set b : ℝ := (((χ g₀ : ℂ) ^ j).im)⁻¹
    set a : ℝ := -(b * ((χ g₀ : ℂ) ^ j).re)
    set J : ℝ[G] := MonoidAlgebra.single 1 a + MonoidAlgebra.single g₀ b
    have hJ : ∀ x, (P * J).coeff x =
        eigenMultiplicity χ j / Fintype.card G * ((χ x : ℂ) ^ j).im := fun x => by
      simp only [P, J, mul_add, coeff_add, Finsupp.add_apply, coeff_eigenIdempotent_mul_single,
        map_one, Circle.coe_one, one_pow, Complex.one_re, Complex.one_im, a, b]
      field_simp
      ring
    have hn : ((χ g₀ : ℂ) ^ j).re * ((χ g₀ : ℂ) ^ j).re +
        ((χ g₀ : ℂ) ^ j).im * ((χ g₀ : ℂ) ^ j).im = 1 := by
      rw [← Complex.normSq_apply, map_pow, Circle.normSq_coe, one_pow]
    have hJJ : P * J * J.mapDomain (·⁻¹) = P := by
      rw [mul_assoc]
      simp only [J, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_single, inv_one, add_mul,
        mul_add, single_mul_single, one_mul, mul_one, mul_inv_cancel]
      ext x
      simp only [P, coeff_add, Finsupp.add_apply, coeff_eigenIdempotent_mul_single, map_one,
        Circle.coe_one, one_pow, Complex.one_re, Complex.one_im, pow_inv_eq_conj, Complex.conj_re,
        Complex.conj_im, coeff_eigenIdempotent, a, b]
      field_simp
      linear_combination -((eigenMultiplicity χ j : ℝ) * ((χ x : ℂ) ^ j).re) * hn
    have hsplit : eigenPart χ σ j = LinearMap.range (σ.asAlgebraHom P ∘ₗ f) ⊔
        LinearMap.range (σ.asAlgebraHom (P * J) ∘ₗ f) := by
      refine le_antisymm ?_ (sup_le (by simpa using hle 1) (hle J))
      rw [hmap]
      refine iSup_le fun g => ?_
      have hd : P * MonoidAlgebra.single g 1 =
          ((χ g : ℂ) ^ j).re • P + ((χ g : ℂ) ^ j).im • (P * J) := by
        ext x
        simp only [coeff_add, coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, hJ, smul_eq_mul]
        simp only [P, coeff_eigenIdempotent_mul_single, coeff_eigenIdempotent]
        ring
      rintro _ ⟨y, rfl⟩
      rw [hd, map_add, map_smul, map_smul, LinearMap.comp_apply, LinearMap.add_apply]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨y, rfl⟩)
        (Submodule.smul_mem _ _ ⟨y, rfl⟩)
    have horth : ∀ x ∈ LinearMap.range (σ.asAlgebraHom P ∘ₗ f),
        ∀ y ∈ LinearMap.range (σ.asAlgebraHom (P * J) ∘ₗ f), C x y = 0 := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hadj, hPinv, ← Module.End.mul_apply,
        ← map_mul, ← mul_assoc, hPP, hK]
      exact Finset.sum_eq_zero fun k _ => by rw [hJ, hKre k, mul_zero, zero_mul]
    have hiso : C.signatureOn (LinearMap.range (σ.asAlgebraHom (P * J) ∘ₗ f)) =
        C.signatureOn (LinearMap.range (σ.asAlgebraHom P ∘ₗ f)) :=
      signatureOn_eq_of_pullback C C (p := σ.asAlgebraHom (P * J) ∘ₗ f)
        (p' := σ.asAlgebraHom P ∘ₗ f) rfl rfl fun x => by
          simp only [LinearMap.comp_apply]
          rw [hadj, hadj, hPinv, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply,
            ← map_mul, hPP,
            show (P * J).mapDomain (·⁻¹) = P * J.mapDomain (·⁻¹) from
              (MonoidAlgebra.mapDomain_mul (invMonoidHom (α := G)) P J).trans
                (congrArg (· * _) hPinv),
            show P * J.mapDomain (·⁻¹) * (P * J) = P * (P * J * J.mapDomain (·⁻¹)) by ring, hJJ,
            hPP]
    rw [hsplit, signatureOn_sup hC horth, hiso, hR]
    push_cast
    ring

end Real

variable {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
  {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H} {A₀ : Submodule ℚ H}

/-- **A weight at one pair on the translates.** -/
theorem signatureOn_weighted_sub_induced (hχ : Function.Injective χ) (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hA : ∀ g ∈ K, ∀ x ∈ A₀, ρ g x ∈ A₀)
    (horth : ∀ g ∉ K, ∀ x ∈ A₀, ∀ y ∈ A₀, B x (ρ g y) = 0) {w : ℚ[G]}
    (hw : w.mapDomain (·⁻¹) = w) {j : ℕ} (hj : j < Fintype.card G)
    (hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i < 0)
    (hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) i)
    {u : ℚ[K]} (hu : u.mapDomain (·⁻¹) = u)
    (huneg : ∀ i, eigenIdempotent (χ.comp K.subtype) i = eigenIdempotent (χ.comp K.subtype) j →
      fourierValue (χ.comp K.subtype) (MonoidAlgebra.mapRingHom K (Rat.castHom ℝ) u) i < 0)
    (hupos : ∀ i, eigenIdempotent (χ.comp K.subtype) i ≠ eigenIdempotent (χ.comp K.subtype) j →
      0 < fourierValue (χ.comp K.subtype) (MonoidAlgebra.mapRingHom K (Rat.castHom ℝ) u) i) :
    (eigenMultiplicity (χ.comp K.subtype) j : ℤ) *
        ((B.weighted ρ w).signatureOn (⨆ g, A₀.map (ρ g)) -
          B.signatureOn (⨆ g, A₀.map (ρ g))) =
      (eigenMultiplicity χ j : ℤ) *
        ((B.weighted (ρ.comp K.subtype) u).signatureOn A₀ - B.signatureOn A₀) := by
  classical
  set ψ := χ.comp K.subtype
  set A := ⨆ g, A₀.map (ρ g)
  have hAinv : ∀ g, A ≤ A.comap (ρ g) := fun g => by
    refine iSup_le fun h => ?_
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_iSup_of_mem (g * h) ⟨x, hx, ?_⟩
    rw [map_mul]
    rfl
  have hA₀inv : ∀ k : K, A₀ ≤ A₀.comap ((ρ.comp K.subtype) k) := fun k x hx => hA k k.2 x hx
  have hle : A₀ ≤ A := fun x hx => Submodule.mem_iSup_of_mem 1 ⟨x, hx, by simp⟩
  obtain ⟨σ, hCs, hCi, hσt, hsig⟩ := exists_realification (B := B.restrict A)
    (ρ := ρ.subrepresentation A hAinv) ⟨fun x y => hB.eq (x : H) y⟩ fun g x y => hρ g x y
  obtain ⟨τ, hDs, hDi, hτt, hsig'⟩ := exists_realification (B := B.restrict A₀)
    (ρ := Representation.subrepresentation (ρ.comp K.subtype) A₀ hA₀inv)
    ⟨fun x y => hB.eq (x : H) y⟩
    fun g x y => hρ g x y
  have hkey := signatureOn_eigenPart_induced K χ hCs hCi (τ := τ)
    (C' := (B.restrict A₀).baseChange ℝ) (f := (Submodule.inclusion hle).baseChange ℝ)
    (fun k => ?_) ?_ (fun g hg => ?_) ?_ j
  · have hone : ∀ {G₀ : Type _} [CommGroup G₀],
        (1 : ℚ[G₀]).mapDomain (·⁻¹) = 1 := fun {G₀} _ => by simp [MonoidAlgebra.one_def]
    have hwR : ∀ {G₀ : Type _} [CommGroup G₀] {v : ℚ[G₀]}, v.mapDomain (·⁻¹) = v →
        (MonoidAlgebra.mapRingHom G₀ (Rat.castHom ℝ) v).mapDomain (·⁻¹) =
          MonoidAlgebra.mapRingHom G₀ (Rat.castHom ℝ) v := fun {G₀} _ v hv => by
      ext g
      show Finsupp.mapDomain (·⁻¹) _ g = _
      conv_lhs => rw [← inv_inv g]
      rw [Finsupp.mapDomain_apply inv_injective]
      simp only [MonoidAlgebra.coeff_mapRingHom]
      exact congrArg _ (by conv_lhs => rw [← hv]
                           exact Finsupp.mapDomain_apply inv_injective v.coeff g)
    have hmod := eigenIdempotent_mod ψ j
    have e1 : (B.weighted ρ w).signatureOn A - B.signatureOn A =
        -2 * ((B.restrict A).baseChange ℝ).signatureOn (eigenPart χ σ j) := by
      conv_lhs => arg 2; rw [← weighted_one (B := B) (ρ := ρ)]
      rw [signatureOn_weighted_subrepresentation hAinv,
        signatureOn_weighted_subrepresentation hAinv,
        hsig w hw, hsig 1 hone, signatureOn_weighted_eq_sub χ hχ hCs hCi (hwR hw) hj hneg hpos,
        map_one, map_one]
      rw [show ∀ C : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] A), C.compl₂ (1 : Module.End ℝ _) = C from
        fun C => LinearMap.ext₂ fun x y => rfl]
      ring
    have e2 : (B.weighted (ρ.comp K.subtype) u).signatureOn A₀ - B.signatureOn A₀ =
        -2 * ((B.restrict A₀).baseChange ℝ).signatureOn (eigenPart ψ τ j) := by
      conv_lhs => arg 2; rw [← weighted_one (B := B) (ρ := ρ.comp K.subtype)]
      rw [signatureOn_weighted_subrepresentation hA₀inv,
        signatureOn_weighted_subrepresentation hA₀inv, hsig' u hu, hsig' 1 hone,
        signatureOn_weighted_eq_sub ψ (hχ.comp Subtype.val_injective) hDs hDi (hwR hu)
          (Nat.mod_lt j Fintype.card_pos) (fun i hi => huneg i (hi.trans hmod.1))
          (fun i hi => hupos i fun e => hi (e.trans hmod.1.symm)),
        map_one, map_one]
      rw [show ∀ C : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] A₀), C.compl₂ (1 : Module.End ℝ _) = C from
        fun C => LinearMap.ext₂ fun x y => rfl, eigenPart, hmod.1, ← eigenPart]
      ring
    rw [e1, e2]
    linear_combination -2 * hkey
  · suffices h : (Submodule.inclusion hle).baseChange ℝ ∘ₗ τ k =
        σ k ∘ₗ (Submodule.inclusion hle).baseChange ℝ from LinearMap.congr_fun h
    ext x
    simp [hσt, hτt]
    rfl
  · suffices h : ((B.restrict A).baseChange ℝ).compl₁₂ ((Submodule.inclusion hle).baseChange ℝ)
        ((Submodule.inclusion hle).baseChange ℝ) = (B.restrict A₀).baseChange ℝ from
      LinearMap.congr_fun₂ h
    ext x y
    simp [LinearMap.BilinForm.baseChange_tmul]
  · suffices h : ((B.restrict A).baseChange ℝ).compl₁₂ ((Submodule.inclusion hle).baseChange ℝ)
        (σ g ∘ₗ (Submodule.inclusion hle).baseChange ℝ) = 0 from LinearMap.congr_fun₂ h
    ext x y
    simp [hσt, LinearMap.BilinForm.baseChange_tmul]
    exact horth g hg x x.2 y y.2
  · refine eq_top_iff.2 fun z hz => ?_
    clear hz
    set R := ⨆ g, LinearMap.range (σ g ∘ₗ (Submodule.inclusion hle).baseChange ℝ)
    induction z using TensorProduct.induction_on with
    | zero => exact R.zero_mem
    | add p q hp hq => exact R.add_mem hp hq
    | tmul r a =>
      obtain ⟨v, hv⟩ := a
      induction hv using Submodule.iSup_induction' with
      | mem g x hx =>
        obtain ⟨x₀, hx₀, rfl⟩ := hx
        refine Submodule.mem_iSup_of_mem g ⟨r ⊗ₜ ⟨x₀, hx₀⟩, ?_⟩
        rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, hσt]
        rfl
      | zero => rw [show (⟨0, A.zero_mem⟩ : A) = 0 from rfl, tmul_zero]; exact R.zero_mem
      | add x y hx hy ihx ihy =>
        rw [show (⟨x + y, A.add_mem hx hy⟩ : A) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, tmul_add]
        exact R.add_mem ihx ihy

end LinearMap.BilinForm
