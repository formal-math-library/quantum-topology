/-
Hiatt's coordinate change is determined by the normal form of the balanced monomials.
-/
import Canon.Lemmas.QuantumTorus.DilogRatioProduct
import Canon.Lemmas.Skein.HiattFlip
import Canon.Skein.ChekhovFock.HiattFlip

/-!
# Hiatt's coordinate change on a normal form of the balanced monomials

Let a triangulation be changed by a diagonal exchange in a square with diagonal `e₁`, faces
`(e₁, e₂, e₅)` and `(e₁, e₄, e₃)`, and four distinct sides.  Bonahon and Wong write every balanced
monomial of the new triangulation in exactly one way as a product of powers of
`Z' e₁ Z' e₂ Z' e₄`, `Z' e₂ Z' e₃`, `Z' e₄ Z' e₅`, `(Z' e₂) ^ 2`, `(Z' e₄) ^ 2` and of a monomial
away from the square, and they describe Hiatt's isomorphism by the images of these products.

## Main results

* `Checks.HiattFlip.existsUnique_normalForm`: every balanced monomial has exactly one normal form.
* `Checks.HiattFlip.isHiattFlip_iff`: an isomorphism is Hiatt's coordinate change exactly when it
  has the values of Bonahon and Wong on the normal forms.
-/

namespace Checks.HiattFlip

open Skein Skein.ChekhovFock Skein.QuantumTorus

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R]

/-- The generator of the edge `e` in the skew field of fractions of the Chekhov–Fock algebra. -/
noncomputable def gen (ω : Rˣ) (side : F → Fin 3 → E) (e : E) :
    QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  toFractionField ω (Surface.edgeForm side) (monomial ω side (Pi.single e 1))

/-- The product
`(Z e₁ Z e₂ Z e₄) ^ n₁ (Z e₂ Z e₃) ^ n₂ (Z e₄ Z e₅) ^ n₃ (Z e₂) ^ (2 n₄) (Z e₄) ^ (2 n₅) B` of
generators `Z` and of the monomial with exponent `B`. -/
noncomputable def normalForm (ω : Rˣ) (side : F → Fin 3 → E) (e₁ e₂ e₃ e₄ e₅ : E)
    (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ) : QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  (gen ω side e₁ * gen ω side e₂ * gen ω side e₄) ^ n₁ * (gen ω side e₂ * gen ω side e₃) ^ n₂ *
    (gen ω side e₄ * gen ω side e₅) ^ n₃ * (gen ω side e₂ ^ 2) ^ n₄ * (gen ω side e₄ ^ 2) ^ n₅ *
    toFractionField ω (Surface.edgeForm side) (monomial ω side B)

/-- The value of Bonahon and Wong on the normal form with the same exponents. -/
noncomputable def flippedForm (ω : Rˣ) (side : F → Fin 3 → E) (e₁ e₂ e₃ e₄ e₅ : E)
    (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ) : QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  (((ω ^ 4 : Rˣ) : R) • (gen ω side e₁ * gen ω side e₂ * gen ω side e₄) +
      (gen ω side e₁)⁻¹ * gen ω side e₂ * gen ω side e₄) ^ n₁ *
    ((ω : R) • (gen ω side e₁ * gen ω side e₂ * gen ω side e₃)) ^ n₂ *
    ((ω : R) • (gen ω side e₁ * gen ω side e₄ * gen ω side e₅)) ^ n₃ *
    (gen ω side e₂ ^ 2 + ((ω ^ 4 : Rˣ) : R) • (gen ω side e₁ ^ 2 * gen ω side e₂ ^ 2)) ^ n₄ *
    (gen ω side e₄ ^ 2 + ((ω ^ 4 : Rˣ) : R) • (gen ω side e₁ ^ 2 * gen ω side e₄ ^ 2)) ^ n₅ *
    toFractionField ω (Surface.edgeForm side) (monomial ω side B)

omit [DecidableEq F] in
/-- A normal form is a unit multiple of the monomial with the total exponent. -/
theorem exists_normalForm_eq (ω : Rˣ) (side : F → Fin 3 → E) (e₁ e₂ e₃ e₄ e₅ : E)
    (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ) :
    ∃ c : Rˣ, normalForm ω side e₁ e₂ e₃ e₄ e₅ n₁ n₂ n₃ n₄ n₅ B =
      (c : R) • toFractionField ω (Surface.edgeForm side)
        (monomial ω side (bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1])) := by
  obtain ⟨M, hM⟩ : ∃ M : (E → ℤ) → QuantumTorus.FractionField R ω (Surface.edgeForm side),
      ∀ k, M k = toFractionField ω (Surface.edgeForm side) (monomial ω side k) :=
    ⟨_, fun _ => rfl⟩
  have hT : IsTwisted ω (Surface.edgeForm side) M := by
    have h := FractionField.isTwisted_toFractionField_e (R := R) ω (Surface.edgeForm side)
    have h' : M = fun k => toFractionField ω (Surface.edgeForm side)
        (e ω (Surface.edgeForm side) k) := funext fun k => by rw [hM, monomial_eq_e]
    rw [h']
    exact h
  have hself : ∀ a, Surface.edgeForm side a a = 0 := Surface.edgeForm_self side
  have hg : ∀ a, gen ω side a = M (Pi.single a 1) := fun a => (hM _).symm
  obtain ⟨c₀, h₀, -⟩ := hT.exists_list_prod_eq hT
    [Pi.single e₁ 1, Pi.single e₂ 1, Pi.single e₄ 1]
  obtain ⟨c₁, h₁, -⟩ := hT.exists_list_prod_eq hT [Pi.single e₂ 1, Pi.single e₃ 1]
  obtain ⟨c₂, h₂, -⟩ := hT.exists_list_prod_eq hT [Pi.single e₄ 1, Pi.single e₅ 1]
  obtain ⟨c₃, h₃, -⟩ := hT.exists_list_prod_eq hT [Pi.single e₂ 1, Pi.single e₂ 1]
  obtain ⟨c₄, h₄, -⟩ := hT.exists_list_prod_eq hT [Pi.single e₄ 1, Pi.single e₄ 1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.sum_cons,
    List.sum_nil, add_zero, ← hg, ← mul_assoc, ← add_assoc] at h₀ h₁ h₂ h₃ h₄
  obtain ⟨c, hc, -⟩ := hT.exists_prod_zpow_eq hT hself
    [(c₀, Pi.single e₁ 1 + Pi.single e₂ 1 + Pi.single e₄ 1, n₁),
      (c₁, Pi.single e₂ 1 + Pi.single e₃ 1, n₂), (c₂, Pi.single e₄ 1 + Pi.single e₅ 1, n₃),
      (c₃, Pi.single e₂ 1 + Pi.single e₂ 1, n₄), (c₄, Pi.single e₄ 1 + Pi.single e₄ 1, n₅),
      (1, B, 1)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.sum_cons,
    List.sum_nil, add_zero, Units.val_one, one_smul, zpow_one, ← h₀, ← h₁, ← h₂, ← h₃, ← h₄,
    ← mul_assoc, ← add_assoc] at hc
  refine ⟨c, ?_⟩
  rw [normalForm, pow_two, pow_two, ← hM, hc, ← hM]
  congr 2
  simp [bwWeight, two_mul]

/-- The square of a diagonal exchange in the labels of Bonahon and Wong: the diagonal `e₁` is a
side of the two faces `(e₁, e₂, e₅)` and `(e₁, e₄, e₃)` only, and the four sides of the square are
distinct edges. -/
structure IsSquare (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (e₁ e₂ e₃ e₄ e₅ : E) : Prop where
  ne : f₁ ≠ f₂
  fst : (fun i => side f₁ (k₁ + i)) = ![e₁, e₂, e₅]
  snd : (fun i => side f₂ (k₂ + i)) = ![e₁, e₄, e₃]
  only : ∀ f k, side f k = e₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)
  nodup : [e₂, e₃, e₄, e₅].Nodup

namespace IsSquare

variable {side : F → Fin 3 → E} {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3} {e₁ e₂ e₃ e₄ e₅ : E}

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
/-- The diagonal and the four sides are five distinct edges. -/
theorem nodup' (h : IsSquare side f₁ k₁ f₂ k₂ e₁ e₂ e₃ e₄ e₅) : [e₁, e₂, e₃, e₄, e₅].Nodup := by
  have h10 : side f₁ k₁ = e₁ := by simpa using congrFun h.fst 0
  obtain ⟨ha, hb, hc, hd, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ h.ne
    (by rw [h10]; exact h.only)
  rw [h10] at ha hb hc hd
  have h11 : side f₁ (k₁ + 1) = e₂ := congrFun h.fst 1
  have h12 : side f₁ (k₁ + 2) = e₅ := congrFun h.fst 2
  have h21 : side f₂ (k₂ + 1) = e₄ := congrFun h.snd 1
  have h22 : side f₂ (k₂ + 2) = e₃ := congrFun h.snd 2
  rw [h11] at ha
  rw [h12] at hb
  rw [h21] at hc
  rw [h22] at hd
  refine List.nodup_cons.2 ⟨?_, h.nodup⟩
  simp [ha.symm, hb.symm, hc.symm, hd.symm]

omit [Fintype F] [DecidableEq E] in
/-- The parities of a balanced exponent on the two new faces. -/
theorem even_of_mem (h : IsSquare side f₁ k₁ f₂ k₂ e₁ e₂ e₃ e₄ e₅) {k : E → ℤ}
    (hk : k ∈ Surface.balancedExponents (Surface.flipSide side f₁ k₁ f₂ k₂)) :
    Even (k e₂ - k e₁ - k e₃) ∧ Even (k e₄ - k e₁ - k e₅) := by
  have h10 : side f₁ k₁ = e₁ := by simpa using congrFun h.fst 0
  have h20 : side f₂ k₂ = e₁ := by simpa using congrFun h.snd 0
  have h11 : side f₁ (k₁ + 1) = e₂ := congrFun h.fst 1
  have h12 : side f₁ (k₁ + 2) = e₅ := congrFun h.fst 2
  have h21 : side f₂ (k₂ + 1) = e₄ := congrFun h.snd 1
  have h22 : side f₂ (k₂ + 2) = e₃ := congrFun h.snd 2
  have h1 := (Surface.even_sum_sides_iff k _ k₁).1 (hk f₁)
  have h2 := (Surface.even_sum_sides_iff k _ k₂).1 (hk f₂)
  rw [Surface.flipSide_fst _ _ _ _ _ h.ne, Surface.flipSide_fst_add_one _ _ _ _ _ h.ne,
    Surface.flipSide_fst_add_two _ _ _ _ _ h.ne, h10, h12, h21] at h1
  rw [Surface.flipSide_snd _ _ _ _ _ h.ne, Surface.flipSide_snd_add_one _ _ _ _ _ h.ne,
    Surface.flipSide_snd_add_two _ _ _ _ _ h.ne, h20, h22, h11] at h2
  rw [Int.even_iff] at h1 h2 ⊢
  rw [Int.even_iff]
  omega

end IsSquare

omit [Fintype F] [DecidableEq F] in
/-- The exponents of the normal form with a given total exponent. -/
theorem bwWeight_eq_iff {e₁ e₂ e₃ e₄ e₅ : E} (hne : [e₁, e₂, e₃, e₄, e₅].Nodup) (k B : E → ℤ)
    (hB : ∀ e ∈ [e₁, e₂, e₃, e₄, e₅], B e = 0) (n₁ n₂ n₃ n₄ n₅ : ℤ) :
    bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] = k ↔
      k e₁ = n₁ ∧ k e₃ = n₂ ∧ k e₅ = n₃ ∧ k e₂ = k e₁ + k e₃ + 2 * n₄ ∧
        k e₄ = k e₁ + k e₅ + 2 * n₅ ∧ ∀ e ∉ [e₁, e₂, e₃, e₄, e₅], B e = k e := by
  have hv : ∀ e, bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] e = _ :=
    bwWeight_apply e₁ e₂ e₃ e₄ e₅ B _
  have hB' := hB
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] at hne hB
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hne
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := hB
  have v1 : bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] e₁ = n₁ := by
    rw [hv]; simp [h12, h13, h14, h15, hB1]
  have v2 : bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] e₂ = n₁ + n₂ + 2 * n₄ := by
    rw [hv]; simp [Ne.symm h12, h23, h24, h25, hB2]; ring
  have v3 : bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] e₃ = n₂ := by
    rw [hv]; simp [Ne.symm h13, Ne.symm h23, h34, h35, hB3]
  have v4 : bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] e₄ = n₁ + n₃ + 2 * n₅ := by
    rw [hv]; simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, hB4]; ring
  have v5 : bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] e₅ = n₃ := by
    rw [hv]; simp [Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, hB5]
  have v0 : ∀ e ∉ [e₁, e₂, e₃, e₄, e₅],
      bwWeight e₁ e₂ e₃ e₄ e₅ B ![n₁, n₂, n₃, n₄, n₅, 1] e = B e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    rw [hv]; simp [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2]
  constructor
  · rintro rfl
    exact ⟨v1, v3, v5, by rw [v1, v2, v3], by rw [v1, v4, v5], fun e he => (v0 e he).symm⟩
  · rintro ⟨k1, k3, k5, k2, k4, k0⟩
    funext e
    by_cases he : e ∈ [e₁, e₂, e₃, e₄, e₅]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [v1, k1]
      · rw [v2, k2, k1, k3]
      · rw [v3, k3]
      · rw [v4, k4, k1, k5]
      · rw [v5, k5]
    · rw [v0 e he, k0 e he]

variable {side : F → Fin 3 → E} {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3} {e₁ e₂ e₃ e₄ e₅ : E}

/-- **The normal form of the balanced monomials.** After a diagonal exchange every balanced
monomial is, up to a unit, a product `(Z' e₁ Z' e₂ Z' e₄) ^ n₁ (Z' e₂ Z' e₃) ^ n₂
(Z' e₄ Z' e₅) ^ n₃ (Z' e₂) ^ (2 n₄) (Z' e₄) ^ (2 n₅) B'` for exactly one choice of the exponents
`n₁, …, n₅` and of the monomial `B'` away from the square. -/
theorem existsUnique_normalForm (ω : Rˣ) (h : IsSquare side f₁ k₁ f₂ k₂ e₁ e₂ e₃ e₄ e₅)
    {k : E → ℤ} (hk : k ∈ Surface.balancedExponents (Surface.flipSide side f₁ k₁ f₂ k₂)) :
    ∃! p : (Fin 5 → ℤ) × (E → ℤ), (∀ e ∈ [e₁, e₂, e₃, e₄, e₅], p.2 e = 0) ∧
      ∃ c : Rˣ, toFractionField ω _ (monomial ω (Surface.flipSide side f₁ k₁ f₂ k₂) k) =
        (c : R) • normalForm ω (Surface.flipSide side f₁ k₁ f₂ k₂) e₁ e₂ e₃ e₄ e₅
          (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) p.2 := by
  have hne := h.nodup'
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h.even_of_mem hk
  refine ⟨(![k e₁, k e₃, k e₅, a, b], fun e => if e ∈ [e₁, e₂, e₃, e₄, e₅] then 0 else k e),
    ⟨fun e he => if_pos he, ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := exists_normalForm_eq ω (Surface.flipSide side f₁ k₁ f₂ k₂) e₁ e₂ e₃ e₄ e₅
      (k e₁) (k e₃) (k e₅) a b (fun e => if e ∈ [e₁, e₂, e₃, e₄, e₅] then 0 else k e)
    rw [(bwWeight_eq_iff hne k _ (fun e he => if_pos he) _ _ _ _ _).2
      ⟨rfl, rfl, rfl, by omega, by omega, fun e he => if_neg he⟩] at hc
    exact ⟨c⁻¹, (inv_smul_eq_iff (g := c).2 hc).symm⟩
  · rintro ⟨n, B⟩ ⟨hB, c, hc⟩
    obtain ⟨c', hc'⟩ := exists_normalForm_eq ω (Surface.flipSide side f₁ k₁ f₂ k₂) e₁ e₂ e₃ e₄ e₅
      (n 0) (n 1) (n 2) (n 3) (n 4) B
    rw [hc', smul_smul, ← map_smul] at hc
    have hk' := congrArg (coeff ω _) (toFractionField_injective hc)
    rw [map_smul, monomial_eq_e, monomial_eq_e, coeff_e, coeff_e, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_eq_single_iff] at hk'
    obtain ⟨h1, h3, h5, h2, h4, h0⟩ := (bwWeight_eq_iff hne k B hB _ _ _ _ _).1
      (hk'.resolve_right fun h => one_ne_zero h.1).1.symm
    refine Prod.ext ?_ ?_
    · funext i
      fin_cases i
      · exact h1.symm
      · exact h3.symm
      · exact h5.symm
      · change n 3 = a
        omega
      · change n 4 = b
        omega
    · funext e
      by_cases he : e ∈ [e₁, e₂, e₃, e₄, e₅]
      · exact (hB e he).trans (if_pos he).symm
      · exact (h0 e he).trans (if_neg he).symm

variable [Finite E]

/-- **The isomorphism of Hiatt in the form of Bonahon and Wong.** An isomorphism of the square
root fraction algebras after and before the diagonal exchange is Hiatt's coordinate change exactly
when it sends every balanced product of the normal form to
`(ω ^ 4 Z e₁ Z e₂ Z e₄ + (Z e₁)⁻¹ Z e₂ Z e₄) ^ n₁ (ω Z e₁ Z e₂ Z e₃) ^ n₂ (ω Z e₁ Z e₄ Z e₅) ^ n₃
((Z e₂) ^ 2 + ω ^ 4 (Z e₁) ^ 2 (Z e₂) ^ 2) ^ n₄ ((Z e₄) ^ 2 + ω ^ 4 (Z e₁) ^ 2 (Z e₄) ^ 2) ^ n₅ B`
with the same exponents. -/
theorem isHiattFlip_iff (ω : Rˣ) (h : IsSquare side f₁ k₁ f₂ k₂ e₁ e₂ e₃ e₄ e₅)
    (θ : balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R] balancedFraction ω side) :
    IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ θ ↔
      ∀ (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ), (∀ e ∈ [e₁, e₂, e₃, e₄, e₅], B e = 0) →
        ∀ x : balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂),
          (x : QuantumTorus.FractionField R ω
              (Surface.edgeForm (Surface.flipSide side f₁ k₁ f₂ k₂))) =
            normalForm ω _ e₁ e₂ e₃ e₄ e₅ n₁ n₂ n₃ n₄ n₅ B →
          (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
            flippedForm ω side e₁ e₂ e₃ e₄ e₅ n₁ n₂ n₃ n₄ n₅ B := by
  have h10 : side f₁ k₁ = e₁ := by simpa using congrFun h.fst 0
  have h20 : side f₂ k₂ = e₁ := by simpa using congrFun h.snd 0
  have hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
    rw [h10]
    exact h.only
  have h12 : side f₁ k₁ = side f₂ k₂ := h10.trans h20.symm
  have hne : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₂ ≠ e₅ ∧ e₃ ≠ e₄ ∧ e₃ ≠ e₅ ∧ e₄ ≠ e₅ := by
    simpa [not_or, and_assoc] using h.nodup
  -- Hiatt's coordinate change has these values
  have key : ∀ η : balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R]
        balancedFraction ω side,
      IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ η →
      ∀ (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ), (∀ e ∈ [e₁, e₂, e₃, e₄, e₅], B e = 0) →
        ∀ x : balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂),
          (x : QuantumTorus.FractionField R ω
              (Surface.edgeForm (Surface.flipSide side f₁ k₁ f₂ k₂))) =
            normalForm ω _ e₁ e₂ e₃ e₄ e₅ n₁ n₂ n₃ n₄ n₅ B →
          (η x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
            flippedForm ω side e₁ e₂ e₃ e₄ e₅ n₁ n₂ n₃ n₄ n₅ B := by
    intro η hη n₁ n₂ n₃ n₄ n₅ B hB x hx
    refine coe_flip_bonahonWong ω side _ f₁ k₁ f₂ k₂ h.ne h12 hi rfl e₁ e₂ e₃ e₄ e₅ h10
      (congrFun h.fst 1) (congrFun h.fst 2) (congrFun h.snd 1) (congrFun h.snd 2) hne η.toAlgHom
      (fun k hk y hy => ?_) _ (fun _ => rfl) _ (fun _ => rfl) n₁ n₂ n₃ n₄ n₅ B
      ⟨hB e₁ (by simp), hB e₂ (by simp), hB e₃ (by simp), hB e₄ (by simp), hB e₅ (by simp)⟩ x hx
    rw [dilogRatio_eq_prod]
    exact hη.2.2.2 k hk y hy
  refine ⟨key θ, fun hθ => ?_⟩
  -- the isomorphism of the lemma library is Hiatt's coordinate change
  have hη : IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      (hiattFlipEquiv ω side f₁ k₁ f₂ k₂ h.ne h12 hi) := by
    refine ⟨h.ne, h12, rfl, fun k hk x hx => ?_⟩
    rw [flipFactor, ← dilogRatio_eq_prod]
    exact coe_hiattFlipEquiv_monomial ω side f₁ k₁ f₂ k₂ h.ne h12 hi k hk x hx
  -- and `θ` agrees with it on the balanced monomials
  refine ⟨h.ne, h12, rfl, fun k hk x hx => ?_⟩
  obtain ⟨⟨n, B⟩, ⟨hB, c, hc⟩, -⟩ := existsUnique_normalForm (R := R) ω h hk
  have hx' : ((((c⁻¹ : Rˣ) : R) • x : balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂)) :
      QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide side f₁ k₁ f₂ k₂))) =
      normalForm ω _ e₁ e₂ e₃ e₄ e₅ (n 0) (n 1) (n 2) (n 3) (n 4) B := by
    rw [Subalgebra.coe_smul, hx, hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]
  have h1 := (hθ _ _ _ _ _ B hB _ hx').trans (key _ hη _ _ _ _ _ B hB _ hx').symm
  rw [map_smul, map_smul] at h1
  have h2 : θ x = hiattFlipEquiv ω side f₁ k₁ f₂ k₂ h.ne h12 hi x :=
    smul_left_cancel (c⁻¹ : Rˣ) (Subtype.ext h1)
  rw [h2]
  exact hη.2.2.2 k hk x hx

end Checks.HiattFlip
