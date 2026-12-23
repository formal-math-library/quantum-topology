import Canon.Lemmas.BraidRep.SmallRank.KauffmanForm
import Canon.Lemmas.BraidRep.UnitaryRep

/-!
# Two pairs created from the unit object and the exchange of their inner members

Let `V` be an object with an exact pairing with itself.  The state `twoCups V : 𝟙 ⟶ V^{⊗4}` has
a cup on the factors `0, 1` and a cup on the factors `2, 3`; `twoCaps V : V^{⊗4} ⟶ 𝟙` has the
two caps on the same pairs.

* `BraidRep.twoCups_comp_twoCaps`: two loops, `twoCups V ≫ twoCaps V = δ²`.
* `BraidRep.twoCups_comp_tl_comp_twoCaps`: with the Temperley–Lieb generator on the factors
  `1, 2` in between there is one loop, `δ`.
* `BraidRep.twoCups_comp_gen_comp_twoCaps`: for a braiding of Kauffman form `A + A⁻¹ U` the
  exchange of the factors `1, 2` in between gives `A δ² + A⁻¹ δ`.
* `BraidRep.SmallRank.IsTLType.normSq_twoCups_rep_mul`: in a unitary braided fusion category,
  for an object of Temperley–Lieb type at `r ≥ 4`, the squared absolute value of
  `⟨twoCups, σ₁ twoCups⟩` is the squared norm of `twoCups` squared, divided by
  `(2 cos(π/r))²`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace BraidRep

section Cups

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [ExactPairing V V]

/-- Two pairs created from the unit object: the morphism `𝟙 ⟶ V^{⊗4}` with a cup on the factors
`0, 1` and a cup on the factors `2, 3`, for an object `V` with an exact pairing with itself. -/
def twoCups : 𝟙_ C ⟶ tensorPow V 4 :=
  η_ V V ≫ V ◁ ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv))

/-- Two pairs fused to the unit object: the morphism `V^{⊗4} ⟶ 𝟙` with a cap on the factors
`0, 1` and a cap on the factors `2, 3`. -/
def twoCaps : tensorPow V 4 ⟶ 𝟙_ C :=
  V ◁ (V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom) ≫ ε_ V V

variable {V}

/-- The cap on the factors `1, 2` after the two cups on `0, 1` and `2, 3`: one zigzag. -/
theorem zigzag_cup_cap :
    (ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ (α_ V V (V ⊗ 𝟙_ C)).inv ≫
      ε_ V V ▷ (V ⊗ 𝟙_ C) = (ρ_ V).inv ≫ (λ_ (V ⊗ 𝟙_ C)).inv := by
  have h : (ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ (α_ V V (V ⊗ 𝟙_ C)).inv ≫
      ε_ V V ▷ (V ⊗ 𝟙_ C) = (ρ_ V).inv ≫ (V ◁ η_ V V ≫ (α_ V V V).inv ≫ ε_ V V ▷ V) ≫
        𝟙_ C ◁ (ρ_ V).inv := by
    monoidal
  rw [h, ExactPairing.coevaluation_evaluation]
  monoidal

/-- The cup on the factors `1, 2` before the two caps on `0, 1` and `2, 3`: one zigzag. -/
theorem zigzag_cap_cup :
    η_ V V ▷ (V ⊗ 𝟙_ C) ≫ (α_ V V (V ⊗ 𝟙_ C)).hom ≫ V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫
      (ρ_ V).hom = (λ_ (V ⊗ 𝟙_ C)).hom ≫ (ρ_ V).hom := by
  have h : η_ V V ▷ (V ⊗ 𝟙_ C) ≫ (α_ V V (V ⊗ 𝟙_ C)).hom ≫ V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫
      (ρ_ V).hom = 𝟙_ C ◁ (ρ_ V).hom ≫ (η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V) ≫
        (ρ_ V).hom := by
    monoidal
  rw [h, ExactPairing.evaluation_coevaluation]
  monoidal

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {δ : k}

/-- Two cups followed by the two caps on the same pairs: two loops. -/
theorem twoCups_comp_twoCaps (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) :
    twoCups V ≫ twoCaps V = (δ * δ) • 𝟙 (𝟙_ C) := by
  have h1 : (ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫
      (ρ_ V).hom = δ • 𝟙 V := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hloop,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  have h2 : twoCups V ≫ twoCaps V = η_ V V ≫ V ◁ ((ρ_ V).inv ≫
      V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom) ≫
        ε_ V V := by
    change (η_ V V ≫ V ◁ ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv))) ≫
      V ◁ (V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom) ≫ ε_ V V = _
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [h2, h1, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, hloop, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Two cups, the Temperley–Lieb generator on the factors `1, 2`, and the two caps: one loop. -/
theorem twoCups_comp_tl_comp_twoCaps (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) :
    twoCups V ≫ tl V 3 1 ≫ twoCaps V = δ • 𝟙 (𝟙_ C) := by
  have h1 : (ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ ((α_ V V (V ⊗ 𝟙_ C)).inv ≫
      (ε_ V V ≫ η_ V V) ▷ (V ⊗ 𝟙_ C) ≫ (α_ V V (V ⊗ 𝟙_ C)).hom) ≫
        V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom = 𝟙 V := by
    have e1 := zigzag_cup_cap (V := V)
    have e2 := zigzag_cap_cup (V := V)
    calc (ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ ((α_ V V (V ⊗ 𝟙_ C)).inv ≫
          (ε_ V V ≫ η_ V V) ▷ (V ⊗ 𝟙_ C) ≫ (α_ V V (V ⊗ 𝟙_ C)).hom) ≫
            V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom
        = ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ (α_ V V (V ⊗ 𝟙_ C)).inv ≫
            ε_ V V ▷ (V ⊗ 𝟙_ C)) ≫ (η_ V V ▷ (V ⊗ 𝟙_ C) ≫ (α_ V V (V ⊗ 𝟙_ C)).hom ≫
              V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom) := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = 𝟙 V := by
          rw [e1, e2]
          simp
  have h2 : twoCups V ≫ tl V 3 1 ≫ twoCaps V = η_ V V ≫ V ◁ ((ρ_ V).inv ≫
      V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv) ≫ ((α_ V V (V ⊗ 𝟙_ C)).inv ≫
        (ε_ V V ≫ η_ V V) ▷ (V ⊗ 𝟙_ C) ≫ (α_ V V (V ⊗ 𝟙_ C)).hom) ≫
          V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom) ≫ ε_ V V := by
    change (η_ V V ≫ V ◁ ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv))) ≫
      V ◁ ((α_ V V (V ⊗ 𝟙_ C)).inv ≫ (ε_ V V ≫ η_ V V) ▷ (V ⊗ 𝟙_ C) ≫
        (α_ V V (V ⊗ 𝟙_ C)).hom) ≫
          V ◁ (V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom) ≫ ε_ V V = _
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [h2, h1, MonoidalCategory.whiskerLeft_id, Category.id_comp, hloop]

variable [BraidedCategory C] {A : k}

/-- For a braiding of Kauffman form `A + A⁻¹ U`, two cups, the exchange of the factors `1, 2`
and the two caps give `A δ² + A⁻¹ δ`. -/
theorem twoCups_comp_gen_comp_twoCaps (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) :
    twoCups V ≫ (gen V 3 1).hom ≫ twoCaps V = (A * (δ * δ) + A⁻¹ * δ) • 𝟙 (𝟙_ C) := by
  rw [gen_hom_eq hβ 3 1, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp,
    twoCups_comp_twoCaps hloop, twoCups_comp_tl_comp_twoCaps hloop, smul_smul, smul_smul,
    add_smul]

end Cups

section Unitary

open TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {V : C} [ExactPairing V V]

/-- In a unitary fusion category, if the dagger of the cup of `V` is `c` times the cap, the
dagger of the two cups is `c²` times the two caps. -/
theorem dagger_twoCups {c : ℂ} (hc : dagger (η_ V V) = c • ε_ V V) :
    dagger (twoCups V) = (c * c) • twoCaps V := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  change dagger (η_ V V ≫ V ◁ ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ V ◁ (ρ_ V).inv))) =
    (c * c) • (V ◁ (V ◁ (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ (ρ_ V).hom) ≫ ε_ V V)
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_rightUnitor_inv, hc, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]

end Unitary

namespace SmallRank

open TensorCat DaggerCategory JonesRep

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C] {r : ℕ}
  {V : C} {W : ℕ → C}

/-- For a complex number `a` of absolute value one and a real number `δ ≠ 0` with
`a² + a⁻² = -δ`, the squared absolute value of `a + a⁻¹ δ⁻¹` is `δ⁻²`. -/
theorem normSq_add_inv_mul_inv {a : ℂ} {δ : ℝ} (ha : starRingEnd ℂ a = a⁻¹) (ha0 : a ≠ 0)
    (hδ : δ ≠ 0) (h : a ^ 2 + a⁻¹ ^ 2 = -(δ : ℂ)) :
    Complex.normSq (a + a⁻¹ * (δ : ℂ)⁻¹) = (δ ^ 2)⁻¹ := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, map_add, map_mul, map_inv₀, map_inv₀, ha, Complex.conj_ofReal, inv_inv]
  push_cast
  field_simp
  field_simp at h
  linear_combination (δ : ℂ) * h

/-- **The exchange of the inner members of two pairs.** Let `V` be an object of Temperley–Lieb
type at `r ≥ 4` in a unitary braided fusion category, with an exact pairing with itself, and
`ψ : 𝟙 ⟶ V^{⊗4}` the two cups. The squared absolute value of the scalar of `σ₁ ψ ≫ ψ†`, times
`(2 cos(π/r))²`, is the square of the squared norm of `ψ`. -/
theorem IsTLType.normSq_twoCups_rep_mul (h : IsTLType r V W) (hr : 4 ≤ r) [ExactPairing V V] :
    Complex.normSq (endScalar ℂ (twoCups V ≫
        (rep V 4 (Braid.BraidGroup.σ (n := 4) (1 : Fin 3))).hom ≫ dagger (twoCups V))) *
      (2 * Real.cos (Real.pi / r)) ^ 2 = daggerNormSq (twoCups V) ^ 2 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hV := h.simple_gen (by omega)
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hone : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  obtain ⟨ζ, a, hζ, ha, hβ, hloop⟩ := h.exists_braiding_eq_kauffmanA hr
  obtain ⟨c, hc⟩ := PathBasis.exists_smul_counit (V := V)
    (fun f => ⟨endScalar ℂ f,
      (endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ V) f).symm⟩)
    (dagger (η_ V V))
  set d : ℝ := 2 * Real.cos (Real.pi / r) with hd
  have hd1 : 1 < d ^ 2 := Kauffman.one_lt_two_mul_cos_sq hr
  have hd0 : d ≠ 0 := by
    rintro h0
    rw [h0] at hd1
    norm_num at hd1
  -- the sign `ζ²`
  have hs : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1 := by
    have h2 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (by linear_combination h3)
    · exact Or.inr (by linear_combination h3)
  obtain ⟨s, hs1, hsζ⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ζ ^ 2 = (s : ℂ) := by
    rcases hs with h2 | h2
    · exact ⟨1, by norm_num, by rw [h2]; norm_num⟩
    · exact ⟨-1, by norm_num, by rw [h2]; norm_num⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs1
  have hδ : ζ ^ 2 * ((d : ℝ) : ℂ) = ((s * d : ℝ) : ℂ) := by
    rw [hsζ]
    push_cast
    rfl
  rw [hδ] at hloop
  have hsd0 : s * d ≠ 0 := mul_ne_zero hs0 hd0
  -- the number `a` has absolute value one and `a² + a⁻² = -δ`
  have hA := star_kauffmanA r
  have hA0 := kauffmanA_ne_zero r
  have hAsq := kauffmanA_sq_add_inv_sq r
  rw [Complex.star_def] at hA
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hζinv : ζ⁻¹ ^ 2 = ζ ^ 2 := by
    field_simp
    linear_combination -hζ
  have hζconj : starRingEnd ℂ ζ = ζ⁻¹ := by
    have hn : Complex.normSq ζ = 1 := by
      have h4 : Complex.normSq ζ ^ 4 = 1 := by rw [← map_pow, hζ, map_one]
      have hnn := Complex.normSq_nonneg ζ
      nlinarith [sq_nonneg (Complex.normSq ζ ^ 2 - 1), sq_nonneg (Complex.normSq ζ - 1),
        sq_nonneg (Complex.normSq ζ + 1), sq_nonneg (Complex.normSq ζ)]
    rw [Complex.inv_def, hn]
    simp
  have ha0 : a ≠ 0 := by
    rcases ha with rfl | rfl
    · exact mul_ne_zero hζ0 hA0
    · exact mul_ne_zero hζ0 (inv_ne_zero hA0)
  have haconj : starRingEnd ℂ a = a⁻¹ := by
    rcases ha with rfl | rfl
    · rw [map_mul, hζconj, hA, mul_inv]
    · rw [map_mul, map_inv₀, hζconj, hA, mul_inv]
  have hasq : a ^ 2 + a⁻¹ ^ 2 = -((s * d : ℝ) : ℂ) := by
    have e : -((s * d : ℝ) : ℂ) = ζ ^ 2 * (kauffmanA r ^ 2 + (kauffmanA r)⁻¹ ^ 2) := by
      rw [hAsq, hsζ, ← hd]
      push_cast
      ring
    rw [e]
    rcases ha with rfl | rfl
    · rw [mul_inv, mul_pow, mul_pow, hζinv]
      ring
    · rw [mul_inv, mul_pow, mul_pow, hζinv, inv_inv]
      ring
  -- the two scalars
  have hnorm : twoCups V ≫ dagger (twoCups V) =
      (c * c * (((s * d : ℝ) : ℂ) * ((s * d : ℝ) : ℂ))) • 𝟙 (𝟙_ C) := by
    rw [dagger_twoCups hc, Linear.comp_smul, twoCups_comp_twoCaps hloop, smul_smul]
  have hN : ((daggerNormSq (twoCups V) : ℝ) : ℂ) =
      c * c * (((s * d : ℝ) : ℂ) * ((s * d : ℝ) : ℂ)) := by
    rw [comp_dagger_self_eq_daggerNormSq_smul] at hnorm
    exact smul_id_injective ℂ hone hnorm
  have hamp : twoCups V ≫ (rep V 4 (Braid.BraidGroup.σ (n := 4) (1 : Fin 3))).hom ≫
      dagger (twoCups V) = ((daggerNormSq (twoCups V) : ℝ) *
        (a + a⁻¹ * (((s * d : ℝ) : ℂ))⁻¹)) • 𝟙 (𝟙_ C) := by
    rw [rep_σ V 3 1, dagger_twoCups hc, Linear.comp_smul, Linear.comp_smul,
      twoCups_comp_gen_comp_twoCaps hloop hβ, smul_smul, hN]
    congr 1
    have hsdc : ((s * d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsd0
    field_simp
  rw [hamp, endScalar_smul_id ℂ hone, map_mul, Complex.normSq_ofReal,
    normSq_add_inv_mul_inv haconj ha0 hsd0 hasq]
  have hsd : (s * d) ^ 2 = d ^ 2 := by rw [mul_pow, hs1, one_mul]
  rw [hsd]
  field_simp

/-- For an object `V` of Temperley–Lieb type at `r ≥ 4` in a unitary braided fusion category,
with an exact pairing with itself, the two cups `𝟙 ⟶ V^{⊗4}` are not zero. -/
theorem IsTLType.twoCups_ne_zero (h : IsTLType r V W) (hr : 4 ≤ r) [ExactPairing V V] :
    twoCups V ≠ 0 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨ζ, a, hζ, -, -, hloop⟩ := h.exists_braiding_eq_kauffmanA hr
  intro h0
  have h2 := twoCups_comp_twoCaps hloop
  rw [h0, Limits.zero_comp] at h2
  have hd1 := Kauffman.one_lt_two_mul_cos_sq hr
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hne : ζ ^ 2 * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 hζ0) (Complex.ofReal_ne_zero.2 ?_)
    intro h3
    rw [h3] at hd1
    norm_num at hd1
  rcases smul_eq_zero.1 h2.symm with h3 | h3
  · exact mul_ne_zero hne hne h3
  · exact id_nonzero (𝟙_ C) h3

end SmallRank

end BraidRep
