/-
Tests for Rouquier's divided powers `E_s^(n)` and `F_s^(n)`.
-/
import Canon.KacMoody.RightDualDividedPower
import Canon.KacMoody.RightDual.Sanity
import Canon.KacMoody.HalfDividedPower.Sanity
import Canon.Lemmas.Bicategory.PresentedEnd
import Canon.Lemmas.KLR.NilHeckeDual
import Canon.Lemmas.KacMoody.RankOne

/-!
# Tests for the divided powers `E_s^(n)` and `F_s^(n)`

The dual pair `(E_s^n, F_s^n)` of `A₁` (`KacMoody.A1.powerAdjunction`) is the identity adjunction
for `n = 0` and the composite with the dual pair of the letters for `n + 1`; taking mates under
it reverses the order of the strands, and the induced dots and crossings of `F_s^n` satisfy the
relations of the nil Hecke ring; for `sl₂` over `ℚ` its unit and counit are not zero.

For the pair of the divided powers (`KacMoody.A1.dividedPowers`): the first is the summand
`b_n E_s^n` of `B`, not zero over `ℚ` and proper for `n = 2`. The second is carried by the image
of the word of `n` letters `F_s`, with the identity for `n = 0` and `n = 1` and, for `n = 2`,
with a dot on the right strand followed by the crossing of the two downward strands, the mate
of `b'_2 = X_1 T_1`; in `A₁` its idempotent followed by a crossing of `F_s^n` is zero for every
`n`, the reverse of the order on `E_s^n`, where a crossing followed by
`b'_n = X_1^{n-1} ⋯ X_{n-1} T_{w[1,n]}` is zero. It is compatible with composition of
pseudofunctors, is computed in `A₁` itself and in the 2-Kac–Moody algebra `A`, and `F^(1) 1_1` is
not zero in `A₁` nor in `A` for `sl₂` over `ℚ`.
-/

namespace KacMoody

universe u v w u₁ v₁ w₁ u₂ v₂ w₂

open CategoryTheory PresentedBicategory Bicategory

namespace Sanity

section Presented

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w₂} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- On two strands the diagram of `b'_2` is the crossing followed by a dot on the left
strand. -/
theorem powerIdemDiagram_two (i : I) (lam : X) :
    cell (Eb α regEx domEx codEx R i lam 2) (Eb α regEx domEx codEx R i lam 2) _
        (powerIdemDiagram_mem_cells i lam 2) =
      (blockCross (Eb α regEx domEx codEx R i lam 2) 1 i [] [] 2 0 : _ ⟶ _) ≫
        blockDot (Eb α regEx domEx codEx R i lam 2) 1 i [] [] 2 0 := by
  rw [blockDot_eq_cell _ 1 i [] [] 2 (Eb_val' ..) (by omega),
    blockCross_eq_cell _ 1 i [] [] 2 (Eb_val' ..) (by omega), cell_comp_cell]
  exact cell_congr (by simp [powerIdemDiagram, strandDot, strandCross, List.range_succ])

/-- The class of the diagram of `b'_n` is the product of the staircase of the dots and of the
crossings of the block along the longest permutation, the crossings coming first in the
composition: `X_1^{n-1} ⋯ X_{n-1} T_{w[1,n]}` in the ring of 2-endomorphisms of `E_i^n`. -/
theorem powerIdemDiagram_eq_nilStair_mul_nilLong (i : I) (lam : X) (n : ℕ) :
    (cell (Eb α regEx domEx codEx R i lam n) (Eb α regEx domEx codEx R i lam n) _
        (powerIdemDiagram_mem_cells i lam n) : End (Eb α regEx domEx codEx R i lam n)) =
      KLRAlgebra.nilStair (blockDot (Eb α regEx domEx codEx R i lam n) 1 i [] [] n) n *
        KLRAlgebra.nilLong (blockCross (Eb α regEx domEx codEx R i lam n) 1 i [] [] n) n := by
  have hf := Eb_val' (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) (α := α) i lam n
  have hS : stairDots k α lam 1 i n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (Eb α regEx domEx codEx R i lam n).1
      (Eb α regEx domEx codEx R i lam n).1 := by
    rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
  have hL : longCross k α lam 1 i n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (Eb α regEx domEx codEx R i lam n).1
      (Eb α regEx domEx codEx R i lam n).1 := by
    rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
  rw [← toEnd_stairDots (Eb α regEx domEx codEx R i lam n) 1 i [] [] n hf,
    ← toEnd_longCross (Eb α regEx domEx codEx R i lam n) 1 i [] [] n hf,
    ← toEnd_mul (Eb α regEx domEx codEx R i lam n) hL hS]
  exact (cell_congr (powerIdemDiagram_eq lam i n)).trans
    (toEnd_of_mem (Eb α regEx domEx codEx R i lam n) (mul_mem_cells hL hS)).symm

include hR in
/-- On `n` strands of a colour `i` with `Q_ii = 0`, a crossing of two neighbouring strands
followed by the class of the diagram of `b'_n` is zero: `T_{w[1,n]} T_r = 0`. -/
theorem blockCross_comp_powerIdemDiagram (i : I) (hQ0 : Q i i = 0) (lam : X) (n r : ℕ)
    (hr : r + 1 < n) :
    (blockCross (Eb α regEx domEx codEx R i lam n) 1 i [] [] n r : _ ⟶ _) ≫
        cell (Eb α regEx domEx codEx R i lam n) (Eb α regEx domEx codEx R i lam n) _
          (powerIdemDiagram_mem_cells i lam n) = 0 := by
  have hN := isNilHecke_blockUp (Eb α regEx domEx codEx R i lam n) i [] [] n Q hR hQ0
    (Eb_val' ..)
  have h := powerIdemDiagram_eq_nilStair_mul_nilLong (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (R := R) (α := α) (k := k) i lam n
  have key : KLRAlgebra.nilStair (blockDot (Eb α regEx domEx codEx R i lam n) 1 i [] [] n) n *
      KLRAlgebra.nilLong (blockCross (Eb α regEx domEx codEx R i lam n) 1 i [] [] n) n *
        blockCross (Eb α regEx domEx codEx R i lam n) 1 i [] [] n r = 0 := by
    rw [mul_assoc, hN.nilLong_mul_cross hr le_rfl, mul_zero]
  rw [← h] at key
  exact key

include hR in
/-- The mate of the crossing of `E_i E_i` followed by a dot on the left strand is a dot on the
right strand of `F_i F_i` followed by the crossing of the two downward strands. -/
theorem conjugateEquiv_powerIdemDiagram_two (i : I) (lam : X) :
    conjugateEquiv (adjB Q hR i lam 2) (adjB Q hR i lam 2)
        (cell (Eb α regEx domEx codEx R i lam 2) (Eb α regEx domEx codEx R i lam 2) _
          (powerIdemDiagram_mem_cells i lam 2)) =
      (blockDot (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 1 : _ ⟶ _) ≫
        blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 := by
  rw [powerIdemDiagram_two, ← conjugateEquiv_comp _ (adjB Q hR i lam 2) _,
    conjugateEquiv_blockCross Q hR i lam 2 0 (by omega),
    conjugateEquiv_blockDot Q hR i lam 2 0 (by omega)]

include hR in
/-- On `F_i^n` with `Q_ii = 0`, the mate of `b'_n` followed by a crossing of two neighbouring
strands is zero: taking mates reverses composition, and a crossing followed by `b'_n` is
zero. -/
theorem conjugateEquiv_powerIdemDiagram_comp_blockCross (i : I) (hQ0 : Q i i = 0) (lam : X)
    (n r : ℕ) (hr : r + 1 < n) :
    conjugateEquiv (adjB Q hR i lam n) (adjB Q hR i lam n)
          (cell (Eb α regEx domEx codEx R i lam n) (Eb α regEx domEx codEx R i lam n) _
            (powerIdemDiagram_mem_cells i lam n)) ≫
        blockCross (Fb α regEx domEx codEx R i lam n) (-1) i [] [] n r = 0 := by
  have h1 := conjugateEquiv_blockCross (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    i lam n (n - 2 - r) (by omega)
  rw [show n - 2 - (n - 2 - r) = r by omega] at h1
  rw [← h1, Bicategory.conjugateEquiv_comp,
    blockCross_comp_powerIdemDiagram Q hR i hQ0 lam n (n - 2 - r) (by omega)]
  have hz := conjugateEquiv_add (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    i lam n) (adjB Q hR i lam n) 0 0
  rw [add_zero] at hz
  exact left_eq_add.1 hz

include hR in
/-- If the counit of the adjunction between `E_i^n` and `F_i^n` is zero, so is the identity of
`E_i^n`, by the triangle identity. -/
theorem id_Eb_eq_zero_of_counit_eq_zero (i : I) (lam : X) (n : ℕ)
    (h : (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam n).counit = 0) :
    𝟙 (Eb α regEx domEx codEx R i lam n) = 0 := by
  have ht := (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam n).left_triangle
  rw [h] at ht
  have hz := PresentedBicategory.whiskerLeft_zero (Eb α regEx domEx codEx R i lam n)
    (Fb α regEx domEx codEx R i lam n ≫ Eb α regEx domEx codEx R i lam n) (𝟙 _)
  rw [leftZigzag, bicategoricalComp, hz, Limits.comp_zero, Limits.comp_zero] at ht
  have e : 𝟙 (Eb α regEx domEx codEx R i lam n) =
      (λ_ _).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (ρ_ _).hom := by simp
  rw [e, ← ht, Limits.zero_comp, Limits.comp_zero]

include hR in
/-- If the unit of the adjunction between `E_i^n` and `F_i^n` is zero, so is the identity of
`E_i^n`, by the triangle identity. -/
theorem id_Eb_eq_zero_of_unit_eq_zero (i : I) (lam : X) (n : ℕ)
    (h : (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam n).unit = 0) :
    𝟙 (Eb α regEx domEx codEx R i lam n) = 0 := by
  have ht := (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam n).left_triangle
  rw [h] at ht
  rw [leftZigzag, bicategoricalComp, PresentedBicategory.zero_whiskerRight,
    Limits.zero_comp] at ht
  have e : 𝟙 (Eb α regEx domEx codEx R i lam n) =
      (λ_ _).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (ρ_ _).hom := by simp
  rw [e, ← ht, Limits.zero_comp, Limits.comp_zero]

include hR in
/-- If the identity of `F_i^n` is zero, so is the identity of its left adjoint `E_i^n`: the
counit factors through the identity of `F_i^n`. -/
theorem id_Eb_eq_zero_of_id_Fb_eq_zero (i : I) (lam : X) (n : ℕ)
    (h : 𝟙 (Fb α regEx domEx codEx R i lam n) = 0) : 𝟙 (Eb α regEx domEx codEx R i lam n) = 0 := by
  refine id_Eb_eq_zero_of_counit_eq_zero Q hR i lam n ?_
  rw [← Category.id_comp (adjB Q hR i lam n).counit, ← Bicategory.id_whiskerRight, h,
    PresentedBicategory.zero_whiskerRight, Limits.zero_comp]

include hR in
/-- On `F_i F_i` with `Q_ii = 0`, a dot on the right strand followed by the crossing is neither
zero nor the identity unless the identity of `F_i F_i` is zero: by the nil Hecke relations on
the downward strands either equality makes the crossing zero, and then `1 = 0`. -/
theorem blockDot_comp_blockCross_ne (i : I) (hQ0 : Q i i = 0) (lam : X)
    (h : 𝟙 (Fb α regEx domEx codEx R i lam 2) ≠ 0) :
    (blockDot (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 1 : _ ⟶ _) ≫
          blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 ≠ 0 ∧
      (blockDot (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 1 : _ ⟶ _) ≫
          blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 ≠ 𝟙 _ := by
  have hN := isNilHecke_Fb (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam 2 hQ0
  have h1 := hN.cross_sq 0 (by norm_num)
  have h2 := hN.dot_cross_lo 0 (by norm_num)
  simp only [neg_mul, mul_neg, neg_neg, zero_add] at h1 h2
  have h01 : (1 : End (Fb α regEx domEx codEx R i lam 2)) ≠ 0 := h
  generalize blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 = C at h1 h2 ⊢
  generalize blockDot (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 = D at h2 ⊢
  have h3 : C * D 1 = D 0 * C + 1 := by
    calc C * D 1 = D 0 * C + (-(D 0 * C) - -(C * D 1)) := by abel
      _ = D 0 * C + 1 := by rw [h2]; abel
  constructor
  · intro h0
    change C * D 1 = 0 at h0
    have h4 : C = 0 := by
      have e : (D 0 * C + 1) * C = 0 := by rw [← h3, h0, zero_mul]
      rwa [add_mul, mul_assoc, h1, mul_zero, zero_add, one_mul] at e
    rw [h4, zero_mul, mul_zero, zero_add] at h3
    exact h01 h3.symm
  · intro h0
    change C * D 1 = 1 at h0
    have h4 : C = 0 := by
      have e : C * (C * D 1) = C := by rw [h0, mul_one]
      rw [← e, ← mul_assoc, h1, zero_mul]
    rw [h4, zero_mul] at h0
    exact h01 h0.symm

include hR in
/-- On `F_i F_i` with `Q_ii = 0`, the crossing followed by a dot on the right strand and then by
the crossing again is the crossing, by the nil Hecke relations on the downward strands. -/
theorem blockCross_comp_blockDot_comp_blockCross (i : I) (hQ0 : Q i i = 0) (lam : X) :
    (blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 : _ ⟶ _) ≫
        (blockDot (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 1 : _ ⟶ _) ≫
          blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 =
      blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 := by
  have hN := isNilHecke_Fb (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam 2 hQ0
  have h1 := hN.cross_sq 0 (by norm_num)
  have h2 := hN.dot_cross_lo 0 (by norm_num)
  simp only [neg_mul, mul_neg, neg_neg, zero_add] at h1 h2
  generalize blockCross (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 0 = C at h1 h2 ⊢
  generalize blockDot (Fb α regEx domEx codEx R i lam 2) (-1) i [] [] 2 = D at h2 ⊢
  change C * D 1 * C = C
  have h3 : C * D 1 = D 0 * C + 1 := by
    calc C * D 1 = D 0 * C + (-(D 0 * C) - -(C * D 1)) := by abel
      _ = D 0 * C + 1 := by rw [h2]; abel
  rw [h3, add_mul, mul_assoc, h1, mul_zero, zero_add, one_mul]

end Presented

section General

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (Q : I → I → MvPolynomial (Fin 2) k) {𝒜 : Type u₁} [Bicategory.{w₁, v₁} 𝒜]
  (Φ : Pseudofunctor (A1 k α Q) 𝒜)

/-- The 1-morphism `E_s^n 1_λ` of `A₁`: the word of `n` letters `E_s`, from the weight `λ` to
the weight `λ + n α_s`. -/
def powerE (s : I) (lam : X) (n : ℕ) :
    A1.obj k α Q lam ⟶ A1.obj k α Q (wtUp α s lam n) :=
  Eb α _ _ _ _ s lam n

/-- The 1-morphism `F_s^n 1_{λ + n α_s}` of `A₁`: the word of `n` letters `F_s`, from the
weight `λ + n α_s` to the weight `λ`. -/
def powerF (s : I) (lam : X) (n : ℕ) :
    A1.obj k α Q (wtUp α s lam n) ⟶ A1.obj k α Q lam :=
  Fb α _ _ _ _ s lam n

/-- The endomorphism `b'_n = X_1^{n-1} ⋯ X_{n-1} T_{w[1,n]}` of `E_s^n 1_λ` in `A₁`: the class
of the crossing of all the strands followed by the staircase of dots. -/
noncomputable def powerIdem (s : I) (lam : X) (n : ℕ) :
    powerE k α Q s lam n ⟶ powerE k α Q s lam n :=
  cell _ _ (powerIdemDiagram k α lam s n) (powerIdemDiagram_mem_cells s lam n)

/-- The first of the two divided powers is `E_s^(n)`, the summand `b_n E_s^n` of `E_s^n` in the
idempotent completion of `B`, whatever the ambient 2-category and the weight. -/
theorem dividedPowers_fst (s : I) (hQ : Q s s = 0) (lam : X) (n : ℕ) :
    (A1.dividedPowers k α Q Φ s hQ lam n).1 = B.dividedPowerE k Q s n :=
  rfl

/-- The endomorphism `b'_0` of the identity 1-morphism of `A₁` is the identity. -/
theorem powerIdem_zero (s : I) (lam : X) : powerIdem k α Q s lam 0 = 𝟙 _ :=
  cell_congr (by simp [powerIdemDiagram])

/-- The endomorphism `b'_1` of `E_s 1_λ` in `A₁` is the identity. -/
theorem powerIdem_one (s : I) (lam : X) : powerIdem k α Q s lam 1 = 𝟙 _ :=
  cell_congr (by simp [powerIdemDiagram])

/-- `F_s^(0)` is the identity 1-morphism with its identity: the image under `Φ` of the empty
word with the identity 2-morphism. -/
theorem dividedPowers_zero_snd (s : I) (hQ : Q s s = 0) (lam : X) :
    (A1.dividedPowers k α Q Φ s hQ lam 0).2.X = Φ.map (𝟙 (A1.obj k α Q lam)) ∧
      (A1.dividedPowers k α Q Φ s hQ lam 0).2.p = 𝟙 _ :=
  ⟨rfl, (congrArg Φ.map₂ ((congrArg (conjugateEquiv (A1.powerAdjunction k α Q s lam 0)
    (A1.powerAdjunction k α Q s lam 0)) (powerIdem_zero k α Q s lam)).trans
      (conjugateEquiv_id _))).trans (Φ.map₂_id _)⟩

/-- `F_s^(1)` is `F_s` itself: the idempotent is the identity of `Φ(F_s 1_{λ + α_s})`. -/
theorem dividedPowers_one_snd_p (s : I) (hQ : Q s s = 0) (lam : X) :
    (A1.dividedPowers k α Q Φ s hQ lam 1).2.p = 𝟙 _ :=
  (congrArg Φ.map₂ ((congrArg (conjugateEquiv (A1.powerAdjunction k α Q s lam 1)
    (A1.powerAdjunction k α Q s lam 1)) (powerIdem_one k α Q s lam)).trans
      (conjugateEquiv_id _))).trans (Φ.map₂_id _)

/-- The dot on the strand number `r` of `E_s^n 1_λ` in `A₁`, the strands counted from the left
starting at `0`. -/
noncomputable def dotE (s : I) (lam : X) (n r : ℕ) :
    powerE k α Q s lam n ⟶ powerE k α Q s lam n :=
  blockDot (Eb α _ _ _ _ s lam n) 1 s [] [] n r

/-- The crossing of the strands number `r` and `r + 1` of `E_s^n 1_λ` in `A₁`. -/
noncomputable def crossE (s : I) (lam : X) (n r : ℕ) :
    powerE k α Q s lam n ⟶ powerE k α Q s lam n :=
  blockCross (Eb α _ _ _ _ s lam n) 1 s [] [] n r

/-- The dot on the strand number `r` of `F_s^n` in `A₁`: the dot on `E_s` turned around by a
unit on its left and a counit on its right, between the other strands. -/
noncomputable def dotF (s : I) (lam : X) (n r : ℕ) :
    powerF k α Q s lam n ⟶ powerF k α Q s lam n :=
  blockDot (Fb α _ _ _ _ s lam n) (-1) s [] [] n r

/-- The crossing of the strands number `r` and `r + 1` of `F_s^n` in `A₁`: the crossing of two
strands `E_s` turned around by two units and two counits, between the other strands. -/
noncomputable def crossF (s : I) (lam : X) (n r : ℕ) :
    powerF k α Q s lam n ⟶ powerF k α Q s lam n :=
  blockCross (Fb α _ _ _ _ s lam n) (-1) s [] [] n r

/-- The dual pair `(E_s^0, F_s^0)` is the identity adjunction of the identity 1-morphism. -/
theorem powerAdjunction_zero (s : I) (lam : X) :
    A1.powerAdjunction k α Q s lam 0 = Bicategory.Adjunction.id (A1.obj k α Q lam) :=
  rfl

/-- The dual pair `(E_s^(n+1), F_s^(n+1))` is the composite of the dual pair `(E_s^n, F_s^n)`
with the dual pair `(E_s, F_s)` of the letters at the weight `λ + n α_s`, whose unit and counit
are the generating 2-morphisms `η_s` and `ε_s` of `A₁`. -/
theorem powerAdjunction_succ (s : I) (lam : X) (n : ℕ) :
    A1.powerAdjunction k α Q s lam (n + 1) =
      (A1.powerAdjunction k α Q s lam n).comp (A1_adjunction k α Q s (wtUp α s lam n)) :=
  rfl

/-- The action on `F_s^n` induced by the dots: the mate of the dot on the strand number `r` of
`E_s^n 1_λ` under the dual pair is the dot on the strand number `n - 1 - r` of `F_s^n`. -/
theorem powerAdjunction_conjugateEquiv_dotE (s : I) (lam : X) (n r : ℕ) (hr : r < n) :
    conjugateEquiv (A1.powerAdjunction k α Q s lam n) (A1.powerAdjunction k α Q s lam n)
        (dotE k α Q s lam n r) = dotF k α Q s lam n (n - 1 - r) :=
  conjugateEquiv_blockDot Q (fun _ _ _ => subset_rfl) s lam n r hr

/-- The action on `F_s^n` induced by the crossings: the mate of the crossing of the strands
number `r` and `r + 1` of `E_s^n 1_λ` under the dual pair is the crossing of the strands number
`n - 2 - r` and `n - 1 - r` of `F_s^n`. -/
theorem powerAdjunction_conjugateEquiv_crossE (s : I) (lam : X) (n r : ℕ) (hr : r + 1 < n) :
    conjugateEquiv (A1.powerAdjunction k α Q s lam n) (A1.powerAdjunction k α Q s lam n)
        (crossE k α Q s lam n r) = crossF k α Q s lam n (n - 2 - r) :=
  conjugateEquiv_blockCross Q (fun _ _ _ => subset_rfl) s lam n r hr

/-- The action on `F_s^n` induced by the action on `E_s^n`: when `Q_ss = 0`, the mates under
the dual pair of the dots of `E_s^n 1_λ`, in the reverse order, with the opposites of the mates
of its crossings, in the reverse order, satisfy the relations of the nil Hecke ring of rank `n`
among the endomorphisms of `F_s^n`. -/
theorem powerAdjunction_isNilHecke (s : I) (hQ : Q s s = 0) (lam : X) (n : ℕ) :
    KLRAlgebra.IsNilHecke (A := End (powerF k α Q s lam n))
      (fun r => conjugateEquiv (A1.powerAdjunction k α Q s lam n)
        (A1.powerAdjunction k α Q s lam n) (dotE k α Q s lam n (n - 1 - r)))
      (fun r => Neg.neg (α := End (powerF k α Q s lam n))
        (conjugateEquiv (A1.powerAdjunction k α Q s lam n)
          (A1.powerAdjunction k α Q s lam n) (crossE k α Q s lam n (n - 2 - r)))) n :=
  isNilHecke_congr (isNilHecke_Fb Q (fun _ _ _ => subset_rfl) s lam n hQ)
    (fun a ha => ((powerAdjunction_conjugateEquiv_dotE k α Q s lam n (n - 1 - a) (by omega)).trans
      (congrArg (dotF k α Q s lam n) (show n - 1 - (n - 1 - a) = a by omega))).symm)
    (fun a ha => congrArg (Neg.neg (α := End (powerF k α Q s lam n)))
      ((powerAdjunction_conjugateEquiv_crossE k α Q s lam n (n - 2 - a) (by omega)).trans
        (congrArg (crossF k α Q s lam n) (show n - 2 - (n - 2 - a) = a by omega))).symm)

/-- The endomorphism `b'_2 = X_1 T_1` of `E_s E_s 1_λ` in `A₁` is the crossing followed by a dot
on the left strand, whereas `b_2 = T_1 X_1`, the idempotent of `E_s^(2)`
(`KacMoody.B.divIdem`), is the dot followed by the crossing. -/
theorem powerIdem_two (s : I) (lam : X) :
    powerIdem k α Q s lam 2 = crossE k α Q s lam 2 0 ≫ dotE k α Q s lam 2 0 :=
  powerIdemDiagram_two s lam

/-- The endomorphism `b'_n` of `E_s^n 1_λ` in `A₁` is the element
`X_1^{n-1} X_2^{n-2} ⋯ X_{n-1} T_{w[1,n]}` of the source: the product, in the ring of
2-endomorphisms of `E_s^n 1_λ`, of the staircase of the dots, the strand number `r` carrying
`n - 1 - r` dots, and of the crossings along the longest permutation. -/
theorem nilStair_mul_nilLong_eq_powerIdem (s : I) (lam : X) (n : ℕ) :
    KLRAlgebra.nilStair (A := End (powerE k α Q s lam n)) (dotE k α Q s lam n) n *
        KLRAlgebra.nilLong (A := End (powerE k α Q s lam n)) (crossE k α Q s lam n) n =
      powerIdem k α Q s lam n :=
  (powerIdemDiagram_eq_nilStair_mul_nilLong s lam n).symm

/-- When `Q_ss = 0`, a crossing of two neighbouring strands of `E_s^n 1_λ` followed by the
endomorphism `b'_n` is zero, as `T_{w[1,n]} T_r = 0` in the nil affine Hecke algebra. -/
theorem crossE_comp_powerIdem (s : I) (hQ : Q s s = 0) (lam : X) (n r : ℕ) (hr : r + 1 < n) :
    crossE k α Q s lam n r ≫ powerIdem k α Q s lam n = 0 :=
  blockCross_comp_powerIdemDiagram Q (fun _ _ _ => subset_rfl) s hQ lam n r hr

/-- In `A₁` itself, the idempotent of `F_s^(n)` followed by a crossing of two neighbouring
strands of `F_s^n` is zero, for every `n`: the order is the reverse of the one on `E_s^n`,
where it is a crossing followed by `b'_n` that is zero, since taking mates reverses
composition. -/
theorem dividedPowers_snd_p_comp_crossF (s : I) (hQ : Q s s = 0) (lam : X) (n r : ℕ)
    (hr : r + 1 < n) :
    (A1.dividedPowers k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam n).2.p ≫
        crossF k α Q s lam n r =
      (0 : powerF k α Q s lam n ⟶ powerF k α Q s lam n) :=
  conjugateEquiv_powerIdemDiagram_comp_blockCross Q (fun _ _ _ => subset_rfl) s hQ lam n r hr

/-- `F_s^(2)` in the smallest case with a crossing: the idempotent on `F_s F_s`, the mate of
`b'_2`, is a dot on the right strand followed by the crossing of the two downward strands: the
word `T_1 X_1` of the source read in the induced dots and crossings of `F_s F_s`. -/
theorem dividedPowers_two_snd_p (s : I) (hQ : Q s s = 0) (lam : X) :
    (A1.dividedPowers k α Q Φ s hQ lam 2).2.p =
      Φ.map₂ (dotF k α Q s lam 2 1 ≫ crossF k α Q s lam 2 0) :=
  congrArg Φ.map₂ (conjugateEquiv_powerIdemDiagram_two Q (fun _ _ _ => subset_rfl) s lam)

/-- In `A₁` itself, the crossing of the two strands of `F_s F_s` followed by the idempotent of
`F_s^(2)` is that crossing, whereas the idempotent followed by the crossing is zero. -/
theorem crossF_comp_dividedPowers_two_snd_p (s : I) (hQ : Q s s = 0) (lam : X) :
    crossF k α Q s lam 2 0 ≫
        (A1.dividedPowers k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam 2).2.p =
      crossF k α Q s lam 2 0 :=
  (congrArg (crossF k α Q s lam 2 0 ≫ ·)
    (dividedPowers_two_snd_p k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam)).trans
      (blockCross_comp_blockDot_comp_blockCross Q (fun _ _ _ => subset_rfl) s hQ lam)

/-- In `A₁` itself, the case of the identity pseudofunctor, `F_s^(n)` is the word of `n` letters
`F_s` with the mate of `b'_n` under the composite adjunction. -/
theorem dividedPowers_id_snd (s : I) (hQ : Q s s = 0) (lam : X) (n : ℕ) :
    (A1.dividedPowers k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam n).2.X =
        powerF k α Q s lam n ∧
      ((A1.dividedPowers k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam n).2.X).1 =
        List.replicate n (-1, s) ∧
      (A1.dividedPowers k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam n).2.p =
        conjugateEquiv (A1.powerAdjunction k α Q s lam n) (A1.powerAdjunction k α Q s lam n)
          (powerIdem k α Q s lam n) :=
  ⟨rfl, Fb_val .., rfl⟩

/-- A pseudofunctor `Ψ` out of the ambient 2-category carries `F_s^(n)` to `F_s^(n)`: the
divided power for the composite of `Φ` and `Ψ` is the image under `Ψ` of the divided power for
`Φ`. -/
theorem dividedPowers_comp_snd {𝒜' : Type u₂} [Bicategory.{w₂, v₂} 𝒜'] (Ψ : Pseudofunctor 𝒜 𝒜')
    (s : I) (hQ : Q s s = 0) (lam : X) (n : ℕ) :
    (A1.dividedPowers k α Q (Φ.comp Ψ) s hQ lam n).2.X =
        Ψ.map (A1.dividedPowers k α Q Φ s hQ lam n).2.X ∧
      (A1.dividedPowers k α Q (Φ.comp Ψ) s hQ lam n).2.p =
        Ψ.map₂ (A1.dividedPowers k α Q Φ s hQ lam n).2.p :=
  ⟨rfl, rfl⟩

/-- In the 2-Kac–Moody algebra `A`, reached from `A₁` by the functor that inverts 2-morphisms,
`F_s^(n)` is carried by the word of `n` letters `F_s`, and `F_s^(1)` is the 1-morphism `F_s`
with its identity. -/
theorem dividedPowers_toA_snd (h : I → X →+ ℤ) (s : I) (hQ : Q s s = 0) (lam : X) (n : ℕ) :
    ((A1.dividedPowers k α Q (A1.toA k α Q h).toPseudofunctor s hQ lam n).2.X).1 =
        List.replicate n (-1, s) ∧
      (A1.dividedPowers k α Q (A1.toA k α Q h).toPseudofunctor s hQ lam 1).2.X =
        A.F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) ∧
      (A1.dividedPowers k α Q (A1.toA k α Q h).toPseudofunctor s hQ lam 1).2.p = 𝟙 _ :=
  ⟨show (powerF k α Q s lam n).1 = _ from Fb_val .., rfl, dividedPowers_one_snd_p k α Q _ s hQ lam⟩

/-- In `A₁` itself, `F_s^(2)` is a proper summand of `F_s F_s` that is not zero, as soon as the
identity of `F_s F_s` is not zero: its idempotent is neither zero nor the identity. -/
theorem dividedPowers_two_snd_p_ne (s : I) (hQ : Q s s = 0) (lam : X)
    (h : 𝟙 (powerF k α Q s lam 2) ≠ 0) :
    (A1.dividedPowers k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam 2).2.p ≠ 0 ∧
      (A1.dividedPowers k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam 2).2.p ≠ 𝟙 _ := by
  have e := dividedPowers_two_snd_p k α Q (Pseudofunctor.id (A1 k α Q)) s hQ lam
  have h1 := blockDot_comp_blockCross_ne Q (fun _ _ _ => subset_rfl) s hQ lam h
  exact ⟨fun h0 => h1.1 (e.symm.trans h0), fun h0 => h1.2 (e.symm.trans h0)⟩

end General

section Rational

variable {I : Type u} {X : Type v} [AddCommGroup X] (α : I → X)
  {𝒜 : Type u₁} [Bicategory.{w₁, v₁} 𝒜]

/-- Over `ℚ`, the first divided power `E_s^(n)` is not a zero object, for any `n` and any
matrix `Q`. -/
theorem dividedPowers_fst_not_isZero (Q : I → I → MvPolynomial (Fin 2) ℚ)
    (Φ : Pseudofunctor (A1 ℚ α Q) 𝒜) (s : I) (hQ : Q s s = 0) (lam : X) (n : ℕ) :
    ¬ Limits.IsZero (A1.dividedPowers ℚ α Q Φ s hQ lam n).1 :=
  B.not_isZero_dividedPowerE Q s n

/-- For one colour over `ℚ`, the idempotent of `E^(2)` is not the identity of `E E`: the
divided power is a proper summand. -/
theorem dividedPowers_two_fst_p_ne_id (α : Unit → X)
    (Φ : Pseudofunctor (A1 ℚ α fun _ _ => 0) 𝒜) (lam : X) :
    (A1.dividedPowers ℚ α (fun _ _ => 0) Φ () rfl lam 2).1.p ≠ 𝟙 _ :=
  halfDivCell_two_ne_id _

/-- In `A₁` for `sl₂` over the rational numbers (one index, weights `ℤ`, `α = 2`, `Q = 0`), the
identity of `F 1_1` is not zero: else the identity of its left adjoint `E 1_{-1}` would be. -/
theorem A1_id_powerF_one_ne_zero :
    𝟙 (powerF ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1) 1) ≠ 0 := fun h =>
  A1_id_ne_zero (id_Eb_eq_zero_of_id_Fb_eq_zero (fun _ _ : Unit => (0 : MvPolynomial (Fin 2) ℚ))
    (fun _ _ _ => subset_rfl) () (-1) 1 h)

/-- In `A₁` for `sl₂` over the rational numbers, neither the unit nor the counit of the dual
pair `(E 1_{-1}, F 1_1)` is zero. -/
theorem powerAdjunction_one_unit_ne_zero :
    (A1.powerAdjunction ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1) 1).unit ≠ 0 ∧
      (A1.powerAdjunction ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1) 1).counit ≠ 0 :=
  ⟨fun h => A1_id_ne_zero (id_Eb_eq_zero_of_unit_eq_zero
      (fun _ _ : Unit => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ _ => subset_rfl) () (-1) 1 h),
    fun h => A1_id_ne_zero (id_Eb_eq_zero_of_counit_eq_zero
      (fun _ _ : Unit => (0 : MvPolynomial (Fin 2) ℚ)) (fun _ _ _ => subset_rfl) () (-1) 1 h)⟩

/-- In `A₁` for `sl₂` over the rational numbers, `F^(1) 1_1` is not a zero object of the
idempotent completion. -/
theorem dividedPowers_one_snd_not_isZero :
    ¬ Limits.IsZero (A1.dividedPowers ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
      (Pseudofunctor.id (A1 ℚ (fun _ : Unit => (2 : ℤ)) fun _ _ => 0)) () rfl (-1) 1).2 := by
  intro h
  have h1 := Idempotents.Karoubi.hom_ext_iff.1 (h.eq_of_src (𝟙 _) 0)
  exact A1_id_powerF_one_ne_zero ((dividedPowers_one_snd_p ℚ (fun _ : Unit => (2 : ℤ))
    (fun _ _ => 0) (Pseudofunctor.id _) () rfl (-1)).symm.trans h1)

/-- In Rouquier's 2-category `A` of `sl₂` over the rational numbers, the identity of a
1-morphism whose word passes only through the weights `-1` and `1` is not zero: a linear form
on the 2-morphisms, multiplicative for vertical composition, sends it to `1`. -/
theorem A_id_ne_zero_of_supported
    {a b : A ℚ RankOne.root RankOne.coroot (fun _ _ => 0)} (f : a ⟶ b)
    (hf : PresentedBicategory.Supported (act RankOne.root) RankOne.support a.as f.1) :
    𝟙 f ≠ 0 := by
  intro h
  have h4 := PresentedBicategory.character_id (RankOne.charHom_A (fun _ _ => 0) (0 : ℚ)) hf
  have h5 := congrArg (RankOne.characterA (fun _ _ => 0) (0 : ℚ) f f) h
  rw [map_zero] at h5
  exact one_ne_zero (h4.symm.trans h5)

/-- In the 2-Kac–Moody algebra `A` of `sl₂` over the rational numbers, `F^(1) 1_1` is not a zero
object of the idempotent completion. -/
theorem dividedPowers_toA_one_snd_not_isZero :
    ¬ Limits.IsZero (A1.dividedPowers ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
      (A1.toA ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
        (fun _ => AddMonoidHom.id ℤ)).toPseudofunctor () rfl (-1) 1).2 := by
  intro h
  have h1 := Idempotents.Karoubi.hom_ext_iff.1 (h.eq_of_src (𝟙 _) 0)
  have h2 : 𝟙 ((A1.dividedPowers ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
      (A1.toA ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
        (fun _ => AddMonoidHom.id ℤ)).toPseudofunctor () rfl (-1) 1).2.X) = 0 :=
    (dividedPowers_one_snd_p ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
      (A1.toA ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
        (fun _ => AddMonoidHom.id ℤ)).toPseudofunctor () rfl (-1)).symm.trans h1
  have hw := (dividedPowers_toA_snd ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
    (fun _ => AddMonoidHom.id ℤ) () rfl (-1) 1).1
  have hs : PresentedBicategory.Supported (act RankOne.root) RankOne.support (1 : ℤ)
      [((-1 : ℤˣ), ())] := ⟨Or.inl rfl, Or.inr rfl⟩
  exact A_id_ne_zero_of_supported _ (by rw [hw]; exact hs) h2

end Rational

end Sanity

end KacMoody
