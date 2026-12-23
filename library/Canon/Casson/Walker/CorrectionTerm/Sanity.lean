/-
Tests of Walker's correction term.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Casson.Walker.CorrectionTerm.Witnesses.Moving
import Canon.Lemmas.Walker.Frames.Stabilisation
import Canon.Lemmas.Walker.Frames.Symmetry
import Canon.Lemmas.Walker.LensSpace.CorrectionTerm
import Canon.Lemmas.Walker.LensSpace.OddLensSpace
import Canon.Lemmas.Walker.LensSpace.Unique
import Canon.Lemmas.Walker.Turning.Handlebody

/-!
# Tests of Walker's correction term

The free group `F` with the basis `c 0`, `c 1` is the group of a torus minus a disc, and
`Torus.solidTorus c n` is the set of its representations that extend to a solid torus, in which
`c k` is homotopic to the power `n k` of the core.
-/

namespace ComparisonTheorems.Walker.CorrectionTermSanity

open Matrix Set Torus
open scoped ComplexConjugate Real

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F)

/-! ### Characters and normal vectors -/

/-- The character with the logarithm `1/4` at a generator has the value `i` there. -/
theorem character_quarter : (character (logarithm c (1 / 4) 0) (c 0) : ℂ) = Complex.I := by
  rw [LensSpace.character_apply, logarithm_zero, Circle.coe_exp,
    show 2 * π * (1 / 4) = π / 2 by ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- The two generators of the torus meet once, with the sign `1` in their order. -/
theorem intersectionForm_generators :
    intersectionForm (fun _ : Fin 1 => c 0) (fun _ => c 1) (logarithm c 1 0) (logarithm c 0 1) = 1 ∧
      intersectionForm (fun _ : Fin 1 => c 0) (fun _ => c 1) (logarithm c 0 1) (logarithm c 1 0) =
        -1 := by
  simp only [intersectionForm, Fin.sum_univ_one, logarithm_zero, logarithm_one]
  norm_num

/-- The normal vectors of a solid torus are the crossed homomorphisms that vanish at the boundary of
a disc. -/
theorem normalVectors_solidTorus {χ : F →* Circle} {n : ℤ} (h : χ (c 1 * c 0 ^ (-n)) = 1) :
    normalVectors (solidTorus c ![1, n]) χ = {z | IsCrossed χ z ∧ z (c 1 * c 0 ^ (-n)) = 0} :=
  Torus.normalVectors_solidTorus c (n := ![1, n]) (i := 0) (j := 1) rfl (by decide)
    ((comp_mem_solidTorus_iff c (n := ![1, n]) (i := 0) (j := 1) rfl (by decide)).2 h)

/-- The velocities of the conjugates of an abelian representation are crossed homomorphisms. -/
theorem isCrossed_coboundary (χ : F →* Circle) : IsCrossed χ fun γ => (χ γ : ℂ) ^ 2 - 1 := by
  intro γ δ
  simp only [map_mul, Circle.coe_mul]
  ring

/-- The two solid tori of the lens space `L(3, 2)` meet cleanly at every common character. -/
theorem meetCleanly_lens {χ : F →* Circle} (h₁ : abelianRep χ ∈ solidTorus c ![-2, 1])
    (h₂ : abelianRep χ ∈ solidTorus c ![1, -2]) :
    MeetCleanly (solidTorus c ![-2, 1]) (solidTorus c ![1, -2]) χ :=
  LensSpace.meetCleanly h₁ h₂

/-- In `S² × S¹` the two solid tori are the same, and they do not meet cleanly at the trivial
character. -/
theorem not_meetCleanly_same :
    ¬ MeetCleanly (solidTorus c ![1, 0]) (solidTorus c ![1, 0]) 1 := by
  have h1 : abelianRep (1 : F →* Circle) ∈ solidTorus c ![1, 0] :=
    ⟨1, fun k => by simp [abelianRep]⟩
  rw [MeetCleanly, Torus.normalVectors_solidTorus c (i := 0) (j := 1) rfl (by decide) h1,
    inter_self]
  intro h
  have hmem : crossed c 1 1 0 ∈ {z | IsCrossed 1 z ∧ z (c 1 * c 0 ^ (-![(1 : ℤ), 0] 1)) = 0} := by
    refine ⟨crossed_mul c 1 1 0, ?_⟩
    show crossed c 1 1 0 (c 1 * c 0 ^ (0 : ℤ)) = 0
    rw [zpow_zero, mul_one, crossed_one]
  rw [h] at hmem
  obtain ⟨x, hx⟩ := hmem
  have := congrFun hx (c 0)
  rw [crossed_zero] at this
  simp at this

/-! ### The hermitian form and the frames -/

/-- At the trivial character the hermitian form takes the values `2` and `-2`. -/
theorem hermitianForm_signs :
    hermitianForm (fun _ : Fin 1 => c 0) (fun _ => c 1) 1 (crossed c 1 1 Complex.I)
        (crossed c 1 1 Complex.I) = 2 ∧
      hermitianForm (fun _ : Fin 1 => c 0) (fun _ => c 1) 1 (crossed c 1 1 (-Complex.I))
        (crossed c 1 1 (-Complex.I)) = -2 := by
  rw [Torus.hermitianForm_eq c (crossed_mul c _ _ _) (crossed_mul c _ _ _),
    Torus.hermitianForm_eq c (crossed_mul c _ _ _) (crossed_mul c _ _ _)]
  simp only [crossed_zero, crossed_one, MonoidHom.one_apply, Circle.coe_one, map_one, map_neg,
    Complex.conj_I]
  constructor
  · linear_combination (-2) * Complex.I_sq
  · linear_combination 2 * Complex.I_sq

/-- The hermitian form pairs the directions of conjugation with the value at the boundary of the
surface. -/
theorem hermitianForm_coboundary {χ : F →* Circle} {z : F → ℂ} (hz : IsCrossed χ z) :
    hermitianForm (fun _ : Fin 1 => c 0) (fun _ => c 1) χ (fun γ => (χ γ : ℂ) ^ 2 - 1) z =
      -Complex.I * conj (z (c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹)) := by
  have h0 : (χ (c 0) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h1 : (χ (c 1) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [Torus.hermitianForm_eq c (isCrossed_coboundary χ) hz]
  simp only [hz _ _, isCrossed_inv hz, map_mul, map_inv, map_add, map_neg, map_inv₀, map_pow,
    circle_conj, Circle.coe_mul, Circle.coe_inv, inv_inv]
  field_simp
  ring

/-- A unitary frame at the trivial character. -/
theorem isUnitaryFrame_one : IsUnitaryFrame (fun _ : Fin 1 => c 0) (fun _ => c 1) 1
    (Sum.elim (fun _ => crossed c 1 (1 / √2) (Complex.I / √2))
      fun _ => crossed c 1 (1 / √2) (-Complex.I / √2)) := by
  have h2 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2' : (√2 : ℂ) ≠ 0 := fun h => by simp [h] at h2
  constructor
  · rintro (k | k) <;> exact crossed_mul c _ _ _
  · ext (k | k) (l | l) <;> obtain rfl := Subsingleton.elim k l
    all_goals
      simp only [of_apply, Sum.elim_inl, Sum.elim_inr,
        Torus.hermitianForm_eq c (crossed_mul c _ _ _) (crossed_mul c _ _ _), crossed_zero,
        crossed_one, MonoidHom.one_apply, Circle.coe_one,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        one_apply_eq, Matrix.zero_apply, Matrix.neg_apply, map_div₀, map_neg, map_one,
        Complex.conj_I, Complex.conj_ofReal]
      field_simp
    · linear_combination (-4) * Complex.I_sq - 2 * h2
    · ring
    · ring
    · linear_combination 4 * Complex.I_sq + 2 * h2

/-- In this frame, the Lagrangian line of the solid torus in which the two generators are homotopic
is the graph of `i`. -/
theorem isGraph_diagonal : ∃ U : unitaryGroup (Fin 1) ℂ, U.1 0 0 = Complex.I ∧
    IsGraph (Sum.elim (fun _ => crossed c 1 (1 / √2) (Complex.I / √2))
      fun _ => crossed c 1 (1 / √2) (-Complex.I / √2)) U
        (normalVectors (solidTorus c ![1, 1]) 1) := by
  have hI : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h2 : (√2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h1 : abelianRep (1 : F →* Circle) ∈ solidTorus c ![1, 1] :=
    ⟨1, fun k => by simp [abelianRep]⟩
  refine ⟨unitaryOne (Circle.exp (π / 2)), by simp [unitaryOne, hI], ?_⟩
  rw [Torus.normalVectors_solidTorus c (i := 0) (j := 1) rfl (by decide) h1]
  have hval : ∀ x y : ℂ, crossed c 1 x y (c 1 * c 0 ^ (-![(1 : ℤ), 1] 1)) = y - x := by
    intro x y
    show crossed c 1 x y (c 1 * c 0 ^ (-1 : ℤ)) = y - x
    rw [_root_.zpow_neg_one, crossed_mul, isCrossed_inv (crossed_mul c 1 x y), crossed_zero,
      crossed_one]
    simp
    ring
  refine isGraph_of_apply_eq_zero c ?_ ?_ ⟨crossed c 1 0 1, crossed_mul c _ _ _, ?_⟩ ?_
  · rintro (k | k) <;> exact crossed_mul c _ _ _
  · simp only [Sum.elim_inl, Sum.elim_inr, crossed_zero, crossed_one]
    intro h
    field_simp at h
    exact Complex.I_ne_zero (by linear_combination (-1 / 2) * h)
  · rw [hval]
    norm_num
  · rw [Sum.elim_inl, Sum.elim_inr, hval, hval, hI]
    field_simp
    linear_combination (-1) * Complex.I_sq

/-! ### Values -/

/-- The relative first Chern number for a character of order three of the lens space `L(3, 2)`. -/
theorem isChernNumber_lens : IsChernNumber (fun _ : Fin 1 => c 0) (fun _ => c 1)
    (fun _ => solidTorus c ![-2, 1]) (solidTorus c ![1, -2]) (logarithm c (2 / 3) (-1 / 3))
      (logarithm c (-1 / 3) (2 / 3)) (-3) :=
  LensSpace.isChernNumber c

/-- The correction term for a character of order three of the lens space `L(3, 2)` is `-1/6`. -/
theorem isCorrectionTerm_lens : IsCorrectionTerm c (fun _ => solidTorus c ![-2, 1])
    (solidTorus c ![1, -2]) (character (logarithm c (2 / 3) (-1 / 3))) (-1 / 6) :=
  LensSpace.isCorrectionTerm c

/-- The correction term for the `j`-th character of the lens space `L(p, p - 1)` of odd order
`p = 2 m + 1`, and no other number is one. -/
theorem isCorrectionTerm_lens_odd {m j : ℕ} (hj : 0 < j) (hjm : j ≤ m) {r : ℝ} :
    IsCorrectionTerm c (fun _ => solidTorus c ![-(m + 1), m]) (solidTorus c ![m, -(m + 1)])
      (character (logarithm c ((m + 1) * (j / (2 * m + 1))) (-m * (j / (2 * m + 1))))) r ↔
        r = (1 - 4 * j + 8 * j ^ 2 / (2 * m + 1)) / 2 := by
  have h := OddLensSpace.isCorrectionTerm c hjm
  rw [if_neg hj.ne'] at h
  refine ⟨fun h' => isCorrectionTerm_unique c ⟨-1, -1, ?_⟩ ⟨-1, -1, ?_⟩ h' h, fun h' => h' ▸ h⟩ <;>
    simp

/-- The correction term for the trivial character of the lens space `L(3, 2)` is `0`. -/
theorem isCorrectionTerm_lens_one :
    IsCorrectionTerm c (fun _ => solidTorus c ![-2, 1]) (solidTorus c ![1, -2]) 1 0 :=
  LensSpace.isCorrectionTerm_one c

/-- A character of order two has no correction term in the lens space `L(3, 2)`, since it does not
extend to the first solid torus. -/
theorem not_isCorrectionTerm_lens (r : ℝ) : ¬ IsCorrectionTerm c (fun _ => solidTorus c ![-2, 1])
    (solidTorus c ![1, -2]) (character (logarithm c (1 / 2) 0)) r := by
  rintro ⟨v₁, v₂, N, h₁, h₁', -⟩
  have h := h₁ 1
  rw [one_smul, h₁', LensSpace.mem_first_iff, map_mul, map_zpow, LensSpace.character_apply,
    LensSpace.character_apply, logarithm_zero, logarithm_one, mul_zero, Circle.exp_zero,
    _root_.one_zpow, mul_one, show 2 * π * (1 / 2) = π by ring] at h
  have h' := congrArg Subtype.val h
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- If the line of the first solid torus makes `k` half turns against that of the second one, the
correction term of the trivial character is `k`. -/
theorem isCorrectionTerm_turn (k : ℤ) (r : ℝ) : IsCorrectionTerm c
    (fun s => Moving.plane c (Real.cos (π / 2 + k * π * s)) (Real.sin (π / 2 + k * π * s)))
    (Moving.plane c (Real.cos 0) (Real.sin 0)) 1 r ↔ r = k :=
  Moving.isCorrectionTerm_turn_iff c

section Symmetry

variable {g : ℕ} {c : FreeGroupBasis (Fin (2 * g)) F} {χ : F →* Circle} {r : ℝ}
  {Q₁ Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}

/-- The correction terms of a character and of its inverse agree, as their abelian representations
are conjugate. -/
theorem isCorrectionTerm_inv {Q : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    (h₁ : ∀ s, ∀ k, ∀ ρ ∈ Q s, SU2Rep.conj k ρ ∈ Q s) (h₂ : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂)
    (h : IsCorrectionTerm c Q Q₂ χ r) : IsCorrectionTerm c Q Q₂ χ⁻¹ r :=
  h.inv h₁ h₂

/-- The correction term changes sign when the two handlebodies are exchanged. -/
theorem isCorrectionTerm_exchange (h₁ : ∀ k, ∀ ρ ∈ Q₁, SU2Rep.conj k ρ ∈ Q₁)
    (h₂ : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂) (h : IsCorrectionTerm c (fun _ => Q₁) Q₂ χ r) :
    IsCorrectionTerm c (fun _ => Q₂) Q₁ χ (-r) :=
  h.exchange h₁ h₂

/-- The correction term changes sign when the surface gets the opposite orientation. -/
theorem isCorrectionTerm_rev (h : IsCorrectionTerm c (fun _ => Q₁) Q₂ χ r) :
    IsCorrectionTerm (c.reindex Fin.revPerm) (fun _ => Q₁) Q₂ χ (-r) :=
  h.rev

end Symmetry

/-! ### Every genus -/

section Genus

open Function Casson.IsCassonOrientation

variable {g : ℕ} {χ : F →* Circle}

/-- The hermitian form pairs the directions of conjugation with the value at the boundary of the
surface, the product of all commutators. -/
theorem hermitianForm_coboundary_genus {a b : Fin g → F} {z : F → ℂ} (hz : IsCrossed χ z) :
    hermitianForm a b χ (fun γ => (χ γ : ℂ) ^ 2 - 1) z =
      -Complex.I * conj (z (SU2Rep.commutatorProd a b g)) := by
  have hC : ∀ i ≤ g, (χ (SU2Rep.commutatorProd a b i) : ℂ) ^ 2 = 1 :=
    squareCharacter_commutatorProd (χ := χ)
  have h1 : ∀ γ, (χ γ : ℂ) ^ 2 * conj ((χ γ : ℂ) ^ 2) = 1 := squareCharacter_mul_conj
  have h0 : ∀ γ, (χ γ : ℂ) ≠ 0 := fun γ => Circle.coe_ne_zero _
  rw [hermitianForm_eq (isCrossed_coboundary χ) hz, hC g le_rfl, sub_self, zero_mul, zero_div,
    sub_zero, crossed_commutatorProd hz, cupForm, map_sum, neg_mul, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := h1 (a i)
  have hb := h1 (b i)
  have ha0 := h0 (a i)
  have hb0 := h0 (b i)
  simp only [cup, squareCharacter_apply, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv, mul_pow,
    hC i i.2.le, map_add, map_sub, map_one, inv_pow, map_inv₀, one_mul] at *
  field_simp
  linear_combination conj (z (b i)) * ha - conj (z (a i)) * hb

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {c : FreeGroupBasis (Fin (2 * g)) F}
  {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- At every common character of two handlebodies there is exactly one correction term, also when
the representations of the first one are moved. -/
theorem existsUnique_isCorrectionTerm (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1) (hj₁ : Surjective j₁)
    (hj₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (hχ : abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id) :
    ∃! r, IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ
      r :=
  existsUnique_of_exists_of_unique (exists_isCorrectionTerm hΦ c hp hR hj₁ hj₂ x₁ x₂ hχ)
    fun _ _ => IsCorrectionTerm.unique hΦ hp hR hj₁ hj₂ x₁ x₂

/-- It is `0` where the square of the character is trivial, that is, where the representation is
central. -/
theorem isCorrectionTerm_central (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1) (hj₁ : Surjective j₁)
    (hj₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (hχ : χ ^ 2 = 1) {r : ℝ} (h : IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s))
      (movedRestrictions p j₂ id) χ r) : r = 0 :=
  h.eq_zero_of_sq_eq_one hΦ hp hR hj₁ hj₂ x₁ x₂ hχ

/-- Where the square closes up to a torus of characters, its Chern number is `-8 v₁ · v₂`: this is
the integral of the 2-form in the correction term. -/
theorem isChernNumber_torus (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1) (hj₁ : Surjective j₁)
    (hj₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {v₁ v₂ : Additive F →+ ℝ} (h₁ : character v₁ = 1) (h₂ : character v₂ = 1)
    (hv₁ : ∀ s : ℝ, abelianRep (character (s • v₁)) ∈ movedRestrictions p j₁ (Φ 0))
    (hv₂ : ∀ t : ℝ, abelianRep (character (t • v₂)) ∈ movedRestrictions p j₂ id) {N : ℤ}
    (hN : IsChernNumber (evenTerms c) (oddTerms c) (fun s => movedRestrictions p j₁ (Φ s))
      (movedRestrictions p j₂ id) v₁ v₂ N) :
    (N : ℝ) = -8 * intersectionForm (evenTerms c) (oddTerms c) v₁ v₂ := by
  have h := isCorrectionTerm_central hΦ hp hR hj₁ hj₂ x₁ x₂ (one_pow 2)
    ⟨v₁, v₂, N, hv₁, h₁, hv₂, h₂, hN, rfl⟩
  linear_combination 2 * h

/-- The correction term does not change when the splitting is stabilised by a new handle of the
surface, whose first generator bounds a disc in the second handlebody and whose second one bounds a
disc in the first handlebody. -/
theorem isCorrectionTerm_stabilise {F' : Type*} [Group F']
    {c' : FreeGroupBasis (Fin (2 * (g + 1))) F'} {j : F →* F'}
    (ha : ∀ i, j (evenTerms c i) = evenTerms c' i.castSucc)
    (hb : ∀ i, j (oddTerms c i) = oddTerms c' i.castSucc) {χ : F' →* Circle}
    (hχa : χ (evenTerms c' (Fin.last g)) = 1) (hχb : χ (oddTerms c' (Fin.last g)) = 1)
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {r : ℝ}
    (h : IsCorrectionTerm c Q₁ Q₂ (χ.comp j) r) :
    IsCorrectionTerm c' (fun s => {ρ | ρ.comp j ∈ Q₁ s ∧ ρ (oddTerms c' (Fin.last g)) = 1})
      {ρ | ρ.comp j ∈ Q₂ ∧ ρ (evenTerms c' (Fin.last g)) = 1} χ r :=
  h.stabilise ha hb hχa hχb

end Genus

end ComparisonTheorems.Walker.CorrectionTermSanity
