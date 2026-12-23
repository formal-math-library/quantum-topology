import Canon.Bridge.Proofs.QuantumLie.LevelFolding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.DimensionLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistDimension

/-!
# The folded coloured numbers as Laurent polynomials in `q`

Each weight congruent to `ρ` modulo roots is either fixed by an odd element of the Weyl group or
conjugate to a unique dominant root weight plus `ρ`. So one integral Laurent polynomial in
`q = ζ ^ 2` for each point, the product of quantum dimensions and coloured number of the
representative or zero, gives the coloured numbers at every parameter and the folded values at
the roots of all levels.

## Main results

* `Canon.LusztigSpecialisation.exists_laurent_dimension_mul_of_root`
* `Canon.CartanDatum.IsFiniteType.exists_weyl_representative`
* `Canon.CartanDatum.IsFiniteType.exists_foldedLaurent`
* `Canon.CartanDatum.IsFiniteType.coe_quantumParameter_kirbyLevelRoot_sq`
-/

noncomputable section

namespace Canon

namespace LusztigSpecialisation

open lusztigForm (laurentQ)

variable {I : Type} [Fintype I] {D : CartanDatum I} {J : Type} [Fintype J] {n : ℕ}

/-- In root colours the product of the quantum dimensions and the coloured number is one Laurent
polynomial in `q = ζ ^ 2` at every parameter, roots of unity included. -/
theorem exists_laurent_dimension_mul_of_root (hD : D.IsFiniteType) {g : J → I → ℕ}
    (hg : ∀ j, (fun i => (g j i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom)
    (β : BraidGroup n) (colour : Fin n → J) :
    ∃ P : LaurentPolynomial ℤ, ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (x : k),
      s ^ D.weightDenominator = ζ →
        IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x →
          (∏ j, D.weylQuantumDimension ζ (g j)) * x =
            LaurentPolynomial.eval₂ (Int.castRingHom k) (ζ ^ 2) P := by
  classical
  by_cases hcol : ∀ p, colour (BraidGroup.toPerm β p) = colour p
  swap
  · exact ⟨0, fun {k} _ _ ζ s x _ hx => absurd hx.2.2.2.1 hcol⟩
  choose l hl using hg
  obtain ⟨Q, hQ⟩ := exists_laurentPolynomial_sq_of_root hD (fun j => ⟨l j, hl j⟩) β colour
  obtain ⟨P, hP⟩ := exists_laurent_isColouredInvariant hD g β colour hcol
  -- the polynomial in `s` is the one in `q = s ^ (2 L)`
  let u : (LaurentPolynomial ℚ)ˣ := laurentQ ^ (2 * D.weightDenominator)
  have hu : ∀ {k : Type} [Field k] [CharZero k] (s : kˣ) (f : LaurentPolynomial ℤ),
      evalLaurent s (LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℚ)) u f) =
        LaurentPolynomial.eval₂ (Int.castRingHom k) ((s ^ D.weightDenominator) ^ 2) f := by
    intro k _ _ s f
    have hpow : ∀ z : (LaurentPolynomial ℚ)ˣ, evalLaurent s (z : LaurentPolynomial ℚ) =
        (Units.map (evalLaurent s : LaurentPolynomial ℚ →* k) z : k) := fun _ => rfl
    induction f using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T m a =>
      simp only [map_mul, LaurentPolynomial.eval₂_T, eq_intCast, map_intCast]
      congr 1
      rw [hpow, map_zpow, map_pow, lusztigForm.evalLaurent_map_laurentQ, ← pow_mul,
        mul_comm D.weightDenominator]
  have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
    simpa using evalLaurent_qVar_pow_injective one_pos
  have hPQ : LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℚ)) laurentQ P =
      LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℚ)) u Q := hq <| by
    rw [evalLaurent_eval₂_laurentQ, hu]
    exact hQ _ qVar hq _ (hP _ qVar rfl)
  have hX : ∀ j, D.weightLattice.IsDominant (D.weightLattice.rootHom (l j)) := fun j i => by
    rw [hl j]
    exact Int.natCast_nonneg _
  let T : (LaurentPolynomial ℤ)ˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
  refine ⟨(∏ j, D.weightValue T D.weylVector (D.rootCharacter (LaurentPolynomial ℤ) (l j))) * Q,
    fun {k} _ _ ζ s x hs hx => ?_⟩
  have hdim : ∀ j, LaurentPolynomial.eval₂ (Int.castRingHom k) (ζ ^ 2)
      (D.weightValue T D.weylVector (D.rootCharacter (LaurentPolynomial ℤ) (l j))) =
        D.weylQuantumDimension ζ (g j) := fun j => by
    rw [hD.map_weightValue_rootCharacter _ _ _ (hX j),
      show Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom k) (ζ ^ 2) :
          LaurentPolynomial ℤ →+* k) : LaurentPolynomial ℤ →* k) T = ζ ^ 2 from
        Units.ext (by simp [T]),
      hD.weightValue_rootCharacter_eq_quantumDimension ζ (hl j)]
  rw [map_mul, map_prod, Finset.prod_congr rfl fun j _ => hdim j, hx.unique hD (hP ζ s hs),
    ← evalLaurent_eval₂_laurentQ, hPQ, hu, hs]

end LusztigSpecialisation

namespace CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I}

/-- The square of the parameter at the root of the level `ℓ` is `exp (2 π i / ℓ)`. -/
theorem IsFiniteType.coe_quantumParameter_kirbyLevelRoot_sq (h : D.IsFiniteType) (ℓ : ℕ) :
    ((D.quantumParameter (D.kirbyLevelRoot ℓ) : ℂ)) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / ℓ) := by
  rw [h.quantumParameter_kirbyLevelRoot, Units.val_pow_eq_pow_val, ← pow_mul, levelRoot,
    Units.val_mk0, ← Complex.exp_nat_mul]
  have hL : (D.weightDenominator : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  congr 1
  push_cast
  field_simp

/-- A weight congruent to `ρ` modulo roots is fixed by an odd element of the Weyl group or is
conjugate to a dominant root weight plus `ρ`. -/
theorem IsFiniteType.exists_weyl_representative (h : D.IsFiniteType) {y : I → ℤ}
    (hy : y - D.weylVector ∈ LinearMap.range D.weightLattice.rootHom) :
    (∃ w ∈ D.weightLattice.weylGroup, (LinearEquiv.det w : ℤ) = -1 ∧ w y = y) ∨
      ∃ n : I → ℕ, (fun i => (n i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom ∧
        ∃ w ∈ D.weightLattice.weylGroup, y = w ((fun i => (n i : ℤ)) + D.weylVector) := by
  obtain ⟨g, hg, hdom⟩ := h.exists_apply_dominant y
  by_cases hz : ∀ i, 0 < g y i
  · have hn : (fun i => ((g y i - 1).toNat : ℤ)) + D.weylVector = g y := funext fun i => by
      have := hz i
      simp [weylVector]
      omega
    refine Or.inr ⟨fun i => (g y i - 1).toNat, ?_, g⁻¹, inv_mem hg, ?_⟩
    · rw [eq_sub_of_add_eq hn,
        show g y - D.weylVector = y - D.weylVector - (y - g y) by abel]
      exact sub_mem hy (sub_weylGroup_apply_mem hg y)
    · rw [hn, ← LinearEquiv.mul_apply, inv_mul_cancel]
      rfl
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    have hi0 : g y i = 0 := le_antisymm (not_lt.1 hi) (hdom i)
    refine Or.inl ⟨g⁻¹ * D.weightLattice.reflection i * g,
      mul_mem (mul_mem (inv_mem hg) (Subgroup.subset_closure ⟨i, rfl⟩)) hg, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul,
        D.det_weightLattice_reflection]
      rcases Int.units_eq_one_or (LinearEquiv.det g) with e | e <;> simp [e]
    · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, RootDatum.reflection_apply,
        show D.weightLattice.coroot i (g y) = g y i from rfl, hi0, zero_smul, sub_zero,
        ← LinearEquiv.mul_apply, inv_mul_cancel]
      rfl

omit [Fintype I] in
/-- The dominant weights of a representative are unique and no element but one fixes them. -/
theorem IsFiniteType.weyl_representative_unique (h : D.IsFiniteType) {n n' : I → ℕ}
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup)
    (e : w ((fun i => (n i : ℤ)) + D.weylVector) = (fun i => (n' i : ℤ)) + D.weylVector) :
    n = n' ∧ w = 1 := by
  have hpos : ∀ (n : I → ℕ) i, 0 < ((fun i => (n i : ℤ)) + D.weylVector) i := fun n i => by
    simp [weylVector]
  obtain rfl := h.eq_one_of_apply_pos hw (hpos n) (by rw [e]; exact hpos n')
  exact ⟨funext fun i => by simpa [weylVector] using congrFun e i, rfl⟩

/-- **The folded numbers are Laurent polynomials in `q`.** One integral Laurent polynomial for
each point is invariant under the Weyl group and zero at the fixed points of odd elements, gives
the product of quantum dimensions and coloured number at every parameter, and evaluates at
`q = ζ ^ 2` to the value of every folding function at the root of every level. -/
theorem IsFiniteType.exists_foldedLaurent (h : D.IsFiniteType)
    {m : ℕ} {J : Type} [Fintype J] (β : BraidGroup m) (f : Fin m → J)
    (hf : ∀ p, f (BraidGroup.toPerm β p) = f p) :
    ∃ P : (J → I → ℤ) → LaurentPolynomial ℤ,
      (∀ g : J → I → ℕ, (∀ j, (fun i => (g j i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom) →
        ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (x : k), s ^ D.weightDenominator = ζ →
          IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β f x →
            (∏ j, D.weylQuantumDimension ζ (g j)) * x =
              LaurentPolynomial.eval₂ (Int.castRingHom k) (ζ ^ 2)
                (P fun j => (fun i => (g j i : ℤ)) + D.weylVector)) ∧
      (∀ y z : J → I → ℤ, (∀ j, ∃ w ∈ D.weightLattice.weylGroup, z j = w (y j)) → P z = P y) ∧
      (∀ (y : J → I → ℤ) (j : J) (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)), w ∈ D.weightLattice.weylGroup →
        (LinearEquiv.det w : ℤ) = -1 → w (y j) = y j → P y = 0) ∧
      ∀ (ℓ : ℕ) (G : (J → I → ℤ) → ℂ),
        (∀ (g : J → I → ℕ) (x : ℂ),
          IsColouredInvariant D (D.quantumParameter (D.kirbyLevelRoot ℓ))
            (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
            (fun j => WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) (g j)) β f x →
          (∏ j, D.weylQuantumDimension (D.quantumParameter (D.kirbyLevelRoot ℓ)) (g j)) * x =
            G fun j => (fun i => (g j i : ℤ)) + D.weylVector) →
        (∀ y z : J → I → ℤ, (∀ j, ∃ w ∈ D.weightLattice.weylGroup,
          z j - w (y j) ∈ D.trivialWeights (D.levelRoot ℓ)) → G z = G y) →
        (∀ (y : J → I → ℤ) (j : J),
          (∀ x, D.alternatingCharacter (D.levelRoot ℓ) x (y j) = 0) → G y = 0) →
        ∀ y : J → I → ℤ, (∀ j, y j - D.weylVector ∈ LinearMap.range D.weightLattice.rootHom) →
          G y = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (D.quantumParameter (D.kirbyLevelRoot ℓ) ^ 2) (P y) := by
  classical
  let R := {g : J → I → ℕ // ∀ j, (fun i => (g j i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom}
  let IsRep : (J → I → ℤ) → R → Prop := fun y g => ∀ j, ∃ w ∈ D.weightLattice.weylGroup,
    y j = w ((fun i => (g.1 j i : ℤ)) + D.weylVector)
  choose P₀ hP₀ using fun g : R => exists_laurent_dimension_mul_of_root h g.2 β f
  let P : (J → I → ℤ) → LaurentPolynomial ℤ := fun y =>
    if hy : ∃ g, IsRep y g then P₀ hy.choose else 0
  have huniq : ∀ {y} {g g' : R}, IsRep y g → IsRep y g' → g = g' := fun {y g g'} hy hy' =>
    Subtype.ext <| funext fun j => by
      obtain ⟨w, hw, e⟩ := hy j
      obtain ⟨w', hw', e'⟩ := hy' j
      refine (h.weyl_representative_unique (mul_mem (inv_mem hw') hw) ?_).1
      rw [LinearEquiv.mul_apply, ← e, e', ← LinearEquiv.mul_apply, inv_mul_cancel]
      rfl
  have hval : ∀ {y} {g : R}, IsRep y g → P y = P₀ g := fun {y g} hy => by
    show dite _ _ _ = _
    rw [dif_pos ⟨g, hy⟩, huniq (Exists.choose_spec ⟨g, hy⟩ : IsRep y _) hy]
  have hzero : ∀ (y : J → I → ℤ) (j : J) (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)),
      w ∈ D.weightLattice.weylGroup → (LinearEquiv.det w : ℤ) = -1 → w (y j) = y j → P y = 0 :=
    fun y j w hw hdet hfix => dif_neg fun ⟨g, hg⟩ => by
      obtain ⟨v, hv, e⟩ := hg j
      have key := (h.weyl_representative_unique (mul_mem (mul_mem (inv_mem hv) hw) hv)
        (n := g.1 j) (n' := g.1 j) (by
          rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← e, hfix, e,
            ← LinearEquiv.mul_apply, inv_mul_cancel]
          rfl)).2
      have hw1 : w = 1 := by
        rw [mul_assoc, inv_mul_eq_one] at key
        exact (mul_eq_right.1 key.symm)
      rw [hw1, map_one] at hdet
      simp at hdet
  refine ⟨P, fun g hg {k} _ _ ζ s x hs hx => ?_, fun y z hyz => ?_, hzero,
    fun ℓ G hGd hGi hG0 y hy => ?_⟩
  · rw [hval (y := fun j => (fun i => (g j i : ℤ)) + D.weylVector) (g := ⟨g, hg⟩)
      fun j => ⟨1, one_mem _, rfl⟩]
    exact hP₀ ⟨g, hg⟩ ζ s x hs hx
  · choose w hw e using hyz
    by_cases hy : ∃ g, IsRep y g
    · obtain ⟨g, hg⟩ := hy
      rw [hval hg, hval (g := g) fun j => ?_]
      obtain ⟨v, hv, ev⟩ := hg j
      exact ⟨w j * v, mul_mem (hw j) hv, by rw [LinearEquiv.mul_apply, ← ev, e j]⟩
    · have hz : ¬∃ g, IsRep z g := fun ⟨g, hg⟩ => hy ⟨g, fun j => by
        obtain ⟨v, hv, ev⟩ := hg j
        refine ⟨(w j)⁻¹ * v, mul_mem (inv_mem (hw j)) hv, ?_⟩
        rw [LinearEquiv.mul_apply, ← ev, e j, ← LinearEquiv.mul_apply, inv_mul_cancel]
        rfl⟩
      show dite _ _ _ = dite _ _ _
      rw [dif_neg hy, dif_neg hz]
  · by_cases hwall : ∃ j, ∃ w ∈ D.weightLattice.weylGroup,
      (LinearEquiv.det w : ℤ) = -1 ∧ w (y j) = y j
    · obtain ⟨j, w, hw, hdet, hfix⟩ := hwall
      rw [hzero y j w hw hdet hfix, map_zero, hG0 y j fun x =>
        h.alternatingCharacter_eq_zero x hw hdet (by rw [hfix, sub_self]; exact zero_mem _)]
    · choose g hg w hw e using fun j =>
        (h.exists_weyl_representative (hy j)).resolve_left fun ⟨w, hw⟩ => hwall ⟨j, w, hw⟩
      obtain ⟨x, hx⟩ := exists_isColouredInvariant_weylModule (k := ℂ) g h
        (h.rMatrixRoot_pow (D.kirbyLevelRoot ℓ)) β f hf
      rw [hval (g := ⟨g, hg⟩) fun j => ⟨w j, hw j, e j⟩,
        ← hP₀ ⟨g, hg⟩ _ _ x (h.rMatrixRoot_pow _) hx, hGd g x hx,
        hGi (fun j => (fun i => (g j i : ℤ)) + D.weylVector) y fun j =>
          ⟨w j, hw j, by rw [e j, sub_self]; exact zero_mem _⟩]

end CartanDatum

end Canon

end
