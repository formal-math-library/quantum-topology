import Canon.Lemmas.Braid.DiscMotion.TripleTwist
import Canon.Lemmas.Braid.Homological.Rel.ArcExpansion
import Canon.Lemmas.Braid.Homological.Rel.RigidVectors
import Canon.Lemmas.LawrenceKrammer.KrammerVector

/-!
# The Krammer vector of the homological representation

For the disc with its `n ≥ 2` standard punctures, the class `Braid.LKCover.triVec F n 0` of the
triangle cell of the first edge, in the homology of the Lawrence–Krammer cover over a field of
fractions `F` of the group ring of the covering group, is a Krammer vector for the action of the
half twists: the half twists act on the vectors that it generates by the matrices of the
Lawrence–Krammer representation (`Braid.LKCover.exists_krammerVector_standard`).

The proof collects the action of the braids on the classes of the cells: the half twist about
the first edge multiplies the class by `-t q²`, the half twists about the edges from the third
one on fix it, the half twist about the second edge maps it to the sum of the classes of the
three cells of the first two edges (`Braid.LKCover.halfTwist_smul_triVec_succ`), and the half
turn of the first three punctures permutes these three classes up to monomials.  The criterion
`LawrenceKrammer.KrammerVector.of_halfTurn` does the rest.
-/

open TensorProduct

namespace Braid

namespace LKCover

variable (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {n : ℕ}

/-- **The half twist about the next edge on the class of a triangle cell**: the braid of the
half twist `σ_{a+1}` maps the class of the triangle cell of the edge from `p_a` to `p_{a+1}` to
the sum of this class, of the class of the square cell of the edges from `p_a` and from
`p_{a+1}`, and of the class of the triangle cell of the edge from `p_{a+1}` to `p_{a+2}`. -/
theorem halfTwist_smul_triVec_succ (a : ℕ) (ha : a + 2 < n) :
    coverHomologyRepBaseChange (standardPunctures n) 2 F
        (QuotientGroup.mk (halfTwist n ⟨a + 1, by omega⟩)) • triVec F n ⟨a, by omega⟩ =
      triVec F n ⟨a, by omega⟩ +
          sqVec F n (a := ⟨a, by omega⟩) (b := ⟨a + 1, by omega⟩)
            (Fin.mk_lt_mk.2 (Nat.lt_succ_self a)) +
        triVec F n ⟨a + 1, by omega⟩ := by
  have hn : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have hs : 0 < cellScale F n / 20 := div_pos (cellScale_pos F n) (by norm_num)
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, hη₀, hB⟩ :=
    exists_scale_mapsTo_lift F (halfTwist n ⟨a + 1, by omega⟩)
      (η₀ := min (1 / (8 * ((n : ℝ) + 1))) ((cellScale F n / 20) ^ 2 / (2 / ((n : ℝ) + 1))))
      (lt_min (by positivity) (div_pos (pow_pos hs 2) hn))
  have hd : 16 * η ≤ 2 / ((n : ℝ) + 1) := by
    have h1 : η < 1 / (8 * ((n : ℝ) + 1)) := hη₀.trans_le (min_le_left _ _)
    have h2 : 16 * (1 / (8 * ((n : ℝ) + 1))) = 2 / ((n : ℝ) + 1) := by
      field_simp
      ring
    linarith
  have hsq : 20 * √(2 / ((n : ℝ) + 1) * η) < cellScale F n := by
    have h1 : η < (cellScale F n / 20) ^ 2 / (2 / ((n : ℝ) + 1)) :=
      hη₀.trans_le (min_le_right _ _)
    have h2 : 2 / ((n : ℝ) + 1) * η < (cellScale F n / 20) ^ 2 := by
      rwa [lt_div_iff₀' hn] at h1
    have h3 : √(2 / ((n : ℝ) + 1) * η) < cellScale F n / 20 := (Real.sqrt_lt' hs).2 h2
    linarith
  have key := fracClass_relMap_lift
    (bijective_baseChange_fromCover_of_le_cellScale F hδ hle)
    (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl)
    (halfTwist n ⟨a + 1, by omega⟩) hB (triCell n ⟨a, by omega⟩ δ hη hη')
  rw [relMap_lift_halfTwist_triCell_succ ha hη hη' hd hsq hηδ hB, map_add, map_add,
    fracClass_triCell F _ le_rfl hη hη' (hηδ.trans_le hle),
    fracClass_sqCell F _ le_rfl hη hη' (hηδ.trans_le hle),
    fracClass_triCell F _ le_rfl hη hη' (hηδ.trans_le hle),
    fracClass_triCell F _ hle hη hη' hηδ] at key
  exact key.symm

/-- **The Krammer vector of the homological representation.**  Let `n ≥ 2`, let `f` be a
homomorphism from the braid group on `n` strands to the braid group of the disc with its `n`
standard punctures that sends the Artin generators to the classes of the half twists, and let
`F` be a field of fractions of the group ring of the covering group, with `q` and `t` the images
of the group elements `(1, 0)` and `(0, 1)`.  The homology of degree two of the cover, with
coefficients extended to `F`, has a non-zero vector that is a Krammer vector for the
automorphisms given by the images of the Artin generators: the class of the triangle cell of the
first edge. -/
theorem exists_krammerVector_standard (hn : 2 ≤ n)
    (f : BraidGroup n →* DiscBraidGroup (standardPunctures n))
    (hσ : ∀ i, f (BraidGroup.σ i) = QuotientGroup.mk (halfTwist n i)) :
    ∃ y : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2,
      y ≠ 0 ∧ LawrenceKrammer.KrammerVector
        (A := Module.End F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
          coverHomology (standardPunctures n) 2))
        (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
        (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
        (fun i => coverHomologyRepBaseChange (standardPunctures n) 2 F
          (f (BraidGroup.σNat n i))) y n := by
  refine ⟨triVec F n ⟨0, by omega⟩, triVec_ne_zero F _, ?_⟩
  have hunit : ∀ γ : Multiplicative (ℤ × ℤ),
      algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) γ) ≠ 0 := fun γ =>
    (((Group.isUnit γ).map (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)))).map
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)).ne_zero
  have hreg : IsSMulRegular (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      coverHomology (standardPunctures n) 2)
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 2) :=
    (IsUnit.mk0 _ (mul_ne_zero (hunit _) (pow_ne_zero 2 (hunit _)))).isSMulRegular _
  have hfix : ∀ i, 2 ≤ i → i + 1 < n →
      coverHomologyRepBaseChange (standardPunctures n) 2 F (f (BraidGroup.σNat n i)) •
        triVec F n ⟨0, by omega⟩ = triVec F n ⟨0, by omega⟩ := fun i hi hin => by
    rw [coverHomologyRepBaseChange_σNat f hσ (show i < n - 1 by omega)]
    exact halfTwist_smul_triVec_of_far F _ _ (Or.inl (show 0 + 1 < i by omega))
  have h1 : 1 < n →
      coverHomologyRepBaseChange (standardPunctures n) 2 F (f (BraidGroup.σNat n 0)) •
          triVec F n ⟨0, by omega⟩ =
        (-(algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
          algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 2)) •
          triVec F n ⟨0, by omega⟩ := fun _ => by
    rw [coverHomologyRepBaseChange_σNat f hσ (show 0 < n - 1 by omega)]
    exact halfTwist_smul_triVec_self F _
  rcases Nat.lt_or_ge 2 n with h | h
  · have hΔ : coverHomologyRepBaseChange (standardPunctures n) 2 F (f (BraidGroup.σNat n 0)) *
          coverHomologyRepBaseChange (standardPunctures n) 2 F (f (BraidGroup.σNat n 1)) *
          coverHomologyRepBaseChange (standardPunctures n) 2 F (f (BraidGroup.σNat n 0)) =
        coverHomologyRepBaseChange (standardPunctures n) 2 F
          (QuotientGroup.mk (tripleHalfTwist n 0 (by omega))) := by
      rw [coverHomologyRepBaseChange_σNat f hσ (show 0 < n - 1 by omega),
        coverHomologyRepBaseChange_σNat f hσ (show 1 < n - 1 by omega), ← map_mul, ← map_mul]
      exact congrArg _ (mk_halfTwist_mul_mul_eq_mk_tripleHalfTwist n ⟨0, by omega⟩
        ⟨1, by omega⟩ rfl (by omega))
    refine LawrenceKrammer.KrammerVector.of_halfTurn
      (c₀₁ := sqVec F n (a := ⟨0, by omega⟩) (b := ⟨0 + 1, by omega⟩)
        (Fin.mk_lt_mk.2 (Nat.lt_succ_self 0)))
      (c₁₁ := triVec F n ⟨0 + 1, by omega⟩)
      (rel_coverHomologyRepBaseChange f) h1 hfix (fun _ => ?_)
      (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) hreg
    · rw [coverHomologyRepBaseChange_σNat f hσ (show 1 < n - 1 by omega)]
      exact halfTwist_smul_triVec_succ F 0 (by omega)
    · rw [hΔ]
      exact tripleHalfTwist_smul_triVec_left F 0 (by omega)
    · rw [hΔ]
      exact tripleHalfTwist_smul_sqVec F 0 (by omega) _
    · rw [hΔ]
      exact tripleHalfTwist_smul_triVec_right F 0 (by omega)
  · exact LawrenceKrammer.KrammerVector.of_halfTurn (c₀₁ := 0) (c₁₁ := 0)
      (rel_coverHomologyRepBaseChange f) h1 hfix (fun h' => absurd h' (by omega))
      (fun h' => absurd h' (by omega)) (fun h' => absurd h' (by omega))
      (fun h' => absurd h' (by omega)) hreg

end LKCover

end Braid
