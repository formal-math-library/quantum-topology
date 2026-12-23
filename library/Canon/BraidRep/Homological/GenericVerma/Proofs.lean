import Canon.BraidRep.Homological.GenericVerma.Statements
import Canon.Braid.Homological.HalfTwist.Proofs
import Canon.Lemmas.BraidRep.GenericVerma.HighestRep
import Canon.Lemmas.BraidRep.GenericVerma.Submodules

/-!
# The Lawrence–Krammer–Bigelow representation on highest weight vectors: the proof

The theorem of Jackson and Kerler, proved through one Krammer vector among the highest weight
vectors and the universal property of the homological representation.
-/

open QuantumGroup
open scoped TensorProduct

namespace BraidRep.Homological

/-- **The LKB representation on highest weight vectors of weight two below the top**
(Jackson–Kerler): the theorem `lkb_equiv_highestWeight`, with `Q ↦ s⁻²`, `T ↦ -q²` and `μ = 1`.

Route: the published proof (Jackson–Kerler, Section 6) rests on its freeness theorem for the highest
weight spaces (the map `Φ` and the basis `w_{i,j}`), on the values of the R-matrix on `v_i ⊗ v_j`,
`i + j = 2`, from its formula for the R-matrix, and on Bigelow's formulas for the action on the
forks `F_{i,j}`, which it compares with the action on the basis `w_{i,j}` term by term. R-matrix
values: `QuantumGroup.GenericVerma.braiding_single`, and on the vectors `F^j v_0`, in which the
lemmas compute, `QuantumGroup.GenericVerma.braiding_vermaBasis`; that it gives an action of the
braid group which commutes with `U`: `QuantumGroup.GenericVerma.exists_braidGroup`, from
`YangBaxter.yangBaxter_genericVerma` and the commutation with the generators
`YangBaxter.genericVerma_commute_raise`, `YangBaxter.genericVerma_commute_lower`. Freeness theorem:
`QuantumGroup.GenericVerma.nonempty_basis_lower`, over every commutative ring, which gives the
dimension over the field (`QuantumGroup.GenericVerma.finrank_highest_two`). Departures: (1) it is
proved without the map `Φ`, as a vector that `E` kills is determined by its coordinates at the
`v_0 ⊗ v_β`, which can be prescribed, and the extension of scalars of `W_{n,2}` is all of the kernel
of `E` for the same reason (`QuantumGroup.GenericVerma.highestBaseChange_eq`); (2) no basis of `W_n`
is written and no matrices are compared: one highest weight vector on the first two factors
satisfies the relations of a Krammer vector with parameters `s⁻²` and `-q²`
(`LawrenceKrammer.WeightTwoFrame.krammerVector_highest`,
`QuantumGroup.GenericVerma.exists_krammerVector_baseChange`), and a representation of dimension
`n (n - 1) / 2` with such a vector is the homological representation
(`LawrenceKrammer.KrammerVector.exists_equiv_coverHomology`); (3) Bigelow's formulas enter through
the lemmas that prove `Braid.coverHomologyRep_halfTwist_proved`, whose convention for `σ_i` needs no
inversion of the generators, so the involution of the source does not occur. The parameters are
algebraically independent by `LawrenceKrammer.laurentEval_quantum_injective` and
`LawrenceKrammer.algebraicIndependent_of_laurentEval`. -/
theorem lkb_equiv_highestWeight_proved (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [CharZero K]
    (q s : Kˣ) (hind : AlgebraicIndependent ℚ ![(q : K), (s : K)])
    (_hgen : IntermediateField.adjoin ℚ ({(q : K), (s : K)} : Set K) = ⊤) :
    Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (Braid.coverHomology (Braid.standardPunctures n) 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (Braid.coverHomology (Braid.standardPunctures n) 2) = (n.choose 2 : Cardinal) ∧
      (∀ x : ℕ →₀ K, ∃ u : Uq K q (RootDatum.rootLattice CartanDatum.slTwo),
        GenericVerma.rep q s u (Finsupp.single 0 1) = x) ∧
      (∃ c : ℕ → Kˣ, c 0 = 1 ∧ ∀ j : ℕ,
        GenericVerma.rep q s (Uq.K K q _ (Finsupp.single 0 1)) ((c j : K) • Finsupp.single j 1) =
            ((s * q ^ (-2 * (j : ℤ)) : Kˣ) : K) • (c j : K) • Finsupp.single j 1 ∧
          GenericVerma.rep q s (Uq.F K q _ 0) ((c j : K) • Finsupp.single j 1) =
            (c (j + 1) : K) • Finsupp.single (j + 1) 1 ∧
          GenericVerma.rep q s (Uq.E K q _ 0) ((c j : K) • Finsupp.single j 1) =
            (QuantumGroup.qInt q j * ((s : K) * ((q ^ (1 - (j : ℤ)) : Kˣ) : K) -
                ((s⁻¹ : Kˣ) : K) * ((q ^ ((j : ℤ) - 1) : Kˣ) : K)) /
              ((q : K) - ((q⁻¹ : Kˣ) : K))) • (c (j - 1) : K) • Finsupp.single (j - 1) 1) ∧
      GenericVerma.braiding q s (Finsupp.single 0 1 ⊗ₜ[K] Finsupp.single 0 1) =
        Finsupp.single 0 1 ⊗ₜ[K] Finsupp.single 0 1 ∧
      (∃ ρ : Braid.BraidGroup n →* (Module.End K (⨂[K]^n (ℕ →₀ K)))ˣ,
        (∀ i : Fin (n - 1), (ρ (Braid.BraidGroup.σ i)).val =
          TensorPower.adjacentOperator K (ℕ →₀ K) n i (GenericVerma.braiding q s)) ∧
        ∀ (b : Braid.BraidGroup n) (u : Uq K q (RootDatum.rootLattice CartanDatum.slTwo)),
          Commute (ρ b).val (GenericVerma.powRep q s n u)) ∧
      (∀ x : ⨂[K]^n (ℕ →₀ K), x ∈ GenericVerma.level K n 2 ↔
        GenericVerma.weightOperator q s n x =
          ((s : K) ^ n * ((q⁻¹ : Kˣ) : K) ^ 4) • x) ∧
      (∀ x : ⨂[K]^n (ℕ →₀ K), x ∈ GenericVerma.highestBaseChange q s n 2 ↔
        x ∈ GenericVerma.level K n 2 ∧ GenericVerma.powRep q s n (Uq.E K q _ 0) x = 0) ∧
      Module.finrank K (GenericVerma.highestBaseChange q s n 2) = n.choose 2 ∧
      ∃ ρW : Braid.BraidGroup n →* (Module.End K (GenericVerma.highestBaseChange q s n 2))ˣ,
        (∀ (i : Fin (n - 1)) (w : GenericVerma.highestBaseChange q s n 2),
          ((ρW (Braid.BraidGroup.σ i)).val w : ⨂[K]^n (ℕ →₀ K)) =
            TensorPower.adjacentOperator K (ℕ →₀ K) n i (GenericVerma.braiding q s) w) ∧
        ∃ φ : FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) →+* AlgebraicClosure K,
          ∃ (ε δ : ℤˣ) (a b c d : ℤ),
            φ (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) _
                (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (1, 0)))) =
              algebraMap K (AlgebraicClosure K) ((ε : ℤ) * ((q ^ a * s ^ b : Kˣ) : K)) ∧
            φ (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) _
                (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (0, 1)))) =
              algebraMap K (AlgebraicClosure K) ((δ : ℤ) * ((q ^ c * s ^ d : Kˣ) : K)) ∧
            AlgebraicIndependent ℚ
              ![((ε : ℤ) : K) * ((q ^ a * s ^ b : Kˣ) : K),
                ((δ : ℤ) : K) * ((q ^ c * s ^ d : Kˣ) : K)] ∧
            letI : Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (AlgebraicClosure K) :=
              (φ.comp (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) _)).toAlgebra
            ∃ μ : (AlgebraicClosure K)ˣ,
              ∃ f : AlgebraicClosure K ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
                  Braid.coverHomology (Braid.standardPunctures n) 2 ≃ₗ[AlgebraicClosure K]
                  AlgebraicClosure K ⊗[K] GenericVerma.highestBaseChange q s n 2,
                ∀ i : Fin (n - 1),
                  f.toLinearMap ∘ₗ LinearMap.baseChange (AlgebraicClosure K)
                      (Braid.coverHomologyRep (Braid.standardPunctures n) 2
                        (QuotientGroup.mk (Braid.halfTwist n i))).val =
                    ((μ : AlgebraicClosure K) • LinearMap.baseChange (AlgebraicClosure K)
                      (ρW (Braid.BraidGroup.σ i)).val) ∘ₗ f.toLinearMap := by
  let _ : AddCommGroup (⨂[K]^n (ℕ →₀ K)) := Module.addCommMonoidToAddCommGroup K
  have hℤ : Function.Injective
      (MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)]) := by
    have h := hind.restrictScalars (R := ℤ) (Rat.intCast_injective)
    exact h
  have hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := fun m hm h => by
    have h' : MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)]
        (MvPolynomial.X 0 ^ m) =
          MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)] 1 := by
      simp [← Units.val_pow_eq_pow_val, h]
    have h'' := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) (hℤ h')
    simp [zero_pow hm] at h''
  have h2 : LawrenceKrammer.raiseTwoCoeff q s ≠ (0 : K) := by
    have hne : ((q : K) ^ 2 + 1) * ((s : K) ^ 2 - (q : K) ^ 2) ≠ 0 := fun h => by
      have h' : MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)]
          ((MvPolynomial.X 0 ^ 2 + 1) * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2)) =
            MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)] 0 := by
        simpa using h
      have h'' := congrArg (MvPolynomial.eval ![(0 : ℤ), 1]) (hℤ h')
      simp at h''
    intro h
    refine hne ?_
    have hqq : (q : K) * ((q⁻¹ : Kˣ) : K) = 1 := q.mul_inv
    have hss : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := s.mul_inv
    rw [LawrenceKrammer.raiseTwoCoeff] at h
    grobner
  have hs : ∀ j : ℕ, GenericVerma.lowerCoeff q s j ≠ 0 := fun j hj => by
    have e := congrArg (fun u : Kˣ => (u : K)) ((GenericVerma.lowerCoeff_eq_zero_iff hq j).1 hj)
    have h' : MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)]
        (MvPolynomial.X 1 ^ 2) =
          MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)]
            (MvPolynomial.X 0 ^ (2 * j)) := by
      simpa using e
    have h'' := congrArg (MvPolynomial.eval ![(1 : ℤ), 0]) (hℤ h')
    simp at h''
  have hfin := GenericVerma.finrank_highest_two (q := q) (s := s) n
  have hWfin : FiniteDimensional K (GenericVerma.highestBaseChange q s n 2) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.choose_pos hn)
  obtain ⟨ρW, hρW⟩ := GenericVerma.exists_highestRep hq hs hWfin
  obtain ⟨hfree, hrank, -⟩ := Braid.coverHomologyRep_halfTwist_proved n (by omega)
  refine ⟨hfree, hrank, fun x => ?_, ?_, ?_, ?_, fun x => ?_, fun x => ?_, hfin, ρW, hρW, ?_⟩
  · induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, by simp⟩
    | single j c =>
      refine ⟨(c * (∏ i ∈ Finset.range j, GenericVerma.lowerCoeff q s i)⁻¹) •
        Uq.F K q _ 0 ^ j, ?_⟩
      rw [map_smul, map_pow, LinearMap.smul_apply, GenericVerma.rep_F_pow_single, smul_smul]
      simp only [zero_add]
      rw [mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hs i), mul_one,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  · refine ⟨fun j => Units.mk0 (∏ i ∈ Finset.range j, GenericVerma.lowerCoeff q s i)
      (Finset.prod_ne_zero_iff.2 fun i _ => hs i), Units.ext (by simp), fun j => ?_⟩
    simp only [Units.val_mk0, ← GenericVerma.vermaBasis_apply hs]
    refine ⟨?_, GenericVerma.rep_F_vermaBasis hs j, ?_⟩
    · rw [GenericVerma.rep_K_vermaBasis]
      congr 1
      simp [zpow_neg, zpow_mul, pow_mul, zpow_ofNat, mul_comm]
    · rw [GenericVerma.rep_E_vermaBasis]
      congr 1
      rcases j with _ | j
      · simp [GenericVerma.raiseCoeff_zero]
      · rw [GenericVerma.raiseCoeff_succ, GenericVerma.lowerCoeff, Nat.cast_succ]
        congr 4 <;> ring_nf
  · simp [GenericVerma.braiding_single hq]
  · obtain ⟨ρ, hρ, hc⟩ := GenericVerma.exists_braidGroup hq hs n
    exact ⟨ρ, hρ, hc⟩
  · exact GenericVerma.mem_level_iff_K hq
  · rw [GenericVerma.highestBaseChange_eq]
    rfl
  -- the parameters
  have hinjK : Function.Injective (LawrenceKrammer.laurentEval (s⁻¹ ^ 2) (-q ^ 2)) :=
    LawrenceKrammer.laurentEval_quantum_injective q s hℤ
  have hinj : Function.Injective ((algebraMap K (AlgebraicClosure K)).comp
      (LawrenceKrammer.laurentEval (s⁻¹ ^ 2) (-q ^ 2))) :=
    (algebraMap K (AlgebraicClosure K)).injective.comp hinjK
  refine ⟨IsFractionRing.lift hinj, 1, -1, 0, -2, 2, 0, ?_, ?_, ?_, ?_⟩
  · simp [IsFractionRing.lift_algebraMap, LawrenceKrammer.laurentEval_fst, zpow_neg, zpow_ofNat]
  · simp [IsFractionRing.lift_algebraMap, LawrenceKrammer.laurentEval_snd, zpow_ofNat]
  · refine LawrenceKrammer.algebraicIndependent_of_laurentEval
      (a := s⁻¹ ^ 2) (b := -q ^ 2) ?_ ?_ hinjK <;> simp [zpow_neg, zpow_ofNat]
  let : Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (AlgebraicClosure K) :=
    ((IsFractionRing.lift hinj).comp (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))))).toAlgebra
  have halg : algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (AlgebraicClosure K) =
      (algebraMap K (AlgebraicClosure K)).comp
        (LawrenceKrammer.laurentEval (s⁻¹ ^ 2) (-q ^ 2)) :=
    RingHom.ext fun x => by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  obtain ⟨y, hy, hK⟩ :=
    GenericVerma.exists_krammerVector_baseChange hq hs h2 hn ρW hρW (AlgebraicClosure K)
  obtain ⟨f, -, hf⟩ := Braid.exists_braidGroup_hom_surjective n
  let ρF : Braid.BraidGroup n →*
      (Module.End (AlgebraicClosure K)
        (AlgebraicClosure K ⊗[K] GenericVerma.highestBaseChange q s n 2))ˣ :=
    (Units.map (Module.End.baseChangeHom K (AlgebraicClosure K)
      (GenericVerma.highestBaseChange q s n 2)).toMonoidHom).comp ρW
  obtain ⟨Φ, hΦ⟩ := LawrenceKrammer.KrammerVector.exists_equiv_coverHomology
    (by rw [halg]; exact hinj) f hf ρF
    (S := fun i => Units.map (Module.End.baseChangeHom K (AlgebraicClosure K)
      (GenericVerma.highestBaseChange q s n 2)).toMonoidHom (ρW (Braid.BraidGroup.σNat n i)))
    (fun i => by simp [ρF]) hy
    (by
      rw [halg]
      simpa [MonoidAlgebra.of_apply, LawrenceKrammer.laurentEval_fst,
        LawrenceKrammer.laurentEval_snd] using hK)
    (by rw [Module.finrank_baseChange, hfin, LawrenceKrammer.card_pair, Nat.choose_two_right])
  refine ⟨1, Φ, fun i => LinearMap.ext fun x => ?_⟩
  have h := hΦ (Braid.BraidGroup.σ i) x
  rw [hf] at h
  rw [Units.val_one, one_smul]
  exact h

end BraidRep.Homological
