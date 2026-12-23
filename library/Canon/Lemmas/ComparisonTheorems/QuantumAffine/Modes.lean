/-
The Borel algebra of the quantum loop algebra inside the affine quantum group.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes.Injective

/-!
# The two Borel algebras of the affine quantum group

Let `C` be indecomposable of finite type and `q` not a root of unity.  The Borel algebra of the
quantum loop algebra maps to the quantum group of the affine datum, both onto its raising and onto
its lowering half.  So the modes of nonnegative degree, and those of nonpositive degree, have
preimages in the affine quantum group with the same relations.

## Main statements

* `ComparisonTheorems.QuantumAffine.exists_raisingModes`, `exists_loweringModes`: the two maps.
-/

open QuantumGroup QuantumGroup.QuantumAffine FurtherNotions
open QuantumGroup.QuantumAffine.Loop hiding affineWeight

namespace ComparisonTheorems.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable}

/-- The pairings of the affine root lattice are those of the finite weights. -/
theorem pairing_eq_form (o : Option I) (μ : Option I →₀ ℤ) :
    (RootDatum.rootLattice (C.affineExtension hC hind)).pairing o μ =
      C.form (C.finiteWeight μ) (C.toWeight (nodeRoot C o)) := by
  obtain ⟨h1, h2⟩ := CartanDatum.rootLattice_affineExtension_pairing hC hind μ
  cases o with
  | some i => exact (h1 i).trans (form_toWeight_single (C := C) (C.finiteWeight μ) i).symm
  | none =>
    rw [h2, nodeRoot, C.toWeight_neg]
    simp only [CartanDatum.form, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

variable (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ)
include hq hΨ

/-- A family with the relations of the raising generators, up to scalars, carries the Borel
algebra. -/
theorem exists_modes {Θ : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q} {s : ℤ} {d : Option I → ℂ}
    {b : Option I → Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))}
    (hb : ∀ x ∈ Words.radical q (C.affineExtension hC hind), Words.eval b x = 0)
    (hKb : ∀ (μ : I → ℤ) o, Uq.K ℂ q _ (affineWeight (s • μ)) * b o =
      ((q ^ C.form μ (C.toWeight (nodeRoot C o)) : ℂˣ) : ℂ) •
        (b o * Uq.K ℂ q _ (affineWeight (s • μ))))
    (hΘb : ∀ o, Θ (Ψ (Uq.E ℂ q _ o)) = d o • Ψ (b o))
    (hΘK : ∀ μ, Θ (kmono C q μ) = kmono C q (s • μ)) :
    ∃ β : borel C q →ₐ[ℂ] Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)),
      (∀ μ, β (kBorel C q μ) = Uq.K ℂ q _ (affineWeight (s • μ))) ∧
        (∀ i, β (Borel.e C q i) = d (some i) • b (some i)) ∧ (∀ z, Ψ (β z) = Θ z) ∧
          ∀ z, β z ∈ Algebra.adjoin ℂ (Set.range b ∪
            Set.range fun μ : I → ℤ => Uq.K ℂ q _ (affineWeight μ)) := by
  obtain ⟨e₀, f₀, hpair, c, hc⟩ := exists_isNodeZeroPair_of_path hC hind hq hΨ.path
  set d' : Option I → ℂ := fun o => o.elim (c * d none) fun i => d (some i)
  have h0 : affineWeight (0 : I → ℤ) = 0 := by
    simpa using affineWeight_add (0 : I → ℤ) 0
  obtain ⟨β, hβK, hβE⟩ := exists_borelHom hC hind hpair hq (fun o => d' o • b o)
    (fun μ => Uq.K ℂ q _ (affineWeight (s • μ))) (by rw [smul_zero, h0, Uq.K_zero])
    (fun μ ν => by rw [Uq.K_mul_K, smul_add, affineWeight_add])
    (fun μ o => by rw [mul_smul_comm, hKb, smul_mul_assoc, smul_comm]) fun x hx => by
      rw [eval_smul_family]
      exact hb _ (Words.scale_mem_radical q _ _ hx)
  have he : β e₀ = d' none • b none := hβE none
  refine ⟨β, hβK, fun i => hβE (some i), ?_, fun z => ?_⟩
  · suffices h : Ψ.comp β = Θ.comp (borel C q).val from AlgHom.congr_fun h
    refine AlgHom.adjoin_ext ?_
    rintro _ (⟨t, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l', j', hlj, rfl⟩)
    · show Ψ (β (Borel.k C q t i)) = Θ (Borel.k C q t i)
      rw [← kBorel_single, hβK, hΨ.map_K, coe_kBorel, hΘK, finiteWeight_affineWeight]
      rfl
    · show Ψ (β (nodeE C q e₀ (some i))) = Θ (toLoop C q (x C q 1 i 0))
      rw [hβE, map_smul, ← hΨ.map_E, hΘb]
      rfl
    · obtain ⟨a, ha⟩ := exists_eq_smul_of_path hC hq hpair hlj
      show Ψ (β (⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l', j', hlj, rfl⟩))⟩ : borel C q)) =
        Θ ((⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l', j', hlj, rfl⟩))⟩ : borel C q) :
          QuantumLoop C q)
      rw [ha, map_smul, map_smul, he, SetLike.val_smul, map_smul, hc, map_smul, map_smul,
        ← hΨ.map_E_none, hΘb]
      exact congrArg (a • ·) (mul_smul _ _ _)
  · set S := Algebra.adjoin ℂ (Set.range b ∪
      Set.range fun μ : I → ℤ => Uq.K ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))
        (affineWeight μ))
    have hb' : ∀ o, b o ∈ S := fun o => Algebra.subset_adjoin (.inl ⟨o, rfl⟩)
    have h : (⊤ : Subalgebra ℂ (borel C q)) ≤ S.comap β := by
      refine (Algebra.adjoin_adjoin_coe_preimage (R := ℂ)).ge.trans (Algebra.adjoin_le ?_)
      rintro ⟨_, hy⟩ (⟨t, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l', j', hlj, rfl⟩)
      · show β (Borel.k C q t i) ∈ S
        rw [← kBorel_single, hβK]
        exact Algebra.subset_adjoin (.inr ⟨_, rfl⟩)
      · show β (nodeE C q e₀ (some i)) ∈ S
        rw [hβE]
        exact S.smul_mem (hb' _) _
      · obtain ⟨a, ha⟩ := exists_eq_smul_of_path hC hq hpair hlj
        show β (⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l', j', hlj, rfl⟩))⟩ : borel C q) ∈ S
        rw [ha, map_smul, he]
        exact S.smul_mem (S.smul_mem (hb' _) _) _
    exact h (Algebra.mem_top (R := ℂ) (x := z))

/-- **The modes of nonnegative degree.**  The Borel algebra maps to the raising half of the affine
quantum group, with the inclusion as its value in the quantum loop algebra. -/
theorem exists_raisingModes :
    ∃ β : borel C q →ₐ[ℂ] Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)),
      (∀ μ, β (kBorel C q μ) = Uq.K ℂ q _ (affineWeight μ)) ∧
        (∀ i, β (Borel.e C q i) = Uq.E ℂ q _ (some i)) ∧ (∀ z, Ψ (β z) = z) ∧
          ∀ z, β z ∈ partialAlgebra q hC hind Set.univ ∅ := by
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_modes (Θ := AlgHom.id ℂ _) (s := 1) (d := 1)
    (b := Uq.E ℂ q _) hq hΨ (fun x hx => (eval_eq_zero_of_mem_radical hq hx).1)
    (fun μ o => by rw [Uq.K_mul_E, pairing_eq_form, one_smul, finiteWeight_affineWeight])
    (fun o => (one_smul ℂ _).symm) fun μ => by rw [one_smul]; rfl
  refine ⟨β, fun μ => by rw [h1, one_smul], fun i => by rw [h2, Pi.one_apply, one_smul], h3, ?_⟩
  simpa [partialAlgebra] using h4

/-- **The modes of nonpositive degree.**  The Borel algebra maps to the lowering half of the affine
quantum group, with the exchange of the two halves as its value in the quantum loop algebra. -/
theorem exists_loweringModes :
    ∃ β : borel C q →ₐ[ℂ] Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)),
      (∀ μ, β (kBorel C q μ) = Uq.K ℂ q _ (affineWeight (-μ))) ∧
        (∀ i, β (Borel.e C q i) = Uq.F ℂ q _ (some i)) ∧ (∀ z, Ψ (β z) = Loop.flip C q z) ∧
          ∀ z, β z ∈ partialAlgebra q hC hind ∅ Set.univ := by
  obtain ⟨d, hd, hde⟩ := exists_flip_F hq hΨ
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_modes (Θ := Loop.flip C q) (s := -1)
    (d := fun o => o.elim (d none)⁻¹ 1) (b := Uq.F ℂ q _) hq hΨ
    (fun x hx => (eval_eq_zero_of_mem_radical hq hx).2)
    (fun μ o => by
      rw [Uq.K_mul_F, pairing_eq_form, finiteWeight_affineWeight, neg_smul, one_smul]
      simp only [CartanDatum.form, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg])
    (fun o => by
      cases o with
      | none =>
        have h := congrArg (Loop.flip C q) (hde none)
        rw [Loop.flip_flip, map_smul] at h
        rw [h]
        exact (inv_smul_smul₀ (hd none) _).symm
      | some i =>
        rw [hΨ.map_E, hΨ.map_F]
        exact (flip_xgen 1 i 0).trans (by rw [neg_zero]; exact (one_smul _ _).symm))
    fun μ => by rw [neg_smul, one_smul]; exact flip_kmono μ
  refine ⟨β, fun μ => by rw [h1, neg_smul, one_smul], fun i => by rw [h2]; exact one_smul _ _, h3,
    ?_⟩
  simpa [partialAlgebra] using h4

end ComparisonTheorems.QuantumAffine
