import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Connection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ExtVanishing
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection

/-!
# The dual of a connection is a connection

Over a differential frame a filtered module whose graded module is supported in the zero section
is finitely generated over the functions.  The dual in degree `n` of a module finitely generated
over the functions is supported there for the transposed frame, since the symbols of its free
resolution are exact off the zero section; so it is finitely generated over the functions too.

## Main results

* `DifferentialFrame.Filtration.IsGood.finite_of_X_mem_radical`
* `DifferentialFrame.finite_dualExt_of_finite`
-/

noncomputable section

open MvPolynomial FilteredAlgebra CategoryTheory Abelian

universe w v u

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}

/-- A module with a good filtration supported in the zero section is finitely generated over the
functions. -/
theorem Filtration.IsGood.finite_of_X_mem_radical {M : Type*} [AddCommGroup M] [Module D M]
    [Module R M] {G : Φ.Filtration M} (hG : G.IsGood)
    (hsmul : ∀ (r : R) (m : M), r • m = Φ.coeff r • m)
    (hX : ∀ i, X i ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical) :
    Module.Finite R M := by
  obtain ⟨T, hT⟩ := hG.exists_generators
  choose e he using hX
  let E := Finset.univ.sup e
  let N := T.sup Sigma.fst + n * E + 1
  have hstep : ∀ j, N ≤ j → G.level (j + 1) ≤ G.level j := fun j hj => by
    rw [hT j, AddSubgroup.closure_le]
    rintro _ ⟨t, ht, htj, _, ⟨s, hs, rfl⟩, rfl⟩
    refine polyLT_induction (P := fun s => Φ.nf s • (t.2 : M) ∈ G.level j)
      (by rw [map_zero, zero_smul]; exact zero_mem _)
      (fun p q hp hq => by rw [map_add, add_smul]; exact add_mem hp hq) (fun α c hα => ?_) hs
    have hmem := G.smul_mem_succ
      (Φ.nf_mem_orderLT (monomial_mem_polyLT c (Nat.lt_succ_self α.degree))) t.2.2
    rcases Nat.lt_or_ge (α.degree + t.1) j with h | h
    · exact G.mono' h hmem
    · have hdeg : α.degree + t.1 = j := by omega
      have hsup : t.1 ≤ T.sup Sigma.fst := Finset.le_sup ht
      obtain ⟨i, hi⟩ : ∃ i, E ≤ α i := by
        by_contra! hlt
        have : α.degree ≤ n * E := by
          rw [Finsupp.degree_eq_sum]
          exact (Finset.sum_le_sum fun i _ => (hlt i).le).trans (by simp)
        omega
      have hann : monomial α c ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr := by
        refine Ideal.mem_of_dvd _ ?_ (he i)
        rw [X_pow_eq_monomial, monomial_dvd_monomial]
        refine ⟨Or.inr (Finsupp.single_le_iff.2 ?_), one_dvd c⟩
        exact (Finset.le_sup (Finset.mem_univ i)).trans hi
      have h0 := (G.monomial_smul_cls α c t.1 t.2).symm.trans (Module.mem_annihilator.1 hann _)
      exact hdeg ▸ (G.cls_eq_zero_iff _).1 h0
  have hall : ∀ m : M, m ∈ G.levelSubmodule hsmul N := fun m => by
    obtain ⟨j, hj⟩ := G.exhaustive m
    rw [G.mem_levelSubmodule]
    rcases le_total j N with h | h
    · exact G.mono' h hj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      clear h
      induction i with
      | zero => exact hj
      | succ i ih => exact ih (hstep (N + i) (Nat.le_add_right N i) hj)
  exact ⟨(show G.levelSubmodule hsmul N = ⊤ from eq_top_iff.2 fun m _ => hall m) ▸
    hG.levelSubmodule_fg hsmul N⟩

variable [IsNoetherianRing R]

variable (Φ) in
/-- **The dual of a connection is a connection.** The extensions of degree `n` by the operators
of a module finitely generated over the functions are finitely generated over the functions. -/
theorem finite_dualExt_of_finite [HasExt.{w} (ModuleCat.{v} D)] {M : ModuleCat.{v} D}
    [Module R M] [Module.Finite R M] (hsmul : ∀ (r : R) (m : M), r • m = Φ.coeff r • m) :
    letI : Module R (DualExt.{w} M n) := Module.compHom _ Φ.transpose.coeff
    Module.Finite R (DualExt.{w} M n) := by
  let : Module R (DualExt.{w} M n) := Module.compHom _ Φ.transpose.coeff
  obtain ⟨t, π, hπ, hker, ⟨e⟩⟩ := (Φ.trivialFiltration_isGood hsmul).exists_stage
  obtain ⟨g, hg⟩ := Φ.exists_surjective_dualHomology t
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hπ))
  obtain ⟨G, hG, hsupp⟩ := Φ.exists_isGood_dualHomology t
    (fun q => ∀ i, X i ∈ q) fun q hq hX => by
      obtain ⟨i, hi⟩ := not_forall.1 hX
      refine isExactAtPrime_of_smul_eq_zero (rk := fun k => (Φ.symbolRing.stage t k).rank)
        (Φ.symbolRing.range_symbolDifferential_succ t) hi ?_
      rw [Φ.symbolRing.annihilator_symbolDifferential_zero t, e.annihilator_eq]
      exact Φ.X_mem_annihilator_trivialFiltration i
  refine (hG.map g hg).finite_of_X_mem_radical (fun _ _ => rfl) fun i => ?_
  refine Ideal.radical_mono (G.annihilator_le_map g hg) ?_
  rw [Ideal.radical_eq_sInf]
  refine Submodule.mem_sInf.2 fun P ⟨hle, hP⟩ => ?_
  have h := Ideal.mem_comap.1 (hsupp P hP hle i)
  rw [← neg_neg (X i : MvPolynomial (Fin n) R), neg_mem_iff, ← signFlip_X]
  exact h

end DifferentialFrame
