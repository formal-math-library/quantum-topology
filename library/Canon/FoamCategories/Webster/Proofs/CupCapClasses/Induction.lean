import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseClass
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.GramFunctional
import Canon.FoamCategories.Webster.Proofs.RankTor

/-!
# The values of cups and caps in the first place

Each triple above a cap in the first place comes from the empty one on a row of two ends by
adding red and black strands on the right, so the values there follow from those at a row of two
ends.

## Main results

* `FloerLinks.Webster.isCupValue_and_isCapValue`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Black strands with no red strand have no diagrams. -/
theorem idem_eq_zero_of_no_red {ls : Fin 0 → I → ℕ} {ν : Multiset I} (hν : ν ≠ 0)
    (t : StendhalTriple ls ν) : TensorProductAlgebra.idem Q ls t = 0 :=
  TensorProductAlgebra.idem_eq_zero_of_isViolated Q ls
    ⟨⟨0, Multiset.card_pos.2 hν⟩, fun m => m.elim0⟩

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Where the idempotent of a triple vanishes, so do the parts of modules at it. -/
theorem pieceSeries_eq_zero_of_idem_eq_zero {n : ℕ} {ls : Fin n → I → ℕ} {ν : Multiset I}
    {t : StendhalTriple ls ν} (ht : TensorProductAlgebra.idem Q ls t = 0)
    (M : Mod C Q D ls ν) : pieceSeries t M = 0 := by
  refine qSeries_ext fun i => ?_
  rw [coeff_pieceSeries]
  refine Eq.trans (Nat.cast_eq_zero.2 ?_) (map_zero (coeffHom i)).symm
  show Module.finrank k (pieceSubspace C Q D ls t i M) = 0
  rw [show pieceSubspace C Q D ls t i M = ⊥ from (Submodule.eq_bot_iff _).2 fun x hx => ?_,
    finrank_bot]
  have h := hx.2
  rw [ht, zero_smul] at h
  exact h.symm

omit [Fintype I] [DecidableEq I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- Where the idempotent of a triple vanishes, so does its graded dimension with any triple. -/
theorem gram_eq_zero_of_idem_eq_zero {n : ℕ} {ls : Fin n → I → ℕ} {ν : Multiset I}
    {t : StendhalTriple ls ν} (ht : TensorProductAlgebra.idem Q ls t = 0)
    (s : StendhalTriple ls ν) : gram C Q D ls t s = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  rw [show (grading C Q D ls ν j).map (cutMap Q ls t s) = ⊥ from
    (Submodule.eq_bot_iff _).2 fun y hy => ?_, finrank_bot, Nat.cast_zero]
  · exact HahnSeries.single_eq_zero
  obtain ⟨z, -, rfl⟩ := Submodule.mem_map.1 hy
  simp [cutMap, ht]

omit [NeZero D] in
/-- **Black strands with no red strand above a cap** make the values zero. -/
theorem isCupValue_and_isCapValue_of_no_red (r : Fin 2 → (I → ℕ) × Bool) (j : Fin 1)
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) {ν : Multiset I} (hν : ν ≠ 0)
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
      (capBimodule C Q D w (labels C w r) j ν).carrier)]
    (t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν) :
    IsCupValue Q D col r j h ν t ∧ IsCapValue Q D col r j h ν t := by
  have ht := idem_eq_zero_of_no_red (Q := Q) hν t
  have hval : ∀ s, capValue Q D r j ν t s = 0 := fun s =>
    pieceSeries_eq_zero_of_idem_eq_zero ht _
  have hvec : projectiveVector col (r ∘ gapSkip j) t = 0 := if_neg fun h0 => hν <|
    Multiset.card_eq_zero.1 ((dif_neg (Nat.lt_irrefl 0)).symm.trans h0)
  refine ⟨⟨fun _ => 0, fun s => ?_, ?_⟩, fun Φ hΦ s => ?_⟩
  · rw [hval]
    exact (Finset.sum_eq_zero fun u _ => zero_mul _).symm
  · rw [hvec, map_zero]
    refine (TensorProduct.tmul_zero _ _).trans (Finset.sum_eq_zero fun u _ => ?_).symm
    exact (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r u) (mul_zero _)).trans
      (TensorProduct.zero_tmul _ _)
  · rw [hval, hΦ.unique (Ψ := 0) ⟨fun t' => (gram_eq_zero_of_idem_eq_zero ht t').symm,
      fun _ _ _ => rfl⟩]
    rfl

/-- **The values of cups and caps in the first place.** -/
theorem isCupValue_and_isCapValue (hD : (D : ℤ) = C.index) :
    ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)), (j : ℕ) = 0 →
      ∀ (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (ν : Multiset I)
      [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
        (capBimodule C Q D w (labels C w r) j ν).carrier)]
      (t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν),
      IsCupValue Q D col r j h ν t ∧ IsCapValue Q D col r j h ν t := by
  obtain ⟨ε, hε, -⟩ := exists_isTopFunctional col fun _ _ => 0
  have hcaps : ∀ {m : ℕ} (r : Fin (m + 2) → (I → ℕ) × Bool) (j : Fin (m + 1)),
      r j.succ = ((r j.castSucc).1, !(r j.castSucc).2) → ∀ ν : Multiset I,
        HasCapModules C Q D w (labels C w r) j ν := fun r j h ν =>
    hasCapModules_of_isLongestWord C Q D w (labels C w r) j S.longest (labels_arc S.longest h) ν
  intro n
  induction n with
  | zero =>
    intro r j hj h ν _ t
    obtain rfl : j = 0 := Fin.ext hj
    rcases eq_or_ne ν 0 with rfl | hν
    · exact ⟨isCupValue_zero col r h hD (hcaps r 0 h 0) t,
        isCapValue_zero col r h hD (hcaps r 0 h 0) t⟩
    · exact isCupValue_and_isCapValue_of_no_red r 0 h hν t
  | succ m ih =>
    intro r j hj h ν
    obtain rfl : j = (0 : Fin (m + 1)).castSucc := Fin.ext hj
    induction ν using Multiset.strongInductionOn with
    | _ ν ihν =>
    intro _ t
    by_cases hlast : t.kappa (Fin.last m) = Fin.last (Multiset.card ν)
    · obtain ⟨s, rfl⟩ := StendhalTriple.exists_addRed_eq (lam := labels C w
        (r ∘ gapSkip (0 : Fin (m + 1)).castSucc)) hlast
      let x : CapPlace (labels C w (Fin.init r)) (0 : Fin (m + 1)) ν :=
        ⟨(⟨s.seq, s.kappa⟩, 0), fun a => ⟨fun ha => absurd ha (Nat.not_lt_zero _),
          fun _ => Fin.zero_le _⟩⟩
      have h' : Fin.init r (0 : Fin (m + 1)).succ =
          ((Fin.init r (0 : Fin (m + 1)).castSucc).1,
            !(Fin.init r (0 : Fin (m + 1)).castSucc).2) := h
      have := finite_capBimodule C D Q w (labels C w (Fin.init r)) 0 ν
      obtain ⟨hup, hdown⟩ := ih (Fin.init r) 0 rfl h' ν x.triple
      exact ⟨hup.addRed rfl x (hcaps _ _ h' ν) (hcaps _ _ h ν),
        IsCapValue.addRed x S.longest hε.mem (hcaps _ _ h' ν) (hcaps _ _ h ν)
          (fun r _ s => exists_isGramFunctional hD r s) (fun r => rowTop col ε r)
          (fun r v y => rowTop_rowPush (r := r) v y)
          (fun r _ s _ hΦ => hΦ.addRed hD hε) hup hdown⟩
    · have hpos : 0 < lastBlockCount (labels C w (r ∘ gapSkip (0 : Fin (m + 1)).castSucc)) t := by
        have := (t.kappa (Fin.last m)).isLt
        have hne : (t.kappa (Fin.last m) : ℕ) ≠ Multiset.card ν := fun e => hlast (Fin.ext e)
        rw [lastBlockCount]
        omega
      obtain ⟨i, hi, hword⟩ := exists_getLast?_word _ t hpos
      obtain ⟨ν₀, rfl⟩ : ∃ ν₀, ν = ν₀ + {i} :=
        ⟨ν.erase i, by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hi]⟩
      obtain ⟨u, rfl⟩ := exists_addStrand_eq _ i t hword
      let x : CapPlace (labels C w r) (0 : Fin (m + 1)).castSucc ν₀ :=
        ⟨(u, 0), fun a => ⟨fun ha => absurd ha (Nat.not_lt_zero _), fun _ => Fin.zero_le _⟩⟩
      have := finite_capBimodule C D Q w (labels C w r) (0 : Fin (m + 1)).castSucc ν₀
      obtain ⟨hup, hdown⟩ := ihν ν₀ (Multiset.lt_iff_cons_le.2 ⟨i, by
        rw [← Multiset.singleton_add, add_comm]⟩) x.triple
      exact ⟨hup.addStrand x i (hcaps _ _ h ν₀) (hcaps _ _ h _),
        IsCapValue.addStrand x i S.longest hε.mem (hcaps _ _ h ν₀) (hcaps _ _ h _)
          (fun r _ s => exists_isGramFunctional hD r s)
          (c := fun χ => algebraMap ℤ[T;T⁻¹] QSeries
            ((S.datum.qRoot ^ ((D : ℤ) * C.d i * (1 - χ i)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]))
          (fun r _ s _ hΦ => hΦ.addStrand hD i) hup hdown⟩

end FloerLinks.Webster

end
