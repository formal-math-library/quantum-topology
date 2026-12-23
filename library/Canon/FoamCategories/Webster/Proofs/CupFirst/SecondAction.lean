import Canon.FoamCategories.Webster.Proofs.CupFirst.Action
import Canon.FoamCategories.Webster.Proofs.CupFirst.GapPass

/-!
# The classes of a cup at the second place

An arrangement above a cup at the second place begins with a red strand or is zero. Put the
maximum directly behind that strand. The classes with these maxima give the whole bimodule, and
an arrangement, a dot or a crossing above moves below it by the length of the box.

## Main definitions

* `FloerLinks.Webster.CupFirst.LeadingTriple`: the arrangements that begin with a red strand.
* `FloerLinks.Webster.CupFirst.secondPlace`: the maximum behind that strand.
* `FloerLinks.Webster.CupFirst.secondClass`: the sum of the caps with these maxima.

## Main results

* `FloerLinks.Webster.CupFirst.secondClass_eq_zero_iff`: what is killed in each box is zero.
* `FloerLinks.Webster.CupFirst.secondClass_surjective`: the classes give the whole bimodule.
* `FloerLinks.Webster.CupFirst.secondClass_idem`, `secondClass_dotPos`,
  `secondClass_crossPos`: the action from above.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open FloerLinks.Webster.Stendhal (frame frameKilled)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lam : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

variable (lam j ν) in
/-- The arrangements above that begin with a red strand. -/
abbrev LeadingTriple : Type u :=
  {t : StendhalTriple (lam ∘ gapSkip j) ν // ∃ L, t.word = none :: L}

/-- The gap directly behind the first strand. -/
theorem exists_secondPlace (hj : (j : ℕ) = 1) (t : LeadingTriple lam j ν) :
    ∃ x : CapPlace lam j ν, x.triple = t.1 ∧ x.pos + j = 1 := by
  obtain ⟨L, hL⟩ := t.2
  have hlen := congrArg List.length hL
  rw [StendhalTriple.length_word, List.length_cons] at hlen
  exact exists_capPlace t.1 (by omega) (by simp [hL, hj, Canon.Stendhal.redCount])

/-- The maximum directly behind the first red strand. -/
def secondPlace (hj : (j : ℕ) = 1) (t : LeadingTriple lam j ν) : CapPlace lam j ν :=
  (exists_secondPlace hj t).choose

/-- It is over its arrangement. -/
theorem secondPlace_triple (hj : (j : ℕ) = 1) (t : LeadingTriple lam j ν) :
    (secondPlace hj t).triple = t.1 :=
  (exists_secondPlace hj t).choose_spec.1

/-- It is at the gap `1`. -/
theorem secondPlace_pos_add (hj : (j : ℕ) = 1) (t : LeadingTriple lam j ν) :
    (secondPlace hj t).pos + j = 1 :=
  (exists_secondPlace hj t).choose_spec.2

/-- A crossing away from the first strand keeps it first. -/
theorem leading_swapPos (t : LeadingTriple lam j ν) {p : ℕ} (hp : p ≠ 0) :
    ∃ L, (t.1.swapPos p).word = none :: L := by
  obtain ⟨L, hL⟩ := t.2
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  refine ⟨Canon.KLR.swapAt L q, ?_⟩
  rw [word_swapPos, hL]
  cases L <;> rfl

variable [Fintype I] [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A crossing behind the box takes its middle arrangements to those at the new arrangement. -/
theorem crossPos_mul_capIdem (hj : (j : ℕ) = 1) (t : LeadingTriple lam j ν) {p : ℕ}
    (hp : p ≠ 0) :
    crossPos Q lam (boxShiftPos 1 (Multiset.card (capContent C w lam j)) p) *
        capIdem C Q w (secondPlace hj t) =
      capIdem C Q w (secondPlace hj ⟨_, leading_swapPos t hp⟩) *
        crossPos Q lam (boxShiftPos 1 (Multiset.card (capContent C w lam j)) p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨L, hL⟩ := t.2
  simp only [capIdem, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.sum_mul _ _ _).symm)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← idem_swapPos_mul_crossPos]
  refine congrArg (fun y => TensorProductAlgebra.idem Q lam y * _) (word_injective ?_)
  rw [word_swapPos, word_insertTriple, word_insertTriple, secondPlace_triple, secondPlace_triple,
    secondPlace_pos_add, secondPlace_pos_add, word_swapPos, hL]
  have hs : s.1.word.length = Multiset.card (capContent C w lam j) + 2 :=
    StendhalTriple.length_word s.1
  have hswap : Canon.KLR.swapAt (none :: L) (q + 1) = none :: Canon.KLR.swapAt L q := by
    cases L <;> rfl
  rw [hswap, List.take_succ_cons, List.take_zero, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.drop_succ_cons, List.drop_zero,
    ← Canon.KLR.swapAt_append_right, boxShiftPos, if_neg (by omega), List.length_append,
    List.length_singleton, hs]
  congr 1
  omega

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The middle arrangements behind the first strands are apart. -/
theorem secondPlace_injective (hj : (j : ℕ) = 1) :
    Function.Injective (secondPlace (lam := lam) (ν := ν) hj) := fun t t' h =>
  Subtype.ext (by rw [← secondPlace_triple hj t, h, secondPlace_triple])

variable (C Q D w) in
/-- The sum of the caps with the maxima behind the first strands. -/
def secondClass (hj : (j : ℕ) = 1) :
    TensorProductAlgebra Q lam (ν + capContent C w lam j) →ₗ[k]
      (TensorProductAlgebra Q (lam ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lam (ν + capContent C w lam j)) ⧸
          capRelations C Q D w lam j ν where
  toFun z := Submodule.Quotient.mk
    (∑ t : LeadingTriple lam j ν, capTensor C Q w 1 (secondPlace hj t) z)
  map_add' z z' := by
    rw [← Submodule.Quotient.mk_add, ← Finset.sum_add_distrib]
    simp only [capTensor, mul_add, map_add, TensorProduct.tmul_add]
  map_smul' c z := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Finset.smul_sum]
    simp only [capTensor, mul_smul_comm, map_smul, TensorProduct.tmul_smul]

section Values

variable (hj : (j : ℕ) = 1)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement that begins with a black strand is zero. -/
theorem idem_eq_zero_of_not_leading (hQ : IsParameterPolynomials C Q)
    (t : StendhalTriple (lam ∘ gapSkip j) ν)
    (ht : ¬ ∃ L, t.word = none :: L) (hl : l ≠ 0) :
    TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t = 0 := by
  refine (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip j)
    (Multiset.toFinsupp_toMultiset ν)).injective ?_
  rw [map_zero, TensorProductAlgebra.otherEquiv_idem]
  refine Canon.TensorProductAlgebra.e_eq_zero_of_isViolated _ _ ?_
  rcases h : t.word with _ | ⟨_ | i, L⟩
  · have := congrArg List.length h
    rw [StendhalTriple.length_word, List.length_nil] at this
    omega
  · exact absurd ⟨L, h⟩ ht
  · exact ⟨i, L, h⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangement selects its cap. -/
theorem idem_tmul_mul_capTensor (t t' : LeadingTriple lam j ν)
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    (TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t.1 ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) *
          capTensor C Q w 1 (secondPlace hj t') z =
      if t' = t then capTensor C Q w 1 (secondPlace hj t') z else 0 := by
  rw [tmul_one_mul_capTensor, mul_one, capTensor, capTensor, one_mul, secondPlace_triple]
  split_ifs with h
  · rw [h, TensorProductAlgebra.idem_mul_idem]
  · rw [TensorProductAlgebra.idem_mul_idem_of_ne Q _ fun e => h (Subtype.ext e.symm),
      TensorProduct.zero_tmul]

omit [Fintype I] in
/-- **The class is zero exactly when every box kills.** -/
theorem secondClass_eq_zero_iff (hmod : HasCapModules C Q D w lam j ν)
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    secondClass C Q D w hj z = 0 ↔ ∀ t, z ∈ boxKilled C Q D w (secondPlace hj t) := by
  refine ⟨fun h t => (hmod (secondPlace hj t)).1 z |>.1 ?_, fun h => ?_⟩
  · have h' := Submodule.smul_mem (capRelations C Q D w lam j ν)
      (TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t.1 ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j)))
      ((Submodule.Quotient.mk_eq_zero _).1 h)
    rw [smul_eq_mul, Finset.mul_sum] at h'
    simpa [idem_tmul_mul_capTensor hj] using h'
  · exact (Submodule.Quotient.mk_eq_zero _).2
      (sum_mem fun t _ => capTensor_mem_capRelations (h t))

omit [Fintype I] in
/-- What depends only on the middle arrangements. -/
theorem secondClass_congr {z z' : TensorProductAlgebra Q lam (ν + capContent C w lam j)}
    (h : ∀ t, capIdem C Q w (secondPlace hj t) * z = capIdem C Q w (secondPlace hj t) * z') :
    secondClass C Q D w hj z = secondClass C Q D w hj z' :=
  congrArg Submodule.Quotient.mk (Finset.sum_congr rfl fun t _ => by
    simp only [capTensor, h t])

omit [Fintype I] in
/-- A dot above moves below the box. -/
theorem secondClass_dotPos (p : ℕ)
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    ((dotPos Q (lam ∘ gapSkip j) p : TensorProductAlgebra Q (lam ∘ gapSkip j) ν) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) • secondClass C Q D w hj z =
      secondClass C Q D w hj
        (dotPos Q lam (boxShiftPos 1 (Multiset.card (capContent C w lam j)) p) * z) := by
  have hcancel : ∀ (x : CapPlace lam j ν) v,
      capIdem C Q w x * (capIdem C Q w x * v) = capIdem C Q w x * v := fun x v => by
    rw [← mul_assoc, capIdem_mul_self]
  refine (Submodule.Quotient.eq _).2 ?_
  dsimp only
  rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun t _ => ?_
  have hd := dotPos_capTensor_mem (C := C) (Q := Q) (D := D) (w := w) (secondPlace hj t) p
  rw [tmul_one_mul_capTensor, mul_one, secondPlace_pos_add] at hd
  have h2 := capTensor_congr hd (z' := capIdem C Q w (secondPlace hj t) * z)
  rw [tmul_one_mul_capTensor, mul_one]
  convert h2 using 2
  · simp only [capTensor, ← mul_assoc, capIdem_mul_self]
  · simp only [capTensor, ← mul_assoc]
    congr 2
    simp only [capIdem_mul_dotPos, mul_assoc, hcancel]

omit [Fintype I] in
/-- A crossing above moves below the box. -/
theorem secondClass_crossPos {p : ℕ} (hp : p ≠ 0)
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    ((crossPos Q (lam ∘ gapSkip j) p : TensorProductAlgebra Q (lam ∘ gapSkip j) ν) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) • secondClass C Q D w hj z =
      secondClass C Q D w hj
        (crossPos Q lam (boxShiftPos 1 (Multiset.card (capContent C w lam j)) p) * z) := by
  have hinv : Function.Involutive
      fun t : LeadingTriple lam j ν => (⟨_, leading_swapPos t hp⟩ : LeadingTriple lam j ν) :=
    fun t => Subtype.ext (t.1.swapPos_swapPos p)
  have hcancel : ∀ (x : CapPlace lam j ν) v,
      capIdem C Q w x * (capIdem C Q w x * v) = capIdem C Q w x * v := fun x v => by
    rw [← mul_assoc, capIdem_mul_self]
  refine (Submodule.Quotient.eq _).2 ?_
  dsimp only
  rw [smul_eq_mul, Finset.mul_sum,
    ← hinv.bijective.sum_comp fun t => capTensor C Q w 1 (secondPlace hj t)
      (crossPos Q lam (boxShiftPos 1 (Multiset.card (capContent C w lam j)) p) * z),
    ← Finset.sum_sub_distrib]
  refine sum_mem fun t _ => ?_
  set y := secondPlace hj (⟨_, leading_swapPos t hp⟩ : LeadingTriple lam j ν)
  have hd := crossPos_capTensor_mem (C := C) (Q := Q) (D := D) (w := w) (x := secondPlace hj t)
    (y := y) (p := p) (by rw [secondPlace_triple, secondPlace_triple])
    (by have := secondPlace_pos_add hj t
        have := secondPlace_pos_add hj (⟨_, leading_swapPos t hp⟩ : LeadingTriple lam j ν)
        show (secondPlace hj _).pos = _
        omega)
    (by rw [secondPlace_pos_add]; omega)
  rw [tmul_one_mul_capTensor, mul_one, secondPlace_pos_add] at hd
  have h2 := capTensor_congr hd (z' := capIdem C Q w (secondPlace hj t) * z)
  rw [tmul_one_mul_capTensor, mul_one]
  convert h2 using 2
  · simp only [capTensor, ← mul_assoc, capIdem_mul_self]
  · simp only [capTensor]
    congr 2
    rw [crossPos_mul_capIdem hj t hp, mul_assoc (capIdem C Q w y), hcancel,
      ← mul_assoc (crossPos Q lam _), crossPos_mul_capIdem hj t hp, mul_assoc (capIdem C Q w y),
      hcancel]

omit [Fintype I] in
/-- The first place above has no dot and no crossing on a leading arrangement. -/
theorem secondClass_first (z : TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    ((dotPos Q (lam ∘ gapSkip j) 0 : TensorProductAlgebra Q (lam ∘ gapSkip j) ν) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) • secondClass C Q D w hj z =
      0 ∧
    ((crossPos Q (lam ∘ gapSkip j) 0 : TensorProductAlgebra Q (lam ∘ gapSkip j) ν) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) • secondClass C Q D w hj z =
      0 := by
  have hl : l ≠ 0 := by
    have := j.isLt
    omega
  have key : ∀ a : TensorProductAlgebra Q (lam ∘ gapSkip j) ν,
      (∀ t : LeadingTriple lam j ν, a * TensorProductAlgebra.idem Q _ t.1 = 0) →
      (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) •
        secondClass C Q D w hj z = 0 := fun a ha => by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    dsimp only
    rw [smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    rw [tmul_one_mul_capTensor, mul_one, capTensor, secondPlace_triple, ha, TensorProduct.zero_tmul]
    exact zero_mem _
  have hpos : ∀ t : LeadingTriple lam j ν, t.1.word[0]? = some none := fun t => by
    obtain ⟨L, hL⟩ := t.2
    rw [hL]
    rfl
  refine ⟨key _ fun t => ?_, key _ fun t => ?_⟩
  · rw [dotPos_mul_idem, StendhalAlgebra.xAt_eq_zero_of_red Q _ (hpos t), map_zero]
  · by_cases h : ∃ L, (t.1.swapPos 0).word = none :: L
    · obtain ⟨L, hL⟩ := h
      have h1 : t.1.word[1]? = some none ∨ Multiset.card ν + l ≤ 0 + 1 := by
        obtain ⟨M, hM⟩ := t.2
        rw [word_swapPos, hM] at hL
        rcases M with _ | ⟨o, M⟩
        · right
          have := congrArg List.length hM
          rw [StendhalTriple.length_word] at this
          simpa using this.le
        · left
          rw [hM]
          exact congrArg some (List.cons.inj hL).1
      rw [crossPos_mul_idem]
      rcases h1 with h1 | h1
      · rw [StendhalAlgebra.tauAt_eq_zero_of_red Q _ (hpos t) h1, map_zero]
      · rw [StendhalAlgebra.tauAt_eq_zero_of_le Q _ h1, map_zero]
    · rw [← idem_swapPos_mul_crossPos, idem_eq_zero_of_not_leading (C := C) Fact.out _ h hl,
        zero_mul]

omit [Fintype I] in
/-- The classes give the part of the bimodule at every arrangement. -/
theorem exists_idem_smul_eq (hmod : HasCapModules C Q D w lam j ν) (t : LeadingTriple lam j ν)
    (a : TensorProductAlgebra Q (lam ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    ∃ z, (TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t.1 ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) •
          (Submodule.Quotient.mk a : _ ⧸ capRelations C Q D w lam j ν) =
      Submodule.Quotient.mk (capTensor C Q w 1 (secondPlace hj t) z) := by
  obtain ⟨z, hz⟩ := (hmod (secondPlace hj t)).2 a
  rw [secondPlace_triple] at hz
  exact ⟨z, (Submodule.Quotient.eq _).2 hz⟩

end Values

section Units

variable {μ g : I →₀ ℕ} (hj : (j : ℕ) = 1) (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam j) (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The leading arrangements are gaps for the box. -/
theorem isGap_leading (hj : (j : ℕ) = 1) (hν : Finsupp.toMultiset μ = ν)
    (t : LeadingTriple lam j ν) : (t.1.toTriple hν).IsGap j 1 :=
  isGap_one hj t.2.choose_spec

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The gap of the maximum is the gap behind the first strand. -/
theorem frame_gap_congr {P : Canon.Stendhal.Triple μ l → ℕ → Prop}
    (t : LeadingTriple lam j ν)
    (h : P ((secondPlace hj t).triple.toTriple hν) ((secondPlace hj t).pos + j)) :
    P (t.1.toTriple hν) 1 := by
  rwa [secondPlace_triple, secondPlace_pos_add] at h

omit [Fintype I] in
/-- **What the box behind a first strand kills, among coloured diagrams.** -/
theorem toBelow_mem_boxKilled_second_iff (t : LeadingTriple lam j ν)
    (y : Canon.StendhalAlgebra hQ.toOther lam (μ + g)) :
    toBelow C Q w lam j hν hg hQ y ∈ boxKilled C Q D w (secondPlace hj t) ↔
      y ∈ frameKilled hQ.toOther lam (boxRelations C Q D w lam j hg hQ)
        (isGap_leading hj hν t) :=
  (mem_frameKilled_iff hν hg hQ (secondPlace hj t) y).symm.trans <|
    frame_gap_congr hj hν (P := fun W p => ∀ h : W.IsGap j p,
      (y ∈ frameKilled hQ.toOther lam (boxRelations C Q D w lam j hg hQ)
          (isGap_pos_add hν (secondPlace hj t)) ↔
        y ∈ frameKilled hQ.toOther lam (boxRelations C Q D w lam j hg hQ) h))
      t (fun _ => Iff.rfl) (isGap_leading hj hν t)

variable (C Q w) in
/-- The arrangements of the box behind the first strand of one arrangement. -/
abbrev secondUnit (t : LeadingTriple lam j ν) :
    TensorProductAlgebra Q lam (ν + capContent C w lam j) :=
  toBelow C Q w lam j hν hg hQ
    ((frame lam g (isGap_leading hj hν t)).unit hQ.toOther)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The units of two arrangements are apart. -/
theorem capIdem_mul_secondUnit (t t' : LeadingTriple lam j ν) :
    capIdem C Q w (secondPlace hj t') * secondUnit C Q w hj hν hg hQ t =
      if t' = t then capIdem C Q w (secondPlace hj t') else 0 := by
  split_ifs with h
  · subst h
    have h := capIdem_mul_toBelow_unit (C := C) (Q := Q) (w := w) hν hg hQ (secondPlace hj t')
    exact frame_gap_congr hj hν (P := fun W p => ∀ hW : W.IsGap j p,
      capIdem C Q w (secondPlace hj t') *
          toBelow C Q w lam j hν hg hQ ((frame lam g hW).unit hQ.toOther) =
        capIdem C Q w (secondPlace hj t')) t' (fun _ => h) _
  · rw [secondUnit, ← Canon.Stendhal.Placement.sum_idem, map_sum,
      ← (tripleEquiv (lam := capPair lam j) hg).sum_comp, capIdem, finsum_eq_sum_of_fintype]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun s' _ => ?_)
    rw [Stendhal.idem_frame, toBelow_apply, StendhalAlgebra.ofOther_e,
      TensorProductAlgebra.mk_idem, TensorProductAlgebra.idem_mul_idem_of_ne Q]
    intro e
    have e' := congrArg StendhalTriple.word e
    obtain ⟨L, hL⟩ := t'.2
    obtain ⟨L', hL'⟩ := t.2
    rw [word_insertTriple, secondPlace_triple, secondPlace_pos_add, hL,
      tripleEquiv_apply, word_tripleEquiv_symm,
      Stendhal.insertBox_val, toTriple_val, toTriple_val, hL'] at e'
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.cons.injEq, true_and] at e'
    have hlen : s'.1.word.length = s.word.length := by
      rw [StendhalTriple.length_word, StendhalTriple.length_word]
    exact h (Subtype.ext (word_injective (by rw [hL, hL', (List.append_inj e' hlen).2])))

omit [Fintype I] in
/-- The unit of one arrangement selects its cap. -/
theorem secondClass_secondUnit_mul (t : LeadingTriple lam j ν)
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    secondClass C Q D w hj (secondUnit C Q w hj hν hg hQ t * z) =
      Submodule.Quotient.mk (capTensor C Q w 1 (secondPlace hj t) z) := by
  refine congrArg Submodule.Quotient.mk ?_
  rw [Finset.sum_eq_single t]
  · simp only [capTensor, ← mul_assoc, capIdem_mul_secondUnit, if_true]
  · intro t' _ hne
    simp only [capTensor, ← mul_assoc, capIdem_mul_secondUnit, if_neg hne, zero_mul, map_zero,
      TensorProduct.tmul_zero]
  · simp

omit [Fintype I] in
/-- **An arrangement above selects the unit of its box.** -/
theorem secondClass_idem (t : LeadingTriple lam j ν)
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam j)) :
    (TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t.1 ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))) • secondClass C Q D w hj z =
      secondClass C Q D w hj (secondUnit C Q w hj hν hg hQ t * z) := by
  rw [secondClass_secondUnit_mul]
  refine congrArg Submodule.Quotient.mk ?_
  dsimp only
  rw [smul_eq_mul, Finset.mul_sum, Finset.sum_eq_single t]
  · rw [idem_tmul_mul_capTensor, if_pos rfl]
  · exact fun t' _ h => by rw [idem_tmul_mul_capTensor, if_neg h]
  · simp

omit [Fintype I] in
/-- **The classes give the whole bimodule.** -/
theorem secondClass_surjective (hQ : IsParameterPolynomials C Q)
    (hmod : HasCapModules C Q D w lam j ν) :
    Function.Surjective (secondClass C Q D w (lam := lam) (ν := ν) hj) := by
  intro y
  have hν := Multiset.toFinsupp_toMultiset ν
  have hg := Multiset.toFinsupp_toMultiset (capContent C w lam j)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  choose z hz using fun t => exists_idem_smul_eq hj hmod t a
  refine ⟨∑ t, secondUnit C Q w hj hν hg hQ t * z t, ?_⟩
  have hl : l ≠ 0 := by
    have := j.isLt
    omega
  rw [map_sum]
  simp only [secondClass_secondUnit_mul, ← hz, ← Finset.sum_smul]
  conv_rhs => rw [← one_smul (TensorProductAlgebra Q (lam ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lam (ν + capContent C w lam j)) (Submodule.Quotient.mk a :
      _ ⧸ capRelations C Q D w lam j ν)]
  refine congrArg (· • _) ?_
  rw [← TensorProduct.sum_tmul]
  show _ = (1 : TensorProductAlgebra Q (lam ∘ gapSkip j) ν) ⊗ₜ[k]
    (1 : TensorProductAlgebra Q lam (ν + capContent C w lam j))
  rw [
    ← TensorProductAlgebra.sum_idem Q (lam ∘ gapSkip j),
    ← Finset.sum_subtype (Finset.univ.filter fun t => ∃ L, t.word = none :: L) (by simp)
      (fun t => TensorProductAlgebra.idem Q (lam ∘ gapSkip j) t)]
  refine congrArg (· ⊗ₜ[k] _) (Finset.sum_filter_of_ne fun t _ h => ?_)
  by_contra hc
  exact h (idem_eq_zero_of_not_leading hQ t hc hl)

end Units

end FloerLinks.Webster.CupFirst

end
