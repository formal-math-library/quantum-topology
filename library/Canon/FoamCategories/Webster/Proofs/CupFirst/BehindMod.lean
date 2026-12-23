/-
The module of a box behind a red strand as a finite-dimensional module of its block.
-/
import Canon.FoamCategories.Webster.Proofs.BoxTorDegree
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBehind
import Canon.Lemmas.FloerLinks.Webster.PairClass
import Canon.Lemmas.GradedModule.InduceFinite

/-!
# The box behind a red strand lives on one kind of triples

The module that the box of `(b, c)` leaves behind the red strand `a` is finite-dimensional. It is
killed by a triple with a black strand on the left of the right red strand, and at a triple with
all black strands on the right it has the graded dimension of the box of `(b, c)` at the triple
with all black strands between the red ones. So it is a module to pair the box of `(λ, λ*)` with.

## Main definitions

* `FloerLinks.Webster.CupFirst.behindObj`: the module in the category of the block.

## Main results

* `FloerLinks.Webster.CupFirst.idem_smul_boxBehind_eq_zero`: what kills it.
* `FloerLinks.Webster.CupFirst.pieceSeries_behindObj`: its graded dimensions.
* `FloerLinks.Webster.CupFirst.exists_boxBehindResolution`: the line it leaves on a cut
  resolution of the box.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open RightGradedModuleCat.GradedBimodule (tensorDeg)
open scoped Classical

section Word

variable {I : Type u} {ls : Fin 2 → I → ℕ} {ν : Multiset I}

/-- The word of a triple with all black strands on the right of both red strands. -/
theorem word_of_allRight (s : StendhalTriple ls ν) (h : (s.kappa 1 : ℕ) = 0) :
    s.word = none :: none :: (List.ofFn s.seq.1).map some := by
  have h0 : (s.kappa 0 : ℕ) = 0 := by
    have := Fin.le_def.1 (s.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide))
    omega
  refine List.ext_getElem? fun p => ?_
  match p with
  | 0 =>
    have hp : StendhalTriple.redPos s.kappa 0 = 0 := by simp [StendhalTriple.redPos, h0]
    have := StendhalTriple.getElem?_redPos s 0
    rw [hp] at this
    simpa using this
  | 1 =>
    have hp : StendhalTriple.redPos s.kappa 1 = 1 := by simp [StendhalTriple.redPos, h]
    have := StendhalTriple.getElem?_redPos s 1
    rw [hp] at this
    simpa using this
  | a + 2 =>
    by_cases ha : a < Multiset.card ν
    · have hcount : StendhalTriple.kappaCount s.kappa a = 2 := by
        have h1 := (StendhalTriple.kappa_le_iff s.kappa a 1).1 (by omega)
        have h2 := StendhalTriple.kappaCount_le s.kappa a
        simp only [Fin.val_one] at h1
        omega
      have := StendhalTriple.getElem?_blackPos s ⟨a, ha⟩
      simp only [StendhalTriple.blackPos, hcount] at this
      rw [this, List.getElem?_cons_succ, List.getElem?_cons_succ]
      simp [ha]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The word of a triple with all black strands between the red strands. -/
theorem word_of_between (t : StendhalTriple ls ν) (h0 : (t.kappa 0 : ℕ) = 0)
    (h1 : (t.kappa 1 : ℕ) = Multiset.card ν) :
    t.word = none :: ((List.ofFn t.seq.1).map some ++ [none]) := by
  refine List.ext_getElem? fun p => ?_
  match p with
  | 0 =>
    have hp : StendhalTriple.redPos t.kappa 0 = 0 := by simp [StendhalTriple.redPos, h0]
    have := StendhalTriple.getElem?_redPos t 0
    rw [hp] at this
    simpa using this
  | a + 1 =>
    by_cases ha : a < Multiset.card ν
    · have hcount : StendhalTriple.kappaCount t.kappa a = 1 := by
        have h2 := (StendhalTriple.kappa_le_iff t.kappa a 0).1 (by omega)
        have h3 := mt (StendhalTriple.kappa_le_iff t.kappa a 1).2 (by omega)
        simp only [Fin.val_one, Fin.val_zero] at h2 h3
        omega
      have := StendhalTriple.getElem?_blackPos t ⟨a, ha⟩
      simp only [StendhalTriple.blackPos, hcount] at this
      rw [this, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
      simp [ha]
    · rcases (not_lt.1 ha).lt_or_eq with ha | ha
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · have hp : StendhalTriple.redPos t.kappa 1 = a + 1 := by
          simp [StendhalTriple.redPos, h1, ha]
        have := StendhalTriple.getElem?_redPos t 1
        rw [hp] at this
        rw [this, List.getElem?_cons_succ, List.getElem?_append_right (by simp [ha])]
        simp [ha]

end Word

section Cast

variable {I : Type u} {D' : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D' k}

/-- Renaming the labels keeps the idempotents. -/
theorem castLabels_e {n : ℕ} {lam lam' : Fin n → I → ℕ} (h : lam = lam') (μ : I →₀ ℕ)
    (x : Canon.Stendhal.Triple μ n) :
    castLabels h μ (Canon.TensorProductAlgebra.e P lam x) =
      Canon.TensorProductAlgebra.e P lam' x := by
  subst h
  rfl

/-- The action on a graded module is associative. -/
theorem carrier_mul_smul {A : Type (max u v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    [GradedAlgebra 𝒜] (M : GradedModuleCatB 𝒜) (x y : A) (m : M.carrier) :
    (x * y) • m = x • y • m :=
  mul_smul x y m

end Cast

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) [NeZero D]
  (w : List I) (a b c : I → ℕ) (hc : content C w b = content C w a)

omit [NeZero D] in
/-- The map of the blocks takes an idempotent to that of the word with the first red strand
moved to the end. -/
theorem dropAppend_idem (s : StendhalTriple ![a, b] (content C w a))
    (t : StendhalTriple ![b, c] (content C w b)) {rest : List (Option I)}
    (hs : s.word = none :: rest) (ht : t.word = rest ++ [none]) :
    dropAppend C Q w a b c hc (TensorProductAlgebra.idem Q _ s) =
      TensorProductAlgebra.idem Q _ t := by
  set μ := Multiset.toFinsupp (content C w a)
  have hQ : IsParameterPolynomials C Q := Fact.out
  show (TensorProductAlgebra.otherEquiv hQ ![b, c]
      ((Multiset.toFinsupp_toMultiset (content C w a)).trans hc.symm)).symm
    (Canon.TensorProductAlgebra.appendRed hQ.toOther μ ![b, c]
      (castLabels (succ_eq_init a b c) μ (dropFirstRed hQ.toOther ![a, b] μ
        (TensorProductAlgebra.otherEquiv hQ ![a, b]
          (Multiset.toFinsupp_toMultiset (content C w a))
          (TensorProductAlgebra.idem Q _ s))))) = _
  rw [AlgEquiv.symm_apply_eq, TensorProductAlgebra.otherEquiv_idem,
    TensorProductAlgebra.otherEquiv_idem]
  rcases eq_redCons_or (s.toTriple (Multiset.toFinsupp_toMultiset (content C w a)))
    with ⟨x, hx⟩ | ⟨i, L, h⟩
  · rw [← hx]
    have he : dropFirstRed hQ.toOther ![a, b] μ
        (Canon.TensorProductAlgebra.e hQ.toOther ![a, b] (redCons x)) =
          Canon.TensorProductAlgebra.e hQ.toOther (![a, b] ∘ Fin.succ) x :=
      (dropFirstRed_mk _).trans (dropGen_redCons x)
    rw [he, castLabels_e, Canon.TensorProductAlgebra.appendRed_e]
    refine congrArg _ (Canon.Stendhal.Triple.ext ?_)
    have hrest : x.1 = rest := (List.cons.inj ((congrArg Canon.Stendhal.Triple.val hx).trans
      hs)).2
    simp [Canon.Stendhal.Placement.lastRed, hrest, ht]
  · exact absurd ((h.symm.trans hs) : some i :: L = none :: rest) (by simp)

omit [NeZero D] in
/-- A triple with a black strand on the left of the right red strand goes to zero. -/
theorem dropAppend_idem_eq_zero (s : StendhalTriple ![a, b] (content C w a))
    (hs : (s.kappa 1 : ℕ) ≠ 0) :
    dropAppend C Q w a b c hc (TensorProductAlgebra.idem Q _ s) = 0 := by
  have hpos : 0 < Multiset.card (content C w a) := by
    have := Fin.is_le (s.kappa 1)
    omega
  by_cases h0 : (s.kappa 0 : ℕ) = 0
  · have hp : StendhalTriple.redPos s.kappa 0 = 0 := by simp [StendhalTriple.redPos, h0]
    have hhead := StendhalTriple.getElem?_redPos s 0
    rw [hp] at hhead
    obtain ⟨rest, hrest⟩ : ∃ rest, s.word = none :: rest := by
      rcases hw : s.word with _ | ⟨x, rest⟩
      · simp [hw] at hhead
      · rw [hw] at hhead
        exact ⟨rest, by simpa using hhead⟩
    obtain ⟨t, ht⟩ : ∃ t : StendhalTriple ![b, c] (content C w b), t.word = rest ++ [none] := by
      refine StendhalTriple.exists_word_eq ?_
      have := StendhalTriple.coe_word s
      rw [hrest] at this
      rw [hc, ← this, ← Multiset.coe_add, add_comm]
      simp
    rw [dropAppend_idem C Q w a b c hc s t hrest ht]
    refine TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ?_
    refine ⟨⟨0, hc ▸ hpos⟩, fun m => lt_of_lt_of_le ?_
      (Fin.le_def.1 (t.kappa.monotone (Fin.zero_le m)))⟩
    by_contra hlt
    have hp' : StendhalTriple.redPos t.kappa 0 = 0 := by
      simpa [StendhalTriple.redPos] using hlt
    have h' := StendhalTriple.getElem?_redPos t 0
    rw [hp', ht] at h'
    have h1 : rest[0]? = some none := by
      rcases rest with _ | ⟨x, rest⟩
      · have := congrArg List.length hrest
        simp at this
      · simpa using h'
    have h2 : s.word[1]? = some none := by rw [hrest]; simpa using h1
    obtain ⟨m, hm⟩ := StendhalTriple.exists_of_getElem?_eq_none h2
    rcases Fin.exists_fin_two.1 (⟨m, hm⟩ : ∃ m, StendhalTriple.redPos s.kappa m = 1) with
      hm | hm <;> simp [StendhalTriple.redPos, h0] at hm
    exact hs (Fin.val_eq_zero_iff.2 hm)
  · rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ (s := s)
      ⟨⟨0, hpos⟩, fun m => lt_of_lt_of_le (Nat.pos_of_ne_zero h0)
        (Fin.le_def.1 (s.kappa.monotone (Fin.zero_le m)))⟩, map_zero]

/-- A triple with a black strand on the left of the right red strand kills the box behind the
red strand. -/
theorem idem_smul_boxBehind_eq_zero (s : StendhalTriple ![a, b] (content C w a))
    (hs : (s.kappa 1 : ℕ) ≠ 0) (x : (boxBehind C Q D w a b c hc).carrier) :
    TensorProductAlgebra.idem Q _ s • x = 0 :=
  Subtype.ext ((congrArg (· • x.1) (dropAppend_idem_eq_zero C Q w a b c hc s hs)).trans
    (zero_smul _ _))

/-- The box behind a red strand as a module of its block. -/
abbrev behindObj : Mod C Q D ![a, b] (content C w a) :=
  ⟨boxBehind C Q D w a b c hc, GradedModuleCatB.isFiniteDimensional_restrict
    ({ dropAppend C Q w a b c hc with } : Block C Q w a b →ₙ+* Block C Q w b c)
    (dropAppend_mem_grading C Q D w a b c hc) (fun r y => map_smul (dropAppend C Q w a b c hc) r y)
    _ (finite_pairModule C Q D w b c)⟩

/-- **Its graded dimensions are those of the box of `(b, c)`** at the word with the first red
strand moved to the end. -/
theorem pieceSeries_behindObj (s : StendhalTriple ![a, b] (content C w a))
    (t : StendhalTriple ![b, c] (content C w b)) {rest : List (Option I)}
    (hs : s.word = none :: rest) (ht : t.word = rest ++ [none]) :
    pieceSeries s (behindObj C Q D w a b c hc) = pieceSeries t (pairObj C D Q w b c) := by
  let φ := dropAppend C Q w a b c hc
  have hφ : φ (TensorProductAlgebra.idem Q _ s) = TensorProductAlgebra.idem Q _ t :=
    dropAppend_idem C Q w a b c hc s t hs ht
  refine qSeries_ext fun j => ?_
  rw [coeff_pieceSeries, coeff_pieceSeries]
  refine congrArg Nat.cast (LinearEquiv.finrank_eq
    (?_ : pieceSubspace C Q D _ s j (behindObj C Q D w a b c hc) ≃ₗ[k]
      pieceSubspace C Q D _ t j (pairObj C D Q w b c)))
  exact
    { toFun := fun x => ⟨x.1.1, x.2.1,
        (congrArg (· • _) hφ.symm).trans (congrArg Subtype.val x.2.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext (by
        have hr : φ (algebraMap k (Block C Q w a b) r) =
            algebraMap k (Block C Q w b c) r * φ 1 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.smul_def]
        let v : (pairObj C D Q w b c).obj.carrier := x.1.1
        have hv : φ 1 • v = v := x.1.2
        show φ (algebraMap k (Block C Q w a b) r) • v = algebraMap k (Block C Q w b c) r • v
        rw [hr]
        exact ((carrier_mul_smul (pairObj C D Q w b c).obj _ _ v).trans
          (congrArg (algebraMap k (Block C Q w b c) r • ·) hv)))
      invFun := fun y => ⟨⟨y.1, by
        show φ 1 • ofVector y.1 = ofVector y.1
        rw [← y.2.2, ← mul_smul, ← hφ, ← map_mul, one_mul]⟩, y.2.1,
        Subtype.ext ((congrArg (· • _) hφ).trans y.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

attribute [local instance] tensorRightModule in
/-- **The box behind a red strand leaves one line on the box of `(λ, λ*)`**, in the degree
`D ⟨λ, 2ρ⟩`. -/
theorem exists_boxBehindResolution [Fintype I] [DecidableEq I] (hN : C.IsNormalized)
    (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index) (lam : I → ℕ) :
    let M := behindObj C Q D w lam (dualWeight C w lam) (dualWeight C w (dualWeight C w lam))
      (content_dualWeight hw lam)
    ∃ R : RightCutResolution (asRightModule (boxObj C D Q w lam)) (twoRhoCheck C w lam),
      IsTorAcyclic (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam))
        (R.term (twoRhoCheck C w lam)) M.obj.carrier ∧
      R.IsExactBelow M.obj.carrier ∧
      ∃ z₀ : BalancedTensorProduct (TensorProductAlgebra Q ![lam, dualWeight C w lam]
          (content C w lam)) (R.term (twoRhoCheck C w lam)) (pointBimodule M.obj).carrier,
        z₀ ∈ tensorDeg (pointBimodule M.obj) (R.term (twoRhoCheck C w lam))
          ((D : ℤ) * twoRho C w lam) ∧ z₀ ≠ 0 ∧
        ∀ y, y ∈ R.cycles (pointBimodule M.obj).carrier (twoRhoCheck C w lam) ↔
          ∃ r : (ULift.{u} k)ᵐᵒᵖ, r • z₀ = y :=
  exists_boxCutResolution_point hN hC hw hD lam _
    (fun s hs x => idem_smul_boxBehind_eq_zero C Q D w _ _ _ _ s hs x)
    fun s t hs h0 h1 hl => pieceSeries_behindObj C Q D w _ _ _ _ s t
      (rest := none :: (List.ofFn s.seq.1).map some) (word_of_allRight s hs)
      (by rw [word_of_between t h0 h1, hl]; rfl)

end FloerLinks.Webster.CupFirst

end
