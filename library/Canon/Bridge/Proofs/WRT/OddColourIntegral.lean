/-
Integrality of the surgery ratio in the colours of odd dimension.
-/
import Canon.Bridge.Proofs.WRT.AlgebraicallySplitting
import Canon.Lemmas.FrobeniusSchur.EuclidDescent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.ClosureValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.EvenBracket

/-!
# Integrality of the surgery ratio in the colours of odd dimension

At `A = exp h` the term of the dimensions `n` of any diagram of `k` components has excess `-2 k`,
as every link is the closure of a braid and a change of framing multiplies the term by a quadratic
exponential. So at a primitive root of odd prime order `p` the sum over all dimensions is a
multiple of `(ω - 1) ^ (k (p - 3) / 2)`, and it is `2 ^ k` times the sum over the odd ones. The
surgery ratio is therefore integral away from two. It is integral away from `p` as well, so it
is integral, and it lies in `ℤ[q]` as it lies in `ℚ(q)`.

## Main results

* `Canon.LinkDiagram.RepresentsFramed.exists_framedColoredJones_eq_of_toLink_eq`
* `Canon.LinkDiagram.RepresentsFramed.exists_two_pow_mul_evenKirbyBracket_eq`
* `Canon.LinkDiagram.RepresentsFramed.oddColourValue_mem_adjoin`
-/

noncomputable section

open Finset Function LaurentPolynomial

namespace Canon.LinkDiagram

open Skein.SpaceBracket Perturbative BraidGroup RankOneBridge KnotPolynomial

/-- In a closure in which every position is touched every component passes the axis. -/
theorem axisComponent_surjective {n : ℕ} {w : BraidWord n} (hw : ∀ p, BraidWord.IsTouched w p) :
    Surjective (axisComponent hw) := by
  set D := w.closureDiagram
  have hin : ∀ x, D.isOutgoing x = false → ∃ p, axisComponent hw p = D.componentOf x :=
    fun x hx => ⟨_, (componentAt_eq_axisComponent hw (D.visitOfSlot x)).symm.trans
      (congrArg D.componentOf (inSlot_visitOfSlot D hx))⟩
  rintro (⟨S, hS⟩ | i)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    show ∃ p, axisComponent hw p = D.componentOf x
    cases hx : D.isOutgoing x
    · exact hin x hx
    · rw [← UnorientedDiagram.componentOf_edge]
      exact hin _ ((D.edge_outgoing x).trans (congrArg Bool.not hx))
  · have h0 : D.numFreeCircles = 0 :=
      BraidWord.card_free_positions.trans (Nat.card_eq_zero.2 (Or.inl ⟨fun p => p.2 (hw p.1)⟩))
    exact (Fin.cast h0 i).elim0

/-- Diagrams of two framings of one link have coloured Jones functions that differ by the twist
of the colours to the differences of the framing numbers. -/
theorem RepresentsFramed.exists_framedColoredJones_eq_of_toLink_eq {D E : LinkDiagram} {K : Link}
    {f g : Fin K.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hf : ∀ j, IsFraming (K.curve j) (f j)} {hg : ∀ j, IsFraming (K.curve j) (g j)}
    (hD : D.RepresentsFramed ⟨K, g, hg⟩) (hE : E.RepresentsFramed ⟨K, f, hf⟩) :
    ∃ (κ : D.Component ≃ E.Component) (u : E.Component → ℤ),
      ∀ n : E.Component → ℕ, D.framedColoredJones (n ∘ κ) =
        T (∑ y, u y * ((n y : ℤ) ^ 2 - 1)) * E.framedColoredJones n := by
  classical
  obtain ⟨κD, hlkD, hD'⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  obtain ⟨κE, hlkE, hE'⟩ := hE.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have hsD : ∀ x, D.selfWrithe x =
      (⟨K, g, hg⟩ : SpatialFramedLink).framingNumber (κD x) := fun x => by
    have := (D.doubledLinkingMatrix_self x).symm.trans (hlkD x x)
    rw [SpatialFramedLink.linkingMatrix, dif_pos rfl] at this
    exact mul_left_cancel₀ two_ne_zero this
  have hsE : ∀ y, E.selfWrithe y =
      (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber (κE y) := fun y => by
    have := (E.doubledLinkingMatrix_self y).symm.trans (hlkE y y)
    rw [SpatialFramedLink.linkingMatrix, dif_pos rfl] at this
    exact mul_left_cancel₀ two_ne_zero this
  refine ⟨κD.trans κE.symm, fun y => (⟨K, g, hg⟩ : SpatialFramedLink).framingNumber (κE y) -
    (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber (κE y), fun n => ?_⟩
  set c : Fin K.numComponents → ℤ := fun i => (n (κE.symm i) : ℤ) - 1
  have eD : D.coloredBracket (fun x => ((n ∘ κD.trans κE.symm) x : ℤ) - 1) = threadValue
      (isUnit_T (R := ℤ) 1).unit (⟨K, g, hg⟩ : SpatialFramedLink).toFramedLink
      (fun i : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i)) :=
    (evalAt_variable _).symm.trans (hD' c)
  have eE : E.coloredBracket (fun y => (n y : ℤ) - 1) = threadValue
      (isUnit_T (R := ℤ) 1).unit (⟨K, f, hf⟩ : SpatialFramedLink).toFramedLink
      (fun i : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i)) := by
    refine (evalAt_variable _).symm.trans (((congrArg (evalAt _)
      (congrArg E.coloredBracket (funext fun y => ?_))).trans (hE' c)))
    simp [c]
  rw [framedColoredJones, framedColoredJones, eD, eE, threadValue_colour_of_framing K hf hg c]
  simp only [← mul_assoc]
  refine congrArg (· * _) ?_
  have hT : ∀ (e : E.Component → ℤ) (t : Finset E.Component),
      (T (∑ y ∈ t, e y) : ℤ[T;T⁻¹]) = ∏ y ∈ t, T (e y) := fun e t => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [sum_cons, prod_cons, T_add, ih]
  rw [hT, map_prod, map_prod, ← (κD.trans κE.symm).symm.prod_comp, ← κE.prod_comp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun y _ => ?_
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, comp_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, c, hsD, hsE, mul_zpow, ← zpow_mul,
    Units.val_mul, T_unit_zpow]
  set a := (⟨K, g, hg⟩ : SpatialFramedLink).framingNumber (κE y)
  set b := (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber (κE y)
  rw [show (((-1 : ℤ[T;T⁻¹]ˣ) ^ (((n y : ℤ) - 1) * (a - b)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C ((((((n y : ℤ) - 1) * (a - b))).negOnePow : ℤ)) by
    rw [Int.negOnePow_def]
    have h2 : Units.map ((C : ℤ →+* ℤ[T;T⁻¹]) : ℤ →* ℤ[T;T⁻¹]) (-1) = -1 := Units.ext (by simp)
    rw [← h2, ← map_zpow, Units.coe_map]
    rfl, ← mul_assoc, ← map_mul, ← Units.val_mul, ← Int.negOnePow_add, mul_comm (T _)]
  congr 2
  · congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨((n y : ℤ) - 1) * (a - b), by ring⟩
  · ring

/-- The quantum integer of a natural number at `A = exp h`. -/
theorem expSubst_bracketQInt (N : ℕ) :
    expSubst 1 (bracketQInt N) = qChoose (expUnit 2 : (PowerSeries ℚ)ˣ) (N : ℤ) 1 := by
  rw [bracketQInt, qInt_natCast, map_qNat, qChoose, if_pos (Int.natCast_nonneg N),
    Int.toNat_natCast]
  have hq : qBinom (expUnit 2 : (PowerSeries ℚ)ˣ) N 1 = qNat (expUnit 2) N := by
    rcases N with _ | N
    · simp [qNat_zero, qBinom]
    · simpa [qNat_one] using qNat_mul_qBinom (expUnit 2 : (PowerSeries ℚ)ˣ) (N + 1) 0
  rw [hq]
  congr 1
  refine Units.ext ?_
  show expSubst 1 ((isUnit_T (R := ℤ) 2).unit : ℤ[T;T⁻¹]) = _
  rw [IsUnit.unit_spec, expSubst_T]
  norm_num

/-- A twist of the dimensions is a quadratic exponential of excess zero. -/
theorem hasExcess_twist {k : ℕ} (u : Fin k → ℤ) :
    ∃ F : (Fin k → ℤ) → PowerSeries ℚ, HasExcess 0 F ∧ ∀ n : Fin k → ℕ,
      F (fun i => (n i : ℤ)) = expSubst 1 (T (∑ i, u i * ((n i : ℤ) ^ 2 - 1))) := by
  have hquad : DegreeLT 3 fun v : Fin k → ℤ => ((∑ i, u i * (v i ^ 2 - 1) : ℤ) : ℚ) := by
    convert DegreeLT.finsetSum (univ : Finset (Fin k))
      (f := fun i (v : Fin k → ℤ) => (u i : ℚ) * ((v i : ℚ) ^ 2 - 1)) (fun i _ =>
        ((((degreeLT_two_addMonoidHom ((Int.castAddHom ℚ).comp
          (Pi.evalAddMonoidHom (fun _ => ℤ) i))).pow 2)).sub
            ((degreeLT_one_const (1 : ℚ)).mono (by omega))).const_mul (u i : ℚ)) using 1
    funext v
    simp
  refine ⟨_, hasExcess_rescale_exp hquad, fun n => ?_⟩
  rw [expSubst_T]
  simp [expUnit]

/-- The terms of the dimensions of every diagram of a framed link have excess `-2 k` at
`A = exp h`, `k` the number of components. -/
theorem RepresentsFramed.exists_hasExcess_colourTerm {D : LinkDiagram} {L : SpatialFramedLink}
    (hD : D.RepresentsFramed L) :
    ∃ (k : ℕ) (κ : D.Component ≃ Fin k) (F : (Fin k → ℤ) → PowerSeries ℚ),
      HasExcess (-(2 * (k : ℤ))) F ∧ ∀ n : Fin k → ℕ, F (fun i => (n i : ℤ)) =
        expSubst 1 ((∏ i, bracketQInt (n i)) * D.framedColoredJones (n ∘ κ)) := by
  classical
  obtain ⟨K, f, hf⟩ := L
  rcases eq_or_ne K.numComponents 0 with h0 | h0
  · obtain ⟨κ, -⟩ := hD.exists_componentEquiv
    let κ' : D.Component ≃ Fin 0 := κ.trans (finCongr h0)
    refine ⟨0, κ', fun _ => expSubst 1 (D.framedColoredJones fun x => (κ' x).elim0),
      by simpa using hasExcess_const _, fun n => ?_⟩
    rw [Fintype.prod_empty, one_mul]
    exact congrArg (fun m => expSubst 1 (D.framedColoredJones m)) (funext fun x => (κ' x).elim0)
  obtain ⟨⟨K', g, hg⟩, rfl, hg0⟩ := SpatialFramedLink.exists_toLink_eq_framingNumber K 0
  obtain ⟨m, b, hb, hshape⟩ :=
    SpatialFramedLink.exists_isAscending_representsFramed (⟨K', g, hg⟩ : SpatialFramedLink) hg0 h0
  obtain ⟨κ₀, u₀, hκ₀⟩ := hD.exists_framedColoredJones_eq_of_toLink_eq hb
  obtain ⟨k, e, F, hF, hFn⟩ : ∃ (k : ℕ) (e : b.closureDiagram.Component ≃ Fin k)
      (F : (Fin k → ℤ) → PowerSeries ℚ),
      HasExcess (-(2 * (k : ℤ))) F ∧ ∀ n : Fin k → ℕ, F (fun i => (n i : ℤ)) =
        expSubst 1 ((∏ i, bracketQInt (n i)) * b.closureDiagram.framedColoredJones (n ∘ e)) := by
    have hlin : ∀ {k : ℕ} (i : Fin k), HasExcess (-(1 : ℕ) : ℤ)
        fun v : Fin k → ℤ => qChoose (expUnit 2 : (PowerSeries ℚ)ˣ) (v i) 1 := fun i =>
      hasExcess_qChoose (degreeLT_two_addMonoidHom ((Int.castAddHom ℚ).comp
        (Pi.evalAddMonoidHom (fun _ => ℤ) i))) 1
    rcases hshape with ⟨rfl, rfl⟩ | ⟨hm, hasc, ht⟩
    · set E := BraidWord.closureDiagram ([] : BraidWord 1)
      have hnc : E.numCrossings = 0 := rfl
      have hcard : Fintype.card E.Component = 1 := rfl
      let e : E.Component ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
      let _ : Unique E.Component := e.unique
      refine ⟨1, e, _, ((hlin (k := 1) 0).mul (hlin (k := 1) 0)).mono (by norm_num),
        fun n => ?_⟩
      simp only [Pi.mul_apply]
      rw [map_mul, Fintype.prod_unique, ← expSubst_bracketQInt]
      rcases Nat.eq_zero_or_pos (n 0) with hn | hn
      · have hb0 : bracketQInt ((0 : ℕ) : ℤ) = 0 := by rw [bracketQInt, qInt_natCast, qNat_zero]
        rw [Fin.default_eq_zero, hn, hb0, map_zero, zero_mul, zero_mul]
      obtain ⟨j, hj⟩ : ∃ j, n 0 = j + 1 := ⟨n 0 - 1, by omega⟩
      rw [Fin.default_eq_zero]
      congr 2
      rw [framedColoredJones, coloredBracket_of_numCrossings_eq_zero _ hnc, Fintype.prod_unique,
        Fintype.prod_unique]
      have hs : E.selfWrithe default = 0 := by
        have : IsEmpty (Fin E.numCrossings) := Fin.isEmpty'
        simp [selfWrithe]
      have hu : (Polynomial.Chebyshev.S ℤ ((j : ℕ) : ℤ)).eval₂
          (Int.castRingHom ℤ[T;T⁻¹]) circleValue = unknotColourValue j := by
        rw [unknotColourValue, ← Polynomial.Chebyshev.map_S (Int.castRingHom ℤ[T;T⁻¹]),
          Polynomial.eval_map]
      rw [hs, comp_apply, Subsingleton.elim (e default) 0, hj, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right, hu, unknotColourValue_eq, zero_add, mul_one,
        Int.coe_negOnePow_natCast, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul]
    · let e := Fintype.equivFin b.closureDiagram.Component
      set c : Fin (m + 1) → Fin (Fintype.card b.closureDiagram.Component) :=
        e ∘ axisComponent ht
      have hsurj : Surjective (axisComponent ht) := axisComponent_surjective ht
      set rep : Fin (Fintype.card b.closureDiagram.Component) → Fin (m + 1) :=
        fun i => surjInv hsurj (e.symm i)
      have hrep : ∀ i, c (rep i) = i := fun i => by simp [c, rep, surjInv_eq hsurj]
      have hc : c ∘ toPerm (ofWord b) = c := funext fun p => congrArg e
        ((axisComponent_eq_iff ht).2 (Equiv.Perm.SameCycle.refl _ _).apply_left)
      have hcycle : ∀ p, (toPerm (ofWord b)).SameCycle (rep (c p)) p := fun p =>
        (axisComponent_eq_iff ht).1 (by simp [c, rep, surjInv_eq hsurj])
      obtain ⟨F, hF, hFn⟩ := exists_hasExcess_alternating_braidValue (d := 0) b finZeroElim
        finZeroElim finZeroElim (fun i => i.elim0) (fun i => i.elim0) hc hrep hcycle
      refine ⟨_, e, _, (((HasExcess.finsetProd univ (d := fun _ => (-(1 : ℕ) : ℤ))
        fun i _ => hlin i).mul hF).mono (by simp; ring_nf; omega)), fun n => ?_⟩
      have hJ : b.closureDiagram.framedColoredJones (n ∘ e) =
          BraidWord.braidValue (isUnit_T (R := ℤ) 1).unit b c n := by
        rw [BraidWord.braidValue_equiv_comp]
        exact BraidWord.framedColoredJones_eq_braidValue ht (Nat.succ_pos m) hasc _
      rw [map_mul, map_prod, hJ]
      simp only [Pi.mul_apply, Finset.prod_apply, hFn, Fintype.sum_unique, expSubst_bracketQInt]
      simp
  obtain ⟨F₁, hF₁, hF₁n⟩ := hasExcess_twist fun i => u₀ (e.symm i)
  refine ⟨k, κ₀.trans e, _, by simpa using hF₁.mul hF, fun n => ?_⟩
  rw [Pi.mul_apply, hF₁n, hFn, ← map_mul, Equiv.coe_trans, ← comp_assoc, hκ₀, ← e.sum_comp]
  simp only [Equiv.symm_apply_apply, comp_apply]
  congr 1
  ring

variable {D : LinkDiagram} {L : SpatialFramedLink} {p : ℕ} {ω : ℂˣ}

/-- At a primitive root `ω` of odd prime order `p` the bracket in the colours of odd dimension
below `p` is, up to a power of two, a multiple of `(ω - 1) ^ (k (p - 3) / 2)`, `k` the number of
components. -/
theorem RepresentsFramed.exists_two_pow_mul_evenKirbyBracket_eq (hD : D.RepresentsFramed L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hω : IsPrimitiveRoot (ω : ℂ) p) :
    ∃ W : ℂ, IsIntegral ℤ W ∧
      (2 : ℂ) ^ D.numComponents * bracketEval ω (D.evenKirbyBracket p) =
        ((ω : ℂ) - 1) ^ (D.numComponents * ((p - 3) / 2)) * W := by
  classical
  obtain ⟨k, κ, F, hF, hFn⟩ := hD.exists_hasExcess_colourTerm
  obtain ⟨M, rfl⟩ := hp.odd_of_ne_two hp2
  have hM : 1 ≤ M := by have := hp.two_le; omega
  have hk : D.numComponents = k := by
    rw [← UnorientedDiagram.card_component_eq_numComponents, Fintype.card_congr κ,
      Fintype.card_fin]
  obtain ⟨W, hW, hsum⟩ := exists_sum_bracketEval_eq_sub_one_pow_mul (k := k * (M - 1)) hp hω hF
    hFn (by
      push_cast [Nat.cast_sub hM]
      nlinarith)
  refine ⟨W, hW, ?_⟩
  rw [hk, show (2 * M + 1 - 3) / 2 = M - 1 by omega, ← hsum]
  set H : (Fin k → ℕ) → ℂ := fun n => D.kirbyTerm ω (n ∘ κ) with hH
  have hterm : ∀ n : Fin k → ℕ,
      bracketEval ω ((∏ i, bracketQInt (n i)) * D.framedColoredJones (n ∘ κ)) = H n := fun n => by
    simp only [hH, kirbyTerm, map_mul, map_prod]
    rw [← κ.prod_comp]
    simp only [bracketEval_bracketQInt, comp_apply]
  set Φ : (Fin k → ZMod 2) → ℂ := fun q => if q = fun _ => 1 then 1 else 0
  have h := two_pow_card_mul_sum_parity_mul ⟨M, rfl⟩ Φ H fun n i h₀ h₁ => by
    simp only [hH]
    rw [show update n i (2 * M + 1 - n i) ∘ κ =
        update (n ∘ κ) (κ.symm i) (2 * M + 1 - (n ∘ κ) (κ.symm i)) by
      rw [update_comp_equiv]; simp]
    exact hD.kirbyTerm_update hM hω _ _ (by simpa using h₀) (by simpa using h₁)
  rw [Fintype.card_fin, show ∑ q, Φ q = 1 by simp [Φ], one_mul] at h
  simp only [hterm]
  refine Eq.trans ?_ (h.trans (sum_subset (fun t ht => Fintype.mem_piFinset.2 fun i => mem_range.2
    (mem_Ico.1 (Fintype.mem_piFinset.1 ht i)).2) fun t ht hn => ?_))
  · -- the colours of odd dimension
    refine congrArg _ ?_
    rw [evenKirbyBracket, map_sum]
    simp only [Φ, ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    refine sum_bij' (fun c _ i => 2 * (c (κ.symm i) : ℕ) + 1)
      (fun n hn x => ⟨n (κ x) / 2, ?_⟩) ?_ ?_ ?_ ?_ ?_
    · have h₁ := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 hn).1 (κ x))
      have h₂ := congrFun (mem_filter.1 hn).2 (κ x)
      rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff] at h₂
      omega
    · intro c _
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_Ico.2 ⟨by omega, ?_⟩,
        funext fun i => ?_⟩
      · have := (c (κ.symm i)).2
        omega
      · push_cast
        simp [show (2 : ZMod 2) = 0 from rfl]
    · intro n _
      exact mem_univ _
    · intro c _
      funext x
      ext
      simp only [Equiv.symm_apply_apply]
      omega
    · intro n hn
      funext i
      have hodd := congrFun (mem_filter.1 hn).2 i
      rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff] at hodd
      simp only [Equiv.apply_symm_apply]
      omega
    · intro c _
      simp only [hH, kirbyTerm, comp_apply, Equiv.symm_apply_apply, map_mul, map_prod]
      refine congrArg₂ (· * ·) (prod_congr rfl fun x _ => ?_) ?_
      · rw [unknotColourValue_eq, map_mul, map_pow, map_neg, map_one, pow_mul, neg_one_sq,
          one_pow, one_mul, ← bracketEval_bracketQInt]
        push_cast
        rfl
      · rw [framedColoredJones, show (fun x => (((fun i => 2 * (c (κ.symm i) : ℕ) + 1) ∘ κ) x :
            ℤ) - 1) = fun x => 2 * ((c x : ℕ) : ℤ) from funext fun x => by simp,
          prod_eq_one fun x _ => ?_, map_mul, map_one, map_one, one_mul]
        rw [Int.negOnePow_even _ ⟨(c x : ℕ) * (D.selfWrithe x + 1), by simp; ring⟩, Units.val_one]
  · obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
      by_contra hall
      push Not at hall
      exact hn (Fintype.mem_piFinset.2 fun i => mem_Ico.2
        ⟨Nat.one_le_iff_ne_zero.2 (hall i), mem_range.1 (Fintype.mem_piFinset.1 ht i)⟩)
    simp only [hH, kirbyTerm]
    rw [prod_eq_zero (mem_univ (κ.symm i)) (by simp [hi, qNat_zero]), zero_mul]

/-- The square of `η` times a power of `ω - 1` is integral. -/
theorem isIntegral_so3Eta_mul_pow (hp : p.Prime) (hp2 : p ≠ 2)
    (hω : IsPrimitiveRoot (ω : ℂ) p) :
    IsIntegral ℤ (so3Eta p ω * ((ω : ℂ) - 1) ^ ((p - 3) / 2)) := by
  obtain ⟨u, hu⟩ := exists_units_natCast_eq_sub_one_pow hp hω
  set π : ℂ := (ω : ℂ) - 1 with hπ
  have hπ0 : π ≠ 0 := sub_ne_zero.2 (hω.ne_one hp.one_lt)
  set uv : integralClosure ℤ ℂ := ((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ)
  have hui : ((u : integralClosure ℤ ℂ) : ℂ) * (uv : ℂ) = 1 :=
    congrArg Subtype.val (Units.mul_inv u)
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 3 := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
    have := hp.two_le
    exact ⟨j - 1, by omega⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hωi : IsIntegral ℤ (ω : ℂ) := hω.isIntegral hp.pos
  refine IsIntegral.of_pow zero_lt_two ?_
  have e : (so3Eta p ω * π ^ ((p - 3) / 2)) ^ 2 =
      -((((ω : ℂ) + 1) * ((ω : ℂ) ^ 2 + 1) * ((ω⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (uv : ℂ)) := by
    have hpu : (p : ℂ) * (uv : ℂ) = π ^ (2 * h) * π ^ 2 := by
      rw [hu, mul_assoc, hui, mul_one, ← pow_add]
      congr 1
      omega
    rw [show (p - 3) / 2 = h by omega, mul_pow, so3Eta, div_pow, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast,
      Units.val_inv_eq_inv_val]
    have hω0 := ω.ne_zero
    field_simp
    rw [← pow_mul, mul_comm h 2]
    linear_combination (((ω : ℂ) + 1) * ((ω : ℂ) ^ 2 + 1)) ^ 2 * hpu
  rw [e]
  exact ((((hωi.add isIntegral_one).mul ((hωi.pow 2).add isIntegral_one)).mul
    ((show IsIntegral ℤ ((ω⁻¹ : ℂˣ) : ℂ) by
      rw [Units.val_inv_eq_inv_val]; exact hω.inv.isIntegral hp.pos).pow 2)).pow 2 |>.mul
        uv.2).neg

/-- **Integrality.** For a diagram of a framed link with nonzero linking determinant, an odd
prime `p` and `z` with `z ^ 4` a primitive `p`-th root of unity, such as a primitive root of order
`2 p` or `4 p`, the surgery ratio in the colours of odd dimension at `z` lies in `ℤ[z ^ 4]`. -/
theorem RepresentsFramed.oddColourValue_mem_adjoin (hD : D.RepresentsFramed L)
    (h0 : L.linkingMatrix.det ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) {z : ℂˣ}
    (hζ : IsPrimitiveRoot ((z : ℂ) ^ 4) p) :
    D.oddColourValue p z ∈ Algebra.adjoin ℤ ({(z : ℂ) ^ 4} : Set ℂ) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd := hp.odd_of_ne_two hp2
  -- a root of order `p` with the fourth power of `z`
  obtain ⟨l, hl⟩ : ∃ l, p ∣ 4 * l + (p - 1) := by
    obtain ⟨j, hj⟩ := hodd
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨3 * t + 1, 4, by omega⟩
    · exact ⟨t + 1, 2, by omega⟩
  set ω : ℂˣ := (z ^ 4) ^ l with hωdef
  have hω : IsPrimitiveRoot (ω : ℂ) p := by
    rw [hωdef, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    refine hζ.pow_of_coprime l ((hp.coprime_iff_not_dvd.2 fun hd => ?_).symm)
    have h1 : p ∣ p - 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left hd 4)).1 hl
    have := Nat.le_of_dvd (by omega) h1
    omega
  have hω4 : ω ^ 4 = z ^ 4 := Units.ext (by
    obtain ⟨c, hc⟩ := hl
    rw [hωdef, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    calc (((z : ℂ) ^ 4) ^ l) ^ 4 = ((z : ℂ) ^ 4) ^ (4 * l + (p - 1) + 1) * 1 := by
          rw [mul_one, show 4 * l + (p - 1) + 1 = l * 4 + p by omega, pow_add,
            hζ.pow_eq_one, mul_one, pow_mul]
      _ = (z : ℂ) ^ 4 := by
          rw [hc, pow_succ, pow_mul, hζ.pow_eq_one, one_pow, one_mul, mul_one])
  set a : ℂˣ := -ω
  have ha : IsPrimitiveRoot (a : ℂ) (2 * p) := by
    rw [IsPrimitiveRoot.iff_orderOf, Units.val_neg, ← neg_one_mul,
      (Commute.all (-1 : ℂ) (ω : ℂ)).orderOf_mul_eq_mul_orderOf_of_coprime,
      ← hω.eq_orderOf, orderOf_neg_one, ringChar.eq_zero, if_neg two_ne_zero.symm]
    rw [← hω.eq_orderOf, orderOf_neg_one, ringChar.eq_zero, if_neg two_ne_zero.symm]
    exact Nat.coprime_two_left.2 hodd
  have ha4 : a ^ 4 = ω ^ 4 := Even.neg_pow (by decide) ω
  rw [← oddColourValue_congr D p hω4]
  -- the two curls
  have hcurl := so3Eta_sq_mul_curls hp3 hodd ha
  rw [bracketEval_evenKirbyBracket_congr _ _ ha4, bracketEval_evenKirbyBracket_congr _ _ ha4,
    show so3Eta p a = so3Eta p ω by simp [a, so3Eta, Units.val_neg]] at hcurl
  set η := so3Eta p ω
  set π : ℂ := (ω : ℂ) - 1
  set S := fun E : LinkDiagram => bracketEval ω (E.evenKirbyBracket p)
  have hint : ∀ n : ℕ, IsIntegral ℤ (n : ℂ) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (n : ℤ))
  have hωi : IsIntegral ℤ (ω : ℂ) := hω.isIntegral hp.pos
  have hS : ∀ E, IsIntegral ℤ (S E) := fun E => isIntegral_bracketEval hp.ne_zero hω _
  have hηπ := isIntegral_so3Eta_mul_pow hp hp2 hω
  have htwo : ∀ {E : LinkDiagram} {L' : SpatialFramedLink}, E.RepresentsFramed L' →
      IsIntegral ℤ ((2 * η) ^ E.numComponents * S E) := fun hE => by
    obtain ⟨W, hW, hE'⟩ := hE.exists_two_pow_mul_evenKirbyBracket_eq hp hp2 hω
    rw [mul_pow, mul_comm ((2 : ℂ) ^ _) (η ^ _), mul_assoc, hE', ← mul_assoc,
      mul_comm _ ((p - 3) / 2), pow_mul, ← mul_pow]
    exact (hηπ.pow _).mul hW
  have hpη : IsIntegral ℤ ((p : ℂ) * η) := by
    have e : (p : ℂ) * η =
        ((ω : ℂ) ^ 2 - ((ω⁻¹ : ℂˣ) : ℂ) ^ 2) * -(Complex.I * (Real.sqrt p : ℂ)) := by
      have hs : (Real.sqrt p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast hp.pos))
      have hs2 : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
      simp only [η, so3Eta, Units.val_inv_eq_inv_val, inv_pow]
      rw [← hs2]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e]
    refine ((hωi.pow 2).sub (IsIntegral.pow ?_ 2)).mul (IsIntegral.neg ?_)
    · rw [Units.val_inv_eq_inv_val]
      exact hω.inv.isIntegral hp.pos
    refine IsIntegral.of_pow zero_lt_two ?_
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast, neg_one_mul]
    exact (hint p).neg
  obtain ⟨⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩⟩ :
      (∃ L', curl.RepresentsFramed L') ∧ ∃ L', curl.mirror.RepresentsFramed L' :=
    ⟨⟨_, KnotExample.curl_representsFramed_plusUnknot⟩,
      ⟨_, KnotExample.curlMirror_representsFramed_twistedUnknot⟩⟩
  have hc1 : curl.numComponents = 1 := by decide +kernel
  have hc2 : curl.mirror.numComponents = 1 := by decide +kernel
  have hn : D.numComponents = D.positiveIndex + D.negativeIndex := by
    obtain ⟨κ, -⟩ := hD.exists_componentEquiv
    rw [← UnorientedDiagram.card_component_eq_numComponents, hD.indices_eq_inertia.1,
      hD.indices_eq_inertia.2, (IntegralForm.sign_det L.isSymm_linkingMatrix h0).1]
    exact Fintype.card_congr κ
  set i₁ := D.positiveIndex
  set i₂ := D.negativeIndex
  set X := D.oddColourValue p ω
  have hX : X = η ^ D.numComponents * S D * ((η * S curl.mirror) ^ i₁ * (η * S curl) ^ i₂) := by
    have hη0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hcurl)
    have hb := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hcurl)
    have hb' := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one hcurl)
    simp only [X, oddColourValue, S, hn]
    set b := bracketEval ω (curl.evenKirbyBracket p)
    set b' := bracketEval ω (curl.mirror.evenKirbyBracket p)
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hb'))]
    calc bracketEval ω (D.evenKirbyBracket p)
        = bracketEval ω (D.evenKirbyBracket p) * (η * b * (η * b')) ^ (i₁ + i₂) := by
          rw [hcurl, one_pow, mul_one]
      _ = _ := by ring
  set N := D.numComponents
  have h2X : IsIntegral ℤ ((2 : ℂ) ^ (N + i₁ + i₂) * X) := by
    have e : (2 : ℂ) ^ (N + i₁ + i₂) * X = (2 * η) ^ N * S D *
        (((2 * η) ^ curl.mirror.numComponents * S curl.mirror) ^ i₁ *
          ((2 * η) ^ curl.numComponents * S curl) ^ i₂) := by
      rw [hX, hc1, hc2]
      ring
    rw [e]
    exact (htwo hD).mul (((htwo hL₂).pow _).mul ((htwo hL₁).pow _))
  have hpX : IsIntegral ℤ ((p : ℂ) ^ (N + i₁ + i₂) * X) := by
    have e : (p : ℂ) ^ (N + i₁ + i₂) * X = (p * η) ^ N * S D *
        ((p * η * S curl.mirror) ^ i₁ * (p * η * S curl) ^ i₂) := by
      rw [hX]
      ring
    rw [e]
    exact ((hpη.pow _).mul (hS _)).mul (((hpη.mul (hS _)).pow _).mul ((hpη.mul (hS _)).pow _))
  obtain ⟨s, t, hst⟩ : ∃ s t : ℤ, s * (2 ^ (N + i₁ + i₂)) + t * (p : ℤ) ^ (N + i₁ + i₂) = 1 :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm)).pow
  have hXint : IsIntegral ℤ X := by
    have hst' : (s : ℂ) * 2 ^ (N + i₁ + i₂) + (t : ℂ) * (p : ℂ) ^ (N + i₁ + i₂) = 1 := by
      exact_mod_cast hst
    have e : X = (s : ℂ) * (2 ^ (N + i₁ + i₂) * X) + (t : ℂ) * ((p : ℂ) ^ (N + i₁ + i₂) * X) := by
      linear_combination (-X) * hst'
    rw [e]
    exact ((isIntegral_algebraMap (x := s)).mul h2X).add
      ((isIntegral_algebraMap (x := t)).mul hpX)
  -- it lies in the cyclotomic field
  refine FrobeniusSchur.mem_adjoin_int_of_isIntegral hp.pos hζ ?_ hXint
  have hωK : (ω : ℂ) ∈ IntermediateField.adjoin ℚ {(z : ℂ) ^ 4} := by
    rw [hωdef, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
  have hev : ∀ P : ℤ[T;T⁻¹], bracketEval ω P ∈ IntermediateField.adjoin ℚ {(z : ℂ) ^ 4} :=
    fun P => by
      induction P using LaurentPolynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact add_mem hf hg
      | C_mul_T n x =>
        rw [map_mul, bracketEval_T, show bracketEval ω (C x) = (x : ℂ) by simp [bracketEval]]
        exact mul_mem (intCast_mem _ _) (zpow_mem hωK _)
  exact div_mem (hev _) (mul_mem (pow_mem (hev _) _) (pow_mem (hev _) _))

end Canon.LinkDiagram
