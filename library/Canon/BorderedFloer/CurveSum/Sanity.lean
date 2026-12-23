import Canon.BorderedFloer.CurveSum
import Canon.BorderedFloer.DecoratedCurve.Sanity
import Canon.Lemmas.BorderedFloer.CurveSum.Models
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Parallel
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for sums of parallel curves
-/

namespace BorderedFloer.CurveSumTest

noncomputable section

open CurveSumModel PuncturedTorus CurveUniqueness

/-- Law. The sum read on its own curve: an isomorphism of local systems carries the automorphism of
each summand to that of the sum, inverted for a summand that runs the other way. -/
theorem isDirectSum_iff {ι : Type*} [DecidableEq ι] {C : ι → DecoratedCurve} {c : DecoratedCurve} :
    DecoratedCurve.IsDirectSum C c ↔
      ∃ e : ((i : ι) → Fin (C i).rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c.rank → ZMod 2), ∀ i,
        (IsRegularlyHomotopic (C i).curve c.curve ∧ ∀ v,
          e (Pi.single i ((C i).monodromy.val.mulVec v)) =
            c.monodromy.val.mulVec (e (Pi.single i v))) ∨
        (IsRegularlyHomotopic (C i).curve (fun t => c.curve (-t)) ∧ ∀ v,
          e (Pi.single i ((C i).monodromy.val.mulVec v)) =
            (c.monodromy⁻¹).val.mulVec (e (Pi.single i v))) := by
  refine ⟨?_, fun ⟨e, he⟩ => ?_⟩
  swap
  · have key : ∀ i, ∃ A, (C i).HasMonodromyAlong c.curve A ∧
        ∀ v, e (Pi.single i (A.val.mulVec v)) = c.monodromy.val.mulVec (e (Pi.single i v)) := by
      intro i
      obtain ⟨h, hv⟩ | ⟨h, hv⟩ := he i
      · exact ⟨_, Or.inl ⟨h, rfl⟩, hv⟩
      · refine ⟨_, Or.inr ⟨h, rfl⟩, fun v => ?_⟩
        have h' := hv ((C i).monodromy⁻¹.val.mulVec v)
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec] at h'
        rw [h', Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
    choose A hA hAe using key
    exact ⟨c.curve, c.isImmersed, A, c.monodromy, e, hA,
      Or.inl ⟨isRegularlyHomotopic_refl c.isImmersed, rfl⟩, hAe⟩
  rintro ⟨γ, -, A, B, e, hC, hc, he⟩
  have he' : ∀ i v, e (Pi.single i ((A i)⁻¹.val.mulVec v)) =
      B⁻¹.val.mulVec (e (Pi.single i v)) := fun i v => by
    have h := he i ((A i)⁻¹.val.mulVec v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    rw [h, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  have hrev : ∀ γ γ', IsRegularlyHomotopic γ (fun t => γ' (-t)) →
      IsRegularlyHomotopic γ' (fun t => γ (-t)) := fun γ γ' h => by
    simpa using DecoratedCurveTest.isRegularlyHomotopic_symm
      (DecoratedCurveTest.isRegularlyHomotopic_reverse h)
  refine ⟨e, fun i => ?_⟩
  obtain ⟨hi, hA⟩ | ⟨hi, hA⟩ := hC i <;> obtain ⟨hc, rfl⟩ | ⟨hc, rfl⟩ := hc
  · exact Or.inl ⟨DecoratedCurveTest.isRegularlyHomotopic_trans hi
      (DecoratedCurveTest.isRegularlyHomotopic_symm hc), by simpa [hA] using he i⟩
  · exact Or.inr ⟨DecoratedCurveTest.isRegularlyHomotopic_trans hi (hrev _ _ hc),
      by simpa [hA] using he i⟩
  · exact Or.inr ⟨DecoratedCurveTest.isRegularlyHomotopic_trans hi
      (DecoratedCurveTest.isRegularlyHomotopic_reverse
        (DecoratedCurveTest.isRegularlyHomotopic_symm hc)), by simpa [hA] using he' i⟩
  · exact Or.inl ⟨DecoratedCurveTest.isRegularlyHomotopic_trans hi
      (DecoratedCurveTest.isRegularlyHomotopic_symm hc), by simpa [hA] using he' i⟩

/-- Law. The dimensions of the summands add up to that of the sum. -/
theorem rank_eq_sum : ∀ (n : ℕ) (C : Fin n → DecoratedCurve) (c : DecoratedCurve),
    DecoratedCurve.IsDirectSum C c → c.rank = ∑ i, (C i).rank := by
  rintro n C c ⟨-, -, -, -, e, -⟩
  have := e.finrank_eq
  simp [Module.finrank_pi_fintype] at this
  exact this.symm

/-- The empty collection sums to no decorated curve. -/
theorem empty_not_isDirectSum (C : Fin 0 → DecoratedCurve) (c : DecoratedCurve) :
    ¬ DecoratedCurve.IsDirectSum C c := fun h =>
  c.rank_pos.ne' ((rank_eq_sum 0 C c h).trans (by simp))

/-- A curve is the sum of itself. -/
theorem isDirectSum_single (c : DecoratedCurve) :
    DecoratedCurve.IsDirectSum (fun _ : Fin 1 => c) c := by
  refine isDirectSum_iff.2
    ⟨LinearEquiv.funUnique (Fin 1) (ZMod 2) (Fin c.rank → ZMod 2), fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Or.inl ⟨isRegularlyHomotopic_refl c.isImmersed, fun v => by simp⟩

/-- The source's case: two local systems `A` and `B` on one curve give the block sum of `A` and
`B` on it. -/
theorem isDirectSum_pair : ∀ (c : DecoratedCurve) (n : Fin 2 → ℕ) (hn : ∀ i, 0 < n i)
    (A : ∀ i, GL (Fin (n i)) (ZMod 2)) (C : GL (Fin (n 0 + n 1)) (ZMod 2)),
    (C : Matrix _ _ (ZMod 2)) = (Matrix.fromBlocks (A 0).val 0 0 (A 1).val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm →
      DecoratedCurve.IsDirectSum
        (fun i => ⟨c.curve, n i, A i, hn i, c.isImmersed⟩)
        ⟨c.curve, n 0 + n 1, C, Nat.add_pos_left (hn 0) _, c.isImmersed⟩ := by
  intro c n hn A C hC
  let e : ((i : Fin 2) → Fin (n i) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n 0 + n 1) → ZMod 2) :=
    { toFun := fun f => Fin.append (f 0) (f 1)
      invFun := fun g => Fin.cons (fun a => g (Fin.castAdd _ a))
        (Fin.cons (fun a => g (Fin.natAdd _ a)) fun i => i.elim0)
      map_add' := fun f g => by
        funext x
        refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;> simp
      map_smul' := fun r f => by
        funext x
        refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;> simp
      left_inv := fun f => by
        funext i
        fin_cases i <;> funext a <;> simp
      right_inv := fun g => by
        funext x
        refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;> simp }
  refine isDirectSum_iff.2
    ⟨e, fun i => Or.inl ⟨isRegularlyHomotopic_refl c.isImmersed, fun v => ?_⟩⟩
  funext x
  fin_cases i <;> refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;>
    simp [e, hC, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- The source's merging of parallel curves: a curve regularly homotopic to `c`, with the local
system of `c`, sums to `c`. -/
theorem isDirectSum_of_isRegularlyHomotopic (c d : DecoratedCurve)
    (h : IsRegularlyHomotopic d.curve c.curve)
    (f : (Fin d.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c.rank → ZMod 2))
    (hf : ∀ v, f (d.monodromy.val.mulVec v) = c.monodromy.val.mulVec (f v)) :
    DecoratedCurve.IsDirectSum (fun _ : Fin 1 => d) c := by
  refine isDirectSum_iff.2
    ⟨(LinearEquiv.funUnique (Fin 1) (ZMod 2) (Fin d.rank → ZMod 2)).trans f, fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Or.inl ⟨h, fun v => by simpa using hf v⟩

/-- The horizontal lines at two heights are parallel, different curves. -/
theorem lower_isDirectSum (n : ℕ) (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) :
    DecoratedCurve.IsDirectSum (fun _ : Fin 1 => lowerHorizontal n hn Φ) (horizontal n hn Φ) :=
  isDirectSum_of_isRegularlyHomotopic _ _ lower_isRegularlyHomotopic (LinearEquiv.refl _ _)
    fun _ => rfl

/-- Law. Local systems count up to isomorphism: the sum may be conjugated. -/
theorem isDirectSum_conj {ι : Type} [DecidableEq ι] {C : ι → DecoratedCurve} {c : DecoratedCurve}
    (h : DecoratedCurve.IsDirectSum C c) (P : GL (Fin c.rank) (ZMod 2)) :
    DecoratedCurve.IsDirectSum C { c with monodromy := P * c.monodromy * P⁻¹ } := by
  obtain ⟨e, he⟩ := isDirectSum_iff.1 h
  refine isDirectSum_iff.2
    ⟨e.trans (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv, fun i => ?_⟩
  refine (he i).imp (fun h => ⟨h.1, fun v => ?_⟩) fun h => ⟨h.1, fun v => ?_⟩
  all_goals
    show P.val.mulVec (e _) = Matrix.mulVec _ (P.val.mulVec (e _))
    rw [h.2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [← Units.val_mul]
    congr 2
    group

/-- Law. Reversing any curve and inverting its automorphism gives a summand that is all of it. -/
theorem isDirectSum_reversed (c : DecoratedCurve) :
    DecoratedCurve.IsDirectSum (fun _ : Fin 1 => reversed c) c := by
  refine isDirectSum_iff.2
    ⟨LinearEquiv.funUnique (Fin 1) (ZMod 2) (Fin c.rank → ZMod 2), fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Or.inr ⟨isRegularlyHomotopic_refl (reversed c).isImmersed, fun v =>
    (Pi.single_eq_same (M := fun _ : Fin 1 => Fin c.rank → ZMod 2) 0 _).trans
      (congrArg (c.monodromy⁻¹).val.mulVec
        (Pi.single_eq_same (M := fun _ : Fin 1 => Fin c.rank → ZMod 2) 0 v).symm)⟩

/-- The source orients parallel curves consistently: a curve and another run the other way sum to
the curve with the sum of the two local systems. -/
theorem mixed_isDirectSum :
    DecoratedCurve.IsDirectSum
      ![horizontal 1 one_pos 1, reversed (horizontal 1 one_pos 1)] (horizontal 2 two_pos 1) := by
  let e : ((i : Fin 2) → Fin ((![horizontal 1 one_pos 1,
      reversed (horizontal 1 one_pos 1)] : Fin 2 → DecoratedCurve) i).rank → ZMod 2) ≃ₗ[ZMod 2]
        (Fin 2 → ZMod 2) :=
    { toFun := fun f => ![f 0 ⟨0, one_pos⟩, f 1 ⟨0, one_pos⟩]
      invFun := fun g => Fin.cons (fun _ => g 0) (Fin.cons (fun _ => g 1) fun i => i.elim0)
      map_add' := fun f g => by ext i; fin_cases i <;> rfl
      map_smul' := fun r f => by ext i; fin_cases i <;> rfl
      left_inv := fun f => by
        funext i
        fin_cases i <;> exact funext fun a => congrArg (f _) (Fin.ext (by
          have := a.isLt; change a.val < 1 at this; simp; omega))
      right_inv := fun g => by ext i; fin_cases i <;> rfl }
  refine isDirectSum_iff.2 ⟨e, fun i => ?_⟩
  fin_cases i
  · refine Or.inl ⟨isRegularlyHomotopic_refl (horizontal 1 one_pos 1).isImmersed, fun v => ?_⟩
    exact (congrArg (fun w => e (Pi.single _ w)) (Matrix.one_mulVec v)).trans
      (Matrix.one_mulVec _).symm
  · refine Or.inr ⟨isRegularlyHomotopic_refl (reversed (horizontal 1 one_pos 1)).isImmersed,
      fun v => ?_⟩
    change _ = ((1 : GL (Fin 2) (ZMod 2))⁻¹).val.mulVec _
    rw [inv_one]
    refine Eq.trans (congrArg (fun w => e (Pi.single _ w)) ?_) (Matrix.one_mulVec _).symm
    change ((1 : GL (Fin 1) (ZMod 2))⁻¹).val.mulVec v = v
    rw [inv_one]
    exact Matrix.one_mulVec v

/-- A curve that is not parallel is no summand. -/
theorem vertical_not_summand :
    ¬ DecoratedCurve.IsDirectSum (fun _ : Fin 1 => vertical 1 one_pos 1)
      (horizontal 1 one_pos 1) := by
  intro h
  obtain ⟨e, h⟩ := isDirectSum_iff.1 h
  obtain ⟨h, -⟩ | ⟨h, -⟩ := h 0 <;>
    simpa [vertical, horizontal, line, latticePoint, Prod.ext_iff] using
      displacement_eq (isFreelyHomotopic_of_isRegularlyHomotopic h)

/-- The curve with a kink is freely and not regularly homotopic to the horizontal line, so it is no
summand there. -/
theorem kinked_not_summand :
    ¬ DecoratedCurve.IsDirectSum (fun _ : Fin 1 => kinkedLine) (horizontal 1 one_pos 1) := by
  intro h
  obtain ⟨e, h⟩ := isDirectSum_iff.1 h
  obtain ⟨h, -⟩ | ⟨h, -⟩ := h 0
  · exact DecoratedCurveTest.kinked_not_isRegularlyHomotopic h
  · have := congrArg Prod.fst (displacement_eq (isFreelyHomotopic_of_isRegularlyHomotopic h))
    norm_num [kinkedLine, kinked, horizontal, line, latticePoint] at this

/-- The circle about the centre of the square contracts. -/
theorem centreCircle_isFreelyHomotopic :
    IsFreelyHomotopic centreCircle.curve fun _ => (1 / 2, 1 / 2) := by
  refine ⟨fun u t => (1 / 2 + (1 - u) * (Real.cos (2 * Real.pi * t) / 4),
    1 / 2 + (1 - u) * (Real.sin (2 * Real.pi * t) / 4)), 0, by fun_prop, fun u hu => ?_,
    by funext t; simp [centreCircle, circle], fun t => by simp [latticePoint]⟩
  refine ⟨⟨0, fun t => by simp [latticePoint, mul_add, Real.sin_add_two_pi,
    Real.cos_add_two_pi]⟩, fun t q he => ?_⟩
  have h2 : 1 / 2 + (1 - u) * (Real.sin (2 * Real.pi * t) / 4) = (q.2 : ℝ) := congrArg Prod.snd he
  have h3 := Real.sin_le_one (2 * Real.pi * t)
  have h4 := Real.neg_one_le_sin (2 * Real.pi * t)
  have h5 : (0 : ℝ) < q.2 := by nlinarith [hu.1, hu.2]
  have h6 : (q.2 : ℝ) < 1 := by nlinarith [hu.1, hu.2]
  have h5' : 0 < q.2 := by exact_mod_cast h5
  have h6' : q.2 < 1 := by exact_mod_cast h6
  omega

/-- A circle about the puncture moves by a translation, without ceasing to be immersed, to one that
bounds a disc in the square.  It passes the puncture, so in the punctured torus the two are not
parallel. -/
theorem punctureCircle_not_summand :
    ¬ DecoratedCurve.IsDirectSum (fun _ : Fin 1 => punctureCircle) centreCircle := by
  intro h
  obtain ⟨e, h⟩ := isDirectSum_iff.1 h
  have key : IsFreelyHomotopic punctureCircle.curve fun _ => (1 / 2, 1 / 2) := by
    obtain ⟨h, -⟩ | ⟨h, -⟩ := h 0
    · exact isFreelyHomotopic_trans (isFreelyHomotopic_of_isRegularlyHomotopic h)
        centreCircle_isFreelyHomotopic
    · exact isFreelyHomotopic_trans (isFreelyHomotopic_of_isRegularlyHomotopic h)
        (isFreelyHomotopic_reverse centreCircle_isFreelyHomotopic)
  rw [show punctureCircle.curve = DecoratedCurveTest.aroundPuncture from
    funext fun t => by simp [punctureCircle, circle, DecoratedCurveTest.aroundPuncture]] at key
  exact DecoratedCurveTest.aroundPuncture_not_nullHomotopic _ key

/-- A vector placed on the one summand. -/
theorem single_apply (u : Fin 3 → ZMod 2) :
    (Pi.single 0 u : (_ : Fin 1) → Fin 3 → ZMod 2) 0 = u :=
  Pi.single_eq_same (M := fun _ : Fin 1 => Fin 3 → ZMod 2) 0 u

/-- The source's reversal: the reversed curve with the inverse automorphism is a summand, and is
all of the sum. -/
theorem reversed_isDirectSum :
    DecoratedCurve.IsDirectSum (fun _ : Fin 1 => reversed (horizontal 3 (by norm_num) seven))
      (horizontal 3 (by norm_num) seven) := by
  refine isDirectSum_iff.2
    ⟨LinearEquiv.funUnique (Fin 1) (ZMod 2) (Fin 3 → ZMod 2), fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Or.inr ⟨isRegularlyHomotopic_refl
    (reversed (horizontal 3 (by norm_num) seven)).isImmersed, fun v =>
    (single_apply _).trans (congrArg (seven⁻¹).val.mulVec (single_apply v).symm)⟩

/-- The reversed curve with the automorphism not inverted is no summand. -/
theorem reversed_not_isDirectSum :
    ¬ DecoratedCurve.IsDirectSum
      (fun _ : Fin 1 => { reversed (horizontal 3 (by norm_num) seven) with monodromy := seven })
      (horizontal 3 (by norm_num) seven) := by
  intro h
  obtain ⟨e, h⟩ := isDirectSum_iff.1 h
  obtain ⟨h, -⟩ | ⟨-, h⟩ := h 0
  · have := congrArg Prod.fst (displacement_eq (isFreelyHomotopic_of_isRegularlyHomotopic h))
    norm_num [reversed, horizontal, line, latticePoint] at this
  · have key : ∀ P : Matrix (Fin 3) (Fin 3) (ZMod 2),
        P * seven.val = seven⁻¹.val * P → ∃ v, v ≠ 0 ∧ P.mulVec v = 0 := by
      decide +kernel
    let L : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      e.toLinearMap ∘ₗ LinearMap.single (ZMod 2) (fun _ : Fin 1 => Fin 3 → ZMod 2) 0
    obtain ⟨v, hv, hv'⟩ := key (LinearMap.toMatrix' L) (Matrix.toLin'.injective (by
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun v => h v))
    rw [LinearMap.toMatrix'_mulVec] at hv'
    refine hv ?_
    have h0 := (map_eq_zero_iff e e.injective).1 (show e (Pi.single 0 v) = 0 from hv')
    exact (single_apply v).symm.trans (congrFun h0 0)

/-- Law. On a curve that is not homotopic to its reverse the sum of summands running the same
way is unique up to isomorphism of local systems. -/
theorem isDirectSum_unique {ι : Type} [Fintype ι] [DecidableEq ι] (C : ι → DecoratedCurve)
    (γ : ℝ → ℝ × ℝ) (hγ : IsImmersedCurve γ) {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (A : GL (Fin n) (ZMod 2)) (A' : GL (Fin n') (ZMod 2))
    (hpar : ∀ i, ¬ IsRegularlyHomotopic (C i).curve fun t => γ (-t))
    (h : DecoratedCurve.IsDirectSum C ⟨γ, n, A, hn, hγ⟩)
    (h' : DecoratedCurve.IsDirectSum C ⟨γ, n', A', hn', hγ⟩) :
    ∃ f : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n' → ZMod 2),
      ∀ v, f (A.val.mulVec v) = A'.val.mulVec (f v) := by
  obtain ⟨e, he⟩ := isDirectSum_iff.1 h
  obtain ⟨e', he'⟩ := isDirectSum_iff.1 h'
  refine ⟨e.symm.trans e', fun v => ?_⟩
  suffices key : (e'.toLinearMap.comp e.symm.toLinearMap).comp ((Matrix.toLin' A.val).comp
      e.toLinearMap) = (Matrix.toLin' A'.val).comp e'.toLinearMap by
    simpa using LinearMap.congr_fun key (e.symm v)
  refine LinearMap.pi_ext fun i u => ?_
  obtain ⟨-, h₁⟩ := (he i).resolve_right fun h => hpar i h.1
  obtain ⟨-, h₂⟩ := (he' i).resolve_right fun h => hpar i h.1
  have h₃ : e.symm (A.val.mulVec (e (Pi.single i u))) =
      Pi.single i ((C i).monodromy.val.mulVec u) := e.symm_apply_eq.2 (h₁ u).symm
  simpa [h₃] using h₂ u

/-- Equivalent collections stay equivalent when one component is added to both. -/
theorem isEquivalent_cons (a : DecoratedCurve) {S T : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent S T) : DecoratedCurve.IsEquivalent (a ::ₘ S) (a ::ₘ T) := by
  induction h with
  | rel S T h =>
    refine Relation.EqvGen.rel _ _ ?_
    obtain ⟨U, ⟨c, c', h, rfl, rfl⟩ | ⟨c₁, c₂, c, h, rfl, rfl⟩⟩ := h
    · exact ⟨a ::ₘ U, Or.inl ⟨c, c', h, Multiset.cons_swap .., Multiset.cons_swap ..⟩⟩
    · exact ⟨a ::ₘ U, Or.inr ⟨c₁, c₂, c, h, by
        rw [Multiset.cons_swap, Multiset.cons_swap a c₂], Multiset.cons_swap ..⟩⟩
  | refl S => exact Relation.EqvGen.refl _
  | symm S T _ ih => exact ih.symm
  | trans S T V _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The automorphism of a direct sum is the one of each summand. -/
theorem apply_eq_of_single {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ} {n : ℕ}
    (A : (i : ι) → GL (Fin (k i)) (ZMod 2)) (B : GL (Fin n) (ZMod 2))
    (e : ((i : ι) → Fin (k i) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (he : ∀ i v, e (Pi.single i ((A i).val.mulVec v)) = B.val.mulVec (e (Pi.single i v)))
    (x : (i : ι) → Fin (k i) → ZMod 2) :
    e (fun i => (A i).val.mulVec (x i)) = B.val.mulVec (e x) := by
  have h : e.toLinearMap ∘ₗ LinearMap.pi (fun i => Matrix.toLin' (A i).val ∘ₗ LinearMap.proj i) =
      Matrix.toLin' B.val ∘ₗ e.toLinearMap := by
    refine LinearMap.pi_ext fun i v => ?_
    have : (fun j => (A j).val.mulVec ((Pi.single i v : (j : ι) → Fin (k j) → ZMod 2) j)) =
        Pi.single i ((A i).val.mulVec v) := by
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    exact (congrArg e this).trans (he i v)
  exact LinearMap.congr_fun h x

/-- A decorated curve that runs along `γ` is isomorphic to `γ` with its automorphism once round
`γ`. -/
theorem isIsomorphic_of_hasMonodromyAlong {c : DecoratedCurve} {γ : ℝ → ℝ × ℝ}
    (hγ : IsImmersedCurve γ) {A : GL (Fin c.rank) (ZMod 2)} (h : c.HasMonodromyAlong γ A) :
    c.IsIsomorphic ⟨γ, c.rank, A, c.rank_pos, hγ⟩ := by
  refine ⟨LinearEquiv.refl _ _, ?_⟩
  obtain ⟨h, rfl⟩ | ⟨h, rfl⟩ := h
  · exact Or.inl ⟨h, fun _ => rfl⟩
  · exact Or.inr ⟨h, fun v =>
      congrArg (fun M : GL (Fin c.rank) (ZMod 2) => M.val.mulVec v) (inv_inv c.monodromy).symm⟩

/-- The source's equivalence: a collection of parallel curves is equivalent to the single curve that
is their sum. -/
theorem isEquivalent_of_isDirectSum : ∀ (n : ℕ) (C : Fin n → DecoratedCurve) (c : DecoratedCurve),
    DecoratedCurve.IsDirectSum C c → DecoratedCurve.IsEquivalent (List.ofFn C) {c} := by
  intro n
  induction n with
  | zero =>
    rintro C c ⟨-, -, -, -, e, -⟩
    have := e.finrank_eq
    simp [Module.finrank_pi_fintype] at this
    exact absurd this.symm c.rank_pos.ne'
  | succ n ih =>
    rintro C c ⟨γ, hγ, A, B, e, hC, hc, he⟩
    have hall := apply_eq_of_single A B e he
    have hrefl := DecoratedCurveTest.isRegularlyHomotopic_refl hγ
    have hcons : (List.ofFn C : Multiset DecoratedCurve) =
        C 0 ::ₘ (List.ofFn fun i => C i.succ : Multiset DecoratedCurve) := by
      rw [List.ofFn_succ, Multiset.cons_coe]
    rw [hcons]
    have hD {a b : DecoratedCurve} (h : a.IsIsomorphic b) (U : Multiset DecoratedCurve) :
        DecoratedCurve.IsEquivalent (a ::ₘ U) (b ::ₘ U) :=
      Relation.EqvGen.rel _ _ ⟨U, Or.inl ⟨a, b, Or.inl h, rfl, rfl⟩⟩
    have hc' := DecoratedCurveTest.isIsomorphic_equivalence.symm
      (isIsomorphic_of_hasMonodromyAlong hγ hc)
    refine (hD (isIsomorphic_of_hasMonodromyAlong hγ (hC 0)) _).trans _ _ _
      (Relation.EqvGen.trans _ _ _ ?_ (hD hc' 0))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [List.ofFn_zero, Multiset.coe_nil]
      refine hD (a := ⟨γ, (C 0).rank, A 0, (C 0).rank_pos, hγ⟩)
        (b := ⟨γ, c.rank, B, c.rank_pos, hγ⟩) ⟨(LinearEquiv.piUnique (ZMod 2)
          fun i : Fin 1 => Fin (C i).rank → ZMod 2).symm.trans e,
          Or.inl ⟨hrefl, fun v => ?_⟩⟩ 0
      have hs : ∀ v : Fin (C 0).rank → ZMod 2, (LinearEquiv.piUnique (ZMod 2)
          fun i : Fin 1 => Fin (C i).rank → ZMod 2).symm v = Pi.single 0 v := fun v => by
        rw [LinearEquiv.symm_apply_eq]
        exact (Pi.single_eq_same (M := fun i : Fin 1 => Fin (C i).rank → ZMod 2) 0 v).symm
      simp only [LinearEquiv.trans_apply]
      exact (congrArg e (hs _)).trans ((he 0 v).trans
        (congrArg (fun w => B.val.mulVec (e w)) (hs v).symm))
    let k : ℕ := ∑ i : Fin n, (C i.succ).rank
    have hk : 0 < k := Finset.sum_pos (fun i _ => (C i.succ).rank_pos) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let t : ((i : Fin n) → Fin (C i.succ).rank → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype, k])
    let φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) := t.symm.trans
      ((LinearEquiv.piCongrRight fun i : Fin n =>
        (Matrix.GeneralLinearGroup.toLin (A i.succ)).toLinearEquiv).trans t)
    let Φ : GL (Fin k) (ZMod 2) := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv φ)
    have hΦ : ∀ w, Φ.val.mulVec (t w) = t fun i => (A i.succ).val.mulVec (w i) := fun w => by
      have h1 : ∀ x, Φ.val.mulVec x = φ x := fun x =>
        congrArg (fun u : LinearMap.GeneralLinearGroup (ZMod 2) (Fin k → ZMod 2) => u.val x)
          (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
            (LinearMap.GeneralLinearGroup.ofLinearEquiv φ))
      rw [h1]
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    let c' : DecoratedCurve := ⟨γ, k, Φ, hk, hγ⟩
    have htail : DecoratedCurve.IsEquivalent (List.ofFn fun i => C i.succ) {c'} := by
      refine ih _ _ ⟨γ, hγ, fun i => A i.succ, Φ, t, fun i => hC i.succ, Or.inl ⟨hrefl, rfl⟩,
        fun i v => ?_⟩
      rw [hΦ]
      congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    refine (isEquivalent_cons _ htail).trans _ _ _ (Relation.EqvGen.rel _ _ ⟨0, Or.inr
      ⟨⟨γ, (C 0).rank, A 0, (C 0).rank_pos, hγ⟩, c', ⟨γ, c.rank, B, c.rank_pos, hγ⟩, ⟨hrefl, hrefl,
        ((LinearEquiv.refl _ _).prodCongr t.symm).trans
          ((Fin.consLinearEquiv (ZMod 2) fun i => Fin (C i).rank → ZMod 2).trans e),
        fun u v => ?_⟩, rfl, rfl⟩⟩)
    have ht : t.symm (Φ.val.mulVec v) = fun i => (A i.succ).val.mulVec (t.symm v i) := by
      rw [LinearEquiv.symm_apply_eq, ← hΦ, LinearEquiv.apply_symm_apply]
    have hx : Fin.cons ((A 0).val.mulVec u) (t.symm (Φ.val.mulVec v)) =
        fun i => (A i).val.mulVec
          ((Fin.cons u (t.symm v) : (i : Fin (n + 1)) → Fin (C i).rank → ZMod 2) i) := by
      rw [ht]
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    exact (congrArg e hx).trans (hall _)

end

end BorderedFloer.CurveSumTest
