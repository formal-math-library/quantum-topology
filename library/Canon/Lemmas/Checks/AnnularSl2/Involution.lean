/-
The involution of the sutured annular chains exchanges the two odd operators.
-/
import Canon.Lemmas.Khovanov.AnnularFiltration

/-!
# The operators `∂₋` and `∂₊^Lee` of an annular diagram

Grigsby, Licata and Wehrli decompose the Khovanov differential as `∂ = ∂₀ + ∂₋` and Lee's
deformation as `∂^Lee = ∂₀^Lee + ∂₊^Lee` by the annular grading, and let `Θ` exchange the labels
`v₊` and `v₋` of the essential circles.  This file proves their lemma on these five operators for
every annular diagram, over the complex numbers.  Its fifth statement, `Θ ∂₋ = ∂₊^Lee Θ`, gives
`KhovanovB.raiseOperator` from the Khovanov differential alone.

## Main results

* `Checks.AnnularSl2.leePhi_eq_add`: Lee's deformation is the sum of `∂₀^Lee` and
  `KhovanovB.raiseOperator`.
* `Checks.AnnularSl2.raiseOperator_tridegree`: `KhovanovB.raiseOperator` has degree `(1, 2, 2)`.
* `Checks.AnnularSl2.theta_mul_lowerOperator`: `Θ ∂₋ = ∂₊^Lee Θ`.
* `Checks.AnnularSl2.partial_relations`: the other relations of the lemma.
-/

namespace Checks.AnnularSl2

open KhovanovB Diagram CircleWeight HomogeneousPart Matrix

section Cube

open CubeCommutes CubeDegree

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- A generator with the labels of the circles of odd weight changed. -/
def flipOdd (circ : ∀ s, X → Circ s) (w : X → ℤ) (x : Σ s : Fin n → Bool, Circ s → Bool) :
    Σ s : Fin n → Bool, Circ s → Bool :=
  ⟨x.1, fun C => xor (x.2 C) (decide (Odd (circleWeight (circ x.1) w C)))⟩

omit [∀ s, Fintype (Circ s)] in
/-- Changing the labels of all circles of odd weight changes no incidence number of structure
constants of Lee type: it is a composite of changes at single points. -/
theorem cubeIncidence_flipOdd (circ : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circ s) (circ s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    (w : X → ℤ) (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    cubeIncidence circ p q m Δ (flipOdd circ w x) (flipOdd circ w y) =
      cubeIncidence circ p q m Δ x y := by
  classical
  have key : ∀ S : Finset X,
      cubeIncidence circ p q m Δ (flipOdd circ (fun a => if a ∈ S then w a else 0) x)
        (flipOdd circ (fun a => if a ∈ S then w a else 0) y) = cubeIncidence circ p q m Δ x y := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [flipOdd, circleWeight]
    | insert a S ha ih =>
      have hsum : ∀ s (C : Circ s),
          circleWeight (circ s) (fun b => if b ∈ insert a S then w b else 0) C =
            circleWeight (circ s) (fun b => if b ∈ S then w b else 0) C +
              if circ s a = C then w a else 0 := by
        intro s C
        have h1 : (if circ s a = C then w a else 0) =
            ∑ b, if b = a then (if circ s a = C then w a else 0) else 0 := by simp
        rw [h1]
        unfold circleWeight
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b = a
        · subst hb
          simp [ha]
        · simp [hb]
      by_cases hodd : Odd (w a)
      · have hflip : ∀ z : Σ s : Fin n → Bool, Circ s → Bool,
            flipOdd circ (fun b => if b ∈ insert a S then w b else 0) z =
              CubeDegree.flip circ a (flipOdd circ (fun b => if b ∈ S then w b else 0) z) := by
          rintro ⟨s, l⟩
          unfold flipOdd CubeDegree.flip
          refine congrArg (Sigma.mk s) (funext fun C => ?_)
          dsimp only
          rw [hsum]
          by_cases hC : circ s a = C
          · subst hC
            rw [Function.update_self, if_pos rfl]
            simp only [Int.odd_add, Int.not_even_iff_odd.2 hodd, iff_false, decide_not]
            exact Bool.xor_not _ _
          · rw [Function.update_of_ne (Ne.symm hC), if_neg hC, add_zero]
        rw [hflip, hflip, cubeIncidence_flip circ p q hMS m Δ hm1 hm2 hΔ1 hΔ2, ih]
      · have hflip : ∀ z : Σ s : Fin n → Bool, Circ s → Bool,
            flipOdd circ (fun b => if b ∈ insert a S then w b else 0) z =
              flipOdd circ (fun b => if b ∈ S then w b else 0) z := by
          rintro ⟨s, l⟩
          unfold flipOdd
          refine congrArg (Sigma.mk s) (funext fun C => ?_)
          dsimp only
          rw [hsum]
          by_cases hC : circ s a = C
          · simp [hC, Int.odd_add, Int.not_odd_iff_even.1 hodd]
          · rw [if_neg hC, add_zero]
        rw [hflip, hflip, ih]
  simpa using key Finset.univ

end Cube

variable (A : AnnularPD)

/-- The generator with `v₊` and `v₋` exchanged on the essential circles and the labels of the
trivial circles kept. -/
def exchange (x : EnhancedState A.toPD) : EnhancedState A.toPD :=
  ⟨x.state, fun C => xor (x.label C) (decide (A.IsEssential x.state C))⟩

/-- Exchanging twice changes nothing. -/
theorem exchange_exchange (x : EnhancedState A.toPD) : exchange A (exchange A x) = x := by
  obtain ⟨s, l⟩ := x
  refine congrArg (EnhancedState.mk s) (funext fun C : A.toPD.Circle s => ?_)
  show xor (xor (l C) (decide (A.IsEssential s C))) (decide (A.IsEssential s C)) = l C
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The involution `Θ` of the sutured annular chains. -/
def theta : Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  LinearMap.funLeft ℂ ℂ (exchange A)

/-- The involution `Θ` exchanges the labels of the essential circles of a generator. -/
theorem theta_single (x : EnhancedState A.toPD) :
    theta A (Pi.single x 1) = Pi.single (exchange A x) 1 := by
  funext y
  show (Pi.single x 1 : EnhancedState A.toPD → ℂ) (exchange A y) = _
  by_cases h : exchange A y = x
  · subst h
    rw [exchange_exchange, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    rintro rfl
    exact h (exchange_exchange A x)

/-- The two gradings of a generator as sums over the circles. -/
theorem degree_eq_sum (s : A.toPD.State) (l : A.toPD.Circle s → Bool) :
    kDegree A ⟨s, l⟩ = ∑ C, (if A.IsEssential s C then labelSign (l C) else 0) ∧
      (EnhancedState.mk s l).qDegree =
        ∑ C, labelSign (l C) + (EnhancedState.mk s l : EnhancedState A.toPD).height := by
  unfold kDegree EnhancedState.qDegree
  simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_congr rfl fun C _ => ?_, congrArg (· + _) (Finset.sum_congr rfl fun C _ => ?_)⟩
  · cases l C <;> by_cases hC : A.IsEssential s C <;> simp [hC, labelSign]
  · cases l C <;> simp [labelSign]

/-- The involution negates the annular grading `k` and keeps `j' = j - k`. -/
theorem degree_exchange (x : EnhancedState A.toPD) :
    kDegree A (exchange A x) = -kDegree A x ∧
      (exchange A x).qDegree - kDegree A (exchange A x) = x.qDegree - kDegree A x := by
  obtain ⟨s, l⟩ := x
  have hl : ∀ C : A.toPD.Circle s, labelSign (xor (l C) (decide (A.IsEssential s C))) =
      if A.IsEssential s C then -labelSign (l C) else labelSign (l C) := by
    intro C
    by_cases hC : A.IsEssential s C <;> cases l C <;> simp [hC, labelSign]
  have hk : kDegree A (exchange A ⟨s, l⟩) = -kDegree A ⟨s, l⟩ := by
    rw [exchange, (degree_eq_sum A s _).1, (degree_eq_sum A s _).1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hl]
    split_ifs <;> simp
  have hd : ∑ C : A.toPD.Circle s, labelSign (xor (l C) (decide (A.IsEssential s C))) =
      ∑ C, labelSign (l C) - 2 * kDegree A ⟨s, l⟩ := by
    rw [(degree_eq_sum A s _).1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hl]
    split_ifs <;> ring
  have hh : (exchange A ⟨s, l⟩).height = (EnhancedState.mk s l : EnhancedState A.toPD).height := rfl
  refine ⟨hk, ?_⟩
  rw [hk, (degree_eq_sum A s l).2, show (exchange A ⟨s, l⟩).qDegree = _ from
    (degree_eq_sum A s _).2, hd, ← hh]
  unfold exchange
  ring

/-- The involution leaves the incidence numbers of Lee's cube unchanged. -/
theorem planarLeeCube_exchange (x y : EnhancedState A.toPD) :
    planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD (exchange A x))
        (EnhancedState.equivSigma A.toPD (exchange A y)) =
      planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
        (EnhancedState.equivSigma A.toPD y) := by
  have hx : ∀ z : EnhancedState A.toPD, EnhancedState.equivSigma A.toPD (exchange A z) =
      flipOdd A.toPD.circleOf A.arcSign (EnhancedState.equivSigma A.toPD z) := by
    rintro ⟨s, l⟩
    refine congrArg (Sigma.mk s) (funext fun C : A.toPD.Circle s => congrArg (xor (l C)) ?_)
    show _ = decide (Odd (circleWeight (A.toPD.circleOf s) A.arcSign C))
    rw [isAnnularWeight_arcSign A s C]
    by_cases hC : A.IsEssential s C
    · rcases neg_one_pow_eq_or ℤ (A.innerEssentialCircles s C).card with h | h <;>
        simp [hC, AnnularPD.circleSign, h]
    · simp [hC]
  rw [hx, hx]
  exact cubeIncidence_flipOdd _ _ _ (mergeOrSplit_planar A.toPD.isPlanar) _ _ (by decide)
    (by decide) (by decide) (by decide) _ _ _

/-- The part `∂₀^Lee` of Lee's deformation that keeps the annular grading. -/
def leeZero : Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  kComponent ℂ phiMulCoeff phiComulCoeff A 0

/-- The entries of a component. -/
theorem kComponent_single (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ) (x y : EnhancedState A.toPD) :
    kComponent ℂ m Δ A r (Pi.single x 1) y =
      if kDegree A y = kDegree A x + r then (cubeIncidence m Δ A.toPD x y : ℂ) else 0 := by
  rw [kComponent, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  rfl

/-- The two gradings of an entry of Lee's cube. -/
theorem degree_of_planarLeeCube_ne_zero {x y : EnhancedState A.toPD}
    (h : planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
      (EnhancedState.equivSigma A.toPD y) ≠ 0) :
    (y.qDegree = x.qDegree ∧ kDegree A y = kDegree A x) ∨
      (y.qDegree = x.qDegree ∧ kDegree A y = kDegree A x - 2) ∨
      (y.qDegree = x.qDegree + 4 ∧ kDegree A y = kDegree A x) ∨
      (y.qDegree = x.qDegree + 4 ∧ kDegree A y = kDegree A x + 2) := by
  have hw := isAnnularWeight_arcSign A
  have h' := (isLeeCube_planar A.toPD A.arcSign hw.abs_le).degree_mem _ _ h
  simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub, hw.kDegree_eq, ← qDegree_eq_cube] at h'
  omega

/-- **Lee's deformation** is the sum of its part of annular degree `0` and of
`KhovanovB.raiseOperator`. -/
theorem leePhi_eq_add (x y : EnhancedState A.toPD) :
    ((leePhi A.toPD (Pi.single x 1) y : ℚ) : ℂ) =
      leeZero A (Pi.single x 1) y + raiseOperator A (Pi.single x 1) y := by
  rw [leeZero, raiseOperator, kComponent_single, kComponent_single, leePhi,
    Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  show (((cubeIncidence phiMulCoeff phiComulCoeff A.toPD x y : ℤ) : ℚ) : ℂ) = _
  rw [Rat.cast_intCast, cubeIncidence_phi_eq]
  by_cases h : planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
      (EnhancedState.equivSigma A.toPD y) = 0
  · simp [h]
  · rcases degree_of_planarLeeCube_ne_zero A h with h | h | h | h <;> simp [h]

/-- The operator `∂₊^Lee` has degree `(1, 2, 2)` and `∂₀^Lee` has degree `(1, 4, 0)` in the gradings
`(i, j', k)` with `j' = j - k`. -/
theorem raiseOperator_tridegree (x y : EnhancedState A.toPD) :
    (raiseOperator A (Pi.single x 1) y ≠ 0 → y.height = x.height + 1 ∧
      y.qDegree - kDegree A y = x.qDegree - kDegree A x + 2 ∧ kDegree A y = kDegree A x + 2) ∧
    (leeZero A (Pi.single x 1) y ≠ 0 → y.height = x.height + 1 ∧
      y.qDegree - kDegree A y = x.qDegree - kDegree A x + 4 ∧ kDegree A y = kDegree A x) := by
  simp only [leeZero, raiseOperator, kComponent_single, cubeIncidence_phi_eq]
  by_cases h : planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
      (EnhancedState.equivSigma A.toPD y) = 0
  · simp [h]
  · have h' := degree_of_planarLeeCube_ne_zero A h
    obtain ⟨c, hc, hy, -⟩ := CubeDegree.exists_of_cubeIncidence_ne_zero _ _ _ _ _ h
    have hh : y.height = x.height + 1 := CubeDegree.height_of_update hc hy
    refine ⟨fun hne => ⟨hh, ?_⟩, fun hne => ⟨hh, ?_⟩⟩ <;> split_ifs at hne <;>
      first | exact absurd Int.cast_zero hne | exact absurd rfl hne | omega

/-- The entries of the four parts at two generators with exchanged labels. -/
theorem kComponent_exchange (x y : EnhancedState A.toPD) :
    annularDifferential ℂ A (Pi.single (exchange A x) 1) (exchange A y) =
        annularDifferential ℂ A (Pi.single x 1) y ∧
      leeZero A (Pi.single (exchange A x) 1) (exchange A y) = leeZero A (Pi.single x 1) y ∧
      raiseOperator A (Pi.single (exchange A x) 1) (exchange A y) =
        lowerOperator A (Pi.single x 1) y := by
  have hx := degree_exchange A x
  have hy := degree_exchange A y
  simp only [annularDifferential, leeZero, raiseOperator, lowerOperator, kComponent_single,
    cubeIncidence_mul_eq, cubeIncidence_phi_eq, planarLeeCube_exchange]
  by_cases h : planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
      (EnhancedState.equivSigma A.toPD y) = 0
  · simp [h]
  · have h' := degree_of_planarLeeCube_ne_zero A h
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

/-- An operator whose entries are those of another at exchanged labels. -/
theorem theta_mul_eq {S T : Module.End ℂ (EnhancedState A.toPD → ℂ)}
    (h : ∀ x y, T (Pi.single (exchange A x) 1) (exchange A y) = S (Pi.single x 1) y) :
    theta A * S = T * theta A := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
  show S (Pi.single x 1) (exchange A y) = T (theta A (Pi.single x 1)) y
  rw [theta_single, ← h, exchange_exchange]

/-- **The involution exchanges the two odd operators**: `Θ ∂₋ = ∂₊^Lee Θ`, so that
`KhovanovB.raiseOperator` is the conjugate of the part of the Khovanov differential that lowers the
annular grading. -/
theorem theta_mul_lowerOperator :
    theta A * lowerOperator A = raiseOperator A * theta A ∧
      raiseOperator A = theta A * lowerOperator A * theta A := by
  have h := theta_mul_eq A fun x y => (kComponent_exchange A x y).2.2
  have h2 : theta A * theta A = 1 := LinearMap.ext fun v => funext fun x =>
    congrArg v (exchange_exchange A x)
  refine ⟨h, ?_⟩
  rw [h, mul_assoc, h2, mul_one]

/-- The matrix of `∂₀^Lee` is a part of Lee's matrix. -/
theorem leeZero_eq : leeZero A = chainHom ℂ A.toPD
    (part (biDeg A.toPD.circleOf A.arcSign) (4, 0) (planarLeeCube A.toPD))ᵀ := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
  show leeZero A (Pi.single x 1) y = chainHom ℂ A.toPD _ (Pi.single x 1) y
  rw [leeZero, kComponent_single, chainHom_transpose, Matrix.vecMulLinear_apply,
    Matrix.single_one_vecMul]
  show _ = ((part (biDeg A.toPD.circleOf A.arcSign) (4, 0) (planarLeeCube A.toPD)
    (EnhancedState.equivSigma A.toPD x) (EnhancedState.equivSigma A.toPD y) : ℤ) : ℂ)
  simp only [part_apply, biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero,
    (isAnnularWeight_arcSign A).kDegree_eq, ← qDegree_eq_cube, cubeIncidence_phi_eq]
  by_cases h : planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
      (EnhancedState.equivSigma A.toPD y) = 0
  · simp [h]
  · have h' := degree_of_planarLeeCube_ne_zero A h
    split_ifs <;> first | rfl | exact Int.cast_zero.symm | (exfalso; omega)

/-- **The lemma of Grigsby, Licata and Wehrli on the parts of the two differentials.**  The other
relations among `∂₀`, `∂₋`, `∂₀^Lee`, `∂₊^Lee` and `Θ`, in their order. -/
theorem partial_relations :
    (annularDifferential ℂ A * annularDifferential ℂ A = 0 ∧ leeZero A * leeZero A = 0) ∧
    (lowerOperator A * lowerOperator A = 0 ∧ raiseOperator A * raiseOperator A = 0) ∧
    theta A * annularDifferential ℂ A = annularDifferential ℂ A * theta A ∧
    theta A * leeZero A = leeZero A * theta A ∧
    lowerOperator A * annularDifferential ℂ A + annularDifferential ℂ A * lowerOperator A = 0 ∧
    raiseOperator A * leeZero A + leeZero A * raiseOperator A = 0 ∧
    raiseOperator A * annularDifferential ℂ A + annularDifferential ℂ A * raiseOperator A = 0 ∧
    lowerOperator A * leeZero A + leeZero A * lowerOperator A = 0 ∧
    annularDifferential ℂ A * leeZero A + leeZero A * annularDifferential ℂ A +
      lowerOperator A * raiseOperator A + raiseOperator A * lowerOperator A = 0 := by
  have r := annular_currentRelations ℂ (isAnnularWeight_arcSign A)
  rw [← leeZero_eq] at r
  refine ⟨⟨r.d₀_d₀, r.leeZero_leeZero⟩, ⟨r.dMinus_dMinus, r.leePlus_leePlus⟩,
    theta_mul_eq A fun x y => (kComponent_exchange A x y).1,
    theta_mul_eq A fun x y => (kComponent_exchange A x y).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (add_comm _ _).trans r.d₀_dMinus
  · exact (add_comm _ _).trans r.leeZero_leePlus
  · exact (add_comm _ _).trans r.d₀_leePlus
  · exact (add_comm _ _).trans r.leeZero_dMinus
  · rw [← r.leePlus_dMinus]
    unfold lowerOperator raiseOperator
    abel

end Checks.AnnularSl2
