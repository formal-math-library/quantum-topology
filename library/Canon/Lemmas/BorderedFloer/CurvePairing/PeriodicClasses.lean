/-
The classes of translations with a common period as the closed runs of two words.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.LinkedClasses
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Periodic classes

A translation has a common period with the two words when some power of the first period carried
over by it is a power of the second.  Then the translated line is the first line, and the closed
runs of joined letters correspond to these classes; a value is fixed by the transport round the run
exactly when it is fixed by the transports of all common periods.

## Main definitions

* `BorderedFloer.CurvePairing.HasCommonPeriod`: a translation with a common period.
* `BorderedFloer.CurvePairing.periodicFixed`: the values fixed by all common periods.

## Main statements

* `BorderedFloer.CurvePairing.finsum_fixed_eq`: the closed runs and the periodic classes.
* `BorderedFloer.CurvePairing.finrank_morphismHomology_classes`: morphisms of two words counted by
  classes of translations.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition CurveUniqueness PuncturedTorus

variable {k k' : ℕ} {r r' : ℕ} (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)
  (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2))

/-- Some power of the first period carried over by `g` is a power of the second. -/
def HasCommonPeriod (g : FreeGroup (Fin 2)) : Prop :=
  ∃ a c : ℤ, a ≠ 0 ∧ periodWord w ^ a * g = g * periodWord w' ^ c

/-- The transport of values along given numbers of periods. -/
def periodTransport (a c : ℤ) (u : ArcSystem.Value r r') : ArcSystem.Value r r' :=
  ((Φ ^ (-a) : GL (Fin r) (ZMod 2))).1.transpose * u *
    ((Φ' ^ c : GL (Fin r') (ZMod 2))).1.transpose

/-- The values fixed by the transports of all common periods of `g`. -/
def periodicFixed (g : FreeGroup (Fin 2)) : Submodule (ZMod 2) (ArcSystem.Value r r') where
  carrier := {u | ∀ a c : ℤ, periodWord w ^ a * g = g * periodWord w' ^ c →
    periodTransport Φ Φ' a c u = u}
  zero_mem' a c _ := by simp [periodTransport]
  add_mem' hu hv a c h := by
    have hu' := hu a c h
    have hv' := hv a c h
    simp only [periodTransport] at hu' hv' ⊢
    rw [Matrix.mul_add, Matrix.add_mul, hu', hv']
  smul_mem' t u hu a c h := by
    have hu' := hu a c h
    simp only [periodTransport] at hu' ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul, hu']

variable {w w' Φ Φ'}

/-- Transports of periods add. -/
theorem periodTransport_add (a c a' c' : ℤ) (u : ArcSystem.Value r r') :
    periodTransport Φ Φ' a c (periodTransport Φ Φ' a' c' u) =
      periodTransport Φ Φ' (a + a') (c + c') u := by
  simp only [periodTransport, neg_add, zpow_add, Units.val_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Φ ^ (-a) : GL (Fin r) (ZMod 2))).1.transpose,
    ← Matrix.mul_assoc ((Φ ^ (-a') : GL (Fin r) (ZMod 2))).1.transpose]
  congr 1
  · rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Units.val_mul, ← Units.val_mul,
      ← zpow_add, ← zpow_add, add_comm]

/-- No periods transport nothing. -/
theorem periodTransport_zero (u : ArcSystem.Value r r') : periodTransport Φ Φ' 0 0 u = u := by
  simp [periodTransport]

/-- The common periods only depend on the class. -/
theorem commonPeriod_iff {g g' : FreeGroup (Fin 2)}
    (h : periodClass w w' g = periodClass w w' g') (a c : ℤ) :
    periodWord w ^ a * g = g * periodWord w' ^ c ↔
      periodWord w ^ a * g' = g' * periodWord w' ^ c := by
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := (DoubleCoset.eq _ _ _ _).1 h
  have e1 : periodWord w ^ a * (periodWord w ^ x * g * periodWord w' ^ y) =
      periodWord w ^ x * (periodWord w ^ a * g) * periodWord w' ^ y := by
    simp only [← mul_assoc, ← zpow_add, add_comm]
  have e2 : periodWord w ^ x * g * periodWord w' ^ y * periodWord w' ^ c =
      periodWord w ^ x * (g * periodWord w' ^ c) * periodWord w' ^ y := by
    simp only [mul_assoc, ← zpow_add, add_comm]
  rw [e1, e2, mul_left_inj, mul_right_inj]

/-- The fixed values only depend on the class. -/
theorem periodicFixed_eq_of_class {g g' : FreeGroup (Fin 2)}
    (h : periodClass w w' g = periodClass w w' g') :
    periodicFixed w w' Φ Φ' g = periodicFixed w w' Φ Φ' g' := by
  ext u
  exact forall_congr' fun a => forall_congr' fun c =>
    imp_congr_left (commonPeriod_iff h a c)

/-- A common period of a word that is not trivial has a shift on both sides. -/
theorem eq_zero_of_commonPeriod (hw' : IsReducedWord w') {g : FreeGroup (Fin 2)} {c : ℤ}
    (h : periodWord w ^ (0 : ℤ) * g = g * periodWord w' ^ c) : c = 0 := by
  rw [zpow_zero, one_mul, left_eq_mul] at h
  have e := vertex_add_mul_period (w := w') 0 c
  rw [h, one_mul, zero_add] at e
  have := vertex_injective hw' e
  rcases mul_eq_zero.1 this with h' | h'
  · exact h'
  · omega

variable (hw : IsReducedWord w) (hw' : IsReducedWord w')

include hw hw' in
/-- A translation with a common period takes a square of the second line to one of the first. -/
theorem exists_label_of_hasCommonPeriod {g : FreeGroup (Fin 2)} (hg : HasCommonPeriod w w' g) :
    ∃ n m, label w w' n m = g := by
  obtain ⟨a, c, ha, h⟩ := hg
  obtain ⟨a, c, ha, h⟩ : ∃ a c : ℤ, 0 < a ∧ periodWord w ^ a * g = g * periodWord w' ^ c := by
    rcases ha.lt_or_gt with h' | h'
    · refine ⟨-a, -c, by omega, ?_⟩
      rw [zpow_neg, zpow_neg, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
    · exact ⟨a, c, h', h⟩
  rcases label_or_exists_shortest (w := w) (w' := w') g with hl | hl
  · exact hl
  exfalso
  obtain ⟨n, m, s, L, hred, hH, hfirst, hlast⟩ := hl
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ a * (k + 1) by positivity)
  -- the two ways round: a period of the first line, or one of the second
  have hcomm : FreeGroup.mk (segment w n d) * FreeGroup.mk (s :: L) =
      FreeGroup.mk (s :: L) * ((vertex w' m)⁻¹ * vertex w' (m + c * (k' + 1))) := by
    rw [← inv_vertex_mul_vertex, ← hd, vertex_add_mul_period, vertex_add_mul_period, ← hH]
    have e : periodWord w ^ a * vertex w n * ((vertex w n)⁻¹ * g * vertex w' m) =
        g * (periodWord w' ^ c * vertex w' m) := by
      rw [← mul_assoc g, ← h]
      simp [mul_assoc]
    rw [mul_assoc (vertex w n)⁻¹, e]
    simp [mul_assoc]
  -- the letters after which the second line goes on
  obtain ⟨X, hX, hXr, hXh⟩ : ∃ X : List (Fin 2 × Bool),
      (vertex w' m)⁻¹ * vertex w' (m + c * (k' + 1)) = FreeGroup.mk X ∧ FreeGroup.IsReduced X ∧
      ∀ y ∈ X.head?, y = dirLetter (w' (stepIdx k' m)) ∨
        y = sideLetter (inSide (w' (stepIdx k' (m - 1)))) := by
    set z := c * (k' + 1 : ℤ)
    rcases le_total 0 z with hz | hz <;> obtain ⟨e, he⟩ := Int.le.dest hz
    · refine ⟨segment w' m e, ?_, isReduced_segment hw' m e, fun y hy => Or.inl ?_⟩
      · rw [← inv_vertex_mul_vertex, ← he, zero_add]
      · rcases e with - | e
        · simp [segment] at hy
        · simpa [segment, List.ofFn_succ, eq_comm] using hy
    · refine ⟨FreeGroup.invRev (segment w' (m + z) e), ?_, ?_, fun y hy => Or.inr ?_⟩
      · rw [← FreeGroup.inv_mk, ← inv_vertex_mul_vertex, mul_inv_rev, inv_inv, add_assoc, he,
          add_zero]
      · have h1 := FreeGroup.isReduced_toWord (x := (FreeGroup.mk (segment w' (m + z) e))⁻¹)
        rwa [FreeGroup.toWord_inv, FreeGroup.toWord_mk,
          (isReduced_segment hw' (m + z) e).reduce_eq] at h1
      · rcases e with - | e
        · simp [segment, FreeGroup.invRev] at hy
        · rw [segment, List.ofFn_succ', List.concat_eq_append] at hy
          simp [FreeGroup.invRev] at hy
          have h1 := invRev_dirLetter (w' (stepIdx k' (m + z + (e : ℤ))))
          simp [FreeGroup.invRev] at h1
          rw [← hy, h1]
          congr 4
          push_cast at he
          omega
  have hinv : ∀ x y : Fin 2 × Bool, y ≠ (x.1, !x.2) → (x.1 = y.1 → x.2 = y.2) := by decide
  have hr1 : FreeGroup.IsReduced (segment w n d ++ s :: L) := by
    refine List.isChain_append.2 ⟨isReduced_segment hw n d, hred, fun x hx y hy => hinv x y ?_⟩
    obtain rfl : s = y := by simpa using hy
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
      refine ⟨d - 1, ?_⟩
      have h0 : 0 < a * (k + 1 : ℤ) := by positivity
      omega
    rw [segment, List.ofFn_succ', List.concat_eq_append] at hx
    simp at hx
    subst hx
    intro e
    refine hfirst.2 ?_
    have h0 : stepIdx k (n + (d : ℤ)) = stepIdx k (n - 1) := by
      rw [show n + (d : ℤ) = n - 1 + a * (k + 1) by push_cast at hd; omega, stepIdx_add_mul_period]
    rw [e, ← h0]
    have key : ∀ d : ZMod 4,
        ((dirLetter d).1, !(dirLetter d).2) = sideLetter (inSide d) := by decide
    exact key _
  have hr2 : FreeGroup.IsReduced (s :: L ++ X) := by
    refine List.isChain_append.2 ⟨hred, hXr, fun x hx y hy => hinv x y fun e => ?_⟩
    obtain ⟨h1, h2⟩ := hlast x hx
    have key : ∀ d : ZMod 4, ∀ x : Fin 2 × Bool,
        (dirLetter d = (x.1, !x.2) → x = sideLetter (inSide d)) ∧
        (sideLetter (inSide d) = (x.1, !x.2) → x = dirLetter d) := by decide
    rcases hXh y hy with rfl | rfl
    · exact h1 ((key _ _).1 e)
    · exact h2 ((key _ _).2 e)
  rw [hX, FreeGroup.mul_mk, FreeGroup.mul_mk] at hcomm
  have hL := congrArg FreeGroup.toWord hcomm
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hr1.reduce_eq, hr2.reduce_eq] at hL
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
    refine ⟨d - 1, ?_⟩
    have h0 : 0 < a * (k + 1 : ℤ) := by positivity
    omega
  have hhead := congrArg List.head? hL
  simp [segment, List.ofFn_succ] at hhead
  exact hfirst.1 hhead.symm

variable (Φ Φ')

/-- The matrix of an arc as a power of the local system. -/
theorem arcMatrix_stepIdx (n : ℤ) :
    arcMatrix Φ (stepIdx k n) = Φ ^ ((n + 1) / (k + 1 : ℤ) - n / (k + 1 : ℤ)) := by
  have hp : ((k : ℤ) + 1) ≠ 0 := by omega
  have h₁ := Int.emod_nonneg n hp
  have h₂ := Int.emod_lt_of_pos n (show (0 : ℤ) < k + 1 by omega)
  have e := eq_stepIdx_add k n
  have hval : ((stepIdx k n : ℕ) : ℤ) = n % (k + 1) := by
    rw [stepIdx, Int.toNat_of_nonneg h₁]
  have hlast : ∀ i : Fin (k + 1), i = Fin.last k ↔ ((i : ℕ) : ℤ) = k := fun i => by
    rw [Fin.ext_iff, Fin.val_last]; omega
  by_cases hl : n % (k + 1 : ℤ) = k
  · rw [arcMatrix, if_pos ((hlast _).2 (hval.trans hl)),
      show n + 1 = 0 + (n / (k + 1) + 1) * (k + 1 : ℤ) by rw [add_mul]; linarith,
      Int.add_mul_ediv_right _ _ hp, Int.zero_ediv, zero_add, add_sub_cancel_left, zpow_one]
  · rw [arcMatrix, if_neg fun h => hl (hval.symm.trans ((hlast _).1 h)),
      show n + 1 = n % (k + 1) + 1 + n / (k + 1) * (k + 1 : ℤ) by linarith,
      Int.add_mul_ediv_right _ _ hp, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add,
      sub_self, zpow_zero]

/-- The transport along a run in terms of periods. -/
theorem along_runSystem (n m : ℤ) (b : Bool) (u : ArcSystem.Value r r') :
    ∀ T : ℕ, ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).along
        (stepIdx k n, stepIdx k' m, b) T u =
      periodTransport Φ Φ' ((n + T) / (k + 1 : ℤ) - n / (k + 1 : ℤ))
        ((m + T * direction b) / (k' + 1 : ℤ) - m / (k' + 1 : ℤ)) u
  | 0 => by
    simp only [Nat.cast_zero, add_zero, zero_mul, sub_self, periodTransport_zero]
    rfl
  | T + 1 => by
    show ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).transport
      (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[T] (stepIdx k n, stepIdx k' m, b))
        (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).along _ T u) = _
    rw [iterate_shift_stepIdx, along_runSystem n m b u T, transport_wordSystem, Nat.cast_succ,
      ← add_assoc]
    have e : ∀ (p q : ℤ) (v : ArcSystem.Value r r'), periodTransport Φ Φ' p q v =
        ((Φ ^ p)⁻¹ : GL (Fin r) (ZMod 2)).1.transpose * v *
          ((Φ' ^ q : GL (Fin r') (ZMod 2))).1.transpose := fun p q v => by
      rw [periodTransport, zpow_neg]
    have e2 : (if b then (arcMatrix Φ' (stepIdx k' (m + T * direction b))).1
        else ((arcMatrix Φ' (stepIdx k' (m + T * direction b) - 1))⁻¹).1) =
        ((Φ' ^ ((m + (T + 1) * direction b) / (k' + 1 : ℤ) -
          (m + T * direction b) / (k' + 1 : ℤ)) : GL (Fin r') (ZMod 2))).1 := by
      cases b
      · simp only [Bool.false_eq_true, if_false]
        rw [← stepIdx_sub_one, arcMatrix_stepIdx, sub_add_cancel, ← zpow_neg, neg_sub]
        simp only [Bool.false_eq_true, if_false, direction]
        congr 4
        ring
      · rw [arcMatrix_stepIdx]
        simp only [if_true, direction]
        congr 4
        ring
    rw [e2, arcMatrix_stepIdx, ← e, periodTransport_add]
    congr 1 <;> ring

/-- The class of a closed run. -/
def cycleClass (c : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).MatchedCycle) :
    PeriodQuotient w w' :=
  periodClass w w' (label w w'
    ((((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c).1 : ℕ)
    (((((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c).2.1 : ℕ) +
      offset (!(((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c).2.2)))

/-- All letters along a closed run are joined. -/
theorem joined_of_isCyclic {n m : ℤ} {b : Bool}
    (h : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).IsCyclic
      (stepIdx k n, stepIdx k' m, b)) (T : ℕ) :
    Joined w w' (n + T) (m + T * direction b) b :=
  (joined_iff_matched hw hw' Φ Φ' _ _ b).2 (iterate_shift_stepIdx hw hw' Φ Φ' n m b T ▸ h T)

/-- Going once round a closed run gives a common period. -/
theorem exists_period (c : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).MatchedCycle)
    (i : Fin (k + 1)) (j : Fin (k' + 1)) (b : Bool)
    (hb : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c = (i, j, b)) :
    ∃ (P : ℕ) (a q : ℤ), a ≠ 0 ∧ (P : ℤ) = a * (k + 1) ∧ (P : ℤ) * direction b = q * (k' + 1) ∧
      P = Function.minimalPeriod ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).step
        (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c) ∧
      periodWord w ^ a * label w w' (i : ℕ) ((j : ℕ) + offset (!b)) =
        label w w' (i : ℕ) ((j : ℕ) + offset (!b)) * periodWord w' ^ q := by
  have hcyc := c.2
  change ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).IsCyclic
    (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c) at hcyc
  have hij : ((i, j, b) : _ × _ × Bool) = (stepIdx k (i : ℕ), stepIdx k' (j : ℕ), b) := by
    rw [stepIdx_val, stepIdx_val]
  rw [hb, hij] at hcyc
  have hj := joined_of_isCyclic Φ Φ' hw hw' hcyc
  generalize hstep : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).step = f
  have hit := fun T => iterate_shift_stepIdx hw hw' Φ Φ' (i : ℕ) (j : ℕ) b T
  rw [show (wordSystem w hw Φ).shift (wordSystem w' hw' Φ') = f from hstep] at hit
  rw [hb, hij]
  set P := Function.minimalPeriod f
    ((stepIdx k (i : ℕ), stepIdx k' (j : ℕ), b) : Fin (k + 1) × Fin (k' + 1) × Bool)
  have hPpos : 0 < P := Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf f, orderOf_pos _, by
      show f^[orderOf f] _ = _
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  have hret := (Function.iterate_minimalPeriod (f := f)
    (x := ((stepIdx k (i : ℕ), stepIdx k' (j : ℕ), b) :
      Fin (k + 1) × Fin (k' + 1) × Bool))).symm.trans (hit P)
  obtain ⟨h1, h2, -⟩ : stepIdx k ((i : ℕ) : ℤ) = stepIdx k ((i : ℕ) + (P : ℤ)) ∧
      stepIdx k' ((j : ℕ) : ℤ) = stepIdx k' ((j : ℕ) + (P : ℤ) * direction b) ∧ True :=
    ⟨congrArg Prod.fst hret, congrArg (fun z : _ × _ × Bool => z.2.1) hret, trivial⟩
  have e1 := eq_stepIdx_add k (((i : ℕ) : ℤ) + P)
  have e2 := eq_stepIdx_add k ((i : ℕ) : ℤ)
  have e3 := eq_stepIdx_add k' (((j : ℕ) : ℤ) + P * direction b)
  have e4 := eq_stepIdx_add k' ((j : ℕ) : ℤ)
  rw [← h1] at e1
  rw [← h2] at e3
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (P : ℤ) = a * (k + 1) :=
    ⟨(((i : ℕ) : ℤ) + P) / (k + 1) - ((i : ℕ) : ℤ) / (k + 1), by rw [sub_mul]; linarith⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (P : ℤ) * direction b = q * (k' + 1) :=
    ⟨(((j : ℕ) : ℤ) + P * direction b) / (k' + 1) - ((j : ℕ) : ℤ) / (k' + 1),
      by rw [sub_mul]; linarith⟩
  refine ⟨P, a, q, fun e => ?_, ha, hq, rfl, ?_⟩
  · rw [e, zero_mul] at ha
    omega
  · have hrun := label_run _ _ b P fun t _ => hj t
    rw [hq, ha, add_right_comm, label_add_period, zpow_neg, mul_inv_eq_iff_eq_mul] at hrun
    exact hrun

/-- The class of a closed run, read at its chosen point. -/
theorem cycleClass_eq (c : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).MatchedCycle)
    (i : Fin (k + 1)) (j : Fin (k' + 1)) (b : Bool)
    (hb : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c = (i, j, b)) :
    cycleClass Φ Φ' hw hw' c =
      periodClass w w' (label w w' (i : ℕ) ((j : ℕ) + offset (!b))) := by
  rw [cycleClass, hb]

/-- The class of a closed run has a common period. -/
theorem exists_hasCommonPeriod
    (c : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).MatchedCycle) :
    ∃ g, periodClass w w' g = cycleClass Φ Φ' hw hw' c ∧ HasCommonPeriod w w' g := by
  obtain ⟨⟨i, j, b⟩, hb⟩ :
      ∃ x, ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c = x := ⟨_, rfl⟩
  obtain ⟨P, a, q, ha, -, -, -, h⟩ := exists_period Φ Φ' hw hw' c i j b hb
  exact ⟨_, (cycleClass_eq Φ Φ' hw hw' c i j b hb).symm, a, q, ha, h⟩

/-- The transport round a closed run fixes what all common periods fix. -/
theorem fixed_eq (c : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).MatchedCycle) :
    ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).fixed c =
      periodicFixed w w' Φ Φ' (cycleClass Φ Φ' hw hw' c).out := by
  obtain ⟨⟨i, j, b⟩, hb⟩ :
      ∃ x, ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c = x := ⟨_, rfl⟩
  obtain ⟨P, a, q, -, hP, hPq, hPdef, hperiod⟩ := exists_period Φ Φ' hw hw' c i j b hb
  set g := label w w' (i : ℕ) ((j : ℕ) + offset (!b)) with hgdef
  have hclass : cycleClass Φ Φ' hw hw' c = periodClass w w' g :=
    cycleClass_eq Φ Φ' hw hw' c i j b hb
  rw [periodicFixed_eq_of_class (g' := g) ((Quotient.out_eq _).trans hclass)]
  have hbase : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c =
      (stepIdx k (i : ℕ), stepIdx k' (j : ℕ), b) := by rw [hb, stepIdx_val, stepIdx_val]
  have hk : ((k : ℤ) + 1) ≠ 0 := by omega
  have hk' : ((k' : ℤ) + 1) ≠ 0 := by omega
  have halong : ∀ (T : ℕ) (a q : ℤ) (u : ArcSystem.Value r r'),
      (T : ℤ) = a * (k + 1) → (T : ℤ) * direction b = q * (k' + 1) →
        ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).along
            (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c) T u =
          periodTransport Φ Φ' a q u := by
    intro T a q u hT hT'
    rw [hbase, along_runSystem Φ Φ' hw hw', hT', hT, Int.add_mul_ediv_right _ _ hk,
      Int.add_mul_ediv_right _ _ hk', add_sub_cancel_left, add_sub_cancel_left]
  refine le_antisymm (fun u hu x y hxy => ?_) (fun u hu => ?_)
  · obtain ⟨x, y, hx, hxy, hback⟩ : ∃ x' y', 0 ≤ x' ∧
        periodWord w ^ x' * g = g * periodWord w' ^ y' ∧
        (periodTransport Φ Φ' x' y' u = u → periodTransport Φ Φ' x y u = u) := by
      rcases le_or_gt 0 x with h' | h'
      · exact ⟨x, y, h', hxy, id⟩
      · refine ⟨-x, -y, by omega, ?_, fun e => ?_⟩
        · rw [zpow_neg, zpow_neg, inv_mul_eq_iff_eq_mul, ← mul_assoc, hxy, mul_inv_cancel_right]
        · conv_lhs => rw [← e]
          rw [periodTransport_add, add_neg_cancel, add_neg_cancel, periodTransport_zero]
    refine hback ?_
    obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ x * (k + 1) by positivity)
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · obtain rfl : x = 0 := by simpa [hk] using hT
      rw [eq_zero_of_commonPeriod hw' hxy, periodTransport_zero]
    -- the run through the base goes on in its direction
    have hlab : label w w' (((i : ℕ) : ℤ) + T) ((j : ℕ) + offset (!b) + y * (k' + 1)) = g := by
      rw [← hT, label_add_period, ← hgdef, hxy, zpow_neg, mul_inv_cancel_right]
    obtain ⟨b₀, m₀, e₁, e₂, hrun⟩ := exists_run_of_label_eq hw hw' _ _ _ T (hlab.trans hgdef)
    have h0 := hrun 0 hTpos
    simp only [Nat.cast_zero, add_zero, zero_mul] at h0
    have hj0 : Joined w w' ((i : ℕ) : ℤ) (j : ℕ) b := by
      refine (joined_iff_matched hw hw' Φ Φ' _ _ b).2 ?_
      rw [← hbase]
      exact c.2 0
    obtain ⟨hb₀, hm₀⟩ := joined_unique hw' hj0 h0 e₁
    rw [hb₀, hm₀] at e₂
    have hTy : (T : ℤ) * direction b = y * (k' + 1) := by linarith
    rw [← halong T x y u hT.symm hTy]
    refine ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).along_eq_of_iterate_eq hu
      (b := 0) ?_
    rw [hbase]
    refine (iterate_shift_stepIdx hw hw' Φ Φ' _ _ b T).trans ?_
    rw [hTy, ← hT, stepIdx_add_mul_period, stepIdx_add_mul_period]
    rfl
  · rw [RunSystem.mem_fixed, RunSystem.monodromy, ← hPdef, halong P a q u hP hPq]
    exact hu a q hperiod

/-- The closed runs correspond to the periodic classes, with their fixed values. -/
theorem finsum_fixed_eq :
    ∑ᶠ c : ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).MatchedCycle,
        Module.finrank (ZMod 2) (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).fixed c) =
      ∑ᶠ q : {q : PeriodQuotient w w' // ∃ g, periodClass w w' g = q ∧ HasCommonPeriod w w' g},
        Module.finrank (ZMod 2) (periodicFixed w w' Φ Φ' q.1.out) := by
  set R := (wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')
  refine finsum_eq_of_bijective
    (fun c => ⟨cycleClass Φ Φ' hw hw' c, exists_hasCommonPeriod Φ Φ' hw hw' c⟩)
    ⟨fun c d e => ?_, ?_⟩ fun c => congrArg
      (fun S : Submodule (ZMod 2) (ArcSystem.Value r r') => Module.finrank (ZMod 2) S)
      (fixed_eq Φ Φ' hw hw' c)
  · obtain ⟨⟨i, j, b⟩, hc⟩ : ∃ x, R.base c = x := ⟨_, rfl⟩
    obtain ⟨⟨i', j', b'⟩, hd⟩ : ∃ x, R.base d = x := ⟨_, rfl⟩
    have e' : periodClass w w' (label w w' (i : ℕ) ((j : ℕ) + offset (!b))) =
        periodClass w w' (label w w' (i' : ℕ) ((j' : ℕ) + offset (!b'))) := by
      have this : cycleClass Φ Φ' hw hw' c = cycleClass Φ Φ' hw hw' d := congrArg Subtype.val e
      unfold cycleClass at this
      rw [show ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base c = _ from hc,
        show ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base d = _ from hd] at this
      exact this
    obtain ⟨a, q, hlab⟩ := exists_label_eq_of_periodClass e'
    rw [add_right_comm] at hlab
    have hx : R.IsCyclic (stepIdx k (((i : ℕ) : ℤ) + a * (k + 1)),
        stepIdx k' (((j : ℕ) : ℤ) + q * (k' + 1)), b) := by
      rw [stepIdx_add_mul_period, stepIdx_add_mul_period, stepIdx_val, stepIdx_val, ← hc]
      exact c.2
    have hy : R.IsCyclic (stepIdx k ((i' : ℕ) : ℤ), stepIdx k' ((j' : ℕ) : ℤ), b') := by
      rw [stepIdx_val, stepIdx_val, ← hd]
      exact d.2
    have main : ∀ {n m n' m' : ℤ} {β β' : Bool}, n ≤ n' →
        R.IsCyclic (stepIdx k n, stepIdx k' m, β) → R.IsCyclic (stepIdx k n', stepIdx k' m', β') →
        label w w' n (m + offset (!β)) = label w w' n' (m' + offset (!β')) →
        R.step.SameCycle (stepIdx k n, stepIdx k' m, β) (stepIdx k n', stepIdx k' m', β') := by
      intro n m n' m' β β' hle hx hy hl
      obtain ⟨D, rfl⟩ := Int.le.dest hle
      have hjx := joined_of_isCyclic Φ Φ' hw hw' hx
      have hjy := joined_of_isCyclic Φ Φ' hw hw' hy 0
      simp only [Nat.cast_zero, add_zero, zero_mul] at hjy
      obtain ⟨b₀, m₀, e₁, e₂, hrun⟩ := exists_run_of_label_eq hw hw' n _ _ D hl.symm
      have hsq : m' + offset (!β') = m + D * direction β + offset (!β) := by
        rcases Nat.eq_zero_or_pos D with rfl | hD
        · simp only [Nat.cast_zero, zero_mul, add_zero] at e₂ ⊢
          omega
        · have h0 := hrun 0 hD
          simp only [Nat.cast_zero, add_zero, zero_mul] at h0
          obtain ⟨hb₀, hm₀⟩ := joined_unique hw' (by simpa using hjx 0) h0 e₁
          rw [e₂, hb₀, hm₀]
      obtain ⟨hβ, hm'⟩ := joined_unique hw' (hjx D) hjy hsq.symm
      refine ⟨(D : ℤ), ?_⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow,
        show R.step^[D] _ = _ from iterate_shift_stepIdx hw hw' Φ Φ' n m β D, hβ, hm']
    have hsame : R.step.SameCycle (R.base c) (R.base d) := by
      have h1 : R.step.SameCycle (stepIdx k (((i : ℕ) : ℤ) + a * (k + 1)),
          stepIdx k' (((j : ℕ) : ℤ) + q * (k' + 1)), b)
          (stepIdx k ((i' : ℕ) : ℤ), stepIdx k' ((j' : ℕ) : ℤ), b') := by
        rcases le_total (((i : ℕ) : ℤ) + a * (k + 1)) ((i' : ℕ) : ℤ) with h | h
        · exact main h hx hy hlab
        · exact (main h hy hx hlab.symm).symm
      rw [stepIdx_add_mul_period, stepIdx_add_mul_period, stepIdx_val, stepIdx_val, stepIdx_val,
        stepIdx_val] at h1
      rwa [hc, hd]
    exact Subtype.ext ((Quotient.out_eq c.1).symm.trans
      ((Quotient.sound hsame).trans (Quotient.out_eq d.1)))
  · rintro ⟨_, g, rfl, hg⟩
    obtain ⟨n, m, rfl⟩ := exists_label_of_hasCommonPeriod hw hw' hg
    obtain ⟨a, q, ha, h⟩ : ∃ a q : ℤ, 0 < a ∧
        periodWord w ^ a * label w w' n m = label w w' n m * periodWord w' ^ q := by
      obtain ⟨a, q, ha, h⟩ := hg
      rcases ha.lt_or_gt with h' | h'
      · refine ⟨-a, -q, by omega, ?_⟩
        rw [zpow_neg, zpow_neg, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
      · exact ⟨a, q, h', h⟩
    obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ a * (k + 1) by positivity)
    have hDpos : 0 < D := by
      have h0 : 0 < a * (k + 1 : ℤ) := by positivity
      omega
    have hlab : label w w' (n + D) (m + q * (k' + 1)) = label w w' n m := by
      rw [← hD, label_add_period, h, zpow_neg, mul_inv_cancel_right]
    obtain ⟨b, m₀, e₁, e₂, hrun⟩ := exists_run_of_label_eq hw hw' n m _ D hlab
    have hDq : (D : ℤ) * direction b = q * (k' + 1) := by linarith
    have hall : ∀ T : ℕ, Joined w w' (n + T) (m₀ + T * direction b) b := fun T => by
      have h1 := (joined_add_period (n + (T % D : ℕ)) (m₀ + (T % D : ℕ) * direction b)
        ((T / D : ℕ) * a) ((T / D : ℕ) * q) b).2 (hrun _ (Nat.mod_lt _ hDpos))
      have eT : (T : ℤ) = (T % D : ℕ) + (T / D : ℕ) * (D : ℤ) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div']
      rw [eT]
      convert h1 using 1 <;>
        first
          | (rw [mul_assoc ((T / D : ℕ) : ℤ), hD]; ring)
          | (rw [mul_assoc ((T / D : ℕ) : ℤ) q, ← hDq]; ring)
    have hx : R.IsCyclic (stepIdx k n, stepIdx k' m₀, b) := fun T => by
      rw [show R.step^[T] _ = _ from iterate_shift_stepIdx hw hw' Φ Φ' n m₀ b T]
      exact (joined_iff_matched hw hw' Φ Φ' _ _ b).1 (hall T)
    refine ⟨R.cycleOf hx, Subtype.ext ?_⟩
    obtain ⟨⟨i, j, b₁⟩, hc⟩ : ∃ x, R.base (R.cycleOf hx) = x := ⟨_, rfl⟩
    set o := R.offset hx
    have ho := R.iterate_offset hx
    have hbase : R.base (R.cycleOf hx) = (stepIdx k (i : ℕ), stepIdx k' (j : ℕ), b₁) := by
      rw [hc, stepIdx_val, stepIdx_val]
    rw [hbase, show R.step^[o] _ = _ from iterate_shift_stepIdx hw hw' Φ Φ' _ _ b₁ o,
      Prod.ext_iff, Prod.ext_iff] at ho
    obtain ⟨h1, h2, h3⟩ := ho
    simp only at h1 h2 h3
    show cycleClass Φ Φ' hw hw' _ = periodClass w w' (label w w' n m)
    subst h3
    rw [cycleClass, show ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).base
      (R.cycleOf hx) = _ from hc, e₁, ← label_run _ _ b₁ o fun t _ =>
        joined_of_isCyclic Φ Φ' hw hw' (hbase ▸ (R.cycleOf hx).2) t]
    have key := periodClass_stepIdx (w := w) (w' := w') n m₀ 0 (offset (!b₁))
    have key' := periodClass_stepIdx (w := w) (w' := w') (((i : ℕ) : ℤ) + o)
      (((j : ℕ) : ℤ) + o * direction b₁) 0 (offset (!b₁))
    rw [add_zero, add_zero] at key key'
    rw [h1, h2] at key'
    exact key'.symm.trans key

include hw hw' in
/-- The homology of the morphisms between the type D structures of two words, by classes: the
crossing ones and those with a common period. -/
theorem finrank_morphismHomology_classes (A : Axis (periodWord w)) (A' : Axis (periodWord w'))
    (N : TypeD (Fin (k + 1) × Fin r)) (hidem : ∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1)
    (hδ : N.δ = wordArrows w Φ)
    (N' : TypeD (Fin (k' + 1) × Fin r')) (hidem' : ∀ x, N'.idem x = ((w' x.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = wordArrows w' Φ') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      Nat.card {q : PeriodQuotient w w' // ∃ g, periodClass w w' g = q ∧ Crosses A A' g} *
          (r * r') +
        2 * ∑ᶠ q : {q : PeriodQuotient w w' //
              ∃ g, periodClass w w' g = q ∧ HasCommonPeriod w w' g},
          Module.finrank (ZMod 2) (periodicFixed w w' Φ Φ' q.1.out) := by
  rw [finrank_morphismHomology_words hw Φ hw' Φ' N hidem hδ N' hidem' hδ',
    card_linkedClasses hw hw' Φ Φ' A A', finsum_fixed_eq Φ Φ' hw hw']

end BorderedFloer.CurvePairing
