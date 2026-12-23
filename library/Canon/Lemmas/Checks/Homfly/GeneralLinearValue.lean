/-
The coloured HOMFLY-PT invariants of a link through the quantum groups of `gl_N`.
-/
import Canon.Lemmas.Checks.Homfly.ManyRows
import Canon.Lemmas.QuantumInvariant.GeneralLinear.LinkValue
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.Young.AlcoveResidues

/-!
# Coloured HOMFLY-PT invariants through `gl_N`

The library defines the coloured invariants `W_A(q, t)` of a link by their values at `t = q ^ N` for
large `N`: the invariant of `sl_N` of the link with framing zero, times a power of `q ^ (1 / N)`.
Here they are brought to the form with `gl_N` and a diagram: for every `N ≥ 1` and every framing the
value at `t = q ^ N` is the invariant of `gl_N` of the framed link, its components coloured by
polynomial modules, times `∏ (q ^ (κ_A / 2) t ^ (|A| / 2)) ^ (-w)`, where `w` is the framing of a
component, so its writhe in a diagram with the blackboard framing.

## Main results

* `Homfly.isColouredHomfly_iff_generalLinear`.
-/

noncomputable section

namespace Homfly

open Braid QuantumGroup HeckeAlgebraB.ContentRep QuantumInvariant
open LMOV.Cable (rankParam)
open scoped Manifold

variable {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {W : (Fin k → YoungDiagram) → AQField}

/-- The number `κ_A = ∑ A_j (A_j - 2 j + 1)` of a partition, the sum over `j ≥ 1`. -/
def diagramKappa (A : YoungDiagram) : ℤ :=
  ∑ i ∈ Finset.range (A.colLen 0), (A.rowLen i : ℤ) * (A.rowLen i - 2 * (i + 1) + 1)

/-- The element `y` of `ℚ(s)` is the Reshetikhin–Turaev invariant for the quantum group of `gl_N`,
`N = n + 1`, at `q = s ^ (2 N)`, of the link `L` with the framings `w`, the component `c` coloured
by the simple module of highest weight `A c`.  The module of a partition with more than `N` rows is
zero. -/
def IsGeneralLinearValue (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (w : Fin k → ℤ) (A : Fin k → YoungDiagram) (y : RatFunc ℚ) : Prop :=
  if ∀ c, (A c).colLen 0 ≤ n + 1 then
    IsGlLinkValue (N := n + 1) (rankParam ^ (n + 1)) ⟨L.toSphere, w⟩
      (fun c j => ((A c).rowLen j : ℤ)) y
  else y = 0

/-- The invariant for `gl_N` is the one for `sl_N` times a power of `q ^ (1 / N)`. -/
theorem isGeneralLinearValue_iff {n : ℕ} {w : Fin k → ℤ} {A : Fin k → YoungDiagram} {y : RatFunc ℚ}
    (hA : ∀ c, (A c).colLen 0 ≤ n + 1) :
    IsGeneralLinearValue n L w A y ↔
      ∃ x, IsLinkValue (CartanDatum.typeA n) rankParam ⟨L.toSphere, w⟩
          (fun c i => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1)) x ∧
        y = RatFunc.X ^ (∑ i, ∑ j, L.toSphere.linkingMatrix w i j * (A i).card * (A j).card) *
          x := by
  have hsum : ∀ c, ∑ j : Fin (n + 1), ((A c).rowLen j : ℤ) = (A c).card := fun c => by
    rw [← YoungDiagram.sum_rowLen (hA c), Nat.cast_sum, Finset.sum_range]
  rw [IsGeneralLinearValue, if_pos hA, isGlLinkValue_iff two_ne_zero
    (not_isOfFinOrder_of_transcendental rankParam SymColour.transcendental_t.1)]
  simp only [hsum, Units.val_zpow_eq_zpow_val]
  rfl

/-- The Casimir number of the highest weight of a partition. -/
theorem scaledCasimir_add_card_sq {A : YoungDiagram} {n : ℕ} (hA : A.colLen 0 ≤ n + 1) :
    IsKnotValue.scaledCasimir (CartanDatum.typeA n)
        (fun i : Fin n => (A.rowLen i : ℤ) - A.rowLen ((i : ℕ) + 1)) + (A.card : ℤ) ^ 2 =
      ((n : ℤ) + 1) * (diagramKappa A + ((n : ℤ) + 1) * A.card) := by
  set a : Fin (n + 1) → ℤ := fun i => A.rowLen i
  have hw : CartanDatum.typeAWeight n a =
      fun i : Fin n => (A.rowLen i : ℤ) - A.rowLen ((i : ℕ) + 1) := by
    funext i
    simp only [CartanDatum.typeAWeight_apply, a, Fin.val_castSucc, Fin.val_succ]
  have hsum : ∑ i, a i = A.card := by
    rw [← YoungDiagram.sum_rowLen hA, Nat.cast_sum, Finset.sum_range]
  have hκ : ∑ i, a i * (a i - 1 - 2 * (i : ℕ)) = diagramKappa A := by
    rw [diagramKappa, ← Finset.sum_range fun i : ℕ =>
      (A.rowLen i : ℤ) * (A.rowLen i - 1 - 2 * (i : ℤ))]
    refine (Finset.sum_subset (Finset.range_mono hA) fun i _ hi => ?_).symm.trans
      (Finset.sum_congr rfl fun i _ => by ring)
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl (by simpa using hi)]
    simp
  rw [IsKnotValue.scaledCasimir, ← hw, CartanDatum.scaledWeightForm_typeAWeight_casimir, hκ, hsum]
  ring

/-- The power from the linking matrix. -/
theorem sum_linkingMatrix_mul (w : Fin k → ℤ) (A : Fin k → YoungDiagram) :
    ∑ i, ∑ j, L.toSphere.linkingMatrix w i j * (A i).card * (A j).card =
      linkingCorrection L A + ∑ c, w c * ((A c).card : ℤ) ^ 2 := by
  set G : Fin k → Fin k → ℤ := fun i j => L.linkingNumber i j * (A i).card * (A j).card with hG
  have h1 : ∀ i j, L.toSphere.linkingMatrix w i j * (A i).card * (A j).card =
      ((if i < j then G i j else 0) + if j < i then G i j else 0) +
        if i = j then w i * ((A i).card : ℤ) ^ 2 else 0 := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_neg h.not_gt, if_neg h.ne, Knot.Link.linkingMatrix_apply_of_ne _ _ h.ne,
        Knot.Link.sphereLinkingNumber_toSphere, hG, add_zero, add_zero]
    · simp only [lt_self_iff_false, if_false, if_true, add_zero, zero_add,
        Knot.Link.linkingMatrix_apply_self]
      ring
    · rw [if_pos h, if_neg h.not_gt, if_neg h.ne', Knot.Link.linkingMatrix_apply_of_ne _ _ h.ne',
        Knot.Link.sphereLinkingNumber_toSphere, hG, zero_add, add_zero]
  have hsymm : ∀ i j, G i j = G j i := fun i j => by
    rw [hG]
    simp only [← Knot.Link.sphereLinkingNumber_toSphere L,
      Knot.Link.sphereLinkingNumber_symm L.toSphere i j]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun i j => if j < i then G i j else 0), linkingCorrection, two_mul]
  simp only [← hsymm]
  rfl

/-- At every rank that the colours fit, the coloured invariant has the value by which it is
defined at large ranks. -/
theorem IsColouredHomfly.hasValueAtRank (hW : IsColouredHomfly L W) {A : Fin k → YoungDiagram}
    {n : ℕ} (hA : ∀ c, (A c).colLen 0 ≤ n + 1) {y : RatFunc ℚ}
    (hy : IsLinkValue (CartanDatum.typeA n) rankParam ⟨L.toSphere, fun _ => 0⟩
      (fun c i => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1)) y) :
    HasValueAtRank (n + 1) (W A) (RatFunc.X ^ linkingCorrection L A * y) := by
  obtain ⟨m, w, e, hfc⟩ := Knot.IntFramedLink.exists_isFramedClosure ⟨L.toSphere, fun _ => 0⟩
  obtain ⟨lab, hlab, he, hsurj, hcyc⟩ := LMOV.Cable.exists_labels hfc
  have htr : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _)
      (rankParam : RatFunc ℚ) := SymColour.transcendental_t.1
  have ht : Admissible ((hS rankParam n : (RatFunc ℚ)ˣ) ^ 2) :=
    pow_two (hS rankParam n : (RatFunc ℚ)ˣ) ▸ (admissible_and_injective_eval₂
      ((transcendental_int_unit_pow htr).1 (n + 1) n.succ_pos)).1
  rw [LMOV.Assembly.isColouredHomfly_eq hW
    (LMOV.Cable.isColouredHomfly_colouredValue hfc hlab he hsurj hcyc)]
  refine LMOV.Cable.hasValueAtRank_of_specialises ?_
  have hexp := LMOV.Cable.braidExp_wordBraid_colouredBundled hfc he A le_rfl
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at hexp
  rw [← hexp, LMOV.Cable.zpow_mul_linkValue_eq_value hfc hlab he hsurj hcyc A hA hy ht]
  exact LMOV.Cable.specialises_colouredValue m _ _ A n ht

/-- **The coloured invariants through `gl_N`.**  A family `W` is the one of the coloured invariants
of `L` if and only if for every `N ≥ 1`, all partitions `A c` and all framings `w c` the value of
`W A` at `t = q ^ N` is the invariant of `gl_N` of the framed link times the product of the powers
`(q ^ (κ / 2) t ^ (|A c| / 2)) ^ (-w c)`.  Here `q ^ (1 / 2)` is `s ^ N` and `t ^ (1 / 2)` is
`s ^ (N * N)`. -/
theorem isColouredHomfly_iff_generalLinear :
    IsColouredHomfly L W ↔ ∀ (n : ℕ) (A : Fin k → YoungDiagram) (w : Fin k → ℤ) (y : RatFunc ℚ),
      IsGeneralLinearValue n L w A y →
        HasValueAtRank (n + 1) (W A)
          ((∏ c, ((RatFunc.X ^ (n + 1)) ^ diagramKappa (A c) *
            (RatFunc.X ^ ((n + 1) * (n + 1))) ^ (A c).card) ^ (-w c)) * y) := by
  have hbound : ∀ {n : ℕ} {A : Fin k → YoungDiagram}, ∑ c, (A c).colLen 0 ≤ n →
      ∀ c, (A c).colLen 0 ≤ n + 1 := fun {n A} h c =>
    (Finset.single_le_sum (f := fun c => (A c).colLen 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)).trans (h.trans n.le_succ)
  refine ⟨fun hW n A w y hy => ?_, fun h A => ?_⟩
  · by_cases hA : ∀ c, (A c).colLen 0 ≤ n + 1
    · obtain ⟨x, hx, rfl⟩ := (isGeneralLinearValue_iff hA).1 hy
      refine (congrArg (HasValueAtRank _ _) ?_).mp
        (hW.hasValueAtRank hA (hx.of_framing fun _ => 0))
      have hprod : ∀ f : Fin k → ℤ, ∏ c, (RatFunc.X : RatFunc ℚ) ^ f c = RatFunc.X ^ ∑ c, f c :=
        fun f => by
          induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ RatFunc.X_ne_zero]
      have hl : ∀ c, (((rankParam ^ IsKnotValue.scaledCasimir (CartanDatum.typeA n)
          (fun i : Fin n => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1))) ^ (0 - w c) :
            (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ ((((A c).card : ℤ) ^ 2 - ((n : ℤ) + 1) *
              (diagramKappa (A c) + ((n : ℤ) + 1) * (A c).card)) * w c) := fun c => by
        rw [← scaledCasimir_add_card_sq (hA c), ← zpow_mul, Units.val_zpow_eq_zpow_val]
        exact congrArg (RatFunc.X ^ · : ℤ → RatFunc ℚ) (by ring)
      have hr : ∀ c, (((RatFunc.X : RatFunc ℚ) ^ (n + 1)) ^ diagramKappa (A c) *
          (RatFunc.X ^ ((n + 1) * (n + 1))) ^ (A c).card) ^ (-w c) =
            RatFunc.X ^ (-(((n : ℤ) + 1) * (diagramKappa (A c) + ((n : ℤ) + 1) * (A c).card)) *
              w c) := fun c => by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_mul]
        exact congrArg (RatFunc.X ^ · : ℤ → RatFunc ℚ) (by push_cast; ring)
      rw [Units.coe_prod, Finset.prod_congr rfl fun c _ => hl c,
        Finset.prod_congr rfl fun c _ => hr c, hprod, hprod, ← mul_assoc, ← mul_assoc,
        ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero, sum_linkingMatrix_mul]
      refine congrArg (fun e : ℤ => (RatFunc.X : RatFunc ℚ) ^ e * x) ?_
      rw [add_left_comm, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => by ring)
    · rw [IsGeneralLinearValue, if_neg hA] at hy
      rw [hy, mul_zero]
      push Not at hA
      exact Checks.ManyRows.hasValueAtRank_zero hW hA.choose_spec
  · filter_upwards [Filter.eventually_ge_atTop (∑ c, (A c).colLen 0)] with n hn
    obtain ⟨y, hy⟩ := exists_isLinkValue (CartanDatum.typeA n) rankParam
      (CartanDatum.isFiniteType_typeA n)
      (not_isOfFinOrder_of_transcendental rankParam SymColour.transcendental_t.1)
      ⟨L.toSphere, fun _ => 0⟩
      (fun c i => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1))
      (fun c => SymColour.isDominant_rows (A c) n)
    refine ⟨y, hy, ?_⟩
    have h1 := h n A (fun _ => 0) _ ((isGeneralLinearValue_iff (hbound hn)).2 ⟨y, hy, rfl⟩)
    simpa [sum_linkingMatrix_mul] using h1

end Homfly
