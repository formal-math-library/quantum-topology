/-
The Hopf link with framings one as a wheeled symmetrisation.
-/
import Canon.Aarhus.Proofs.FramingLift
import Canon.Lemmas.Jacobi.Parallel.StrandTheta
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.Wheels.Formula
import Canon.Aarhus.Proofs.RationalSurgery.HopfClosure
import Canon.Kontsevich.FramedLink

/-!
# The Hopf link with framings one

The value of the unknot is `χ (Ω)`. If the value of the Hopf link with framings zero is the
closure of `exp t · Δν`, for the chord `t` between two strands, then with framings one it is the
closure of the wheeled symmetrisation of `exp ((x + y)² / 2)`.

## Main results

* `Aarhus.lineNu_eq`: the value of the unknot on a strand.
* `Aarhus.framedLinkIntegral_hopfLink_one_mem_closurePairs`: the Hopf link with framings one.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi TangleSpace TangleDiagram Kontsevich

/-- A closed diagram cut open again. -/
theorem connSum_closeIntervalAt_empty {K : Type*} [CommRing K] [Invertible (2 : K)]
    (c : TangleSpace K (fun _ : Unit => SiteKind.interval)) :
    connSum K _ () (Or.inl rfl)
        (closeIntervalAt K () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
          (fun t ht => absurd (Subsingleton.elim t ()) ht) c)
        (of K (fun _ : Unit => SiteKind.interval) (TangleDiagram.empty Unit)) = c := by
  rw [← stack_eq_connSum_closeIntervalAt K (fun _ => Or.inl rfl)]
  exact stack_empty_right K _ (fun _ => Or.inl rfl) c

/-- **The value of the unknot on a strand** is `χ (Ω)`. -/
theorem lineNu_eq (d : ℕ) :
    checkedStringLinkIntegral.lineNu d =
      lineSymmetrization ℂ (GradedCompletion.component _ d (wheelsElement ℂ)) := by
  obtain ⟨K, hK, hKm⟩ := (Knot.unknot).exists_isotopic_isMorse
  have h1 := finalFramedIntegral_eq_inverse_of_isotopic_unknot K hKm hK.symm
  have h2 := congrArg (GradedCompletion.component _ d)
    (ofCompletedChordSpace_finalFramedIntegral_eq_wheels K hKm hK.symm)
  have h3 : stringLinkIntegral.humpPower 1 d =
      GradedCompletion.component _ d (ofCompletedChordSpace ℂ (finalFramedIntegral K 0)) := by
    rw [component_ofCompletedChordSpace, stringLinkIntegral.humpPower, pow_one, h1]
  have h4 : GradedCompletion.component _ d (completedSymmetrization ℂ (wheelsElement ℂ)) =
      closeIntervalAt ℂ () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
          (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (lineSymmetrization ℂ (GradedCompletion.component _ d (wheelsElement ℂ))) := by
    rw [lineSymmetrization, closeIntervalAt_symmetrizationAt (hs := rfl)]
    exact GradedCompletion.component_mapL _ _ _ _
  rw [checkedStringLinkIntegral.lineNu, h3, h2, h4, connSum_closeIntervalAt_empty]

variable {m : ℕ}

/-- The chord between two strands. -/
def strandTerm (i j : Fin m) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  TangleSpace.of ℂ _ (SmallDiagram.strandChord i j)

/-- A lifted strut is the chord between its strands. -/
theorem of_liftLegs_strut (f : Fin 2 → Fin m) :
    TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) (SmallDiagram.strut.liftLegs f) =
      strandTerm (f 0) (f 1) := by
  refine congrArg (TangleSpace.of ℂ _) (mk_legs_congr _ (funext fun s => ?_) ..)
  change ([0, 1] : List (Fin 2)).filter (fun l => f l = s) =
    (if s = f 0 then [0] else []) ++ (if s = f 1 then [1] else [])
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, eq_comm (a := s)]
  split_ifs <;> rfl

/-- The chord between two strands, as a term of degree one. -/
theorem strandTerm_mem_degreePart (i j : Fin m) :
    strandTerm i j ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) 1 :=
  Submodule.subset_span ⟨_, show (SmallDiagram.strandChord i j).degree = 1 by
    change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1; simp, rfl⟩

/-- The symmetrisation of the strut onto a strand is the chord. -/
theorem lineSymmetrization_strut :
    lineSymmetrization ℂ (TangleSpace.of ℂ _ SmallDiagram.strut) =
      TangleSpace.of ℂ (fun _ : Unit => SiteKind.interval) SmallDiagram.strut := by
  unfold lineSymmetrization symmetrizationAt
  erw [TangleSpace.lift_of]
  have hall : ∀ l : List SmallDiagram.strut.L, l ∈ (SmallDiagram.strut.legs ()).permutations →
      TangleSpace.of ℂ (fun _ : Unit => SiteKind.interval) (SmallDiagram.strut.setLegs () l) =
        TangleSpace.of ℂ _ SmallDiagram.strut := fun l hl => by
    have hl' : List.Perm (α := Fin 2) l [0, 1] := List.mem_permutations.1 hl
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, l = [a, b] := List.length_eq_two.1 hl'.length_eq
    have hne : a ≠ b := by
      have := hl'.nodup_iff.2 (by decide)
      simpa using this
    let e : SmallDiagram.strut.L ≃ SmallDiagram.strut.L :=
      show Fin 2 ≃ Fin 2 from Equiv.swap 0 a
    refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _) e (fun z => ?_)
      fun _ => ?_)
    · rcases z with ⟨v, -⟩ | l
      · exact v.elim
      · fin_cases a <;> fin_cases l <;> rfl
    · have : (SmallDiagram.strut.setLegs () ([a, b] : List (Fin 2))).legs () = [a, b] :=
        TangleDiagram.setLegs_legs_self _ hl'
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | rfl
  rw [List.map_congr_left hall, List.map_const', List.sum_replicate, List.length_permutations,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  change (((2 : ℕ).factorial : ℂ)⁻¹ * ((2 : ℕ).factorial : ℂ)) • _ = _
  norm_num

/-- The closed chord. -/
def closedTheta : ClosedSpace ℂ :=
  TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut

/-- The connected sum with the closed chord is the product with the chord on the strand. -/
theorem connSum_closedTheta (i : Fin m) (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) closedTheta y =
      strandTerm i i * y := by
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s = SiteKind.interval ∨
      (fun _ : Fin m => SiteKind.interval) s = SiteKind.asterisk) := ⟨fun _ => Or.inl rfl⟩
  have h := connSum_closeIntervalAt_eq_placeAt_mul ℂ (fun _ : Fin m => SiteKind.interval) i rfl
    (TangleSpace.of ℂ _ SmallDiagram.strut) y
  rw [closeIntervalAt_of, placeAt_of] at h
  refine h.trans (congrArg (fun z => TangleSpace.stack ℂ _ (fun _ => Or.inl rfl) z y) ?_)
  refine congrArg (TangleSpace.of ℂ _) (mk_legs_congr _ (funext fun s => ?_) ..)
  change (strandPieces i s).flatMap SmallDiagram.strut.legs =
    (if s = i then [(0 : Fin 2)] else []) ++ (if s = i then [1] else [])
  unfold strandPieces
  by_cases hs : s = i
  · subst hs; simp; rfl
  · simp [hs]; rfl

/-- The chord on one strand is central. -/
theorem commute_strandTerm_self (i : Fin m)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) : Commute (strandTerm i i) y := by
  change _ = _
  rw [← connSum_closedTheta]
  conv_lhs => rw [← mul_one y]
  rw [mul_connSum, connSum_closedTheta, mul_one]

/-- The parallels of the chord. -/
theorem parallelStrands_lineStrut :
    parallelStrands ℂ 2
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.interval) SmallDiagram.strut) =
      strandTerm 0 0 + strandTerm 1 1 + (2 : ℂ) • strandTerm (0 : Fin 2) 1 := by
  refine (TangleSpace.lift_of _ _ _ _ _ _ SmallDiagram.strut).trans ?_
  change ∑ f : Fin 2 → Fin 2, TangleSpace.of ℂ (fun _ : Fin 2 => SiteKind.interval)
    (SmallDiagram.strut.liftLegs f) = _
  simp only [of_liftLegs_strut]
  have hswap : strandTerm (1 : Fin 2) 0 = strandTerm 0 1 := by
    let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _)
      (show (SmallDiagram.strandChord (1 : Fin 2) 0).L ≃
        (SmallDiagram.strandChord (0 : Fin 2) 1).L from e)
      (fun z => ?_) fun s => ?_)
    · rcases z with ⟨v, -⟩ | l
      · exact v.elim
      · fin_cases l <;> rfl
    · fin_cases s <;> rfl
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finTwoArrowEquiv_symm_apply, two_smul]
  change strandTerm 0 0 + strandTerm 0 1 + (strandTerm 1 0 + strandTerm 1 1) = _
  rw [hswap]
  abel

/-- The chord between two strands as a series. -/
def chordSeries (i j : Fin m) :
    GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval)) :=
  GradedCompletion.ofHomogeneous _ 1 ⟨strandTerm i j, strandTerm_mem_degreePart i j⟩

/-- Chord series commute when the chords do. -/
theorem commute_chordSeries_self (i : Fin m)
    (y : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval))) :
    Commute (chordSeries i i) y := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, chordSeries, GradedCompletion.component_ofHomogeneous]
  split_ifs with h
  · exact commute_strandTerm_self i _
  · rw [zero_mul, mul_zero]

/-- The power series of the framing one on a strand. -/
theorem framingFactor_one (e : ℕ) :
    stringLinkIntegral.framingFactor 1 e =
      (((1 : ℂ) / 2) ^ e / e.factorial) • closedTheta ^ e := by
  unfold stringLinkIntegral.framingFactor framedIntegral.expTheta
  rw [map_smul, Int.cast_one]
  congr 1
  induction e with
  | zero => rw [pow_zero, pow_zero, ofChordSpace_one]
  | succ e ih =>
    rw [pow_succ, pow_succ, ofChordSpace_mul, ih, ofChordSpace_of_mk]
    congr 1
    exact of_chordTangle_theta ℂ _

/-- The framing one is multiplication by an exponential. -/
theorem joinSeries_framingFactor_one (i : Fin m)
    (y : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval)))
    (d : ℕ) :
    joinSeries i (stringLinkIntegral.framingFactor 1)
        (fun e => GradedCompletion.component _ e y) d =
      GradedCompletion.component _ d
        (GradedCompletion.exp ((2 : ℂ)⁻¹ • chordSeries i i) * y) := by
  rw [GradedCompletion.component_mul, joinSeries]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpow : ∀ e, TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
      (closedTheta ^ e) (GradedCompletion.component _ p.2 y) =
        strandTerm i i ^ e * GradedCompletion.component _ p.2 y := fun e => by
    induction e with
    | zero => rw [pow_zero, pow_zero, one_mul]; exact connSum_empty_left ℂ _ _ _ _
    | succ e ih =>
      rw [pow_succ', pow_succ', mul_assoc, ← ih, ← connSum_closedTheta]
      exact connSum_connSum ℂ _ i (Or.inl rfl) _ _ _
  rw [framingFactor_one, map_smul, LinearMap.smul_apply, hpow, chordSeries, ← map_smul,
    GradedCompletion.component_exp_ofHomogeneous_one, Algebra.smul_def, Submodule.coe_smul,
    smul_pow, ← Algebra.smul_def, smul_mul_assoc, smul_mul_assoc, smul_smul]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

/-- **The Hopf link with framings one.** -/
theorem wheeledHopf_mem_closurePairs
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hH : ∀ d, (GradedCompletion.component _ d
        (GradedCompletion.exp (chordSeries (0 : Fin 2) 1) * parallelNu 2),
      (framedLinkIntegral ⟨L, fun _ => 0⟩ d : ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)
    (d : ℕ) :
    (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
      (framedLinkIntegral ⟨L, fun _ => 1⟩ d : ChordDiagram.Space ℂ 2)) ∈
      closurePairs 2 := by
  set t := chordSeries (0 : Fin 2) 1 with ht
  set u : Fin 2 →
      GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin 2 => SiteKind.interval)) :=
    fun i => (2 : ℂ)⁻¹ • chordSeries i i with hu
  set y := GradedCompletion.exp t * parallelNu 2 with hy
  have hu0 : ∀ i, GradedCompletion.component _ 0 (u i) = 0 := fun i => by
    rw [map_smul, chordSeries, GradedCompletion.component_ofHomogeneous, if_neg (by simp),
      smul_zero]
  have ht0 : GradedCompletion.component _ 0 t = 0 := by
    rw [ht, chordSeries, GradedCompletion.component_ofHomogeneous, if_neg (by simp)]
  have hΔ : (2 : ℂ)⁻¹ • GradedCompletion.ofHomogeneous
      (TangleSpace.degreePart ℂ (fun _ : Fin 2 => SiteKind.interval)) 1
      ⟨parallelStrands ℂ 2 (TangleSpace.of ℂ _ SmallDiagram.strut),
        parallelStrands_mem_degreePart ℂ 2 (Submodule.subset_span ⟨_, rfl, rfl⟩)⟩ =
      u 0 + (u 1 + t) := by
    refine GradedCompletion.ext fun e => ?_
    simp only [hu, ht, chordSeries, map_smul, map_add, GradedCompletion.component_ofHomogeneous]
    split_ifs with h
    · change (2 : ℂ)⁻¹ • parallelStrands ℂ 2 _ = _
      rw [parallelStrands_lineStrut, smul_add, smul_add, smul_smul]
      norm_num
      abel
    · simp
  have hexp : GradedCompletion.exp (u 0) * (GradedCompletion.exp (u 1) * y) =
      GradedCompletion.exp (u 0 + (u 1 + t)) * parallelNu 2 := by
    rw [GradedCompletion.exp_add (hu0 0) (by rw [map_add, hu0, ht0, add_zero])
        ((commute_chordSeries_self 0 _).smul_left _),
      GradedCompletion.exp_add (hu0 1) ht0 ((commute_chordSeries_self 1 _).smul_left _), hy]
    simp only [mul_assoc]
  have hterm : GradedCompletion.component _ d (GradedCompletion.exp (u 0) *
      (GradedCompletion.exp (u 1) * y)) =
        wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)) := by
    rw [hexp, ← hΔ, ← map_smul, GradedCompletion.component_mul,
      ← sum_parallelStrands_lineWheels, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Prod.fst_swap, Prod.snd_swap, GradedCompletion.component_exp_ofHomogeneous_one, parallelNu,
      GradedCompletion.component_mk]
    have hcomm : parallelStrands ℂ 2
        (lineSymmetrization ℂ (GradedCompletion.component _ p.1 (wheelsElement ℂ))) *
          parallelStrands ℂ 2 (lineSymmetrization ℂ (of ℂ _ SmallDiagram.strut)) ^ p.2 =
        parallelStrands ℂ 2 (TangleSpace.of ℂ _ SmallDiagram.strut) ^ p.2 *
          parallelStrands ℂ 2
            (lineSymmetrization ℂ (GradedCompletion.component _ p.1 (wheelsElement ℂ))) := by
      have hθ : lineSymmetrization ℂ (of ℂ _ SmallDiagram.strut) =
          of ℂ (fun _ : Unit => SiteKind.interval) SmallDiagram.strut :=
        lineSymmetrization_strut
      have hb : ∀ b : OpenSpace ℂ, Commute
          (lineSymmetrization ℂ (wheelingMap ℂ () (Or.inl rfl) b))
          (lineSymmetrization ℂ (of ℂ _ SmallDiagram.strut)) := fun b => by
        change _ = _
        rw [← wheelingMap_of_strut, ← lineSymmetrization_wheelingMap_mul,
          ← lineSymmetrization_wheelingMap_mul, mul_comm]
      have hc : Commute
          (parallelStrands ℂ 2
            (lineSymmetrization ℂ (GradedCompletion.component _ p.1 (wheelsElement ℂ))))
          (parallelStrands ℂ 2 (lineSymmetrization ℂ (of ℂ _ SmallDiagram.strut))) := by
        change _ = _
        rw [← parallelStrands_mul, ← parallelStrands_mul]
        refine congrArg _ ?_
        rw [← wheelingMap_component_wheelsElement]
        exact hb _
      rw [← hθ]
      exact (hc.pow_right p.2).eq
    rw [hcomm, Submodule.coe_smul, smul_pow]
    simp only [lineNu_eq, smul_mul_assoc, smul_smul]
    congr 1
    simp [mul_comm]
  have hj : ∀ (i : Fin 2) (z : GradedCompletion
      (TangleSpace.degreePart ℂ (fun _ : Fin 2 => SiteKind.interval))),
      joinSeries i (stringLinkIntegral.framingFactor 1)
          (fun e => GradedCompletion.component _ e z) =
        fun e => GradedCompletion.component _ e (GradedCompletion.exp (u i) * z) :=
    fun i z => funext (joinSeries_framingFactor_one i z)
  have h := foldr_joinSeries_mem_closurePairs
    (fun _ : Fin 2 => framedIntegral.expTheta (((1 : ℤ) : ℂ) / 2)) hH (List.finRange 2) d
  have hfr : (fun e => ofChordSpace ℂ
      (framedIntegral.expTheta (((1 : ℤ) : ℂ) / 2) e : ChordDiagram.Space ℂ 1)) =
        stringLinkIntegral.framingFactor 1 := rfl
  rw [hfr] at h
  rw [show List.finRange 2 = [0, 1] from rfl] at h
  simp only [List.foldr_cons, List.foldr_nil, hj] at h
  rw [hterm] at h
  convert h using 3
  rw [framedLinkIntegral, framedLinkIntegral, finalFramedIntegral_eq_foldr_toFramed,
    finalFramedIntegral_eq_foldr_toFramed]
  simp [show List.finRange 2 = [0, 1] from rfl, framedIntegral.expTheta_zero,
    ChordDiagram.Space.Completed.connectedSum_one]
  rfl

/-- **The value of a Hopf link with framings one.** It is the closure of the wheeled
symmetrisation of `exp ((x + y) ^ 2 / 2)`. -/
theorem framedLinkIntegral_hopfLink_one_mem_closurePairs
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hL : L.IsotopicB hopfLink) (d : ℕ) :
    (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
      (framedLinkIntegral ⟨L, fun _ => 1⟩ d : ChordDiagram.Space ℂ 2)) ∈ closurePairs 2 :=
  wheeledHopf_mem_closurePairs
    (fun e => framedLinkIntegral_hopfLink_mem_closurePairs ⟨L, fun _ => 0⟩ hL (fun _ => rfl) e)
    d

end Aarhus

end
