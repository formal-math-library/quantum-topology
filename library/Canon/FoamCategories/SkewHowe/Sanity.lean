/-
Tests of quantum skew Howe duality on webs.
-/
import Canon.FoamCategories.SkewHowe
import Canon.Lemmas.QuantumGroup.IdempotentedFormCore
import Canon.Lemmas.WebCategory.CKM.ModelGamma
import Canon.Lemmas.FoamCategories.OneUprightUdot
import Canon.Lemmas.FoamCategories.SkewHowe.Exists

/-!
# Tests for `Canon.FoamCategories.SkewHowe`

* the bound is closed at both ends and concerns every entry;
* the object of a weight erases the labels `0` and `n` and keeps the order;
* a ladder at an unbounded end is zero, `E` moves a unit to the left and `F` to the right, and a
  straight ladder is not zero;
* a rung between two strands is a merge vertex, the second of two nodes acts on the last pair;
* a rung of label `r` moves `r` units, two rungs of label `1` are `[2]` times the rung of label
  `2`, and the ladders satisfy the commutator, commutation and Serre relations;
* for one upright a functor of skew Howe duality exists, and an idempotent of `U̇_q(gl_2)` is not
  zero;
* a functor of skew Howe duality exists, is determined by its values on generators, carries the
  commutator relation to the square switch and kills what passes an unbounded weight;
* for one upright it is the scalars at bounded weights and zero at the others; for two it takes
  `E` and `F E` at `(0, 1)` to straight strands, with coefficient `1`.
-/

namespace FoamCat.SkewHoweTest

open CategoryTheory Skein Skein.CKM PresentedBicategory

section bound

theorem isBounded_ends : IsBounded 3 ![(0 : ℤ), 3] := by
  intro a; fin_cases a <;> simp

theorem not_isBounded_above : ¬ IsBounded 3 ![(0 : ℤ), 4] := fun h => by
  simpa using (h 1).2

theorem not_isBounded_below : ¬ IsBounded 3 ![(-1 : ℤ), 2] := fun h => by
  simpa using (h 0).1

theorem not_isBounded_first : ¬ IsBounded 1 ![(2 : ℤ), 0] := fun h => by
  simpa using (h 0).2

end bound

section objects

theorem weightObj_erases : (weightObj 3 ![(0 : ℤ), 1, 3, 2]).word =
    [upward ⟨1, by omega⟩, upward ⟨2, by omega⟩] := by
  simp [weightObj, labelWord, labels, strand, List.ofFn_succ]

theorem weightObj_order : (weightObj 3 ![(2 : ℤ), 1]).word =
    [upward ⟨2, by omega⟩, upward ⟨1, by omega⟩] := by
  simp [weightObj, labelWord, labels, strand, List.ofFn_succ]

theorem weightObj_all_erased : (weightObj 2 ![(2 : ℤ), 0]).word = [] := by
  simp [weightObj, labelWord, labels, strand, List.ofFn_succ]

end objects

section ladders

theorem hE : ![(0 : ℤ), 1] + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl 2).root 0 =
    ![(1 : ℤ), 0] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

theorem hF : ![(1 : ℤ), 0] + ((-1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl 2).root 0 =
    ![(0 : ℤ), 1] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

theorem word_eq (n : ℕ) : (weightObj n ![(0 : ℤ), 1]).word = (weightObj n ![(1 : ℤ), 0]).word := by
  simp [weightObj, labelWord, labels, strand, List.ofFn_succ]

/-- `E` at `(0, 1)` moves the unit to the left upright: a straight strand. -/
theorem ladderRung_E_straight :
    ladderRung 3 1 0 ![(0 : ℤ), 1] ![(1 : ℤ), 0] hE =
      eqToHom (congrArg PlanarWebCategory.mk (word_eq 3)) := by
  have hb : IsBounded 3 ![(0 : ℤ), 1] ∧ IsBounded 3 ![(1 : ℤ), 0] :=
    ⟨fun a => by fin_cases a <;> simp, fun a => by fin_cases a <;> simp⟩
  rw [ladderRung, ladderPower, dif_pos hb, PlanarWebCategory.eqToHom_eq_homMk]
  refine PlanarWebCategory.homMk_congr ?_
  simp [rungDiagram, leftUpright, rightUpright, rungE, labels, labelWord, strand, splitWeb,
    mergeWeb, List.ofFn_succ]

/-- `F` at `(1, 0)` moves it back. -/
theorem ladderRung_F_straight :
    ladderRung 3 (-1) 0 ![(1 : ℤ), 0] ![(0 : ℤ), 1] hF =
      eqToHom (congrArg PlanarWebCategory.mk (word_eq 3).symm) := by
  have hb : IsBounded 3 ![(1 : ℤ), 0] ∧ IsBounded 3 ![(0 : ℤ), 1] :=
    ⟨fun a => by fin_cases a <;> simp, fun a => by fin_cases a <;> simp⟩
  rw [ladderRung, ladderPower, dif_pos hb, PlanarWebCategory.eqToHom_eq_homMk]
  refine PlanarWebCategory.homMk_congr ?_
  simp [rungDiagram, leftUpright, rightUpright, rungF, labels, labelWord, strand, splitWeb,
    mergeWeb, List.ofFn_succ, show ¬ ((-1 : ℤˣ) = 1) by decide]

theorem hMergeE : ![(1 : ℤ), 1] + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl 2).root 0 =
    ![(2 : ℤ), 0] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

/-- `E` at `(1, 1)` for `sl_3` is the vertex merging two strands of label `1` into one of label
`2`. -/
theorem ladderRung_E_merge :
    ∃ hm, ladderRung 3 1 0 ![(1 : ℤ), 1] ![(2 : ℤ), 0] hMergeE =
      PlanarWebCategory.homMk (mergeWeb (n := 3) (RatFunc ℚ) 1 1) hm := by
  have hb : IsBounded 3 ![(1 : ℤ), 1] ∧ IsBounded 3 ![(2 : ℤ), 0] :=
    ⟨fun a => by fin_cases a <;> simp, fun a => by fin_cases a <;> simp⟩
  have hd : rungDiagram 3 1 1 0 ![(1 : ℤ), 1] = mergeWeb (n := 3) (RatFunc ℚ) 1 1 := by
    simp [rungDiagram, leftUpright, rightUpright, rungE, labels, labelWord, strand, splitWeb,
      List.ofFn_succ]
  refine ⟨hd ▸ rungDiagram_mem 3 1 1 0 (by simpa using hMergeE) hb.1 hb.2, ?_⟩
  rw [ladderRung, ladderPower, dif_pos hb]
  exact PlanarWebCategory.homMk_congr hd

theorem hSecond : ![(2 : ℤ), 0, 1] + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl 3).root 1 =
    ![(2 : ℤ), 1, 0] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

theorem word_eq_second : (weightObj 3 ![(2 : ℤ), 0, 1]).word =
    (weightObj 3 ![(2 : ℤ), 1, 0]).word := by
  simp [weightObj, labelWord, labels, strand, List.ofFn_succ]

/-- The second node acts on the last two of three uprights and leaves the first strand alone. -/
theorem ladderRung_second_node :
    ladderRung 3 1 1 ![(2 : ℤ), 0, 1] ![(2 : ℤ), 1, 0] hSecond =
      eqToHom (congrArg PlanarWebCategory.mk word_eq_second) := by
  have hb : IsBounded 3 ![(2 : ℤ), 0, 1] ∧ IsBounded 3 ![(2 : ℤ), 1, 0] :=
    ⟨fun a => by fin_cases a <;> simp, fun a => by fin_cases a <;> simp⟩
  rw [ladderRung, ladderPower, dif_pos hb, PlanarWebCategory.eqToHom_eq_homMk]
  refine PlanarWebCategory.homMk_congr ?_
  simp [rungDiagram, leftUpright, rightUpright, rungE, labels, labelWord, strand, splitWeb,
    mergeWeb, List.ofFn_succ]

theorem hOut : ![(1 : ℤ), 0] + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl 2).root 0 =
    ![(2 : ℤ), -1] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

theorem ladderRung_out_of_range : ladderRung 3 1 0 ![(1 : ℤ), 0] ![(2 : ℤ), -1] hOut = 0 := by
  rw [ladderRung, ladderPower]
  exact dif_neg fun h => by simpa using (h.2 1).1

theorem hMergeF : ![(1 : ℤ), 1] + ((-1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl 2).root 0 =
    ![(0 : ℤ), 2] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

/-- `F` at `(1, 1)` merges the two strands on the right upright. -/
theorem ladderRung_F_merge :
    ∃ hm, ladderRung 3 (-1) 0 ![(1 : ℤ), 1] ![(0 : ℤ), 2] hMergeF =
      PlanarWebCategory.homMk (mergeWeb (n := 3) (RatFunc ℚ) 1 1) hm := by
  have hb : IsBounded 3 ![(1 : ℤ), 1] ∧ IsBounded 3 ![(0 : ℤ), 2] :=
    ⟨fun a => by fin_cases a <;> simp, fun a => by fin_cases a <;> simp⟩
  have hd : rungDiagram 3 1 (-1) 0 ![(1 : ℤ), 1] = mergeWeb (n := 3) (RatFunc ℚ) 1 1 := by
    simp [rungDiagram, leftUpright, rightUpright, rungF, labels, labelWord, strand, splitWeb,
      List.ofFn_succ, show ¬ ((-1 : ℤˣ) = 1) by decide]
  refine ⟨hd ▸ rungDiagram_mem 3 1 (-1) 0 (by simpa using hMergeF) hb.1 hb.2, ?_⟩
  rw [ladderRung, ladderPower, dif_pos hb]
  exact PlanarWebCategory.homMk_congr hd

theorem hDouble : ![(0 : ℤ), 2] +
    (((2 : ℕ) : ℤ) * ((1 : ℤˣ) : ℤ)) • (QuantumGroup.ReductiveDatum.gl 2).root 0 =
      ![(2 : ℤ), 0] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

theorem word_eq_double : (weightObj 3 ![(0 : ℤ), 2]).word = (weightObj 3 ![(2 : ℤ), 0]).word := by
  simp [weightObj, labelWord, labels, strand, List.ofFn_succ]

/-- `E^(2)` at `(0, 2)` moves both units to the left upright: a straight strand, without a
factor. -/
theorem ladderPower_double_straight :
    ladderPower 3 2 1 0 ![(0 : ℤ), 2] ![(2 : ℤ), 0] hDouble =
      eqToHom (congrArg PlanarWebCategory.mk word_eq_double) := by
  have hb : IsBounded 3 ![(0 : ℤ), 2] ∧ IsBounded 3 ![(2 : ℤ), 0] :=
    ⟨fun a => by fin_cases a <;> simp, fun a => by fin_cases a <;> simp⟩
  rw [ladderPower, dif_pos hb, PlanarWebCategory.eqToHom_eq_homMk]
  refine PlanarWebCategory.homMk_congr ?_
  simp [rungDiagram, leftUpright, rightUpright, rungE, labels, labelWord, strand, splitWeb,
    mergeWeb, List.ofFn_succ]

theorem hTriple : ![(1 : ℤ), 2] +
    (((2 : ℕ) : ℤ) * ((1 : ℤˣ) : ℤ)) • (QuantumGroup.ReductiveDatum.gl 2).root 0 =
      ![(3 : ℤ), 0] := by
  funext a; fin_cases a <;> simp [QuantumGroup.ReductiveDatum.gl]

/-- `E^(2)` at `(1, 2)` for `sl_4` merges a strand `1` and a strand `2` into a strand `3`. -/
theorem ladderPower_double_merge :
    ∃ hm, ladderPower 4 2 1 0 ![(1 : ℤ), 2] ![(3 : ℤ), 0] hTriple =
      PlanarWebCategory.homMk (mergeWeb (n := 4) (RatFunc ℚ) 1 2) hm := by
  have hb : IsBounded 4 ![(1 : ℤ), 2] ∧ IsBounded 4 ![(3 : ℤ), 0] :=
    ⟨fun a => by fin_cases a <;> simp, fun a => by fin_cases a <;> simp⟩
  have hd : rungDiagram 4 2 1 0 ![(1 : ℤ), 2] = mergeWeb (n := 4) (RatFunc ℚ) 1 2 := by
    simp [rungDiagram, leftUpright, rightUpright, rungE, labels, labelWord, strand, splitWeb,
      List.ofFn_succ]
  refine ⟨hd ▸ rungDiagram_mem 4 2 1 0 hTriple hb.1 hb.2, ?_⟩
  rw [ladderPower, dif_pos hb]
  exact PlanarWebCategory.homMk_congr hd

/-- Two rungs of label `1` in one direction are `[2]` times the rung of label `2`. -/
theorem ladderRung_square {n m : ℕ} {i : Fin (m - 1)} {lam mid mu : Fin m → ℤ}
    (hl : IsBounded n lam) (hm : IsBounded n mu)
    (h₁ : lam + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mid)
    (h₂ : mid + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu)
    (h : lam + (((2 : ℕ) : ℤ) * ((1 : ℤˣ) : ℤ)) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) :
    ladderRung n 1 i lam mid h₁ ≫ ladderRung n 1 i mid mu h₂ =
      QuantumGroup.qInt QuantumGroup.Udot.indeterminate 2 • ladderPower n 2 1 i lam mu h := by
  have e := ladderPower_succ_E n (r := 1) hl hm (by simpa using h₁) h₂ h
  exact e

/-- The ladders satisfy the commutator relation: the square switch. -/
theorem ladderRung_square_switch {n m : ℕ} {lam up down : Fin m → ℤ} (hl : IsBounded n lam)
    (i : Fin (m - 1)) (h₁ : lam + ((-1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = down)
    (h₁' : down + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = lam)
    (h₂ : lam + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = up)
    (h₂' : up + ((-1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = lam) :
    ladderRung n (-1) i lam down h₁ ≫ ladderRung n 1 i down lam h₁' -
        ladderRung n 1 i lam up h₂ ≫ ladderRung n (-1) i up lam h₂' =
      QuantumGroup.qInt QuantumGroup.Udot.indeterminate
        (lam (leftUpright i) - lam (rightUpright i)) • 𝟙 (weightObj n lam) :=
  (ladderRung_commutator n hl i h₁ h₁' h₂ h₂').trans (by
    simp [QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright])

/-- Rungs in opposite directions at neighbouring nodes commute: the relation `IH`. -/
theorem ladderRung_neighbours {n m : ℕ} {lam mu mu' nu : Fin m → ℤ} (hl : IsBounded n lam)
    {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (h₁ : lam + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu)
    (h₁' : mu + ((-1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root j = nu)
    (h₂ : lam + ((-1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root j = mu')
    (h₂' : mu' + ((1 : ℤˣ) : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = nu) :
    ladderRung n 1 i lam mu h₁ ≫ ladderRung n (-1) j mu nu h₁' =
      ladderRung n (-1) j lam mu' h₂ ≫ ladderRung n 1 i mu' nu h₂' :=
  ladderRung_commute_of_lt n hl (by omega) (fun _ => rfl) h₁ h₁' h₂ h₂'

/-- The rungs of neighbouring nodes satisfy the Serre relation. -/
theorem ladderRung_serre_relation {n m : ℕ} {lam nu μ₁ ν₁ μ₂ ν₂ μ₃ ν₃ : Fin m → ℤ}
    (hl : IsBounded n lam) {e : ℤˣ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (a₁ : lam + signedRoot e j = μ₁) (b₁ : μ₁ + signedRoot e i = ν₁)
    (c₁ : ν₁ + signedRoot e i = nu)
    (a₂ : lam + signedRoot e i = μ₂) (b₂ : μ₂ + signedRoot e j = ν₂)
    (c₂ : ν₂ + signedRoot e i = nu)
    (a₃ : lam + signedRoot e i = μ₃) (b₃ : μ₃ + signedRoot e i = ν₃)
    (c₃ : ν₃ + signedRoot e j = nu) :
    ladderRung n e j lam μ₁ a₁ ≫ ladderRung n e i μ₁ ν₁ b₁ ≫ ladderRung n e i ν₁ nu c₁ +
        ladderRung n e i lam μ₃ a₃ ≫ ladderRung n e i μ₃ ν₃ b₃ ≫ ladderRung n e j ν₃ nu c₃ =
      QuantumGroup.qInt QuantumGroup.Udot.indeterminate 2 •
        (ladderRung n e i lam μ₂ a₂ ≫ ladderRung n e j μ₂ ν₂ b₂ ≫
          ladderRung n e i ν₂ nu c₂) :=
  sub_eq_zero.1 (ladderRung_serre n hl (Or.inl hij) a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃)

/-- The straight ladder is not zero. -/
theorem ladderRung_ne_zero : ladderRung 3 1 0 ![(0 : ℤ), 1] ![(1 : ℤ), 0] hE ≠ 0 := by
  intro h
  have h' : (𝟙 (weightObj 3 ![(1 : ℤ), 0]) : _ ⟶ _) = 0 := by
    calc (𝟙 (weightObj 3 ![(1 : ℤ), 0]) : _ ⟶ _)
        = eqToHom (congrArg PlanarWebCategory.mk (word_eq 3).symm) ≫
            eqToHom (congrArg PlanarWebCategory.mk (word_eq 3)) := by simp
      _ = 0 := by rw [← ladderRung_E_straight, h]; simp
  have : Fact (∀ k : ℕ, k ≠ 0 → QuantumGroup.Udot.indeterminate ^ k ≠ 1) := ⟨fun k hk he => by
    have := QuantumGroup.ratFuncX_zpow_eq_one (k : ℤ) ((zpow_natCast _ k).trans he)
    omega⟩
  have hmem := Hom₂.mk_eq_zero_iff.1 h'
  let w : List (Finset (Fin 3)) := [{0}]
  have hs : Finsupp.single w (1 : RatFunc ℚ) ∈ Finsupp.supported (RatFunc ℚ) (RatFunc ℚ)
      ((model 3 QuantumGroup.Udot.indeterminate).states (weightObj 3 ![(1 : ℤ), 0]).word) := by
    refine Finsupp.single_mem_supported _ _ ?_
    simp [weightObj, labelWord, labels, strand, List.ofFn_succ, w, model, StrandModel.states,
      stateOk]
  simpa using DFunLike.congr_fun (modelRel _ hmem _ hs) w

end ladders

section functor

open QuantumGroup

variable {n m : ℕ}

/-- The generator is the class of its one-letter word. -/
theorem wordClass_eq_glGen (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (hs : lam + UdotOver.wt (ReductiveDatum.gl m).root [(e, i)] = mu) :
    Udot.wordClass (glCartan m) _ (ReductiveDatum.gl m).coroot lam mu [(e, i)] hs =
      glGen e i lam mu (by simpa [UdotOver.wt] using hs) :=
  Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ _ _ lam) (by
    simp [UdotOver.word, UdotOver.divWordFree, dividedPowerB, qFactorial, qInt_one]))

/-- `(E F - F E) 1_λ = [λ_i - λ_(i+1)] 1_λ` in the idempotented quantum group of `gl_2`. -/
theorem glUdot_commutator (i : Fin (2 - 1)) (lam up down : Fin 2 → ℤ)
    (h₁ : lam + ((1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root i = up)
    (h₂ : up + ((-1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root i = lam)
    (h₃ : lam + ((-1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root i = down)
    (h₄ : down + ((1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root i = lam) :
    UdotOver.comp (glCartan 2) (ReductiveDatum.gl 2).root (ReductiveDatum.gl 2).coroot
        (RatFunc ℚ) Udot.indeterminate lam down lam (glGen 1 i down lam h₄)
          (glGen (-1) i lam down h₃) -
      UdotOver.comp (glCartan 2) (ReductiveDatum.gl 2).root (ReductiveDatum.gl 2).coroot
        (RatFunc ℚ) Udot.indeterminate lam up lam (glGen (-1) i up lam h₂)
          (glGen 1 i lam up h₁) =
      qInt Udot.indeterminate (lam 0 - lam 1) •
        (UdotOver.one (glCartan 2) (ReductiveDatum.gl 2).root (ReductiveDatum.gl 2).coroot
          (RatFunc ℚ) Udot.indeterminate lam : GlUdotHom lam lam) := by
  fin_cases i
  apply Subtype.ext
  refine (Submodule.Quotient.eq _).2 ?_
  refine Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨0, [], ?_⟩)))
  simp [UdotOver.word, UdotOver.divWordFree, UdotOver.wt, dividedPowerB, qFactorial, qInt_one,
    ReductiveDatum.gl, glCartan, CartanDatum.typeA, CartanDatum.ofSymm,
    Algebra.algebraMap_eq_smul_one]

/-- Two functors of skew Howe duality agree on every product of generators. -/
theorem skewHowe_word (S T : SkewHoweFunctor n m) :
    ∀ (w : List (ℤˣ × Fin (m - 1))) (lam mu : Fin m → ℤ)
      (hw : lam + UdotOver.wt (ReductiveDatum.gl m).root w = mu),
      S.map lam mu (Udot.wordClass (glCartan m) _ (ReductiveDatum.gl m).coroot lam mu w hw) =
        T.map lam mu (Udot.wordClass (glCartan m) _ (ReductiveDatum.gl m).coroot lam mu w hw) := by
  intro w
  induction w with
  | nil =>
    intro lam mu hw
    obtain rfl : lam = mu := by simpa [UdotOver.wt] using hw
    by_cases hb : IsBounded n lam
    · exact (S.map_one lam hb).trans (T.map_one lam hb).symm
    · rw [S.map_of_not_bounded _ _ fun h => hb h.1, T.map_of_not_bounded _ _ fun h => hb h.1]
  | cons s w ih =>
    intro lam mu hw
    obtain ⟨e, i⟩ := s
    have hs : lam + UdotOver.wt (ReductiveDatum.gl m).root w +
        UdotOver.wt (ReductiveDatum.gl m).root [(e, i)] = mu := by
      rw [← hw]; simp [UdotOver.wt]; abel
    rw [Udot.wordClass_cons _ _ _ lam _ mu (e, i) w rfl hs hw,
      wordClass_eq_glGen e i _ mu hs]
    refine (S.map_comp _ _ _ _ _).trans (Eq.trans ?_ (T.map_comp _ _ _ _ _).symm)
    rw [ih, S.map_gen, T.map_gen]

/-- A functor of skew Howe duality is determined by the generators. -/
theorem skewHowe_unique (S T : SkewHoweFunctor n m) : S.map = T.map := by
  funext lam mu
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, hy⟩ := x
  suffices h : ∃ hy' : y ∈ UdotOver.homSubmodule (glCartan m) (ReductiveDatum.gl m).root
      (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu,
      S.map lam mu ⟨y, hy'⟩ = T.map lam mu ⟨y, hy'⟩ from h.2
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨Submodule.subset_span ⟨v, hv, rfl⟩, skewHowe_word S T v lam mu hv⟩
  | zero => exact ⟨Submodule.zero_mem _, (map_zero _).trans (map_zero _).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha', ha⟩ := ha
    obtain ⟨hb', hb⟩ := hb
    exact ⟨Submodule.add_mem _ ha' hb',
      (map_add (S.map lam mu) (⟨a, ha'⟩ : GlUdotHom lam mu) ⟨b, hb'⟩).trans
        ((congrArg₂ (· + ·) ha hb).trans
          (map_add (T.map lam mu) (⟨a, ha'⟩ : GlUdotHom lam mu) ⟨b, hb'⟩).symm)⟩
  | smul c a _ ha =>
    obtain ⟨ha', ha⟩ := ha
    exact ⟨Submodule.smul_mem _ c ha',
      (map_smul (S.map lam mu) c (⟨a, ha'⟩ : GlUdotHom lam mu)).trans
        ((congrArg (c • ·) ha).trans
          (map_smul (T.map lam mu) c (⟨a, ha'⟩ : GlUdotHom lam mu)).symm)⟩

/-- The commutator relation lands on the square switch. -/
theorem skewHowe_switch (S : SkewHoweFunctor n 2) (lam up : Fin 2 → ℤ)
    (h₁ : lam + ((1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root 0 = up)
    (h₂ : up + ((-1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root 0 = lam)
    (down : Fin 2 → ℤ)
    (h₃ : lam + ((-1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root 0 = down)
    (h₄ : down + ((1 : ℤˣ) : ℤ) • (ReductiveDatum.gl 2).root 0 = lam)
    (hb : IsBounded n lam) :
    ladderRung n (-1) 0 lam down h₃ ≫ ladderRung n 1 0 down lam h₄ -
        ladderRung n 1 0 lam up h₁ ≫ ladderRung n (-1) 0 up lam h₂ =
      qInt Udot.indeterminate (lam 0 - lam 1) • 𝟙 (weightObj n lam) := by
  rw [← S.map_gen, ← S.map_gen, ← S.map_gen, ← S.map_gen, ← S.map_comp, ← S.map_comp,
    ← S.map_one lam hb]
  refine (map_sub (S.map lam lam) _ _).symm.trans (Eq.trans ?_ (map_smul (S.map lam lam) _ _))
  exact congrArg _ (glUdot_commutator 0 lam up down h₁ h₂ h₃ h₄)

/-- What passes a weight that is not `n`-bounded goes to zero. -/
theorem skewHowe_through_unbounded (S : SkewHoweFunctor n m) (lam mu nu : Fin m → ℤ)
    (hmu : ¬ IsBounded n mu) (x : GlUdotHom mu nu) (y : GlUdotHom lam mu) :
    S.map lam nu (UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root
      (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu nu x y) = 0 := by
  rw [S.map_comp, S.map_of_not_bounded lam mu fun h => hmu h.2]
  exact Limits.zero_comp

/-- For one upright: an element goes to its scalar times the vertical strand. -/
noncomputable def oneUpright (n : ℕ) : SkewHoweFunctor n 1 where
  map lam mu :=
    if h : lam = mu ∧ IsBounded n lam then
      (LinearMap.toSpanSingleton (RatFunc ℚ) (weightObj n lam ⟶ weightObj n mu)
        (eqToHom (congrArg (weightObj n) h.1))).comp (OneUpright.coeff lam mu)
    else 0
  map_of_not_bounded lam mu hb := by
    rw [dif_neg]
    rintro ⟨rfl, h⟩
    exact hb ⟨h, h⟩
  map_one lam hb := by
    rw [dif_pos ⟨rfl, hb⟩]
    change OneUpright.coeff lam lam _ • eqToHom (congrArg (weightObj n) (Eq.refl lam)) = _
    rw [OneUpright.coeff_one, one_smul, eqToHom_refl]
  map_comp lam mu nu x y := by
    by_cases hm : lam = nu
    swap
    · refine (LinearMap.congr_arg (OneUpright.eq_zero_of_ne hm _)).trans ?_
      rw [dif_neg fun h => hm h.1]
      by_cases hl : lam = mu
      · subst hl
        obtain rfl := OneUpright.eq_zero_of_ne hm x
        simp only [map_zero, Limits.comp_zero]
      · obtain rfl := OneUpright.eq_zero_of_ne hl y
        simp only [map_zero, Limits.zero_comp]
    subst hm
    by_cases hl : lam = mu
    swap
    · obtain rfl := OneUpright.eq_zero_of_ne hl y
      have hp : (UdotOver.comp (glCartan 1) (ReductiveDatum.gl 1).root
          (ReductiveDatum.gl 1).coroot (RatFunc ℚ) Udot.indeterminate lam mu lam x 0 :
            GlUdotHom lam lam) = (0 : GlUdotHom lam lam) :=
        map_zero (UdotOver.comp (glCartan 1) (ReductiveDatum.gl 1).root
          (ReductiveDatum.gl 1).coroot (RatFunc ℚ) Udot.indeterminate lam mu lam x)
      refine (LinearMap.congr_arg hp).trans ?_
      simp only [map_zero, Limits.zero_comp]
      exact map_zero (dite
        (α := GlUdotHom lam lam →ₗ[RatFunc ℚ] (weightObj n lam ⟶ weightObj n lam))
        _ _ _)
    subst hl
    by_cases hb : IsBounded n lam
    · rw [dif_pos ⟨rfl, hb⟩]
      change OneUpright.coeff lam lam _ • eqToHom (congrArg (weightObj n) (Eq.refl lam)) =
        (OneUpright.coeff lam lam y • eqToHom (congrArg (weightObj n) (Eq.refl lam))) ≫
          (OneUpright.coeff lam lam x • eqToHom (congrArg (weightObj n) (Eq.refl lam)))
      rw [OneUpright.coeff_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, eqToHom_refl,
        Category.comp_id, mul_comm]
    · rw [dif_neg fun h => hb h.2]
      simp only [LinearMap.zero_apply, Limits.zero_comp]
      rfl
  map_power _ _ i := i.elim0

/-- A functor of skew Howe duality exists for any numbers of labels and uprights. -/
theorem exists_skewHowe (n m : ℕ) : ∃ S : SkewHoweFunctor n m,
    ∀ lam, IsBounded n lam → S.map lam lam (UdotOver.one (glCartan m) (ReductiveDatum.gl m).root
      (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam) = 𝟙 (weightObj n lam) :=
  let ⟨S⟩ := nonempty_skewHoweFunctor n m
  ⟨S, S.map_one⟩

/-- The divided power with exponent `0` at the weight `(1, 0)` of `gl_2`, the idempotent of this
weight, is not zero. -/
theorem glPower_zero_ne_zero :
    glPower 0 1 0 ![(1 : ℤ), 0] ![(1 : ℤ), 0] (by simp) ≠
      (0 : GlUdotHom ![(1 : ℤ), 0] ![(1 : ℤ), 0]) := by
  intro h
  obtain ⟨S, hS⟩ := exists_skewHowe 3 2
  have h1 := hS ![(1 : ℤ), 0] fun a => by fin_cases a <;> simp
  have he : glPower 0 1 0 ![(1 : ℤ), 0] ![(1 : ℤ), 0] (by simp) =
      (UdotOver.one (glCartan 2) (ReductiveDatum.gl 2).root (ReductiveDatum.gl 2).coroot
        (RatFunc ℚ) Udot.indeterminate ![(1 : ℤ), 0] : GlUdotHom ![(1 : ℤ), 0] ![(1 : ℤ), 0]) :=
    Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ _ _ _) (by
      simp [UdotOver.divWordFree, dividedPowerB, qFactorial]))
  have h0 : (𝟙 (weightObj 3 ![(1 : ℤ), 0]) : _ ⟶ _) = 0 :=
    h1.symm.trans ((congrArg (S.map _ _) (he.symm.trans h)).trans (map_zero (S.map _ _)))
  refine ladderRung_ne_zero ?_
  rw [← Category.comp_id (ladderRung 3 1 0 ![(0 : ℤ), 1] ![(1 : ℤ), 0] hE), h0]
  exact Limits.comp_zero

/-- The image in `U̇_q(gl_m)` of a ladder of two rungs goes to that ladder. -/
theorem skewHowe_two_rungs (S : SkewHoweFunctor n m) (r r' : ℕ) (e e' : ℤˣ) (i i' : Fin (m - 1))
    (lam mu nu : Fin m → ℤ)
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu)
    (h' : mu + ((r' : ℤ) * (e' : ℤ)) • (ReductiveDatum.gl m).root i' = nu) :
    S.map lam nu (UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root
        (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu nu
        (glPower r' e' i' mu nu h') (glPower r e i lam mu h)) =
      ladderPower n r e i lam mu h ≫ ladderPower n r' e' i' mu nu h' := by
  rw [S.map_comp, S.map_power, S.map_power]

theorem oneUpright_map_one (n : ℕ) (lam : Fin 1 → ℤ) (hb : IsBounded n lam) :
    (oneUpright n).map lam lam (UdotOver.one (glCartan 1) (ReductiveDatum.gl 1).root
      (ReductiveDatum.gl 1).coroot (RatFunc ℚ) Udot.indeterminate lam) = 𝟙 (weightObj n lam) :=
  (oneUpright n).map_one lam hb

/-- The morphisms between weights of different total are zero. -/
theorem glUdotHom_eq_zero_of_sum_ne {lam mu : Fin m → ℤ} (h : ∑ a, lam a ≠ ∑ a, mu a)
    (x : GlUdotHom lam mu) : x = 0 := by
  have hs : ∀ v : List (ℤˣ × Fin (m - 1)),
      ∑ a, UdotOver.wt (ReductiveDatum.gl m).root v a = 0 := fun v => by
    induction v with
    | nil => simp [UdotOver.wt]
    | cons s v ih =>
      simp only [UdotOver.wt, List.map_cons, List.sum_cons, Pi.add_apply,
        Finset.sum_add_distrib] at ih ⊢
      rw [ih, add_zero]
      simp [ReductiveDatum.gl, ← Finset.mul_sum, Finset.sum_sub_distrib]
  obtain ⟨y, hy⟩ := x
  refine Subtype.ext (?_ : y = 0)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, -⟩ := hy
    exact (h (by rw [← hv]; simp [Finset.sum_add_distrib, hs])).elim
  | zero => rfl
  | add a b _ _ ha hb => rw [ha, hb, add_zero]
  | smul c a _ ha => rw [ha, smul_zero]

/-- `(E_i F_i - F_i E_i) 1_λ = [λ_i - λ_(i+1)] 1_λ` in the idempotented quantum group of `gl_m`. -/
theorem glUdot_commutator_gl (i : Fin (m - 1)) (lam up down : Fin m → ℤ)
    (h₁ : lam + ((1 : ℤˣ) : ℤ) • (ReductiveDatum.gl m).root i = up)
    (h₂ : up + ((-1 : ℤˣ) : ℤ) • (ReductiveDatum.gl m).root i = lam)
    (h₃ : lam + ((-1 : ℤˣ) : ℤ) • (ReductiveDatum.gl m).root i = down)
    (h₄ : down + ((1 : ℤˣ) : ℤ) • (ReductiveDatum.gl m).root i = lam) :
    UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot
        (RatFunc ℚ) Udot.indeterminate lam down lam (glGen 1 i down lam h₄)
          (glGen (-1) i lam down h₃) -
      UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot
        (RatFunc ℚ) Udot.indeterminate lam up lam (glGen (-1) i up lam h₂)
          (glGen 1 i lam up h₁) =
      qInt Udot.indeterminate (lam (leftUpright i) - lam (rightUpright i)) •
        (UdotOver.one (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot
          (RatFunc ℚ) Udot.indeterminate lam : GlUdotHom lam lam) := by
  apply Subtype.ext
  refine (Submodule.Quotient.eq _).2 ?_
  refine Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨i, [], ?_⟩)))
  simp [UdotOver.word, UdotOver.divWordFree, UdotOver.wt, dividedPowerB, qFactorial, qInt_one,
    ReductiveDatum.gl, glCartan, CartanDatum.typeA, CartanDatum.ofSymm,
    Algebra.algebraMap_eq_smul_one, leftUpright, rightUpright]

/-- Twice a generator is `[2]` times its second divided power. -/
theorem glGen_square (e : ℤˣ) (i : Fin (m - 1)) (lam mu nu : Fin m → ℤ)
    (h₁ : lam + (e : ℤ) • (ReductiveDatum.gl m).root i = mu)
    (h₂ : mu + (e : ℤ) • (ReductiveDatum.gl m).root i = nu)
    (h : lam + (((2 : ℕ) : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = nu) :
    UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot
        (RatFunc ℚ) Udot.indeterminate lam mu nu (glGen e i mu nu h₂) (glGen e i lam mu h₁) =
      qInt Udot.indeterminate 2 • (glPower 2 e i lam nu h : GlUdotHom lam nu) :=
  (glPower_succ 1 e i (by simpa using h₁) h₂ h₁ (by simpa using h₂) h).1

/-- A generator between bounded weights is not zero: `E 1_(0,1)` of `gl_2`. -/
theorem glGen_ne_zero :
    glGen 1 0 ![(0 : ℤ), 1] ![(1 : ℤ), 0] hE ≠ (0 : GlUdotHom ![(0 : ℤ), 1] ![(1 : ℤ), 0]) := by
  intro h
  obtain ⟨S, -⟩ := exists_skewHowe 3 2
  refine ladderRung_ne_zero ?_
  rw [← S.map_gen, h]
  exact map_zero _

/-- The functor of skew Howe duality exists and is unique. -/
theorem skewHowe_exists_unique (n m : ℕ) :
    Nonempty (SkewHoweFunctor n m) ∧ ∀ S T : SkewHoweFunctor n m, S = T := by
  refine ⟨nonempty_skewHoweFunctor n m, fun S T => ?_⟩
  have h := skewHowe_unique S T
  cases S
  cases T
  cases h
  rfl

/-- Linear maps that respect units and products and send each generator to its ladder send each
divided power to the rung of that label. -/
theorem divided_powers_follow
    (φ : ∀ lam mu : Fin m → ℤ,
      GlUdotHom lam mu →ₗ[RatFunc ℚ] (weightObj n lam ⟶ weightObj n mu))
    (h0 : ∀ lam mu, ¬ (IsBounded n lam ∧ IsBounded n mu) → φ lam mu = 0)
    (h1 : ∀ lam, IsBounded n lam → φ lam lam (UdotOver.one (glCartan m)
      (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam) =
        𝟙 _)
    (hc : ∀ lam mu nu (x : GlUdotHom mu nu) (y : GlUdotHom lam mu),
      φ lam nu (UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root
        (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu nu x y) =
          φ lam mu y ≫ φ mu nu x)
    (hg : ∀ e i lam mu h, φ lam mu (glGen e i lam mu h) = ladderRung n e i lam mu h)
    (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    φ lam mu (glPower r e i lam mu h) = ladderPower n r e i lam mu h :=
  map_glPower φ h0 h1 hc hg r e i lam mu h

/-- The space of endomorphisms of the weight `(1, 0)` of `gl_2` is not zero. -/
theorem glUdotHom_nontrivial : Nontrivial (GlUdotHom ![(1 : ℤ), 0] ![(1 : ℤ), 0]) :=
  ⟨_, _, glPower_zero_ne_zero⟩

/-- For one upright, where no rung exists, an element at a bounded weight goes to its scalar times
the vertical strand. -/
theorem skewHowe_oneUpright (S : SkewHoweFunctor n 1) (lam : Fin 1 → ℤ) (hb : IsBounded n lam)
    (x : GlUdotHom lam lam) :
    S.map lam lam x = OneUpright.coeff lam lam x • 𝟙 (weightObj n lam) := by
  rw [(skewHowe_exists_unique n 1).2 S (oneUpright n)]
  simp only [oneUpright]
  rw [dif_pos ⟨trivial, hb⟩]
  rfl

/-- For one upright the idempotent of a weight that is not bounded goes to zero. -/
theorem skewHowe_oneUpright_unbounded (S : SkewHoweFunctor n 1) (lam : Fin 1 → ℤ)
    (hb : ¬ IsBounded n lam) :
    S.map lam lam (UdotOver.one (glCartan 1) (ReductiveDatum.gl 1).root
      (ReductiveDatum.gl 1).coroot (RatFunc ℚ) Udot.indeterminate lam) = 0 := by
  rw [S.map_of_not_bounded lam lam fun h => hb h.1]
  rfl

/-- For every `n ≥ 1` the rung from `(0, 1)` to `(1, 0)` is a straight strand. -/
theorem ladderRung_straight (hn : 1 ≤ n) :
    ladderRung n 1 0 ![(0 : ℤ), 1] ![(1 : ℤ), 0] hE =
      eqToHom (congrArg PlanarWebCategory.mk (word_eq n)) := by
  have hb : IsBounded n ![(0 : ℤ), 1] ∧ IsBounded n ![(1 : ℤ), 0] :=
    ⟨fun a => by fin_cases a <;> simp [hn], fun a => by fin_cases a <;> simp [hn]⟩
  rw [ladderRung, ladderPower, dif_pos hb, PlanarWebCategory.eqToHom_eq_homMk]
  refine PlanarWebCategory.homMk_congr ?_
  simp [rungDiagram, leftUpright, rightUpright, rungE, labels, labelWord, strand, splitWeb,
    mergeWeb, List.ofFn_succ, show ¬ n < 1 by omega]

/-- For every `n ≥ 1` the rung back from `(1, 0)` to `(0, 1)` is a straight strand. -/
theorem ladderRung_straight_back (hn : 1 ≤ n) :
    ladderRung n (-1) 0 ![(1 : ℤ), 0] ![(0 : ℤ), 1] hF =
      eqToHom (congrArg PlanarWebCategory.mk (word_eq n).symm) := by
  have hb : IsBounded n ![(1 : ℤ), 0] ∧ IsBounded n ![(0 : ℤ), 1] :=
    ⟨fun a => by fin_cases a <;> simp [hn], fun a => by fin_cases a <;> simp [hn]⟩
  rw [ladderRung, ladderPower, dif_pos hb, PlanarWebCategory.eqToHom_eq_homMk]
  refine PlanarWebCategory.homMk_congr ?_
  simp [rungDiagram, leftUpright, rightUpright, rungF, labels, labelWord, strand, splitWeb,
    mergeWeb, List.ofFn_succ, show ¬ n < 1 by omega, show ¬ ((-1 : ℤˣ) = 1) by decide]

/-- `E 1_(0,1)` goes to the straight strand, with coefficient `1`. -/
theorem skewHowe_straight (hn : 1 ≤ n) (S : SkewHoweFunctor n 2) :
    S.map ![(0 : ℤ), 1] ![(1 : ℤ), 0] (glGen 1 0 ![(0 : ℤ), 1] ![(1 : ℤ), 0] hE) =
      eqToHom (congrArg PlanarWebCategory.mk (word_eq n)) := by
  rw [S.map_gen, ladderRung_straight hn]

/-- `F E 1_(0,1)`, a product that is no divided power, goes to the vertical strand. -/
theorem skewHowe_FE (hn : 1 ≤ n) (S : SkewHoweFunctor n 2) :
    S.map ![(0 : ℤ), 1] ![(0 : ℤ), 1] (UdotOver.comp (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate ![(0 : ℤ), 1] ![(1 : ℤ), 0]
        ![(0 : ℤ), 1] (glGen (-1) 0 ![(1 : ℤ), 0] ![(0 : ℤ), 1] hF)
        (glGen 1 0 ![(0 : ℤ), 1] ![(1 : ℤ), 0] hE)) = 𝟙 (weightObj n ![(0 : ℤ), 1]) := by
  rw [S.map_comp, S.map_gen, S.map_gen, ladderRung_straight hn, ladderRung_straight_back hn,
    eqToHom_trans, eqToHom_refl]

end functor

end FoamCat.SkewHoweTest
