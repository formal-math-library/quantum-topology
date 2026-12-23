/-
The homology of a complex with three generators and two arrows out of the middle one.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.FloerTheory.Invariance.SourceCancellation
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# Two arrows out of one generator

Let `a`, `b`, `c` be the generators of a complex with levels whose differential sends `[b, i]` to
`ε [c, i] + δ [a, i - 1]`, with a unit `ε`.  Then `b` and `c` cancel: over all levels, or over the
levels `i ≥ 0`, the homology is free on the classes of the pairs `[a, i]`.

## Main results

* `FloerAnalysis.TwoArrows.IsTwoArrows.pieces`: the parts of a degree.
* `FloerAnalysis.TwoArrows.IsTwoArrows.levelInfinityImage_eq_top`: every class is a value of `π`.
* `FloerAnalysis.TwoArrows.IsTwoArrows.isLevelTowerBottom_iff`: the bottom of the tower.
* `FloerAnalysis.TwoArrows.IsTwoArrows.nonempty_plus_equiv`,
  `FloerAnalysis.TwoArrows.IsTwoArrows.nonempty_infinity_equiv`: the homologies as modules.
-/

open scoped Polynomial LaurentPolynomial
open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.GradedTower
open FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology

noncomputable section

namespace FloerAnalysis.TwoArrows

variable {R : Type*} [CommRing R] {G : Type*} {κ : G → G → ℤ → R} {M : G → ℤ}
  {g : Fin 3 → G} {ε δ : R}

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {L : Set ℤ} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ κ x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential κ L (Finsupp.single (x, i) r) (y, k) = r * κ x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (κ x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | κ x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ κ x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] (F : Flavour)
    (hfin : ∀ x y, ∀ i ∈ F.levels, {k | k ∈ F.levels ∧ κ x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → κ x y n = 0) :
    Commute (lowerLevel R G F.levels) (levelDifferential κ F.levels) := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G F.levels (levelDifferential κ F.levels v) =
    levelDifferential κ F.levels (lowerLevel R G F.levels v)
  have h := open FloerTheory in lowerLevel_levelMap F hfin hneg v
  exact h

/-- The levels of the plus flavour go up for ever. -/
theorem add_one_mem_plus : ∀ i ∈ Flavour.plus.levels, i + 1 ∈ Flavour.plus.levels :=
  fun i (hi : 0 ≤ i) => show 0 ≤ i + 1 by omega

/-- The generators are `g 0`, `g 1`, `g 2`, and the counts are `ε` from the second to the third at
the multiplicity zero, `δ` from the second to the first at the multiplicity one, and zero. -/
structure IsTwoArrows (κ : G → G → ℤ → R) (g : Fin 3 → G) (ε δ : R) : Prop where
  /-- The three generators. -/
  bijective : Function.Bijective g
  /-- The counts. -/
  count_eq : ∀ i j n, κ (g i) (g j) n =
    if i = 1 ∧ j = 2 ∧ n = 0 then ε else if i = 1 ∧ j = 0 ∧ n = 1 then δ else 0

variable (H : IsTwoArrows κ g ε δ)
include H

theorem IsTwoArrows.finite : Finite G := Finite.of_surjective g H.bijective.2

theorem IsTwoArrows.hasFiniteSupport : HasFiniteSupport κ := by
  refine ⟨fun x y n hn => ?_, fun x y => (Set.toFinite {0, 1}).subset fun n hn => ?_⟩ <;>
    obtain ⟨i, rfl⟩ := H.bijective.2 x <;> obtain ⟨j, rfl⟩ := H.bijective.2 y
  · rw [H.count_eq, if_neg (by omega), if_neg (by omega)]
  · rw [Set.mem_ofPred_eq, H.count_eq] at hn
    split_ifs at hn with h h'
    exacts [Or.inl h.2.2, Or.inr h'.2.2, absurd rfl hn]

theorem IsTwoArrows.commute (F : Flavour) :
    Commute (lowerLevel R G F.levels) (levelDifferential κ F.levels) :=
  have := H.finite
  commute_lowerLevel F (fun x y i _ => finite_of_finite H.hasFiniteSupport.2 _ x y i)
    H.hasFiniteSupport.1

theorem IsTwoArrows.isGradedBy (h₀ : M (g 0) = M (g 1) + 1) (h₂ : M (g 1) = M (g 2) + 1) :
    IsGradedBy κ M where
  eq_zero_of_neg := H.hasFiniteSupport.1
  degree_eq x y n hne := by
    obtain ⟨i, rfl⟩ := H.bijective.2 x
    obtain ⟨j, rfl⟩ := H.bijective.2 y
    rw [H.count_eq] at hne
    split_ifs at hne with h h'
    · obtain ⟨rfl, rfl, rfl⟩ := h
      omega
    · obtain ⟨rfl, rfl, rfl⟩ := h'
      omega
    · exact absurd rfl hne

open Classical in
/-- A coordinate of the differential. -/
theorem IsTwoArrows.differential_apply (L : Set ℤ) (v : G × L →₀ R) (j : Fin 3) (k : L) :
    levelDifferential κ L v (g j, k) =
      if j = 2 then ε * v (g 1, k)
      else if h : j = 0 ∧ (k : ℤ) + 1 ∈ L then δ * v (g 1, ⟨(k : ℤ) + 1, h.2⟩) else 0 := by
  have := H.finite
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Finsupp.add_apply, ha, hb]
    split_ifs <;> simp [mul_add]
  | single p r =>
    obtain ⟨x, i⟩ := p
    obtain ⟨u, rfl⟩ := H.bijective.2 x
    rw [levelDifferential_single_apply fun x y i _ => finite_of_finite H.hasFiniteSupport.2 L x y i,
      H.count_eq]
    simp only [Finsupp.single_apply, Prod.mk.injEq, H.bijective.1.eq_iff, Subtype.ext_iff]
    by_cases hj : j = 2
    · subst hj
      simp only [true_and, if_true, show ¬ ((2 : Fin 3) = 0) from by decide, false_and, and_false,
        if_false, sub_eq_zero]
      split_ifs <;> ring
    · simp only [hj, false_and, and_false, if_false]
      by_cases h : j = 0 ∧ (k : ℤ) + 1 ∈ L
      · rw [dif_pos h]
        simp only [h.1, true_and, sub_eq_iff_eq_add, add_comm (1 : ℤ)]
        split_ifs <;> ring
      · rw [dif_neg h, if_neg, mul_zero]
        rintro ⟨-, hj0, hk⟩
        exact h ⟨hj0, (show (k : ℤ) + 1 = i by omega) ▸ i.2⟩

/-- The first generator is a cycle at each level. -/
theorem IsTwoArrows.differential_single {L : Set ℤ} (i : L) :
    levelDifferential κ L (Finsupp.single (g 0, i) 1) = 0 :=
  Finsupp.ext fun ⟨y, k⟩ => by
    obtain ⟨j, rfl⟩ := H.bijective.2 y
    rw [H.differential_apply]
    simp [H.bijective.1.eq_iff]

/-- A multiple of the first generator that bounds is zero. -/
theorem IsTwoArrows.eq_zero_of_mem_range (hε : IsUnit ε) {L : Set ℤ} (hL : ∀ i ∈ L, i + 1 ∈ L)
    {i : L} {r : R} (h : r • Finsupp.single (g 0, i) 1 ∈ LinearMap.range (levelDifferential κ L)) :
    r = 0 := by
  obtain ⟨u, hu⟩ := h
  have hi := hL i i.2
  have h1 := DFunLike.congr_fun hu (g 2, ⟨(i : ℤ) + 1, hi⟩)
  have h2 := DFunLike.congr_fun hu (g 0, i)
  rw [H.differential_apply] at h1 h2
  have hu1 : u (g 1, ⟨(i : ℤ) + 1, hi⟩) = 0 :=
    hε.mul_right_eq_zero.1 (by simpa [H.bijective.1.eq_iff] using h1)
  rw [if_neg (by decide), dif_pos ⟨rfl, hi⟩, hu1, mul_zero] at h2
  simpa using h2.symm

/-- Up to a boundary a cycle of one degree lies on the first generator. -/
theorem IsTwoArrows.exists_boundary (hε : IsUnit ε) (h₀ : M (g 0) = M (g 1) + 1)
    (h₂ : M (g 1) = M (g 2) + 1) {L : Set ℤ} (hL : ∀ i ∈ L, i + 1 ∈ L) {k : ℤ} {v : G × L →₀ R}
    (hv : levelDifferential κ L v = 0)
    (hs : v ∈ Finsupp.supported R R {p | levelDegree M p = k}) :
    ∃ u, ∀ (j : Fin 3) (i : L), (v - levelDifferential κ L u) (g j, i) ≠ 0 →
      j = 0 ∧ k = M (g 0) + 2 * i := by
  classical
  have hzero : ∀ (y : G) (i : L), M y + 2 * (i : ℤ) ≠ k → v (y, i) = 0 :=
    fun y i h => (Finsupp.mem_supported' R v).1 hs _ h
  obtain ⟨e, rfl⟩ := hε
  have hb : ∀ i : L, v (g 1, i) = 0 := fun i => by
    have h := H.differential_apply L v 2 i
    rw [hv, if_pos rfl, Finsupp.zero_apply] at h
    exact e.isUnit.mul_right_eq_zero.1 h.symm
  by_cases hk : ∃ j₀ : L, M (g 2) + 2 * (j₀ : ℤ) = k
  · obtain ⟨j₀, hj₀⟩ := hk
    refine ⟨Finsupp.single (g 1, j₀) (↑e⁻¹ * v (g 2, j₀)), fun j i hne => ?_⟩
    rw [Finsupp.sub_apply, H.differential_apply] at hne
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · refine ⟨rfl, ?_⟩
      by_contra hki
      refine hne ?_
      rw [hzero _ i (by omega), if_neg (by decide)]
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne, mul_zero, sub_zero]
        intro h'
        have : (i : ℤ) + 1 = j₀ := congrArg (fun p : G × L => (p.2 : ℤ)) h'
        omega
      · exact sub_zero 0
    · exact absurd (by simp [hb]) hne
    · refine absurd ?_ hne
      rw [if_pos rfl]
      by_cases e' : i = j₀
      · simp [e']
      · have : (i : ℤ) ≠ j₀ := fun h => e' (Subtype.ext h)
        rw [hzero _ i (by omega), Finsupp.single_eq_of_ne (by simp [e']), mul_zero, sub_zero]
  · push Not at hk
    refine ⟨0, fun j i hne => absurd ?_ hne⟩
    have hi := hk ⟨(i : ℤ) + 1, hL i i.2⟩
    rw [map_zero, sub_zero]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · exact hzero _ i (by simp only at hi; omega)
    · exact hb i
    · exact hzero _ i (hk i)

/-- The class of the first generator at a level. -/
def IsTwoArrows.firstClass {F : Flavour} (i : F.levels) : levelHomology κ F.levels :=
  cycleClass (H.commute F) (Finsupp.single (g 0, i) 1) (H.differential_single i)

/-- It has the degree of the pair. -/
theorem IsTwoArrows.firstClass_mem {F : Flavour} (i : F.levels) : H.firstClass i ∈
    homologyPiece (lowerLevel R G F.levels) (levelDifferential κ F.levels) (levelDegree M)
      (M (g 0) + 2 * i) :=
  cycleClass_mem_piece _ (Finsupp.single_mem_supported R 1 (by simp [levelDegree]))

section Pieces

variable (hε : IsUnit ε) {F : Flavour} (hF : ∀ i ∈ F.levels, i + 1 ∈ F.levels)
include hε hF

/-- No scalar kills it. -/
theorem IsTwoArrows.eq_zero_of_smul_firstClass {i : F.levels} {r : R}
    (h : Polynomial.C r • H.firstClass i = 0) : r = 0 :=
  H.eq_zero_of_mem_range hε hF ((cycleClass_eq_zero (H.commute F)).1
    ((C_smul_cycleClass (H.commute F) r _ _).symm.trans h))

variable (h₀ : M (g 0) = M (g 1) + 1) (h₂ : M (g 1) = M (g 2) + 1) {k : ℤ}
  {x : levelHomology κ F.levels} (hx : x ∈ homologyPiece (lowerLevel R G F.levels)
    (levelDifferential κ F.levels) (levelDegree M) k)
include h₀ h₂ hx

/-- The classes of its degree are its multiples. -/
theorem IsTwoArrows.exists_eq_smul {i : F.levels} (hi : k = M (g 0) + 2 * i) :
    ∃ r : R, x = Polynomial.C r • H.firstClass i := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute F) hx
  obtain ⟨u, hu⟩ := H.exists_boundary hε h₀ h₂ hF hv hs
  refine ⟨(v - levelDifferential κ F.levels u) (g 0, i), Eq.trans (cycleClass_eq _ ⟨u, ?_⟩)
    (C_smul_cycleClass (H.commute F) _ _ _).symm⟩
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  refine Finsupp.ext fun ⟨y, l⟩ => ?_
  obtain ⟨j, rfl⟩ := H.bijective.2 y
  by_cases h : (g j, l) = (g 0, i)
  · rw [h, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne h, smul_zero]
    by_contra hne
    obtain ⟨rfl, hl⟩ := hu j l (Ne.symm hne)
    exact h (Prod.ext rfl (Subtype.ext (by dsimp only; omega)))

omit hx in
/-- So this part is the ring. -/
theorem IsTwoArrows.nonempty_piece_equiv (i : F.levels) :
    Nonempty (homologyPiece (lowerLevel R G F.levels) (levelDifferential κ F.levels) (levelDegree M)
      (M (g 0) + 2 * i) ≃+ R) := by
  let f : R →+ polynomialHomology (lowerLevel R G F.levels) (levelDifferential κ F.levels) :=
    { toFun := fun r => Polynomial.C r • H.firstClass i
      map_zero' := (congrArg (· • H.firstClass i) (map_zero _)).trans (zero_smul _ _)
      map_add' := fun r s =>
        (congrArg (· • H.firstClass i) (map_add _ r s)).trans (add_smul _ _ _) }
  have hf : ∀ r, f r ∈ homologyPiece (lowerLevel R G F.levels) (levelDifferential κ F.levels)
      (levelDegree M) (M (g 0) + 2 * i) := fun r => by
    rw [show f r = _ from C_smul_cycleClass (H.commute F) r _ (H.differential_single i)]
    exact cycleClass_mem_piece (H.commute F) (Submodule.smul_mem _ r
      (Finsupp.single_mem_supported R 1 (by simp [levelDegree])))
  refine ⟨(AddEquiv.ofBijective (f.codRestrict _ hf) ⟨?_, fun y => ?_⟩).symm⟩
  · exact (injective_iff_map_eq_zero _).2 fun r hr =>
      H.eq_zero_of_smul_firstClass hε hF (congrArg Subtype.val hr)
  · exact (H.exists_eq_smul hε hF h₀ h₂ y.2 rfl).imp fun r hr => Subtype.ext hr.symm

/-- In the other degrees there is nothing. -/
theorem IsTwoArrows.eq_zero_of_mem_piece (hk : ∀ i : F.levels, k ≠ M (g 0) + 2 * i) : x = 0 := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute F) hx
  obtain ⟨u, hu⟩ := H.exists_boundary hε h₀ h₂ hF hv hs
  refine (cycleClass_eq_zero (H.commute F)).2 ⟨u, Eq.symm (sub_eq_zero.1 ?_)⟩
  refine Finsupp.ext fun ⟨y, i⟩ => ?_
  obtain ⟨j, rfl⟩ := H.bijective.2 y
  by_contra h
  exact hk i (hu j i h).2

end Pieces

section Degrees

variable (h₀ : M (g 0) = M (g 1) + 1) (h₂ : M (g 1) = M (g 2) + 1)
include h₀ h₂

open Classical in
/-- `π` keeps the class of the first generator at the levels `i ≥ 0` and kills the others. -/
theorem IsTwoArrows.mapsToPlus_firstClass (i : Flavour.infinity.levels) :
    LevelMapsToPlus κ (H.firstClass i)
      (if h : (i : ℤ) ∈ Flavour.plus.levels then H.firstClass ⟨i, h⟩ else 0) := by
  have := H.finite
  refine (mapsToPlus_iff (H.isGradedBy h₀ h₂) _ _ _).2 ?_
  split_ifs with h
  · refine cycleClass_eq _ ⟨0, ?_⟩
    rw [map_zero, eq_comm, sub_eq_zero]
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [projection_apply, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr (by simp [Prod.ext_iff, Subtype.ext_iff]) rfl rfl
  · refine Eq.symm ((cycleClass_eq_zero _).2 ⟨0, ?_⟩)
    rw [map_zero, eq_comm]
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [projection_apply, Finsupp.single_eq_of_ne, Finsupp.zero_apply]
    intro h'
    have : (k : ℤ) = i := congrArg (fun p : G × Flavour.infinity.levels => (p.2 : ℤ)) h'
    exact h (this ▸ k.2)

variable (hε : IsUnit ε)
include hε

/-- So every class of the plus homology is in the image. -/
theorem IsTwoArrows.levelInfinityImage_eq_top : levelInfinityImage κ = ⊤ := by
  classical
  have := H.finite
  have hG := H.isGradedBy h₀ h₂
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨s, rfl⟩ := (isInternal_piece hG Flavour.plus).2 x
  induction s using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add s t hs ht =>
    rw [map_add]
    exact add_mem hs ht
  | of k y =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hk : ∃ i : Flavour.plus.levels, k = M (g 0) + 2 * i
    · obtain ⟨i, hi⟩ := hk
      obtain ⟨r, hr⟩ := H.exists_eq_smul hε add_one_mem_plus h₀ h₂ y.2 hi
      rw [hr]
      refine Submodule.smul_mem _ _ ((mem_infinityImage_iff hG _).2 ⟨H.firstClass ⟨i, trivial⟩, ?_⟩)
      have := H.mapsToPlus_firstClass h₀ h₂ ⟨i, trivial⟩
      rwa [dif_pos i.2] at this
    · push Not at hk
      rw [H.eq_zero_of_mem_piece hε add_one_mem_plus h₀ h₂ y.2 hk]
      exact zero_mem _

/-- **The parts of a degree**: in the plus homology there is one copy of the ring in each degree
`M (g 0) + 2 i` with `i ≥ 0`, in the infinity homology one for every `i`, and nothing else. -/
theorem IsTwoArrows.pieces :
    ((∀ i : ℕ, Nonempty (levelPlusPiece κ M (M (g 0) + 2 * i) ≃+ R)) ∧
      ∀ k, (∀ i : ℕ, k ≠ M (g 0) + 2 * i) → levelPlusPiece κ M k = ⊥) ∧
    (∀ i : ℤ, Nonempty (levelInfinityPiece κ M (M (g 0) + 2 * i) ≃+ R)) ∧
      ∀ k, (∀ i : ℤ, k ≠ M (g 0) + 2 * i) → levelInfinityPiece κ M k = ⊥ := by
  have hF : ∀ i ∈ Flavour.infinity.levels, i + 1 ∈ Flavour.infinity.levels := fun _ _ => trivial
  refine ⟨⟨fun i => H.nonempty_piece_equiv hε add_one_mem_plus h₀ h₂ ⟨i, Int.natCast_nonneg i⟩,
      fun k hk => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
        H.eq_zero_of_mem_piece hε add_one_mem_plus h₀ h₂ hx fun ⟨i, hi⟩ => ?_⟩,
    fun i => H.nonempty_piece_equiv hε hF h₀ h₂ ⟨i, trivial⟩,
    fun k hk => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
      H.eq_zero_of_mem_piece hε hF h₀ h₂ hx fun i => hk i⟩
  lift i to ℕ using hi
  exact hk i

/-- The least degree of a class with a property that the class of the first generator at the level
zero has and zero has not. -/
theorem IsTwoArrows.isLeast_degree {Q : levelHomology κ Flavour.plus.levels → Prop}
    (hQ : Q (H.firstClass ⟨0, le_refl (0 : ℤ)⟩)) (hQ₀ : ¬ Q 0) (α : ℚ) :
    IsLeast {q : ℚ | ∃ (k : ℤ) (x : levelHomology κ Flavour.plus.levels),
      x ∈ levelPlusPiece κ M k ∧ Q x ∧ q = k + α} (M (g 0) + α) := by
  refine ⟨⟨M (g 0), _, ?_, hQ, rfl⟩, ?_⟩
  · have := H.firstClass_mem (M := M) (⟨0, le_refl (0 : ℤ)⟩ : Flavour.plus.levels)
    rwa [mul_zero, add_zero] at this
  · rintro q ⟨k, y, hy, hQy, rfl⟩
    by_contra hlt
    have hk : k < M (g 0) := by
      by_contra h'
      exact hlt (add_le_add (Int.cast_le.2 (not_lt.1 h')) le_rfl)
    refine hQ₀ ?_
    rwa [H.eq_zero_of_mem_piece hε add_one_mem_plus h₀ h₂ hy fun i => ?_] at hQy
    have : (0 : ℤ) ≤ i := i.2
    omega

/-- **The bottom of the tower is the degree of the first generator.** -/
theorem IsTwoArrows.isLevelTowerBottom_iff [Nontrivial R] (α d : ℚ) :
    IsLevelTowerBottom κ M α d ↔ d = M (g 0) + α := by
  have h := H.isLeast_degree h₀ h₂ hε
    (Q := fun x => x ∈ levelInfinityImage κ ∧ ∀ r : R, r ≠ 0 → Polynomial.C r • x ≠ 0)
    ⟨H.levelInfinityImage_eq_top h₀ h₂ hε ▸ Submodule.mem_top,
      fun r hr h => hr (H.eq_zero_of_smul_firstClass hε add_one_mem_plus h)⟩
    (fun h => h.2 1 one_ne_zero (smul_zero _)) α
  simp only [and_assoc] at h
  exact ⟨fun hd => IsLeast.unique hd h, fun hd => hd ▸ h⟩

end Degrees

/-- **The two generators joined by a unit cancel**: in every flavour one generator is left. -/
theorem IsTwoArrows.nonempty_linearEquiv (hε : IsUnit ε) (F : Flavour) :
    Nonempty (levelHomology κ F.levels ≃ₗ[R[X]]
      levelHomology (fun (_ _ : Unit) (_ : ℤ) => (0 : R)) F.levels) := by
  classical
  obtain ⟨u, rfl⟩ := hε
  let e : Unit ⊕ (Unit ⊕ Unit) ≃ G :=
    (Equiv.ofBijective (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2) :
      Unit ⊕ (Unit ⊕ Unit) → Fin 3) (by decide)).trans (Equiv.ofBijective g H.bijective)
  let f : G → Unit → ℤ → R := fun x _ n =>
    if x = g 0 ∧ n = 0 then 1 else if x = g 2 ∧ n = 1 then -(↑u⁻¹ * δ) else 0
  have hf : ∀ j n, f (g j) () n =
      if j = 0 ∧ n = 0 then 1 else if j = 2 ∧ n = 1 then -(↑u⁻¹ * δ) else 0 := fun j n => by
    simp only [f, H.bijective.1.eq_iff]
  have hfs : HasFiniteSupport f := by
    refine ⟨fun x _ n hn => ?_, fun x _ => (Set.toFinite {0, 1}).subset fun n hn => ?_⟩
    · simp only [f]
      rw [if_neg (by omega), if_neg (by omega)]
    · simp only [f, Set.mem_ofPred_eq] at hn
      split_ifs at hn with h h'
      exacts [Or.inl h.2, Or.inr h'.2, absurd rfl hn]
  refine FloerTheory.nonempty_linearEquiv_of_sourceMatching e
    (c := fun (_ _ : Unit) (_ : ℤ) => (0 : R)) ⟨fun _ _ _ _ => rfl, by simp⟩ H.hasFiniteSupport
    hfs ?_ ?_
    (fun _ => ?_) (fun _ => ?_) ?_ F
  · funext x z n
    refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => ?_
    obtain ⟨i, rfl⟩ := H.bijective.2 x
    obtain ⟨j, rfl⟩ := H.bijective.2 y
    obtain ⟨l, rfl⟩ := H.bijective.2 z
    by_cases hj : j = 1
    · subst hj
      rw [H.count_eq, if_neg (by simp), if_neg (by simp), zero_mul]
    · rw [H.count_eq j, if_neg (by simp [hj]), if_neg (by simp [hj]), mul_zero]
  · funext x _ n
    have hz : convolve f (fun (_ _ : Unit) (_ : ℤ) => (0 : R)) x () n = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => mul_zero _
    refine hz.trans (Eq.symm ?_)
    obtain ⟨i, rfl⟩ := H.bijective.2 x
    refine ((finsum_comp_equiv (Equiv.ofBijective g H.bijective)).symm.trans
      (finsum_eq_sum_of_fintype _)).trans ?_
    simp only [Fin.sum_univ_three, Equiv.ofBijective_apply, H.count_eq, hf]
    by_cases hn : i = 1 ∧ n = 1
    · obtain ⟨rfl, rfl⟩ := hn
      rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} from rfl]
      simp
    · simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hi : i = 1
      · have hn1 : n ≠ 1 := fun h => hn ⟨hi, h⟩
        simp only [hi, true_and, Fin.reduceEq, false_and, if_false, mul_zero, add_zero]
        split_ifs <;> first | exact absurd (by omega) hn1 | simp
      · simp [hi]
  · simpa [e] using (hf 0 0).symm ▸ isUnit_one
  · simpa [e] using (H.count_eq 1 2 0).symm ▸ u.isUnit
  · have hno : ∀ a b : Unit ⊕ Unit, ¬ ∃ n, (b ≠ a ∨ n ≠ 0) ∧
        FloerTheory.sourceBlockCoeff f κ ((Equiv.sumAssoc Unit Unit Unit).trans e) a b n ≠ 0 := by
      rintro (_ | _) (_ | _) ⟨n, hn, h⟩
      · refine h ((hf 0 n).trans ?_)
        have : n ≠ 0 := by simpa using hn
        simp [this]
      · exact h ((H.count_eq 0 2 n).trans (by simp))
      · exact h ((hf 1 n).trans (by simp))
      · refine h ((H.count_eq 1 2 n).trans ?_)
        have : n ≠ 0 := by simpa using hn
        simp [this]
    exact fun a h => (Relation.TransGen.head'_iff.1 h).elim fun b hb => hno _ _ hb.1

/-- **Over the plus levels the homology is the tower.** -/
theorem IsTwoArrows.nonempty_plus_equiv (hε : IsUnit ε) :
    Nonempty (levelHomology κ Flavour.plus.levels ≃ₗ[R[X]] R[T;T⁻¹] ⧸
      Submodule.span R[X] {(LaurentPolynomial.T 1 : R[T;T⁻¹])}) := by
  obtain ⟨e⟩ := H.nonempty_linearEquiv hε Flavour.plus
  obtain ⟨e'⟩ := FloerTheory.exists_linearEquiv_tower
    (c := fun (_ _ : Unit) (_ : ℤ) => (0 : R)) (M := fun _ => 0)
    ⟨fun _ _ _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
  exact ⟨e.trans e'⟩

/-- **Over all levels the homology is that of the Laurent polynomials.** -/
theorem IsTwoArrows.nonempty_infinity_equiv [Nontrivial R] (hε : IsUnit ε) :
    Nonempty (levelHomology κ Flavour.infinity.levels ≃ₗ[R[X]] R[T;T⁻¹]) := by
  obtain ⟨e⟩ := H.nonempty_linearEquiv hε Flavour.infinity
  have h0 : foldedDifferential (fun (_ _ : Unit) (_ : ℤ) => (0 : R)) = 0 :=
    Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by simp [foldedDifferential_single_apply]
  obtain ⟨e'⟩ := nonempty_infinity_equiv_laurent
    (c := fun (_ _ : Unit) (_ : ℤ) => (0 : R)) (M := fun _ => 0)
    ⟨fun _ _ _ _ => rfl, fun _ _ _ h => absurd rfl h⟩ (p := 0) (v := Finsupp.single () 1)
    (Finsupp.single_mem_supported R 1 (dvd_zero 2)) (by simp [h0]) (fun r hr => by
      simpa [h0] using hr) fun w _ => ⟨w (), by
      rw [h0, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero]
      ext
      simp⟩
  exact ⟨e.trans e'⟩

end FloerAnalysis.TwoArrows

end
