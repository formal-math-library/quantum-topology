import Canon.Braid.Homological.Cover
import Canon.Braid.Homological.HalfTwist.Sanity
import Canon.BraidRep.Homological.PlatDisc
import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Braid.Homological.Conf.Branch
import Canon.Lemmas.Braid.Homological.Conf.LiftValue
import Canon.Lemmas.Braid.Homological.DeckPair
import Canon.Lemmas.Braid.Homological.HalfTwistPair
import Canon.Lemmas.Braid.Homological.Winding
import Canon.Lemmas.Topology.IsotopyClassesConj
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Tests for Bigelow's covering space of configurations

The standard example, the punctures and their half twists, the covering transformations, the
monodromy of an exchange of two points, the lifts of homeomorphisms, the value of the lift of the
half twist above the middle of its two punctures, and the action on homology.
Every braid is the braid of a word, and for two moving points the cover is the covering space of
the Lawrence–Krammer representation.
-/


noncomputable section

namespace Braid.PlatDiscSanity

open CategoryTheory Set Metric AlgebraicTopology

open Braid.PlatDisc UnorderedConfigurationSpace

variable {n : ℕ}

/-- The boundary point below the real number `x` of `[-1, 1]`. -/
def below (x : ℝ) : ℂ :=
  ⟨x, -√(1 - x ^ 2)⟩

/-- The standard example: `2n` equally spaced punctures and the boundary points below `n`
equally spaced numbers. -/
def standard (n : ℕ) : PlatDisc n where
  point j := standardCoord (2 * n) j
  strictMono_point := strictMono_standardCoord _
  point_mem j := abs_lt.1 (abs_standardCoord_lt j.isLt)
  bdry i := below (standardCoord n i)
  norm_bdry i := by
    have h := (sq_lt_one_iff_abs_lt_one _).2 (abs_standardCoord_lt i.isLt)
    rw [Complex.norm_def, Real.sqrt_eq_one, below, Complex.normSq_mk]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - standardCoord n i ^ 2 by linarith)]
  bdry_im_neg i := by
    have h := (sq_lt_one_iff_abs_lt_one _).2 (abs_standardCoord_lt i.isLt)
    exact neg_neg_of_pos (Real.sqrt_pos.2 (by linarith))
  strictMono_bdry_re := strictMono_standardCoord n

/-! ### The data -/

/-- There are data for every `n`. -/
theorem nonempty_platDisc (n : ℕ) : Nonempty (PlatDisc n) :=
  ⟨standard n⟩

/-- For `n = 1` the standard data are the punctures `±1/3` and the point `-i`. -/
theorem standard_one :
    (standard 1).point = ![-1 / 3, 1 / 3] ∧ (standard 1).bdry 0 = -Complex.I := by
  refine ⟨funext fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [standard, standardCoord]
  · norm_num [standard, standardCoord, below, Complex.ext_iff]

/-- Punctures in decreasing order are no data. -/
theorem not_exists_decreasing : ¬ ∃ D : PlatDisc 1, D.point = ![1 / 2, -1 / 2] := by
  rintro ⟨D, hD⟩
  have h := D.strictMono_point (show (0 : Fin 2) < 1 by decide)
  rw [hD] at h
  norm_num at h

/-- A boundary point in the upper half plane is no part of data. -/
theorem not_exists_upper : ¬ ∃ D : PlatDisc 1, D.bdry 0 = Complex.I := by
  rintro ⟨D, hD⟩
  have h := D.bdry_im_neg 0
  rw [hD] at h
  norm_num at h

/-- A boundary point on the real axis is no part of data. -/
theorem not_exists_real_bdry : ¬ ∃ D : PlatDisc 1, D.bdry 0 = 1 := by
  rintro ⟨D, hD⟩
  have h := D.bdry_im_neg 0
  rw [hD] at h
  norm_num at h

/-- A puncture on the boundary circle is no part of data. -/
theorem not_exists_puncture_one : ¬ ∃ D : PlatDisc 1, D.point 1 = 1 := by
  rintro ⟨D, hD⟩
  exact (D.point_mem 1).2.ne hD

/-- Boundary points that run from right to left are no data. -/
theorem not_exists_bdry_decreasing : ¬ ∃ D : PlatDisc 2, (D.bdry 1).re ≤ (D.bdry 0).re := by
  rintro ⟨D, hD⟩
  exact (D.strictMono_bdry_re (show (0 : Fin 2) < 1 by decide)).not_ge hD

/-- There are `2n` punctures. -/
theorem card_marked (D : PlatDisc n) : D.marked.card = 2 * n := by
  simp [marked]

/-- They are the numbers `p_j`, and they are real. -/
theorem punctures_marked (D : PlatDisc n) :
    punctures D.marked = Set.range fun j => ((D.point j : ℝ) : ℂ) :=
  Set.ext fun _ => D.mem_punctures_marked

/-- For the standard data they are the standard punctures. -/
theorem marked_standard (n : ℕ) : (standard n).marked = standardPunctures (2 * n) := by
  ext p
  have h1 := (standard n).mem_punctures_marked (w := (p : ℂ))
  rw [show punctures (standard n).marked = Subtype.val '' _ from rfl,
    Subtype.val_injective.mem_set_image, Finset.mem_coe] at h1
  have h2 := mem_punctures_standardPunctures (n := 2 * n) (w := (p : ℂ))
  rw [show punctures (standardPunctures (2 * n)) = Subtype.val '' _ from rfl,
    Subtype.val_injective.mem_set_image, Finset.mem_coe] at h2
  exact h1.trans h2.symm

/-- For `n = 1` they are `-1/3` and `1/3`. -/
theorem punctures_marked_one :
    punctures (standard 1).marked = {((-1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)} := by
  rw [marked_standard, HalfTwistSanity.punctures_two]

/-! ### The generators -/

/-- For the standard data the homeomorphism to the standard punctures is the identity. -/
theorem toStandard_standard (n : ℕ) (z : closedBall (0 : ℂ) 1) :
    (standard n).toStandard z = z :=
  Subtype.ext (Knots.chordMap_interpolate_self (standard n).strictMono_point
    (standard n).point_mem (mem_closedBall_zero_iff.1 z.2))

/-- For the standard data a generator is the class of the standard half twist. -/
theorem generator_standard (n : ℕ) (i : Fin (2 * n - 1)) :
    ∃ g : discHomeoGroup (standard n).marked,
      (QuotientGroup.mk g : DiscBraidGroup (standard n).marked) = (standard n).generator i ∧
        ∀ z, (g.1 z : closedBall (0 : ℂ) 1) = (halfTwist (2 * n) i).1 z := by
  refine ⟨(standard n).transport (halfTwist (2 * n) i), rfl, fun z => ?_⟩
  show (standard n).toStandard.symm ((halfTwist (2 * n) i).1 ((standard n).toStandard z)) = _
  rw [toStandard_standard, Homeomorph.symm_apply_eq, toStandard_standard]

/-- A generator of the standard data winds by one counterclockwise half turn. -/
theorem discWinding_generator (n : ℕ) (i : Fin (2 * n - 1)) :
    discWinding (standard n).marked ((standard n).generator i) = Multiplicative.ofAdd 1 := by
  obtain ⟨g, hg, hgz⟩ := generator_standard n i
  rw [← hg]
  have hn : (0 : ℝ) < ((2 * n : ℕ) : ℝ) + 1 := by positivity
  have hi : (i : ℕ) + 1 < 2 * n := by have := i.isLt; omega
  refine discWinding_mk_of_rotate_pi g (c := (standardMid (2 * n) i : ℂ))
    (ρ := 2 / (((2 * n : ℕ) : ℝ) + 1)) (w := ((1 / (((2 * n : ℕ) : ℝ) + 1) : ℝ) : ℂ))
    (by positivity) (norm_standardMid_add_le i.isLt (two_div_le_three_div _))
    (fun z => by rw [hgz]; rfl) ?_ ?_ ?_ ?_ ?_
  · rw [Ne, Complex.ofReal_eq_zero]
    positivity
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  · rw [marked_standard, mem_punctures_standardPunctures]
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [← Complex.ofReal_sub]
    congr 1
    simp only [standardCoord, standardMid]
    field_simp
    ring
  · rw [marked_standard, mem_punctures_standardPunctures]
    refine ⟨⟨i + 1, hi⟩, ?_⟩
    rw [← Complex.ofReal_add]
    congr 1
    simp only [standardCoord, standardMid]
    push_cast
    field_simp
    ring
  · intro y hy hy1 hy2
    rw [marked_standard, mem_punctures_standardPunctures] at hy
    obtain ⟨j, rfl⟩ := hy
    rw [norm_standardCoord_sub_standardMid, div_le_div_iff_of_pos_right hn]
    have hj1 : (j : ℕ) ≠ i := fun e => hy1 (by
      rw [← Complex.ofReal_sub, Complex.ofReal_inj, e]
      simp only [standardCoord, standardMid]
      field_simp
      ring)
    have hj2 : (j : ℕ) ≠ i + 1 := fun e => hy2 (by
      rw [← Complex.ofReal_add, Complex.ofReal_inj, e]
      simp only [standardCoord, standardMid]
      push_cast
      field_simp
      ring)
    rcases Nat.lt_or_ge (j : ℕ) i with h | h
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by exact_mod_cast (show (i : ℕ) + 2 ≤ j by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- The punctures of two points `±1/3`. -/
theorem mem_punctures_pair (D : PlatDisc 1) (hD : D.point = ![-1 / 3, 1 / 3]) {w : ℂ} :
    w ∈ punctures D.marked ↔ w = ((-1 / 3 : ℝ) : ℂ) ∨ w = ((1 / 3 : ℝ) : ℂ) := by
  rw [D.mem_punctures_marked, hD]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩]

/-- A generator exchanges its two punctures and fixes the others, for every choice of them. -/
theorem generator_apply (D : PlatDisc n) (i : Fin (2 * n - 1)) (j : Fin (2 * n))
    (g : discHomeoGroup D.marked) (hg : (QuotientGroup.mk g : DiscBraidGroup D.marked) =
      D.generator i) (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) = D.point j) :
    (g.1 z : ℂ) = D.point
      (Equiv.swap (⟨i, by omega⟩ : Fin (2 * n)) ⟨i + 1, by omega⟩ j) := by
  rw [PuncturedDiscSanity.apply_eq_of_mk_eq _ g (D.transport (halfTwist (2 * n) i)) hg z
    (D.mem_punctures_marked.2 ⟨j, hz.symm⟩)]
  generalize hk : Equiv.swap (⟨i, by omega⟩ : Fin (2 * n)) ⟨i + 1, by omega⟩ j = k
  have hφ : ∀ (l : Fin (2 * n)) (x : closedBall (0 : ℂ) 1), (x : ℂ) = D.point l →
      (D.toStandard x : ℂ) = standardCoord (2 * n) l := fun l x hx => by
    rw [show x = ⟨(D.point l : ℂ), ball_subset_closedBall (D.interiorPoint l).2⟩ from
      Subtype.ext hx, D.toStandard_point]
  have key : ((halfTwist (2 * n) i).1 (D.toStandard z) : ℂ) = standardCoord (2 * n) k := by
    by_cases h1 : (j : ℕ) = i
    · rw [HalfTwistSanity.halfTwist_apply_left _ _ _ (by rw [hφ j z hz, h1]), ← hk,
        show j = ⟨i, by omega⟩ from Fin.ext h1, Equiv.swap_apply_left]
    by_cases h2 : (j : ℕ) = i + 1
    · rw [HalfTwistSanity.halfTwist_apply_right _ _ _ (by rw [hφ j z hz, h2]), ← hk,
        show j = ⟨i + 1, by omega⟩ from Fin.ext h2, Equiv.swap_apply_right]
    · rw [HalfTwistSanity.halfTwist_apply_of_ne _ _ h1 h2 _ (hφ j z hz), ← hk,
        Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e))
          (fun e => h2 (congrArg Fin.val e))]
  let x : closedBall (0 : ℂ) 1 := ⟨(D.point k : ℂ), ball_subset_closedBall (D.interiorPoint k).2⟩
  show (D.toStandard.symm ((halfTwist (2 * n) i).1 (D.toStandard z)) : ℂ) = _
  rw [show (halfTwist (2 * n) i).1 (D.toStandard z) = D.toStandard x from
    Subtype.ext (key.trans (hφ k x rfl).symm), Homeomorph.symm_apply_apply]

/-- Two punctures at `±1/3` are standard, so that the generator is the half twist about `0`. -/
theorem exists_generator_one (D : PlatDisc 1) (hD : D.point = ![-1 / 3, 1 / 3]) :
    ∃ g : discHomeoGroup D.marked,
      (QuotientGroup.mk g : DiscBraidGroup D.marked) = D.generator 0 ∧
        ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate 0 (2 / 3) Real.pi z := by
  refine ⟨D.transport (halfTwist (2 * 1) 0), rfl, fun z => ?_⟩
  have hp : D.point = fun j : Fin (2 * 1) => standardCoord (2 * 1) j :=
    hD.trans (funext fun j => by fin_cases j <;> norm_num [standardCoord])
  have hid : ∀ w, D.toStandard w = w := fun w => Subtype.ext (by
    show Complex.chordMap (Knots.interpolate (Knots.withEnds D.point)
      (Knots.withEnds fun j : Fin (2 * 1) => standardCoord (2 * 1) j)) (w : ℂ) = w
    rw [← hp]
    exact Knots.chordMap_interpolate_self D.strictMono_point D.point_mem
      (mem_closedBall_zero_iff.1 w.2))
  show (D.toStandard.symm ((halfTwist (2 * 1) 0).1 (D.toStandard z)) : ℂ) = _
  rw [hid, D.toStandard.symm_apply_eq.2 (hid _).symm]
  show DiscTwist.rotate (standardMid 2 0 : ℂ) (2 / (((2 : ℕ) : ℝ) + 1)) Real.pi z = _
  norm_num [standardMid]

/-- The generator of two punctures at `±1/3` winds by one counterclockwise half turn. -/
theorem discWinding_generator_one (D : PlatDisc 1) (hD : D.point = ![-1 / 3, 1 / 3]) :
    discWinding D.marked (D.generator 0) = Multiplicative.ofAdd 1 := by
  obtain ⟨g, hg, hgz⟩ := exists_generator_one D hD
  rw [← hg]
  exact discWinding_mk_halfTwist_two (fun w => mem_punctures_pair D hD) g hgz

/-- The empty word is the trivial braid. -/
theorem wordBraid_nil (D : PlatDisc n) : D.wordBraid [] = 1 := rfl

/-- A generator as a word. -/
theorem wordBraid_true (D : PlatDisc n) (i : Fin (2 * n - 1)) :
    D.wordBraid [(i, true)] = D.generator i := by
  simp [wordBraid]

/-- An inverse of a generator as a word. -/
theorem wordBraid_false (D : PlatDisc n) (i : Fin (2 * n - 1)) :
    D.wordBraid [(i, false)] = (D.generator i)⁻¹ := by
  simp [wordBraid]

/-- Concatenation multiplies in the same order. -/
theorem wordBraid_append (D : PlatDisc n) (v w : List (Fin (2 * n - 1) × Bool)) :
    D.wordBraid (v ++ w) = D.wordBraid v * D.wordBraid w := by
  simp [wordBraid]

/-- A letter and its opposite cancel. -/
theorem wordBraid_cancel (D : PlatDisc n) (i : Fin (2 * n - 1)) :
    D.wordBraid [(i, true), (i, false)] = 1 := by
  simp [wordBraid]

/-- For the standard data the winding of the braid of a word is its exponent sum. -/
theorem discWinding_wordBraid (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) :
    discWinding (standard n).marked ((standard n).wordBraid w) =
      Multiplicative.ofAdd ((w.map fun x => if x.2 then (1 : ℤ) else -1).sum) := by
  induction w with
  | nil => simp [wordBraid]
  | cons x w ih =>
    rw [List.map_cons, List.sum_cons, ofAdd_add, ← ih,
      show (standard n).wordBraid (x :: w) = (standard n).wordBraid [x] * (standard n).wordBraid w
        from wordBraid_append _ [x] w, map_mul]
    obtain ⟨i, _ | _⟩ := x
    · simp [wordBraid_false]
      exact discWinding_generator n i
    · simp [wordBraid_true]
      exact discWinding_generator n i

/-! ### The covering space -/

variable (D : PlatDisc n)

/-- Every configuration has a point over it. -/
theorem proj_surjective : Function.Surjective (LogCover.proj : D.Cover → _) :=
  LogCover.proj_surjective Config.funs_ne_zero

/-- The projection is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (LogCover.proj : D.Cover → _) :=
  LogCover.isCoveringMap_proj Config.continuous_funs Config.funs_ne_zero

/-- The first logarithm is one of the product of the differences from the punctures. -/
theorem exp_log_zero (x : D.Cover) (w : Config.Tuples D.marked n)
    (hx : LogCover.proj x = UnorderedConfigurationSpace.mk w) :
    Complex.exp (LogCover.log x 0) = ∏ i, ∏ j, (Config.point w i - (D.point j : ℂ)) := by
  rw [LogCover.exp_log, hx]
  refine (Config.punctureProd_mk w).trans ?_
  exact Finset.prod_congr rfl fun i _ => Finset.prod_map _ _ _

/-- The second logarithm is one of the product of the squared differences of the points. -/
theorem exp_log_one (x : D.Cover) (w : Config.Tuples D.marked n)
    (hx : LogCover.proj x = UnorderedConfigurationSpace.mk w) :
    Complex.exp (LogCover.log x 1) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (Config.point w i - Config.point w j) ^ 2 := by
  rw [LogCover.exp_log, hx]
  rfl

/-- Covering transformations move no configuration. -/
theorem proj_smul (g : Multiplicative (ℤ × ℤ)) (x : D.Cover) :
    LogCover.proj (g • x) = LogCover.proj x :=
  rfl

/-- `q ^ a * t ^ b` adds `a` turns to the first and `b` turns to the second logarithm. -/
theorem log_smul (a b : ℤ) (x : D.Cover) :
    LogCover.log (Multiplicative.ofAdd (a, b) • x) 0 =
        LogCover.log x 0 + (a : ℂ) * (2 * Real.pi * Complex.I) ∧
      LogCover.log (Multiplicative.ofAdd (a, b) • x) 1 =
        LogCover.log x 1 + (b : ℂ) * (2 * Real.pi * Complex.I) :=
  ⟨rfl, rfl⟩

/-- The covering transformations act freely and are transitive on the fibres. -/
theorem existsUnique_smul {x y : D.Cover} (h : LogCover.proj x = LogCover.proj y) :
    ∃! g : Multiplicative (ℤ × ℤ), g • x = y := by
  obtain ⟨a, ha⟩ := LogCover.exists_deck_eq h
  refine ⟨Multiplicative.ofAdd (a 0, a 1), (D.deck_eq_smul a x).symm.trans ha, fun g hg => ?_⟩
  have h' : LogCover.deck (exponents g) x = LogCover.deck a x := hg.trans ha.symm
  have h0 := congrArg (fun z => LogCover.log z 0) h'
  have h1 := congrArg (fun z => LogCover.log z 1) h'
  simp [LogCover.log_deck, exponents] at h0 h1
  exact Multiplicative.toAdd.injective (Prod.ext h0 h1)

/-- The two points `-i/2 ± e^(π i s)/4` below the axis, which change places by a counterclockwise
half turn. -/
def exchangePoint (s : ℝ) (k : Fin 2) : ℂ :=
  -Complex.I / 2 + (if k = 0 then 1 else -1) * Complex.exp ((Real.pi * s : ℝ) * Complex.I) / 4

/-- They stay in the lower half of the disc. -/
theorem exchangePoint_mem (s : ℝ) (k : Fin 2) :
    ‖exchangePoint s k‖ ≤ 1 ∧ (exchangePoint s k).im < 0 := by
  have he : ‖(if k = 0 then (1 : ℂ) else -1) *
      Complex.exp ((Real.pi * s : ℝ) * Complex.I) / 4‖ = 1 / 4 := by
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    split_ifs <;> simp
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [he, norm_div, norm_neg, Complex.norm_I]
    norm_num
  · have h := (Complex.abs_im_le_norm _).trans he.le
    rw [abs_le] at h
    simp [exchangePoint] at h ⊢
    linarith [h.2]

/-- The loop of pairs. -/
def exchangeTuple (D : PlatDisc 2) (s : ℝ) : Config.Tuples D.marked 2 :=
  ⟨fun k => ⟨⟨exchangePoint s k, mem_closedBall_zero_iff.2 (exchangePoint_mem s k).1⟩, fun h => by
      obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 h
      have := congrArg Complex.im hj
      rw [Complex.ofReal_im] at this
      exact (exchangePoint_mem s k).2.ne this.symm⟩,
    fun a b h => by
      have e : exchangePoint s a = exchangePoint s b :=
        congrArg (fun z : UnmarkedPoint D.marked => (z.1 : ℂ)) h
      have he : Complex.exp ((Real.pi * s : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (by simp [exchangePoint] at e; push_cast; linear_combination (1 / 2 : ℂ) * e)
            he
      · exact absurd (by simp [exchangePoint] at e; push_cast; linear_combination -(1 / 2 : ℂ) *
            e) he
      · rfl⟩

/-- **Monodromy.**  A lift of the counterclockwise exchange of two points that wind about no
puncture ends at `t` times its beginning. -/
theorem exists_lift_exchange (D : PlatDisc 2) :
    ∃ Γ : C(unitInterval, D.Cover),
      (∀ s : unitInterval, LogCover.proj (Γ s) =
          UnorderedConfigurationSpace.mk (exchangeTuple D s)) ∧
        Γ 1 = Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) • Γ 0 := by
  let w : unitInterval → Fin 2 → ℂ := fun s k => exchangePoint s k
  let A : unitInterval → ℂ := fun s =>
    ∑ k, ∑ p ∈ D.marked, LKCover.lowerLog (w s k - (p : ℂ))
  let B : unitInterval → ℂ := fun s =>
    (Real.log (1 / 4) : ℂ) + 2 * Real.pi * (s : ℝ) * Complex.I
  have hw : ∀ k, Continuous fun s => w s k := fun k => by
    show Continuous fun s : unitInterval => exchangePoint s k
    unfold exchangePoint
    fun_prop
  have him : ∀ s k, ∀ p ∈ D.marked, (w s k - (p : ℂ)).im < 0 := fun s k p hp => by
    obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 (mem_image_of_mem _ hp)
    rw [← hj, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (exchangePoint_mem s k).2
  have hA : Continuous A := continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun p hp =>
    continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := LKCover.lowerLog)
      (LKCover.continuousAt_lowerLog fun h => not_le.2 (him s k p hp) h.2)
      ((hw k).continuousAt.sub continuousAt_const)
  have hB : Continuous B := by fun_prop
  have hexp : ∀ (s : unitInterval) (a : Fin 2), Complex.exp (![A s, B s] a) =
      Config.funs a (UnorderedConfigurationSpace.mk (exchangeTuple D s)) := by
    intro s a
    fin_cases a
    · refine Eq.trans ?_ (Config.punctureProd_mk (exchangeTuple D s)).symm
      show Complex.exp (A s) = _
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun p hp =>
        LKCover.exp_lowerLog (fun e => by have := him s k p hp; simp [e] at this)
    · refine Eq.trans ?_ (Config.sepSq_mk (exchangeTuple D s)).symm
      show Complex.exp (B s) = _
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      rw [show (2 * Real.pi * (s : ℝ) * Complex.I : ℂ) =
        ((Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I + ((Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_add, Fin.prod_univ_two,
        show Finset.Ioi (0 : Fin 2) = {1} from rfl, show Finset.Ioi (1 : Fin 2) = ∅ from rfl,
        Finset.prod_singleton, Finset.prod_empty, mul_one]
      show _ = (exchangePoint s 0 - exchangePoint s 1) ^ 2
      simp [exchangePoint]
      ring
  refine ⟨⟨fun s => ⟨(UnorderedConfigurationSpace.mk (exchangeTuple D s), ![A s, B s]), hexp s⟩,
    LogCover.continuous_of_components (UnorderedConfigurationSpace.continuous_mk.comp
      (UnorderedConfigurationSpace.continuous_tuple fun k =>
        Continuous.subtype_mk ((hw k).subtype_mk _) _)) fun a => ?_⟩, fun s => rfl, ?_⟩
  · fin_cases a
    · exact hA
    · exact hB
  have hend : ∀ k, w 1 k = w 0 (Equiv.swap 0 1 k) := fun k => by
    fin_cases k <;> simp [w, exchangePoint]
  refine LogCover.ext ?_ fun a => ?_
  · refine UnorderedConfigurationSpace.mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, ?_⟩
    funext k
    refine Subtype.ext (Subtype.ext ?_)
    show w 0 k = w 1 (Equiv.swap 0 1 k)
    rw [hend, Equiv.swap_apply_self]
  · fin_cases a
    · show A 1 = A 0 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      simp only [A, hend]
      rw [Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)
        fun k => ∑ p ∈ D.marked, LKCover.lowerLog (w 0 k - (p : ℂ))]
      simp
    · show B 1 = B 0 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      simp [B]

/-- **Monodromy.**  A lift of a point that runs counterclockwise once around the right one of
two punctures ends at `q` times its beginning. -/
theorem exists_lift_loop (D : PlatDisc 1) (hD : D.point = ![-1 / 3, 1 / 3]) :
    ∃ Γ : C(unitInterval, D.Cover),
      (∀ s : unitInterval, ∃ w : Config.Tuples D.marked 1,
          LogCover.proj (Γ s) = UnorderedConfigurationSpace.mk w ∧
            Config.point w 0 = ((1 / 3 : ℝ) : ℂ) +
              Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I) / 6) ∧
        Γ 1 = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • Γ 0 := by
  let e : unitInterval → ℂ := fun s => Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I) / 6
  let z : unitInterval → ℂ := fun s => ((1 / 3 : ℝ) : ℂ) + e s
  have he : ∀ s, ‖e s‖ = 1 / 6 := fun s => by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hre : ∀ s, 0 < (z s - ((-1 / 3 : ℝ) : ℂ)).re := fun s => by
    have := abs_le.1 ((Complex.abs_re_le_norm (e s)).trans (he s).le)
    simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    linarith [this.1]
  have hz : ∀ s, ‖z s‖ ≤ 1 := fun s => (norm_add_le _ _).trans (by
    rw [he, Complex.norm_real]
    norm_num)
  have hne : ∀ s, z s ∉ punctures D.marked := fun s h => by
    rcases (mem_punctures_pair D hD).1 h with h | h
    · exact (hre s).ne' (by simp [h])
    · have := he s
      rw [show e s = 0 by simpa [z] using h] at this
      norm_num at this
  let w : unitInterval → Config.Tuples D.marked 1 := fun s =>
    ⟨fun _ => ⟨⟨z s, mem_closedBall_zero_iff.2 (hz s)⟩, hne s⟩,
      fun a b _ => Subsingleton.elim a b⟩
  let A : unitInterval → ℂ := fun s => Complex.log (z s - ((-1 / 3 : ℝ) : ℂ)) +
    ((Real.log (1 / 6) : ℂ) + 2 * Real.pi * (s : ℝ) * Complex.I)
  have hzc : Continuous z := by fun_prop
  have hA : Continuous A := ((hzc.sub continuous_const).clog fun s => Or.inl (hre s)).add
    (by fun_prop)
  have hexp : ∀ (s : unitInterval) (a : Fin 2), Complex.exp (![A s, 0] a) =
      Config.funs a (UnorderedConfigurationSpace.mk (w s)) := by
    intro s a
    fin_cases a
    · refine Eq.trans ?_ (Config.punctureProd_mk (w s)).symm
      show Complex.exp (A s) = _
      rw [Complex.exp_add, Complex.exp_log fun h => (hre s).ne' (by rw [h, Complex.zero_re]),
        Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log (by norm_num), Fin.prod_univ_one]
      refine Eq.trans ?_ (Finset.prod_map Finset.univ D.interiorPoint
        fun p => z s - (p : ℂ)).symm
      rw [Fin.prod_univ_two]
      show _ = (z s - (D.point (0 : Fin 2) : ℂ)) * (z s - (D.point (1 : Fin 2) : ℂ))
      simp [hD, z, e]
      ring_nf
      exact Or.inl trivial
    · refine Eq.trans ?_ (Config.sepSq_mk (w s)).symm
      show Complex.exp 0 = _
      rw [Complex.exp_zero, Fin.prod_univ_one, show Finset.Ioi (0 : Fin 1) = ∅ from rfl,
        Finset.prod_empty]
  refine ⟨⟨fun s => ⟨(UnorderedConfigurationSpace.mk (w s), ![A s, 0]), hexp s⟩,
    LogCover.continuous_of_components (UnorderedConfigurationSpace.continuous_mk.comp
      (UnorderedConfigurationSpace.continuous_tuple fun _ =>
        Continuous.subtype_mk (hzc.subtype_mk _) _)) fun a => ?_⟩, fun s => ⟨w s, rfl, rfl⟩, ?_⟩
  · fin_cases a
    exacts [hA, continuous_const]
  have hend : z 1 = z 0 := by
    simp [z, e, Complex.exp_two_pi_mul_I]
  refine LogCover.ext ?_ fun a => ?_
  · exact congrArg UnorderedConfigurationSpace.mk
      (Subtype.ext (funext fun _ => Subtype.ext (Subtype.ext hend)))
  · fin_cases a
    · show A 1 = A 0 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      simp [A, hend]
      ring
    · show (0 : ℂ) = 0 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      simp

/-- There is a point over the boundary points. -/
theorem nonempty_baseLift : Nonempty D.BaseLift := by
  obtain ⟨x, hx⟩ := proj_surjective D (UnorderedConfigurationSpace.mk D.baseTuple)
  exact ⟨⟨x, hx⟩⟩

/-- Over the boundary points the logarithms are those of the products at the points `d_i`. -/
theorem exp_log_baseLift (c : D.BaseLift) :
    Complex.exp (LogCover.log c.1 0) = ∏ i, ∏ j, (D.bdry i - (D.point j : ℂ)) :=
  exp_log_zero D c.1 D.baseTuple c.2

/-- Two choices differ by a covering transformation. -/
theorem existsUnique_smul_baseLift (c c' : D.BaseLift) :
    ∃! g : Multiplicative (ℤ × ℤ), g • c.1 = c'.1 :=
  existsUnique_smul D (c.2.trans c'.2.symm)

/-- The points over the boundary points are a copy of the group of covering transformations. -/
theorem nonempty_equiv_baseLift : Nonempty (Multiplicative (ℤ × ℤ) ≃ D.BaseLift) := by
  obtain ⟨c⟩ := nonempty_baseLift D
  refine ⟨Equiv.ofBijective (fun g => (⟨g • c.1, (proj_smul D g c.1).trans c.2⟩ : D.BaseLift))
    ⟨fun g g' h => ?_, fun c' => ?_⟩⟩
  · obtain ⟨a, -, hu⟩ := existsUnique_smul D (proj_smul D g c.1).symm
    exact (hu g rfl).trans (hu g' (congrArg Subtype.val h).symm).symm
  · obtain ⟨g, hg, -⟩ := existsUnique_smul_baseLift D c c'
    exact ⟨g, Subtype.ext hg⟩

/-! ### Lifts and the action -/

variable (c : D.BaseLift)

/-- The lift lies over the action, fixes `c̃` and commutes with the covering transformations. -/
theorem lift_spec (h : discHomeoGroup D.marked) :
    (∀ x, LogCover.proj (D.lift c h x) = Config.mapFun h (LogCover.proj x)) ∧
      (∀ (g : Multiplicative (ℤ × ℤ)) x, D.lift c h (g • x) = g • D.lift c h x) ∧
        D.lift c h c.1 = c.1 :=
  ⟨(D.isLift_liftFun c h).2.1, fun g x => (D.isLift_liftFun c h).2.2.1 (exponents g) x,
    (D.isLift_liftFun c h).2.2.2⟩

/-- These properties determine the lift. -/
theorem eq_lift (h : discHomeoGroup D.marked) (F : C(D.Cover, D.Cover))
    (h1 : ∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x))
    (h2 : ∀ (g : Multiplicative (ℤ × ℤ)) x, F (g • x) = g • F x) (h3 : F c.1 = c.1) (x : D.Cover) :
    F x = D.lift c h x :=
  congrFun (IsLift.unique (c := c)
    ⟨F.continuous, h1, fun a x => by rw [deck_eq_smul, deck_eq_smul]; exact h2 _ x, h3⟩
    (D.isLift_liftFun c h)) x

/-- **The lift of a generator.**  For one pair of punctures the lift of the half twist multiplies
a point above the middle of the pair by `q`: there the point makes one turn about the punctures
relative to the fixed point on the boundary. -/
theorem lift_halfTwist_of_middle (D : PlatDisc 1) (c : D.BaseLift) (x : D.Cover)
    (w : Config.Tuples D.marked 1) (hw : LogCover.proj x = UnorderedConfigurationSpace.mk w)
    (hz : (D.toStandard (w.1 0).1 : ℂ) = 0) :
    D.lift c (D.transport (halfTwist (2 * 1) 0)) x =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • x :=
  PlatDisc.lift_halfTwist_of_middle D c hw hz

/-- The homology group is the one of Mathlib's singular homology functor. -/
theorem homology_eq :
    D.Homology = (((singularHomologyFunctor (ModuleCat ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of D.Cover) : Type) :=
  rfl

/-- For no moving points the degree is `0`, where the homology of the cover is not zero. -/
theorem nontrivial_homology_zero (D : PlatDisc 0) : Nontrivial D.Homology := by
  obtain ⟨c⟩ := nonempty_baseLift D
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  let F := (singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hX : Limits.IsZero (F.obj (TopCat.of D.Cover)) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ h
  let i : TopCat.of PUnit.{1} ⟶ TopCat.of D.Cover := TopCat.ofHom (ContinuousMap.const _ c.1)
  let r : TopCat.of D.Cover ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const _ ⟨⟩)
  have hir : i ≫ r = 𝟙 _ := by ext
  have hpt : Limits.IsZero (F.obj (TopCat.of PUnit.{1})) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← F.map_id, ← hir, F.map_comp, hX.eq_of_tgt (F.map i) 0,
      Limits.zero_comp]
  have hR : Limits.IsZero (ModuleCat.of ℤ (ULift.{0} ℤ)) := hpt.of_iso
    ((Limits.coproductUniqueIso fun _ : TopCat.of PUnit.{1} => ModuleCat.of ℤ (ULift.{0} ℤ)).symm
      ≪≫ (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat ℤ) _ _).symm)
  exact not_subsingleton (ULift.{0} ℤ) (ModuleCat.subsingleton_of_isZero hR)

/-- The class of a homeomorphism acts by the map that its lift induces. -/
theorem braidAction_mk (h : discHomeoGroup D.marked) (y : D.Homology) :
    (D.braidAction c (QuotientGroup.mk h)).val y =
      (HomologicalComplex.homologyMap (singularChainMap ℤ
        (D.lift c h : C(D.Cover, D.Cover))) n).hom y :=
  rfl

/-- The action commutes with the covering transformations. -/
theorem braidAction_smul (β : DiscBraidGroup D.marked) (g : Multiplicative (ℤ × ℤ))
    (y : D.Homology) :
    (D.braidAction c β).val (D.induced ⟨fun x => g • x, continuous_const_smul g⟩ y) =
      D.induced ⟨fun x => g • x, continuous_const_smul g⟩ ((D.braidAction c β).val y) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective β
  have e : ((D.lift c h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)).comp
      ⟨fun x => g • x, continuous_const_smul g⟩ =
      (⟨fun x => g • x, continuous_const_smul g⟩ : C(D.Cover, D.Cover)).comp
        (D.lift c h : D.Cover ≃ₜ D.Cover) :=
    ContinuousMap.ext fun x => (lift_spec D c h).2.1 g x
  have e' := congrArg (fun f => (HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom y) e
  simp only [singularChainMap_comp, HomologicalComplex.homologyMap_comp] at e'
  exact e'

/-- The action is the map induced by any continuous map above the homeomorphism that commutes
with the covering transformations and fixes the base point. -/
theorem braidAction_of_fixed (h : discHomeoGroup D.marked) (F : C(D.Cover, D.Cover))
    (h1 : ∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x))
    (h2 : ∀ (g : Multiplicative (ℤ × ℤ)) x, F (g • x) = g • F x) (h3 : F c.1 = c.1)
    (y : D.Homology) :
    (D.braidAction c (QuotientGroup.mk h)).val y = D.induced F y := by
  have e : F = ((D.lift c h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) :=
    ContinuousMap.ext fun x => eq_lift D c h F h1 h2 h3 x
  rw [e]
  rfl

/-- A turn about the punctures moves a class: the module structure is not the trivial one. -/
theorem exists_deck_ne (D : PlatDisc 1) (hD : D.point = ![-1 / 3, 1 / 3]) :
    ∃ y, D.induced ⟨LogCover.deck ![1, 0], LogCover.continuous_deck _⟩ y ≠ y :=
  exists_homology_one_deck_ne fun _ => mem_punctures_pair D hD

/-- In the module over `ℤ[q^±1, t^±1]` a monomial acts by the map that its covering
transformation induces. -/
theorem homology_single_smul (g : Multiplicative (ℤ × ℤ)) (r : ℤ) (y : D.Homology) :
    MonoidAlgebra.single g r • y = r • D.induced ⟨fun x => g • x, continuous_const_smul g⟩ y := by
  exact (Representation.single_smul D.deckRep r g y).trans (int_smul_eq_zsmul _ r _)

/-- The braid group acts linearly over `ℤ[q^±1, t^±1]`. -/
theorem braidAction_map_smul (β : DiscBraidGroup D.marked)
    (p : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (y : D.Homology) :
    (D.braidAction c β).val (p • y) = p • (D.braidAction c β).val y := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, zero_smul, map_zero]
  | add p p' hp hp' => rw [add_smul, add_smul, map_add, hp, hp']
  | single g r =>
    rw [homology_single_smul, homology_single_smul, map_zsmul, braidAction_smul]

/-- The trivial braid acts as the identity. -/
theorem braidAction_one (y : D.Homology) : (D.braidAction c 1).val y = y := by
  rw [map_one]
  rfl

/-- The action is not trivial: for two punctures the generator moves a class. -/
theorem exists_braidAction_ne (D : PlatDisc 1) (hD : D.point = ![-1 / 3, 1 / 3]) (c : D.BaseLift) :
    ∃ y, (D.braidAction c (D.generator 0)).val y ≠ y := by
  obtain ⟨g, hg, hgz⟩ := exists_generator_one D hD
  rw [← hg]
  exact exists_homology_one_map_ne_of_halfTwist_two (fun w => mem_punctures_pair D hD) g hgz
    ((D.lift c g : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) (lift_spec D c g).1


/-! ### Words and the cover of two moving points -/

section

open UnorderedConfigurationSpace

/-- The generators satisfy the braid relations and generate: the Artin braid group on `2n` strands
maps onto the braid group of the disc, `σ i` going to the generator `i`. -/
theorem exists_hom_generator (D : PlatDisc n) :
    ∃ f : BraidGroup (2 * n) →* DiscBraidGroup D.marked,
      Function.Surjective f ∧ ∀ i, f (BraidGroup.σ i) = D.generator i := by
  have hg : ∀ k, k ∈ discHomeoGroup (standardPunctures (2 * n)) ↔
      D.toStandard.symm * k * D.toStandard.symm⁻¹ ∈ discHomeoGroup D.marked := fun k =>
    ⟨fun hk => (D.transport ⟨k, hk⟩).2, fun hk => by
      constructor
      · intro z hz
        obtain ⟨y, rfl⟩ := D.toStandard.surjective z
        have hy : ‖(y : ℂ)‖ = 1 := by
          set x := (y : ℂ).re
          set F := Knots.interpolate (Knots.withEnds D.point)
            (Knots.withEnds fun j : Fin (2 * n) => standardCoord (2 * n) j)
          obtain ⟨h0, h1, hm, -⟩ := D.knots_spec
          have hle : ‖(y : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
          have hx : x ∈ Icc (-1 : ℝ) 1 := Complex.re_mem_Icc hle
          have hq := Complex.im_sq_le hle
          have hz' : Complex.normSq (Complex.chordMap F y) = 1 := by
            rw [← Complex.sq_norm, show ‖Complex.chordMap F y‖ = 1 from hz, one_pow]
          rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
          rcases eq_or_lt_of_le (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2]) with h | h
          · nlinarith
          · have hl := hm (left_mem_Icc.2 (by norm_num)) hx (show (-1 : ℝ) < x by nlinarith [hx.1,
                hx.2])
            have hr := hm hx (right_mem_Icc.2 (by norm_num)) (show x < 1 by nlinarith [hx.1, hx.2])
            rw [h0] at hl
            rw [h1] at hr
            have hf : 0 < 1 - F x ^ 2 := by nlinarith
            rw [Complex.normSq_apply] at hz'
            have e : ((y : ℂ).im * (√(1 - F x ^ 2) / √(1 - x ^ 2))) ^ 2 = 1 - F x ^ 2 := by
              have : F x * F x + ((y : ℂ).im * (√(1 - F x ^ 2) / √(1 - x ^ 2))) *
                ((y : ℂ).im * (√(1 - F x ^ 2) / √(1 - x ^ 2))) = 1 := hz'
              linarith
            rw [mul_pow, div_pow, Real.sq_sqrt hf.le, Real.sq_sqrt h.le] at e
            field_simp at e
            nlinarith
        exact (D.toStandard.symm_apply_eq.1 (hk.1 y hy))
      · intro z
        obtain ⟨y, rfl⟩ := D.toStandard.surjective z
        have := hk.2 y
        rw [← D.toStandard_mem_iff, show D.toStandard ((D.toStandard.symm * k *
            D.toStandard.symm⁻¹) y) =
          k (D.toStandard y) from D.toStandard.apply_symm_apply _] at this
        rw [this, D.toStandard_mem_iff]⟩
  obtain ⟨e, he⟩ := Homeomorph.exists_mulEquiv_isotopyClasses_conj D.toStandard.symm hg
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_surjective (2 * n)
  have hgen : ∀ i, e (f (BraidGroup.σ i)) = D.generator i := fun i => by
    rw [hσ]
    exact he (halfTwist (2 * n) i)
  exact ⟨e.toMonoidHom.comp f, e.surjective.comp hf, hgen⟩

/-- Neighbouring generators satisfy the braid relation, distant ones commute. -/
theorem generator_relations (D : PlatDisc n) (i j : Fin (2 * n - 1)) :
    (i.val + 1 = j.val → D.generator i * D.generator j * D.generator i =
        D.generator j * D.generator i * D.generator j) ∧
      (i.val + 2 ≤ j.val → D.generator i * D.generator j = D.generator j * D.generator i) := by
  obtain ⟨f, -, hf⟩ := exists_hom_generator D
  exact ⟨fun h => by simp only [← hf, ← map_mul, BraidGroup.σ_braid h],
    fun h => by simp only [← hf, ← map_mul, BraidGroup.σ_comm h]⟩

/-- Every braid of the disc is the braid of a word. -/
theorem wordBraid_surjective (D : PlatDisc n) : Function.Surjective D.wordBraid := by
  obtain ⟨g, hg, hgen⟩ := exists_hom_generator D
  intro β
  have hcat : ∀ v w, D.wordBraid (v ++ w) = D.wordBraid v * D.wordBraid w := fun v w => by
    simp [wordBraid]
  obtain ⟨b, rfl⟩ := hg β
  have hmem : b ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (2 * n - 1) → BraidGroup (2 *
      n))) := by
    rw [BraidGroup.closure_range_σ]
    exact Subgroup.mem_top b
  refine Subgroup.closure_induction'' (p := fun b _ => ∃ w, D.wordBraid w = g b)
    ?_ ?_ ⟨[], by simp [wordBraid]⟩ ?_ hmem
  · rintro _ ⟨i, rfl⟩
    exact ⟨[(i, true)], by simp [wordBraid, hgen]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨[(i, false)], by simp [wordBraid, hgen]⟩
  · rintro x y - - ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v ++ w, by rw [hcat, hv, hw, map_mul]⟩

/-- The two points of an ordered pair, as a tuple. -/
noncomputable def pairTuple {P : Finset (ball (0 : ℂ) 1)} (w : orderedConfig P) : Config.Tuples P
    2 :=
  ⟨![⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2.1⟩], fun i j h => by
    have hne : w.1.1 ≠ w.1.2 := w.2.2.2
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val h) hne
    · exact absurd (congrArg Subtype.val h).symm hne
    · rfl⟩

/-- The unordered pairs of `Braid.PairConfig` as configurations of two points. -/
noncomputable def pairHomeo (P : Finset (ball (0 : ℂ) 1)) : PairConfig P ≃ₜ Config.Space P 2 where
  toFun := Quotient.lift (fun w : orderedConfig P => UnorderedConfigurationSpace.mk (pairTuple w))
    fun a b h => by
      refine mk_eq_mk_iff.2 ?_
      obtain h | h := h
      · exact ⟨Equiv.refl _, funext fun i => by fin_cases i <;> simp [pairTuple, Subtype.ext h]⟩
      · refine ⟨Equiv.swap 0 1, funext fun i => ?_⟩
        fin_cases i <;> simp [pairTuple, h]
  invFun := descend (fun t => Quotient.mk _ ⟨((t.1 0).1, (t.1 1).1), (t.1 0).2, (t.1 1).2,
      fun h => absurd (t.2 (Subtype.ext h)) (by decide)⟩) fun σ t => by
    apply Quotient.sound
    have h : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by revert σ; decide
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (by simp [permute, h0, h1])
    · exact Or.inr (by simp [permute, h0, h1])
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ w => rfl
  right_inv x := by
    obtain ⟨t, rfl⟩ := mk_surjective x
    exact congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun i => by fin_cases i <;>
        rfl))
  continuous_toFun := Continuous.quotient_lift (continuous_mk.comp (continuous_tuple fun i => by
    fin_cases i
    · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)) _
  continuous_invFun := continuous_descend _ (continuous_quotient_mk'.comp (Continuous.subtype_mk
    (((continuous_subtype_val.comp (continuous_entry 0))).prodMk
      (continuous_subtype_val.comp (continuous_entry 1))) _))

/-- The two functions of the pairs are those of the configurations. -/
theorem funs_pairHomeo (P : Finset (ball (0 : ℂ) 1)) (x : PairConfig P) :
    Config.funs 0 (pairHomeo P x) = PairConfig.punctureProd P x ∧
      Config.funs 1 (pairHomeo P x) = PairConfig.sepSq P x := by
  induction x using Quotient.inductionOn with
  | _ w =>
    constructor
    · refine (Config.punctureProd_mk (pairTuple w)).trans ?_
      rw [Fin.prod_univ_two, ← Finset.prod_mul_distrib]
      rfl
    · refine (Config.sepSq_mk (pairTuple w)).trans ?_
      rw [Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} from by decide,
        show Finset.Ioi (1 : Fin 2) = ∅ from by decide, Finset.prod_empty, mul_one,
            Finset.prod_singleton]
      rfl

/-- For two moving points the cover is the covering space of the Lawrence–Krammer representation,
with the same covering transformations. -/
theorem exists_homeo_lkCover (D : PlatDisc 2) :
    ∃ e : LKCover D.marked ≃ₜ D.Cover, (∀ x, LogCover.proj (e x) = pairHomeo D.marked
        (LKCover.proj D.marked x)) ∧
      ∀ (g : Multiplicative (ℤ × ℤ)) x, e (LKCover.deck D.marked g x) = g • e x := by
  let P := D.marked
  refine ⟨{ toFun := fun x => ⟨(pairHomeo P x.1.1, ![x.1.2.1, x.1.2.2]), fun i => ?_⟩
            invFun := fun y => ⟨((pairHomeo P).symm (LogCover.proj y), LogCover.log y 0,
                LogCover.log y 1), ?_, ?_⟩
            left_inv := fun x => ?_
            right_inv := fun y => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => rfl, fun g x => ?_⟩
  · fin_cases i
    · exact x.2.1.trans (funs_pairHomeo P _).1.symm
    · exact x.2.2.trans (funs_pairHomeo P _).2.symm
  · rw [← (funs_pairHomeo P _).1, Homeomorph.apply_symm_apply]; exact LogCover.exp_log y 0
  · rw [← (funs_pairHomeo P _).2, Homeomorph.apply_symm_apply]; exact LogCover.exp_log y 1
  · exact Subtype.ext (Prod.ext ((pairHomeo P).symm_apply_apply _) rfl)
  · exact LogCover.ext ((pairHomeo P).apply_symm_apply _) fun i => by fin_cases i <;> rfl
  · refine LogCover.continuous_of_components ((pairHomeo P).continuous.comp (continuous_fst.comp
        continuous_subtype_val)) fun i => ?_
    fin_cases i
    · exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  · exact Continuous.subtype_mk (((pairHomeo P).symm.continuous.comp
        LogCover.continuous_proj).prodMk ((LogCover.continuous_log 0).prodMk
            (LogCover.continuous_log 1))) _
  · exact LogCover.ext rfl fun i => by fin_cases i <;> rfl

end

end Braid.PlatDiscSanity

end
