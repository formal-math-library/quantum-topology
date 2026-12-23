/-
Constructible factorization algebras on a closed interval and their values on disks.
-/
import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.FactorizationHomology.IntervalAlgebra.LocallyConstantAlgebras.Witnesses.OpenSubsets
import Canon.FactorizationHomology.LocallyConstant.Sanity
import Canon.Lemmas.Topology.StratifiedExamples
import Canon.Topology.Stratified.Filtered.Sanity

/-!
# Constructible factorization algebras on a closed interval

The interval `[-1, 1]` is stratified by its two end points.  A constructible factorization algebra
on it is a locally constant algebra on its disks.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.OpenSubsets.endPoints`: the stratification.
* `ComparisonTheorems.IntervalAlgebra.OpenSubsets.isSymMonFunctor_constructible`
* `ComparisonTheorems.IntervalAlgebra.OpenSubsets.isConstructibleFactorizationAlgebra_ends`: an example.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set Topology TopologicalSpace InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp
open scoped NNReal

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra.OpenSubsets

/-- The stratification of `[-1, 1]` by its end points: they have dimension `0`, and the other points
lie in the stratum of dimension `1`. -/
def endPoints (x : ULift.{u} (Icc (-1 : ℝ) 1)) : ℕ :=
  if (x.down : ℝ) = -1 ∨ (x.down : ℝ) = 1 then 0 else 1

/-- The stratum of dimension `0` consists of the two end points. -/
theorem endPoints_eq_zero_iff {x : ULift.{u} (Icc (-1 : ℝ) 1)} :
    endPoints x = 0 ↔ (x.down : ℝ) = -1 ∨ (x.down : ℝ) = 1 :=
  ⟨fun h => by_contra fun h' => one_ne_zero ((if_neg h').symm.trans h), fun h => if_pos h⟩

/-- The strata have dimension at most `1`. -/
theorem endPoints_le_one (x : ULift.{u} (Icc (-1 : ℝ) 1)) : endPoints x ≤ 1 := by
  unfold endPoints
  split_ifs <;> simp

/-- A half-open interval is a half-line. -/
def halfLine {a : ℝ} (ha : -1 < a) : Ico (-1) a ≃ₜ ℝ≥0 where
  toFun x := ⟨(x + 1) / (a - x), div_nonneg (by linarith [x.2.1]) (by linarith [x.2.2])⟩
  invFun t := ⟨(a * t - 1) / (t + 1), by
    have ht : (0 : ℝ) < t + 1 := by positivity
    rw [mem_Ico, le_div_iff₀ ht, div_lt_iff₀ ht]
    constructor <;> nlinarith [mul_nonneg (neg_lt_iff_pos_add.1 ha).le t.coe_nonneg]⟩
  left_inv x := by
    have hx : a - x ≠ 0 := by linarith [x.2.2]
    have ha' : a + 1 ≠ 0 := by linarith
    refine Subtype.ext ?_
    change (a * ((x + 1) / (a - x)) - 1) / ((x + 1) / (a - x) + 1) = (x : ℝ)
    rw [show (x + 1) / (a - x) + 1 = (a + 1) / (a - x) by field_simp; ring]
    field_simp
    ring
  right_inv t := by
    have ht : (t + 1 : ℝ) ≠ 0 := by positivity
    have ha' : a + 1 ≠ 0 := by linarith
    refine Subtype.ext ?_
    change ((a * t - 1) / (t + 1) + 1) / (a - (a * t - 1) / (t + 1)) = (t : ℝ)
    rw [show a - (a * t - 1) / (t + 1) = (a + 1) / (t + 1) by field_simp; ring]
    field_simp
    ring
  continuous_toFun := by
    refine (Continuous.div (by fun_prop) (by fun_prop) fun x : Ico (-1) a => ?_).subtype_mk _
    linarith [x.2.2]
  continuous_invFun := by
    refine (Continuous.div (by fun_prop) (by fun_prop) fun t : ℝ≥0 => ?_).subtype_mk _
    positivity

/-- The closed end goes to the end point of the half-line. -/
theorem halfLine_eq_zero_iff {a : ℝ} (ha : -1 < a) {x : Ico (-1) a} :
    halfLine ha x = 0 ↔ (x : ℝ) = -1 := by
  rw [← NNReal.coe_eq_zero]
  exact (div_eq_zero_iff.trans (or_iff_left (sub_pos.2 x.2.2).ne')).trans add_eq_zero_iff_eq_neg

variable {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
  {U : Opens (ULift.{u} (Icc (-1 : ℝ) 1))}

/-- An open subset of `[-1, 1]` that is a half-line from an end point is a basic neighbourhood of
this end point. -/
theorem isBasicNbhd_of_halfLine (hP : P 0 PUnit fun _ => 0) (e : U ≃ₜ ℝ≥0)
    (he : ∀ y, endPoints y.1 = if e y = 0 then 0 else 1) {x} (hx : x ∈ U) (hx' : endPoints x = 0) :
    IsBasicNbhd P endPoints U x := by
  have h₀ : e ⟨x, hx⟩ = 0 := by_contra fun h => absurd ((he ⟨x, hx⟩).symm.trans hx') (by simp [h])
  refine ⟨hx, PUnit.{u + 1}, inferInstance, inferInstance, fun _ => 0, ?_⟩
  rw [hx']
  exact ⟨(e.trans OpenCone.homeomorphNNReal.symm).trans
    (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) (OpenCone PUnit.{u + 1})).symm,
      hP, he, Prod.ext (Subsingleton.elim _ _)
        ((congrArg (OpenCone.mk · PUnit.unit) h₀).trans (OpenCone.mk_zero _))⟩

/-- An open subset of the interior of `[-1, 1]` that is a line is a basic neighbourhood of its
points. -/
theorem isBasicNbhd_of_line (hP : P 1 PEmpty PEmpty.elim) (e : U ≃ₜ ℝ)
    (he : ∀ y : U, endPoints y.1 = 1) {x} (hx : x ∈ U) : IsBasicNbhd P endPoints U x := by
  refine ⟨hx, PEmpty.{u + 1}, inferInstance, inferInstance, PEmpty.elim, ?_⟩
  rw [he ⟨x, hx⟩]
  exact ⟨((e.trans (Homeomorph.subRight (e ⟨x, hx⟩))).trans lineToEuclidean).trans
    (Homeomorph.prodUnique _ (OpenCone PEmpty.{u + 1})).symm, hP, he, Prod.ext
      ((congrArg lineToEuclidean (sub_self _)).trans (EuclideanSpace.equiv (Fin 1) ℝ).symm.map_zero)
        rfl⟩

/-- The dimension of the lowest stratum of `[-1, 1]` that an interval meets. -/
def level (I : Set ℝ) : ℕ :=
  open Classical in if -1 ∈ I ∨ 1 ∈ I then 0 else 1

/-- An interval of `[-1, 1]` has points in the lowest stratum that it meets. -/
theorem exists_endPoints_eq_level {I : Set ℝ} (hI : IsBasic (Icc (-1 : ℝ) 1) I) :
    ∃ x : ULift.{u} (Icc (-1 : ℝ) 1), (x.down : ℝ) ∈ I ∧ endPoints x = level I := by
  by_cases h : -1 ∈ I ∨ 1 ∈ I
  · rcases id h with h' | h'
    · exact ⟨⟨⟨-1, hI.1 h'⟩⟩, h', (if_pos (.inl rfl)).trans (if_pos h).symm⟩
    · exact ⟨⟨⟨1, hI.1 h'⟩⟩, h', (if_pos (.inr rfl)).trans (if_pos h).symm⟩
  · obtain ⟨x, hx⟩ := hI.2.1
    have hx' : ¬(x = -1 ∨ x = 1) := fun h' =>
      h (h'.imp (fun e : x = -1 => e ▸ hx) fun e : x = 1 => e ▸ hx)
    exact ⟨⟨⟨x, hI.1 hx⟩⟩, hx, (if_neg hx').trans (if_neg h).symm⟩

/-- Intervals of the same colour meet the same strata. -/
theorem level_eq_of_colour {I I' : Set ℝ} (hI : IsBasic (Icc (-1 : ℝ) 1) I)
    (hI' : IsBasic (Icc (-1 : ℝ) 1) I')
    (h : IntervalFam.colour (Icc (-1) 1) I = IntervalFam.colour (Icc (-1) 1) I') :
    level I = level I' := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  have hL (I : Set ℝ) : -1 ∈ I ↔ IntervalFam.colour (Icc (-1) 1) I = .L :=
    ⟨fun h => colour_eq_L_iff.2 ⟨-1, h, isLeast_Icc h1⟩, fun h => by
      obtain ⟨x, hx, hx'⟩ := colour_eq_L_iff.1 h
      exact hx'.unique (isLeast_Icc h1) ▸ hx⟩
  have hR {I : Set ℝ} (hI : IsBasic (Icc (-1 : ℝ) 1) I) :
      1 ∈ I ↔ IntervalFam.colour (Icc (-1) 1) I = .R :=
    ⟨fun h => (colour_eq_R_iff hI).2 ⟨1, h, isGreatest_Icc h1⟩, fun h => by
      obtain ⟨x, hx, hx'⟩ := (colour_eq_R_iff hI).1 h
      exact hx'.unique (isGreatest_Icc h1) ▸ hx⟩
  simp only [level, hL, hR hI, hR hI', h]

/-- An interval of `[-1, 1]` is a basic neighbourhood of its points in the lowest stratum that it
meets. -/
theorem isBasicNbhd_toOpen
    {P : ℕ → ∀ (L : Type (u + 1)) [TopologicalSpace L], (L → ℕ) → Prop} (hP₀ : P 0 PUnit fun _ => 0)
    (hP₁ : P 1 PEmpty PEmpty.elim) {I : Set ℝ} (hI : IsBasic (Icc (-1 : ℝ) 1) I)
    {x : ULift.{u + 1} (Icc (-1 : ℝ) 1)} (hx : (x.down : ℝ) ∈ I) (hx' : endPoints x = level I) :
    IsBasicNbhd P endPoints (toOpen Homeomorph.ulift.{u + 1} hI.isDiscLike) x := by
  let E := toOpenHomeomorph (Homeomorph.ulift.{u + 1} (X := Icc (-1 : ℝ) 1)) hI.isDiscLike
  obtain ⟨a, ha, ha1, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb1, rfl⟩ := isBasic_Icc_iff.1 hI
  · exact isBasicNbhd_of_halfLine hP₀ (E.trans (halfLine ha)) (fun y => if_congr ((or_iff_left
      (y.2.2.trans_le ha1).ne).trans (halfLine_eq_zero_iff ha (x := E y)).symm) rfl rfl) hx
        (hx'.trans (if_pos (.inl ⟨le_rfl, ha⟩)))
  · obtain ⟨e⟩ := OpenArc.nonempty_homeomorph_of_isOpen_isConnected isOpen_Ioo (isConnected_Ioo hab)
    exact isBasicNbhd_of_line hP₁ (E.trans e) (fun y => if_neg fun h =>
      h.elim (ha.trans_lt y.2.1).ne' (y.2.2.trans_le hb).ne) hx
  · let r : Ioc b 1 ≃ₜ Ico (-1) (-b) := (Homeomorph.neg ℝ).subtype fun x =>
      ⟨fun h => ⟨neg_le_neg h.2, neg_lt_neg h.1⟩, fun h =>
        ⟨neg_lt_neg_iff.1 h.2, neg_le_neg_iff.1 h.1⟩⟩
    exact isBasicNbhd_of_halfLine hP₀ ((E.trans r).trans (halfLine (neg_lt_neg hb1))) (fun y =>
      if_congr ((or_iff_right (hb.trans_lt y.2.1).ne').trans (neg_inj.symm.trans
        (halfLine_eq_zero_iff (neg_lt_neg hb1) (x := r (E y))).symm)) rfl rfl) hx
          (hx'.trans (if_pos (.inr ⟨hb1, le_rfl⟩)))

/-- A point of `[-1, 1]` lies in the lowest stratum that a short interval around it meets. -/
theorem exists_isBasic_subset (x : ULift.{u} (Icc (-1 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ I, IsBasic (Icc (-1 : ℝ) 1) I ∧ (x.down : ℝ) ∈ I ∧
      I ⊆ Ioo (x.down - ε) (x.down + ε) ∧ endPoints x = level I := by
  by_cases h₁ : (x.down : ℝ) = -1
  · have h : -1 < min (x.down + ε) 1 := lt_min (by linarith) (by norm_num)
    exact ⟨Ico (-1) (min (x.down + ε) 1), isBasic_Icc_iff.2 (.inl ⟨_, h, min_le_right _ _, rfl⟩),
      ⟨h₁.ge, h₁.trans_lt h⟩, fun r hr => ⟨by linarith [hr.1], hr.2.trans_le (min_le_left _ _)⟩,
      (if_pos (.inl h₁)).trans (if_pos (.inl ⟨le_rfl, h⟩)).symm⟩
  by_cases h₂ : (x.down : ℝ) = 1
  · have h : max (x.down - ε) (-1) < 1 := max_lt (by linarith) (by norm_num)
    exact ⟨Ioc (max (x.down - ε) (-1)) 1,
      isBasic_Icc_iff.2 (.inr (.inr ⟨_, le_max_right _ _, h, rfl⟩)), ⟨h.trans_eq h₂.symm, h₂.le⟩,
      fun r hr => ⟨(le_max_left _ _).trans_lt hr.1, by linarith [hr.2]⟩,
      (if_pos (.inr h₂)).trans (if_pos (.inr ⟨h, le_rfl⟩)).symm⟩
  have h : max (x.down - ε) (-1) < x.down :=
    max_lt (by linarith) (x.down.2.1.lt_of_ne (Ne.symm h₁))
  have h' : (x.down : ℝ) < min (x.down + ε) 1 := lt_min (by linarith) (x.down.2.2.lt_of_ne h₂)
  exact ⟨Ioo (max (x.down - ε) (-1)) (min (x.down + ε) 1), isBasic_Icc_iff.2
    (.inr (.inl ⟨_, _, le_max_right _ _, h.trans h', min_le_right _ _, rfl⟩)), ⟨h, h'⟩,
    Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _),
    (if_neg (not_or.2 ⟨h₁, h₂⟩)).trans (if_neg (not_or.2
      ⟨fun h => (le_max_right _ _).not_gt h.1, fun h => (min_le_right _ _).not_gt h.2⟩)).symm⟩

/-- The interval `[-1, 1]` is stratified by its end points. -/
theorem isFilteredStratification_endPoints :
    IsFilteredStratification 2 (ULift.{u + 1} (Icc (-1 : ℝ) 1)) endPoints := by
  have hd : Continuous fun x : ULift.{u + 1} (Icc (-1 : ℝ) 1) => (x.down : ℝ) :=
    continuous_subtype_val.comp continuous_uliftDown
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, fun x => (endPoints_le_one x).trans_lt one_lt_two,
    fun p => ?_, fun p => ?_, fun x V hV => ?_⟩
  · rcases p with _ | p
    · simp only [Nat.le_zero, endPoints_eq_zero_iff]
      exact (isClosed_eq hd continuous_const).union (isClosed_eq hd continuous_const)
    · rw [show {x | endPoints x ≤ p + 1} = univ from eq_univ_of_forall fun x =>
        (endPoints_le_one x).trans (Nat.le_add_left 1 p)]
      exact isClosed_univ
  · rcases p with _ | _ | p
    · have : Finite {x : ULift.{u + 1} (Icc (-1 : ℝ) 1) // endPoints x = 0} := by
        refine Finite.of_injective (fun x => decide ((x.1.down : ℝ) = -1)) fun x y h => ?_
        have hx := endPoints_eq_zero_iff.1 x.2
        have hy := endPoints_eq_zero_iff.1 y.2
        by_cases h' : (x.1.down : ℝ) = -1
        · exact Subtype.ext (ULift.ext _ _ (Subtype.ext (h'.trans
            (of_decide_eq_true (h.symm.trans (decide_eq_true h'))).symm)))
        · have h'' : ¬(y.1.down : ℝ) = -1 := of_decide_eq_false (h.symm.trans (decide_eq_false h'))
          exact Subtype.ext (ULift.ext _ _ (Subtype.ext
            ((hx.resolve_left h').trans (hy.resolve_left h'').symm)))
      exact ⟨ChartedSpace.ofDiscreteTopology⟩
    · let ι (x : {x : ULift.{u + 1} (Icc (-1 : ℝ) 1) // endPoints x = 1}) : ℝ := x.1.down
      have hι : IsOpenEmbedding ι := by
        refine ⟨IsEmbedding.subtypeVal.comp
          (Homeomorph.ulift.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
        rw [show range ι = Ioo (-1) 1 from subset_antisymm (fun _ ⟨x, hx⟩ => hx ▸ ?_) fun r hr =>
          ⟨⟨⟨r, Ioo_subset_Icc_self hr⟩, if_neg fun h => h.elim hr.1.ne' hr.2.ne⟩, rfl⟩]
        · exact isOpen_Ioo
        · have h : ¬((x.1.down : ℝ) = -1 ∨ (x.1.down : ℝ) = 1) := fun h =>
            one_ne_zero (x.2.symm.trans (if_pos h))
          exact ⟨x.1.down.2.1.lt_of_ne fun h' => h (.inl h'.symm),
            x.1.down.2.2.lt_of_ne fun h' => h (.inr h')⟩
      have : Nonempty {x : ULift.{u + 1} (Icc (-1 : ℝ) 1) // endPoints x = 1} :=
        ⟨⟨⟨0, by norm_num⟩, if_neg (by norm_num)⟩⟩
      exact ⟨(lineToEuclidean.isOpenEmbedding.comp hι).singletonChartedSpace⟩
    · have : IsEmpty {x : ULift.{u + 1} (Icc (-1 : ℝ) 1) // endPoints x = p + 2} :=
        ⟨fun x => absurd (x.2.symm.trans_le (endPoints_le_one x.1)) (by omega)⟩
      exact ⟨ChartedSpace.empty _ _⟩
  · obtain ⟨ε, hε, hV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨I, hI, hx, hIε, hx'⟩ := exists_isBasic_subset x hε
    refine ⟨toOpen Homeomorph.ulift hI.isDiscLike, fun y hy => hV ?_,
      isBasicNbhd_toOpen ⟨two_pos, isFilteredStratification_discrete⟩
        ⟨one_lt_two, isFilteredStratification_isEmpty _ _⟩ hI hx hx'⟩
    have := hIε hy
    rw [← Real.ball_eq_Ioo] at this
    exact this

/-- **A constructible factorization algebra on `[-1, 1]` is a locally constant algebra on the disks
of `[-1, 1]`.** -/
theorem isSymMonFunctor_constructible {C : SymmetricMonoidalInfinityCategory.{u + 1}}
    {A : nerve (OpenFam (ULift.{u + 1} (Icc (-1 : ℝ) 1))) ⟶ C.total}
    (hA : IsConstructibleFactorizationAlgebra 2 endPoints C A) :
    IsSymMonFunctor (IntervalOp (Icc (-1) 1)).2 C.proj (opens Homeomorph.ulift ≫ A) ∧
      IsLocallyConstant (Icc (-1) 1) (opens Homeomorph.ulift ≫ A) :=
  isSymMonFunctor_opens _ ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ fun hI hI' hle hc => by
    obtain ⟨x, hx, hx'⟩ := exists_endPoints_eq_level.{u + 1} hI
    let P (p : ℕ) (L : Type (u + 1)) [TopologicalSpace L] (sL : L → ℕ) : Prop :=
      IsFilteredStratification (2 - (p + 1)) L sL
    have hP₀ : P 0 PUnit fun _ => 0 := isFilteredStratification_discrete
    have hP₁ : P 1 PEmpty PEmpty.elim := isFilteredStratification_isEmpty _ _
    exact hA.2.2.2.2 x x _ _ hle rfl (isBasicNbhd_toOpen hP₀ hP₁ hI hx hx')
      (isBasicNbhd_toOpen hP₀ hP₁ hI' (hle hx) (hx'.trans (level_eq_of_colour hI hI' hc)))

/-- The end points of `[-1, 1]`. -/
def ends (b : Bool) : ULift.{1} (Icc (-1 : ℝ) 1) :=
  ⟨⟨bif b then 1 else -1, by cases b <;> norm_num⟩⟩

/-- The two ends of the interval lie in the stratum of dimension `0`. -/
theorem endPoints_ends (b : Bool) : endPoints (ends b) = 0 := by
  cases b
  · exact if_pos (.inl rfl)
  · exact if_pos (.inr rfl)

/-- A basic neighbourhood of an end point contains no other end point. -/
theorem eq_of_endPoints_eq_zero {m : ℕ} {x y : ULift.{u} (Icc (-1 : ℝ) 1)}
    (h : IsStratifiedBasicNbhd m endPoints U x) (hx : endPoints x = 0) (hy : y ∈ U)
    (hy' : endPoints y = 0) : y = x := by
  obtain ⟨hxU, L, _, _, sL, e, -, hs, he⟩ := h
  have : Subsingleton (EuclideanSpace ℝ (Fin (endPoints x))) := by
    rw [hx]
    infer_instance
  refine congrArg Subtype.val (e.injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨x, hxU⟩)
    ((Prod.ext (Subsingleton.elim _ _) ?_).trans he.symm))
  refine (OpenCone.eq_apex_or_eq_mk (e ⟨y, hy⟩).2).resolve_right fun ⟨t, l, ht, h⟩ => ?_
  have h' := hs ⟨y, hy⟩
  rw [h, show coneLevel (endPoints x) sL (OpenCone.mk t l) = endPoints x + 1 + sL l from
    if_neg ht.ne'] at h'
  exact absurd (h'.symm.trans hy') (by omega)

/-- The sets of end points that lie in an open subset form a constructible factorization algebra on
`[-1, 1]`, with values in sets. -/
theorem isConstructibleFactorizationAlgebra_ends :
    IsConstructibleFactorizationAlgebra 2 endPoints setsCategory (finitePoints ends).algebra := by
  obtain ⟨h₁, h₂, h₃⟩ := isFactorizationAlgebra_finitePoints ends
  refine ⟨isFilteredStratification_endPoints, h₁, h₂, h₃, fun x y U W hUW hxy hU hW =>
    ((finitePoints ends).isInvertibleEdge_algebra_iff hUW).2 fun t _ ht b hb => ?_⟩
  have hy : endPoints y = 0 := Nat.le_zero.1
    ((le_of_isStratifiedBasicNbhd hW ⟨_, ht hb⟩).trans_eq (endPoints_ends b))
  have hbx : ends b = x := (eq_of_endPoints_eq_zero hW hy (ht hb) (endPoints_ends b)).trans
    (eq_of_endPoints_eq_zero hW hy (hUW hU.choose) (hxy.trans hy)).symm
  change ends b ∈ U
  exact hbx ▸ hU.choose

end ComparisonTheorems.IntervalAlgebra.OpenSubsets
