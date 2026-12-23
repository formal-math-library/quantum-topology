import Canon.AGS.Monodromy.Sanity
import Canon.DefectTQFT.AGS.CurveMonodromy
import Canon.Lemmas.AGS.CiliumOrder
import Canon.Lemmas.AGS.Normalisation
import Canon.Lemmas.DefectTQFT.AGS.StandardFraming

/-!
# Tests for monodromies of loops

* On a letter the monodromy is that of the loop, and on an inverse letter its inverse matrix.
* On two letters of one handle the framing power is `θ` for `a b` and `b a` and `θ⁻¹` for
  `a b⁻¹`; conjugation by the loop around the cilium keeps the exponent `0` of the loops.
* Around the cilium of genus `g` it is `θ^(-2g)` times the product `∏ a b⁻¹ a⁻¹ b`; in the
  crossed sets of an abelian group with the degree twist this is the unit matrix, and with the
  trivial twist it is not.
* With invertible loops every element has exactly one monodromy; that of `a b` is `θ` times the
  product of the loops in this order, and the first letter acts first.
* For a root `κ` of the inverse twist it is `κ^(±1)` times the rule of the source in the
  normalised loops; the sign differs between a loop and its inverse, and between conjugate loops.
* A single loop is not contractible.
* The standard pattern has the sources and targets of the source's table.
* In the one-object category of `ℤ` with twist `1` the loop around the cilium has the power `-2g`.
-/

namespace DefectTQFT.AGS.CurveMonodromySanity

open CategoryTheory MonoidalCategory BraidedCategory MomentMapModels CategoryTheory.CrossedRel
open _root_.AGS _root_.AGS.MonodromySanity

attribute [local instance] MomentMapModels.isLeftAdjoint_actionLeft_unit

/-- The letters of the loop around the cilium. -/
def boundaryList (g : ℕ) : List (Fin (2 * g) × Bool) :=
  (List.finRange g).flatMap fun i : Fin g =>
    [(⟨2 * i, by omega⟩, true), (⟨2 * i + 1, by omega⟩, false),
      (⟨2 * i, by omega⟩, false),
      (⟨2 * i + 1, by omega⟩, true)]

/-- The element around the cilium is spelled by these letters. -/
theorem boundaryWord_eq_mk (g : ℕ) : boundaryWord g = FreeGroup.mk (boundaryList g) := by
  unfold boundaryWord boundaryList
  induction List.finRange g with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.flatMap_cons, ih, ← FreeGroup.mul_mk]
    rfl

/-- The reversed word of a passage has the opposite weight. -/
theorem turnWeight_flip {n : ℕ} (P : GluingPattern n) {x y : Fin n × Bool}
    (h : x.1 = y.1 → x.2 = y.2) :
    turnWeight P (y.1, !y.2) (x.1, !x.2) = -turnWeight P x y := by
  have hne : letterTarget P x ≠ letterSource P y := by
    obtain ⟨i, s⟩ := x
    obtain ⟨j, t⟩ := y
    intro e
    cases s <;> cases t <;>
      simp [letterTarget, letterSource] at e h <;> exact h e
  have : letterTarget P (y.1, !y.2) = letterSource P y := by simp [letterTarget]
  have h' : letterSource P (x.1, !x.2) = letterTarget P x := rfl
  unfold turnWeight
  rw [this, h']
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg h.not_gt, if_pos h]
  · rw [if_pos h, if_neg h.not_gt, neg_neg]

/-- The exponents of short words in the handle of the torus. -/
theorem framingExponent_torus :
    let N := framingExponent GluingPattern.puncturedTorus
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    N a = 0 ∧ N a⁻¹ = 0 ∧ N (a * b) = -1 ∧ N (b * a) = -1 ∧ N (a * b⁻¹) = 1 ∧ N (b * a⁻¹) = -1 ∧
      N (b * a * b⁻¹) = -N (b * a⁻¹ * b⁻¹) := by
  decide

/-- Conjugation by the loop around the cilium of the torus keeps the exponents of the generators,
and the inverse of that loop has the opposite exponent. -/
theorem framingExponent_conj :
    let R : FreeGroup (Fin 2) := boundaryWord 1
    (∀ i, framingExponent GluingPattern.puncturedTorus (R * FreeGroup.of i * R⁻¹) = 0) ∧
      framingExponent GluingPattern.puncturedTorus R⁻¹ = -2 := by
  decide

/-- Exponents in genus `2`: loops on two handles in increasing order have exponent `0`, in
decreasing order `-2`, and `a₁ b₁ a₂ b₂` has exponent `-2`. -/
theorem framingExponent_genusTwo :
    let N := framingExponent (GluingPattern.puncturedTorus.rep 2)
    let x : Fin (2 * 2) → FreeGroup (Fin (2 * 2)) := FreeGroup.of
    N (x 0 * x 2) = 0 ∧ N (x 2 * x 0) = -2 ∧ N (x 0 * x 1 * x 2 * x 3) = -2 ∧
      N (x 0 * x 0 * x 1) = -2 := by
  decide

/-- The weight of the ends is `1` for a loop and `-1` for its inverse and for its conjugate by the
other loop of the handle, so it tells conjugate elements apart. -/
theorem endWeight_torus :
    let e := endWeight GluingPattern.puncturedTorus
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    e a = 1 ∧ e a⁻¹ = -1 ∧ e (b⁻¹ * a * b) = -1 ∧ e (b * a * b⁻¹) = 1 := by
  decide

/-- The feet of the four letters of a handle. -/
theorem feet (g : ℕ) (i : Fin g) :
    ((letterSource (GluingPattern.puncturedTorus.rep g) (⟨2 * i, by omega⟩, true) : ℕ) = 4 * i ∧
      (letterSource (GluingPattern.puncturedTorus.rep g) (⟨2 * i + 1, by omega⟩, true) : ℕ) =
          4 * i + 1 ∧
      (letterSource (GluingPattern.puncturedTorus.rep g) (⟨2 * i, by omega⟩, false) : ℕ) =
          4 * i + 2 ∧
      (letterSource (GluingPattern.puncturedTorus.rep g) (⟨2 * i + 1, by omega⟩, false) : ℕ) =
          4 * i + 3) := by
  have h0 := foot_rep_puncturedTorus g ⟨2 * i, by omega⟩
  have h1 := foot_rep_puncturedTorus g ⟨2 * i + 1, by omega⟩
  simp only [letterSource, if_true, Bool.false_eq_true, if_false]
  simp only at h0 h1
  have := i.isLt
  omega

/-- In the standard pattern the loop `a` of a handle leaves before `b` does, and comes back
before `b` does. -/
theorem standardPattern_feet : ∀ (g : ℕ) (i : Fin g),
    ((letterSource (standardPattern g) (⟨2 * i, by omega⟩, true) : ℕ) = 4 * i ∧
      (letterTarget (standardPattern g) (⟨2 * i, by omega⟩, true) : ℕ) = 4 * i + 2) ∧
    ((letterSource (standardPattern g) (⟨2 * i + 1, by omega⟩, true) : ℕ) = 4 * i + 1 ∧
      (letterTarget (standardPattern g) (⟨2 * i + 1, by omega⟩, true) : ℕ) = 4 * i + 3) :=
  fun g i => ⟨⟨(feet g i).1, (feet g i).2.2.1⟩, (feet g i).2.1, (feet g i).2.2.2⟩

/-- The numbers of p.38: with `a_(i+1)`, `b_(i+1)` the loops `2 i + 1`, `2 i` and half-edges
counted from `1`, `t(a) = 4 (i+1) = s(a) + 2`, `t(b) = 4 (i+1) - 1 = s(b) + 2`, and
`t(c⁻¹) = s(c)`. -/
theorem standardPattern_source_target : ∀ (g : ℕ) (i : Fin g),
    let s := fun c => (letterSource (standardPattern g) c : ℕ) + 1
    let t := fun c => (letterTarget (standardPattern g) c : ℕ) + 1
    let a : Fin (2 * g) × Bool := (⟨2 * i + 1, by omega⟩, true)
    let b : Fin (2 * g) × Bool := (⟨2 * i, by omega⟩, true)
    t a = 4 * ((i : ℕ) + 1) ∧ t a = s a + 2 ∧ t b = 4 * ((i : ℕ) + 1) - 1 ∧ t b = s b + 2 ∧
      t (a.1, false) = s a ∧ t (b.1, false) = s b := by
  intro g i
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := standardPattern_feet g i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [letterTarget, Bool.not_true, Bool.not_false] at * <;> omega

/-- The foot of a pattern cast along an equation of ranks. -/
theorem foot_cast {a b : ℕ} (h : a = b) (P : GluingPattern a) (e : Fin b ⊕ Fin b) :
    ((h ▸ P).foot e : ℕ) = P.foot (e.map (Fin.cast h.symm) (Fin.cast h.symm)) := by
  subst h
  cases e <;> rfl

/-- The feet of `r` annuli one after the other. -/
theorem foot_rep_annulus : ∀ (r : ℕ) (j : Fin (1 * r)),
    ((GluingPattern.annulus.rep r).foot (.inl j) : ℕ) = 2 * j ∧
      ((GluingPattern.annulus.rep r).foot (.inr j) : ℕ) = 2 * j + 1
  | 0, j => j.elim0
  | r + 1, j => by
    have ih := foot_rep_annulus r
    revert j
    change ∀ j : Fin (1 * r + 1), _
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [GluingPattern.rep, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm]
        using ih j
    · fin_cases j
      simp [GluingPattern.rep, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm,
        GluingPattern.annulus]
      exact ⟨rfl, rfl⟩

/-- The feet of the annuli of the standard pattern: the `j`-th follows the `g` handles and has
its two feet next to each other. -/
theorem standardPattern_foot : ∀ (g m : ℕ) (i : Fin (2 * g + m)),
    ((standardPattern g m).foot (.inl i) : ℕ) =
        (if (i : ℕ) < 2 * g then 4 * ((i : ℕ) / 2) + i % 2 else 2 * (i : ℕ)) ∧
      ((standardPattern g m).foot (.inr i) : ℕ) =
        (if (i : ℕ) < 2 * g then 4 * ((i : ℕ) / 2) + i % 2 + 2 else 2 * (i : ℕ) + 1)
  | g, 0, i => by
    have := foot_rep_puncturedTorus g i
    have hi : (i : ℕ) < 2 * g := i.isLt
    rw [if_pos hi, if_pos hi]
    exact this
  | g, m + 1, i => by
    have ih := standardPattern_foot g m
    revert i
    change ∀ i : Fin (2 * g + m + 1), _
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [standardPattern, addAnnuli, GluingPattern.sum, GluingPattern.foot,
        Equiv.sumSumSumComm] using ih i
    · fin_cases i
      simp [standardPattern, addAnnuli, GluingPattern.sum, GluingPattern.foot,
        Equiv.sumSumSumComm, GluingPattern.annulus]
      exact ⟨rfl, rfl⟩

/-- The feet of the pattern of the library of genus `g` with `m + 1` boundary circles. -/
theorem ofGenus_foot : ∀ (g m : ℕ) (i : Fin (2 * g + m)),
    ((GluingPattern.ofGenus g m).foot (.inl i) : ℕ) =
        (if (i : ℕ) < 2 * g then 4 * ((i : ℕ) / 2) + i % 2 else 2 * (i : ℕ)) ∧
      ((GluingPattern.ofGenus g m).foot (.inr i) : ℕ) =
        (if (i : ℕ) < 2 * g then 4 * ((i : ℕ) / 2) + i % 2 + 2 else 2 * (i : ℕ) + 1) := by
  intro g m i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa [GluingPattern.ofGenus, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm]
      using foot_rep_puncturedTorus g i
  · obtain ⟨hl, hr⟩ := foot_rep_annulus m (Fin.cast (one_mul m).symm i)
    have el := foot_cast (one_mul m) (GluingPattern.annulus.rep m) (.inl i)
    have er := foot_cast (one_mul m) (GluingPattern.annulus.rep m) (.inr i)
    simp only [Sum.map_inl, Sum.map_inr] at el er
    simp [GluingPattern.foot] at hl hr el er
    simp [GluingPattern.ofGenus, GluingPattern.sum, GluingPattern.foot, Equiv.sumSumSumComm,
      el, er, hl, hr]
    omega

/-- It is the pattern of the library of genus `g` with `m + 1` boundary circles. -/
theorem standardPattern_eq_ofGenus :
    ∀ g m : ℕ, standardPattern g m = GluingPattern.ofGenus g m := by
  intro g m
  have key : ∀ e, ((standardPattern g m).foot e : ℕ) = (GluingPattern.ofGenus g m).foot e := by
    rintro (i | i)
    · exact (standardPattern_foot g m i).1.trans (ofGenus_foot g m i).1.symm
    · exact (standardPattern_foot g m i).2.trans (ofGenus_foot g m i).2.symm
  rcases hs : standardPattern g m with ⟨e, h⟩
  rcases ho : GluingPattern.ofGenus g m with ⟨e', h'⟩
  obtain rfl : e = e' := Equiv.ext fun x => Fin.ext <| by simpa [hs, ho] using key x
  rfl

/-- The loop algebra of genus `g` is that of the standard pattern. -/
theorem graphAlgebra_eq_standardPattern {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (F : CoendAlgebra C) (g : ℕ) : graphAlgebra F g = GluingPattern.algebra (standardPattern g) F :=
  rfl

/-- The pattern of the graph algebra with marked points is the standard pattern. -/
theorem graphPattern_eq_standardPattern (g : ℕ) :
    ∀ m, _root_.AGS.graphPattern g m = standardPattern g m
  | 0 => rfl
  | m + 1 => congrArg (·.sum GluingPattern.annulus) (graphPattern_eq_standardPattern g m)

/-- The weights along a run of handles in increasing order all are `1`. -/
theorem weights_run (g : ℕ) : ∀ (x : Fin (2 * g) × Bool) (l : List (Fin g)),
    (∀ i ∈ l, (letterTarget (GluingPattern.puncturedTorus.rep g) x : ℕ) < 4 * (i : ℕ)) →
        l.Pairwise (· < ·) →
    let L := l.flatMap fun i : Fin g =>
      [((⟨2 * i, by omega⟩, true) : Fin (2 * g) × Bool), (⟨2 * i + 1, by omega⟩, false),
        (⟨2 * i, by omega⟩, false), (⟨2 * i + 1, by omega⟩, true)]
    (List.zipWith (turnWeight (GluingPattern.puncturedTorus.rep g)) (x :: L) L).sum =
        4 * (l.length : ℤ) ∧
      (L.map fun y => if y.2 then (1 : ℤ) else -1).sum = 0
  | x, [], _, _ => by simp
  | x, i :: l, hx, hl => by
    obtain ⟨a, b, c, d⟩ := feet g i
    rw [List.pairwise_cons] at hl
    have ih := weights_run g (⟨2 * i + 1, by omega⟩, true) l
      (fun j hj => by
        have := hl.1 j hj
        rw [Fin.lt_def] at this
        simp only [letterTarget, Bool.not_true]
        omega) hl.2
    have hi := hx i (by simp)
    simp only at ih ⊢
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.zipWith_cons_cons,
      List.sum_cons, List.map_cons, ih.1, ih.2, List.length_cons]
    refine ⟨?_, by simp⟩
    have e : ∀ {p q : Fin (2 * g) × Bool},
        (letterTarget (GluingPattern.puncturedTorus.rep g) p : ℕ) <
        letterSource (GluingPattern.puncturedTorus.rep g) q →
            turnWeight (GluingPattern.puncturedTorus.rep g) p q = 1 := fun h => if_pos h
    rw [e (p := x) (by omega), e (by simp only [letterTarget, Bool.not_true]; omega),
      e (by simp only [letterTarget, Bool.not_false]; omega),
      e (by simp only [letterTarget, Bool.not_false]; omega)]
    push_cast
    ring

/-- A word of commutators of handles is reduced. -/
theorem isReduced_flatMap (g : ℕ) (l : List (Fin g)) :
    FreeGroup.IsReduced (l.flatMap fun i : Fin g =>
      [((⟨2 * i, by omega⟩, true) : Fin (2 * g) × Bool), (⟨2 * i + 1, by omega⟩, false),
        (⟨2 * i, by omega⟩, false), (⟨2 * i + 1, by omega⟩, true)]) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rcases l with _ | ⟨j, l⟩
    · simp [FreeGroup.IsReduced.singleton, FreeGroup.isReduced_cons_cons]
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
      simp only [FreeGroup.isReduced_cons_cons] at ih ⊢
      refine ⟨by simp, by simp, by simp, ?_, ih⟩
      simp only [Fin.ext_iff]
      omega

/-- The sum along two runs is that along each and the weight of the passage between them. -/
theorem turnSum_append {n : ℕ} (P : GluingPattern n) :
    ∀ (x : Fin n × Bool) (l : List (Fin n × Bool)) (y : Fin n × Bool) (m : List (Fin n × Bool)),
      turnSum P ((x :: l) ++ y :: m) =
        turnSum P (x :: l) + turnWeight P (l.getLastD x) y + turnSum P (y :: m)
  | x, [], y, m => by simp [turnSum]
  | x, z :: l, y, m => by
    have ih := turnSum_append P z l y m
    simp only [turnSum, List.cons_append, List.tail_cons, List.zipWith_cons_cons,
      List.sum_cons, List.getLastD_cons] at ih ⊢
    omega

/-- The exponent of the loop around the cilium is `2 g`. -/
theorem framingExponent_boundaryWord (g : ℕ) :
    framingExponent (GluingPattern.puncturedTorus.rep g) (boundaryWord g) = 2 * (g : ℤ) := by
  rcases g with _ | g
  · rfl
  have hred := isReduced_flatMap (g + 1) (List.finRange (g + 1))
  have hred2 := isReduced_flatMap (g + 1) (List.finRange (g + 1) ++ List.finRange (g + 1))
  rw [List.flatMap_append] at hred2
  unfold framingExponent endWeight
  rw [boundaryWord_eq_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk, FreeGroup.toWord_mk]
  unfold boundaryList
  rw [hred.reduce_eq, hred2.reduce_eq]
  obtain ⟨a, b, c, d⟩ := feet (g + 1) 0
  have hsorted := List.pairwise_lt_finRange (g + 1)
  rw [List.finRange_succ, List.pairwise_cons] at hsorted
  have run := weights_run (g + 1) (⟨2 * (0 : Fin (g + 1)) + 1,
      by simp only [Fin.val_zero]; omega⟩, true)
    ((List.finRange g).map Fin.succ)
    (fun i hi => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
      simp only [letterTarget, Bool.not_true, Fin.val_succ]
      simp only [Fin.val_zero] at d ⊢
      omega) hsorted.2
  simp only [List.length_map, List.length_finRange] at run
  rw [List.finRange_succ, List.flatMap_cons]
  simp only [List.cons_append, List.nil_append]
  set L := ((List.finRange g).map Fin.succ).flatMap _ with hL
  rw [← List.cons_append, ← List.cons_append, ← List.cons_append, ← List.cons_append,
    turnSum_append]
  have e : ∀ {p q : Fin (2 * (g + 1)) × Bool},
      (letterTarget (GluingPattern.puncturedTorus.rep (g + 1)) p : ℕ) <
      letterSource (GluingPattern.puncturedTorus.rep (g + 1)) q →
          turnWeight (GluingPattern.puncturedTorus.rep (g + 1)) p q = 1 := fun h => if_pos h
  have hend : ∀ q : Fin (2 * (g + 1)) × Bool, q ∈ (⟨2 * (0 : Fin (g + 1)) + 1,
      by simp only [Fin.val_zero]; omega⟩, true) :: L →
      turnWeight (GluingPattern.puncturedTorus.rep (g + 1)) q (⟨2 * (0 : Fin (g + 1)),
          by simp only [Fin.val_zero]; omega⟩, true) = -1 := by
    intro q hq
    refine if_neg fun h => ?_
    rw [Fin.lt_def, a] at h
    simp only [Fin.val_zero] at h
    omega
  rw [hend _ (by
    rw [List.getLastD_cons, List.getLastD_cons, List.getLastD_cons]
    rcases L.eq_nil_or_concat with h | ⟨l', q, h⟩
    · simp [h]
    · simp [h])]
  simp only [turnSum, List.tail_cons, List.zipWith_cons_cons, List.sum_cons, List.map_cons, run.1,
    run.2]
  rw [e (by simp only [letterTarget, Bool.not_true]; simp only [Fin.val_zero] at *; omega),
    e (by simp only [letterTarget, Bool.not_false]; simp only [Fin.val_zero] at *; omega),
    e (by simp only [letterTarget, Bool.not_false]; simp only [Fin.val_zero] at *; omega)]
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast
  omega

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {n : ℕ} {P : GluingPattern n}
  {u : Fin n → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ}

/-- With invertible loops the monodromy of an element is the framed product. -/
theorem iff_of_units (hu : ∀ i, (u i).1 = generator P F i) (w : FreeGroup (Fin n))
    (M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X) :
    IsCurveMonodromy θ P F w M ↔ ∀ V : C, M V =
      (Vᘁ : C) ◁ ((show Aut V from θ.app V) ^ (-framingExponent P w)).hom ≫
        (FreeGroup.lift u w).1 V := by
  refine ⟨?_, fun h => ⟨u, hu, h⟩⟩
  rintro ⟨u', hu', h⟩
  obtain rfl : u' = u := funext fun i => Units.ext ((hu' i).trans (hu i).symm)
  exact h

/-- A letter has the monodromy of its loop, and the trivial element the unit matrix. -/
theorem of_iff (hu : ∀ i, (u i).1 = generator P F i) (i : Fin n)
    (M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X) :
    (IsCurveMonodromy θ P F (FreeGroup.of i) M ↔ M = generator P F i) ∧
      (IsCurveMonodromy θ P F 1 M ↔ M = 1) := by
  have hN : framingExponent P (FreeGroup.of i) = 0 := by
    have hlt : ¬ letterTarget P (i, true) < letterSource P (i, true) := by
      simpa [letterSource, letterTarget] using (P.lt i).le
    simp [framingExponent, endWeight, turnSum, turnWeight, FreeGroup.toWord_mul, hlt]
  constructor
  · rw [iff_of_units hu]
    simp only [hN, neg_zero, FreeGroup.lift_apply_of, hu]
    constructor
    · intro h
      funext V
      rw [h V]
      show _ ◁ 𝟙 V ≫ _ = _
      rw [whiskerLeft_id]
      exact Category.id_comp _
    · rintro rfl V
      show _ = _ ◁ 𝟙 V ≫ _
      rw [whiskerLeft_id]
      exact (Category.id_comp _).symm
  · rw [iff_of_units hu]
    simp only [show framingExponent P (1 : FreeGroup (Fin n)) = 0 by
      simp [framingExponent, endWeight, turnSum], neg_zero, map_one, Units.val_one]
    constructor
    · intro h
      funext V
      rw [h V]
      show _ ◁ 𝟙 V ≫ _ = _
      rw [whiskerLeft_id]
      exact Category.id_comp _
    · rintro rfl V
      show _ = _ ◁ 𝟙 V ≫ _
      rw [whiskerLeft_id]
      exact (Category.id_comp _).symm

/-- With invertible loops every element has exactly one monodromy. -/
theorem existsUnique_of_units (hu : ∀ i, (u i).1 = generator P F i) (w : FreeGroup (Fin n)) :
    ∃! M, IsCurveMonodromy θ P F w M :=
  ⟨fun V => (Vᘁ : C) ◁ ((show Aut V from θ.app V) ^ (-framingExponent P w)).hom ≫
      (FreeGroup.lift u w).1 V, (iff_of_units hu w _).2 fun _ => rfl,
    fun M hM => funext ((iff_of_units hu w M).1 hM)⟩

/-- On the torus the monodromy of `a b` is `θ` times the product of those of `a` and `b`. -/
theorem mul_iff {u : Fin (2 * 1) →
    (_root_.AGS.Monodromy (GluingPattern.algebra (GluingPattern.puncturedTorus.rep 1) F).X)ˣ}
    (hu : ∀ i, (u i).1 = generator (GluingPattern.puncturedTorus.rep 1) F i)
    (M : _root_.AGS.Monodromy (GluingPattern.algebra (GluingPattern.puncturedTorus.rep 1) F).X) :
    IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep 1) F
        (FreeGroup.of 0 * FreeGroup.of 1) M ↔
      ∀ V : C, M V = (Vᘁ : C) ◁ θ.hom.app V ≫
        (generator (GluingPattern.puncturedTorus.rep 1) F 0 *
          generator (GluingPattern.puncturedTorus.rep 1) F 1) V := by
  have hN : framingExponent (GluingPattern.puncturedTorus.rep 1)
      (FreeGroup.of 0 * FreeGroup.of 1) = -1 := by decide
  rw [iff_of_units hu]
  simp only [hN, neg_neg, map_mul, FreeGroup.lift_apply_of, Units.val_mul, hu]
  refine forall_congr' fun V => ?_
  rw [show (show Aut V from θ.app V) ^ (1 : ℤ) = θ.app V from zpow_one _]
  exact Iff.rfl

/-- An inverse letter has the inverse matrix. -/
theorem inv_iff (hu : ∀ i, (u i).1 = generator P F i) (i : Fin n)
    (M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X) :
    IsCurveMonodromy θ P F (FreeGroup.of i)⁻¹ M ↔ M = ((u i)⁻¹).1 := by
  have hN : framingExponent P (FreeGroup.of i)⁻¹ = 0 := by
    have hlt : letterTarget P (i, false) < letterSource P (i, false) := by
      simpa [letterSource, letterTarget] using P.lt i
    have hw : ((FreeGroup.of i)⁻¹ : FreeGroup (Fin n)).toWord = [(i, false)] := by
      rw [FreeGroup.toWord_inv, FreeGroup.toWord_of]; rfl
    simp [framingExponent, endWeight, turnSum, turnWeight, FreeGroup.toWord_mul, hw, hlt]
  rw [iff_of_units hu]
  simp only [hN, neg_zero, map_inv, FreeGroup.lift_apply_of]
  constructor
  · intro h
    funext V
    rw [h V]
    show _ ◁ 𝟙 V ≫ _ = _
    rw [whiskerLeft_id]
    exact Category.id_comp _
  · rintro rfl V
    show _ = _ ◁ 𝟙 V ≫ _
    rw [whiskerLeft_id]
    exact (Category.id_comp _).symm

/-- The rule of the source: for a root `κ` of the inverse twist the monodromy of an element on the
standard graph is the product of the normalised loops with `κ` to the sum of the weights of the
passages, times `κ` to the weight of the ends. -/
theorem iff_source {g : ℕ} {κ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (hκ : κ ≪≫ κ = θ.symm)
    {v : Fin (2 * g) →
      (_root_.AGS.Monodromy (GluingPattern.algebra (GluingPattern.puncturedTorus.rep g) F).X)ˣ}
    (hv : ∀ i, (v i).1 = loopMonodromy κ (GluingPattern.puncturedTorus.rep g) F i)
    (w : FreeGroup (Fin (2 * g)))
    (M : _root_.AGS.Monodromy (GluingPattern.algebra (GluingPattern.puncturedTorus.rep g) F).X) :
    IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep g) F w M ↔
      M = Monodromy.scale κ (endWeight (GluingPattern.puncturedTorus.rep g) w +
        turnSum (GluingPattern.puncturedTorus.rep g) w.toWord) (FreeGroup.lift v w).1 := by
  let A := (GluingPattern.algebra (GluingPattern.puncturedTorus.rep g) F).X
  let z : ℤ → (_root_.AGS.Monodromy A)ˣ := Monodromy.scalarUnit κ
  have hz : ∀ p q, z p * z q = z (p + q) := fun p q => Units.ext <| by
    show Monodromy.scale κ p 1 * Monodromy.scale κ q 1 = Monodromy.scale κ (p + q) 1
    rw [Monodromy.mul_scale_one, Monodromy.scale_scale, add_comm]
  have hz0 : z 0 = 1 := Units.ext (Monodromy.scale_zero κ 1)
  let x : Fin (2 * g) → (_root_.AGS.Monodromy A)ˣ := fun i => v i * z 1
  have hx : ∀ i, (x i).1 = generator (GluingPattern.puncturedTorus.rep g) F i := fun i => by
    show (v i).1 * Monodromy.scale κ 1 1 = _
    rw [Monodromy.mul_scale_one, hv]
    exact MonodromySanity.scale_loopMonodromy (by rwa [hκ, Iso.symm_symm_eq]) _ _
  have hxi : ∀ p i, Commute (z p) (x i) := fun p i => Units.ext (by
    show (z p).1 * (x i).1 = (x i).1 * (z p).1
    rw [hx]
    exact commute_scale_one_generator F κ p _ i)
  have hc : ∀ a p, Commute (z p) (FreeGroup.lift x a) := fun a p => by
    induction a using FreeGroup.induction_on with
    | C1 => simp
    | of i => simpa using hxi p i
    | inv_of i _ => simpa using (hxi p i).inv_right
    | mul a b ha hb => simpa using ha.mul_right hb
  have hl : ∀ a, FreeGroup.lift v a = FreeGroup.lift x a * z (-exponentSum a) := fun a => by
    induction a using FreeGroup.induction_on with
    | C1 => simp [exponentSum, hz0]
    | of i => simp [exponentSum, x, _root_.mul_assoc, hz, hz0]
    | inv_of i h =>
      rw [map_inv, h, _root_.mul_inv_rev, map_inv]
      rw [show (z (-exponentSum (FreeGroup.of i)))⁻¹ = z (-exponentSum (FreeGroup.of i)⁻¹) from
        inv_eq_of_mul_eq_one_right (by simp [exponentSum, hz, hz0])]
      exact (hc _ _).inv_right.eq
    | mul a b ha hb =>
      rw [map_mul, ha, hb, map_mul, exponentSum_mul, neg_add, ← hz]
      simp only [_root_.mul_assoc]
      rw [← _root_.mul_assoc (z _) (FreeGroup.lift x b), (hc b _).eq, _root_.mul_assoc]
  have hN := two_mul_turnFraming (handlePosition_injective (g := g)) w
  rw [← framingExponent_standard, rotation, rotation,
    ← turnSum_standard _ FreeGroup.isReduced_toWord,
    ← turnSum_standard _ FreeGroup.isReduced_toWord] at hN
  have he : endWeight (GluingPattern.puncturedTorus.rep g) w +
      turnSum (GluingPattern.puncturedTorus.rep g) w.toWord + -exponentSum w =
        2 * framingExponent (GluingPattern.puncturedTorus.rep g) w := by
    rw [hN, endWeight]
    ring
  have hpow : ∀ (V : C) (m : ℤ),
      (show Aut V from κ.app V) ^ (2 * m) = (show Aut V from θ.app V) ^ (-m) := fun V m => by
    rw [zpow_mul, zpow_neg, ← inv_zpow]
    congr 1
    rw [zpow_two]
    refine Iso.ext ?_
    exact congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app V) hκ
  rw [iff_of_units hx, hl, Units.val_mul, show (z (-exponentSum w)).1 =
    Monodromy.scale κ (-exponentSum w) 1 from rfl, Monodromy.mul_scale_one, Monodromy.scale_scale,
    he]
  refine (forall_congr' fun V => ?_).trans funext_iff.symm
  show _ ↔ M V = (Vᘁ : C) ◁ ((show Aut V from κ.app V) ^ _).hom ≫ _
  rw [hpow]

end General

section Boundary

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- A negative integral power of the twist is a power of its inverse. -/
theorem zpow_neg_natCast_hom (V : C) (m : ℕ) :
    ((show Aut V from θ.app V) ^ (-(m : ℤ))).hom = ((show End V from θ.inv.app V) ^ m : End V) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, End.mul_def, ← ih]
    rfl

/-- Around the cilium: `θ^(-2g)` times the product of the commutators of the handles. -/
theorem boundary_iff (g : ℕ) (M : _root_.AGS.Monodromy (graphAlgebra F g).X) :
    IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep g) F (boundaryWord g) M ↔
      ∃ u : Fin (2 * g) → (_root_.AGS.Monodromy (graphAlgebra F g).X)ˣ,
        (∀ i, (u i).1 = generator _ F i) ∧
        ∀ V : C, M V = (Vᘁ : C) ◁ ((show End V from θ.inv.app V) ^ (2 * g) : End V) ≫
          ((List.finRange g).map fun i : Fin g => u ⟨2 * i, by omega⟩ *
            (u ⟨2 * i + 1, by omega⟩)⁻¹ * (u ⟨2 * i, by omega⟩)⁻¹ *
              u ⟨2 * i + 1, by omega⟩).prod.1 V := by
  have he : ∀ V : C, ((show Aut V from θ.app V) ^ (-(2 * (g : ℤ)))).hom =
      ((show End V from θ.inv.app V) ^ (2 * g) : End V) := fun V => by
    rw [← zpow_neg_natCast_hom (θ := θ) V (2 * g)]
    push_cast
    rfl
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun V => ?_
  rw [framingExponent_boundaryWord, he V, boundaryWord, map_list_prod, List.map_map]
  simp [Function.comp_def]

end Boundary

variable (G : Type) [CommGroup G]

/-- With the degree twist the loop around the cilium of the torus is contractible. -/
theorem boundary_degTwist :
    IsCurveMonodromy (degTwist G) (GluingPattern.puncturedTorus.rep 1) (crossedCoend G)
        (boundaryWord 1) 1 := by
  refine (boundary_iff 1 _).2 ⟨![unitZero G, unitOne G], ?_, fun V => ?_⟩
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  · refine (framed_word_eq_one G V).trans ?_
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, _root_.mul_one]
    rfl

/-- A single loop is not contractible. -/
theorem not_of_one [Nontrivial G] :
    ¬ IsCurveMonodromy (degTwist G) (GluingPattern.puncturedTorus.rep 1) (crossedCoend G)
        (FreeGroup.of 0) 1 := by
  rintro ⟨u, hu, h⟩
  exact generator_zero_ne_one G (((of_iff hu 0 1).1.1 ⟨u, hu, h⟩).symm)

/-- Without the twist the loop around the cilium of the torus is not the unit matrix. -/
theorem not_boundary_refl :
    ¬ IsCurveMonodromy (Iso.refl (𝟭 (CrossedRel (Multiplicative (ZMod 3)))))
        (GluingPattern.puncturedTorus.rep 1)
      (crossedCoend (Multiplicative (ZMod 3))) (boundaryWord 1) 1 := fun h => by
  obtain ⟨u, hu, h⟩ := (boundary_iff 1 _).1 h
  refine commutator_three_ne_one (funext fun V => ((h V).trans ?_).symm)
  have hid : ((show End V from (Iso.refl (𝟭 (CrossedRel (Multiplicative (ZMod 3))))).inv.app V) ^
      (2 * 1) : End V) = 𝟙 V := one_pow _
  have h₀ : u 0 = unitZero _ := Units.ext (hu 0)
  have h₁ : u 1 = unitOne _ := Units.ext (hu 1)
  rw [hid, MonoidalCategory.whiskerLeft_id, ← h₀, ← h₁]
  have hp := _root_.mul_one (u 0 * (u 1)⁻¹ * (u 0)⁻¹ * u 1)
  exact (Category.id_comp _).trans
    (congrArg (fun x : (_root_.AGS.Monodromy (L (Multiplicative (ZMod 3))).X)ˣ => x.1 V) hp)

/-- On the free crossed set of degree `1` the monodromy of `a b` carries the element of `b` times
that of `a`: the first letter acts first. -/
theorem isFreeValue_word {H : Type} [Group H]
    {M : _root_.AGS.Monodromy (graphAlgebra (crossedCoend H) 1).X}
    (h : IsCurveMonodromy (degTwist H) (GluingPattern.puncturedTorus.rep 1) (crossedCoend H)
      (FreeGroup.of 0 * FreeGroup.of 1) M) :
    IsFreeValue (P := GluingPattern.puncturedTorus.rep 1) H M fun c => c 1 * c 0 := by
  obtain ⟨u, hu, h'⟩ := h
  have hM := (mul_iff hu M).1 ⟨u, hu, h'⟩ (orbit (1 : H))
  have ht : (degTwist H).hom.app (orbit (1 : H)) = 𝟙 _ := hom_ext fun x y => by
    change H at x y
    show (x * 1 * x⁻¹) * x = y ↔ x = y
    simp
  intro v w q
  rw [hM, ht, MonoidalCategory.whiskerLeft_id]
  refine Iff.trans ?_ (isFreeValue_mul H (flips_rep H 1 one_le_two)
    (isFreeValue_generator H 0) (isFreeValue_generator H 1) v w q)
  erw [Category.id_comp]

/-- The order of the letters matters: for `S₃` the monodromy of `a b` does not carry the element
of `a` times that of `b`. -/
theorem word_order :
    ∀ M, IsCurveMonodromy (degTwist (Equiv.Perm (Fin 3))) (GluingPattern.puncturedTorus.rep 1)
      (crossedCoend (Equiv.Perm (Fin 3))) (FreeGroup.of 0 * FreeGroup.of 1) M →
        ¬ IsFreeValue (P := GluingPattern.puncturedTorus.rep 1) _ M fun c => c 0 * c 1 := by
  intro M h h'
  have h₂ := (isFreeValue_word h 1 _ _).2 ⟨![Equiv.swap 0 1, Equiv.swap 1 2], rfl, rfl⟩
  obtain ⟨c, hc, h₃⟩ := (h' 1 _ _).1 h₂
  obtain rfl := flatPt_injective 2 hc
  revert h₃
  decide +kernel

section Line

open SingleObjLine

attribute [local instance] SingleObj.commMonoidalCategory lineBraided lineRightRigid lineTensorLeft

/-- On the line the loop around the cilium has the power `-2g` of the twist. -/
theorem boundary_line (g : ℕ) :
    IsCurveMonodromy lineTwist (GluingPattern.puncturedTorus.rep g) lineCoend (boundaryWord g)
      fun _ => Multiplicative.ofAdd (-2 * (g : ℤ)) := by
  refine (boundary_iff g _).2 ⟨1, fun i => (generator_line _ _).symm, fun V => ?_⟩
  simp only [Pi.one_apply, inv_one, _root_.mul_one, List.map_const', List.prod_replicate, one_pow]
  rw [← zpow_neg_natCast_hom (θ := lineTwist) V (2 * g)]
  show _ = (show Multiplicative ℤ from (1 : _root_.AGS.Monodromy (graphAlgebra lineCoend g).X) V) *
    (show Multiplicative ℤ from ((show Aut V from lineTwist.app V) ^ (-((2 * g : ℕ) : ℤ))).hom)
  rw [lineTwist_zpow]
  show _ = (show Multiplicative ℤ from MonObj.one (X := (graphAlgebra lineCoend g).X)) *
    (show Multiplicative ℤ from ε_ V (Vᘁ : Line)) * _
  rw [show (show Multiplicative ℤ from MonObj.one (X := (graphAlgebra lineCoend g).X)) = 1 from
    tensorPowUnit_line _]
  show _ = (1 * 1 : Multiplicative ℤ) * _
  rw [_root_.one_mul, _root_.one_mul]
  congr 1

end Line

end DefectTQFT.AGS.CurveMonodromySanity
