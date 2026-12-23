/-
Tests of the Tait graph data and of the Nahm sum.
-/
import Canon.ColoredJones.Tail.NahmSum
import Canon.Diagram.Reduced
import Canon.Diagram.StateGraph
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.ColoredJones.Tail.EulerProduct
import Canon.Lemmas.ColoredJones.Tail.NahmStates
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.FurtherTheory.NahmSum.ConnectedSum
import Canon.Lemmas.FurtherTheory.NahmSum.Integrality
import Canon.Lemmas.FurtherTheory.NahmSum.Values
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests of the Nahm sum

* Faces, incidences and degrees of the standard diagrams: the circles of the all-`A` state and
  the faces are `c + 2` in number and there are `2 c` incidences.
* The quadratic form as the sum of squares over the incidences minus the Laplacian form of the
  all-`A` state graph; values
  of the two forms on the trefoils and the Hopf link; labellings in and outside the lattice.
* For any alternating diagram: vertices and faces are `c + 2`, incidences and degrees are as
  counted, and the lattices of two chosen faces correspond by a shift.
* The infinite product agrees with every long enough partial product, starts
  `1 - q - q ^ 2 + q ^ 5` and is Mathlib's pentagonal series.
* On the figure-eight diagram the two forms are those of the source's example.
* For the Hopf link the Nahm sum times `(q; q)_∞ ^ 2` starts `1 + q`, as its tail `1 / (1 - q)`
  does; for the unknot with a negative curl two terms of exponent `0` cancel by their signs.
* For a reduced alternating diagram in one piece the sum is regular with integer exponents, has
  constant term `1` and does not depend on the chosen face; for a diagram in two pieces it is not
  regular.
* The whole sums of the unknot with a curl, the Hopf link, the two trefoils and the figure-eight
  diagram: `1 / (1 - q)` three times, and `(q; q)_∞ / (1 - q)` for the left-handed trefoil and
  for the figure-eight diagram, whose reduced Tait graphs are both a triangle.
* The sum of a connected sum is `1 - q` times the product of the two sums, with values on the
  sums of two trefoils.
-/

namespace Diagram

namespace PD

namespace NahmSumSanity

open Example

/-! ### Faces and incidences -/

/-- The numbers of faces of the standard diagrams. -/
theorem card_taitFace :
    Fintype.card hopf.TaitFace = 2 ∧ Fintype.card trefoilLeft.TaitFace = 2 ∧
      Fintype.card trefoilRight.TaitFace = 3 ∧ Fintype.card figureEight.TaitFace = 3 := by
  decide +kernel

/-- The circles of the all-`A` state and the faces together are two more than the crossings. -/
theorem card_circle_add_card_taitFace :
    Fintype.card (hopf.Circle fun _ => false) + Fintype.card hopf.TaitFace = 4 ∧
      Fintype.card (trefoilLeft.Circle fun _ => false) + Fintype.card trefoilLeft.TaitFace = 5 ∧
      Fintype.card (trefoilRight.Circle fun _ => false) + Fintype.card trefoilRight.TaitFace = 5 ∧
      Fintype.card (figureEight.Circle fun _ => false) + Fintype.card figureEight.TaitFace = 6 := by
  decide +kernel

/-- There are two incidences for each crossing. -/
theorem card_taitIncidence :
    Fintype.card hopf.TaitIncidence = 4 ∧ Fintype.card trefoilLeft.TaitIncidence = 6 ∧
      Fintype.card figureEight.TaitIncidence = 8 := by
  decide +kernel

/-- The Tait graph of the left-handed trefoil is a triangle: three vertices of two incidences,
two faces of three, each vertex incident once with each face. -/
theorem trefoilLeft_data :
    (∀ v, trefoilLeft.incidenceDegree (Sum.inl v) = 2) ∧
      (∀ p, trefoilLeft.incidenceDegree (Sum.inr p) = 3) ∧
      ∀ v p, trefoilLeft.incidenceMult v p = 1 := by
  decide +kernel

/-- The Tait graph of the right-handed trefoil has two vertices joined by three edges. -/
theorem trefoilRight_data :
    (∀ v, trefoilRight.incidenceDegree (Sum.inl v) = 3) ∧
      (∀ p, trefoilRight.incidenceDegree (Sum.inr p) = 2) ∧
      ∀ v p, trefoilRight.incidenceMult v p = 1 := by
  decide +kernel

/-- The quadratic form is the sum over the incidences of the squares of the sums of the two
labels, minus the Laplacian form of the Tait graph. -/
theorem nahmA_eq (D : PD) (l : (D.Circle fun _ => false) ⊕ D.TaitFace → ℤ) :
    D.nahmA l =
      (∑ e : D.TaitIncidence,
        (l (Sum.inl (D.incidenceVertex e)) + l (Sum.inr (D.incidenceFace e))) ^ 2) -
      ∑ c : D.Crossing, (l (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
        l (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2 := by
  have h1 : ∑ v, (D.incidenceDegree (Sum.inl v) : ℤ) * l (Sum.inl v) ^ 2 =
      ∑ e : D.TaitIncidence, l (Sum.inl (D.incidenceVertex e)) ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ D.incidenceVertex]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => l (Sum.inl v) ^ 2)
      fun e he => by rw [(Finset.mem_filter.1 he).2], Finset.sum_const, nsmul_eq_mul]
    rfl
  have h2 : ∑ p, (D.incidenceDegree (Sum.inr p) : ℤ) * l (Sum.inr p) ^ 2 =
      ∑ e : D.TaitIncidence, l (Sum.inr (D.incidenceFace e)) ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ D.incidenceFace]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => l (Sum.inr v) ^ 2)
      fun e he => by rw [(Finset.mem_filter.1 he).2], Finset.sum_const, nsmul_eq_mul]
    rfl
  have h3 : ∑ v, ∑ p, (D.incidenceMult v p : ℤ) * l (Sum.inl v) * l (Sum.inr p) =
      ∑ e : D.TaitIncidence, l (Sum.inl (D.incidenceVertex e)) *
        l (Sum.inr (D.incidenceFace e)) := by
    rw [← Finset.sum_fiberwise Finset.univ D.incidenceVertex]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_fiberwise _ D.incidenceFace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.filter_filter, Finset.sum_congr rfl (g := fun _ => l (Sum.inl v) * l (Sum.inr p))
      fun e he => by rw [(Finset.mem_filter.1 he).2.1, (Finset.mem_filter.1 he).2.2],
      Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rfl
  unfold nahmA
  rw [Fintype.sum_sum_type, h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The Tait graph is the state graph of the all-`A` state: however the two ends of each of its
edges are named, the quadratic form is the sum over the incidences minus the sum over the edges
of the squares of the differences at their ends. -/
theorem nahmA_eq_stateGraph (D : PD) (l : (D.Circle fun _ => false) ⊕ D.TaitFace → ℤ)
    (u v : D.Crossing → D.Circle fun _ => false)
    (h : ∀ c, (D.stateGraph fun _ => false).IsLink c (u c) (v c)) :
    D.nahmA l =
      (∑ e : D.TaitIncidence,
        (l (Sum.inl (D.incidenceVertex e)) + l (Sum.inr (D.incidenceFace e))) ^ 2) -
      ∑ c : D.Crossing, (l (Sum.inl (u c)) - l (Sum.inl (v c))) ^ 2 := by
  rw [nahmA_eq]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : s(u c, v c) =
      s(D.dartCircle (fun _ => false) (c, 0), D.dartCircle (fun _ => false) (c, 2)) := h c
  rcases Sym2.eq_iff.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  ring

/-- Values of the forms on the left-handed trefoil: all vertices `1`; one vertex `1`; one face
`1`; and the linear form is `2` on a vertex and `1` on a face, after doubling. -/
theorem trefoilLeft_values (v : trefoilLeft.Circle fun _ => false) (p : trefoilLeft.TaitFace) :
    trefoilLeft.nahmA (Sum.elim (fun _ => 1) 0) = 6 ∧
      trefoilLeft.nahmA (Sum.elim (fun w => if w = v then 1 else 0) 0) = 0 ∧
      trefoilLeft.nahmA (Sum.elim 0 fun r => if r = p then 1 else 0) = 3 ∧
      trefoilLeft.nahmA (Sum.elim (fun w => if w = v then 1 else 0)
        fun r => if r = p then 1 else 0) = 5 ∧
      trefoilLeft.nahmTwiceB (Sum.elim (fun w => if w = v then 1 else 0) 0) = 2 ∧
      trefoilLeft.nahmTwiceB (Sum.elim 0 fun r => if r = p then 1 else 0) = 1 := by
  revert v p
  decide +kernel

/-- The forms are quadratic and linear: with all vertices `2` and all faces `-1` on the
left-handed trefoil the values are `6` and `10`, and with one vertex `-2` they are `0` and `-4`. -/
theorem trefoilLeft_scaled_values (v : trefoilLeft.Circle fun _ => false) :
    trefoilLeft.nahmA (Sum.elim (fun _ => 2) fun _ => -1) = 6 ∧
      trefoilLeft.nahmTwiceB (Sum.elim (fun _ => 2) fun _ => -1) = 10 ∧
      trefoilLeft.nahmA (Sum.elim (fun _ => 2) fun _ => 0) = 24 ∧
      trefoilLeft.nahmA (Sum.elim (fun w => if w = v then -2 else 0) fun _ => 0) = 0 ∧
      trefoilLeft.nahmTwiceB (Sum.elim (fun w => if w = v then -2 else 0) fun _ => 0) = -4 := by
  revert v
  decide +kernel

/-- The exponent of the labelling of one vertex by `1` is `1`, and so is that of one face of the
Hopf link. -/
theorem hopf_exponent (v : hopf.Circle fun _ => false) (p : hopf.TaitFace) :
    hopf.nahmExponent (Sum.elim (fun w => if w = v then 1 else 0) 0) = 1 ∧
      hopf.nahmExponent (Sum.elim 0 fun r => if r = p then 1 else 0) = 1 := by
  revert v p
  decide +kernel

/-- On a face of odd degree both halves of the exponent are fractions: for the label `1` on one
face of the left-handed trefoil it is `3 / 2 + 1 / 2 = 2`. -/
theorem trefoilLeft_exponent (p : trefoilLeft.TaitFace) :
    trefoilLeft.nahmExponent (Sum.elim 0 fun r => if r = p then 1 else 0) = 2 := by
  revert p
  decide +kernel

/-- The labelling `0` lies in the lattice. -/
theorem zero_mem_nahmLattice (D : PD) (p₀ : D.TaitFace) : 0 ∈ D.nahmLattice p₀ :=
  ⟨rfl, fun _ _ _ => le_rfl⟩

/-- A labelling that is not `0` on the chosen face, or that gives an incident pair a negative
sum, lies outside the lattice; opposite labels of an incident pair are allowed. -/
theorem nahmLattice_trefoilLeft (v : trefoilLeft.Circle fun _ => false)
    (p₀ p : trefoilLeft.TaitFace) (hp : p ≠ p₀) :
    Sum.elim (fun _ => (0 : ℤ)) (fun r => if r = p₀ then 1 else 0) ∉ trefoilLeft.nahmLattice p₀ ∧
      Sum.elim (fun w => if w = v then -1 else 0) 0 ∉ trefoilLeft.nahmLattice p₀ ∧
      Sum.elim (fun _ => 1) (fun r => if r = p then -1 else 0) ∈ trefoilLeft.nahmLattice p₀ := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have := h.1
    simp at this
  · have := h.2 v p₀ (by rw [trefoilLeft_data.2.2]; exact one_pos)
    simp at this
  · simp [Ne.symm hp]
  · intro w r _
    simp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> omega

/-- The lattice is the set of the integral points of a cone: it is closed under sums and
under non-negative multiples. -/
theorem nahmLattice_cone (D : PD) (p₀ : D.TaitFace)
    {l l' : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ}
    (hl : l ∈ D.nahmLattice p₀) (hl' : l' ∈ D.nahmLattice p₀) (n : ℕ) :
    l + l' ∈ D.nahmLattice p₀ ∧ (n : ℤ) • l ∈ D.nahmLattice p₀ := by
  refine ⟨⟨by simp [hl.1, hl'.1], fun v p h => ?_⟩, ⟨by simp [hl.1], fun v p h => ?_⟩⟩
  · have := hl.2 v p h
    have := hl'.2 v p h
    simp only [Pi.add_apply]
    omega
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_nonneg (Nat.cast_nonneg n) (hl.2 v p h)

/-! ### The Tait graph of any alternating diagram -/

/-- In an alternating diagram without free components the faces are as many as the circles of the
all-`B` state, and when it is connected vertices and faces are `c + 2`. -/
theorem card_taitFace_of_isAlternating (D : PD) (h : D.IsAlternating) (hl : D.loops = 0) :
    Fintype.card D.TaitFace = D.numCircles (fun _ => true) ∧ (D.numPieces = 1 →
      Fintype.card (D.Circle fun _ => false) + Fintype.card D.TaitFace = D.numCrossings + 2) := by
  have hn : Nat.card D.TaitFace = StateCircles.numCircles D.edge (D.smooth fun _ => true) := by
    let r := StateCircles.circleSetoid D.edge (D.smooth fun _ => true)
    have hcirc : ∀ a b : D.TaitIncidence, D.taitFaceSetoid a b → r a.1 b.1 := fun a b hab => by
      refine (StateCircles.circle_of_sameCycle (k := false) h (fun x => ?_) (fun x hx => ?_) a.2
        hab).2
      · by_cases hx : D.isOver x = true
        · rw [D.smooth_isOver x hx, isOver_rot_eq_not]
        · have := isOver_rot_eq_not D (x.1, x.2 - 1)
          simp only [rot, sub_add_cancel] at this
          rw [D.smooth_not_isOver x (by simpa using hx), this, Bool.not_not]
      · rw [smooth_isOver D _ (by rw [h, hx]; rfl), nextCorner_apply]
    refine Nat.card_eq_of_bijective
      (Quotient.lift (fun a => Quotient.mk r a.1) fun a b hab => Quotient.sound (hcirc a b hab))
      ⟨fun p q hpq => ?_, fun q => ?_⟩
    · induction p using Quotient.inductionOn with
      | _ a => induction q using Quotient.inductionOn with
        | _ b => exact Quotient.sound (h.sameCycle_of_dartCircle_eq a.2 b.2
            ((D.dartCircle_eq_iff_circleSetoid _ _ _).2 (Quotient.exact hpq)))
    · induction q using Quotient.inductionOn with
      | _ d =>
        cases hd : D.isOver d
        · exact ⟨Quotient.mk _ ⟨d, hd⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨D.edge d, by rw [h, hd]; rfl⟩,
            Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))⟩
  have hF : Fintype.card D.TaitFace = D.numCircles fun _ => true := by
    rw [← Nat.card_eq_fintype_card, hn, D.numCircles_eq, hl, add_zero]
  refine ⟨hF, fun hP => ?_⟩
  rw [D.card_circle, hF, h.numCircles_add_numCircles D.isPlanar, hP, hl]

open Finset in
/-- Any diagram has two incidences for each crossing; those at a vertex are as many as the ends of
the edges at it, and, for an alternating diagram, those at a face as many as its corners. -/
theorem incidenceDegree_general (D : PD) :
    Fintype.card D.TaitIncidence = 2 * D.numCrossings ∧
      (∀ v, D.incidenceDegree (Sum.inl v) =
        ∑ c : D.Crossing, ((if D.dartCircle (fun _ => false) (c, 0) = v then 1 else 0) +
          if D.dartCircle (fun _ => false) (c, 2) = v then 1 else 0)) ∧
      (D.IsAlternating → ∀ e : D.TaitIncidence,
        D.incidenceDegree (Sum.inr (D.incidenceFace e)) =
          (Finset.univ.filter fun d => D.nextCorner.SameCycle e.1 d).card) := by
  refine ⟨?_, fun v => ?_, fun h e => ?_⟩
  · rw [← Fintype.card_congr D.underEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  · show (univ.filter fun e => D.incidenceVertex e = v).card = _
    rw [card_filter, ← Equiv.sum_comp D.underEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_two]
    rcases Sym2.eq_iff.1 (D.sym2_dartCircle_opp (fun _ => false) c
      (if D.oddOver c then 0 else 1)) with ⟨h0, h2⟩ | ⟨h0, h2⟩
    all_goals
      simp only [incidenceVertex, underEquiv, Equiv.coe_fn_mk, Fin.isValue, if_true,
        one_ne_zero, if_false, add_zero]
      rw [h0, h2]
    exact add_comm _ _
  · show (univ.filter fun a => D.incidenceFace a = D.incidenceFace e).card = _
    refine card_bij (fun a _ => a.1) (fun a ha => ?_) (fun a _ b _ hab => Subtype.ext hab)
      fun d hd => ?_
    · have : D.nextCorner.SameCycle a.1 e.1 := Quotient.exact (mem_filter.1 ha).2
      simpa using this.symm
    · have hd' : D.nextCorner.SameCycle e.1 d := (mem_filter.1 hd).2
      exact ⟨⟨d, (h.isOver_eq_of_sameCycle hd').trans e.2⟩,
        mem_filter.2 ⟨mem_univ _,
          Quotient.sound (s := D.taitFaceSetoid) (a := ⟨d, _⟩) (b := e) hd'.symm⟩, rfl⟩

/-- The left-handed trefoil is a diagram as in the two preceding tests. -/
theorem trefoilLeft_isAlternating :
    trefoilLeft.IsAlternating ∧ trefoilLeft.loops = 0 ∧ trefoilLeft.numPieces = 1 := by
  decide +kernel

/-- The lattices of two chosen faces correspond by a shift `t` on the vertices and `-t` on the
faces, which keeps the quadratic form and adds `4 t` to twice the linear form of a connected
alternating diagram. -/
theorem nahmLattice_shift (D : PD) (h : D.IsAlternating) (hP : D.numPieces = 1)
    (hl : D.loops = 0) (p₀ p₁ : D.TaitFace) :
    Set.BijOn (fun l => l + Sum.elim (fun _ => l (Sum.inr p₁)) (fun _ => -l (Sum.inr p₁)))
      (D.nahmLattice p₀) (D.nahmLattice p₁) ∧
    ∀ l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ, ∀ t : ℤ,
      D.nahmA (l + Sum.elim (fun _ => t) fun _ => -t) = D.nahmA l ∧
        D.nahmTwiceB (l + Sum.elim (fun _ => t) fun _ => -t) = D.nahmTwiceB l + 4 * t := by
  have hmem : ∀ {q₀ q₁ : D.TaitFace}, ∀ l ∈ D.nahmLattice q₀,
      l + Sum.elim (fun _ => l (Sum.inr q₁)) (fun _ => -l (Sum.inr q₁)) ∈ D.nahmLattice q₁ := by
    intro q₀ q₁ l hlm
    refine ⟨by simp, fun v p hm => ?_⟩
    have := hlm.2 v p hm
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr]
    omega
  refine ⟨Set.InvOn.bijOn
    (f' := fun l => l + Sum.elim (fun _ => l (Sum.inr p₀)) (fun _ => -l (Sum.inr p₀)))
    ⟨fun l hlm => ?_, fun l hlm => ?_⟩ hmem hmem, fun l t => ⟨?_, ?_⟩⟩
  · funext u
    rcases u with v | p <;> simp [hlm.1]
  · funext u
    rcases u with v | p <;> simp [hlm.1]
  · rw [nahmA_eq, nahmA_eq]
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, add_sub_add_right_eq_sub]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  · have hdeg : ∑ p, D.incidenceDegree (Sum.inr p) = 2 * D.numCrossings := by
      rw [← (incidenceDegree_general D).1, ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := D.incidenceFace) (t := Finset.univ)
          (fun e _ => Finset.mem_univ _)]
      rfl
    have hc := (card_taitFace_of_isAlternating D h hl).2 hP
    zify at hdeg hc
    unfold nahmTwiceB
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, mul_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    simp only [Finset.sum_sub_distrib, hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination 2 * t * hc

/-! ### The products -/

/-- Beyond the degree `d` the partial products have the same coefficient of `q ^ d` as the
infinite product. -/
theorem coeff_qPochhammerInfty (d m : ℕ) (h : d ≤ m) :
    PowerSeries.coeff d (PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ)) =
      PowerSeries.coeff d (qPochhammerSelf (PowerSeries.X : PowerSeries ℤ) m) := by
  rw [PowerSeries.coeff_qPochhammerInfty_X]
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih]
    unfold qPochhammerSelf
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), mul_sub, mul_one, map_sub,
      PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero]

/-- The infinite product starts `1 - q - q ^ 2 + q ^ 5`. -/
theorem qPochhammerInfty_values :
    (List.range 6).map (fun d => PowerSeries.coeff d (PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ))) =
      [1, -1, -1, 0, 0, 1] := by
  have e : qPochhammerSelf (PowerSeries.X : PowerSeries ℤ) 5 =
      1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6 +
        PowerSeries.X ^ 7 - PowerSeries.X ^ 8 - PowerSeries.X ^ 9 - PowerSeries.X ^ 10 +
        PowerSeries.X ^ 13 + PowerSeries.X ^ 14 - PowerSeries.X ^ 15 := by
    rw [qPochhammerSelf, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    ring
  rw [List.map_congr_left fun d hd => by
    rw [coeff_qPochhammerInfty d 5 (by rw [List.mem_range] at hd; omega), e]]
  simp [List.range_succ, PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]

/-- The infinite product is Mathlib's pentagonal series, by Euler's pentagonal number theorem. -/
theorem qPochhammerInfty_eq_pentagonalSeries :
    (PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ)) = PowerSeries.pentagonalSeries ℤ := by
  ext d
  obtain ⟨s, hs⟩ :=
    Filter.eventually_atTop.1 (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d)
  have hsub : s ⊆ Finset.range (max d (s.sup id + 1)) := fun x hx => by
    have h : x ≤ s.sup id := Finset.le_sup (f := id) hx
    rw [Finset.mem_range]
    omega
  rw [← hs _ hsub, coeff_qPochhammerInfty d _ (le_max_left _ (s.sup id + 1)), qPochhammerSelf]
  congr 1
  generalize max d (s.sup id + 1) = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), Finset.prod_range_succ, ih]

/-- The functional equation `(x; q)_∞ = (1 - x) (x q; q)_∞`, which with the constant term
`1 - x₀` fixes the product, and the values at `x = 0` and `x = 1`. -/
theorem qPochhammerInfty_recursion {R : Type*} [CommRing R] (x : PowerSeries R) :
    PowerSeries.qPochhammerInfty x =
        (1 - x) * PowerSeries.qPochhammerInfty (x * PowerSeries.X) ∧
      PowerSeries.constantCoeff (PowerSeries.qPochhammerInfty x) =
        1 - PowerSeries.constantCoeff x ∧
      PowerSeries.qPochhammerInfty (0 : PowerSeries R) = 1 ∧
      PowerSeries.qPochhammerInfty (1 : PowerSeries R) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext d
    have stab : ∀ (y : PowerSeries R) (j m : ℕ), j < m →
        PowerSeries.coeff j (∏ i ∈ Finset.range m, (1 - y * PowerSeries.X ^ i)) =
          PowerSeries.coeff j (∏ i ∈ Finset.range (j + 1), (1 - y * PowerSeries.X ^ i)) := by
      intro y j m hm
      induction m, Nat.succ_le_of_lt hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub, ← mul_assoc,
          PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero, ih (by omega)]
    rw [PowerSeries.qPochhammerInfty, PowerSeries.coeff_mk, ← stab x d (d + 2) (by omega),
      Finset.prod_range_succ', mul_comm (Finset.prod _ _), PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a.2 < d + 1 := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 ha
      omega
    rw [PowerSeries.qPochhammerInfty, PowerSeries.coeff_mk, ← stab (x * PowerSeries.X) _ _ ha']
    simp only [pow_succ', mul_assoc]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.qPochhammerInfty,
      PowerSeries.coeff_mk]
    simp
  · ext d
    simp [PowerSeries.qPochhammerInfty]
  · ext d
    simp [PowerSeries.qPochhammerInfty, Finset.prod_range_succ']

/-- For every power series `x`, the coefficient of `q ^ d` of `(x; q)_∞` is that of each partial
product `∏_{i < m} (1 - x q ^ i)` with `d < m`. -/
theorem qPochhammerInfty_partialProducts {R : Type*} [CommRing R] (x : PowerSeries R) {d m : ℕ}
    (h : d < m) :
    PowerSeries.coeff d (PowerSeries.qPochhammerInfty x) =
      PowerSeries.coeff d (∏ i ∈ Finset.range m, (1 - x * PowerSeries.X ^ i)) :=
  PowerSeries.coeff_qPochhammerInfty_eq_coeff_prod x h

/-- Euler's first identity, equation (773) of the source, for every power series `x`:
`(x; q)_∞ = ∑_j (-1) ^ j q ^ (j.choose 2) x ^ j / (q; q)_j`, read modulo `q ^ N`. -/
theorem qPochhammerInfty_euler {R : Type*} [CommRing R] (x : PowerSeries R) {d N : ℕ}
    (h : d < N) :
    PowerSeries.coeff d (PowerSeries.qPochhammerInfty x) =
      PowerSeries.coeff d (∑ j ∈ Finset.range (N + 1),
        (-1) ^ j * PowerSeries.X ^ j.choose 2 * x ^ j *
          PowerSeries.invOfUnit (qPochhammerSelf (PowerSeries.X : PowerSeries R) j) 1) :=
  PowerSeries.coeff_qPochhammerInfty_eq_coeff_sum x h

/-- Euler's second identity, equation (773) of the source, for `x` without constant term:
`1 / (x; q)_∞ = ∑_j x ^ j / (q; q)_j`, read modulo `q ^ N` as a product equal to `1`. -/
theorem qPochhammerInfty_euler_inverse {R : Type*} [CommRing R] {x : PowerSeries R}
    (hx : PowerSeries.constantCoeff x = 0) {d N : ℕ} (h : d < N) :
    PowerSeries.coeff d (PowerSeries.qPochhammerInfty x * ∑ j ∈ Finset.range (N + 1),
        x ^ j * PowerSeries.invOfUnit (qPochhammerSelf (PowerSeries.X : PowerSeries R) j) 1) =
      if d = 0 then 1 else 0 :=
  PowerSeries.coeff_qPochhammerInfty_mul_sum hx h

/-- The factor of a labelling in the Nahm sum is the inverse of the product of the symbols
`(q; q)_{λ(v) + λ(p)}` over the incidences. -/
theorem nahmDenominatorInv_mul (D : PD) (l : (D.Circle fun _ => false) ⊕ D.TaitFace → ℤ) :
    D.nahmDenominatorInv l * ∏ v, ∏ p, qPochhammerSelf (PowerSeries.X : PowerSeries ℤ)
      (l (Sum.inl v) + l (Sum.inr p)).toNat ^ D.incidenceMult v p = 1 := by
  unfold nahmDenominatorInv
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [← mul_pow, PowerSeries.invOfUnit_mul, one_pow]
  simp only [qPochhammerSelf, map_prod, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    Units.val_one]
  exact Finset.prod_eq_one fun x hx => by
    rw [zero_pow (by have := (Finset.mem_Icc.1 hx).1; omega), sub_zero]

/-- The constant term of the factor of a labelling is `1`. -/
theorem coeff_zero_nahmDenominatorInv (D : PD)
    (l : (D.Circle fun _ => false) ⊕ D.TaitFace → ℤ) :
    PowerSeries.coeff 0 (D.nahmDenominatorInv l) = 1 := by
  simp [nahmDenominatorInv, map_prod, map_pow]

/-- The circle of the all-`A` state of the figure-eight diagram through a dart. -/
abbrev fig8Circle (c : Fin 4) (i : ZMod 4) : figureEight.Circle fun _ => false :=
  figureEight.dartCircle _ (c, i)

/-- The face of the figure-eight diagram at an under dart. -/
abbrev fig8Face (c : Fin 4) (i : ZMod 4) (h : figureEight.isOver (c, i) = false := by decide) :
    figureEight.TaitFace :=
  figureEight.incidenceFace ⟨(c, i), h⟩

/-- The circles `a`, `b`, `c` and faces `p`, `d`, `e` of the figure-eight diagram, with their
degrees, incidences and edges. -/
theorem figureEight_data :
    (Finset.univ : Finset (figureEight.Circle fun _ => false)) =
        {fig8Circle 0 2, fig8Circle 0 0, fig8Circle 1 0} ∧
      (Finset.univ : Finset figureEight.TaitFace) = {fig8Face 0 0, fig8Face 0 2, fig8Face 2 2} ∧
      (fig8Circle 0 2 ≠ fig8Circle 0 0 ∧ fig8Circle 0 2 ≠ fig8Circle 1 0 ∧
        fig8Circle 0 0 ≠ fig8Circle 1 0) ∧
      (fig8Face 0 0 ≠ fig8Face 0 2 ∧ fig8Face 0 0 ≠ fig8Face 2 2 ∧
        fig8Face 0 2 ≠ fig8Face 2 2) ∧
      ([Sum.inl (fig8Circle 0 2), Sum.inl (fig8Circle 0 0), Sum.inl (fig8Circle 1 0),
        Sum.inr (fig8Face 0 2), Sum.inr (fig8Face 2 2)].map figureEight.incidenceDegree =
          [2, 3, 3, 3, 2] ∧ figureEight.incidenceDegree (Sum.inr (fig8Face 0 0)) = 3) ∧
      ([fig8Circle 0 2, fig8Circle 0 0, fig8Circle 1 0].map fun v =>
        [fig8Face 0 0, fig8Face 0 2, fig8Face 2 2].map (figureEight.incidenceMult v)) =
          [[1, 1, 0], [1, 1, 1], [1, 1, 1]] ∧
      (fig8Circle 1 2 = fig8Circle 0 2 ∧ fig8Circle 2 0 = fig8Circle 1 0 ∧
        fig8Circle 2 2 = fig8Circle 0 0 ∧ fig8Circle 3 0 = fig8Circle 0 0 ∧
        fig8Circle 3 2 = fig8Circle 1 0) := by
  decide +kernel

/-- Only incident pairs bound the labels: a circle and a face of the figure-eight diagram that
share no edge may have a negative sum. -/
theorem nahmLattice_figureEight :
    Sum.elim (fun v => if v = fig8Circle 0 2 then (0 : ℤ) else 1)
        (fun r => if r = fig8Face 2 2 then -1 else 0) ∈ figureEight.nahmLattice (fig8Face 0 0) ∧
      Sum.elim (fun _ => (0 : ℤ)) (fun r => if r = fig8Face 2 2 then -1 else 0) ∉
        figureEight.nahmLattice (fig8Face 0 0) := by
  obtain ⟨-, -, -, ⟨-, hpe, -⟩, -, hm, -⟩ := figureEight_data
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
  obtain ⟨⟨-, -, mae⟩, ⟨-, -, mbe⟩, -⟩ := hm
  refine ⟨⟨by simp [hpe], fun v p h => ?_⟩, fun h => ?_⟩
  · simp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs with hv hp
    · rw [hv, hp, mae] at h; exact absurd h (lt_irrefl 0)
    all_goals norm_num
  · have := h.2 (fig8Circle 0 0) (fig8Face 2 2) (by rw [mbe]; exact one_pos)
    simp at this

/-- The example of the source: on the figure-eight diagram, with `a`, `b`, `c` on the vertices,
`d`, `e` on two faces and `0` on the chosen one, the doubled forms are
`2ab + 2ac + 4bc + 2(ad + bd + cd + be + ce) + 3d² + 2e²` and `2(a + b + c) + d`. -/
theorem figureEight_forms (l : (figureEight.Circle fun _ => false) ⊕ figureEight.TaitFace → ℤ)
    (a b c d e : ℤ) (ha : l (Sum.inl (fig8Circle 0 2)) = a) (hb : l (Sum.inl (fig8Circle 0 0)) = b)
    (hc : l (Sum.inl (fig8Circle 1 0)) = c) (h0 : l (Sum.inr (fig8Face 0 0)) = 0)
    (hd : l (Sum.inr (fig8Face 0 2)) = d) (he : l (Sum.inr (fig8Face 2 2)) = e) :
    figureEight.nahmA l = 2 * a * b + 2 * a * c + 4 * b * c +
        2 * (a * d + b * d + c * d + b * e + c * e) + 3 * d ^ 2 + 2 * e ^ 2 ∧
      figureEight.nahmTwiceB l = 2 * (a + b + c) + d := by
  obtain ⟨hV, hP, ⟨hab, hac, hbc⟩, ⟨hpd, hpe, hde⟩, ⟨hdeg, hdp⟩, hm,
    ⟨e1, e2, e3, e4, e5⟩⟩ := figureEight_data
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdeg hm
  obtain ⟨da, db, dc, dd, de⟩ := hdeg
  obtain ⟨⟨map, mad, mae⟩, ⟨mbp, mbd, mbe⟩, mcp, mcd, mce⟩ := hm
  have hS : ∀ f : (figureEight.Circle fun _ => false) → ℤ,
      ∑ v, f v = f (fig8Circle 0 2) + f (fig8Circle 0 0) + f (fig8Circle 1 0) := fun f => by
    rw [hV, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  have hF : ∀ f : figureEight.TaitFace → ℤ,
      ∑ p, f p = f (fig8Face 0 0) + f (fig8Face 0 2) + f (fig8Face 2 2) := fun f => by
    rw [hP, Finset.sum_insert (by simp [hpd, hpe]), Finset.sum_pair hde, add_assoc]
  have hX : ∀ f : figureEight.Crossing → ℤ, ∑ x, f x = f (0 : Fin 4) + f (1 : Fin 4) +
      f (2 : Fin 4) + f (3 : Fin 4) := fun f => Fin.sum_univ_four f
  refine ⟨?_, ?_⟩
  · unfold nahmA
    rw [Fintype.sum_sum_type, hS, hS, hF, hF, hF, hF, hX, show figureEight.dartCircle _
      ((1 : Fin 4), 2) = fig8Circle 0 2 from e1, show figureEight.dartCircle _
      ((2 : Fin 4), 0) = fig8Circle 1 0 from e2, show figureEight.dartCircle _
      ((2 : Fin 4), 2) = fig8Circle 0 0 from e3, show figureEight.dartCircle _
      ((3 : Fin 4), 0) = fig8Circle 0 0 from e4, show figureEight.dartCircle _
      ((3 : Fin 4), 2) = fig8Circle 1 0 from e5, da, db, dc, dd, de, hdp, map, mad, mae, mbp, mbd,
      mbe, mcp, mcd, mce, ha, hb, hc, h0, hd, he]
    push_cast
    ring
  · unfold nahmTwiceB
    rw [hS, hF, dd, de, hdp, ha, hb, hc, h0, hd, he]
    push_cast
    ring

/-! ### A vertex with two incidences at one face -/

/-- The arcs of the diagram of the unknot with two curls of one sign: two loops and two arcs
joining the crossings. -/
def doubleCurlEdge (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  if d.2 = 0 then (d.1, 1) else if d.2 = 1 then (d.1, 0)
  else if d.2 = 2 then (1 - d.1, 3) else (1 - d.1, 2)

/-- Following an arc twice gives the dart back. -/
theorem doubleCurlEdge_edge : ∀ d, doubleCurlEdge (doubleCurlEdge d) = d := by decide

/-- An arc has two different ends. -/
theorem doubleCurlEdge_ne : ∀ d, doubleCurlEdge d ≠ d := by decide

instance instPlanarDoubleCurlEdge : Fact (IsPlanarPairing doubleCurlEdge) := ⟨by decide +kernel⟩

/-- The diagram of the unknot with two negative curls. -/
def doubleCurl : PD :=
  ⟨2, doubleCurlEdge, doubleCurlEdge_edge, doubleCurlEdge_ne, PD.overOfOdd (fun _ => false),
    PD.overOfOdd_rot _, 0⟩

/-- The two curls have one circle, incident twice with the face between them and once with each
of the two others: four incidences on three faces. -/
theorem doubleCurl_data :
    Fintype.card (doubleCurl.Circle fun _ => false) = 1 ∧ Fintype.card doubleCurl.TaitFace = 3 ∧
      (∃ v p, doubleCurl.incidenceMult v p = 2) ∧
      ∑ v, ∑ p, doubleCurl.incidenceMult v p = 4 := by
  decide +kernel

/-- A factor is counted once for each incidence: with the label `1` on the circle of the two
curls and `0` on the faces, the factor begins `1 + 4 q`, as `(1 - q) ^ (-4)` does. -/
theorem coeff_one_nahmDenominatorInv_doubleCurl :
    PowerSeries.coeff 1 (doubleCurl.nahmDenominatorInv (Sum.elim (fun _ => 1) 0)) = 4 := by
  have h : PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ)) 1 * (1 - PowerSeries.X) =
      1 :=
    PowerSeries.invOfUnit_mul _ _ (by simp)
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    inv_one, Units.val_one, PowerSeries.coeff_one, if_neg one_ne_zero] at h1
  unfold nahmDenominatorInv
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, Int.toNat_one, qPochhammerSelf,
    Finset.Icc_self, Finset.prod_singleton, pow_one, Finset.prod_pow_eq_pow_sum]
  rw [PowerSeries.coeff_one_pow, doubleCurl_data.2.2.2]
  simp
  omega

/-! ### The sums -/

/-- The coefficient as a sum over a finite set that holds every labelling of exponent at most
`d`. -/
theorem nahmSumCoeff_eq_sum (D : PD) (p₀ : D.TaitFace) (d : ℤ)
    (F : Finset ((D.Circle fun _ => false) ⊕ D.TaitFace → ℤ)) (hF : ∀ l ∈ F, l ∈ D.nahmLattice p₀)
    (h : ∀ l ∈ D.nahmLattice p₀, D.nahmExponent l ≤ d → l ∈ F) :
    D.nahmSumCoeff p₀ d = ∑ l ∈ F,
      if D.nahmExponent l ≤ d then
        (((-1 : ℤˣ) ^ D.nahmTwiceB l : ℤˣ) : ℤ) *
          PowerSeries.coeff (d - D.nahmExponent l).toNat
            ((PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ)) ^ D.numCrossings * D.nahmDenominatorInv l)
      else 0 := by
  classical
  unfold nahmSumCoeff
  rw [finsum_eq_sum_of_support_subset _ (s := F) ?_]
  · exact Finset.sum_congr rfl fun l hl => by rw [finsum_eq_if, if_pos (hF l hl)]
  · intro l hl
    rw [Function.mem_support, finsum_eq_if] at hl
    by_contra hlF
    apply hl
    split_ifs with h1 h2
    · exact absurd (h l h1 h2) hlF
    · rfl
    · rfl

/-- The labelling of the kink with a negative crossing by `a` on its circle and `x` on the face
`p`. -/
def kinkLabel (p : kinkNeg.TaitFace) (a x : ℤ) :
    (kinkNeg.Circle fun _ => false) ⊕ kinkNeg.TaitFace → ℤ :=
  Sum.elim (fun _ => a) fun r => if r = p then x else 0

/-- The kink with a negative crossing has one circle, and two faces, each incident once with
it. -/
theorem kinkNeg_data : ∀ (p₀ : kinkNeg.TaitFace) (v : kinkNeg.Circle fun _ => false),
    ∃ p, p ≠ p₀ ∧ (Finset.univ : Finset kinkNeg.TaitFace) = {p₀, p} ∧
      (Finset.univ : Finset (kinkNeg.Circle fun _ => false)) = {v} ∧
      (∀ r, kinkNeg.incidenceDegree (Sum.inr r) = 1) ∧
      kinkNeg.incidenceDegree (Sum.inl v) = 2 ∧ (∀ r, kinkNeg.incidenceMult v r = 1) ∧
      ∀ c, kinkNeg.dartCircle (fun _ => false) (c, 0) = v ∧
        kinkNeg.dartCircle (fun _ => false) (c, 2) = v := by
  decide +kernel

/-- The constant term of the contribution of a labelling, before the sign, is `1`. -/
theorem coeff_zero_term (D : PD) (l : (D.Circle fun _ => false) ⊕ D.TaitFace → ℤ) :
    PowerSeries.coeff 0
      ((PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ)) ^ D.numCrossings * D.nahmDenominatorInv l) = 1 := by
  have h : PowerSeries.constantCoeff (PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_qPochhammerInfty_X]
    simp [qPochhammerSelf]
  simp [h, nahmDenominatorInv, map_prod, map_pow]

/-- For the unknot with a negative curl the two labellings of exponent `0` have opposite signs,
so the sum has no term in degree `0`. -/
theorem nahmSumCoeff_kinkNeg_zero (p₀ : kinkNeg.TaitFace) :
    kinkNeg.nahmSumCoeff p₀ 0 = 0 := by
  classical
  obtain ⟨v⟩ : Nonempty (kinkNeg.Circle fun _ => false) :=
    ⟨kinkNeg.dartCircle _ ((0 : Fin 1), 0)⟩
  obtain ⟨p, hp, hP, hV, hdp, hdv, hm, hc⟩ := kinkNeg_data p₀ v
  have hv : ∀ w, w = v := fun w => Finset.mem_singleton.1 (hV ▸ Finset.mem_univ w)
  have hr : ∀ r, r = p₀ ∨ r = p := fun r => by
    simpa using (hP ▸ Finset.mem_univ r : r ∈ ({p₀, p} : Finset _))
  have hE : ∀ l, l (Sum.inr p₀) = 0 →
      kinkNeg.nahmA l = 2 * l (Sum.inl v) ^ 2 + l (Sum.inr p) ^ 2 +
        2 * (l (Sum.inl v) * l (Sum.inr p)) ∧
      kinkNeg.nahmTwiceB l = 2 * l (Sum.inl v) - l (Sum.inr p) := by
    intro l h0
    have hsum : ∀ f : kinkNeg.TaitFace → ℤ, ∑ r, f r = f p₀ + f p := fun f => by
      rw [hP, Finset.sum_pair (Ne.symm hp)]
    have hlap : ∑ c : kinkNeg.Crossing,
        (l (Sum.inl (kinkNeg.dartCircle (fun _ => false) (c, 0))) -
          l (Sum.inl (kinkNeg.dartCircle (fun _ => false) (c, 2)))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [(hc c).1, (hc c).2]; ring
    constructor
    · unfold nahmA
      rw [Fintype.sum_sum_type, hlap, hV, Finset.sum_singleton, Finset.sum_singleton, hsum, hsum,
        hdp, hdp, hdv, hm, hm, h0]
      push_cast
      ring
    · unfold nahmTwiceB
      rw [hV, Finset.sum_singleton, hsum, hdp, hdp, h0]
      push_cast
      ring
  have hmem : ∀ a x : ℤ, 0 ≤ a → 0 ≤ a + x → kinkLabel p a x ∈ kinkNeg.nahmLattice p₀ := by
    intro a x ha hax
    refine ⟨by simp [kinkLabel, Ne.symm hp], fun w r _ => ?_⟩
    rcases hr r with rfl | rfl <;> simp [kinkLabel, Ne.symm hp, ha, hax]
  have hval : ∀ x : ℤ, x = 0 ∨ x = 1 → kinkNeg.nahmExponent (kinkLabel p 0 x) = 0 ∧
      kinkNeg.nahmTwiceB (kinkLabel p 0 x) = -x := by
    intro x hx
    obtain ⟨hA, hB⟩ := hE (kinkLabel p 0 x) (by simp [kinkLabel, Ne.symm hp])
    unfold nahmExponent
    rw [hA, hB]
    rcases hx with rfl | rfl <;> simp [kinkLabel]
  rw [nahmSumCoeff_eq_sum _ _ _ {kinkLabel p 0 0, kinkLabel p 0 1} ?_ ?_, Finset.sum_pair ?_]
  · obtain ⟨he0, hb0⟩ := hval 0 (Or.inl rfl)
    obtain ⟨he1, hb1⟩ := hval 1 (Or.inr rfl)
    simp only [he0, he1, hb0, hb1, le_refl, if_true, sub_self, Int.toNat_zero,
      coeff_zero_term, mul_one]
    decide
  · intro h
    have := congrFun h (Sum.inr p)
    simp [kinkLabel] at this
  · intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hmem 0 0 le_rfl le_rfl
    · rw [Finset.mem_singleton.1 hl]
      exact hmem 0 1 le_rfl zero_le_one
  · intro l hl he
    obtain ⟨hA, hB⟩ := hE l hl.1
    have h1 := hl.2 v p₀ (by rw [hm]; exact one_pos)
    have h2 := hl.2 v p (by rw [hm]; exact one_pos)
    rw [hl.1, add_zero] at h1
    unfold nahmExponent at he
    rw [hA, hB] at he
    have h3 : 2 * l (Sum.inl v) ^ 2 + l (Sum.inr p) ^ 2 + 2 * (l (Sum.inl v) * l (Sum.inr p)) +
        (2 * l (Sum.inl v) - l (Sum.inr p)) ≤ 1 := by omega
    have ha : l (Sum.inl v) = 0 := by
      nlinarith [sq_nonneg (l (Sum.inl v) + l (Sum.inr p) - 1), sq_nonneg (l (Sum.inl v))]
    have hx : l (Sum.inr p) = 0 ∨ l (Sum.inr p) = 1 := by
      rw [ha] at h2 h3
      have : l (Sum.inr p) ≤ 1 := by nlinarith
      omega
    have key : ∀ x : ℤ, l (Sum.inr p) = x → l = kinkLabel p 0 x := by
      intro x hx
      funext u
      rcases u with w | r
      · rw [hv w, ha]; rfl
      · rcases hr r with rfl | rfl
        · simp [kinkLabel, Ne.symm hp, hl.1]
        · simp [kinkLabel, hx]
    rcases hx with hx | hx <;> simp [key _ hx]

/-- The labelling of the Hopf link by `a`, `b` on its circles and `x` on the face `p`. -/
def hopfLabel (v : hopf.Circle fun _ => false) (p : hopf.TaitFace) (a b x : ℤ) :
    (hopf.Circle fun _ => false) ⊕ hopf.TaitFace → ℤ :=
  Sum.elim (fun u => if u = v then a else b) fun r => if r = p then x else 0

/-- The Tait graph of the Hopf link has two vertices joined by two edges and two faces. -/
theorem hopf_data : ∀ p₀ : hopf.TaitFace, ∃ v w p, v ≠ w ∧ p ≠ p₀ ∧
    (Finset.univ : Finset hopf.TaitFace) = {p₀, p} ∧
    (Finset.univ : Finset (hopf.Circle fun _ => false)) = {v, w} ∧
    (∀ u, hopf.incidenceDegree u = 2) ∧ (∀ u r, hopf.incidenceMult u r = 1) ∧
    ∀ c, s(hopf.dartCircle (fun _ => false) (c, 0), hopf.dartCircle (fun _ => false) (c, 2)) =
      s(v, w) := by
  decide +kernel

/-- For the Hopf link the values begin `1 + q` and vanish in negative degrees, as for its tail
`1 / (1 - q)`; without the two factors `(q; q)_∞` the sum would begin `1 + 3 q`. -/
theorem nahmSumCoeff_hopf (p₀ : hopf.TaitFace) :
    (∀ d : ℤ, d < 0 → hopf.nahmSumCoeff p₀ d = 0) ∧ hopf.nahmSumCoeff p₀ 0 = 1 ∧
      hopf.nahmSumCoeff p₀ 1 = 1 := by
  classical
  obtain ⟨v, w, p, hvw, hp, hP, hV, hd, hm, hc⟩ := hopf_data p₀
  have hv : ∀ u, u = v ∨ u = w := fun u => by
    simpa using (hV ▸ Finset.mem_univ u : u ∈ ({v, w} : Finset _))
  have hr : ∀ r, r = p₀ ∨ r = p := fun r => by
    simpa using (hP ▸ Finset.mem_univ r : r ∈ ({p₀, p} : Finset _))
  have hE : ∀ l, l (Sum.inr p₀) = 0 → hopf.nahmExponent l =
      l (Sum.inr p) ^ 2 + (l (Sum.inl v) + l (Sum.inl w)) * l (Sum.inr p) +
        2 * (l (Sum.inl v) * l (Sum.inl w)) + l (Sum.inl v) + l (Sum.inl w) ∧
      hopf.nahmTwiceB l = 2 * (l (Sum.inl v) + l (Sum.inl w)) := by
    intro l h0
    have hF : ∀ f : hopf.TaitFace → ℤ, ∑ r, f r = f p₀ + f p := fun f => by
      rw [hP, Finset.sum_pair (Ne.symm hp)]
    have hS : ∀ f : (hopf.Circle fun _ => false) → ℤ, ∑ u, f u = f v + f w := fun f => by
      rw [hV, Finset.sum_pair hvw]
    have hlap : ∀ c : hopf.Crossing,
        (l (Sum.inl (hopf.dartCircle (fun _ => false) (c, 0))) -
          l (Sum.inl (hopf.dartCircle (fun _ => false) (c, 2)))) ^ 2 =
        (l (Sum.inl v) - l (Sum.inl w)) ^ 2 := by
      intro c
      rcases Sym2.eq_iff.1 (hc c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      ring
    have hB : hopf.nahmTwiceB l = 2 * (l (Sum.inl v) + l (Sum.inl w)) := by
      unfold nahmTwiceB
      rw [hS, hF, hd, hd]
      push_cast
      ring
    refine ⟨?_, hB⟩
    unfold nahmExponent
    rw [hB]
    unfold nahmA
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun c _ => hlap c, Finset.sum_const,
      Finset.card_univ, show Fintype.card hopf.Crossing = 2 from rfl, hS, hS, hF, hF, hF,
      hd, hd, hd, hd, hm, hm, hm, hm, h0]
    push_cast
    exact Int.ediv_eq_of_eq_mul_left two_ne_zero (by ring)
  have hpt : ∀ a b x, hopfLabel v p a b x (Sum.inl v) = a ∧
      hopfLabel v p a b x (Sum.inl w) = b ∧ hopfLabel v p a b x (Sum.inr p) = x ∧
      hopfLabel v p a b x (Sum.inr p₀) = 0 :=
    fun a b x => by simp [hopfLabel, Ne.symm hvw, Ne.symm hp]
  have hmem : ∀ a b x : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ a + x → 0 ≤ b + x →
      hopfLabel v p a b x ∈ hopf.nahmLattice p₀ := by
    intro a b x ha hb hax hbx
    refine ⟨(hpt a b x).2.2.2, fun u r _ => ?_⟩
    rcases hv u with rfl | rfl <;> rcases hr r with rfl | rfl <;>
      simp [hpt a b x, ha, hb, hax, hbx]
  have hclass : ∀ l ∈ hopf.nahmLattice p₀, 0 ≤ hopf.nahmExponent l ∧
      (hopf.nahmExponent l = 0 → l = hopfLabel v p 0 0 0) ∧
      (hopf.nahmExponent l = 1 → l = hopfLabel v p 1 0 0 ∨ l = hopfLabel v p 0 1 0 ∨
        l = hopfLabel v p 0 0 1) := by
    intro l hl
    have key : l = hopfLabel v p (l (Sum.inl v)) (l (Sum.inl w)) (l (Sum.inr p)) := by
      funext u
      rcases u with u | r
      · rcases hv u with rfl | rfl <;> simp [hopfLabel, Ne.symm hvw]
      · rcases hr r with rfl | rfl <;> simp [hopfLabel, Ne.symm hp, hl.1]
    have a0 := hl.2 v p₀ (by rw [hm]; exact one_pos)
    have b0 := hl.2 w p₀ (by rw [hm]; exact one_pos)
    have ax := hl.2 v p (by rw [hm]; exact one_pos)
    have bx := hl.2 w p (by rw [hm]; exact one_pos)
    rw [hl.1, add_zero] at a0 b0
    rw [(hE l hl.1).1]
    generalize l (Sum.inl v) = a at key a0 ax ⊢
    generalize l (Sum.inl w) = b at key b0 bx ⊢
    generalize l (Sum.inr p) = x at key ax bx ⊢
    have hab := mul_nonneg a0 b0
    have h2 := mul_nonneg ax bx
    refine ⟨by nlinarith, fun h => ?_, fun h => ?_⟩
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by nlinarith, by nlinarith⟩
      obtain rfl : x = 0 := by nlinarith
      exact key
    · have ha : a ≤ 1 := by nlinarith
      have hb : b ≤ 1 := by nlinarith
      have hx : x ≤ 1 := by nlinarith
      have hx' : -1 ≤ x := by omega
      rw [key]
      interval_cases a <;> interval_cases b <;> interval_cases x <;> simp_all
  have hval : ∀ a b x, hopf.nahmExponent (hopfLabel v p a b x) =
      x ^ 2 + (a + b) * x + 2 * (a * b) + a + b ∧
      (((-1 : ℤˣ) ^ hopf.nahmTwiceB (hopfLabel v p a b x) : ℤˣ) : ℤ) = 1 := by
    intro a b x
    obtain ⟨h1, h2, h3, h4⟩ := hpt a b x
    obtain ⟨he, hb⟩ := hE _ h4
    refine ⟨by rw [he, h1, h2, h3], ?_⟩
    rw [hb, zpow_mul]
    simp
  refine ⟨fun d hd' => ?_, ?_, ?_⟩
  · rw [nahmSumCoeff_eq_sum _ _ _ ∅ (by simp) fun l hl he => absurd (hclass l hl).1 (by omega),
      Finset.sum_empty]
  · rw [nahmSumCoeff_eq_sum _ _ _ {hopfLabel v p 0 0 0}
      (by simpa using hmem 0 0 0 le_rfl le_rfl le_rfl le_rfl)
      fun l hl he => Finset.mem_singleton.2 ((hclass l hl).2.1 (le_antisymm he (hclass l hl).1)),
      Finset.sum_singleton, (hval 0 0 0).1, (hval 0 0 0).2]
    simp [coeff_zero_term]
  · have hone : hopf.nahmDenominatorInv (hopfLabel v p 0 0 0) = 1 := by
      have h := nahmDenominatorInv_mul hopf (hopfLabel v p 0 0 0)
      simpa [hopfLabel, qPochhammerSelf] using h
    have hne : ∀ a b x a' b' x', (a, b, x) ≠ (a', b', x') →
        hopfLabel v p a b x ≠ hopfLabel v p a' b' x' := by
      intro a b x a' b' x' h e
      apply h
      have e1 := congrFun e (Sum.inl v)
      have e2 := congrFun e (Sum.inl w)
      have e3 := congrFun e (Sum.inr p)
      rw [(hpt a b x).1, (hpt a' b' x').1] at e1
      rw [(hpt a b x).2.1, (hpt a' b' x').2.1] at e2
      rw [(hpt a b x).2.2.1, (hpt a' b' x').2.2.1] at e3
      rw [e1, e2, e3]
    rw [nahmSumCoeff_eq_sum _ _ _ {hopfLabel v p 0 0 0, hopfLabel v p 1 0 0,
      hopfLabel v p 0 1 0, hopfLabel v p 0 0 1} ?_ ?_, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_pair]
    · have h0 : ∀ l, PowerSeries.constantCoeff (hopf.nahmDenominatorInv l) = 1 := fun l => by
        simpa using coeff_zero_nahmDenominatorInv hopf l
      simp [hval, hone, h0, sq, PowerSeries.coeff_mul, PowerSeries.coeff_qPochhammerInfty_X,
        qPochhammerSelf, show hopf.numCrossings = 2 from rfl,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        PowerSeries.coeff_one, PowerSeries.coeff_X]
    · exact hne _ _ _ _ _ _ (by simp)
    · simp [hne 1 0 0 0 1 0 (by simp), hne 1 0 0 0 0 1 (by simp)]
    · simp [hne 0 0 0 1 0 0 (by simp), hne 0 0 0 0 1 0 (by simp), hne 0 0 0 0 0 1 (by simp)]
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> refine hmem _ _ _ ?_ ?_ ?_ ?_ <;> norm_num
    · intro l hl he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (show hopf.nahmExponent l = 0 ∨ hopf.nahmExponent l = 1 by
        have := (hclass l hl).1; omega) with h | h
      · exact Or.inl ((hclass l hl).2.1 h)
      · exact Or.inr ((hclass l hl).2.2 h)

/-- The constant term of the Nahm sum of the Hopf link does not vanish. -/
theorem nahmSumCoeff_hopf_zero_ne (p₀ : hopf.TaitFace) : hopf.nahmSumCoeff p₀ 0 ≠ 0 := by
  rw [(nahmSumCoeff_hopf p₀).2.1]
  exact one_ne_zero

/-! ### Regular sums -/

/-- The number `A(λ) / 2 + B(λ)` is an integer for every labelling of every diagram, as the source
says of `Q + L`. -/
theorem two_dvd_nahmA_add_nahmTwiceB (D : PD)
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) :
    2 ∣ D.nahmA l + D.nahmTwiceB l :=
  FurtherTheory.NahmSum.two_dvd_nahmA_add_nahmTwiceB D l

/-- For a reduced alternating diagram in one piece and any chosen face: the exponent
`A(λ) / 2 + B(λ)` is an integer that is not negative on the lattice, and only finitely many
labellings have an exponent at most a given number. -/
theorem nahmSum_regular (D : PD) (h : D.IsAlternating) (hr : D.IsReduced) (hP : D.numPieces = 1)
    (hl : D.loops = 0) (p₀ : D.TaitFace) :
    (∀ l ∈ D.nahmLattice p₀, (2 : ℤ) ∣ D.nahmA l + D.nahmTwiceB l ∧ 0 ≤ D.nahmExponent l) ∧
      ∀ N : ℤ, {l | l ∈ D.nahmLattice p₀ ∧ D.nahmExponent l ≤ N}.Finite := by
  have hA := (hr.isAdequate_of_isAlternating h).1
  refine ⟨fun l hlat => ?_, FurtherTheory.NahmSum.finite_exponent_le h hA hP hl p₀⟩
  have := FurtherTheory.NahmSum.labelState_le_exponent h hA hP hl p₀ hlat
  exact ⟨this.2.1, this.1⟩

/-- For such a diagram the sum is a power series in `q` with constant term `1`, and it is the same
for every chosen face. -/
theorem nahmSumCoeff_general (D : PD) (h : D.IsAlternating) (hr : D.IsReduced)
    (hP : D.numPieces = 1) (hl : D.loops = 0) (p₀ p₁ : D.TaitFace) :
    D.nahmSumCoeff p₀ 0 = 1 ∧ (∀ d < 0, D.nahmSumCoeff p₀ d = 0) ∧
      D.nahmSumCoeff p₀ = D.nahmSumCoeff p₁ := by
  obtain ⟨Φ, h0, hΦ⟩ :=
    FurtherTheory.NahmSum.exists_series h (hr.isAdequate_of_isAlternating h).1 hP hl
  refine ⟨?_, (hΦ p₀).2, funext fun d => ?_⟩
  · rw [← h0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← (hΦ p₀).1 0, Nat.cast_zero]
  · rcases lt_or_ge d 0 with hd | hd
    · rw [(hΦ p₀).2 d hd, (hΦ p₁).2 d hd]
    · lift d to ℕ using hd
      rw [(hΦ p₀).1, (hΦ p₁).1]

/-! ### Whole sums -/

/-- The sums of the unknot with one curl, of the Hopf link and of the right-handed trefoil, whose
Tait graphs have two vertices: `1 / (1 - q)`. -/
theorem nahmSumCoeff_twoVertices :
    (∀ (p₀ : kink.TaitFace) (d : ℕ), kink.nahmSumCoeff p₀ d = 1) ∧
      (∀ (p₀ : hopf.TaitFace) (d : ℕ), hopf.nahmSumCoeff p₀ d = 1) ∧
      ∀ (p₀ : trefoilRight.TaitFace) (d : ℕ), trefoilRight.nahmSumCoeff p₀ d = 1 := by
  refine ⟨fun p₀ => ?_, fun p₀ => ?_, fun p₀ => ?_⟩ <;>
    exact (FurtherTheory.NahmSum.nahmSumCoeff_of_card_circle_eq_two (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p₀).2

/-- The coefficients of `q ^ d` for `d < 6` of `(q; q)_∞ / (1 - q)`. -/
theorem coeff_qPochhammerInfty_div :
    ∀ d < 6, PowerSeries.coeff d (PowerSeries.mk 1 *
      PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ)) =
        [1, 0, -1, -1, -1, 0].getD d 0 := by
  have hv := qPochhammerInfty_values
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.cons.injEq, and_true] at hv
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hv
  intro d hd
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, Pi.one_apply, one_mul]
  interval_cases d <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceSub, h0, h1, h2, h3, h4, h5] <;> rfl

/-- Every coefficient of the sums of the left-handed trefoil and of the figure-eight diagram is
that of `(q; q)_∞ / (1 - q)`, and there are none in negative degrees. -/
theorem nahmSumCoeff_triangles :
    (∀ p₀ : trefoilLeft.TaitFace, (∀ d : ℤ, d < 0 → trefoilLeft.nahmSumCoeff p₀ d = 0) ∧
      ∀ d : ℕ, trefoilLeft.nahmSumCoeff p₀ d = PowerSeries.coeff d (PowerSeries.mk 1 *
        PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ))) ∧
      ∀ p₀ : figureEight.TaitFace, (∀ d : ℤ, d < 0 → figureEight.nahmSumCoeff p₀ d = 0) ∧
        ∀ d : ℕ, figureEight.nahmSumCoeff p₀ d = PowerSeries.coeff d (PowerSeries.mk 1 *
          PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ)) := by
  refine ⟨fun p₀ => ?_, fun p₀ => ?_⟩
  · exact FurtherTheory.NahmSum.nahmSumCoeff_of_triangle (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ((0 : Fin 3), 0) (by decide)
      (trefoilLeft.incidenceVertex ⟨((0 : Fin 3), 0), by decide⟩)
      (trefoilLeft.incidenceVertex ⟨((1 : Fin 3), 0), by decide⟩)
      (trefoilLeft.incidenceVertex ⟨((0 : Fin 3), 2), by decide⟩)
      (trefoilLeft.incidenceFace ⟨((0 : Fin 3), 0), by decide⟩)
      (trefoilLeft.incidenceFace ⟨((0 : Fin 3), 2), by decide⟩) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) p₀
  · exact FurtherTheory.NahmSum.nahmSumCoeff_of_doubledTriangle (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ((1 : Fin 4), 2) (by decide)
      (figureEight.incidenceVertex ⟨((1 : Fin 4), 2), by decide⟩)
      (figureEight.incidenceVertex ⟨((0 : Fin 4), 0), by decide⟩)
      (figureEight.incidenceVertex ⟨((1 : Fin 4), 0), by decide⟩)
      (figureEight.incidenceFace ⟨((1 : Fin 4), 2), by decide⟩)
      (figureEight.incidenceFace ⟨((0 : Fin 4), 2), by decide⟩)
      (figureEight.incidenceFace ⟨((2 : Fin 4), 2), by decide⟩) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) p₀

/-- The sum of the left-handed trefoil is `(q; q)_∞ / (1 - q)`, which begins
`1 - q ^ 2 - q ^ 3 - q ^ 4`; exchanging the roles of the two colours of regions would
give `1 / (1 - q)`. -/
theorem nahmSumCoeff_trefoilLeft (p₀ : trefoilLeft.TaitFace) :
    (∀ d : ℕ, trefoilLeft.nahmSumCoeff p₀ d = PowerSeries.coeff d (PowerSeries.mk 1 *
        PowerSeries.qPochhammerInfty (PowerSeries.X : PowerSeries ℤ))) ∧
      ∀ d : ℕ, d < 6 → trefoilLeft.nahmSumCoeff p₀ d = [1, 0, -1, -1, -1, 0].getD d 0 := by
  refine ⟨(nahmSumCoeff_triangles.1 p₀).2, fun d hd => ?_⟩
  rw [(nahmSumCoeff_triangles.1 p₀).2]
  exact coeff_qPochhammerInfty_div d hd

/-- The reduced Tait graph of the figure-eight diagram is the triangle of the left-handed trefoil,
and the two sums agree, as Corollary c001 of the source says; the value is that of its example
for the knot `4_1`. -/
theorem nahmSumCoeff_figureEight (p₀ : figureEight.TaitFace) (p₁ : trefoilLeft.TaitFace) (d : ℤ) :
    figureEight.nahmSumCoeff p₀ d = trefoilLeft.nahmSumCoeff p₁ d := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [(nahmSumCoeff_triangles.2 p₀).1 d hd,
      (nahmSumCoeff_triangles.1 p₁).1 d hd]
  · lift d to ℕ using hd
    rw [(nahmSumCoeff_triangles.2 p₀).2,
      (nahmSumCoeff_triangles.1 p₁).2]

/-! ### Connected sums and split diagrams -/

/-- The sum of a connected sum of reduced alternating diagrams, joined at two under darts, is
`1 - q` times the product of the two sums. -/
theorem nahmSumCoeff_connectSum_law (D₁ D₂ : PD) (a : D₁.Dart) (b : D₂.Dart)
    (h₁ : D₁.IsAlternating) (h₂ : D₂.IsAlternating) (hr₁ : D₁.IsReduced) (hr₂ : D₂.IsReduced)
    (hP₁ : D₁.numPieces = 1) (hP₂ : D₂.numPieces = 1) (hl₁ : D₁.loops = 0) (hl₂ : D₂.loops = 0)
    (ha : D₁.isOver a = false) (hb : D₂.isOver b = false) (p₁ : D₁.TaitFace) (p₂ : D₂.TaitFace)
    (p : (D₁.connectSum a D₂ b).TaitFace) (d : ℕ) :
    (D₁.connectSum a D₂ b).nahmSumCoeff p d = PowerSeries.coeff d ((1 - PowerSeries.X) *
      PowerSeries.mk (fun n => D₁.nahmSumCoeff p₁ n) *
        PowerSeries.mk fun n => D₂.nahmSumCoeff p₂ n) :=
  FurtherTheory.NahmSum.nahmSumCoeff_connectSum h₁ h₂ ha hb hl₁ hl₂
    (hr₁.isAdequate_of_isAlternating h₁).1 (hr₂.isAdequate_of_isAlternating h₂).1 hP₁ hP₂
    p₁ p₂ p _ _ (fun n => by rw [PowerSeries.coeff_mk]) (fun n => by rw [PowerSeries.coeff_mk]) d

/-- The sums of two left-handed trefoils begin `1 - q - 2 q ^ 2`, neither the sum nor the product
of the two series, and the square knot has the series of one left-handed trefoil. -/
theorem nahmSumCoeff_trefoil_connectSum
    (p : (trefoilLeft.connectSum ((0 : Fin 3), 0) trefoilLeft ((0 : Fin 3), 0)).TaitFace)
    (p' : (trefoilLeft.connectSum ((0 : Fin 3), 0) trefoilRight ((0 : Fin 3), 1)).TaitFace)
    (p₁ : trefoilLeft.TaitFace) :
    (∀ d : ℕ, d < 3 →
      (trefoilLeft.connectSum ((0 : Fin 3), 0) trefoilLeft ((0 : Fin 3), 0)).nahmSumCoeff p d =
        [1, -1, -2].getD d 0) ∧
      ∀ d : ℕ, (trefoilLeft.connectSum ((0 : Fin 3), 0) trefoilRight
        ((0 : Fin 3), 1)).nahmSumCoeff p' d = trefoilLeft.nahmSumCoeff p₁ d := by
  obtain ⟨p₂⟩ : Nonempty trefoilRight.TaitFace :=
    ⟨trefoilRight.incidenceFace ⟨((0 : Fin 3), 1), by decide⟩⟩
  refine ⟨fun d hd => ?_, fun d => ?_⟩
  · rw [nahmSumCoeff_connectSum_law _ _ _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p₁ p₁]
    have hv := (nahmSumCoeff_trefoilLeft p₁).2
    have h0 := hv 0 (by norm_num)
    have h1 := hv 1 (by norm_num)
    have h2 := hv 2 (by norm_num)
    interval_cases d <;>
      simp_all [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, PowerSeries.coeff_one, PowerSeries.coeff_X]
  · rw [nahmSumCoeff_connectSum_law _ _ _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p₁ p₂]
    simp only [nahmSumCoeff_twoVertices.2.2]
    rw [mul_right_comm, show (fun _ : ℕ => (1 : ℤ)) = 1 from rfl, mul_comm (1 - PowerSeries.X),
      PowerSeries.mk_one_mul_one_sub_eq_one, one_mul, PowerSeries.coeff_mk]

/-- The arcs of two curls side by side. -/
def twoKinksEdge (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  (d.1, if d.2 = 0 then 1 else if d.2 = 1 then 0 else if d.2 = 2 then 3 else 2)

/-- Following an arc twice gives the dart back. -/
theorem twoKinksEdge_edge : ∀ d, twoKinksEdge (twoKinksEdge d) = d := by decide

/-- An arc has two different ends. -/
theorem twoKinksEdge_ne : ∀ d, twoKinksEdge d ≠ d := by decide

instance instPlanarTwoKinksEdge : Fact (IsPlanarPairing twoKinksEdge) := ⟨by decide +kernel⟩

/-- The diagram of the split union of two unknots with one curl each. -/
def twoKinks : PD :=
  ⟨2, twoKinksEdge, twoKinksEdge_edge, twoKinksEdge_ne, PD.overOfOdd (fun _ => true),
    PD.overOfOdd_rot _, 0⟩

/-- For a split diagram the sum is not regular, also when the diagram is adequate and alternating:
with a chosen face in one piece, the label `t` on the circles and `-t` on the face of the other
piece gives the exponent `2 t`, so the product law of the source for unions is not one of Nahm
sums of split diagrams. -/
theorem nahmSum_twoKinks_not_regular (N : ℤ) :
    twoKinks.IsAlternating ∧ twoKinks.IsAAdequate ∧
      {l | l ∈ twoKinks.nahmLattice (twoKinks.incidenceFace ⟨((0 : Fin 2), 0), by decide⟩) ∧
        twoKinks.nahmExponent l ≤ N}.Infinite := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  set v := twoKinks.incidenceVertex ⟨((1 : Fin 2), 0), by decide⟩
  set w := twoKinks.incidenceVertex ⟨((1 : Fin 2), 2), by decide⟩
  set q := twoKinks.incidenceFace ⟨((0 : Fin 2), 0), by decide⟩
  set r := twoKinks.incidenceFace ⟨((1 : Fin 2), 0), by decide⟩
  let f : ℤ → (twoKinks.Circle fun _ => false) ⊕ twoKinks.TaitFace → ℤ := fun t =>
    Sum.elim (fun u => if u = v ∨ u = w then t else 0) fun x => if x = r then -t else 0
  have hlin : ∀ t : ℤ, f t = t • f 1 := fun t => by
    funext u
    rcases u with u | u <;> simp only [f, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
      <;> split_ifs <;> simp
  have hone : twoKinks.nahmA (f 1) = 0 ∧ twoKinks.nahmTwiceB (f 1) = 4 ∧
      f 1 (Sum.inr q) = 0 ∧ ∀ u x, 0 < twoKinks.incidenceMult u x →
        f 1 (Sum.inl u) + f 1 (Sum.inr x) = 0 := by
    decide +kernel
  obtain ⟨hA, hB, hq, hinc⟩ := hone
  have hmem : ∀ t, f t ∈ twoKinks.nahmLattice q := fun t => by
    rw [hlin]
    refine ⟨by simp [hq], fun u x hx => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hinc u x hx, mul_zero, le_refl]
  have hexp : ∀ t, twoKinks.nahmExponent (f t) = 2 * t := fun t => by
    have h1 : twoKinks.nahmA (f t) = t ^ 2 * twoKinks.nahmA (f 1) := by
      rw [hlin]
      simp only [nahmA, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub, mul_add]
      congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by
          first | ring1 | exact Finset.sum_congr rfl fun _ _ => by ring1
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : twoKinks.nahmTwiceB (f t) = t * twoKinks.nahmTwiceB (f 1) := by
      rw [hlin]
      simp only [nahmTwiceB, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [nahmExponent, h1, h2, hA, hB]
    omega
  have hinj : Function.Injective fun n : ℕ => f (-(n : ℤ) - |N|) := fun m n hmn => by
    have := congrFun hmn (Sum.inl v)
    simp [f] at this
    omega
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro l ⟨n, rfl⟩
  refine ⟨hmem _, ?_⟩
  rw [hexp]
  have := neg_abs_le N
  have := abs_nonneg N
  omega

end NahmSumSanity

end PD

end Diagram
