/-
The Nahm sum of an alternating diagram as a sum over labellings of its regions.
-/
import Canon.Lemmas.Checks.NahmForm
import Canon.Lemmas.FurtherTheory.NahmSum.Integrality
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.RingTheory.LaurentSeries

/-!
# The Nahm sum over the regions of a diagram

Garoufalidis and Lê colour the regions of an alternating diagram `A` or `B`: the over strand sweeps
angles of the `A`-regions when it turns counterclockwise and angles of the `B`-regions when it turns
clockwise.  The regions are the vertices of the dual graph, whose edges are the arcs of the diagram,
and the Nahm sum runs over the integer labellings of the regions that vanish at a fixed `A`-region
and are not negative on any arc.  Here the forms and the sum are written down on the regions and
compared with `Diagram.PD.TaitFace`, `Diagram.PD.nahmTwiceB` and `Diagram.PD.nahmSumCoeff`.

## Main definitions and results

* `Checks.JonesStability.taitFaceEquiv`: the faces are the `A`-regions.
* `Checks.JonesStability.nahmTwiceB_eq`: the linear form.
* `Checks.JonesStability.nahmSumCoeff_eq`: the Nahm sum.
-/

open Diagram Finset Matrix Checks.NahmForm
open scoped LaurentSeries

namespace Checks.JonesStability

variable {D : PD}

/-! ### The two colours -/

/-- The `A`-regions: the over strand, turning counterclockwise, sweeps every angle of the region.
The corner of the dart `d` begins at the dart before `d`. -/
def IsARegion (R : Region D) : Prop :=
  ∀ d, region D d = R → D.isOver (D.rotPerm.symm d) = true

/-- The `B`-regions: the over strand, turning clockwise, sweeps every angle of the region. -/
def IsBRegion (R : Region D) : Prop := ∀ d, region D d = R → D.isOver d = true

/-- All corners of a region of an alternating diagram are of one kind. -/
theorem isOver_eq_of_region_eq (h : D.IsAlternating) {d e : D.Dart}
    (he : region D d = region D e) : D.isOver d = D.isOver e :=
  CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner)
    (fun a => by rw [PD.nextCorner_apply, PD.isOver_rot_eq_not, h, Bool.not_not])
    (Quotient.exact he : D.nextCorner.SameCycle d e)

/-- The region at a dart of an alternating diagram is an `A`-region exactly when the dart belongs to
the under strand. -/
theorem isARegion_region (h : D.IsAlternating) (d : D.Dart) :
    IsARegion (region D d) ↔ D.isOver d = false := by
  have hr : ∀ e : D.Dart, D.isOver (D.rotPerm.symm e) = !D.isOver e := fun e => by
    have := PD.isOver_rot_eq_not D (D.rotPerm.symm e)
    rw [show D.rot (D.rotPerm.symm e) = e from D.rotPerm.apply_symm_apply e] at this
    rw [this, Bool.not_not]
  refine ⟨fun H => by simpa [hr] using H d rfl, fun H e he => ?_⟩
  rw [hr, isOver_eq_of_region_eq h he, H]
  rfl

/-- The region at a dart of an alternating diagram is a `B`-region exactly when the dart belongs to
the over strand. -/
theorem isBRegion_region (h : D.IsAlternating) (d : D.Dart) :
    IsBRegion (region D d) ↔ D.isOver d = true :=
  ⟨fun H => H d rfl, fun H _ he => (isOver_eq_of_region_eq h he).trans H⟩

/-- Every region of an alternating diagram has one of the two colours. -/
theorem isBRegion_iff_not_isARegion (h : D.IsAlternating) (R : Region D) :
    IsBRegion R ↔ ¬ IsARegion R := by
  induction R using Quotient.inductionOn with
  | _ d =>
    exact (isBRegion_region h d).trans
      ((not_congr (isARegion_region h d)).trans (Bool.not_eq_false _).to_iff).symm

/-- **The faces of the Tait graph are the `A`-regions.** -/
noncomputable def taitFaceEquiv (h : D.IsAlternating) :
    D.TaitFace ≃ {R : Region D // IsARegion R} :=
  Equiv.ofBijective
    (Quotient.lift (fun i : D.TaitIncidence => ⟨region D i.1, (isARegion_region h i.1).2 i.2⟩)
      fun _ _ hij => Subtype.ext (Quotient.sound hij)) <| by
    refine ⟨fun p q hpq => ?_, fun ⟨R, hR⟩ => ?_⟩
    · induction p, q using Quotient.inductionOn₂ with
      | _ i j => exact Quotient.sound (Quotient.exact (congrArg Subtype.val hpq) :
          D.nextCorner.SameCycle i.1 j.1)
    · induction R using Quotient.inductionOn with
      | _ d => exact ⟨D.incidenceFace ⟨d, (isARegion_region h d).1 hR⟩, rfl⟩

/-- The face bordered by an arc is the region at its under dart. -/
theorem taitFaceEquiv_incidenceFace (h : D.IsAlternating) (i : D.TaitIncidence) :
    (taitFaceEquiv h (D.incidenceFace i)).1 = region D i.1 :=
  rfl

/-! ### The linear form -/

open Classical in
/-- The value of the linear form `L` at a region: `1` at a `B`-region and half the degree less `1`
at an `A`-region. -/
noncomputable def weight (R : Region D) : ℚ :=
  if IsBRegion R then 1 else (degree (dualEnds D) R R : ℚ) / 2 - 1

/-- The linear form `L`. -/
noncomputable def linearForm (x : Region D → ℤ) : ℚ := ∑ R, weight R * x R

/-- The region of a circle of the all-`A` state is a `B`-region. -/
theorem regionEquiv_symm_inl (h : D.IsAlternating) (hl : D.loops = 0)
    (v : D.Circle fun _ : Fin D.numCrossings => false) :
    IsBRegion ((regionEquiv h hl).symm (Sum.inl v)) := by
  obtain ⟨d, hd⟩ := Quotient.exists_rep ((regionEquiv h hl).symm (Sum.inl v))
  have hv : cornerVertex d = Sum.inl v :=
    (congrArg (regionEquiv h hl) hd).trans (Equiv.apply_symm_apply _ _)
  rw [← hd]
  refine (isBRegion_region h d).2 (by_contra fun hn => ?_)
  rw [cornerVertex_under (by simpa using hn)] at hv
  cases hv

/-- The region of a face is an `A`-region, with one edge of the dual graph for each incidence. -/
theorem degree_regionEquiv_symm_inr (h : D.IsAlternating) (hl : D.loops = 0) (p : D.TaitFace) :
    IsARegion ((regionEquiv h hl).symm (Sum.inr p)) ∧
      degree (dualEnds D) ((regionEquiv h hl).symm (Sum.inr p))
        ((regionEquiv h hl).symm (Sum.inr p)) = D.incidenceDegree (Sum.inr p) := by
  induction p using Quotient.inductionOn with
  | _ j =>
    have hj : (regionEquiv h hl).symm (Sum.inr (D.incidenceFace j)) = region D j.1 := by
      rw [Equiv.symm_apply_eq, regionEquiv_region, cornerVertex_under j.2]
    change IsARegion ((regionEquiv h hl).symm (Sum.inr (D.incidenceFace j))) ∧ degree (dualEnds D)
      ((regionEquiv h hl).symm (Sum.inr (D.incidenceFace j)))
      ((regionEquiv h hl).symm (Sum.inr (D.incidenceFace j))) =
        D.incidenceDegree (Sum.inr (D.incidenceFace j))
    rw [hj]
    refine ⟨(isARegion_region h _).2 j.2, ?_⟩
    have hne : ∀ i : D.TaitIncidence, region D j.1 ≠ region D (D.edge i.1) := fun i hi => by
      have := isOver_eq_of_region_eq h hi
      rw [h, i.2, j.2] at this
      cases this
    have h0 : #{i : D.TaitIncidence | dualEnds D i = s(region D j.1, region D j.1)} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi =>
        (Sym2.eq_iff.1 hi).elim (fun H => hne i H.2.symm) fun H => hne i H.2.symm)
    rw [degree, diagonal_apply_eq, h0, Nat.cast_zero, add_zero, PD.incidenceDegree]
    congr 2
    refine filter_congr fun i _ => Sym2.mem_iff.trans ?_
    rw [or_iff_left (hne i), eq_comm]
    exact Quotient.eq.trans (Quotient.eq (r := D.taitFaceSetoid)).symm

/-- **The linear form of the Nahm sum.** -/
theorem nahmTwiceB_eq (h : D.IsAlternating) (hl : D.loops = 0)
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) :
    (D.nahmTwiceB l : ℚ) = 2 * linearForm (l ∘ regionEquiv h hl) := by
  have hA : ∀ p, ¬ IsBRegion ((regionEquiv h hl).symm (Sum.inr p)) := fun p hB =>
    (isBRegion_iff_not_isARegion h _).1 hB (degree_regionEquiv_symm_inr h hl p).1
  rw [linearForm, ← Equiv.sum_comp (regionEquiv h hl).symm, Fintype.sum_sum_type, PD.nahmTwiceB]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, weight,
    if_pos (regionEquiv_symm_inl h hl _), if_neg (hA _), (degree_regionEquiv_symm_inr h hl _).2]
  push_cast
  rw [mul_add, mul_sum, mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun v _ => by ring
  · exact sum_congr rfl fun v _ => by ring

/-! ### The sum -/

/-- The quadratic form `Q`, half the form of the matrix `Deg + Adj` of the dual graph plus the
Laplacian of the Tait graph. -/
def quadraticForm (x : Region D → ℤ) : ℚ :=
  (x ⬝ᵥ (degree (dualEnds D) + adjacency (dualEnds D) + laplacian (taitEnds D)) *ᵥ x : ℤ) / 2

/-- The value of an arc, an edge of the dual graph: the sum of the labels at its two ends. -/
def arcValue (i : D.TaitIncidence) (x : Region D → ℤ) : ℤ :=
  x (region D i.1) + x (region D (D.edge i.1))

/-- The admissible labellings for the chosen region `v`. -/
def admissible (v : Region D) : Set (Region D → ℤ) := {x | x v = 0 ∧ ∀ i, 0 ≤ arcValue i x}

/-- The summand of a labelling, with the factor `(q)_∞` for each crossing. -/
noncomputable def summand (x : Region D → ℤ) : ℤ⸨X⸩ :=
  HahnSeries.single ⌊quadraticForm x + linearForm x⌋ (((-1 : ℤˣ) ^ ⌊2 * linearForm x⌋ : ℤˣ) : ℤ) *
    ((PowerSeries.qPochhammerInfty PowerSeries.X ^ D.numCrossings *
      ∏ i : D.TaitIncidence, PowerSeries.invOfUnit
        (qPochhammerSelf PowerSeries.X (arcValue i x).toNat) 1 : PowerSeries ℤ) : ℤ⸨X⸩)

/-- The exponent of a summand is an integer. -/
theorem nahmExponent_eq (h : D.IsAlternating) (hr : D.IsReduced) (hl : D.loops = 0)
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) :
    (D.nahmExponent l : ℚ) =
      quadraticForm (l ∘ regionEquiv h hl) + linearForm (l ∘ regionEquiv h hl) := by
  obtain ⟨n, hn⟩ := FurtherTheory.NahmSum.two_dvd_nahmA_add_nahmTwiceB D l
  rw [PD.nahmExponent, hn, Int.mul_ediv_cancel_left _ two_ne_zero, quadraticForm,
    ← nahmA_eq_dotProduct h hr hl]
  have h1 := nahmTwiceB_eq h hl l
  have h2 : ((D.nahmA l + D.nahmTwiceB l : ℤ) : ℚ) = ((2 * n : ℤ) : ℚ) := congrArg _ hn
  push_cast at h2
  linarith

/-- **The Nahm sum of a reduced alternating diagram.** -/
theorem nahmSumCoeff_eq (h : D.IsAlternating) (hr : D.IsReduced) (hl : D.loops = 0)
    (p₀ : D.TaitFace) (d : ℤ) :
    D.nahmSumCoeff p₀ d =
      ∑ᶠ (x) (_ : x ∈ admissible (taitFaceEquiv h p₀).1), (summand x).coeff d := by
  set E := regionEquiv h hl
  have hface : ∀ i : D.TaitIncidence, E (region D i.1) = Sum.inr (D.incidenceFace i) := fun i =>
    cornerVertex_under i.2
  have hcircle : ∀ i : D.TaitIncidence, E (region D (D.edge i.1)) = Sum.inl (D.incidenceVertex i) :=
    fun i => (cornerVertex_over (by rw [h, i.2]; rfl)).trans
      (congrArg Sum.inl (PD.dartCircle_edge_self D _ i.1))
  have hp₀ : E (taitFaceEquiv h p₀).1 = Sum.inr p₀ := by
    induction p₀ using Quotient.inductionOn with
    | _ i => exact hface i
  have harc : ∀ (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ)
      (i : D.TaitIncidence), arcValue i (l ∘ E) =
        l (Sum.inl (D.incidenceVertex i)) + l (Sum.inr (D.incidenceFace i)) := fun l i => by
    rw [arcValue, Function.comp_apply, Function.comp_apply, hface, hcircle, add_comm]
  have hmem : ∀ l, l ∘ E ∈ admissible (taitFaceEquiv h p₀).1 ↔ l ∈ D.nahmLattice p₀ := fun l => by
    rw [FurtherTheory.NahmSum.mem_nahmLattice_iff, ← D.underEquiv.surjective.forall
      (p := fun i => 0 ≤ l (Sum.inl (D.incidenceVertex i)) + l (Sum.inr (D.incidenceFace i)))]
    simp only [admissible, Set.mem_ofPred_eq, harc, Function.comp_apply, hp₀]
  refine finsum_mem_eq_of_bijOn (fun l => l ∘ E) ⟨fun l hl' => (hmem l).2 hl',
    fun l _ l' _ hll => E.surjective.injective_comp_right hll, fun x hx =>
      ⟨x ∘ E.symm, (hmem _).1 (by simpa [Function.comp_assoc] using hx),
        by simp [Function.comp_assoc]⟩⟩ fun l _ => ?_
  have hexp : ⌊quadraticForm (l ∘ E) + linearForm (l ∘ E)⌋ = D.nahmExponent l := by
    rw [← nahmExponent_eq h hr hl, Int.floor_intCast]
  have hsign : ⌊2 * linearForm (l ∘ E)⌋ = D.nahmTwiceB l := by
    rw [← nahmTwiceB_eq h hl, Int.floor_intCast]
  have hprod : D.nahmDenominatorInv l = ∏ i : D.TaitIncidence, PowerSeries.invOfUnit
      (qPochhammerSelf PowerSeries.X (arcValue i (l ∘ E)).toNat) 1 := by
    rw [PD.nahmDenominatorInv_eq, ← Equiv.prod_comp D.underEquiv]
    exact prod_congr rfl fun e _ => by rw [harc]; rfl
  rw [summand, hexp, hsign, ← hprod, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]
  split_ifs with h1 h2 h2
  · omega
  · rw [show (d - D.nahmExponent l).toNat = (d - D.nahmExponent l).natAbs by omega]
  · rw [mul_zero]
  · omega

end Checks.JonesStability
