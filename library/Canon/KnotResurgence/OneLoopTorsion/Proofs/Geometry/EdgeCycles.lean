/-
The walks round the edges of placed ideal tetrahedra.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.Placement
import Canon.Lemmas.SpineCalculus.EdgeWedges

/-!
# Edges close up after one turn

The walk round an edge passes through each of its incidences with a tetrahedron once.  When the
parameters there multiply to one the pairings met compose to the identity, and when their
arguments add up to a full turn the edge closes up.  With trivially paired faces connecting the
tetrahedra these are the conditions of Poincaré's theorem.

## Main results

* `SpineCalculus.sum_wedge_cycle`, `SpineCalculus.prod_wedge_cycle`: sums and products round an
  edge.
* `SpineCalculus.isGauge_idealGluing`: the edge conditions.
-/

noncomputable section

open Matrix Canon Canon.IdealTetrahedron TuraevViro Finset
open scoped MatrixGroups

namespace SpineCalculus

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The step of the walk round an edge: back along `nextWedgePerm`. -/
abbrev wedgeStep (h : T.IsOrientedIdeal) : Equiv.Perm T.Wedge :=
  (nextWedgePerm h).symm

/-- A wedge as a flag of the gluing. -/
def wedgeFlag (s : T.Wedge) : IdealGluing.Flag T.Tet :=
  (s.1, s.2.1)

open Classical in
/-- A product over the incidences of an edge is a product with their numbers. -/
theorem prod_edgeCount {A : Type*} [CommMonoid A] (f : T.Tet → Fin 3 → A) (e : T.Edge) :
    ∏ x ∈ univ.filter (fun x : T.Tet × TetEdge => T.edge x.1 x.2 = e), f x.1 x.2.parameterIndex =
      ∏ t, ∏ j, f t j ^ T.edgeCount e t j := by
  rw [prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  rw [← prod_fiberwise univ (fun d : TetEdge => d.parameterIndex)]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_filter, filter_filter,
    prod_congr rfl (g := fun _ => f t j) fun d hd => by rw [(mem_filter.1 hd).2.1], prod_const]
  exact congrArg _ (congrArg card (filter_congr fun d _ => and_comm))

variable (h : T.IsOrientedIdeal)
include h

/-- The walk of the gluing is the step of the wedges. -/
theorem next_wedgeFlag (z : T.Tet → ℂ) (g : T.Tet → SL(2, ℂ)) (c : T.Tet → Fin 4 → ℂ)
    (s : T.Wedge) :
    (idealGluing T z g c).next (wedgeFlag s) = wedgeFlag (wedgeStep h s) := by
  have e : (Wedge.reverse T s).2.1 2 = s.2.1 3 := by
    simp [Wedge.reverse, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  show ((T.neighbourSide s.1 (s.2.1 3)).1,
      T.gluingPerm s.1 (s.2.1 3) * s.2.1 * Equiv.swap 2 3) =
    wedgeFlag (Wedge.reverse T (nextWedge h (Wedge.reverse T s)))
  refine Prod.ext (congrArg (fun b => (T.neighbourSide s.1 b).1) e).symm ?_
  show _ = T.gluingPerm s.1 ((Wedge.reverse T s).2.1 2) *
    (s.2.1 * (Equiv.swap 0 1 * Equiv.swap 2 3)) * Equiv.swap 2 3 *
      (Equiv.swap 0 1 * Equiv.swap 2 3)
  rw [e]
  simp only [mul_assoc]
  congr 2
  decide +kernel

/-- The iterates of the walk are those of the step. -/
theorem iterate_next_wedgeFlag (z : T.Tet → ℂ) (g : T.Tet → SL(2, ℂ)) (c : T.Tet → Fin 4 → ℂ)
    (s : T.Wedge) (n : ℕ) :
    (idealGluing T z g c).next^[n] (wedgeFlag s) = wedgeFlag ((wedgeStep h)^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, next_wedgeFlag h]

/-- The period of the walk at a wedge is positive. -/
theorem minimalPeriod_wedgeStep_pos (s : T.Wedge) :
    0 < Function.minimalPeriod (wedgeStep h) s :=
  Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos (wedgeStep h))
    (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl)

open Classical in
/-- The wedges met on the walk are those of the cycle. -/
theorem image_wedgeStep (s : T.Wedge) :
    (range (Function.minimalPeriod (wedgeStep h) s)).image (fun i => (wedgeStep h)^[i] s) =
      wedgeCycle h s := by
  ext u
  simp only [wedgeCycle, mem_filter, mem_univ, true_and, mem_image, Finset.mem_range]
  rw [← Equiv.Perm.sameCycle_inv]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl⟩
  · intro hu
    obtain ⟨n, rfl⟩ := hu.exists_nat_pow_eq
    refine ⟨n % Function.minimalPeriod (wedgeStep h) s,
      Nat.mod_lt _ (minimalPeriod_wedgeStep_pos h s), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.coe_pow]
    rfl

/-- The walk does not come to one incidence twice before it closes up. -/
theorem wedgeIncidence_injOn (s : T.Wedge) :
    Set.InjOn (fun i => (((wedgeStep h)^[i] s).1, leadingEdge ((wedgeStep h)^[i] s).2.1))
      (Set.Iio (Function.minimalPeriod (wedgeStep h) s)) := by
  classical
  exact (incidence_injOn_wedgeCycle h s).comp Function.iterate_injOn_Iio_minimalPeriod fun i hi =>
    (image_wedgeStep h s).subset (mem_image_of_mem _ (Finset.mem_range.2 hi))

open Classical in
/-- A product round an edge is the product over its incidences. -/
theorem prod_wedge_cycle {A : Type*} [CommMonoid A] (f : T.Tet → Fin 3 → A) (s : T.Wedge) :
    ∏ i ∈ range (Function.minimalPeriod (wedgeStep h) s),
        f ((wedgeStep h)^[i] s).1 (leadingEdge ((wedgeStep h)^[i] s).2.1).parameterIndex =
      ∏ t, ∏ j, f t j ^ T.edgeCount (edgeAtWedge s) t j := by
  rw [← prod_edgeCount, ← image_incidence_wedgeCycle h s,
    prod_image (incidence_injOn_wedgeCycle h s), ← image_wedgeStep h s,
    prod_image fun i hi j hj e => Function.iterate_injOn_Iio_minimalPeriod
      (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) e]

open Classical in
/-- A sum round an edge is the sum over its incidences. -/
theorem sum_wedge_cycle (f : T.Tet → Fin 3 → ℝ) (s : T.Wedge) :
    ∑ i ∈ range (Function.minimalPeriod (wedgeStep h) s),
        f ((wedgeStep h)^[i] s).1 (leadingEdge ((wedgeStep h)^[i] s).2.1).parameterIndex =
      ∑ t, ∑ j, T.edgeCount (edgeAtWedge s) t j * f t j := by
  have := congrArg Multiplicative.toAdd
    (prod_wedge_cycle h (fun t j => Multiplicative.ofAdd (f t j)) s)
  simpa [toAdd_prod, nsmul_eq_mul] using this

omit h

/-- The cross ratio at an iterate of the flag of a wedge is the parameter of the wedge there. -/
theorem IsFitted.crossRatio_iterate_next {z : T.Tet → ℂ} {c : T.Tet → Fin 4 → ℂ}
    (hf : IsFitted T z c) (g : T.Tet → SL(2, ℂ)) (s : T.Wedge) (n : ℕ) :
    crossRatio
        ((idealGluing T z g c).vertex ((idealGluing T z g c).next^[n] (wedgeFlag s)).1
          (((idealGluing T z g c).next^[n] (wedgeFlag s)).2 0))
        ((idealGluing T z g c).vertex ((idealGluing T z g c).next^[n] (wedgeFlag s)).1
          (((idealGluing T z g c).next^[n] (wedgeFlag s)).2 1))
        ((idealGluing T z g c).vertex ((idealGluing T z g c).next^[n] (wedgeFlag s)).1
          (((idealGluing T z g c).next^[n] (wedgeFlag s)).2 2))
        ((idealGluing T z g c).vertex ((idealGluing T z g c).next^[n] (wedgeFlag s)).1
          (((idealGluing T z g c).next^[n] (wedgeFlag s)).2 3)) =
      UpperHalfSpace.edgeParameters (z ((wedgeStep hf.oriented)^[n] s).1)
        (leadingEdge ((wedgeStep hf.oriented)^[n] s).2.1).parameterIndex := by
  rw [iterate_next_wedgeFlag hf.oriented z g c s n]
  exact hf.crossRatio_placedVector g _ ((wedgeStep hf.oriented)^[n] s).2.2

/-- With parameters of product one round an edge, the placing isometry round the edge is the
identity: it fixes the edge and a third vertex. -/
theorem IsFitted.toIsometryEquiv_cycleElt_eq_one {z : T.Tet → ℂ} {c : T.Tet → Fin 4 → ℂ}
    (hf : IsFitted T z c) (g : T.Tet → SL(2, ℂ))
    (hprod : ∀ e, ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1)
    (s : T.Wedge) :
    UpperHalfSpace3.toIsometryEquiv ((idealGluing T z g c).cycleElt (idealGluing T z g c).pairing
      (wedgeFlag s) (Function.minimalPeriod (wedgeStep hf.oriented) s)) = 1 := by
  obtain ⟨t, τ, hτ⟩ := s
  set s : T.Wedge := (t, ⟨τ, hτ⟩)
  set D := idealGluing T z g c with hD
  set F : IdealGluing.Flag T.Tet := wedgeFlag s
  set m := Function.minimalPeriod (wedgeStep hf.oriented) s
  have hm := minimalPeriod_wedgeStep_pos hf.oriented s
  have hit : ∀ n, D.next^[n] F = wedgeFlag ((wedgeStep hf.oriented)^[n] s) :=
    iterate_next_wedgeFlag hf.oriented z g c s
  have hmat := hf.isMatched_idealGluing g
  have hcr := hf.crossRatio_iterate_next g s
  set a := D.vertex t (τ 0)
  set b := D.vertex t (τ 1)
  have hne : ∀ i j, i ≠ j → vecDet (D.vertex t (τ i)) (D.vertex t (τ j)) ≠ 0 := fun i j hij =>
    hf.vecDet_placedVector_ne_zero g t (τ.injective.ne hij)
  let E : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n => (D.cycleElt D.pairing F n).1
  let X : ℕ → Fin 2 → ℂ := fun n => E n *ᵥ D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 2)
  let Y : ℕ → Fin 2 → ℂ := fun n => E n *ᵥ D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 3)
  have hedge : ∀ n, ∃ ε η : ℂ, ε ≠ 0 ∧ η ≠ 0 ∧
      E n *ᵥ D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 0) = ε • a ∧
      E n *ᵥ D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 1) = η • b := fun n => by
    obtain ⟨ε, hε, e⟩ := IdealGluing.exists_smul_of_nullForm_eq
      (ne_zero_of_vecDet_ne_zero (hne 0 1 (by decide))).1
      (IdealGluing.nullForm_cycleElt_edge hmat F n).1
    obtain ⟨η, hη, e'⟩ := IdealGluing.exists_smul_of_nullForm_eq
      (ne_zero_of_vecDet_ne_zero (hne 0 1 (by decide))).2
      (IdealGluing.nullForm_cycleElt_edge hmat F n).2
    exact ⟨ε, η, hε, hη, e, e'⟩
  have hXY : ∀ n, (vecDet a (Y n) ≠ 0 ∧ vecDet b (Y n) ≠ 0) ∧
      crossRatio a b (X n) (Y n) = crossRatio (D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 0))
        (D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 1))
        (D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 2))
        (D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 3)) := by
    intro n
    obtain ⟨ε, η, hε, hη, e, e'⟩ := hedge n
    have hk := fun i (hi : i ≠ 3) => hf.vecDet_placedVector_ne_zero g (D.next^[n] F).1
      (((D.next^[n] F).2.injective.ne hi))
    refine ⟨⟨fun h' => hk 0 (by decide) ?_, fun h' => hk 1 (by decide) ?_⟩, ?_⟩
    · change vecDet (D.vertex _ _) (D.vertex _ _) = 0
      rw [← IdealGluing.vecDet_mulVec (D.cycleElt D.pairing F n), e, vecDet_smul_left]
      exact mul_eq_zero_of_right _ h'
    · change vecDet (D.vertex _ _) (D.vertex _ _) = 0
      rw [← IdealGluing.vecDet_mulVec (D.cycleElt D.pairing F n), e', vecDet_smul_left]
      exact mul_eq_zero_of_right _ h'
    · conv_rhs => rw [← crossRatio_mulVec (D.cycleElt D.pairing F n)]
      show _ = crossRatio (E n *ᵥ _) (E n *ᵥ _) (X n) (Y n)
      rw [e, e', ← one_smul ℂ (X n), ← one_smul ℂ (Y n),
        crossRatio_smul hε hη one_ne_zero one_ne_zero, one_smul, one_smul]
  have hstep : ∀ n, ∃ κ : ℂ, κ ≠ 0 ∧ Y (n + 1) = κ • X n := by
    intro n
    refine IdealGluing.exists_smul_of_nullForm_eq (fun h' => ?_) ?_
    · obtain ⟨ε, η, hε, hη, e, e'⟩ := hedge n
      refine hf.vecDet_placedVector_ne_zero g (D.next^[n] F).1
        ((D.next^[n] F).2.injective.ne (show (0 : Fin 4) ≠ 2 by decide)) ?_
      change vecDet (D.vertex _ _) (D.vertex _ _) = 0
      rw [← IdealGluing.vecDet_mulVec (D.cycleElt D.pairing F n)]
      rw [show (D.cycleElt D.pairing F n).1 *ᵥ
        D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 2) = 0 from h']
      simp [vecDet]
    · show nullForm (E (n + 1) *ᵥ _) = nullForm (E n *ᵥ _)
      simp only [E]
      rw [Function.iterate_succ_apply', IdealGluing.next_three, IdealGluing.next_fst,
        IdealGluing.cycleElt]
      show nullForm ((D.cycleElt D.pairing F n *
          (D.pairing (D.next^[n] F).1 ((D.next^[n] F).2 3))⁻¹ : SL(2, ℂ)).1 *ᵥ _) =
        nullForm ((D.cycleElt D.pairing F n).1 *ᵥ _)
      rw [Matrix.SpecialLinearGroup.coe_mul]
      rw [← mulVec_mulVec, nullForm_mulVec,
        IdealGluing.nullForm_inv_mulVec _ (hmat.nullForm_pairing _ _ _
          ((D.next^[n] F).2.injective.ne (by decide))), ← nullForm_mulVec]
  have htel : ∀ n, crossRatio a b (X n) (Y 0) =
      ∏ i ∈ range (n + 1), UpperHalfSpace.edgeParameters (z ((wedgeStep hf.oriented)^[i] s).1)
        (leadingEdge ((wedgeStep hf.oriented)^[i] s).2.1).parameterIndex := by
    intro n
    induction n with
    | zero => rw [(hXY 0).2, hcr]; simp
    | succ n ih =>
      obtain ⟨κ, hκ, e⟩ := hstep n
      rw [prod_range_succ, ← ih, ← hcr (n + 1), ← (hXY (n + 1)).2, mul_comm,
        ← crossRatio_mul_crossRatio a b (X (n + 1)) (hXY (n + 1)).1.1 (hXY (n + 1)).1.2]
      congr 1
      rw [e, ← one_smul ℂ a, ← one_smul ℂ b, ← one_smul ℂ (Y 0),
        crossRatio_smul one_ne_zero one_ne_zero hκ one_ne_zero]
      simp only [one_smul]
  obtain ⟨κ, hκ, hlast⟩ := hstep (m - 1)
  rw [show m - 1 + 1 = m by omega] at hlast
  have hone : crossRatio a b (Y m) (Y 0) = 1 := by
    rw [hlast, ← one_smul ℂ a, ← one_smul ℂ b, ← one_smul ℂ (Y 0),
      crossRatio_smul one_ne_zero one_ne_zero hκ one_ne_zero,
      htel, show m - 1 + 1 = m by omega, prod_wedge_cycle hf.oriented
        (fun t j => UpperHalfSpace.edgeParameters (z t) j) s]
    exact hprod _
  have hFm : D.next^[m] F = F := by rw [hit, Function.iterate_minimalPeriod]
  have hY0 : Y 0 = D.vertex t (τ 3) := one_mulVec _
  have hYm : Y m = E m *ᵥ D.vertex t (τ 3) := by
    show E m *ᵥ _ = _
    rw [hFm]
    rfl
  -- the cross ratio one makes the two lines equal
  have hpar : vecDet (Y m) (Y 0) = 0 := by
    have hd : vecDet b (Y m) * vecDet a (Y 0) ≠ 0 := mul_ne_zero (hXY m).1.2 (hXY 0).1.1
    rw [crossRatio, div_eq_one_iff_eq hd] at hone
    have hab := hne 0 1 (by decide)
    refine ((mul_eq_zero (a := vecDet a b)).1 ?_).resolve_left hab
    simp only [vecDet] at hone ⊢
    linear_combination hone
  have hfix : UpperHalfSpace3.toIsometryEquiv (D.cycleElt D.pairing F m) =
      UpperHalfSpace3.toIsometryEquiv 1 := by
    refine toIsometryEquiv_eq_of_eq_or_eq_neg (eq_one_or_eq_neg_one_of_eigenvectors
      (p := fun i => D.vertex t (τ (![0, 1, 3] i)))
      (fun i j hij => hne _ _ (by revert i j; decide)) ?_)
    obtain ⟨ε, η, -, -, e, e'⟩ := hedge m
    rw [hFm] at e e'
    refine Fin.forall_fin_succ.2 ⟨⟨ε, e⟩, Fin.forall_fin_two.2 ⟨⟨η, e'⟩, ?_⟩⟩
    have h03 := hne 0 3 (by decide)
    rw [← hY0] at h03
    have hq := eq_smul_add_smul h03 (Y m)
    rw [hpar, zero_div, zero_smul, zero_add, hYm, hY0] at hq
    exact ⟨_, hq⟩
  rw [hfix, map_one]

/-- With parameters of product one and angles of one full turn at every edge, and trivially paired
faces connecting the tetrahedra, the gluing satisfies the edge conditions. -/
theorem isGauge_idealGluing {z : T.Tet → ℂ} {g : T.Tet → SL(2, ℂ)} {c : T.Tet → Fin 4 → ℂ}
    (hf : IsFitted T z c)
    (hprod : ∀ e, ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1)
    (hsum : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) *
      (UpperHalfSpace.edgeParameters (z t) j).arg = 2 * Real.pi)
    (hconn : ∀ t t', Relation.EqvGen (IsTrivialFace (placedVector T z g c)) t t') :
    (idealGluing T z g c).IsGauge (idealGluing T z g c).pairingIsometry where
  smul_eq _ _ _ := rfl
  pairing_back := hf.pairingIsometry_back g
  connected t t' := Relation.EqvGen.mono (fun _ _ => hf.exists_pairing_eq_one) _ _ (hconn t t')
  exists_cycle t k l hkl := by
    obtain ⟨τ, hτ, h0, h1⟩ := exists_even_ordering k l hkl
    set s : T.Wedge := (t, ⟨τ, hτ⟩)
    set D := idealGluing T z g c with hD
    set F : IdealGluing.Flag T.Tet := wedgeFlag s
    set m := Function.minimalPeriod (wedgeStep hf.oriented) s
    have hm := minimalPeriod_wedgeStep_pos hf.oriented s
    have hit : ∀ n, D.next^[n] F = wedgeFlag ((wedgeStep hf.oriented)^[n] s) :=
      iterate_next_wedgeFlag hf.oriented z g c s
    have hcr := hf.crossRatio_iterate_next g s
    refine ⟨F, m, 0, ⟨?_, ?_, ?_, ?_⟩, hm, rfl, Or.inl ⟨h0, h1⟩⟩
    · rw [hit, Function.iterate_minimalPeriod]
    · show D.cycleElt (fun i a => UpperHalfSpace3.toIsometryEquiv (D.pairing i a)) F m = 1
      rw [← D.map_cycleElt D.pairing UpperHalfSpace3.toIsometryEquiv F m]
      exact hf.toIsometryEquiv_cycleElt_eq_one g hprod s
    · intro i j hij hj hsame
      rw [hit, hit] at hsame
      refine hij.ne (wedgeIncidence_injOn hf.oriented s (hij.trans hj) hj ?_)
      obtain ⟨ht, hh⟩ := hsame
      refine Prod.ext ht (Subtype.ext ?_)
      have key : ∀ π π' : Equiv.Perm (Fin 4),
          (π 2 = π' 2 ∧ π 3 = π' 3 ∨ π 2 = π' 3 ∧ π 3 = π' 2) →
            ({π 0, π 1} : Finset (Fin 4)) = {π' 0, π' 1} := by
        intro π π' hpp
        have hc : ∀ π : Equiv.Perm (Fin 4),
            ({π 0, π 1} : Finset (Fin 4)) = ({π 2, π 3} : Finset (Fin 4))ᶜ := by decide +kernel
        rw [hc, hc]
        rcases hpp with ⟨e, e'⟩ | ⟨e, e'⟩
        · rw [e, e']
        · rw [e, e', pair_comm]
      exact key _ _ hh
    · rw [← hsum (edgeAtWedge s), ← sum_wedge_cycle hf.oriented
        (fun t j => (UpperHalfSpace.edgeParameters (z t) j).arg) s]
      refine sum_congr rfl fun i _ => ?_
      rw [D.angle_eq_abs_arg_crossRatio _
        (hf.vecDet_placedVector_ne_zero g _ ((D.next^[i] F).2.injective.ne (by decide)))
        (hf.vecDet_placedVector_ne_zero g _ ((D.next^[i] F).2.injective.ne (by decide))), hcr]
      exact abs_of_nonneg (Complex.arg_nonneg_iff.2 (hf.edgeParameters_im_pos _ _).le)

end SpineCalculus

end
