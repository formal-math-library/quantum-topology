/-
The parts of degree at least `N` of the space of chord diagrams, and chord diagrams of all orders.
-/
import Canon.ChordDiagram.Algebra
import Canon.ChordDiagram.Coproduct
import Canon.ChordDiagram.UnitCounit
import Canon.Lemmas.ChordDiagram.UnitCounit
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.OrderCount

/-!
# The part of degree at least `N` of the space of chord diagrams

* `ChordDiagram.Space.span_range_of`, `ChordDiagram.Space.iSup_degree`: the classes of the
  chord diagrams span the space of chord diagrams, which is the sum of its parts of all degrees.
* `ChordDiagram.Space.degreeGE R k N`: the sum of the parts of the degrees `n` with `N ≤ n`.
  On one circle it is an ideal (`ChordDiagram.Space.mul_mem_degreeGE`), and it has finite
  codimension (`ChordDiagram.Space.finite_quotient_degreeGE`), because there are finitely many
  chord diagrams of each order.
* `ChordDiagram.Space.exists_of_mul_of`: the product of the classes of two diagrams is the class
  of a diagram, and the orders add up.
* `ChordDiagram.OnCircles.exists_order_eq`: there is a chord diagram of each order.
* `ChordDiagram.Space.eq_zero_of_mem_degree`: a functional that vanishes at the classes of the
  diagrams of order `n` vanishes on the part of degree `n`.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

/-! ### The grading of the space of chord diagrams -/

section Grading

variable (R : Type*) [CommRing R] (k : ℕ)

/-- The classes of the chord diagrams span the space of chord diagrams. -/
theorem Space.span_range_of : Submodule.span R (Set.range (Space.of R (k := k))) = ⊤ := by
  have key : ∀ y : OnCircles k →₀ R,
      Space.mkQ R k y ∈ Submodule.span R (Set.range (Space.of R (k := k))) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | single D r =>
      have h1 : Space.mkQ R k (Finsupp.single D r) = r • Space.of R D := by
        rw [Space.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨D, rfl⟩)
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨y, rfl⟩ := Space.mkQ_surjective R x
  exact key y

/-- The space of chord diagrams is the sum of its parts of all degrees. -/
theorem Space.iSup_degree : ⨆ n, Space.degree R k n = ⊤ := by
  rw [eq_top_iff, ← Space.span_range_of R k]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, rfl⟩
  exact Submodule.mem_iSup_of_mem D.order (Space.of_mem_degree R D)

/-- The part of degree at least `N` of the space of chord diagrams on `k` circles: the sum of
the parts of the degrees `n` with `N ≤ n`. -/
def Space.degreeGE (N : ℕ) : Submodule R (Space R k) :=
  ⨆ n : {n : ℕ // N ≤ n}, Space.degree R k n

variable {R k}

/-- The part of degree `n` of the space of chord diagrams lies in the part of degree at least `N`
when `N ≤ n`. -/
theorem Space.degree_le_degreeGE {N n : ℕ} (h : N ≤ n) :
    Space.degree R k n ≤ Space.degreeGE R k N :=
  le_iSup (fun n : {n : ℕ // N ≤ n} => Space.degree R k n) ⟨n, h⟩

/-- A linear functional vanishes on the part of degree at least `N` exactly when it vanishes on
the part of each degree `n` with `N ≤ n`. -/
theorem Space.mem_dualAnnihilator_degreeGE {N : ℕ} {w : Module.Dual R (Space R k)} :
    w ∈ (Space.degreeGE R k N).dualAnnihilator ↔
      ∀ n, N ≤ n → ∀ x ∈ Space.degree R k n, w x = 0 := by
  unfold Space.degreeGE
  rw [Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf]
  constructor
  · intro h n hn x hx
    exact (Submodule.mem_dualAnnihilator _).mp (h ⟨n, hn⟩) x hx
  · intro h n
    exact (Submodule.mem_dualAnnihilator _).mpr fun x hx => h n.1 n.2 x hx

/-- The part of degree at least `N` of the algebra of chord diagrams on a circle is an ideal. -/
theorem Space.mul_mem_degreeGE {N : ℕ} {x : Space R 1} (hx : x ∈ Space.degreeGE R 1 N)
    (y : Space R 1) : x * y ∈ Space.degreeGE R 1 N := by
  have hy : y ∈ ⨆ n, Space.degree R 1 n := by
    rw [Space.iSup_degree]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ Space.degreeGE R 1 N) hx ?_ ?_ ?_
  · intro p a ha
    refine Submodule.iSup_induction _ (motive := fun y => a * y ∈ Space.degreeGE R 1 N) hy ?_ ?_ ?_
    · intro q b hb
      exact Space.degree_le_degreeGE (p.2.trans (Nat.le_add_right _ _))
        (SetLike.mul_mem_graded ha hb)
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro b c hb hc
      rw [mul_add]
      exact Submodule.add_mem _ hb hc
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb

/-- The part of degree at least `N` has finite codimension in the space of chord diagrams:
there are finitely many chord diagrams with less than `N` chords. -/
instance Space.finite_quotient_degreeGE (R : Type*) [CommRing R] (k N : ℕ) :
    Module.Finite R (Space R k ⧸ Space.degreeGE R k N) := by
  have hfin : {D : OnCircles k | D.order < N}.Finite := by
    have h : {D : OnCircles k | D.order < N} = ⋃ m ∈ {m : ℕ | m < N}, {D | D.order = m} := by
      ext D
      simp
    rw [h]
    exact Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ => OnCircles.finite_order k m
  have hspan : Submodule.span R
      ((fun D => (Space.degreeGE R k N).mkQ (Space.of R D)) '' {D : OnCircles k | D.order < N})
        = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨y, rfl⟩ := (Space.degreeGE R k N).mkQ_surjective x
    have hy : y ∈ Submodule.span R (Set.range (Space.of R (k := k))) := by
      rw [Space.span_range_of]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => (Space.degreeGE R k N).mkQ y ∈
      Submodule.span R ((fun D => (Space.degreeGE R k N).mkQ (Space.of R D)) ''
        {D : OnCircles k | D.order < N})) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨D, rfl⟩
      by_cases hD : D.order < N
      · exact Submodule.subset_span ⟨D, hD, rfl⟩
      · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
          (Space.degree_le_degreeGE (not_lt.mp hD) (Space.of_mem_degree R D))]
        exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  exact Module.finite_def.mpr (hspan ▸ Submodule.fg_span (hfin.image _))

end Grading

/-! ### Chord diagrams of all orders -/

section Diagrams

variable (R : Type*) [CommRing R]

/-- The product of the classes of two chord diagrams is the class of a chord diagram, whose
order is the sum of the two orders. -/
theorem Space.exists_of_mul_of (D E : OnCircles 1) :
    ∃ F : OnCircles 1, Space.of R D * Space.of R E = Space.of R F
      ∧ F.order = D.order + E.order := by
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  obtain ⟨w, hw, rfl⟩ := E.exists_mk
  exact ⟨OnCircles.mk (sumWords 0 u w) (hu.sumWords 0 hw),
    Space.connectedSum_of_mk_eq_of 0 hu hw, OnCircles.order_mk_spliceWords 0 hu hw _⟩

/-- There is a chord diagram on a circle with `n` chords, for each `n`. -/
theorem OnCircles.exists_order_eq (n : ℕ) : ∃ D : OnCircles 1, D.order = n := by
  induction n with
  | zero => exact ⟨_, OnCircles.order_mk_empty⟩
  | succ n ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨F, -, hF⟩ := Space.exists_of_mul_of ℤ (OnCircles.mk ![[0, 0]] (by decide)) D
    have h1 : (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1).order = 1 := by decide
    exact ⟨F, by rw [hF, hD, h1, add_comm]⟩

variable {R}

/-- Two bilinear maps on the space of chord diagrams on a circle that agree on the classes of
the diagrams are equal. -/
theorem Space.hom_ext₂ {N : Type*} [AddCommGroup N] [Module R N]
    {B B' : Space R 1 →ₗ[R] Space R 1 →ₗ[R] N}
    (h : ∀ D E : OnCircles 1, B (Space.of R D) (Space.of R E) = B' (Space.of R D) (Space.of R E)) :
    B = B' :=
  Space.hom_ext fun D => Space.hom_ext fun E => h D E

/-- A linear functional that vanishes at the classes of the diagrams of order `n` vanishes on
the part of degree `n`. -/
theorem Space.eq_zero_of_mem_degree {k n : ℕ} {w : Module.Dual R (Space R k)}
    (h : ∀ D : OnCircles k, D.order = n → w (Space.of R D) = 0) {x : Space R k}
    (hx : x ∈ Space.degree R k n) : w x = 0 := by
  have hle : Space.degree R k n ≤ LinearMap.ker w := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact LinearMap.mem_ker.mpr (h D hD)
  exact LinearMap.mem_ker.mp (hle hx)

end Diagrams

end ChordDiagram

end
