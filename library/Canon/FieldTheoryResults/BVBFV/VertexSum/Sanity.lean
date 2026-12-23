/-
Tests for setting the vertex variable to one.
-/
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.FieldTheory.BVBFV.OddSymplectic

/-!
# Tests for values at vertex variable one

A series with `ħ ^ K` at `K` vertices sums to the geometric series; the same with `ħ ^ 0` at every
vertex number has no value at one; values are unique; a constant vertex series is its coefficient.
The identity operator gives back the functional, one more vertex with a power of `ħ` multiplies by
that power, and arbitrarily many vertices at one power of `ħ`, from one order or from all orders
together, have no image. The vertex numbers may grow with the list of variables. On every space of
variables values add, images are unique and the insertion of a variable acts on each list by itself.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.VertexSumSanity

open _root_.BVBFV

/-- A graded space with no homogeneous vectors, so that the only list is empty. -/
abbrev noVectors : GradedSpace.{0} where
  Index := Empty
  space i := i.elim
  addCommGroup i := i.elim
  module i := i.elim
  degree i := i.elim

theorem coeff_hbarMonomial (c : ℂ) (e e' : ℤ) :
    (hbarMonomial c e).coeff e' = if e = e' then c else 0 := by
  rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

/-- One vertex series for every functional of no variables. -/
def constantly (s : StateRing) : List noVectors.Point → StateRing := fun _ => s

/-- One Laurent series for every functional of no variables. -/
def constantlySeries (s : LaurentSeries ℂ) : List noVectors.Point → LaurentSeries ℂ := fun _ => s

/-- Each number `K` of vertices at the order `ħ ^ K`. -/
def risingOrders : StateRing := PowerSeries.mk fun K => hbarMonomial 1 K

/-- Each number of vertices at the order `ħ ^ 0`. -/
def stuckOrders : StateRing := PowerSeries.mk fun _ => hbarMonomial 1 0

/-- The geometric series in `ħ`. -/
def geometricSeries : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow (fun e => if 0 ≤ e then 1 else 0)
    ⟨0, fun e he => by
      by_contra h
      exact he (if_neg h)⟩

/-- Rising orders sum to the geometric series. -/
theorem isValueAtOne_geometric :
    IsValueAtOne (constantly risingOrders) (constantlySeries geometricSeries) := by
  intro l e
  have hfin : {K : ℕ | (PowerSeries.coeff K risingOrders).coeff e ≠ 0} ⊆ {e.toNat} := by
    intro K hK
    simp only [Set.mem_ofPred_eq, risingOrders, PowerSeries.coeff_mk, coeff_hbarMonomial,
      ne_eq, ite_eq_right_iff, not_forall] at hK
    obtain ⟨hK, -⟩ := hK
    simp [← hK]
  refine ⟨(Set.finite_singleton _).subset hfin, ?_⟩
  rw [finsum_eq_single _ e.toNat fun K hK => by
    by_contra h
    exact hK (hfin h)]
  simp only [constantlySeries, geometricSeries, constantly, risingOrders, PowerSeries.coeff_mk,
    coeff_hbarMonomial]
  show (if 0 ≤ e then (1 : ℂ) else 0) = _
  by_cases he : 0 ≤ e
  · rw [if_pos he, if_pos (Int.toNat_of_nonneg he)]
  · rw [if_neg he, if_neg (by omega)]

/-- Infinitely many vertex numbers at one order have no value at one. -/
theorem not_isValueAtOne_stuck (F' : List noVectors.Point → LaurentSeries ℂ) :
    ¬ IsValueAtOne (constantly stuckOrders) F' := fun h =>
  Set.infinite_univ ((h [] 0).1.subset fun K _ => by
    simp [constantly, stuckOrders, coeff_hbarMonomial])

/-- The value at one is unique. -/
theorem isValueAtOne_unique {W : GradedSpace.{0}} {F : List W.Point → StateRing}
    {F' F'' : List W.Point → LaurentSeries ℂ} (h : IsValueAtOne F F') (h' : IsValueAtOne F F'') :
    F' = F'' := by
  funext l
  ext e
  rw [(h l e).2, (h' l e).2]

/-- A series constant in the vertex variable has its coefficient as value. -/
theorem isValueAtOne_constantCoefficient (c : ℂ) (d : ℤ) :
    IsValueAtOne (constantly (constantCoefficient c d))
      (constantlySeries (HahnSeries.single d c)) := by
  intro l e
  have hz : ∀ K : ℕ, K ≠ 0 → (PowerSeries.coeff K (constantCoefficient c d)).coeff e = 0 :=
    fun K hK => by simp [constantCoefficient, PowerSeries.coeff_C, hK]
  refine ⟨(Set.finite_singleton 0).subset fun K hK => by
    by_contra h
    exact hK (hz K h), ?_⟩
  simp only [constantly]
  rw [finsum_eq_single _ 0 hz]
  simp [constantlySeries, constantCoefficient, coeff_hbarMonomial, HahnSeries.coeff_single,
    eq_comm]

/-- The identity has the functional itself as image. -/
theorem isFormalImage_id (F : List noVectors.Point → LaurentSeries ℂ) :
    IsFormalImage id F F := by
  intro l e
  have hz : ∀ p : ℤ × ℕ, p ≠ (e, 0) →
      (PowerSeries.coeff p.2 (id (orderPart F p.1) l)).coeff e = 0 := by
    rintro ⟨e', K⟩ hp
    simp only [id_eq, orderPart, constantCoefficient, PowerSeries.coeff_C]
    split_ifs with hK
    · rw [coeff_hbarMonomial, if_neg fun h => hp (by rw [h, hK])]
    · rfl
  refine ⟨(Set.finite_singleton (e, 0)).subset fun p hp => by
    by_contra h
    exact hp (hz p h), ?_⟩
  rw [finsum_eq_single _ (e, 0) hz]
  simp [orderPart, constantCoefficient, coeff_hbarMonomial]

/-- A factor `c ħ ^ d` at one more vertex. -/
def addVertex (c : ℂ) (d : ℤ) (F : List noVectors.Point → StateRing) :
    List noVectors.Point → StateRing :=
  fun l => PowerSeries.X * (PowerSeries.C (hbarMonomial c d) * F l)

/-- One more vertex with `ħ ^ d` multiplies by `ħ ^ d`. -/
theorem isFormalImage_addVertex (d : ℤ) (F : List noVectors.Point → LaurentSeries ℂ) :
    IsFormalImage (addVertex 1 d) F fun l => HahnSeries.single d 1 * F l := by
  intro l e
  have hmul : ∀ e' : ℤ, ∀ x : ℂ, hbarMonomial 1 d * hbarMonomial x e' = hbarMonomial x (d + e') :=
    fun e' x => by
      simp only [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
      exact (AddMonoidAlgebra.single_mul_single (d) e' (1 : ℂ) x).trans (by rw [one_mul])
  have hval : ∀ p : ℤ × ℕ, (PowerSeries.coeff p.2 (addVertex 1 d (orderPart F p.1) l)).coeff e =
      if p = (e - d, 1) then (F l).coeff (e - d) else 0 := by
    rintro ⟨e', K⟩
    simp only [addVertex, orderPart, constantCoefficient, ← map_mul, hmul]
    rcases K with _ | K
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      rcases K with _ | K
      · rw [if_pos rfl, coeff_hbarMonomial]
        by_cases h : e' = e - d
        · simp [h]
        · rw [if_neg (by omega), if_neg (by simp [h])]
      · simp
  refine ⟨(Set.finite_singleton (e - d, 1)).subset fun p hp => ?_, ?_⟩
  · by_contra h
    exact hp ((hval p).trans (if_neg h))
  · rw [finsum_eq_single _ (e - d, 1) fun p hp => (hval p).trans (if_neg hp), hval, if_pos rfl]
    simp [HahnSeries.coeff_single_mul]

/-- Arbitrarily many vertices at one order give no image. -/
theorem not_isFormalImage_stuck (F' : List noVectors.Point → LaurentSeries ℂ) :
    ¬ IsFormalImage (fun G l => stuckOrders * G l) (constantlySeries 1) F' := by
  intro h
  refine Set.infinite_univ (α := ℕ)
    (((h [] 0).1.preimage (Prod.mk_right_injective (0 : ℤ)).injOn).subset fun K _ => ?_)
  have h0 : constantCoefficient ((constantlySeries 1 ([] : List noVectors.Point)).coeff 0) 0 = 1 :=
    by simp [constantlySeries, constantCoefficient, hbarMonomial]
  simp [orderPart, h0, stuckOrders, coeff_hbarMonomial]

/-- Each number `K` of vertices at the order `ħ ^ (-K)`. -/
def fallingOrders : StateRing := PowerSeries.mk fun K => hbarMonomial 1 (-(K : ℤ))

/-- The coefficients of falling orders on one order of the geometric series. -/
theorem coeff_fallingOrders (l : List noVectors.Point) (e : ℤ) (p : ℤ × ℕ) :
    (PowerSeries.coeff p.2 (fallingOrders *
      orderPart (constantlySeries geometricSeries) p.1 l)).coeff e =
        if 0 ≤ p.1 ∧ p.1 = p.2 + e then 1 else 0 := by
  have hg : (constantlySeries geometricSeries l).coeff p.1 = if 0 ≤ p.1 then 1 else 0 := rfl
  rw [orderPart, hg, constantCoefficient, PowerSeries.coeff_mul_C, fallingOrders,
    PowerSeries.coeff_mk]
  simp only [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
  rw [show ∀ (a b : ℤ) (x y : ℂ), (AddMonoidAlgebra.single a x : LaurentPolynomial ℂ) *
    AddMonoidAlgebra.single b y = AddMonoidAlgebra.single (a + b) (x * y) from
      fun a b x y => AddMonoidAlgebra.single_mul_single a b x y]
  refine (Finsupp.single_apply).trans ?_
  split_ifs <;> first | omega | simp_all

/-- **All orders count together.**  On the geometric series falling orders give finitely many terms
at each power of `ħ` from every single order, but infinitely many from all of them, so there is no
image. -/
theorem not_isFormalImage_falling (F' : List noVectors.Point → LaurentSeries ℂ) :
    ¬ IsFormalImage (fun G l => fallingOrders * G l) (constantlySeries geometricSeries) F' := by
  intro h
  refine Set.infinite_univ (α := ℕ) (((h [] 0).1.preimage (f := fun K : ℕ => ((K : ℤ), K))
    fun a _ b _ hab => (Prod.mk.inj hab).2).subset fun K _ => ?_)
  show (PowerSeries.coeff K (fallingOrders * _)).coeff 0 ≠ 0
  rw [coeff_fallingOrders [] 0 ((K : ℤ), K), if_pos (by simp)]
  exact one_ne_zero

/-- Values at one add. -/
theorem isValueAtOne_add {W : GradedSpace.{0}} {F G : List W.Point → StateRing}
    {F' G' : List W.Point → LaurentSeries ℂ} (h : IsValueAtOne F F') (h' : IsValueAtOne G G') :
    IsValueAtOne (F + G) (F' + G') := by
  intro l e
  obtain ⟨hf, hv⟩ := h l e
  obtain ⟨hf', hv'⟩ := h' l e
  refine ⟨(hf.union hf').subset fun K hK => ?_, ?_⟩
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hK (by simp [hc.1, hc.2])
  · simp only [Pi.add_apply, map_add, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, hv, hv']
    exact (finsum_add_distrib hf hf').symm

/-- The image is unique. -/
theorem isFormalImage_unique {W : GradedSpace.{0}}
    {T : (List W.Point → StateRing) → List W.Point → StateRing}
    {F F' F'' : List W.Point → LaurentSeries ℂ} (h : IsFormalImage T F F')
    (h' : IsFormalImage T F F'') : F' = F'' := by
  funext l
  ext e
  rw [(h l e).2, (h' l e).2]

/-- One line of variables. -/
abbrev oneLine : GradedSpace.{0} where
  Index := Unit
  space _ := ℝ
  degree _ := 0

/-- The insertion of a variable acts on each list by itself. -/
theorem isFormalImage_insertion (x : oneLine.Point) (F : List oneLine.Point → LaurentSeries ℂ) :
    IsFormalImage (fun G l => G (x :: l)) F fun l => F (x :: l) := by
  intro l e
  have hz : ∀ p : ℤ × ℕ, p ≠ (e, 0) →
      (PowerSeries.coeff p.2 (orderPart F p.1 (x :: l))).coeff e = 0 := by
    rintro ⟨e', K⟩ hp
    simp only [orderPart, constantCoefficient, PowerSeries.coeff_C]
    split_ifs with hK
    · rw [coeff_hbarMonomial, if_neg fun h => hp (by rw [h, hK])]
    · rfl
  refine ⟨(Set.finite_singleton (e, 0)).subset fun p hp => by
    by_contra h
    exact hp (hz p h), ?_⟩
  rw [finsum_eq_single _ (e, 0) hz]
  simp [orderPart, constantCoefficient, coeff_hbarMonomial]

/-- **The vertex numbers may grow with the list**: one vertex for each variable has a value at one,
though on all lists together infinitely many numbers occur. -/
theorem isValueAtOne_length :
    IsValueAtOne (fun l : List oneLine.Point => PowerSeries.X ^ l.length) fun _ => 1 := by
  intro l e
  have hz : ∀ K : ℕ, K ≠ l.length →
      (PowerSeries.coeff K (PowerSeries.X ^ l.length : StateRing)).coeff e = 0 := fun K hK => by
    rw [PowerSeries.coeff_X_pow, if_neg hK]
    rfl
  refine ⟨(Set.finite_singleton l.length).subset fun K hK => by
    by_contra h
    exact hK (hz K h), ?_⟩
  rw [finsum_eq_single _ l.length hz, PowerSeries.coeff_X_pow, if_pos rfl]
  have h1 : (1 : LaurentPolynomial ℂ) = hbarMonomial 1 0 := by simp [hbarMonomial]
  rw [h1, coeff_hbarMonomial, HahnSeries.coeff_one]
  split_ifs with h h' h' <;> first | rfl | exact absurd h.symm h' | exact absurd h'.symm h

/-- **The value depends on the list**: the number of variables, at as many vertices, has itself as
its value. -/
theorem isValueAtOne_length_mul :
    IsValueAtOne (fun l : List oneLine.Point =>
        constantCoefficient (l.length : ℂ) 0 * PowerSeries.X ^ l.length)
      fun l => HahnSeries.single 0 (l.length : ℂ) := by
  intro l e
  have hz : ∀ K : ℕ, (PowerSeries.coeff K
      (constantCoefficient (l.length : ℂ) 0 * PowerSeries.X ^ l.length)).coeff e =
        if K = l.length then (HahnSeries.single 0 (l.length : ℂ)).coeff e else 0 := fun K => by
    rw [constantCoefficient, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with hK
    · by_cases he : 0 = e
      · rw [coeff_hbarMonomial, if_pos he, he, HahnSeries.coeff_single_same]
      · rw [coeff_hbarMonomial, if_neg he, HahnSeries.coeff_single_of_ne (Ne.symm he)]
    · rfl
  refine ⟨(Set.finite_singleton l.length).subset fun K hK => ?_, ?_⟩
  · by_contra h
    exact hK ((hz K).trans (if_neg h))
  · rw [finsum_eq_single _ l.length fun K hK => (hz K).trans (if_neg hK), hz, if_pos rfl]

/-- **So may those of an operator**: one vertex for each variable gives back the functional. -/
theorem isFormalImage_length (F : List oneLine.Point → LaurentSeries ℂ) :
    IsFormalImage (fun G l => PowerSeries.X ^ l.length * G l) F F := by
  intro l e
  have hz : ∀ p : ℤ × ℕ, p ≠ (e, l.length) →
      (PowerSeries.coeff p.2 (PowerSeries.X ^ l.length * orderPart F p.1 l)).coeff e = 0 := by
    rintro ⟨e', K⟩ hp
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hK
    · simp only [orderPart, constantCoefficient, PowerSeries.coeff_C]
      split_ifs with hK'
      · rw [coeff_hbarMonomial, if_neg fun h => hp (Prod.ext h (by omega))]
      · rfl
    · rfl
  refine ⟨(Set.finite_singleton (e, l.length)).subset fun p hp => by
    by_contra h
    exact hp (hz p h), ?_⟩
  rw [finsum_eq_single _ (e, l.length) hz, PowerSeries.coeff_X_pow_mul', if_pos le_rfl]
  simp [orderPart, constantCoefficient, coeff_hbarMonomial]

end FieldTheoryResults.BVBFV.VertexSumSanity

end
