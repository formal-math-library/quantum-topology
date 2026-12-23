import Canon.Lemmas.CobordismProgram.BaseChange.CubeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Lifts of maps of spaces with walls

Let `F` be a subset of a space `S` such that near each point the pair is a retract of an open set
of a Euclidean space and its part in some coordinate hyperplanes: for instance `S` is a family of
manifolds over a simplex and `F` is its part over the faces.  Then a map with cube lifts lifts the
maps of `S`, extending any lift over `F`.

## Main definitions

* `CobordismProgram.BaseChange.HasWalls F`: the condition on `F`.

## Main results

* `CobordismProgram.BaseChange.HasCubeLifts.exists_lift_of_hasWalls`
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CobordismProgram.BaseChange

variable {A B S : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace S]

/-- A union of coordinate hyperplanes is cubical for every grid. -/
theorem isCubical_hyperplanes {M : ℕ} (K : Set (Fin M)) (j : ℕ) :
    IsCubical j {x : Fin M → ℝ | ∃ i ∈ K, x i = 0} := by
  rintro x ⟨i, hi, hx⟩ y hy
  obtain ⟨hl, hr⟩ := hy i
  simp only [hx, zero_mul, Int.floor_zero, Int.ceil_zero, Int.cast_zero] at hl hr
  exact ⟨i, hi, (mul_eq_zero.1 (le_antisymm hr hl)).resolve_right (by positivity)⟩

/-- Near each point the space `S` with its subset `F` is a retract of an open set `O` of a Euclidean
space with its part in the coordinate hyperplanes of the set `K`. -/
def HasWalls (F : Set S) : Prop :=
  ∀ x : S, ∃ (M : ℕ) (K : Set (Fin M)) (W : Set S) (O : Set (Fin M → ℝ)) (e : S → Fin M → ℝ)
    (r : (Fin M → ℝ) → S), IsOpen W ∧ x ∈ W ∧ IsOpen O ∧ ContinuousOn e W ∧ ContinuousOn r O ∧
      (∀ y ∈ W, e y ∈ O ∧ r (e y) = y ∧ (y ∈ F → ∃ i ∈ K, e y i = 0)) ∧
        ∀ z ∈ O, (∃ i ∈ K, z i = 0) → r z ∈ F

variable {p : C(A, B)} {F : Set S} {g : C(S, B)} {g₀ : S → A}

/-- Near a point a lift extends a lift over the walls and a lift over a neighbourhood of the zero
set of a function. -/
theorem HasCubeLifts.exists_lift_near (hp : HasCubeLifts p) (hF : HasWalls F)
    (hg₀ : ContinuousOn g₀ F) (h₀ : ∀ y ∈ F, p (g₀ y) = g y) (x : S) :
    ∃ W : Set S, IsOpen W ∧ x ∈ W ∧ ∀ (N : Set S) (a : S → A) (u : C(S, ℝ)), IsOpen N →
      ContinuousOn a N → (∀ y ∈ N, p (a y) = g y) → (∀ y ∈ N ∩ F, a y = g₀ y) →
        (∀ y, u y = 0 → y ∈ N) → ∃ c : S → A, ContinuousOn c W ∧ (∀ y ∈ W, p (c y) = g y) ∧
          (∀ y ∈ W ∩ F, c y = g₀ y) ∧ ∀ y ∈ W, u y = 0 → c y = a y := by
  classical
  obtain ⟨M, K, W, O, e, r, hW, hx, hO, he, hr, hWO, hK⟩ := hF x
  refine ⟨W, hW, hx, fun N a u hN ha haN haF hu ↦ ?_⟩
  let O' : Set (Fin (M + 1) → ℝ) := {z | Fin.tail z ∈ O ∧ (z 0 ≠ 0 ∨ r (Fin.tail z) ∈ N)}
  have htail : Continuous (Fin.tail : (Fin (M + 1) → ℝ) → Fin M → ℝ) :=
    continuous_pi fun i ↦ continuous_apply i.succ
  have hO' : IsOpen O' := by
    have h₁ : IsOpen ({z : Fin (M + 1) → ℝ | Fin.tail z ∈ O} ∩ {z | z 0 ≠ 0}) :=
      (hO.preimage htail).inter (isOpen_ne_fun (continuous_apply 0) continuous_const)
    have h₂ := (hr.isOpen_inter_preimage hO hN).preimage htail
    convert h₁.union h₂ using 1
    ext z
    simp only [O', mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage]
    tauto
  have hrt : ContinuousOn (fun z : Fin (M + 1) → ℝ ↦ r (Fin.tail z)) O' :=
    hr.comp htail.continuousOn fun z hz ↦ hz.1
  let K' : Set (Fin (M + 1)) := insert 0 (Fin.succ '' K)
  have hK' : ∀ z : Fin (M + 1) → ℝ, (∃ i ∈ K', z i = 0) ↔ z 0 = 0 ∨ ∃ i ∈ K, Fin.tail z i = 0 :=
    fun z ↦ by simp [K', Fin.tail]
  let a' (z : Fin (M + 1) → ℝ) : A :=
    if z 0 = 0 then a (r (Fin.tail z)) else g₀ (r (Fin.tail z))
  have ha' : ∀ z ∈ O', ∀ i ∈ K, Fin.tail z i = 0 → a' z = g₀ (r (Fin.tail z)) :=
    fun z hz i hi h ↦ by
      by_cases h' : z 0 = 0
      · exact (if_pos h').trans (haF _ ⟨hz.2.resolve_left (not_not.2 h'), hK _ hz.1 ⟨i, hi, h⟩⟩)
      · exact if_neg h'
  have hcl₀ : IsClosed {z : Fin (M + 1) → ℝ | z 0 = 0} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hcl₁ : IsClosed {z : Fin (M + 1) → ℝ | ∃ i ∈ K, Fin.tail z i = 0} := by
    simp only [ofPred_exists, ← exists_prop]
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦
      isClosed_eq (continuous_apply i.succ) continuous_const
  have hlift : IsLift p (fun z ↦ g (r (Fin.tail z))) ({z | ∃ i ∈ K', z i = 0} ∩ O') a' := by
    refine ⟨?_, fun z ⟨hz₀, hz⟩ ↦ ?_⟩
    · have e : {z | ∃ i ∈ K', z i = 0} ∩ O' = {z | z 0 = 0} ∩ O' ∪
          {z | ∃ i ∈ K, Fin.tail z i = 0} ∩ O' := by
        rw [← union_inter_distrib_right]
        exact congrArg (· ∩ O') (Set.ext hK')
      rw [e]
      refine fun z hz ↦ continuousWithinAt_union.2 ⟨?_, ?_⟩
      · by_cases h : z 0 = 0
        · refine ContinuousWithinAt.congr (f := fun z ↦ a (r (Fin.tail z))) ?_
            (fun y hy ↦ if_pos (show y 0 = 0 from hy.1)) (if_pos h)
          exact (ha.comp (hrt.mono inter_subset_right) fun y hy ↦
            hy.2.2.resolve_left (not_not.2 hy.1)) z ⟨h, (hz.elim And.right And.right)⟩
        · exact continuousWithinAt_of_notMem_closure fun h' ↦
            h (closure_minimal inter_subset_left hcl₀ h')
      · by_cases h : ∃ i ∈ K, Fin.tail z i = 0
        · have hz' : z ∈ O' := hz.elim And.right And.right
          refine ContinuousWithinAt.congr (f := fun z ↦ g₀ (r (Fin.tail z))) ?_
            (fun y hy ↦ ?_) ?_
          · exact (hg₀.comp (hrt.mono inter_subset_right) fun y hy ↦ hK _ hy.2.1 hy.1) z ⟨h, hz'⟩
          · obtain ⟨i, hi, h'⟩ := hy.1
            exact ha' y hy.2 i hi h'
          · obtain ⟨i, hi, h'⟩ := h
            exact ha' z hz' i hi h'
        · exact continuousWithinAt_of_notMem_closure fun h' ↦
            h (closure_minimal inter_subset_left hcl₁ h')
    · rcases (hK' z).1 hz₀ with h | ⟨i, hi, h⟩
      · exact (congrArg p (if_pos h)).trans (haN _ (hz.2.resolve_left (not_not.2 h)))
      · exact (congrArg p (ha' z hz i hi h)).trans (h₀ _ (hK _ hz.1 ⟨i, hi, h⟩))
  obtain ⟨c, hc, hca⟩ := hp.exists_lift_inter (Q := univ) (fun _ _ _ ↦ subset_univ _)
    (isCubical_hyperplanes K') (subset_univ _) hO' (by
      rw [univ_inter]
      exact g.continuous.comp_continuousOn hrt) hlift
  have hE : ContinuousOn (fun y ↦ (Fin.cons (u y) (e y) : Fin (M + 1) → ℝ)) W :=
    u.continuous.continuousOn.finCons he
  have hEO : ∀ y ∈ W, (Fin.cons (u y) (e y) : Fin (M + 1) → ℝ) ∈ O' := fun y hy ↦ by
    refine ⟨(hWO y hy).1, (ne_or_eq (u y) 0).imp id fun h ↦ ?_⟩
    rw [Fin.tail_cons, (hWO y hy).2.1]
    exact hu y h
  have hrE : ∀ y ∈ W, r (Fin.tail (Fin.cons (u y) (e y) : Fin (M + 1) → ℝ)) = y := fun y hy ↦ by
    rw [Fin.tail_cons, (hWO y hy).2.1]
  refine ⟨fun y ↦ c (Fin.cons (u y) (e y)), hc.1.comp hE fun y hy ↦ ⟨trivial, hEO y hy⟩,
    fun y hy ↦ (hc.2 ⟨trivial, hEO y hy⟩).trans (congrArg g (hrE y hy)), fun y ⟨hy, hyF⟩ ↦ ?_,
    fun y hy h ↦ ?_⟩
  · obtain ⟨i, hi, h⟩ := (hWO y hy).2.2 hyF
    have h' : Fin.tail (Fin.cons (u y) (e y) : Fin (M + 1) → ℝ) i = 0 := by
      rwa [Fin.tail_cons]
    refine (hca ⟨(hK' _).2 (.inr ⟨i, hi, h'⟩), hEO y hy⟩).trans ?_
    exact (ha' _ (hEO y hy) i hi h').trans (congrArg g₀ (hrE y hy))
  · refine (hca ⟨(hK' _).2 (.inl h), hEO y hy⟩).trans ?_
    exact (if_pos h).trans (congrArg a (hrE y hy))

/-- **Lifts of maps of spaces with walls.**  A map with cube lifts lifts a map of a space, extending
a lift over its walls. -/
theorem HasCubeLifts.exists_lift_of_hasWalls [RegularSpace S] [SecondCountableTopology S]
    (hp : HasCubeLifts p) (hF : HasWalls F) (hg₀ : ContinuousOn g₀ F)
    (h₀ : ∀ y ∈ F, p (g₀ y) = g y) :
    ∃ c : C(S, A), (∀ y ∈ F, c y = g₀ y) ∧ ∀ y, p (c y) = g y := by
  classical
  rcases isEmpty_or_nonempty S with he | ⟨⟨x₀⟩⟩
  · exact ⟨⟨fun y ↦ isEmptyElim y, continuous_of_discreteTopology⟩, fun y ↦ isEmptyElim y,
      fun y ↦ isEmptyElim y⟩
  choose W hW hxW hstep using hp.exists_lift_near hF hg₀ h₀
  choose C hC hCcl hCW using fun x ↦ exists_mem_nhds_isClosed_subset ((hW x).mem_nhds (hxW x))
  obtain ⟨t, ht, hcov⟩ := countable_cover_nhds_interior hC
  obtain ⟨q, rfl⟩ := ht.exists_eq_range (nonempty_iff_ne_empty.2 fun h ↦ by
    simpa [h] using hcov.symm.subset (mem_univ x₀))
  let D (n : ℕ) : Set S := ⋃ m ∈ Finset.range n, C (q m)
  have hD : ∀ n, IsClosed (D n) := fun n ↦ isClosed_biUnion_finset fun m _ ↦ hCcl _
  let P (n : ℕ) (a : S → A) : Prop := ∃ N, IsOpen N ∧ D n ⊆ N ∧ ContinuousOn a N ∧
    (∀ y ∈ N, p (a y) = g y) ∧ ∀ y ∈ N ∩ F, a y = g₀ y
  have hnext : ∀ n a, P n a → ∃ a', P (n + 1) a' ∧ EqOn a' a (D n) := by
    rintro n a ⟨N, hN, hDN, ha, haN, haF⟩
    obtain ⟨V, hV, hDV, hVN⟩ := normal_exists_closure_subset (hD n) hN hDN
    obtain ⟨u, hu₀, hu₁, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      hN.isClosed_compl (disjoint_compl_right_iff_subset.2 hVN)
    obtain ⟨c, hc, hcp, hcF, hca⟩ := hstep (q n) N a u hN ha haN haF fun y hy ↦
      by_contra fun h ↦ zero_ne_one (hy.symm.trans (hu₁ h))
    have hVc : ∀ y ∈ W (q n), V.piecewise a c y = c y := fun y hy ↦ by
      by_cases h : y ∈ V
      · exact (V.piecewise_eq_of_mem _ _ h).trans (hca y hy (hu₀ (subset_closure h))).symm
      · exact V.piecewise_eq_of_notMem _ _ h
    have hVa : ∀ y ∈ V, V.piecewise a c y = a y := fun y hy ↦ V.piecewise_eq_of_mem _ _ hy
    have hVN' : V ⊆ N := subset_closure.trans hVN
    refine ⟨V.piecewise a c, ⟨V ∪ W (q n), hV.union (hW _), ?_, ?_, ?_, ?_⟩,
      fun y hy ↦ hVa y (hDV hy)⟩
    · refine iUnion₂_subset fun m hm ↦ ?_
      rcases Finset.mem_range_succ_iff.1 hm |>.eq_or_lt with rfl | h
      · exact (hCW _).trans subset_union_right
      · exact ((subset_biUnion_of_mem (u := fun m ↦ C (q m)) (Finset.mem_range.2 h)).trans
          hDV).trans subset_union_left
    · exact ((ha.mono hVN').congr hVa).union_of_isOpen (hc.congr hVc) hV (hW _)
    · rintro y (hy | hy)
      · exact (congrArg p (hVa y hy)).trans (haN y (hVN' hy))
      · exact (congrArg p (hVc y hy)).trans (hcp y hy)
    · rintro y ⟨hy | hy, hyF⟩
      · exact (hVa y hy).trans (haF y ⟨hVN' hy, hyF⟩)
      · exact (hVc y hy).trans (hcF y ⟨hy, hyF⟩)
  choose next hnextP hnextD using hnext
  obtain ⟨a₀⟩ := hp.nonempty (g x₀)
  let seq (n : ℕ) : {a // P n a} := n.rec ⟨fun _ ↦ a₀, ∅, isOpen_empty, by simp [D],
    continuousOn_empty _, fun _ h ↦ h.elim, fun _ h ↦ h.1.elim⟩ fun n a ↦ ⟨_, hnextP n a.1 a.2⟩
  have hmem : ∀ n, C (q n) ⊆ D (n + 1) := fun n ↦
    subset_biUnion_of_mem (u := fun m ↦ C (q m)) (Finset.mem_range.2 n.lt_succ_self)
  have hDm : Monotone D := fun m n h ↦ biUnion_mono (fun i hi ↦
    Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le h)) fun _ _ ↦ subset_rfl
  have hseq : ∀ n m, n ≤ m → EqOn (seq m).1 (seq n).1 (D n) := fun n m h ↦ by
    induction h with
    | refl => exact eqOn_refl _ _
    | step h ih => exact fun y hy ↦ (hnextD _ _ _ (hDm h hy)).trans (ih hy)
  have hex : ∀ y, ∃ n, y ∈ interior (C (q n)) := fun y ↦ by
    simpa using hcov.symm.subset (mem_univ y)
  let c (y : S) : A := (seq (Nat.find (hex y) + 1)).1 y
  have hc : ∀ n, ∀ y ∈ interior (C (q n)), c y = (seq (n + 1)).1 y := fun n y hy ↦
    (hseq _ _ (Nat.succ_le_succ (Nat.find_min' (hex y) hy))
      (hmem _ (interior_subset (Nat.find_spec (hex y))))).symm
  refine ⟨⟨c, continuous_iff_continuousAt.2 fun y ↦ ?_⟩, fun y hy ↦ ?_, fun y ↦ ?_⟩ <;>
    obtain ⟨n, hn⟩ := hex y <;> obtain ⟨N, hN, hDN, ha, haN, haF⟩ := (seq (n + 1)).2 <;>
    have hyN := hDN (hmem n (interior_subset hn))
  · exact (ha.continuousAt (hN.mem_nhds hyN)).congr
      ((isOpen_interior.eventually_mem hn).mono fun z hz ↦ (hc n z hz).symm)
  · exact (hc n y hn).trans (haF y ⟨hyN, hy⟩)
  · exact (congrArg p (hc n y hn)).trans (haN y hyN)

end CobordismProgram.BaseChange
