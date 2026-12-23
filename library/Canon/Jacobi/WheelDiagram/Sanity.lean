import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.Linked
import Canon.Lemmas.QuantumTrace.Classical.TraceSum
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the wheels

* The wheel `w₀` is the unit of the algebra of open diagrams, and `w_n` is the class of a diagram
  with `n` legs and `n` trivalent vertices.
* The weight system of the cross product takes the value `-2 |x|²` on `w₂`, the trace of the
  square of the map `y ↦ x × y`; so `w₂` is not zero.  It is `1` on `w₀` and `0` on `w₃`, over
  every commutative ring; so `w₂` is not a multiple of `w₀`.
* The wheel diagram is its own mirror image, so the wheel does not depend on the side from which
  the planar picture is looked at, and the wheels with an odd number of spokes are zero.
* On the Wilson loop the wheel without spokes is the empty diagram, the wheel with one spoke is
  zero, and the weight system of the cross product takes the values `12` and `-6` on the wheels
  with two and three spokes; the second value changes sign when the rim is run the other way.
* For every number `n ≥ 1` of spokes the weight system of the cross product takes the value
  `tr (ad x)ⁿ`, where `ad x` is the map `y ↦ x × y`, on the open wheel, and the value
  `(-2)ⁿ + 3 (-1)ⁿ + 5` on the closed one.
-/

namespace Jacobi

section wheel

open Diagram

/-- The edge of the wheel with two spokes to which a half-edge belongs: the spokes are `0`, `1`
and the rim edges `2`, `3`. -/
def wheelTwoEdge : HalfEdge (Fin 2) (Fin 2) → Fin 4
  | Sum.inl (v, i) => ![![0, 2, 3], ![1, 3, 2]] v i
  | Sum.inr l => ![0, 1] l

/-- Every edge of the wheel with two spokes has a half-edge. -/
theorem wheelTwoEdge_surjective : Function.Surjective wheelTwoEdge := by decide

/-- Two half-edges of the wheel with two spokes lie on the same edge exactly when they are equal
or partners. -/
theorem wheelTwoEdge_eq_iff : ∀ x y : HalfEdge (Fin 2) (Fin 2),
    wheelTwoEdge x = wheelTwoEdge y ↔ y = x ∨ y = (wheelGraph 2).pair x := by decide

/-- The integral state sum of the wheel with two spokes on the Wilson loop. -/
theorem so3Sum_so3Loop_wheelDiagram_two :
    (wheelDiagram 2).so3Sum (fun _ => so3Loop ℤ) = 12 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ (wheelDiagram 2) wheelTwoEdge wheelTwoEdge_surjective
    wheelTwoEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The weight system of the cross product on the closed wheel with two spokes. -/
theorem so3Closed_wheelDiagram_two (R : Type*) [CommRing R] :
    so3Closed R (TangleSpace.of R _ (wheelDiagram 2)) = 12 := by
  rw [so3Closed_of_intCast, so3Sum_so3Loop_wheelDiagram_two]
  norm_num

/-- The state sum of the graph of the wheel with two spokes, for given colours of its legs. -/
theorem stateSum_epsilonInt_wheelGraph_two : ∀ c : Fin 2 → Fin 3,
    (wheelGraph 2).stateSum epsilonInt c = if c 0 = c 1 then -2 else 0 := by
  intro c
  rw [stateSum_eq_sum_comp epsilonInt (wheelGraph 2) c wheelTwoEdge wheelTwoEdge_surjective
    wheelTwoEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  revert c
  decide

/-- The weight system of the cross product on the open wheel with two spokes, evaluated on a
vector: `-2` times the square of its length. -/
theorem so3Open_wheelDiagram_two (R : Type*) [CommRing R] (x : Fin 3 → R) :
    so3Open R x (TangleSpace.of R _ (wheelDiagram 2)) = -2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [so3Open_of_intCast]
  show ∑ c : Fin 2 → Fin 3, (((wheelGraph 2).stateSum epsilonInt c : ℤ) : R) *
    ((List.finRange 2).map fun l => x (c l)).prod = _
  simp only [stateSum_epsilonInt_wheelGraph_two, sum_fin_succ_fun, sum_fin_zero_fun,
    Fin.sum_univ_three]
  simp [List.finRange_succ]
  ring

/-- The edge of the wheel with three spokes to which a half-edge belongs: the spokes are `0`, `1`,
`2` and the rim edges `3`, `4`, `5`. -/
def wheelThreeEdge : HalfEdge (Fin 3) (Fin 3) → Fin 6
  | Sum.inl (v, i) => ![![0, 3, 5], ![1, 4, 3], ![2, 5, 4]] v i
  | Sum.inr l => ![0, 1, 2] l

/-- Every edge of the wheel with three spokes has a half-edge. -/
theorem wheelThreeEdge_surjective : Function.Surjective wheelThreeEdge := by decide

/-- Two half-edges of the wheel with three spokes lie on the same edge exactly when they are
equal or partners. -/
theorem wheelThreeEdge_eq_iff : ∀ x y : HalfEdge (Fin 3) (Fin 3),
    wheelThreeEdge x = wheelThreeEdge y ↔ y = x ∨ y = (wheelGraph 3).pair x := by decide

/-- The integral state sum of the wheel with three spokes on the Wilson loop. -/
theorem so3Sum_so3Loop_wheelDiagram_three :
    (wheelDiagram 3).so3Sum (fun _ => so3Loop ℤ) = -6 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ (wheelDiagram 3) wheelThreeEdge wheelThreeEdge_surjective
    wheelThreeEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide +kernel

/-- The weight system of the cross product on the closed wheel with three spokes. -/
theorem so3Closed_wheelDiagram_three (R : Type*) [CommRing R] :
    so3Closed R (TangleSpace.of R _ (wheelDiagram 3)) = -6 := by
  rw [so3Closed_of_intCast, so3Sum_so3Loop_wheelDiagram_three]
  norm_num

/-- The state sum of the graph of the wheel with three spokes, for given colours of its legs:
minus the alternating tensor of the three colours. -/
theorem stateSum_epsilonInt_wheelGraph_three : ∀ c : Fin 3 → Fin 3,
    (wheelGraph 3).stateSum epsilonInt c = - epsilonInt (c 0) (c 1) (c 2) := by
  intro c
  rw [stateSum_eq_sum_comp epsilonInt (wheelGraph 3) c wheelThreeEdge wheelThreeEdge_surjective
    wheelThreeEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  revert c
  decide +kernel

end wheel

namespace WheelSanity

/-- The wheel without spokes is the empty diagram, the unit of the algebra of open diagrams. -/
theorem wheel_zero (k : Type*) [CommRing k] [Invertible (2 : k)] : wheel k 0 = 1 :=
  TangleSpace.of_iso (D := TangleDiagram.empty Unit) (E := wheelDiagram 0)
    (TangleDiagram.Iso.of_pair (Equiv.equivEmpty (Fin 0)).symm (Equiv.equivEmpty (Fin 0)).symm
      (fun x => by rcases x with ⟨v, _⟩ | l <;> contradiction)
      (fun _ => List.Perm.refl _))

/-- The wheel with `n` spokes is the class of a diagram with `n` trivalent vertices and `n`
legs. -/
theorem wheel_mem_balancedPart (k : Type*) [CommRing k] (n : ℕ) :
    wheel k n ∈ Submodule.span k {x | ∃ C : TangleDiagram Unit,
      Fintype.card C.V = n ∧ Fintype.card C.L = n ∧ x = TangleSpace.of k _ C} :=
  Submodule.subset_span ⟨wheelDiagram n, Fintype.card_fin n, Fintype.card_fin n, rfl⟩

/-- The weight system of the cross product takes the value `-2 |x|²` on the wheel with two
spokes. -/
theorem so3Open_wheel_two (k : Type*) [CommRing k] (x : Fin 3 → k) :
    so3Open k x (wheel k 2) = -2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
  so3Open_wheelDiagram_two k x

/-- The wheel with two spokes is not zero. -/
theorem wheel_two_ne_zero (k : Type*) [Field k] [CharZero k] : wheel k 2 ≠ 0 := by
  intro h
  have h2 := so3Open_wheel_two k ![1, 0, 0]
  rw [h, map_zero] at h2
  simp at h2

theorem finRotate_rev_finRotate (n : ℕ) (i : Fin n) :
    finRotate n (Fin.rev (finRotate n i)) = Fin.rev i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [finRotate_apply, finRotate_apply]
    by_cases h : i = Fin.last m
    · subst h
      rw [Fin.last_add_one, Fin.rev_zero, Fin.last_add_one, Fin.rev_last]
    · have hi : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) h
      have hi' : (i : ℕ) < m := hi
      have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = i + 1 := Fin.val_add_one_of_lt hi
      have h2 : Fin.rev (i + 1) < Fin.last m := by
        rw [Fin.lt_def, Fin.val_rev, h1, Fin.val_last]
        omega
      apply Fin.ext
      rw [Fin.val_add_one_of_lt h2, Fin.val_rev, Fin.val_rev, h1]
      omega

theorem rev_finRotate (n : ℕ) (i : Fin n) :
    Fin.rev (finRotate n i) = (finRotate n).symm (Fin.rev i) := by
  rw [Equiv.eq_symm_apply]
  exact finRotate_rev_finRotate n i

theorem rev_finRotate_symm (n : ℕ) (i : Fin n) :
    Fin.rev ((finRotate n).symm i) = finRotate n (Fin.rev i) := by
  have h := rev_finRotate n ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply, Equiv.eq_symm_apply] at h
  exact h.symm

/-- The wheel diagram is its own mirror image: turning the rim over, so that the vertex `i`
takes the place of the vertex `n - 1 - i`, reverses the cyclic order at every vertex. -/
theorem iso_mirror_wheelDiagram (n : ℕ) :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) (wheelDiagram n)
      (wheelDiagram n).mirror := by
  refine TangleDiagram.Iso.of_pair (Fin.revPerm : Equiv.Perm (Fin n))
    (Fin.revPerm : Equiv.Perm (Fin n)) ?_ ?_
  · rintro (⟨i, j⟩ | i)
    · refine (TangleDiagram.mirror_pair_inl (wheelDiagram n) (Fin.rev i) j).trans ?_
      fin_cases j
      · exact (wheelDiagram n).flipPerm_inr _ _
      · refine ((wheelDiagram n).flipPerm_univ_inl ((finRotate n).symm (Fin.rev i)) 1).trans ?_
        exact congrArg (fun v => Sum.inl (v, (2 : Fin 3))) (rev_finRotate n i).symm
      · refine ((wheelDiagram n).flipPerm_univ_inl (finRotate n (Fin.rev i)) 2).trans ?_
        exact congrArg (fun v => Sum.inl (v, (1 : Fin 3))) (rev_finRotate_symm n i).symm
    · refine (TangleDiagram.mirror_pair_inr (wheelDiagram n) (Fin.rev i)).trans ?_
      exact (wheelDiagram n).flipPerm_univ_inl (Fin.rev i) 0
  · intro s
    exact (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      ((List.nodup_finRange n).map Fin.rev_injective)).mpr fun a =>
        ⟨fun _ => List.mem_map.mpr ⟨Fin.rev a, List.mem_finRange _, Fin.rev_rev a⟩,
          fun _ => List.mem_finRange a⟩

/-- The wheel does not depend on the orientation chosen for the planar picture: with the cyclic
order reversed at every vertex the diagram has the same class. -/
theorem of_mirror_wheelDiagram (k : Type*) [CommRing k] (n : ℕ) :
    TangleSpace.of k _ (wheelDiagram n).mirror = wheel k n :=
  TangleSpace.of_iso (iso_mirror_wheelDiagram n)

/-- The wheels with an odd number of spokes are zero: turned over, such a wheel is itself with
the cyclic order reversed at an odd number of vertices, hence its own negative. -/
theorem wheel_of_odd (k : Type*) [CommRing k] [Invertible (2 : k)] {n : ℕ} (hn : Odd n) :
    wheel k n = 0 := by
  have h : wheel k n = - wheel k n := by
    have h1 := TangleSpace.of_iso (k := k) (iso_mirror_wheelDiagram n)
    rw [TangleSpace.of_mirror, show Fintype.card (wheelDiagram n).V = n from Fintype.card_fin n,
      hn.neg_one_pow, neg_smul, one_smul] at h1
    exact h1.symm
  have h2 : (2 : k) • wheel k n = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  have := congrArg (fun x => (⅟(2 : k)) • x) h2
  simpa [smul_smul] using this

/-- The weight system of the cross product takes the value `1` on the wheel without spokes. -/
theorem so3Open_wheel_zero (k : Type*) [CommRing k] (x : Fin 3 → k) :
    so3Open k x (wheel k 0) = 1 := by
  show so3Open k x (TangleSpace.of k _ (wheelDiagram 0)) = 1
  rw [so3Open_of_intCast]
  show ∑ c : Fin 0 → Fin 3, (((wheelGraph 0).stateSum epsilonInt c : ℤ) : k) *
    ((List.finRange 0).map fun l => x (c l)).prod = _
  rw [Diagram.sum_fin_zero_fun]
  have h : (wheelGraph 0).stateSum epsilonInt (Fin.elim0 : Fin 0 → Fin 3) = 1 := by
    decide
  rw [h]
  simp

/-- The weight system of the cross product vanishes on the wheel with three spokes, over every
commutative ring: its value on a vector `x` is the alternating sum of the products
`x a * x b * x c` over the permutations `a, b, c` of the three coordinates. -/
theorem so3Open_wheel_three (k : Type*) [CommRing k] (x : Fin 3 → k) :
    so3Open k x (wheel k 3) = 0 := by
  show so3Open k x (TangleSpace.of k _ (wheelDiagram 3)) = 0
  rw [so3Open_of_intCast]
  show ∑ c : Fin 3 → Fin 3, (((wheelGraph 3).stateSum epsilonInt c : ℤ) : k) *
    ((List.finRange 3).map fun l => x (c l)).prod = _
  have hsum : ∀ F : (Fin 3 → Fin 3) → k, ∑ c, F c = ∑ a, ∑ b, ∑ d, F ![a, b, d] := fun F => by
    simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
    rfl
  have hl : List.finRange 3 = [0, 1, 2] := by decide
  have e : ∀ a b c : Fin 3, epsilonInt a b c =
      if a = 0 ∧ b = 1 ∧ c = 2 ∨ a = 1 ∧ b = 2 ∧ c = 0 ∨ a = 2 ∧ b = 0 ∧ c = 1 then 1
      else if a = 0 ∧ b = 2 ∧ c = 1 ∨ a = 2 ∧ b = 1 ∧ c = 0 ∨ a = 1 ∧ b = 0 ∧ c = 2 then -1
      else 0 := by decide
  rw [hsum]
  simp only [stateSum_epsilonInt_wheelGraph_three, Fin.sum_univ_three, hl]
  simp [e]
  ring

/-- The wheel with two spokes is not a multiple of the wheel without spokes: the weight system
of the cross product is constant on the second and not on the first. -/
theorem wheel_two_ne_smul_wheel_zero (k : Type*) [Field k] [CharZero k] (c : k) :
    wheel k 2 ≠ c • wheel k 0 := by
  intro h
  have h0 := congrArg (so3Open k 0) h
  rw [so3Open_wheel_two, map_smul, so3Open_wheel_zero] at h0
  have hc : c = 0 := by simpa using h0.symm
  rw [hc, zero_smul] at h
  exact wheel_two_ne_zero k h

/-- On the Wilson loop the wheel without spokes is the empty diagram. -/
theorem closedWheel_zero (k : Type*) [CommRing k] :
    closedWheel k 0 = TangleSpace.of k _ (TangleDiagram.empty Unit) :=
  TangleSpace.of_iso (D := TangleDiagram.empty Unit) (E := wheelDiagram 0)
    (TangleDiagram.Iso.of_pair (Equiv.equivEmpty (Fin 0)).symm (Equiv.equivEmpty (Fin 0)).symm
      (fun x => by rcases x with ⟨v, _⟩ | l <;> contradiction)
      (fun _ => SiteKind.SameLegs.of_eq _ rfl))

/-- The closed wheel without spokes, the empty diagram, is not zero. -/
theorem closedWheel_zero_ne_zero : closedWheel ℚ 0 ≠ 0 :=
  TangleSpace.of_ne_zero_of_card_eq_zero ℚ _ (wheelDiagram 0) (Fintype.card_fin 0)

/-- The closed wheel with one spoke is zero: its rim is a loop at the only vertex, and exchanging
the two ends of the loop does not change the diagram. -/
theorem closedWheel_one : closedWheel ℚ 1 = 0 := by
  have hiso : TangleDiagram.Iso (fun _ : Unit => SiteKind.circle) (wheelDiagram 1)
      ((wheelDiagram 1).swapSlots (0 : Fin 1) 1 2) :=
    TangleDiagram.Iso.of_pair (D := wheelDiagram 1)
      (E := (wheelDiagram 1).swapSlots (0 : Fin 1) 1 2) (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1))
      (by decide) (fun _ => SiteKind.SameLegs.of_eq _ rfl)
  have h1 := TangleSpace.of_iso (k := ℚ) hiso
  have h2 := TangleSpace.of_swapSlots (k := ℚ) (κ := fun _ : Unit => SiteKind.circle)
    (wheelDiagram 1) (0 : Fin 1) (i := 1) (j := 2) (by decide)
  have h3 : closedWheel ℚ 1 = - closedWheel ℚ 1 := h1.symm.trans h2
  have h4 : (2 : ℚ) • closedWheel ℚ 1 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h3]
    exact neg_add_cancel _
  have h5 := congrArg (fun x => (2 : ℚ)⁻¹ • x) h4
  simpa [smul_smul] using h5

/-- The weight system of the cross product takes the value `12` on the closed wheel with two
spokes. -/
theorem so3Closed_closedWheel_two : so3Closed ℚ (closedWheel ℚ 2) = 12 :=
  so3Closed_wheelDiagram_two ℚ

/-- The weight system of the cross product takes the value `-6` on the closed wheel with three
spokes. With the rim run the other way, which reverses the orientation of the three vertices,
the value would be `6`: this value sees the orientation of the wheels with an odd number of
spokes. -/
theorem so3Closed_closedWheel_three : so3Closed ℚ (closedWheel ℚ 3) = -6 :=
  so3Closed_wheelDiagram_three ℚ

/-- The closed wheel with two spokes is not zero. -/
theorem closedWheel_two_ne_zero : closedWheel ℚ 2 ≠ 0 := by
  intro h
  have h1 := so3Closed_closedWheel_two
  rw [h, map_zero] at h1
  norm_num at h1

/-- On the Wilson loop the wheel with three spokes is not zero, although the open wheel with
three spokes is. -/
theorem closedWheel_three_ne_zero : closedWheel ℚ 3 ≠ 0 := by
  intro h
  have h1 := so3Closed_closedWheel_three
  rw [h, map_zero] at h1
  norm_num at h1

/-- The rim of the wheel joins every vertex to the first one. -/
theorem wheelGraph_linked_zero (n : ℕ) (i : Fin (n + 1)) :
    (wheelGraph (n + 1)).Linked (Sum.inl 0) (Sum.inl i) := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact Diagram.Linked.refl _ _
  | succ m ih =>
    refine (ih (by omega)).trans ?_
    have h := (wheelGraph (n + 1)).linked_pair (Sum.inl (⟨m, by omega⟩, 1))
    have e : (wheelGraph (n + 1)).pair (Sum.inl (⟨m, by omega⟩, 1)) =
        Sum.inl (⟨m + 1, hm⟩, 2) := by
      change wheelFun (n + 1) (Sum.inl (⟨m, by omega⟩, 1)) = _
      have hr : finRotate (n + 1) ⟨m, by omega⟩ = ⟨m + 1, hm⟩ :=
        finRotate_of_lt (by omega)
      simp [wheelFun, hr]
    rw [e] at h
    exact h

/-- The graph of a wheel with at least one spoke is connected. -/
theorem wheelGraph_connected (n : ℕ) : (wheelGraph (n + 1)).Connected := by
  have key : ∀ a : Fin (n + 1) ⊕ Fin (n + 1), (wheelGraph (n + 1)).Linked (Sum.inl 0) a := by
    rintro (i | i)
    · exact wheelGraph_linked_zero n i
    · refine (wheelGraph_linked_zero n i).trans ?_
      exact ((wheelGraph (n + 1)).linked_pair (Sum.inr i)).symm
  exact ⟨⟨Sum.inl 0⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The wheel with `n` spokes has degree `n`. -/
theorem wheelDiagram_degree (n : ℕ) : (wheelDiagram n).degree = n := by
  change (Fintype.card (Fin n) + Fintype.card (Fin n)) / 2 = n
  rw [Fintype.card_fin]
  omega

/-- The wheel with `n` spokes has `n` legs. -/
theorem wheelDiagram_numLegs (n : ℕ) : (wheelDiagram n).numLegs () = n :=
  List.length_finRange

/-- The closed wheel with `n ≥ 1` spokes is the class of a connected diagram of degree `n` with
`n` legs on the Wilson loop. -/
theorem closedWheel_mem_span_connected (k : Type*) [CommRing k] (n : ℕ) :
    closedWheel k (n + 1) ∈ Submodule.span k {x | ∃ D : TangleDiagram Unit,
      D.graph.Connected ∧ D.degree = n + 1 ∧ D.numLegs () = n + 1 ∧
        x = TangleSpace.of k (fun _ : Unit => SiteKind.circle) D} :=
  Submodule.subset_span ⟨wheelDiagram (n + 1), wheelGraph_connected n, wheelDiagram_degree _,
    wheelDiagram_numLegs _, rfl⟩

/-- The closed wheel with `n` spokes has degree `n`. -/
theorem closedWheel_mem_degreePart (k : Type*) [CommRing k] (n : ℕ) :
    closedWheel k n ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n := by
  have h := TangleSpace.of_mem_degreePart k (fun _ : Unit => SiteKind.circle) (wheelDiagram n)
  rwa [wheelDiagram_degree] at h

/-! ### The weight system of the cross product on every wheel -/

/-- The edge of a wheel to which a half-edge belongs: a spoke, or a rim edge, named by the vertex
at which it arrives. -/
def wheelEdge (n : ℕ) : HalfEdge (Fin n) (Fin n) → Fin n ⊕ Fin n
  | Sum.inl (i, j) =>
    if j = 0 then Sum.inl i else if j = 1 then Sum.inr (finRotate n i) else Sum.inr i
  | Sum.inr i => Sum.inl i

/-- Every edge of a wheel has a half-edge. -/
theorem wheelEdge_surjective (n : ℕ) : Function.Surjective (wheelEdge n) := by
  rintro (i | i)
  · exact ⟨Sum.inr i, rfl⟩
  · exact ⟨Sum.inl (i, 2), rfl⟩

/-- Two half-edges of a wheel lie on the same edge exactly when they are equal or partners. -/
theorem wheelEdge_eq_iff (n : ℕ) (x y : HalfEdge (Fin n) (Fin n)) :
    wheelEdge n x = wheelEdge n y ↔ y = x ∨ y = (wheelGraph n).pair x := by
  change _ ↔ _ ∨ y = wheelFun n x
  rcases x with ⟨a, i⟩ | a <;> rcases y with ⟨b, j⟩ | b
  · have : NeZero n := NeZero.of_pos a.pos
    fin_cases i <;> fin_cases j <;> simp [wheelEdge, wheelFun, eq_sub_iff_add_eq] <;> grind
  · fin_cases i <;> (simp [wheelEdge, wheelFun]; try grind)
  · fin_cases j <;> (simp [wheelEdge, wheelFun]; try grind)
  · simp [wheelEdge, wheelFun]
    grind

/-- The state sum of a wheel: for given colours of the spokes the sum over the colours of the rim
is a cyclic product of matrices of the cross product. -/
theorem so3Sum_wheelDiagram {k : Type*} [CommRing k] (n : ℕ) (φ : List (Fin 3) → k) :
    (wheelDiagram (n + 1)).so3Sum (fun _ => φ) = ∑ c : Fin (n + 1) → Fin 3,
      (∑ e : Fin (n + 1) → Fin 3, ∏ i, (-so3Matrix k (c i)) (e i) (e (i + 1))) *
        φ (List.ofFn c) := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ (wheelEdge (n + 1)) (wheelEdge_surjective _)
      (wheelEdge_eq_iff _),
    ← (Equiv.sumArrowEquivProdArrow (Fin (n + 1)) (Fin (n + 1)) (Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_unique, Diagram.vertexProd, List.ofFn_eq_map]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun (i : Fin (n + 1)) _ => ?_) rfl
  have h := epsilon_swap23 k (c i) (e i) (e (i + 1))
  rw [← finRotate_apply] at h ⊢
  exact h

/-- The matrix of the map `y ↦ x × y`. -/
theorem crossProduct_eq_toLin' {k : Type*} [CommRing k] (x : Fin 3 → k) :
    crossProduct x = Matrix.toLin' (∑ a, x a • -so3Matrix k a) := by
  have hε : epsilonInt = fun a b d => (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b d : ℤ) :=
    by decide
  refine LinearMap.ext fun y => funext fun i => ?_
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, so3Matrix, epsilon, hε,
      sub_eq_add_neg, add_comm]

/-- The weight system of the cross product takes the value `tr (ad x)ⁿ`, where `ad x` is the map
`y ↦ x × y`, on the wheel with `n ≥ 1` spokes. -/
theorem so3Open_wheel (k : Type*) [CommRing k] {n : ℕ} (hn : 0 < n) (x : Fin 3 → k) :
    so3Open k x (wheel k n) = LinearMap.trace k (Fin 3 → k) (crossProduct x ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : (∑ a, x a • -so3Matrix k a) ^ (m + 1) =
      (List.ofFn fun _ : Fin (m + 1) => ∑ a, x a • -so3Matrix k a).prod := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [wheel, so3Open_of, so3Sum_wheelDiagram m fun l => (l.map x).prod, crossProduct_eq_toLin',
    ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, h, Matrix.trace_list_prod_ofFn]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_univ_sum,
    Fintype.piFinset_univ, List.map_ofFn, List.prod_ofFn, Finset.sum_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- One spoke between the rim and the Wilson loop, as a matrix on pairs of colours. -/
def spokeMatrix : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  Matrix.of fun p q => ∑ a, (-so3Matrix ℤ a) p.1 q.1 * so3Matrix ℤ a p.2 q.2

/-- The matrix of a spoke has the eigenvalues `-2`, `-1` and `1` with multiplicities `1`, `3` and
`5`. -/
theorem trace_spokeMatrix_pow : ∀ n : ℕ, (spokeMatrix ^ n).trace = (-2) ^ n + 3 * (-1) ^ n + 5
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide +kernel
  | n + 3 => by
    have h : spokeMatrix ^ 3 = -(2 : ℤ) • spokeMatrix ^ 2 + spokeMatrix + (2 : ℤ) • 1 := by
      decide +kernel
    rw [pow_add, h, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_add, ← pow_succ,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_spokeMatrix_pow (n + 2), trace_spokeMatrix_pow (n + 1), trace_spokeMatrix_pow n]
    simp only [smul_eq_mul]
    ring

/-- The weight system of the cross product takes the value `(-2)ⁿ + 3 (-1)ⁿ + 5` on the closed
wheel with `n ≥ 1` spokes. -/
theorem so3Closed_closedWheel (k : Type*) [CommRing k] {n : ℕ} (hn : 0 < n) :
    so3Closed k (closedWheel k n) = (-2) ^ n + 3 * (-1) ^ n + 5 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : (wheelDiagram (m + 1)).so3Sum (fun _ => so3Loop ℤ) = (spokeMatrix ^ (m + 1)).trace := by
    have h : spokeMatrix ^ (m + 1) = (List.ofFn fun _ : Fin (m + 1) => spokeMatrix).prod := by
      rw [List.ofFn_const, List.prod_replicate]
    rw [so3Sum_wheelDiagram, h, Matrix.trace_list_prod_ofFn, ← (Equiv.arrowProdEquivProdArrow
      (Fin (m + 1)) (fun _ => Fin 3) (fun _ => Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [so3Loop, List.map_ofFn, Matrix.trace_list_prod_ofFn, spokeMatrix, Matrix.of_apply,
      Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum,
      ← Finset.prod_mul_distrib]
    exact (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_comm))
  rw [closedWheel, so3Closed_of_intCast, h, trace_spokeMatrix_pow]
  push_cast
  rfl

end WheelSanity

end Jacobi
