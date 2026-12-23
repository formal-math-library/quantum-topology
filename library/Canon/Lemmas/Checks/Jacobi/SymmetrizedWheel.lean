/-
The wheel with four spokes, its legs placed on the circle in all orders.
-/
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.ChordDiagram.ReducedDegreeFour
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The symmetrization of the wheel with four spokes

Section 5.7 of the book of Chmutov, Duzhin and Mostovoy computes the value of the symmetrization
map `χ` on an open diagram with four legs, the wheel with four spokes. Of the 24 orders of the legs
on the circle 8 give the plane wheel and 16 the wheel with two neighbouring spokes exchanged. An
exercise asks for the value in terms of chord diagrams.

By STU a wheel with `n` spokes on the circle is a signed sum of `2 ^ n` chord diagrams: the two rim
edges at the foot of every spoke stand there in one order, minus the other. For `n = 4` the diagrams
are compared in the basis of the chord diagrams with four chords.

## Main results

* `Checks.SymmetrizedWheel.placedWheel_eq_ofChordSpace`: a wheel on the circle in terms of chord
  diagrams.
* `Checks.SymmetrizedWheel.component_completedSymmetrization_wheel`: `χ(w₄)` is one third of the
  plane wheel and two thirds of the other one.
* `Checks.SymmetrizedWheel.closedWheel_ne_crossedWheel`: these two are different.
* `Checks.SymmetrizedWheel.toReduced_eq`: `χ(w₄)` in terms of unframed chord diagrams, the answer
  of the exercise.
-/

noncomputable section

open ChordDiagram Jacobi

namespace Checks.SymmetrizedWheel

section Rim

variable {n : ℕ}

/-- The Gauss codes, with signs, of the chord diagrams that make up a wheel on the circle whose
spokes end there in the order `l`: at the foot of every spoke `i` stand the ends of the rim edges
`i - 1` and `i`, in this order or, with a minus sign, in the other order. -/
def rimCodes : List (Fin n) → List (ℤ × List ℕ)
  | [] => [(1, [])]
  | i :: l => (rimCodes l).map (fun p => (p.1, ((finRotate n).symm i : ℕ) :: (i : ℕ) :: p.2)) ++
      (rimCodes l).map fun p => (-p.1, (i : ℕ) :: ((finRotate n).symm i : ℕ) :: p.2)

/-- The name of the rim edge through a half-edge: the vertex at which it begins. -/
def rimName : HalfEdge (Fin n) (Fin n) → ℕ
  | Sum.inl (v, i) => if i = 1 then v else (finRotate n).symm v
  | Sum.inr l => l

/-- The half-edges of the rim. -/
def IsRim (x : HalfEdge (Fin n) (Fin n)) : Prop := ∃ v i, i ≠ 0 ∧ x = Sum.inl (v, i)

/-- Two half-edges of the rim have the same name exactly when they lie on one edge. -/
theorem rimName_eq_iff {x y : HalfEdge (Fin n) (Fin n)} (hx : IsRim x) (hy : IsRim y) :
    rimName x = rimName y ↔ y = x ∨ y = (wheelGraph n).pair x := by
  obtain ⟨v, i, hi, rfl⟩ := hx
  obtain ⟨w, j, hj, rfl⟩ := hy
  change _ ↔ _ ∨ Sum.inl (w, j) = wheelFun n (Sum.inl (v, i))
  unfold rimName wheelFun
  generalize finRotate n = r
  fin_cases i <;> fin_cases j <;>
    simp_all [Fin.val_inj, Equiv.eq_symm_apply, eq_comm]

variable (k : Type*) [CommRing k]

/-- The value of the state in which the spokes in the list `l` are still to be resolved. -/
theorem resolve_wheelGraph (l : List (Fin n)) (A : List (HalfEdge (Fin n) (Fin n)))
    (hA : ∀ x ∈ A, IsRim x) (hS : (wheelGraph n).IsState l.toFinset (A ++ l.map Sum.inr)) :
    (wheelGraph n).resolve k l.toFinset (A ++ l.map Sum.inr) =
      ((rimCodes l).map fun p => p.1 • Space.ofWords k fun _ => A.map rimName ++ p.2).sum := by
  induction l generalizing A with
  | nil =>
    simp only [List.toFinset_nil, List.map_nil, List.append_nil, rimCodes, List.map_cons,
      List.sum_cons, List.sum_nil, add_zero, one_smul, Diagram.resolve_empty]
    exact ((wheelGraph n).chordWord_eq k fun x hx y hy =>
      rimName_eq_iff (hA x hx) (hA y hy)).symm
  | cons i l ih =>
    have hnd := List.nodup_middle.mp (show (A ++ Sum.inr i :: l.map Sum.inr).Nodup from hS.nodup)
    have hi : (Sum.inr i : HalfEdge (Fin n) (Fin n)) ∉ A ++ l.map Sum.inr := hnd.notMem
    rw [List.mem_append, not_or] at hi
    have hs : (wheelGraph n).IsSite (i :: l).toFinset (A ++ (i :: l).map Sum.inr) (i, 0) :=
      ⟨by simp, List.mem_append_right _ List.mem_cons_self⟩
    have he : (i :: l).toFinset.erase i = l.toFinset := by
      rw [List.toFinset_cons, Finset.erase_insert]
      exact fun h => hi.2 (List.mem_map_of_mem (List.mem_toFinset.mp h))
    have hr (E : List (HalfEdge (Fin n) (Fin n))) :
        replaceEnd ((wheelGraph n).pair (Sum.inl (i, 0))) E (A ++ (i :: l).map Sum.inr) =
          A ++ E ++ l.map Sum.inr := replaceEnd_eq_append E hi.1 hi.2
    have h1 := hS.resolve hs
    have h2 := hS.resolve_reverse hs
    rw [Diagram.resolve_eq_resolveAt hS hs, Diagram.resolveAt]
    rw [hr] at h1 h2
    rw [hr, hr]
    simp only [he] at h1 h2 ⊢
    have hE (E : List (HalfEdge (Fin n) (Fin n))) (hE : ∀ x ∈ E, IsRim x) : ∀ x ∈ A ++ E, IsRim x :=
      fun x hx => (List.mem_append.mp hx).elim (hA x) (hE x)
    rw [ih _ (hE _ ?_) h1, ih _ (hE _ ?_) h2]
    · simp only [rimCodes, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        neg_smul, sub_eq_add_neg, List.sum_neg, List.append_assoc]
      rfl
    · simp [IsRim]
    · simp [IsRim]

/-- Resolving the vertices of a closed diagram by STU relations does not change its class. -/
theorem ofChordSpace_chordClass (D : TangleDiagram Unit) :
    ofChordSpace k (D.chordClass k) = TangleSpace.of k _ D := by
  let ρ : ClosedSpace k →ₗ[k] ChordDiagram.Space k 1 :=
    TangleSpace.lift (fun D => D.chordClass k) (fun _ _ h => TangleDiagram.chordClass_iso h)
      (fun D v _ _ h => TangleDiagram.chordClass_swapSlots D v h)
      (fun D _ _ h hvw => TangleDiagram.chordClass_ihx D h hvw)
      (fun D _ _ _ _ _ hpq _ hl => TangleDiagram.chordClass_fuse D hpq hl)
      (fun _ _ _ h _ => by simp at h)
  have hρ : ρ.comp (ofChordSpace k) = LinearMap.id := by
    refine ChordDiagram.Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    change ρ (ofChordSpace k (ChordDiagram.Space.of k _)) = ChordDiagram.Space.of k _
    rw [ofChordSpace_of_mk k hw, TangleSpace.lift_of, TangleDiagram.chordClass_chordTangle,
      ← ChordDiagram.Space.ofWords_of_isCode k hw]
    congr 1
    funext c
    rw [Subsingleton.elim c 0]
  obtain ⟨x, hx⟩ := (ofChordSpace_bijective k).2 (TangleSpace.of k _ D)
  have h1 : ρ (TangleSpace.of k _ D) = D.chordClass k := TangleSpace.lift_of _ _ _ _ _ _ D
  rw [← h1, ← hx, ← LinearMap.comp_apply ρ, hρ, LinearMap.id_apply]

/-- The wheel with `n` spokes placed on the circle, its spokes ending there in the order `l`. -/
def placedWheel (l : List (Fin n)) : ClosedSpace k :=
  TangleSpace.of k _ ((wheelDiagram n).setLegs () l)

/-- A wheel on the circle is a combination of chord diagrams. -/
theorem placedWheel_eq_ofChordSpace {l : List (Fin n)} (hl : l.Perm (List.finRange n)) :
    placedWheel k l =
      ofChordSpace k ((rimCodes l).map fun p => p.1 • Space.ofWords k fun _ => p.2).sum := by
  have hu : (Finset.univ : Finset (Fin n)) = l.toFinset :=
    (Finset.eq_univ_of_forall fun i =>
      List.mem_toFinset.mpr (hl.mem_iff.mpr (List.mem_finRange i))).symm
  have hlegs : ((wheelDiagram n).setLegs () l).legs () = l :=
    TangleDiagram.setLegs_legs_self (wheelDiagram n) hl
  have hS := ((wheelDiagram n).setLegs () l).isState
  rw [placedWheel, ← ofChordSpace_chordClass, TangleDiagram.chordClass]
  rw [hlegs] at hS ⊢
  change (wheelGraph n).IsState Finset.univ _ at hS
  change ofChordSpace k ((wheelGraph n).resolve k Finset.univ _) = _
  rw [hu] at hS ⊢
  exact congrArg (ofChordSpace k) (resolve_wheelGraph k l [] (by simp) hS)

/-- A bijection of the vertices that commutes with the turn of the rim is an automorphism. -/
theorem wheelGraph_map {g : Equiv.Perm (Fin n)} (hg : ∀ i, finRotate n (g i) = g (finRotate n i)) :
    (wheelGraph n).map (Equiv.sumCongr (Equiv.prodCongr g (Equiv.refl (Fin 3))) g) =
      wheelGraph n := by
  refine Diagram.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.prodCongr g (Equiv.refl (Fin 3))) g).surjective x
  rw [Diagram.map_pair_apply]
  have hg' (i : Fin n) : (finRotate n).symm (g i) = g ((finRotate n).symm i) := by
    rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]
  change Equiv.sumCongr _ _ (wheelFun n y) = wheelFun n _
  rcases y with ⟨v, i⟩ | v
  · fin_cases i
    · rfl
    · exact congrArg (fun z => Sum.inl (z, 2)) (hg v).symm
    · exact congrArg (fun z => Sum.inl (z, 1)) (hg' v).symm
  · rfl

/-- Turning the wheel and the circle does not change the class of a wheel on the circle. -/
theorem placedWheel_rotate {l l' : List (Fin n)} {g : Equiv.Perm (Fin n)}
    (hg : ∀ i, finRotate n (g i) = g (finRotate n i)) (hl : l.Perm (List.finRange n))
    (hl' : l'.Perm (List.finRange n)) (h : l'.IsRotated (l.map g)) :
    placedWheel k l = placedWheel k l' := by
  refine (TangleSpace.of_iso (show TangleDiagram.Iso (fun _ => SiteKind.circle)
    ((wheelDiagram n).setLegs () l) ((wheelDiagram n).setLegs () l') from
      ⟨g, g, ?_, fun s => ?_⟩)).symm
  · exact (wheelGraph_map hg).symm
  · have h1 : ((wheelDiagram n).setLegs () l).legs () = l :=
      TangleDiagram.setLegs_legs_self (wheelDiagram n) hl
    have h2 : ((wheelDiagram n).setLegs () l').legs () = l' :=
      TangleDiagram.setLegs_legs_self (wheelDiagram n) hl'
    rw [h1, h2]
    exact h

end Rim

/-! ### Four spokes -/

section FourSpokes

variable (k : Type*) [CommRing k]

/-- The class of a chord diagram with four chords in the basis of the six diagrams. -/
theorem of_fourDiagram_eq_sum (i : Fin 18) : Space.of k (fourDiagram i) =
    ∑ j, fourCoord i j • Space.of k (fourDiagram (fourBasisIndex j)) := by
  have h : Space.of k (fourDiagram i) ∈ Space.degree k 1 4 := by
    have := Space.of_mem_degree k (fourDiagram i)
    rwa [order_fourDiagram] at this
  rw [Space.degree_four_eq_span, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, hc⟩ := h
  have key (j : Fin 6) : c j = fourCoord i j := by
    have h := congrArg (Space.weightFour k (Pi.single j 1)) hc
    simp only [map_sum, map_smul, Space.weightFour_of, weightFour_fourBasisIndex] at h
    rw [weightFour_fourDiagram] at h
    simpa [Pi.single_apply] using h
  rw [← hc]
  exact Finset.sum_congr rfl fun j _ => by rw [key, Int.cast_smul_eq_zsmul]

/-- The coordinates of a word that is a Gauss code of a chord diagram with four chords. -/
def wordCoord (w : List ℕ) (j : Fin 6) : ℤ := ((fourIndex w).map fun i => fourCoord i j).getD 0

/-- The coordinates of the wheel with four spokes that end on the circle in the order `l`. -/
def wheelCoord (l : List (Fin 4)) (j : Fin 6) : ℤ :=
  ((rimCodes l).map fun p => p.1 * wordCoord p.2 j).sum

/-- The words of a wheel with four spokes are Gauss codes of chord diagrams with four chords. -/
theorem isCode_rimCodes : ∀ l ∈ ([[0, 1, 2, 3], [3, 2, 1, 0], [0, 1, 3, 2]] : List (List (Fin 4))),
    ∀ p ∈ rimCodes l, IsCode (fun _ : Fin 1 => p.2) ∧ (fourIndex p.2).isSome := by
  decide +kernel

/-- The coordinates of the three wheels. -/
theorem wheelCoord_eq : wheelCoord [0, 1, 2, 3] = ![1, -4, 4, 1, -3, 1] ∧
    wheelCoord [3, 2, 1, 0] = ![1, -4, 4, 1, -3, 1] ∧
      wheelCoord [0, 1, 3, 2] = ![0, -1, 2, 0, -2, 1] := by
  decide +kernel

/-- The class of a word in the basis of the six diagrams. -/
theorem ofWords_eq_sum {w : List ℕ} (hw : IsCode (fun _ : Fin 1 => w)) (h : (fourIndex w).isSome) :
    Space.ofWords k (fun _ => w) =
      ∑ j, wordCoord w j • Space.of k (fourDiagram (fourBasisIndex j)) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  rw [Space.ofWords_of_isCode k hw, OnCircles.mk_eq_fourDiagram hw hi, of_fourDiagram_eq_sum]
  simp [wordCoord, hi]

/-- A wheel with four spokes on the circle in the basis of the six diagrams. -/
theorem placedWheel_eq_sum {l : List (Fin 4)} (hl : l.Perm (List.finRange 4))
    (h : ∀ p ∈ rimCodes l, IsCode (fun _ : Fin 1 => p.2) ∧ (fourIndex p.2).isSome) :
    placedWheel k l =
      ofChordSpace k (∑ j, wheelCoord l j • Space.of k (fourDiagram (fourBasisIndex j))) := by
  rw [placedWheel_eq_ofChordSpace k hl]
  congr 1
  unfold wheelCoord
  generalize rimCodes l = L at h
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib, mul_smul,
      ← Finset.smul_sum, ih h.2, ofWords_eq_sum k h.1.1 h.1.2]

/-- The wheel with four spokes on the circle, two neighbouring spokes having exchanged their
ends. -/
def crossedWheel : ClosedSpace k := placedWheel k ([0, 1, 3, 2] : List (Fin 4))

/-- In the order of the rim the placed wheel is the plane wheel. -/
theorem closedWheel_four : closedWheel k 4 = placedWheel k ([0, 1, 2, 3] : List (Fin 4)) := by
  rw [closedWheel, placedWheel]
  exact congrArg _ ((wheelDiagram 4).setLegs_self ()).symm

/-- The wheel does not change when its spokes end on the circle in the opposite order. -/
theorem placedWheel_reverse :
    placedWheel k ([3, 2, 1, 0] : List (Fin 4)) = placedWheel k ([0, 1, 2, 3] : List (Fin 4)) := by
  rw [placedWheel_eq_sum k (by decide) (isCode_rimCodes _ (by decide)),
    placedWheel_eq_sum k (by decide) (isCode_rimCodes _ (by decide)), wheelCoord_eq.1,
    wheelCoord_eq.2.1]

/-- The orders in which the four spokes follow each other on the circle as on the rim, in the same
or in the opposite direction. -/
def IsPlanar (l : List (Fin 4)) : Prop := [0, 1, 2, 3].IsRotated l ∨ [3, 2, 1, 0].IsRotated l

instance : DecidablePred IsPlanar := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- An order that is not planar becomes `0, 1, 3, 2` when the wheel and the circle are turned. -/
theorem isPlanar_or_exists_isRotated : ∀ l ∈ ([0, 1, 2, 3] : List (Fin 4)).permutations,
    l.Perm (List.finRange 4) ∧ (IsPlanar l ∨
      ∃ m : Fin 4, [0, 1, 3, 2].IsRotated (l.map (finRotate 4 ^ (m : ℕ)))) := by
  rw [TangleSpace.permutations_four]
  decide

/-- Every order of the four spokes on the circle gives one of two closed diagrams: the plane wheel,
or the wheel two neighbouring spokes of which have exchanged their ends. -/
theorem placedWheel_four {l : List (Fin 4)}
    (hl : l ∈ ([0, 1, 2, 3] : List (Fin 4)).permutations) :
    placedWheel k l = if IsPlanar l then closedWheel k 4 else crossedWheel k := by
  obtain ⟨hp, h⟩ := isPlanar_or_exists_isRotated l hl
  have h1 {l' : List (Fin 4)} (hl' : l'.IsRotated l) (hp' : l'.Perm (List.finRange 4)) :
      placedWheel k l = placedWheel k l' :=
    placedWheel_rotate k (g := 1) (fun _ => rfl) hp hp' (by simpa using hl')
  split_ifs with hpl
  · rw [closedWheel_four]
    rcases hpl with hpl | hpl
    · exact h1 hpl (by decide)
    · rw [h1 hpl (by decide), placedWheel_reverse]
  · obtain ⟨m, hm⟩ := h.resolve_left hpl
    refine placedWheel_rotate k (fun i => ?_) hp (by decide) hm
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']

/-- Of the 24 orders of the spokes, 8 give the plane wheel and 16 the other one. -/
theorem sum_placedWheel_four :
    (([0, 1, 2, 3] : List (Fin 4)).permutations.map (placedWheel k)).sum =
      8 • closedWheel k 4 + 16 • crossedWheel k := by
  have h (L : List (List (Fin 4))) : (L.map fun l =>
      if IsPlanar l then closedWheel k 4 else crossedWheel k).sum =
        L.countP (IsPlanar ·) • closedWheel k 4 + L.countP (¬ IsPlanar ·) • crossedWheel k := by
    induction L with
    | nil => simp
    | cons l L ih =>
      rw [List.map_cons, List.sum_cons, ih]
      by_cases hl : IsPlanar l
      · rw [if_pos hl, List.countP_cons_of_pos (by simpa), List.countP_cons_of_neg (by simpa),
          succ_nsmul', add_assoc]
      · rw [if_neg hl, List.countP_cons_of_neg (by simpa), List.countP_cons_of_pos (by simpa),
          succ_nsmul', add_left_comm]
  rw [List.map_congr_left fun l hl => placedWheel_four k hl, h, TangleSpace.permutations_four]
  rfl

/-- The two closed diagrams are different. -/
theorem closedWheel_ne_crossedWheel [Nontrivial k] : closedWheel k 4 ≠ crossedWheel k := by
  rw [closedWheel_four, crossedWheel,
    placedWheel_eq_sum k (by decide) (isCode_rimCodes _ (by decide)),
    placedWheel_eq_sum k (by decide) (isCode_rimCodes _ (by decide)), wheelCoord_eq.1,
    wheelCoord_eq.2.2]
  intro h
  have h1 := congrArg (Space.weightFour k (Pi.single 3 1)) (ofChordSpace_injective k h)
  simp only [map_sum, map_zsmul, Space.weightFour_of, weightFour_fourBasisIndex] at h1
  simp [Pi.single_apply] at h1

end FourSpokes

variable (k : Type*) [Field k] [CharZero k]

/-- The symmetrization of the wheel with four spokes is one third of the plane wheel plus two
thirds of the wheel two neighbouring spokes of which are exchanged. -/
theorem component_completedSymmetrization_wheel :
    GradedCompletion.component _ 4 (completedSymmetrization k
      (GradedCompletion.ofHomogeneous _ 4 ⟨wheel k 4, wheel_mem_degreePart k 4⟩)) =
        (1 / 3 : k) • closedWheel k 4 + (2 / 3 : k) • crossedWheel k := by
  refine (GradedCompletion.component_mapL _ _ 4 _).trans ?_
  rw [GradedCompletion.component_ofHomogeneous_self]
  refine (TangleSpace.lift_of _ _ _ _ _ _ (wheelDiagram 4)).trans ?_
  change ((Nat.factorial 4 : ℕ) : k)⁻¹ •
    (([0, 1, 2, 3] : List (Fin 4)).permutations.map (placedWheel k)).sum = _
  rw [sum_placedWheel_four, smul_add, ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, smul_smul]
  norm_num [Nat.factorial]

/-- The combination `x` of chord diagrams that represents the symmetrization of the wheel with four
spokes is, up to isolated chords, `D₁ - (10 / 3) D₂ + (4 / 3) D₃` for three chord diagrams. -/
theorem toReduced_eq {x : Space k 1}
    (hx : ofChordSpace k x = GradedCompletion.component _ 4 (completedSymmetrization k
      (GradedCompletion.ofHomogeneous _ 4 ⟨wheel k 4, wheel_mem_degreePart k 4⟩))) :
    Space.toReduced k 1 x =
      ReducedSpace.ofWords k (fun _ => [0, 1, 2, 0, 3, 2, 1, 3]) -
        (10 / 3 : k) • ReducedSpace.ofWords k (fun _ => [0, 1, 0, 2, 1, 3, 2, 3]) +
          (4 / 3 : k) • ReducedSpace.ofWords k (fun _ => [0, 1, 0, 1, 2, 3, 2, 3]) := by
  have h (i : Fin 18) : ReducedSpace.ofWords k (fun _ => fourCode i) =
      ReducedSpace.of k (fourDiagram i) := ReducedSpace.ofWords_of_isCode k (isCode_fourCode i)
  have h11 := h 11
  have h12 := h 12
  have h16 := h 16
  rw [ReducedSpace.of_fourDiagram_eleven] at h11
  rw [ReducedSpace.of_fourDiagram_sixteen] at h16
  rw [component_completedSymmetrization_wheel, closedWheel_four, crossedWheel,
    placedWheel_eq_sum k (by decide) (isCode_rimCodes _ (by decide)),
    placedWheel_eq_sum k (by decide) (isCode_rimCodes _ (by decide)), wheelCoord_eq.1,
    wheelCoord_eq.2.2, ← map_smul, ← map_smul, ← map_add] at hx
  rw [ofChordSpace_injective k hx]
  have h0 (j : Fin 3) : ReducedSpace.of k (fourDiagram (fourBasisIndex (Fin.castAdd 3 j))) = 0 :=
    ReducedSpace.of_fourDiagram_eq_zero k (by fin_cases j <;> decide)
  change ReducedSpace.ofWords k (fun _ => [0, 1, 2, 0, 3, 2, 1, 3]) = _ at h16
  change ReducedSpace.ofWords k (fun _ => [0, 1, 0, 2, 1, 3, 2, 3]) = _ at h12
  change ReducedSpace.ofWords k (fun _ => [0, 1, 0, 1, 2, 3, 2, 3]) = _ at h11
  simp only [map_add, map_smul, map_zsmul, Space.toReduced_of, h11, h12, h16,
    Fin.sum_univ_add (a := 3) (b := 3), h0, fourBasisIndex_natAdd, Fin.sum_univ_three]
  simp only [reducedFourBasisIndex, Fin.isValue, Fin.reduceCastAdd, Fin.natAdd_eq_addNat,
    Fin.reduceAddNat, Matrix.cons_val, smul_zero]
  module

end Checks.SymmetrizedWheel
