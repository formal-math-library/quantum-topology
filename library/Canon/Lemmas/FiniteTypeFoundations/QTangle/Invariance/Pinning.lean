/-
Many curls pin the components of a q-tangle diagram.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.OneStrand
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Twist
import Canon.Lemmas.Jacobi.RemoveChord

/-!
# Curls pin the components

In degree one the chords on one component count the curls on it. So two diagrams whose values
with the same very different numbers of curls on the components are matched have their components
matched by their names, and then their values themselves agree.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_curl_numbers`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.Diagram (chord)
open StrandChord.CompletedChordAlgebra (pull)
open Relations (frame)

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- A chord on one strand has its two feet there. -/
theorem numLegs_chord_self (x : X) :
    (chordTangle (chord x x)).numLegs = TangleSpace.chordFeet x x := by
  have hp : Raw.points (chord x x).chords = {((x, 0) : X × ℕ), (x, 1)} := by
    rw [Diagram.chords_chord_same, Raw.points_singleton]
  funext y
  change (sortByHeight (fun z : {z // z ∈ Raw.points (chord x x).chords} => z.1) y).length = _
  unfold sortByHeight
  rw [List.length_mergeSort, Finset.length_toList]
  refine Eq.trans (b := ((Raw.points (chord x x).chords).filter fun z => z.1 = y).card) ?_ ?_
  · exact Finset.card_bij (fun z _ => z.1) (fun z hz => by simpa using hz)
      (fun a _ b _ h => Subtype.ext h) fun z hz => by
        simp only [Finset.mem_filter] at hz
        exact ⟨⟨z, hz.1⟩, by simpa using hz.2, rfl⟩
  · rw [hp]
    by_cases h : x = y
    · subst h
      simp [TangleSpace.chordFeet, Finset.filter_true_of_mem]
    · simp [TangleSpace.chordFeet, h, Ne.symm h, Finset.filter_false_of_mem]

/-- Renaming the components renames the count of chords on one of them. -/
theorem chordCount_join_equiv {Y : Type} [Fintype Y] [DecidableEq Y] {κ : X → SiteKind}
    {κ' : Y → SiteKind} (π : Y ≃ X) (hc : IsJoining κ κ' fun y => [π y]) (y : Y)
    {R : Type*} [CommRing R] (t : TangleSpace R κ) :
    TangleSpace.chordCount R κ' y y (TangleSpace.join R κ κ' _ hc t) =
      TangleSpace.chordCount R κ (π y) (π y) t := by
  induction t using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof E =>
    rw [TangleSpace.join_of, TangleSpace.chordCount_of, TangleSpace.chordCount_of]
    have hn : (E.join (fun y => [π y]) hc.toIsCutting).numLegs = fun y => E.numLegs (π y) := by
      funext y
      simp [TangleDiagram.numLegs, TangleDiagram.join]
    refine if_congr (and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩) rfl rfl
    · rw [hn] at h
      funext x
      have := congrFun h (π.symm x)
      simpa [TangleSpace.chordFeet, Equiv.symm_apply_eq] using this
    · rw [hn, h]
      funext z
      simp [TangleSpace.chordFeet]

namespace QTangleDecomposition

variable {R : Type*} [Field R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} (hG : IsGroupLike Φ)
include hG

/-- **In degree one a component counts half of its curls.** -/
theorem chordCount_twisted_frame (D : QTangleDecomposition X) (N : X → ℕ) (x : X) :
    TangleSpace.chordCount R (skeletonKinds D.closed) x x
        ((D.twisted Φ fun y => frame true ^ N y).1 1) =
      (N x : R) / 2 +
        TangleSpace.chordCount R (skeletonKinds D.closed) x x ((D.integral Φ).1 1) := by
  have hf0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0 (frame true) = 1 := by
    simp only [frame, if_true]
    exact CompletedChordAlgebra.component_zero_rMatrix (R := R) _ _
  have hpow : ∀ n : ℕ, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0
        (frame true ^ n) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 1 (frame true ^ n) =
        ((n : R) / 2) • ChordAlgebra.of R (Fin 1) (chord 0 0) := by
    intro n
    have h0 : ∀ y ∈ List.replicate n (frame true),
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0 y = 1 :=
      fun y hy => List.eq_of_mem_replicate hy ▸ hf0
    have h1 := GradedCompletion.component_one_list_prod h0
    rw [List.prod_replicate, List.map_replicate, List.sum_replicate] at h1
    refine ⟨by simpa using GradedCompletion.component_zero_list_prod h0, ?_⟩
    rw [h1]
    simp only [frame, if_true, CompletedChordAlgebra.component_one_rMatrix]
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, map_inv₀, map_ofNat, div_eq_mul_inv]
  have hfirst : ∀ Z ∈ (Finset.univ.toList.map fun y => pull R (singleStrand y) (frame true ^ N y)),
      GradedCompletion.component (ChordAlgebra.degreePart R X) 0 Z = 1 := by
    intro Z hZ
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hZ
    rw [CompletedChordAlgebra.component_pull, (hpow _).1, map_one]
  have hsum : GradedCompletion.component (ChordAlgebra.degreePart R X) 1
      (singles fun y => frame true ^ N y) =
        ∑ y, ((N y : R) / 2) • ChordAlgebra.of R X (chord y y) := by
    rw [singles, GradedCompletion.component_one_list_prod hfirst, List.map_map,
      ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Function.comp_apply, CompletedChordAlgebra.component_pull, (hpow _).2, map_smul,
      ChordAlgebra.pull_of_chord_self]
    have : Finset.univ.filter (fun a => singleStrand y a = some (0 : Fin 1)) = {y} := by
      ext a
      simp [singleStrand_eq_some_iff, eq_comm]
    rw [this, Finset.sum_singleton, Finset.sum_singleton]
  have hzero : GradedCompletion.component (ChordAlgebra.degreePart R X) 0
      (singles fun y => frame true ^ N y) = 1 :=
    GradedCompletion.component_zero_list_prod hfirst
  unfold twisted
  rw [completedChordsToJacobi_apply, GradedCompletion.component_one_mul_eq_add hzero
      (LMOExamples.component_zero_withNu D Φ hG.component_zero _), map_add, map_add, hsum, map_sum, map_sum,
    integral, completedChordsToJacobi_apply]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [map_smul, map_smul, chordsToJacobi_of, TangleSpace.chordCount_of, numLegs_chord_self,
      if_pos ⟨Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty (Fin 0))), rfl⟩, smul_eq_mul,
      mul_one]
  · intro y _ hy
    rw [map_smul, map_smul, chordsToJacobi_of, TangleSpace.chordCount_of, numLegs_chord_self,
      if_neg, smul_zero]
    rintro ⟨-, h⟩
    have := congrFun h x
    simp [TangleSpace.chordFeet, Ne.symm hy] at this
  · simp

/-- **Numbers of curls that pin the components**: if the values with so many curls are matched,
the values themselves are equal. -/
theorem exists_curl_numbers (D D' : QTangleDecomposition X) :
    ∃ N : X → ℕ, ∀ (π : X ≃ X) (hπ : D.IsMatching D' π),
      (∀ d, (D'.twisted Φ fun y => frame true ^ N y).1 d =
        TangleSpace.join R _ _ _ hπ.isJoining ((D.twisted Φ fun y => frame true ^ N y).1 d)) →
      completedChordsToJacobi R D'.closed (D'.withNu Φ D'.numMinima) =
        completedChordsToJacobi R D'.closed (D.withNu Φ D.numMinima) := by
  obtain ⟨q, hq⟩ : ∃ q : X → R, ∀ x,
      TangleSpace.chordCount R (skeletonKinds D.closed) x x ((D.integral Φ).1 1) = q x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : X → R, ∀ x,
      TangleSpace.chordCount R (skeletonKinds D'.closed) x x ((D'.integral Φ).1 1) = q' x :=
    ⟨_, fun _ => rfl⟩
  have := algebraRat.charZero R
  let idx : X → ℕ := fun x => Fintype.equivFin X x
  have hidx : ∀ {x y : X}, x ≠ y → (idx y : R) - idx x ≠ 0 := fun {x y} hne => sub_ne_zero.mpr
    fun e => hne ((Fintype.equivFin X).injective (Fin.ext (Nat.cast_injective e))).symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x y : X, x ≠ y →
      q' x - q y ≠ (K : R) / 2 * ((idx y : R) - idx x) := by
    have hfin : (⋃ p : X × X, {K : ℕ | p.1 ≠ p.2 ∧
        q' p.1 - q p.2 = (K : R) / 2 * ((idx p.2 : R) - idx p.1)}).Finite :=
      Set.finite_iUnion fun p => Set.Subsingleton.finite fun K hK K' hK' => by
        have e := mul_right_cancel₀ (hidx hK.1) (hK.2.symm.trans hK'.2)
        exact Nat.cast_injective ((div_left_inj' two_ne_zero).mp e)
    obtain ⟨K, hK⟩ := hfin.exists_notMem
    exact ⟨K, fun x y hne e => hK (Set.mem_iUnion.mpr ⟨(x, y), hne, e⟩)⟩
  refine ⟨fun x => K * idx x, fun π hπ h => ?_⟩
  have hid : π = Equiv.refl X := Equiv.ext fun x => by
    have h1 := congrArg (TangleSpace.chordCount R (skeletonKinds D'.closed) x x) (h 1)
    rw [chordCount_join_equiv, chordCount_twisted_frame hG, chordCount_twisted_frame hG, hq,
      hq'] at h1
    push_cast at h1
    by_contra hne
    exact hK x (π x) (Ne.symm hne) (by linear_combination h1)
  subst hid
  have hcl : D.closed = D'.closed := funext fun x => hπ.closed x
  have key : ∀ (cl : X → Bool) (hj : IsJoining (skeletonKinds cl) (skeletonKinds D'.closed)
      fun y => [(Equiv.refl X) y]), cl = D'.closed →
      ∀ (w : CompletedChordAlgebra R X) d, TangleSpace.join R _ _ _ hj
        ((completedChordsToJacobi R cl w).1 d) = (completedChordsToJacobi R D'.closed w).1 d := by
    rintro cl hj rfl w d
    exact TangleSpace.join_refl R _ _
  have htw : completedChordsToJacobi R D'.closed
      (singles (fun y => frame true ^ (K * idx y)) *
        D'.withNu Φ D'.numMinima) =
      completedChordsToJacobi R D'.closed
        (singles (fun y => frame true ^ (K * idx y)) *
          D.withNu Φ D.numMinima) :=
    Subtype.ext (funext fun d => (h d).trans (key D.closed hπ.isJoining hcl _ d))
  have hinv : (singles fun y => frame false ^ (K * idx y)) *
      (singles fun y => frame true ^ (K * idx y)) = (1 : CompletedChordAlgebra R X) := by
    unfold singles
    induction Finset.univ.toList (α := X) with
    | nil => simp
    | cons y l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [(commute_completed_pull_single y (frame true ^ _) _).symm.mul_mul_mul_comm, ih,
        mul_one, ← map_mul, ← (Relations.commute_frame false _).mul_pow,
        show frame false * frame true = 1 from Relations.frame_mul_frame false, one_pow, map_one]
  have := completedChordsToJacobi_singles_congr Finset.univ.toList id
    (fun y => frame false ^ (K * idx y)) htw
  simp only [id, ← mul_assoc] at this
  change completedChordsToJacobi R D'.closed (singles _ * singles _ * _) =
    completedChordsToJacobi R D'.closed (singles _ * singles _ * _) at this
  rwa [hinv, one_mul, one_mul] at this

end QTangleDecomposition

end FiniteTypeFoundations

end
