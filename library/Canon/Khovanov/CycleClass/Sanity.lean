/-
Tests for the classes of the cycles of the shifted Khovanov complex.
-/
import Canon.Khovanov.CycleClass
import Canon.Khovanov.Plamenevskaya
import Canon.Khovanov.TransverseInvariance.Sanity
import Canon.Lemmas.FurtherTheory.KhovanovCycleClass.Basic
import Canon.Lemmas.FurtherTheory.KhovanovCycleClass.Resolution
import Canon.Lemmas.FurtherTheory.PlamenevskayaVanishing
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle
import Canon.Lemmas.Khovanov.Transverse.TriangleMap
import Canon.Lemmas.Khovanov.Transverse.WordReduction

/-!
# Tests for `KhovanovB.cycleClass`

The classes are onto with the boundaries as kernel, and are Mathlib's projections onto the
homology of the normalized complex `⟦D⟧[-n₋]{n₊ - 2n₋}`.  For every braid word Plamenevskaya's
chain `ψ` is a cycle of bidegree `(0, exponent sum - strands)` and of no other.  Its class
generates freely the homology of that bidegree for a positive word, is zero when some level has
negative crossings only, so for every negative stabilisation, and is not zero at `σ₁σ₁⁻¹`; in
bidegree `(-3, -9)` of the left-handed trefoil a class generates.  Relabellings carry classes to
classes, the map of resolving a positive crossing carries `ψ` to `ψ`, and words of positively
Markov equivalent braids are joined by invariance maps, each carrying the class of `ψ` to plus or
minus itself.
-/

namespace KhovanovB.CycleClassSanity

open Diagram

universe u

variable (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ)

/-- Property. Every class is the class of a cycle. -/
theorem cycleClass_surjective : Function.Surjective (cycleClass R D o i j) :=
  Submodule.mkQ_surjective _

/-- Property. A cycle has class zero exactly when it is a boundary from the piece one height
below. -/
theorem cycleClass_eq_zero_iff (z : shiftedCycles R D o i j) :
    cycleClass R D o i j z = 0 ↔ ∃ y ∈ bracketPiece R D
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card - 1)
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card),
      differential R D y = z := by
  exact (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_map

/-- Value. At the closure of the trivial braid on two strands, two circles without crossings,
`x ⊗ x` is a cycle of bidegree `(0, -2)` and its class is not zero, over every non-trivial
ring. -/
theorem cycleClass_twoCircles_ne_zero [Nontrivial R] :
    ∃ h : (Pi.single ⟨(Braid.closureDiagram (n := 2) []).seifertResolution
        (Braid.closureOrientation _), fun _ => true⟩ 1 :
      EnhancedState (Braid.closureDiagram (n := 2) []) → R) ∈
      shiftedCycles R (Braid.closureDiagram (n := 2) []) (Braid.closureOrientation _) 0 (-2),
    cycleClass R (Braid.closureDiagram (n := 2) []) (Braid.closureOrientation _) 0 (-2) ⟨_, h⟩ ≠
      0 := by
  refine ⟨Submodule.mem_inf.2 ⟨differential_single_allX_seifertResolution R
    (Braid.closureDiagram (n := 2) []).isPlanar _, single_allX_mem_bracketPiece R _ ?_ ?_⟩,
    fun h0 => ?_⟩
  · exact zero_add _
  · rw [numCircles_seifertResolution_closureDiagram]
    decide
  obtain ⟨y, hy, hdy⟩ := (cycleClass_eq_zero_iff R _ _ _ _ _).1 h0
  have hzero : y = 0 := funext fun S => by
    by_contra hS
    have h1 := (hy S hS).1
    have h2 : (0 : ℤ) ≤ S.height := Int.natCast_nonneg _
    have h3 : (Finset.univ.filter fun c : Fin (Braid.closureDiagram (n := 2) []).numCrossings =>
      (Braid.closureDiagram (n := 2) []).sign (Braid.closureOrientation _) c = -1).card = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => Fin.elim0 c)
    rw [h3] at h1
    simp at h1
    omega
  rw [hzero, map_zero] at hdy
  have := congrFun hdy ⟨(Braid.closureDiagram (n := 2) []).seifertResolution
        (Braid.closureOrientation _), fun _ => true⟩
  simp at this

/-- Property. The differential of a chain one height below is a cycle of the same quantum degree,
and its class is zero: the class only depends on a cycle up to boundaries. -/
theorem cycleClass_differential_eq_zero (y : EnhancedState D → R)
    (hy : y ∈ bracketPiece R D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card - 1)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) :
    ∃ h : differential R D y ∈ shiftedCycles R D o i j,
      cycleClass R D o i j ⟨_, h⟩ = 0 ∧
        ∀ z : shiftedCycles R D o i j,
          cycleClass R D o i j (z + ⟨_, h⟩) = cycleClass R D o i j z := by
  have hd : differential R D y ∈ shiftedCycles R D o i j := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · exact LinearMap.congr_fun (differential_comp_differential R D.isPlanar) y
    · have := differential_mem_bracketPiece R D.isPlanar hy
      rwa [sub_add_cancel] at this
  have h0 : cycleClass R D o i j ⟨_, hd⟩ = 0 :=
    (cycleClass_eq_zero_iff R D o i j _).2 ⟨y, hy, rfl⟩
  exact ⟨hd, h0, fun z => by rw [map_add, h0, add_zero]⟩

/-- Property. Diagrams differing by a relabelling that keeps the directions have isomorphic
homology, by a map that takes the class of a cycle to the class of the cycle carried along. -/
theorem cycleClass_relabelling {D' : PD} {f : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' f r) (o' : D'.Orientation)
    (ho : ∀ d, o'.out d = (h.mapOrientation o).out d) :
    ∃ e : homology R D o i j ≃ₗ[R] homology R D' o' i j,
      ∀ (z : shiftedCycles R D o i j) (z' : shiftedCycles R D' o' i j),
        (∀ S, z'.1 (EnhancedState.isoEquiv h S) =
          ((CubeRelabel.reorderSign f S.state : ℤ) : R) * z.1 S) →
        e (cycleClass R D o i j z) = cycleClass R D' o' i j z' :=
  exists_homologyEquiv_of_isIsoVia R h o o' ho i j

/-- Property. For every braid word Plamenevskaya's chain is a cycle of bidegree
`(0, writhe - strands)`, so it has a class. -/
theorem plamenevskayaChain_mem {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    plamenevskayaChain R w ∈ shiftedCycles R (Braid.closureDiagram w) (Braid.closureOrientation w) 0
      ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) := by
  have h := single_allX_mem_bracketPiece_closureDiagram R w
  rw [← sub_add] at h
  exact Submodule.mem_inf.2
    ⟨differential_single_allX_seifertResolution R (Braid.closureDiagram w).isPlanar _, h⟩

/-- Value. The positive stabilisation `σ` of the trivial braid on one strand has a class that is
not zero, over every non-trivial ring. -/
theorem cycleClass_positiveStabilisation_ne_zero [Nontrivial R] :
    cycleClass R _ _ 0 _ ⟨_, plamenevskayaChain_mem R (n := 2) [((0 : Fin 1), true)]⟩ ≠ 0 := by
  intro h0
  obtain ⟨y, hy, hdy⟩ := (cycleClass_eq_zero_iff R _ _ _ _ _).1 h0
  have hzero : y = 0 := funext fun S => by
    by_contra hS
    have h1 := (hy S hS).1
    have h2 : (0 : ℤ) ≤ S.height := Int.natCast_nonneg _
    have h3 : (Finset.univ.filter
        fun c : Fin (Braid.closureDiagram (n := 2) [((0 : Fin 1), true)]).numCrossings =>
      (Braid.closureDiagram (n := 2) [((0 : Fin 1), true)]).sign
        (Braid.closureOrientation _) c = -1).card = 0 := by decide
    rw [h3] at h1
    simp at h1
    omega
  rw [hzero, map_zero] at hdy
  have := congrFun hdy (plamenevskayaState (n := 2) [((0 : Fin 1), true)])
  simp [plamenevskayaChain] at this

/-- Value. The negative stabilisation `σ⁻¹` of the trivial braid on one strand, whose closure is a
transverse stabilisation, has class zero, though its cycle is not zero: that cycle is the boundary
of `x` on the one circle of the other smoothing. -/
theorem cycleClass_negativeStabilisation_eq_zero :
    cycleClass R _ _ 0 _ ⟨_, plamenevskayaChain_mem R (n := 2) [((0 : Fin 1), false)]⟩ = 0 := by
  refine (cycleClass_eq_zero_iff R _ _ _ _ _).2
    ⟨Pi.single ⟨fun _ => false, fun _ => true⟩ 1, ?_, ?_⟩
  · intro S hS
    obtain rfl : S = ⟨fun _ => false, fun _ => true⟩ := by
      by_contra hne
      exact hS (Pi.single_eq_of_ne hne 1)
    decide
  · funext S
    have key : ∀ S : EnhancedState (Braid.closureDiagram (n := 2) [((0 : Fin 1), false)]),
        (∑ c : (Braid.closureDiagram (n := 2) [((0 : Fin 1), false)]).Crossing,
          edgeSign (fun _ => false : (Braid.closureDiagram (n := 2)
              [((0 : Fin 1), false)]).State) c *
            edgeIncidence mulCoeff comulCoeff _ c ⟨fun _ => false, fun _ => true⟩ S : ℤ) =
          if S = plamenevskayaState (n := 2) [((0 : Fin 1), false)] then 1 else 0 := by decide
    rw [differential, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    simp only [Matrix.row, plamenevskayaChain, Matrix.of_apply]
    rw [key S, Pi.single_apply]
    split_ifs <;> simp

/-- Mathlib's homology in place `i` of the normalized complex of degree `j`, rewritten as cycles
modulo boundaries: the only change of a representative is the writing of its bidegree. -/
noncomputable def toQuotient :
    (normalizedComplex R D o j).homology i ≃ₗ[R] homology R D o i j :=
  (ModuleComplex.ofPiecesHomologyEquiv _ _ _ _ i).trans
    (Submodule.Quotient.equiv _
      (Submodule.comap (shiftedCycles R D o i j).subtype ((bracketPiece R D
          (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card - 1)
          (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
            2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)).map
        (differential R D)))
      (LinearEquiv.ofEq _ _
        (FurtherTheory.KhovanovCycleClass.ker_inf_bracketPiece_eq_shiftedCycles R o i j))
      (by
        ext x
        simp [add_sub_right_comm]))

/-- Property. Mathlib's homology of the normalized complex `⟦D⟧[-n₋]{n₊ - 2n₋}` in place `i` and
degree `j` is `homology R D o i j`, and there the class of a cycle is Mathlib's projection of that
same chain. -/
theorem cycleClass_homologyπ (z : shiftedCycles R D o i j) :
    ∃ c : (normalizedComplex R D o j).cycles i,
      (bracketPiece R D (i + (Finset.univ.filter fun c : Fin D.numCrossings =>
          D.sign o c = -1).card)
        (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
          (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)).subtype
        (((normalizedComplex R D o j).iCycles i).hom c) = z.1 ∧
      toQuotient R D o i j (((normalizedComplex R D o j).homologyπ i).hom c) =
        cycleClass R D o i j z :=
  (FurtherTheory.KhovanovCycleClass.exists_normalizedComplex_cycles R o i j z).imp fun c hc =>
    ⟨hc, FurtherTheory.KhovanovCycleClass.normalizedComplex_homologyπ R o i j _ z c hc⟩

/-- A state of least height of a closed positive braid with the least degree is Plamenevskaya's. -/
theorem eq_allX_of_height_eq_zero {D : PD} {o : D.Orientation} (ho : ∀ c, D.sign o c ≠ -1)
    {S : EnhancedState D} (hh : (S.height : ℤ) = 0)
    (hq : S.qDegree = -(D.numCircles (D.seifertResolution o) : ℤ)) :
    S = ⟨D.seifertResolution o, fun _ => true⟩ := by
  have hs : S.state = D.seifertResolution o := funext fun c => by
    have hc : D.seifertResolution o c = false := by simpa [PD.seifertResolution] using ho c
    have h0 : (Finset.univ.filter fun c => S.state c = true) = ∅ := by
      simpa [EnhancedState.height] using hh
    rw [hc]
    exact eq_false_of_ne_true fun h => Finset.filter_eq_empty_iff.1 h0 (Finset.mem_univ c) h
  exact eq_allX_of_qDegree_eq hs (by rw [hq, hh, zero_sub])

/-- The writhe of a closed braid is the exponent sum of its word. -/
theorem writhe_eq_countP {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (Braid.closureDiagram w).writhe (Braid.closureOrientation w) =
      (w.countP fun a => a.2 = true : ℤ) - (w.countP fun a => a.2 = false : ℤ) := by
  rw [Braid.writhe_closureOrientation, Braid.BraidGroup.toAdd_exponentSum_mk]

/-- A word of positive letters has a diagram without negative crossings. -/
theorem sign_ne_neg_one {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : ∀ a ∈ w, a.2 = true)
    (c : (Braid.closureDiagram w).Crossing) :
    (Braid.closureDiagram w).sign (Braid.closureOrientation w) c ≠ -1 := by
  rw [(Braid.sign_closureOrientation_eq_one_iff w c).2 (hw _ (List.get_mem w c))]
  decide

/-- Value. For every braid word on `n` strands Plamenevskaya's chain `ψ` is killed by the
differential, and it has a class in homological degree `0` and in the quantum degree exponent sum
less `n` of the self-linking number; over a non-trivial ring it is a cycle of no other bidegree,
and if no letter is negative the class is not zero. -/
theorem cycleClass_plamenevskaya_cycle [Nontrivial R] {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    differential R (Braid.closureDiagram w) (plamenevskayaChain R w) = 0 ∧
      ∃ h : plamenevskayaChain R w ∈ shiftedCycles R (Braid.closureDiagram w)
          (Braid.closureOrientation w) 0
          ((w.countP fun a => a.2 = true : ℤ) - (w.countP fun a => a.2 = false : ℤ) - n),
        (∀ i' j', plamenevskayaChain R w ∈ shiftedCycles R (Braid.closureDiagram w)
            (Braid.closureOrientation w) i' j' →
          i' = 0 ∧ j' = (w.countP fun a => a.2 = true : ℤ) -
            (w.countP fun a => a.2 = false : ℤ) - n) ∧
        ((∀ a ∈ w, a.2 = true) → cycleClass R _ _ 0 _ ⟨_, h⟩ ≠ 0) := by
  have h := plamenevskayaChain_mem R w
  rw [writhe_eq_countP] at h
  refine ⟨LinearMap.mem_ker.1 h.1, h, fun i' j' h' => ?_, fun hw h0 => ?_⟩
  · have hS : plamenevskayaChain R w (plamenevskayaState w) ≠ 0 := by
      rw [plamenevskayaChain, Pi.single_eq_same]
      exact one_ne_zero
    obtain ⟨h1, h2⟩ := h.2 _ hS
    obtain ⟨h3, h4⟩ := h'.2 _ hS
    omega
  · have hn : (Finset.univ.filter fun c : Fin (Braid.closureDiagram w).numCrossings =>
        (Braid.closureDiagram w).sign (Braid.closureOrientation w) c = -1).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ => sign_ne_neg_one hw c)
    obtain ⟨f, hf⟩ := FurtherTheory.KhovanovCycleClass.exists_coefficient R
      (Braid.closureOrientation w) (i := 0) (by rw [hn]; rfl) (plamenevskayaState w)
    have := (hf ⟨_, h⟩).symm.trans ((congrArg f h0).trans f.map_zero)
    simp [plamenevskayaChain] at this

/-- Value. For a positive braid word the class of `ψ` generates freely the homology of its
bidegree. -/
theorem cycleClass_positiveBraid_generator {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hw : ∀ a ∈ w, a.2 = true) :
    ∃ (h : plamenevskayaChain R w ∈ shiftedCycles R (Braid.closureDiagram w)
        (Braid.closureOrientation w) 0 ((w.length : ℤ) - n))
      (e : R ≃ₗ[R] homology R (Braid.closureDiagram w) (Braid.closureOrientation w) 0
        ((w.length : ℤ) - n)),
      e 1 = cycleClass R _ _ 0 _ ⟨_, h⟩ := by
  have hsum : (w.countP fun a => a.2 = true : ℤ) - (w.countP fun a => a.2 = false : ℤ) =
      w.length := by
    rw [List.countP_eq_length.2 fun a ha => decide_eq_true (hw a ha),
      List.countP_eq_zero.2 fun a ha => by simp [hw a ha], Nat.cast_zero, sub_zero]
  have h := plamenevskayaChain_mem R w
  rw [writhe_eq_countP, hsum] at h
  have hn : (Finset.univ.filter fun c : Fin (Braid.closureDiagram w).numCrossings =>
      (Braid.closureDiagram w).sign (Braid.closureOrientation w) c = -1).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ => sign_ne_neg_one hw c)
  have hp : (Finset.univ.filter fun c : Fin (Braid.closureDiagram w).numCrossings =>
      (Braid.closureDiagram w).sign (Braid.closureOrientation w) c = 1).card = w.length := by
    refine (congrArg Finset.card (Finset.eq_univ_iff_forall.2 fun c => by
      simpa using (Braid.sign_closureOrientation_eq_one_iff w c).2
        (hw _ (List.get_mem w c)))).trans ?_
    exact Finset.card_fin _
  exact ⟨h, FurtherTheory.KhovanovCycleClass.exists_generator R _ (by rw [hn]; rfl) h
    fun S hh hq => eq_allX_of_height_eq_zero (sign_ne_neg_one hw) hh (by
      rw [hq, hn, hp, numCircles_seifertResolution_closureDiagram]; ring)⟩

/-- Value. On the closure of `σ₁⁻³` on two strands, the left-handed trefoil, the least height is
homological degree `-3`: in bidegree `(-3, -9)` the homology is free on the class of the
resolution by `0` everywhere with `x` on its three circles. -/
theorem cycleClass_leftTrefoil_generator :
    ∃ (h : (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 :
        EnhancedState (Braid.closureDiagram (n := 2) [(0, false), (0, false), (0, false)]) → R) ∈
        shiftedCycles R _ (Braid.closureOrientation _) (-3) (-9))
      (e : R ≃ₗ[R] homology R (Braid.closureDiagram (n := 2) [(0, false), (0, false), (0, false)])
        (Braid.closureOrientation _) (-3) (-9)),
      e 1 = cycleClass R _ _ (-3) (-9) ⟨_, h⟩ :=
  ⟨FurtherTheory.KhovanovCycleClass.single_mem_leftTrefoil R,
    FurtherTheory.KhovanovCycleClass.exists_generator R _
      FurtherTheory.KhovanovCycleClass.card_negative_leftTrefoil _ (by decide +kernel)⟩

/-- Value. A level of a braid with negative crossings only makes the class of `ψ` zero, over
every ring. -/
theorem cycleClass_negativeLevel_eq_zero {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin (n - 1))
    (hneg : (k, false) ∈ w) (hpos : (k, true) ∉ w) :
    cycleClass R _ _ 0 _ ⟨_, plamenevskayaChain_mem R w⟩ = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : Fin w.length, w.get c = (k, false) := List.get_of_mem hneg
  refine FurtherTheory.cycleClass_plamenevskayaChain_eq_zero_of_negative_level
    (c := c) (congrArg Prod.snd hc) R (fun e he => ?_) _
  rw [hc] at he
  cases hb : (w.get e).2
  · rfl
  · have : w.get e = (k, true) := Prod.ext he hb
    exact absurd (this ▸ List.get_mem w e) hpos

/-- Value. The negative stabilisation of every braid has class zero. -/
theorem cycleClass_transverseStabilisation_eq_zero {n : ℕ} (v : List (Fin (n - 1) × Bool))
    (k : Fin (n + 1 - 1)) (hk : k.val + 1 = n) :
    cycleClass R _ _ 0 _ ⟨_, plamenevskayaChain_mem R (Braid.succWord v ++ [(k, false)])⟩ = 0 := by
  refine cycleClass_negativeLevel_eq_zero R _ k (by simp) ?_
  simp only [Braid.succWord, List.mem_append, List.mem_map, List.mem_singleton, Prod.mk.injEq,
    Bool.true_eq_false, and_false, or_false, not_exists, not_and]
  intro a _ h
  have := congrArg Fin.val h
  have := a.1.isLt
  simp at *
  omega

/-- Value. A cancelling pair `σ₁σ₁⁻¹` on two strands has a negative crossing and a class that is
not zero, over every non-trivial ring. -/
theorem cycleClass_cancellingPair_ne_zero [Nontrivial R] :
    cycleClass R _ _ 0 _
      ⟨_, plamenevskayaChain_mem R (n := 2) [((0 : Fin 1), true), (0, false)]⟩ ≠ 0 := by
  let x : EnhancedState (Braid.closureDiagram (n := 2) [((0 : Fin 1), true), (0, false)]) :=
    ⟨fun _ => false, fun _ => true⟩
  have huniq : ∀ S : EnhancedState (Braid.closureDiagram (n := 2)
      [((0 : Fin 1), true), (0, false)]), (S.height : ℤ) = 0 → S.qDegree = -1 → S = x := by
    decide +kernel
  obtain ⟨S, hS, hinc⟩ : ∃ S : EnhancedState (Braid.closureDiagram (n := 2)
      [((0 : Fin 1), true), (0, false)]),
      S ≠ plamenevskayaState (n := 2) [((0 : Fin 1), true), (0, false)] ∧
        (incidence _ x S = 1 ∨ incidence _ x S = -1) := by
    decide +kernel
  intro h0
  obtain ⟨y, hy, hdy⟩ := (cycleClass_eq_zero_iff R _ _ _ _ _).1 h0
  have hsupp : ∀ T, T ≠ x → y T = 0 := fun T hT => by
    by_contra hne
    obtain ⟨h1, h2⟩ := hy T hne
    exact hT (huniq T (h1.trans (by decide)) (h2.trans (by decide)))
  have hval : ∀ T, differential R _ y T = y x * (incidence _ x T : R) := fun T => by
    rw [differential_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      (fun z _ hz => by rw [hsupp z hz, zero_mul])]
  have hyx0 : y x = 0 := by
    have h := (hval S).symm.trans ((congrFun hdy S).trans (Pi.single_eq_of_ne hS 1))
    rcases hinc with h' | h' <;> simpa [h'] using h
  have h1 := (hval (plamenevskayaState (n := 2) [((0 : Fin 1), true), (0, false)])).symm.trans
    (congrFun hdy _)
  simp [hyx0, plamenevskayaChain] at h1

/-- Property. Resolving a positive crossing of a closed braid gives a map of homology of quantum
degree `-1`, which takes a cycle to its part with the `0`-smoothing there and takes the class of
`ψ` to the class of `ψ` of the shorter word. -/
theorem cycleClass_positiveResolution {n : ℕ} (u t : List (Fin (n - 1) × Bool))
    (k : Fin (n - 1)) :
    ∃ F : homology R (Braid.closureDiagram (u ++ (k, true) :: t)) (Braid.closureOrientation _) i j
        →ₗ[R] homology R (Braid.closureDiagram (u ++ t)) (Braid.closureOrientation _) i (j - 1),
      (∀ h h', F (cycleClass R _ _ i j ⟨plamenevskayaChain R (u ++ (k, true) :: t), h⟩) =
        cycleClass R _ _ i (j - 1) ⟨plamenevskayaChain R (u ++ t), h'⟩) ∧
      ∀ z, ∃ z', (∀ S, z'.1 (EnhancedState.isoEquiv (Braid.isIsoVia_resolve_mid u t k true) S) =
          resolvePart R (Braid.closureDiagram (u ++ (k, true) :: t))
            (Braid.midLetter u (k, true) t) false z.1 S) ∧
        F (cycleClass R _ _ i j z) = cycleClass R _ _ i (j - 1) z' := by
  obtain ⟨F, h1, h2⟩ := FurtherTheory.KhovanovCycleClass.exists_letterResolutionMap R u t k i j
  exact ⟨F, fun h h' => h2 _ _ rfl rfl, h1⟩

/-- Property. So a braid has a non-zero class when a word got by deleting a positive letter
has one. -/
theorem cycleClass_ne_zero_of_positiveResolution {n : ℕ} (u t : List (Fin (n - 1) × Bool))
    (k : Fin (n - 1))
    (h : cycleClass R _ _ 0 _ ⟨_, plamenevskayaChain_mem R (u ++ t)⟩ ≠ 0) :
    cycleClass R _ _ 0 _ ⟨_, plamenevskayaChain_mem R (u ++ (k, true) :: t)⟩ ≠ 0 := by
  intro h0
  have hdeg : (Braid.closureDiagram (u ++ t)).writhe (Braid.closureOrientation _) - n =
      (Braid.closureDiagram (u ++ (k, true) :: t)).writhe (Braid.closureOrientation _) - n - 1 := by
    rw [writhe_eq_countP, writhe_eq_countP]
    simp [List.countP_append]
    ring
  obtain ⟨F, hF, -⟩ := cycleClass_positiveResolution R 0
    ((Braid.closureDiagram (u ++ (k, true) :: t)).writhe (Braid.closureOrientation _) - n) u t k
  have key : ∀ q, q = (Braid.closureDiagram (u ++ t)).writhe (Braid.closureOrientation _) - n →
      ∀ h', cycleClass R (Braid.closureDiagram (u ++ t)) (Braid.closureOrientation _) 0 q
        ⟨plamenevskayaChain R (u ++ t), h'⟩ ≠ 0 := by
    rintro q rfl h'
    exact h
  have hm := plamenevskayaChain_mem R (u ++ t)
  rw [hdeg] at hm
  exact key _ hdeg.symm hm ((hF _ hm).symm.trans ((congrArg F h0).trans F.map_zero))

/-- A free cancellation at the end of a word is one transverse move, in either order of the two
letters. -/
theorem exists_stepMap_cancellation {n : ℕ} (v : List (Fin (n - 1) × Bool)) (l : Fin (n - 1))
    (t : Bool) :
    ∃ Φ : HomologyIso ⟨Braid.closureDiagram v, Braid.closureOrientation v⟩
      ⟨Braid.closureDiagram (v ++ [(l, t), (l, !t)]), Braid.closureOrientation _⟩,
      IsTransverseStepMap Φ := by
  have h0 : (Braid.pairDiagram v l t).numCrossings = v.length + 2 := by
    show (v ++ [(l, t), (l, !t)]).length = _
    simp
  set a' : ((Braid.pairDiagram v l t).resolve (Braid.pairNeg v l t) true).Crossing :=
    ⟨0, by show 0 < (Braid.pairDiagram v l t).numCrossings - 1; omega⟩
  have hres := Braid.resolve_resolve_pairDiagram v l t a' rfl
  have key : ∀ P, P = Braid.closureDiagram v → ∃ o : P.Orientation,
      (∀ c r, o.out (c, r) = decide (r = 0 ∨ r = 3)) ∧
      (⟨Braid.closureDiagram v, Braid.closureOrientation v⟩ : Σ D : PD, D.Orientation) = ⟨P, o⟩ ∧
        ∃ ρ, IsRelabellingMap (X := ⟨_, Braid.closureOrientation v⟩) (Y := ⟨P, o⟩) ρ := by
    rintro _ rfl
    exact ⟨Braid.closureOrientation v, fun _ _ => rfl, rfl, _,
      TransverseInvarianceSanity.isRelabellingMap_refl _⟩
  obtain ⟨o, ho, heq, ρ, hρ⟩ := key _ hres
  obtain ⟨ρ', hρ'⟩ := TransverseInvarianceSanity.exists_isRelabellingMap
    ((Braid.closureDiagram (v ++ [(l, t), (l, !t)])).isIsoVia_renumber (Braid.pairShift v l t)).symm
    (Braid.pairOrientation v l t) (Braid.closureOrientation (v ++ [(l, t), (l, !t)])) fun c r => by
      show decide (r + -0 = 0 ∨ r + -0 = 3) = decide (r = 0 ∨ r = 3)
      rw [neg_zero, add_zero]
  have hpos : IsParallelBigonPosition (Braid.pairDiagram v l t) (Braid.pairOrientation v l t)
      (Braid.pairOver v l t) (Braid.pairUnder v l t) a' o := by
    refine ⟨Braid.edge_pairOver v l t, Braid.edge_pairUnder v l t,
      Braid.isOver_pairOver v l t, Braid.isOver_pairUnder v l t, Braid.pairNeg_val v l t,
      Braid.pairPos_val v l t, rfl, fun c c' r _ => ho c r, ?_⟩
    cases t
    · show decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3) ≠
        decide ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 3)
      decide
    · show decide ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 3) ≠
        decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3)
      decide
  obtain ⟨μ, hμ⟩ := TransverseInvarianceSanity.exists_bigonMap hpos
  exact ⟨ρ.trans (μ.trans ρ'), .inr (.inr (.inl ⟨Braid.pairDiagram v l t,
    Braid.pairOrientation v l t, Braid.pairOver v l t, Braid.pairUnder v l t, a', o, μ,
    ⟨.inr (.inl (true, t)), rfl, heq ▸ Braid.isOrientedReidemeisterMove_pairDiagram v l t⟩,
    hpos, hμ, ρ, ρ', hρ, hρ', rfl⟩))⟩

/-- A positive stabilisation of any word is one transverse move. -/
theorem exists_stepMap_stabilisation {n : ℕ} (v : List (Fin (n - 1) × Bool)) (k : Fin (n + 1 - 1))
    (hk : k.val + 1 = n) :
    ∃ Φ : HomologyIso ⟨Braid.closureDiagram v, Braid.closureOrientation v⟩
      ⟨Braid.closureDiagram (Braid.succWord v ++ [(k, true)]), Braid.closureOrientation _⟩,
      IsTransverseStepMap Φ := by
  have key : ∀ P, P = Braid.closureDiagram v → ∃ o : P.Orientation,
      (∀ c r, o.out (c, r) = decide (r = 0 ∨ r = 3)) ∧
      (⟨P, o⟩ : Σ D : PD, D.Orientation) =
        ⟨Braid.closureDiagram v, Braid.closureOrientation v⟩ ∧
        ∃ ρ, IsRelabellingMap (X := ⟨_, Braid.closureOrientation v⟩) (Y := ⟨P, o⟩) ρ := by
    rintro _ rfl
    exact ⟨Braid.closureOrientation v, fun _ _ => rfl, rfl, _,
      TransverseInvarianceSanity.isRelabellingMap_refl _⟩
  obtain ⟨o, ho, heq, ρ, hρ⟩ := key _ (Braid.resolve_last_true v k hk)
  have hl : (Braid.closureDiagram (Braid.succWord v ++ [(k, true)])).loops ≤
      (Braid.closureDiagram v).loops :=
    (Nat.le_add_right _ _).trans (Braid.Stabilise.loops_eq v k true hk).ge
  have hmove : PD.IsTransverseReidemeisterMove
      ⟨(Braid.closureDiagram (Braid.succWord v ++ [(k, true)])).resolve
        (Braid.Stabilise.last v k true) true, o⟩
      ⟨Braid.closureDiagram (Braid.succWord v ++ [(k, true)]), Braid.closureOrientation _⟩ :=
    heq.symm ▸ ⟨.inl (true, false), Bool.false_ne_true,
      Or.inl ⟨Braid.Stabilise.isOrientedMove v k true hk,
        PD.loopsAmong_of_injective (Fin.castLE hl) (Fin.castLE_injective hl) fun _ => rfl⟩⟩
  obtain ⟨Φ, hΦ⟩ := TransverseInvarianceSanity.exists_isPositiveCurlMap
    ⟨Braid.le_last v k true, Braid.addsCurl_resolve_last v k hk,
      PD.sign_eq_one_of_resolve_eq_addLoop (Braid.resolve_last_false v k hk) _, fun c r => ho c r⟩
    (Braid.resolve_last_false v k hk) hmove hρ
  exact ⟨Φ, .inr (.inl hΦ)⟩

/-- Property. If two words have positively Markov equivalent braids, a composite
of Khovanov's isomorphisms of transverse moves joins their homology, and every such composite
takes the class of `ψ` in bidegree `(0, writhe - strands)`, the same for both, to plus or minus
that class. -/
theorem cycleClass_positiveMarkov_invariant {n m : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (m - 1) × Bool))
    (h : Braid.PositiveMarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w')⟩) :
    (∃ Φ, IsTransverseInvarianceMap w w' Φ) ∧
      ∀ Φ, IsTransverseInvarianceMap w w' Φ → ∀ j,
        j = (Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n →
        ∀ h, ∃ h', Φ 0 j (cycleClass ℤ _ _ 0 j ⟨plamenevskayaChain ℤ w, h⟩) =
            cycleClass ℤ _ _ 0 j ⟨plamenevskayaChain ℤ w', h'⟩ ∨
          Φ 0 j (cycleClass ℤ _ _ 0 j ⟨plamenevskayaChain ℤ w, h⟩) =
            -cycleClass ℤ _ _ 0 j ⟨plamenevskayaChain ℤ w', h'⟩ := by
  let cl : ∀ l, List (Fin (l - 1) × Bool) → Prop := fun l v =>
    ∃ Φ, IsTransverseInvarianceMap w v Φ
  have step : ∀ {p q : ℕ} {u : List (Fin (p - 1) × Bool)} {v : List (Fin (q - 1) × Bool)},
      (∃ g : HomologyIso ⟨Braid.closureDiagram u, Braid.closureOrientation u⟩
        ⟨Braid.closureDiagram v, Braid.closureOrientation v⟩, IsTransverseStepMap g) →
      cl p u = cl q v := by
    rintro p q u v ⟨g, hg⟩
    exact propext ⟨fun ⟨_, h⟩ => ⟨_, h.step (g := g) (.inl hg)⟩,
      fun ⟨_, h⟩ => ⟨_, h.step (g := g.symm) (.inr hg)⟩⟩
  have iso : ∀ {p : ℕ} {u v : List (Fin (p - 1) × Bool)},
      PD.IsoCarrying (Braid.closureDiagram u) (Braid.closureDiagram v)
        (Braid.closureOrientation u).out (Braid.closureOrientation v).out →
      cl p u = cl p v := fun {p u v} huv => by
    obtain ⟨g, hg⟩ := exists_isRelabellingMap_of_isoCarrying (X := ⟨_, _⟩) (Y := ⟨_, _⟩) huv
    exact step ⟨g, .inl hg⟩
  have hex : cl m w' := (Braid.eq_of_positiveMarkovEquiv cl
    (fun p x v => iso (Braid.isoCarrying_closureOrientation
      (Braid.closureDiagram_cons_isIsoVia x v)))
    (fun p v k t => (step (exists_stepMap_cancellation v k t)).symm)
    (fun p v k l hkl => iso (Braid.isoCarrying_closureOrientation
      (Braid.closureDiagram_swap_isIsoVia v (k, true) (l, true) hkl)))
    (fun p v k l hkl => (let ⟨g, hg⟩ := exists_isTriangleMap_relation v k l hkl
      step ⟨g, .inr (.inr (.inr hg))⟩))
    (fun p v k hk => (step (exists_stepMap_stabilisation v k hk)).symm)
    h w w' rfl rfl).mp ⟨_, .refl w⟩
  refine ⟨hex, fun Φ hΦ j hj h₀ => ?_⟩
  subst hj
  have h' := plamenevskayaChain_mem ℤ w'
  rw [writhe_sub_eq_of_invarianceMap hΦ] at h'
  exact ⟨h', hΦ.apply_plamenevskayaChain h₀ h'⟩

end KhovanovB.CycleClassSanity
