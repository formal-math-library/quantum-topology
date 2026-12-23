/-
The map from boundary to bulk states in a theory with an odd boundary metric.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Theory

/-!
# The map from boundary to bulk states

An annulus with an incoming open string on one boundary circle, and the other circle as an outgoing
closed string, carries boundary states to bulk states.  In the theory of `ComplementaryLemmas.Clifford`
this map is odd and not even.

## Main definitions and results

* `ComplementaryLemmas.Clifford.bulkStateSurface`: the surface.
* `ComplementaryLemmas.Clifford.hasDegree_bulkStateSurface`: its product is odd.
* `ComplementaryLemmas.Clifford.not_hasDegree_bulkStateSurface`: its product is not even.
-/

open Set Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface OpenClosedAnnulus
open ComplementaryLemmas.OpenClosedTFT

variable {L : Type*}

/-- The pieces of `bulkStateSurface`: those of `ringSurface`, but the upper circle goes out. -/
def bulkStatePiece : Fin 3 → Piece Annulus
  | 0 => ringPiece 0
  | 1 => ringPiece 1
  | 2 => (range annulusTopPt, Sum.inl false)

theorem carrier_bulkStatePiece (k : Fin 3) :
    (bulkStatePiece k).carrier = (ringPiece k).carrier := by
  fin_cases k <;> rfl

theorem ends_bulkStatePiece (k : Fin 3) : (bulkStatePiece k).ends = (ringPiece k).ends := by
  fin_cases k <;> rfl

/-- The annulus with an interval of the lower circle as an incoming open string and with the upper
circle as an outgoing closed string. -/
def bulkStateSurface (c : L) : OpenClosedBorderedSurface.{0} L where
  W := Annulus
  orientation := annulusOrientation
  n := 3
  piece := bulkStatePiece
  label := ringLabel c
  isPieceOf k := by
    fin_cases k
    exacts [(ringSurface c).isPieceOf (0 : Fin 3), (ringSurface c).isPieceOf (1 : Fin 3),
      (ringSurface c).isPieceOf (2 : Fin 3)]
  boundary_subset := by
    simp only [carrier_bulkStatePiece]
    exact (ringSurface c).boundary_subset
  meet := by
    simp only [carrier_bulkStatePiece, ends_bulkStatePiece]
    exact (ringSurface c).meet
  ends_subset := by
    simp only [carrier_bulkStatePiece, ends_bulkStatePiece]
    exact (ringSurface c).ends_subset

/-- The interval comes in, and the upper circle goes out. -/
theorem isEnumeration_bulkStateSurface (c : L) :
    IsEnumeration (bulkStateSurface c) (fun _ => some (c, c)) (fun _ => none)
      (![0] : Fin 1 → Fin 3) (![2] : Fin 1 → Fin 3) := by
  have h0 : IsString (bulkStateSurface c) true (some (c, c)) (0 : Fin 3) :=
    ⟨rfl, (isString_ringSurface c).2.1, rfl, _, _, _, rfl,
      ⟨(1 : Fin 3), annulusPt_two_pi ▸ right_mem_annulusEdge (by linarith [three_lt_two_pi]), rfl⟩,
      (1 : Fin 3), left_mem_annulusEdge (by linarith [three_lt_two_pi]), rfl⟩
  have hall : ∀ k : Fin 3, ringLabel c k = none → k = 0 ∨ k = 2 := fun k hk => by
    fin_cases k
    exacts [Or.inl rfl, absurd hk (Option.some_ne_none c), Or.inr rfl]
  refine ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _, fun i => ?_,
    fun j => ?_, fun k s hk => ?_, fun k s hk => ?_⟩
  · fin_cases i
    exact h0
  · fin_cases j
    exact ⟨rfl, rfl, rfl⟩
  · rcases hall k hk.1 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact Bool.noConfusion (hk.2.1 : false = true)
  · rcases hall k hk.1 with rfl | rfl
    · exact (OpenClosedAnnulusStrip.not_both_directions ⟨h0.2.1, hk.2.1⟩).elim
    · exact ⟨0, rfl⟩

/-- All open strings of `bulkStateSurface` lie on one boundary circle. -/
theorem exists_circle_bulkStateSurface (c : L)
    (t : Open (fun _ : Fin 1 => some (c, c)) ⊕ Open (fun _ : Fin 1 => (none : Option (L × L)))) :
    ∃ C ⊆ (𝓡∂ 2).boundary (bulkStateSurface c).W, IsPreconnected C ∧
      ((bulkStateSurface c).piece (0 : Fin 3)).carrier ⊆ C ∧ ((bulkStateSurface c).piece
        (stringOf (![0] : Fin 1 → Fin 3) (![2] : Fin 1 → Fin 3) t)).carrier ⊆ C := by
  have ht : t = .inl ⟨0, rfl⟩ := by
    rcases t with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact congrArg _ (Subsingleton.elim _ _)
    · cases hj
  subst ht
  refine ⟨annulusEdge 0 1, annulusEdge_subset_boundary 0 1, ?_, subset_rfl, subset_rfl⟩
  rw [← range_annulusEdgeParam zero_lt_one]
  exact isPreconnected_range (continuous_annulusEdgeParam 0 1)

/-- No boundary-sector curve of `bulkStateSurface` is a circle. -/
theorem ends_ne_empty_bulkStateSurface (c : L) (k : Fin 3) (hk : ringLabel c k ≠ none) :
    (bulkStatePiece k).ends ≠ ∅ := by
  fin_cases k
  exacts [absurd rfl hk, (insert_nonempty _ _).ne_empty, absurd rfl hk]

/-- **The map from boundary to bulk states is odd.** -/
theorem hasDegree_bulkStateSurface (c : L) :
    HasDegree (fun _ : Fin 1 => stateGrading (some (c, c))) (fun _ : Fin 1 => stateGrading none)
      (product _ (isEnumeration_bulkStateSurface c)) 1 :=
  hasDegree_product (isEnumeration_bulkStateSurface c) (.inl ⟨0, rfl⟩)
    (exists_circle_bulkStateSurface c)

/-- The map from boundary to bulk states is not even. -/
theorem not_hasDegree_bulkStateSurface (c : L) :
    ¬ HasDegree (fun _ : Fin 1 => stateGrading (some (c, c))) (fun _ : Fin 1 => stateGrading none)
      (product _ (isEnumeration_bulkStateSurface c)) 0 := by
  have hK := isAmplitude_amplitude (isEnumeration_bulkStateSurface c)
  refine not_hasDegree_ofKernel (fun _ _ => sum_eq_of_allSign (hK.allSign_of_circle
    (isEnumeration_bulkStateSurface c) (.inl ⟨0, rfl⟩) (exists_circle_bulkStateSurface c)))
    (hK.ne_zero ?_)
  rintro ⟨k, hk, he⟩
  exact ends_ne_empty_bulkStateSurface c k hk he

theorem connectedSpace_bulkStateSurface (c : L) : ConnectedSpace (bulkStateSurface c).W :=
  annulusHomeomorph.symm.surjective.connectedSpace annulusHomeomorph.symm.continuous

/-- The surface is not at tree level: the open string and the outgoing closed string lie on
different boundary circles. -/
theorem not_isTreeLevel_bulkStateSurface (c : L) : ¬ IsTreeLevel (bulkStateSurface c) (2 : Fin 3) :=
  fun h => have : Nonempty L := ⟨c⟩
  not_hasDegree_bulkStateSurface c ((cliffordTheory L).degree_one (isEnumeration_bulkStateSurface c)
    (connectedSpace_bulkStateSurface c) fun _ => h)

end ComplementaryLemmas.Clifford
