/-
Open-closed cobordisms given by two-dimensional bordisms between two circles.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.Bordism.Colouring
import Canon.Bordism.Circle

/-!
# Open-closed cobordisms of circle bordisms

A bordism from one circle to one circle is an open-closed surface whose boundary has two
pieces, an incoming and an outgoing closed string.

## Main definitions and results

* `OpenClosedBorderedSurface.ofBordism W`
* `OpenClosedBorderedSurface.isEnumeration_ofBordism`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory

/-- The incoming and the outgoing end of a bordism between two circles. -/
def endSet (W : BordismB BordismB.circle BordismB.circle) : Fin 2 → Set W.carrier :=
  ![range (BordismB.Colouring.inMap W), range (BordismB.Colouring.outMap W)]

/-- The range of the incoming end is the image of the zero level of the incoming collar. -/
theorem range_inMap (W : BordismB BordismB.circle BordismB.circle) :
    range (BordismB.Colouring.inMap W) = W.inCollar '' {p | p.1.1 0 = 0} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk], rfl⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    refine ⟨x, congrArg (fun s => W.inCollar (s, x)) ?_⟩
    apply Subtype.ext
    ext k
    fin_cases k
    simp only [mem_ofPred_eq] at ht
    simp [Manifold.halfLineMk, ht]

/-- The range of the outgoing end is the image of the zero level of the outgoing collar. -/
theorem range_outMap (W : BordismB BordismB.circle BordismB.circle) :
    range (BordismB.Colouring.outMap W) = W.outCollar '' {p | p.1.1 0 = 0} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk], rfl⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    refine ⟨x, congrArg (fun s => W.outCollar (s, x)) ?_⟩
    apply Subtype.ext
    ext k
    fin_cases k
    simp only [mem_ofPred_eq] at ht
    simp [Manifold.halfLineMk, ht]

/-- The boundary is the union of the two ends. -/
theorem boundary_eq_union (W : BordismB BordismB.circle BordismB.circle) :
    (𝓡∂ 2).boundary W.carrier = endSet W 0 ∪ endSet W 1 := by
  rw [W.boundary_eq, ← range_inMap, ← range_outMap]
  rfl

/-- The two ends are disjoint. -/
theorem disjoint_endSet (W : BordismB BordismB.circle BordismB.circle) :
    Disjoint (endSet W 0) (endSet W 1) :=
  show Disjoint (range (BordismB.Colouring.inMap W)) (range (BordismB.Colouring.outMap W)) from
    W.disjoint_range.mono
      (show range (BordismB.Colouring.inMap W) ⊆ range W.inCollar from
        range_subset_iff.2 fun x => ⟨(Manifold.halfLineMk 0, x), rfl⟩)
      (show range (BordismB.Colouring.outMap W) ⊆ range W.outCollar from
        range_subset_iff.2 fun x => ⟨(Manifold.halfLineMk 0, x), rfl⟩)

/-- An end is a whole component of the boundary. -/
theorem connectedComponentIn_endSet (W : BordismB BordismB.circle BordismB.circle) (i : Fin 2) :
    ∃ x ∈ (𝓡∂ 2).boundary W.carrier,
      connectedComponentIn ((𝓡∂ 2).boundary W.carrier) x = endSet W i := by
  have : ConnectedSpace BordismB.circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  have hpre : ∀ j, IsPreconnected (endSet W j) ∧ (endSet W j).Nonempty ∧ IsClosed (endSet W j) := by
    intro j
    fin_cases j
    · exact ⟨isPreconnected_range (BordismB.Colouring.inMap W).continuous, range_nonempty _,
        (isCompact_range (BordismB.Colouring.inMap W).continuous).isClosed⟩
    · exact ⟨isPreconnected_range (BordismB.Colouring.outMap W).continuous, range_nonempty _,
        (isCompact_range (BordismB.Colouring.outMap W).continuous).isClosed⟩
  obtain ⟨x, hx⟩ := (hpre i).2.1
  have hsub : ∀ j, endSet W j ⊆ (𝓡∂ 2).boundary W.carrier := by
    intro j
    rw [boundary_eq_union]
    fin_cases j
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨x, hsub i hx, Subset.antisymm ?_ ((hpre i).1.subset_connectedComponentIn hx (hsub i))⟩
  have hxK := mem_connectedComponentIn (hsub i hx)
  have hK : IsPreconnected (connectedComponentIn ((𝓡∂ 2).boundary W.carrier) x) :=
    isPreconnected_connectedComponentIn
  have hKF : connectedComponentIn ((𝓡∂ 2).boundary W.carrier) x ⊆ endSet W 0 ∪ endSet W 1 :=
    boundary_eq_union W ▸ connectedComponentIn_subset _ _
  intro z hz
  have key : ∀ j k : Fin 2, j ≠ k → x ∈ endSet W j → z ∈ endSet W k → False := by
    intro j k hjk hxj hzk
    obtain ⟨y, -, hy0, hy1⟩ : ((connectedComponentIn ((𝓡∂ 2).boundary W.carrier) x) ∩
        (endSet W 0 ∩ endSet W 1)).Nonempty := by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact isPreconnected_closed_iff.1 hK _ _ (hpre 0).2.2 (hpre 1).2.2 hKF ⟨x, hxK, hxj⟩
          ⟨z, hz, hzk⟩
      · exact isPreconnected_closed_iff.1 hK _ _ (hpre 0).2.2 (hpre 1).2.2 hKF ⟨z, hz, hzk⟩
          ⟨x, hxK, hxj⟩
      · exact absurd rfl hjk
    exact Set.disjoint_left.1 (disjoint_endSet W) hy0 hy1
  rcases hKF hz with h | h
  · by_contra hz'
    exact key i 0 (fun e => hz' (e ▸ h)) hx h
  · by_contra hz'
    exact key i 1 (fun e => hz' (e ▸ h)) hx h

/-- The open-closed cobordism of a bordism between two circles: the incoming end is an incoming
closed string and the outgoing end an outgoing one. -/
def ofBordism (W : BordismB BordismB.circle BordismB.circle) :
    OpenClosedBorderedSurface.{0} Unit where
  W := W.carrier
  orientation := W.orientation
  n := 2
  piece i := (endSet W i, Sum.inl (![true, false] i))
  label _ := none
  isPieceOf i := connectedComponentIn_endSet W i
  boundary_subset := by
    rw [boundary_eq_union]
    exact union_subset (fun z hz => mem_iUnion.2 ⟨0, hz⟩) fun z hz => mem_iUnion.2 ⟨1, hz⟩
  meet := by
    intro i j hij z hz
    have hd := Set.disjoint_left.1 (disjoint_endSet W)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (hd hz.1 hz.2).elim
    · exact (hd hz.2 hz.1).elim
    · exact absurd rfl hij
  ends_subset := fun _ z hz => hz.elim

/-- The incoming end is the only incoming string and the outgoing end the only outgoing one. -/
theorem isEnumeration_ofBordism (W : BordismB BordismB.circle BordismB.circle) :
    IsEnumeration (ofBordism W) (fun _ : Fin 1 => none) (fun _ : Fin 1 => none)
      (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) := by
  refine ⟨injective_of_subsingleton _, injective_of_subsingleton _,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro (k : Fin 2) s hk
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd hk.2.1 Bool.false_ne_true
  · intro (k : Fin 2) s hk
    fin_cases k
    · exact absurd hk.2.1 Bool.false_ne_true.symm
    · exact ⟨0, rfl⟩

end OpenClosedBorderedSurface

end
