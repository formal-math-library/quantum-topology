/-
Faces of a set that is changed inside a window.
-/
import Canon.Lemmas.Port.Manifold.Surface.OpenPlane
import Canon.Lemmas.Topology.ConvexPuncture
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Faces under a change inside a window

Let a closed set be made smaller inside an open window, so that each piece of the window off the
smaller set is a plane whose old points are connected.  Then each new face is an
old face with some of these pieces, a plane as a union of planes along connected overlaps.

Route: simple connectedness of such unions, and open simply connected surfaces are planes.

## Main results

* `FieldTheoryResults.RTDefect.nonempty_homeomorph_union_plane`: two planes with a connected overlap.
* `FieldTheoryResults.RTDefect.planeFaces_of_window`: the faces after the change.
-/

open Set Topology

namespace FieldTheoryResults.RTDefect

variable {X : Type*} [TopologicalSpace X]

/-- A set homeomorphic to the plane has charts to the plane around its points, is simply
connected and is σ-compact. -/
theorem isSimplyConnected_and_isSigmaCompact_of_homeomorph_plane {A : Set X}
    (e : A ≃ₜ ℝ × ℝ) : IsSimplyConnected A ∧ IsSigmaCompact A := by
  refine ⟨?_, isSigmaCompact_iff_sigmaCompactSpace.2 ?_⟩
  · have : SimplyConnectedSpace A := e.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
    exact this
  · exact e.isClosedEmbedding.sigmaCompactSpace

/-- **Two planes with a connected overlap** form a plane, unless their union is compact. -/
theorem nonempty_homeomorph_union_plane [T2Space X] [LocallyPathConnectedSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (a : A ≃ₜ ℝ × ℝ) (b : B ≃ₜ ℝ × ℝ)
    (hAB : IsConnected (A ∩ B)) (hnc : ¬ IsCompact (A ∪ B)) :
    Nonempty ((A ∪ B : Set X) ≃ₜ ℝ × ℝ) := by
  obtain ⟨hAs, hAc⟩ := isSimplyConnected_and_isSigmaCompact_of_homeomorph_plane a
  obtain ⟨hBs, hBc⟩ := isSimplyConnected_and_isSigmaCompact_of_homeomorph_plane b
  have : SimplyConnectedSpace (A ∪ B : Set X) :=
    isSimplyConnected_union hA hB hAs hBs ((hA.inter hB).isConnected_iff_isPathConnected.1 hAB)
  have : SigmaCompactSpace (A ∪ B : Set X) := isSigmaCompact_iff_sigmaCompactSpace.1 (by
    rw [union_eq_iUnion]
    exact isSigmaCompact_iUnion _ fun c => by cases c <;> assumption)
  have hcharts : Port.HasPlaneCharts (A ∪ B : Set X) := by
    have chart : ∀ {D : Set X}, IsOpen D → D ⊆ A ∪ B → (D ≃ₜ ℝ × ℝ) → ∀ x : (A ∪ B : Set X),
        (x : X) ∈ D → ∃ e : OpenPartialHomeomorph (A ∪ B : Set X) ℂ, x ∈ e.source := by
      intro D hD hsub f x hx
      let ι : D → (A ∪ B : Set X) := inclusion hsub
      have hι : IsOpenEmbedding ι :=
        ⟨IsEmbedding.inclusion hsub, by
          rw [range_inclusion]
          exact hD.preimage continuous_subtype_val⟩
      have : Nonempty D := ⟨⟨x, hx⟩⟩
      refine ⟨(hι.toOpenPartialHomeomorph ι).symm.trans
        (f.trans Complex.equivRealProdCLM.toHomeomorph.symm).toOpenPartialHomeomorph, ?_⟩
      simpa [ι, range_inclusion] using hx
    exact fun x => x.2.elim (chart hA subset_union_left a x) (chart hB subset_union_right b x)
  obtain ⟨g⟩ := hcharts.nonempty_homeomorph_complex fun h =>
    hnc (isCompact_iff_compactSpace.2 h)
  exact ⟨g.symm.trans Complex.equivRealProdCLM.toHomeomorph⟩

/-- **The faces after a change inside a window.**  `T` is a closed part of `S` with the same
points off the window `W`.  The pieces `Q` of the window off `T` are planes, finitely many of
them have points off `S`, and the points of each off `S` are connected.  If the faces of `S` are
planes, so are those of `T`. -/
theorem planeFaces_of_window [T2Space X] [LocallyPathConnectedSpace X] {ι : Type*}
    {S T W : Set X} {Q : ι → Set X} (hS : IsClosed S) (hTS : T ⊆ S)
    (hoff : S \ W ⊆ T) (hW : IsPreconnected W) (hWT : (W ∩ T).Nonempty)
    (hcover : W \ T = ⋃ i, Q i) (hQ : ∀ i, IsOpen (Q i))
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hplane : ∀ i, Nonempty (Q i ≃ₜ ℝ × ℝ))
    (hmeet : ∀ i, IsPreconnected (Q i \ S)) (hfin : {i | (Q i \ S).Nonempty}.Finite)
    (hfaces : ∀ x ∉ S, Nonempty (connectedComponentIn Sᶜ x ≃ₜ ℝ × ℝ)) :
    ∀ x ∉ T, Nonempty (connectedComponentIn Tᶜ x ≃ₜ ℝ × ℝ) := by
  classical
  intro x hx
  have hQsub : ∀ i, Q i ⊆ W \ T := fun i => hcover ▸ subset_iUnion Q i
  have hTc : ∀ w, w ∉ T → w ∈ S → ∃ i, w ∈ Q i := fun w hwT hwS => by
    have hwW : w ∈ W := by_contra fun h => hwT (hoff ⟨hwS, h⟩)
    exact mem_iUnion.1 (hcover.subset ⟨hwW, hwT⟩)
  by_cases hlone : ∃ i, x ∈ Q i ∧ ¬ (Q i \ S).Nonempty
  · -- a piece inside the old set is a face
    obtain ⟨i, hxi, hi⟩ := hlone
    obtain ⟨e⟩ := hplane i
    suffices h : connectedComponentIn Tᶜ x = Q i by rw [h]; exact ⟨e⟩
    have hc : IsPreconnected (Q i) := by
      rw [← Subtype.range_coe (s := Q i)]
      have : PreconnectedSpace (Q i) :=
        e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
      exact isPreconnected_range continuous_subtype_val
    refine Subset.antisymm ?_
      (hc.subset_connectedComponentIn hxi fun w hw => (hQsub i hw).2)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hQ i)
      (hS.isOpen_compl.union (isOpen_biUnion (s := {j | j ≠ i}) fun j _ => hQ j))
      (disjoint_left.2 ?_) (fun w hw => ?_) ⟨x, mem_connectedComponentIn hx, hxi⟩
    · rintro w hwi (hwS | hwQ)
      · exact hi ⟨w, hwi, hwS⟩
      · obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hwQ
        exact disjoint_left.1 (hdisj (Ne.symm hj)) hwi hwj
    · by_cases hwS : w ∈ S
      · obtain ⟨j, hj⟩ := hTc w (connectedComponentIn_subset _ _ hw) hwS
        by_cases hji : j = i
        exacts [Or.inl (hji ▸ hj), Or.inr (Or.inr (mem_biUnion (x := j) hji hj))]
      · exact Or.inr (Or.inl hwS)
  -- an old face for the point
  obtain ⟨y, hy, hyx⟩ : ∃ y, y ∉ S ∧ (y = x ∨ ∃ i, x ∈ Q i ∧ y ∈ Q i) := by
    by_cases hxS : x ∈ S
    · obtain ⟨i, hi⟩ := hTc x hx hxS
      obtain ⟨y, hy⟩ := not_not.1 fun h => hlone ⟨i, hi, h⟩
      exact ⟨y, hy.2, Or.inr ⟨i, hi, hy.1⟩⟩
    · exact ⟨x, hxS, Or.inl rfl⟩
  set O := connectedComponentIn Sᶜ y with hOdef
  have hOopen : IsOpen O := hS.isOpen_compl.connectedComponentIn
  have hyO : y ∈ O := mem_connectedComponentIn hy
  have hOsub : O ⊆ Tᶜ :=
    (connectedComponentIn_subset _ _).trans (compl_subset_compl.2 hTS)
  -- a piece which meets it meets it in its old points
  have hmem : ∀ i, (Q i ∩ O).Nonempty → Q i ∩ O = Q i \ S := fun i ⟨z, hzQ, hzO⟩ => by
    refine Subset.antisymm (fun w hw => ⟨hw.1, connectedComponentIn_subset _ _ hw.2⟩)
      fun w hw => ⟨hw.1, ?_⟩
    have hzS : z ∉ S := connectedComponentIn_subset _ _ hzO
    rw [hOdef, connectedComponentIn_eq hzO]
    exact (hmeet i).subset_connectedComponentIn ⟨hzQ, hzS⟩ (fun v hv => hv.2) hw
  set K : Set ι := {i | (Q i ∩ O).Nonempty}
  have hK : K.Finite := hfin.subset fun i ⟨z, hz⟩ => ⟨z, (hmem i ⟨z, hz⟩).subset hz⟩
  set U : Set X := O ∪ ⋃ i ∈ K, Q i
  have hxU : x ∈ U := by
    rcases hyx with rfl | ⟨i, hxi, hyi⟩
    exacts [Or.inl hyO, Or.inr (mem_biUnion (x := i) (show i ∈ K from ⟨y, hyi, hyO⟩) hxi)]
  -- unions of the old face with some of its pieces are planes
  have hgrow : ∀ J : Finset ι, ↑J ⊆ K →
      Nonempty ((O ∪ ⋃ i ∈ J, Q i : Set X) ≃ₜ ℝ × ℝ) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      rw [show (⋃ i ∈ (∅ : Finset ι), Q i) = ∅ from Set.ext fun w => by simp, union_empty]
      exact hfaces y hy
    | @insert j J hj ih =>
      intro hsub
      rw [Finset.coe_insert, insert_subset_iff] at hsub
      obtain ⟨e⟩ := ih hsub.2
      obtain ⟨f⟩ := hplane j
      set V : Set X := O ∪ ⋃ i ∈ J, Q i
      have hV : IsOpen V := hOopen.union (isOpen_biUnion fun i _ => hQ i)
      have hVj : V ∩ Q j = Q j ∩ O := by
        refine Subset.antisymm ?_ fun w hw => ⟨Or.inl hw.2, hw.1⟩
        rintro w ⟨hw | hw, hwj⟩
        · exact ⟨hwj, hw⟩
        · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw
          exact absurd hwj (disjoint_left.1 (hdisj (fun h : i = j => hj (h ▸ hi))) hwi)
      have hnc : ¬ IsCompact (V ∪ Q j) := fun hc => by
        obtain ⟨w, hwW, hwT⟩ := hWT
        obtain ⟨z, hz⟩ := hsub.1
        have hsubT : V ∪ Q j ⊆ Tᶜ := union_subset
          (union_subset hOsub (iUnion₂_subset fun i _ v hv => (hQsub i hv).2))
          fun v hv => (hQsub j hv).2
        exact hsubT (hW.subset_isClopen ⟨hc.isClosed, hV.union (hQ j)⟩
          ⟨z, (hQsub j hz.1).1, Or.inr hz.1⟩ hwW) hwT
      have hconn : IsConnected (V ∩ Q j) := by
        obtain ⟨z, hz⟩ := hsub.1
        rw [hVj]
        exact ⟨⟨z, hz⟩, (hmem j hsub.1) ▸ hmeet j⟩
      obtain ⟨g⟩ := nonempty_homeomorph_union_plane hV (hQ j) e f hconn hnc
      refine ⟨(Homeomorph.setCongr ?_).trans g⟩
      rw [Finset.set_biUnion_insert, union_assoc, union_comm (⋃ i ∈ J, Q i)]
  obtain ⟨e⟩ := hgrow hK.toFinset (by simp)
  have hU : (O ∪ ⋃ i ∈ hK.toFinset, Q i) = U := by simp [U]
  rw [hU] at e
  -- they are all of the new face
  suffices h : connectedComponentIn Tᶜ x = U by rw [h]; exact ⟨e⟩
  have hUc : IsPreconnected U := by
    rw [← Subtype.range_coe (s := U)]
    have : PreconnectedSpace U :=
      e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    exact isPreconnected_range continuous_subtype_val
  have hUT : U ⊆ Tᶜ := union_subset hOsub (iUnion₂_subset fun i _ v hv => (hQsub i hv).2)
  refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hxU hUT)
  -- the other faces and pieces are open and apart
  set R : Set X := (Sᶜ \ O) ∪ ⋃ i ∈ Kᶜ, Q i
  have hRopen : IsOpen R := by
    refine IsOpen.union (isOpen_iff_forall_mem_open.2 fun w hw => ?_)
      (isOpen_biUnion fun i _ => hQ i)
    refine ⟨connectedComponentIn Sᶜ w, fun v hv => ⟨connectedComponentIn_subset _ _ hv,
      fun hvO => hw.2 ?_⟩, hS.isOpen_compl.connectedComponentIn,
      mem_connectedComponentIn hw.1⟩
    rw [hOdef, connectedComponentIn_eq hvO, ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hw.1
  have hdUR : Disjoint U R := by
    refine disjoint_left.2 ?_
    rintro w (hwO | hwQ) (⟨hwS, hwn⟩ | hwR)
    · exact hwn hwO
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hwR
      exact hi ⟨w, hwi, hwO⟩
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hwQ
      exact hwn ((hmem i hi).symm.subset ⟨hwi, hwS⟩).2
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hwQ
      obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hwR
      exact disjoint_left.1 (hdisj (fun h : i = j => hj (h ▸ hi))) hwi hwj
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hOopen.union (isOpen_biUnion fun i _ => hQ i)) hRopen hdUR (fun w hw => ?_)
    ⟨x, mem_connectedComponentIn hx, hxU⟩
  by_cases hwS : w ∈ S
  · obtain ⟨i, hi⟩ := hTc w (connectedComponentIn_subset _ _ hw) hwS
    by_cases hiK : i ∈ K
    exacts [Or.inl (Or.inr (mem_biUnion hiK hi)), Or.inr (Or.inr (mem_biUnion hiK hi))]
  · by_cases hwO : w ∈ O
    exacts [Or.inl (Or.inl hwO), Or.inr (Or.inl ⟨hwS, hwO⟩)]

end FieldTheoryResults.RTDefect
