import Canon.Lemmas.Tangle.CutOpenFaces
import Canon.Lemmas.StateCircles.CableCutFaces
import Canon.Lemmas.StateCircles.Bigon
import Canon.Lemmas.Perm.CycleTransfer

/-!
# A cable cut open along the parallel copies of an arc

Let `E` be a link diagram whose darts are identified with the darts of the cable with `m`
copies of a diagram in the dart model of `Canon.Lemmas.StateCircles.Cable`, compatibly with the
arcs and the two smoothings; the blackboard cable of a link diagram with `m` copies of every
component is of this kind.  The `m` parallel copies of the arc at a dart `d₀` of the model are
cut (`Diagram.PD.modelCutDart`, `Diagram.PD.cutOpen`).  Then the Kauffman state sum of the cut
diagram closed up by a pairing `κ` of its end points is the state sum of the model in which the
cut copies are closed up by `κ` (`Diagram.PD.closedSumAt_cutOpen_model`).

If the oriented strand leaves its crossing at `d₀`, the face of `E` on the right of the `j`-th
cut arc is the quadrilateral between the copies `j - 1` and `j`
(`Diagram.PD.facePerm_sq_modelCutDart`), and these faces are different
(`Diagram.PD.not_sameCycle_modelCutDart`).  So the cut diagram, drawn with the region outside
the strip contracted to a vertex, has `m - 1` more faces than `E`
(`Diagram.PD.numCycles_face_cutOpen_model`), as a diagram drawn in the strip must.
-/

/-- A sum over the subsets of a finite type is the sum over their indicator functions. -/
theorem Finset.sum_filter_eq_false_eq_sum_powerset {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (f : Finset ι → M) :
    ∑ s : ι → Bool, f (Finset.univ.filter fun c => s c = false) =
      ∑ T ∈ (Finset.univ : Finset ι).powerset, f T := by
  refine Finset.sum_bij' (fun s _ => Finset.univ.filter fun c => s c = false)
    (fun T _ c => decide (c ∉ T)) (fun s _ => Finset.mem_powerset.2 (Finset.subset_univ _))
    (fun T _ => Finset.mem_univ _) (fun s _ => ?_) (fun T _ => ?_) (fun s _ => rfl)
  · funext c
    cases hs : s c <;> simp [hs]
  · ext c
    simp

namespace Diagram

namespace PD

open StateCircles

variable (E : PD) {H : Type*} {α a b : H → H} {t : H → Bool} (h : Cable.IsBase α a b t) {m : ℕ}
  {out : H → Bool} (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)
  (e : E.Dart ≃ H × Fin m × Fin m)
  (he : ∀ u, e (E.edge u) = Cable.edge α a b t m (e u))

/-- The darts of a diagram `E`, identified with the cable of a model by `e`, at which the `m`
parallel copies of the arc at the dart `d₀` of the model start: the `j`-th copy, counted from a
fixed side of the strand directed by `out`. -/
def modelCutDart (e : E.Dart ≃ H × Fin m × Fin m) (t out : H → Bool) (d₀ : H) (j : Fin m) :
    E.Dart :=
  e.symm (Cable.strandDart t out m (d₀, j))

include h ho_α ho_ab he in
/-- The darts at the two ends of the parallel copies of the arc at `d₀` are the darts
`StateCircles.Cable.cutDart` of the model. -/
theorem equiv_modelCutDart (d₀ : H) (p : Fin m ⊕ Fin m) :
    e (Sum.elim (E.modelCutDart e t out d₀) (E.edge ∘ E.modelCutDart e t out d₀) p) =
      Cable.cutDart α t out m d₀ p := by
  rcases p with i | i
  · exact e.apply_symm_apply _
  · have h1 := he (E.modelCutDart e t out d₀ i)
    have h2 : e (E.modelCutDart e t out d₀ i) = Cable.strandDart t out m (d₀, i) :=
      e.apply_symm_apply _
    rw [h2] at h1
    exact h1.trans (Cable.edge_strandDart h m ho_α ho_ab d₀ i)

/-- The parallel copies of an arc start at different darts. -/
theorem modelCutDart_injective (d₀ : H) : Function.Injective (E.modelCutDart e t out d₀) :=
  fun _ _ hij => Cable.strandDart_injective m d₀ (e.symm.injective hij)

include h ho_α ho_ab he in
/-- The parallel copies of an arc are different arcs. -/
theorem edge_modelCutDart_ne (d₀ : H) (i j : Fin m) :
    E.edge (E.modelCutDart e t out d₀ i) ≠ E.modelCutDart e t out d₀ j := by
  intro hij
  have h1 := E.equiv_modelCutDart h ho_α ho_ab e he d₀ (Sum.inr i)
  have h2 := E.equiv_modelCutDart h ho_α ho_ab e he d₀ (Sum.inl j)
  have h3 : Cable.cutDart α t out m d₀ (Sum.inr i) = Cable.cutDart α t out m d₀ (Sum.inl j) := by
    rw [← h1, ← h2]
    exact congrArg e hij
  exact Sum.inr_ne_inl (Cable.cutDart_injective h m d₀ h3)

include h ho_α ho_ab he in
/-- **The circles of a cut cable closed up, in the model.**  For every state `s`, the diagram
cut along the parallel copies of the arc at `d₀` and closed up by `κ` has the circles of the
model with the cut copies closed up by `κ`, the crossings with `s c = false` being smoothed by
`a` and the others by `b`. -/
theorem numCircles_cutOpen_model
    (hA : ∀ u, e (E.smooth (fun _ => false) u) = Cable.pairA a m (e u))
    (hB : ∀ u, e (E.smooth (fun _ => true) u) = Cable.pairB b m (e u)) (d₀ : H)
    (hx : Function.Injective (E.modelCutDart e t out d₀))
    (hxe : ∀ i j, E.edge (E.modelCutDart e t out d₀ i) ≠ E.modelCutDart e t out d₀ j)
    (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m) (s : E.State) :
    StateCircles.numCircles (E.cutOpen hx hxe).edge
        (Sum.map ((E.cutOpen hx hxe).smooth s) κ) =
      StateCircles.numCircles (Cable.cutEdge α a b t out m d₀ κ)
        (triPairing (Cable.pairA a m) (Cable.pairB b m) (fun y => (e.symm y).1)
          (liveState (fun _ => 0) Finset.univ (Finset.univ.filter fun c => s c = false))) := by
  classical
  have : Finite (H × Fin m × Fin m) := Finite.of_equiv _ e
  have hF2 : ∀ p, e (Sum.elim (E.modelCutDart e t out d₀) (E.edge ∘ E.modelCutDart e t out d₀) p) =
      Cable.cutDart α t out m d₀ p := E.equiv_modelCutDart h ho_α ho_ab e he d₀
  have hatt := E.injective_elim_edge_comp hx hxe
  rw [cutOpen_smooth, numCircles_cutOpen]
  refine (Contraction.numCircles_congr _ _ _ _ e (fun u => ?_) (fun u => ?_)).symm
  · by_cases hu : ∃ p, Sum.elim (E.modelCutDart e t out d₀)
        (E.edge ∘ E.modelCutDart e t out d₀) p = u
    · obtain ⟨p, rfl⟩ := hu
      rw [rewire_att E.edge hatt, hF2, hF2]
      exact (rewire_att _ (Cable.cutDart_injective h m d₀) κ p).symm
    · have hu' : ∀ p, Sum.elim (E.modelCutDart e t out d₀)
          (E.edge ∘ E.modelCutDart e t out d₀) p ≠ u := fun p hp => hu ⟨p, hp⟩
      rw [rewire_of_forall_ne E.edge κ hu', he]
      refine (rewire_of_forall_ne _ κ fun p hp => hu' p ?_).symm
      exact e.injective ((hF2 p).trans hp)
  · have hcr : (e.symm (e u)).1 = u.1 := by rw [Equiv.symm_apply_apply]
    cases hs : s u.1
    · have e1 : E.smooth s u = E.smooth (fun _ => false) u := by
        unfold Diagram.PD.smooth
        rw [hs]
      rw [e1, hA]
      refine (triPairing_zero ?_).symm
      show liveState (fun _ => 0) Finset.univ _ (e.symm (e u)).1 = 0
      rw [hcr]
      exact liveState_of_mem (Finset.mem_univ _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
    · have e1 : E.smooth s u = E.smooth (fun _ => true) u := by
        unfold Diagram.PD.smooth
        rw [hs]
      rw [e1, hB]
      refine (triPairing_one ?_).symm
      show liveState (fun _ => 0) Finset.univ _ (e.symm (e u)).1 = 1
      rw [hcr]
      exact liveState_of_notMem (Finset.mem_univ _) (fun hmem => by
        rw [Finset.mem_filter, hs] at hmem
        exact absurd hmem.2 (by decide))

include h ho_α ho_ab he in
/-- **The state sum of a cut cable closed up, in the model.**  Let `E` be a diagram without
closed components without crossings, identified with the cable of a model.  The Kauffman state
sum of `E` cut along the parallel copies of the arc at `d₀` and closed up by a map `κ` of the
end points is the state sum of the model with the cut copies closed up by `κ`. -/
theorem closedSumAt_cutOpen_model {R : Type*} [CommRing R] (A : Rˣ) (hE : E.loops = 0)
    (hA : ∀ u, e (E.smooth (fun _ => false) u) = Cable.pairA a m (e u))
    (hB : ∀ u, e (E.smooth (fun _ => true) u) = Cable.pairB b m (e u)) (d₀ : H)
    (hx : Function.Injective (E.modelCutDart e t out d₀))
    (hxe : ∀ i j, E.edge (E.modelCutDart e t out d₀ i) ≠ E.modelCutDart e t out d₀ j)
    (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m) :
    (E.cutOpen hx hxe).closedSumAt A κ =
      stateSumAt A (Cable.cutEdge α a b t out m d₀ κ) (Cable.pairA a m) (Cable.pairB b m)
        (fun y => (e.symm y).1) (fun _ => 0) Finset.univ := by
  classical
  show ∑ s : E.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (E.loops + StateCircles.numCircles
        (E.cutOpen hx hxe).edge (Sum.map ((E.cutOpen hx hxe).smooth s) κ)) = _
  unfold stateSumAt
  rw [← Finset.sum_filter_eq_false_eq_sum_powerset]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcard : (Finset.univ.filter fun c => s c = true).card =
      (Finset.univ : Finset E.Crossing).card - (Finset.univ.filter fun c => s c = false).card := by
    have e2 : (Finset.univ.filter fun c => s c = true) =
        (Finset.univ : Finset E.Crossing) \ Finset.univ.filter fun c => s c = false := by
      ext c
      simp
    rw [e2, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  rw [hE, zero_add, E.numCircles_cutOpen_model h ho_α ho_ab e he hA hB d₀ hx hxe κ s, hcard]

/-!
### The faces between the cut arcs
-/

section Faces

variable (hφ : ∀ u, e ((E.rotPerm * E.edgePerm) u) = Cable.facePerm h m (e u))

include ho_α ho_ab he hφ in
/-- **The face on the right of a cut arc.**  If the oriented strand leaves its crossing at
`d₀`, two steps around a face of the diagram from the start of the `j`-th parallel copy of the
arc at `d₀`, `j > 0`, lead to the other end of the copy before it. -/
theorem facePerm_sq_modelCutDart (d₀ : H) (ho : out d₀ = true) (j : Fin m) (hj : 0 < (j : ℕ)) :
    ((E.rotPerm * E.edgePerm) ^ 2) (E.modelCutDart e t out d₀ j) =
      E.edge (E.modelCutDart e t out d₀ ⟨j - 1, by omega⟩) := by
  apply e.injective
  have h1 := E.equiv_modelCutDart h ho_α ho_ab e he d₀ (Sum.inr ⟨(j : ℕ) - 1, by omega⟩)
  rw [pow_two, Equiv.Perm.mul_apply, hφ, hφ]
  refine Eq.trans ?_ h1.symm
  have h2 : e (E.modelCutDart e t out d₀ j) = Cable.strandDart t out m (d₀, j) :=
    e.apply_symm_apply _
  rw [h2]
  exact Cable.facePerm_facePerm_strandDart_of_out h m ho_α ho_ab d₀ ho j hj

include ho_α ho_ab hφ in
/-- **The faces on the right of the cut arcs are different faces.**  If the oriented strand
leaves its crossing at `d₀`, the starts of the `j`-th and the `i`-th parallel copy of the arc
at `d₀`, for `j > 0` and `i ≠ j`, do not lie on one face of the diagram. -/
theorem not_sameCycle_modelCutDart (d₀ : H) (ho : out d₀ = true) {i j : Fin m}
    (hj : 0 < (j : ℕ)) (hij : i ≠ j) :
    ¬ (E.rotPerm * E.edgePerm).SameCycle (E.modelCutDart e t out d₀ j)
      (E.modelCutDart e t out d₀ i) := by
  intro hs
  have key := (Equiv.Perm.sameCycle_iff_of_semiconj (E.rotPerm * E.edgePerm)
    (Cable.facePerm h m) e e.symm
    (fun u => ⟨1, by rw [zpow_one, hφ]⟩)
    (fun y => ⟨1, by rw [zpow_one, Equiv.eq_symm_apply, hφ, Equiv.apply_symm_apply]⟩)
    (fun u => by rw [Equiv.symm_apply_apply]) _ _).1 hs
  have h2 : ∀ i, e (E.modelCutDart e t out d₀ i) = Cable.strandDart t out m (d₀, i) :=
    fun i => e.apply_symm_apply _
  rw [h2, h2] at key
  exact Cable.not_sameCycle_facePerm_strandDart h m ho_α ho_ab d₀ ho hj hij key

include h ho_α ho_ab he hφ in
/-- **The faces of a cut cable.**  If the oriented strand leaves its crossing at `d₀`, the
diagram cut along the `m` parallel copies of the arc at `d₀`, drawn with the region outside the
strip contracted to a vertex, has `m - 1` more faces than the diagram: the quadrilaterals
between neighbouring copies are cut in two. -/
theorem numCycles_face_cutOpen_model (d₀ : H) (ho : out d₀ = true)
    (hx : Function.Injective (E.modelCutDart e t out d₀))
    (hxe : ∀ i j, E.edge (E.modelCutDart e t out d₀ i) ≠ E.modelCutDart e t out d₀ j) :
    numCycles ((E.cutOpen hx hxe).rotPerm * (E.cutOpen hx hxe).edgePerm) =
      numCycles (E.rotPerm * E.edgePerm) + (m - 1) := by
  refine E.numCycles_face_cutOpen hx hxe (fun j hj => ?_) (fun i j hi hj hij => ?_)
  · have h1 := E.facePerm_sq_modelCutDart h ho_α ho_ab e he hφ d₀ ho ⟨j + 1, hj⟩
      (Nat.succ_pos j)
    exact ⟨2, h1⟩
  · refine E.not_sameCycle_modelCutDart h ho_α ho_ab e hφ d₀ ho (Nat.succ_pos i) fun e' => ?_
    have e2 : j + 1 = i + 1 := congrArg Fin.val e'
    omega

end Faces

end PD

end Diagram
