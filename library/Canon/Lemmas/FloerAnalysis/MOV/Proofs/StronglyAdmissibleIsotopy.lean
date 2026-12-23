/-
Stages strongly admissible for one Spin^c structure have partners.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesJoined
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.StrongWinding

/-!
# Strong admissibility by isotopy, at a stage

On the surface of a Heegaard splitting a system of circles wound often enough is strongly admissible
for a class with finitely many given systems, on either side.  So at the sides, whose surfaces are
Heegaard surfaces, admissibility together with strong admissibility for a class has partners.

## Main definitions

* `FloerAnalysis.MOV.Stage.IsStronglyAdmissibleFor`: at a side, admissible, strongly for a class.

## Main results

* `FloerAnalysis.MOV.Stage.hasPartners_isStronglyAdmissibleFor`: the property has partners.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MOV

open HeegaardFloer.CurveFamily SpinAdmissible

namespace Stage

open Canon

variable {M : Canon.ClosedOrientedManifold 3}

/-- The stage is at a side, its diagram is admissible, and it is strongly admissible for the
class `s`. -/
def IsStronglyAdmissibleFor (o : Manifold.Orientation (𝓡 3) M.carrier)
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M) : Prop :=
  IsSide A.side ∧ A.diagram.IsAdmissible ∧ ∀ m,
    HeegaardFloer.IsStronglyAdmissible o (closure A.side) A.sideᶜ
      (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i)
      (A.map (A.diagram.w m)) s

/-- Two systems made admissible and strongly admissible with a moved one. -/
theorem exists_stronglyAdmissiblePartner (o : Manifold.Orientation (𝓡 3) M.carrier)
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M) (hside : IsSide A.side) {n : ℕ}
    (a a' b : Fin n → Circle → A.diagram.Surface) {z : Set A.diagram.Surface} (hz : z.Finite)
    (ha : IsSystem (range A.diagram.w ∪ z) a) (ha' : IsSystem (range A.diagram.w ∪ z) a')
    (hb : IsSystem (range A.diagram.w ∪ z) b) :
    ∃ b', IsSystem (range A.diagram.w ∪ z) b' ∧
      IsSmoothCircleIsotopy (range A.diagram.w ∪ z) b b' ∧ ∀ c : Bool,
        Crosses (if c then a else a') b' ∧
        (IsAdmissiblePair A.diagram (if c then a else a') b' ∧
          IsAdmissiblePair A.diagram b' (if c then a else a')) ∧
        ∀ m,
          HeegaardFloer.IsStronglyAdmissible o (closure A.side) A.sideᶜ
              (fun i => A.map ∘ (if c then a else a') i) (fun i => A.map ∘ b' i)
              (A.map (A.diagram.w m)) s ∧
            HeegaardFloer.IsStronglyAdmissible o (closure A.side) A.sideᶜ
              (fun i => A.map ∘ b' i) (fun i => A.map ∘ (if c then a else a') i)
              (A.map (A.diagram.w m)) s := by
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  set m₀ : Fin A.diagram.k := ⟨0, by rw [A.k_eq_one]; exact one_pos⟩
  have hw : range A.diagram.w = {A.diagram.w m₀} :=
    Subset.antisymm (range_subset_iff.2 fun m => congrArg A.diagram.w (hs.elim m _))
      (singleton_subset_iff.2 (mem_range_self _))
  have hS : closure A.side ∩ A.sideᶜ = range A.map := by
    rw [A.placed.range_eq, A.isOpen_side.frontier_eq]
    rfl
  obtain ⟨b', hb', hiso, h⟩ := exists_isSmoothCircleIsotopy_stronglyAdmissible
    A.placed.isEmbedding hS (liftsFromSurface_of_isHeegaardSplitting
      (A.isComplexHeegaardDiagram hside).isPointed.isHeegaardSplitting A.placed.isEmbedding
      hS.symm) o s
    ((finite_range A.diagram.w).union hz) (Or.inl (mem_range_self m₀))
    (α := fun c : Bool => if c then a else a') (fun c => by cases c <;> simpa) hb
  refine ⟨b', hb', hiso, fun c => ?_⟩
  obtain ⟨hx, hA, hS⟩ := h c
  rw [← hw] at hA
  exact ⟨hx, hA, fun m => by rw [hs.elim m m₀]; exact hS⟩

/-- **Strong admissibility for a class has partners.** -/
theorem hasPartners_isStronglyAdmissibleFor (o : Manifold.Orientation (𝓡 3) M.carrier)
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    HasPartners fun X : Stage M => X.IsStronglyAdmissibleFor o s where
  upper A hside n a a' b z hz hn ha ha' hb hna hna' hnb := by
    obtain ⟨b', hb', hiso, h⟩ := exists_stronglyAdmissiblePartner o s A hside a a' b hz ha ha' hb
    obtain ⟨hx, ⟨hA, -⟩, hS⟩ := h true
    obtain ⟨hx', ⟨hA', -⟩, hS'⟩ := h false
    have hnb' := hnb.of_isotopy (fun x _ => (A.map_mem x).2) hiso
    exact ⟨b', hiso, ⟨hn, ha.mono subset_union_left, hb'.mono subset_union_left, hx, hna, hnb'⟩,
      ⟨hn, ha'.mono subset_union_left, hb'.mono subset_union_left, hx', hna', hnb'⟩,
      ⟨hside, hA, fun m => (hS m).1⟩, ⟨hside, hA', fun m => (hS' m).1⟩⟩
  lower A hside n b b' a z hz hn hb hb' ha hnb hnb' hna := by
    obtain ⟨a', ha', hiso, h⟩ := exists_stronglyAdmissiblePartner o s A hside b b' a hz hb hb' ha
    obtain ⟨hx, ⟨-, hA⟩, hS⟩ := h true
    obtain ⟨hx', ⟨-, hA'⟩, hS'⟩ := h false
    have hna' := hna.of_isotopy (fun x _ => (A.map_mem x).1) hiso
    exact ⟨a', hiso, ⟨hn, ha'.mono subset_union_left, hb.mono subset_union_left, crosses_symm hx,
      hna', hnb⟩, ⟨hn, ha'.mono subset_union_left, hb'.mono subset_union_left, crosses_symm hx',
      hna', hnb'⟩, ⟨hside, hA, fun m => (hS m).2⟩, ⟨hside, hA', fun m => (hS' m).2⟩⟩

end Stage

end FloerAnalysis.MOV

end
