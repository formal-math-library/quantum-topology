/-
The labels at which only given walls meet.
-/
import Canon.DefectTQFT.Bord.Restriction
import Canon.Lemmas.FurtherTheory.RTDefect.Spheres

/-!
# Labels with given walls

The labels of theories with surface defects at which only the walls of a set `W` meet form defect
data of their own.

## Main definitions

* `DefectTQFT.RTDefect.labelsWith P E W`: these labels.

## Main results

* `DefectTQFT.RTDefect.adjacency_mem_range_labelsWith`: the spheres around them have no others.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The labels of regions, the walls in `W`, and the lines and points at which no others meet. -/
def labelsWith (W : Set (WallLabel P)) : ∀ i, Set (rtLabels P E (InvariantState P E) i)
  | 0 => {x | ∀ s w, x.1.1.sphere.label s = some ⟨2, w⟩ → w ∈ W}
  | 1 => {x | ∀ i, (LineLabel.wall x i).1 ∈ W}
  | 2 => W
  | 3 => Set.univ

variable {P E} in
/-- The walls of a line on a drawn sphere are walls of this sphere. -/
theorem exists_label_wall (d : SphereDrawing P E) {s : Finset ℕ} {x : LineLabel P E}
    (h : d.sphere.label s = some ⟨1, x⟩) (i : Fin x.size) :
    ∃ t, d.sphere.label t = some ⟨2, (x.wall i).1⟩ := by
  obtain ⟨v, rfl⟩ : ∃ v, s = {v} := Finset.card_eq_one.1 (le_antisymm
    (Nat.le_of_succ_le_succ (d.sphere.card_le h))
    (Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [h]; rfl)))))
  obtain ⟨j, hj, hv⟩ := List.mem_iff_getElem.1 (d.mem_marks v x h)
  have hp := d.isPuncture _ ⟨j, hj⟩
  have hv : (d.marks _)[(⟨j, hj⟩ : Fin _)] = v := hv
  rw [hv] at hp
  rcases hX : d.strand _ ⟨j, hj⟩ with ⟨y, hy⟩ | w
  · rw [hX] at hp
    cases hp.label_point.1.symm.trans h
    obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hp.label_ends
    have hi : (i : ℕ) < (List.ofFn fun i => ((y.wall i).1, y.sign i)).length := by
      rw [List.length_ofFn]
      exact i.2
    exact ⟨_, (hg i (hl.trans_gt hi) hi).1.trans (congrArg (fun w : WallLabel P × ℤˣ =>
      (some ⟨2, w.1⟩ : Option (Σ i, HigherLabel P E i))) (List.get_ofFn _ _))⟩
  · rw [hX] at hp
    cases hp.label_point.1.symm.trans h

/-- The spheres around these labels have no other labels. -/
theorem adjacency_mem_range_labelsWith (W : Set (WallLabel P)) (i : Fin 3)
    (x : labelsWith P E W i.castSucc) :
    drawnAdjacency P E (fun x : InvariantState P E => x.1.1) i x.1 1 ∈
      Set.range (Class.mapLabel fun i (y : labelsWith P E W i) => y.1) := by
  match i, x with
  | 0, ⟨x, hx⟩ =>
    obtain ⟨K, hK⟩ := FurtherTheory.exists_mapLabel_eq (L := fun i => labelsWith P E W i)
      (f := fun i x => x.1) (Q := (x.1.1.sphere.mapLabel (higherLabelIn P E _) :
        StratifiedComplex (rtLabels P E (InvariantState P E)) 1)) fun s y hs => by
      obtain ⟨⟨j, z⟩, hz, rfl⟩ := Option.map_eq_some_iff.1 hs
      match j, z with
      | 0, z => exact z.elim
      | 1, z => exact ⟨⟨z, fun i => (exists_label_wall x.1.1 hz i).elim fun t => hx t _⟩, rfl⟩
      | 2, z => exact ⟨⟨z, hx s z hz⟩, rfl⟩
      | 3, z => exact ⟨⟨z, trivial⟩, rfl⟩
    exact ⟨.mk K, congrArg Class.mk hK⟩
  | 1, ⟨x, hx⟩ =>
    let x : LineLabel P E := x
    exact ⟨.mk (circleSphere (L := fun i => labelsWith P E W i)
      (fun i => (⟨(x.wall i).1, hx i⟩, x.sign i))
      fun j => ⟨x.region (Fin.ofNat _ (j + 1)), trivial⟩).reverse,
      congrArg Class.mk ((mapLabel_reverse _ _).trans
        (congrArg StratifiedComplex.reverse (FurtherTheory.RTDefect.mapLabel_circleSphere _ _ _)))⟩
  | 2, ⟨w, hw⟩ =>
    let w : WallLabel P := w
    exact ⟨.mk (twoPointSphere (L := fun i => labelsWith P E W i) ⟨w.source, trivial⟩
      ⟨w.target, trivial⟩),
      congrArg Class.mk (FurtherTheory.RTDefect.mapLabel_twoPointSphere _ _ _)⟩

end DefectTQFT.RTDefect

end
