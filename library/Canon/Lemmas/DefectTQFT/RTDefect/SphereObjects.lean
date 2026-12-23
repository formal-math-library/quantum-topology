/-
The spheres around points are the spheres among the objects of the category of defect bordisms.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.SphereClasses
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso
import Canon.Lemmas.FurtherNotions.RTDefect.WallSides

/-!
# The spheres around points as decorated surfaces

The objects of the category of defect bordisms of regions, walls and lines are surfaces with
regions, walls and points of lines.  The spheres that may surround a point are those objects whose
underlying surface is a sphere.

## Main results

* `DefectTQFT.RTDefect.mem_defectSpheres_iff`: the spheres as objects.
* `DefectTQFT.RTDefect.mk_mem_defectSpheres_iff`: any triangulation decides.
* `DefectTQFT.RTDefect.label_incident_of_mem_defectSpheres`: the labels of incident strata.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open StratifiedComplex FurtherTheory.RTDefect FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- **`DefectTQFT.RTDefect.defectSpheres` are the spheres among the decorated surfaces**: its
elements are the classes of the objects of the category of defect bordisms of regions, walls and
lines whose underlying oriented surface is a sphere. -/
theorem mem_defectSpheres_iff {c : Class (HigherLabel P E) 1} :
    c ∈ defectSpheres P E ↔ ∃ S : DefectObj (higherData P E), Class.mk S.complex = c ∧
      ∃ o : ℤˣ, Equivalent S.complex.underlying
        (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels 3) 4)) :=
  ⟨fun ⟨S, hS, h⟩ => ⟨⟨S, h.1⟩, hS, h.2⟩, fun ⟨S, hS, h⟩ => ⟨S.complex, hS, S.isModelled, h⟩⟩

/-- A decorated complex represents an element of `DefectTQFT.RTDefect.defectSpheres` exactly if it
is itself a decorated sphere. -/
theorem mk_mem_defectSpheres_iff {S : StratifiedComplex (HigherLabel P E) 1} :
    Class.mk S ∈ defectSpheres P E ↔ IsDefectSphere (higherAdjacency P E) (i := 0) S :=
  ⟨fun ⟨_, h, hT⟩ => FurtherNotions.DefectData.isDefectSphere_of_equivalent (D := higherData P E)
    (class_mk_eq_mk_iff.1 h) hT, fun h => ⟨S, rfl, h⟩⟩

/-- **The labels on an element of `DefectTQFT.RTDefect.defectSpheres`** give those of the incident
strata: beside a wall are its source and its target, and the walls that end at a point of a line are
walls of the line, with their signs. -/
theorem label_incident_of_mem_defectSpheres {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : Class.mk S ∈ defectSpheres P E) :
    (∀ {u v t : ℕ} {w : WallLabel P} {r : ι}, u ≠ v → S.label {u, v} = some ⟨2, w⟩ →
      t ∉ ({u, v} : Finset ℕ) → S.label {u, v, t} = some ⟨3, r⟩ →
        r = if S.orient {u, v} * S.orient {u, v, t} = shuffleSign {u, v} {t} then w.source
          else w.target) ∧
    ∀ {x : LineLabel P E} {v u : ℕ} {w : WallLabel P}, S.label {v} = some ⟨1, x⟩ → v ≠ u →
      S.label {v, u} = some ⟨2, w⟩ →
        ∃ i, (x.wall i).1 = w ∧ (IsInward S v u ↔ x.sign i = S.orient {v}) := by
  obtain ⟨T, h, hT⟩ := hS
  refine ⟨fun huv hw ht hr => region_of_triangle (isModelledAt_of_isDefectSphere h hT) huv ht hw hr,
    fun {x v u w} hv hne hw => ?_⟩
  obtain ⟨i, hi, ho⟩ := exists_wall_of_edge P E hv ((equivalence_equivalent.symm
    (class_mk_eq_mk_iff.1 h)).isModelledAt hT.1 hv rfl) hne hw
  refine ⟨i, hi, ?_⟩
  rw [IsInward]
  revert ho
  generalize S.orient {v, u} = a
  generalize shuffleSign {u} {v} = b
  generalize S.orient {v} = c
  generalize x.sign i = d
  revert a b c d
  decide

end DefectTQFT.RTDefect

end
