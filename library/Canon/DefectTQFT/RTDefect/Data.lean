/-
The defect data of Reshetikhin–Turaev theories with surface defects.
-/
import Canon.DefectTQFT.RTDefect.Data.Part

/-!
# The defect data of theories with surface defects

## Main definitions

* `DefectTQFT.RTDefect.rtDefectData P E`: the defect data of a family of ribbon categories.
* `DefectTQFT.RTDefect.bulkLabel P E i`: the label of the regions of a member of the family.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The **defect data of Reshetikhin–Turaev theories with surface defects** for a family of
semisimple ribbon categories.  For one category `C` and suitable products these are, with the
surfaces `A ⊠ 1` alone, the defect data of `C` in the first source:
`DefectTQFT.RTDefect.exists_defectMap_sourceData`.  For every other product that keeps different
algebras apart they are so up to isomorphism: `DefectTQFT.RTDefect.exists_defectMap_isIsomorphic`.
The labels of points on a sphere are its invariant states:
`DefectTQFT.RTDefect.exists_drawing_and_bijOn_label`.

Regions are labelled by members of the family, surfaces from `C` to `D` by Δ-separable symmetric
Frobenius algebras in `C ⊠ D^rev`, and lines by cyclic multimodules over the cyclic lists of
adjacent surfaces.  A point is labelled by a state on the sphere around it: a morphism between the
objects of its lines that neither strands along its walls nor symmetries of the sphere change.  If a
set `W` of surfaces is given, only these are admitted.

Lines have no framing: a line that meets no surface carries an object of trivial twist, as in the
first source.  The third source frames all lines; here an object with a twist needs a transparent
surface.  A framed line is a line with one more such surface, which gives the frame:
`DefectTQFT.RTDefect.exists_framedLabel`.

See more: crs-orbifolds-reshetikhin-turaev p.13
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
See more: cmrss-reshetikhin-turaev-tqfts p.16
See more: fsv-bicategories-boundary-conditions p.23
Convention: one modular C, W={A⊠1}: D^C of CRS p.13 (lines unframed, cyclic, bare: θ=1; CMRSS: framed, any); wider as asked: several C, modular or not; walls: C⊠D^rev algebras; points: invariant states; bases (sphere,out,stratum): links against f's loop, −ε at ε-walls; normals into targets; −strata reversed; the frame of a framed line: wall 1. -/
def rtDefectData (W : Option (Set (WallLabel P)) := none) : DefectData.{v + 1} 3 :=
  let D : DefectData.{v + 1} 3 :=
    { Label := rtLabels P E (InvariantState P E)
      adjacency := drawnAdjacency P E fun x => x.1.1
      adjacency_neg := FurtherTheory.RTDefect.adjacency_neg_drawnAdjacency P E _
      exists_isDefectSphere :=
        FurtherTheory.RTDefect.exists_isDefectSphere_drawnAdjacency P E _ }
  W.elim D fun W => D.restrict (adjacency_mem_range_labelsWith P E W)

/-- The label of regions in the category `i`, whichever surfaces are admitted.  The members of the
family label the regions, as the theories of a set label those of a defect theory that extends them;
for a single category it is the only label of regions (`DefectTQFT.RTDefect.eq_bulkLabel`).

See more: cmrss-reshetikhin-turaev-tqfts p.16
See more: crs-orbifolds-reshetikhin-turaev p.12
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.44
Convention: the source quantifies over modular categories C; here C is any member of a family of braided categories with a twist, modular or not, with given products for walls and lines; each member is a label of its own, so that one category C gives the source's single label. -/
def bulkLabel (i : ι) (W : Option (Set (WallLabel P)) := none) : (rtDefectData P E W).Label 3 :=
  match W with
  | none => i
  | some _ => ⟨i, trivial⟩

end DefectTQFT.RTDefect

end
