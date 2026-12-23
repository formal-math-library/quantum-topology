import Canon.DefectTQFT.Bord.Spheres
import Canon.DefectTQFT.TrivialRT.Labels
import Canon.Lemmas.DefectTQFT.Bord.Reverse
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# The defect data of the trivial Reshetikhin–Turaev theory

The trivial Reshetikhin–Turaev defect theory is that of the modular category of vector spaces over
a field `k`.  Its regions carry no choice, its surfaces Δ-separable symmetric Frobenius algebras
and its lines cyclic multimodules over the algebras of the surfaces that meet there.

## Main definitions

* `FurtherTheory.TrivialRT.Multimodule k`: the labels of lines.
* `FurtherTheory.TrivialRT.defectData k`: the defect data, without points.
-/

universe u

open DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

namespace FurtherTheory.TrivialRT

/-- A cyclic multimodule in vector spaces over `k`, the label of a line of the trivial
Reshetikhin–Turaev defect theory: a list `(A₁, ε₁), …, (Aₙ, εₙ)` of Δ-separable symmetric Frobenius
algebras with signs and a finite-dimensional module over the tensor product of the algebras, those
with the sign `-` replaced by their opposites.  So every sheet acts, the actions of different
sheets commute, and the sheet `i` acts as an algebra for `εᵢ = +` and as the opposite one for
`εᵢ = -`.  It is cyclic by an automorphism of the space for every rotation that keeps the list;
this carries the action of a sheet to that of the rotated sheet, and composite rotations have
composite automorphisms.  For `n = 0` it is a vector space.

See more: crs-orbifolds-reshetikhin-turaev p.13
Convention: every finite-dimensional space is allowed for `n = 0`, as all twists of vector spaces are trivial. -/
structure Multimodule (k : Type u) [Field k] where
  /-- The number of sheets. -/
  size : ℕ
  /-- The algebras of the sheets and their signs. -/
  sheet : Fin size → SurfaceAlgebra k × ℤˣ
  /-- The space of the multimodule. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finite : Module.Finite k carrier]
  /-- The action of the algebra of a sheet. -/
  act : ∀ i, (sheet i).1.carrier →ₗ[k] Module.End k carrier
  /-- The units act by the identity. -/
  act_one : ∀ i, act i 1 = 1
  /-- A positive sheet acts as an algebra, a negative one as the opposite algebra. -/
  act_mul : ∀ i a b,
    act i (a * b) = if (sheet i).2 = 1 then act i a * act i b else act i b * act i a
  /-- Different sheets act by commuting maps. -/
  act_comm : ∀ i j, i ≠ j → ∀ a b, Commute (act i a) (act j b)
  /-- The automorphisms of the rotations that keep the list. -/
  rotation : ∀ r : ℕ, (∀ i, sheet ((finRotate size ^ r) i) = sheet i) → carrier ≃ₗ[k] carrier
  /-- The trivial rotation gives the identity. -/
  rotation_eq_refl : ∀ r hr, (finRotate size ^ r) = 1 → rotation r hr = LinearEquiv.refl k carrier
  /-- Composite rotations give composite automorphisms. -/
  rotation_add : ∀ r s hr hs hrs,
    rotation (r + s) hrs = (rotation s hs).trans (rotation r hr)
  /-- The automorphism of a rotation carries the action of a sheet to that of the rotated
  sheet. -/
  rotation_act : ∀ r hr i a b, HEq a b → ∀ x,
    rotation r hr (act i a x) = act ((finRotate size ^ r) i) b (rotation r hr x)

variable (k : Type u) [Field k]

instance (x : Multimodule k) : AddCommGroup x.carrier := x.addCommGroup

instance (x : Multimodule k) : Module k x.carrier := x.module

instance (x : Multimodule k) : Module.Finite k x.carrier := x.finite

/-- The labels of the strata of each dimension: one for regions and none for points. -/
def label : Fin 4 → Type (u + 1)
  | 0 => PEmpty
  | 1 => Multimodule k
  | 2 => SurfaceAlgebra k
  | 3 => PUnit

variable {k}

/-- The two points around a surface, in the regions on its two sides. -/
def surfaceSphere : StratifiedComplex (label k) 3 :=
  twoPointSphere (L := label k) PUnit.unit PUnit.unit

/-- The circle around a line, which meets the surfaces at the line in their cyclic order and with
their signs. -/
def lineSphere (x : Multimodule k) : StratifiedComplex (label k) 2 :=
  circleSphere (L := label k) x.sheet fun _ => PUnit.unit

variable (k) in
/-- The adjacency maps: a negative stratum has the reversed sphere of a positive one.  A stratum is
oriented by its sphere, the direction away from it and the stratum, in this order, so the sphere of
a line runs against the positive loop along which its sheets are listed.  Read in this way the maps
`s`, `t` and `j` are those of the labels
(`FurtherTheory.TrivialRT.exists_adjacencyReading_defectData`). -/
def adjacency : ∀ i : Fin 3, label k i.castSucc → ℤˣ → Class (label k) (i + 1)
  | 0, x, _ => x.elim
  | 1, x, ε => if ε = 1 then .mk (lineSphere x).reverse else .mk (lineSphere x)
  | 2, _, ε => if ε = 1 then .mk surfaceSphere else .mk surfaceSphere.reverse

variable (k) in
/-- **The defect data of the trivial Reshetikhin–Turaev defect theory** over `k`, that is the data
`D^C` of the modular category `C` of finite-dimensional vector spaces: regions have one label,
surfaces are labelled by Δ-separable symmetric Frobenius algebras and lines by cyclic multimodules.
A surface has the label of regions on both sides, and a line the surfaces of its list around it, in
their cyclic order and with their signs.  There are no labels of points; `FurtherTheory.withPoints`
adds them.

See more: crs-orbifolds-reshetikhin-turaev p.12
See more: crs-orbifolds-reshetikhin-turaev p.13
See more: crs-orbifolds-reshetikhin-turaev p.69
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12 -/
def defectData : DefectData.{u + 1} 3 where
  Label := label k
  adjacency := adjacency k
  adjacency_neg i x := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x => exact congrArg Class.mk (DefectTQFT.reverse_reverse_eq _).symm
    | 2, x => simp [adjacency, Class.reverse, Class.mk]; rfl
  exists_isDefectSphere i x ε := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x =>
      have h : IsDefectSphere (adjacency k) (i := 1) (lineSphere x) :=
        isDefectSphere_circleSphere (adjacency k) (fun _ => PUnit.unit) (fun _ => PUnit.unit)
          (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h.reverse⟩
      · exact ⟨_, (if_neg hε).symm, h⟩
    | 2, x =>
      have h : IsDefectSphere (adjacency k) (i := 2) surfaceSphere :=
        isDefectSphere_twoPointSphere _ _ _
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h⟩
      · exact ⟨_, (if_neg hε).symm, h.reverse⟩

instance : IsEmpty ((defectData k).Label 0) :=
  inferInstanceAs (IsEmpty PEmpty)

end FurtherTheory.TrivialRT
