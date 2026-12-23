/-
The defect data of one ribbon category.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.EquivariantModules
import Canon.Lemmas.FurtherTheory.RTDefect.HigherData

/-!
# The defect data of one ribbon category

In one ribbon category Carqueville, Runkel and Schaumann label surfaces by Δ-separable symmetric
Frobenius algebras and lines by cyclic multimodules over lists of such algebras with signs.

## Main definitions

* `DefectTQFT.RTDefect.sourceData B`: these defect data.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open StratifiedComplex FurtherTheory.RTDefect

variable {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)

/-- The Δ-separable symmetric Frobenius algebras in a ribbon category. -/
abbrev SourceSurface : Type (v + 1) :=
  letI := twistPivotal B.twist B.isRibbon.1
  SymmetricFrobeniusAlgebra B.Obj

variable {B} in
/-- The algebra of such a Frobenius algebra. -/
def SourceSurface.algebra (A : SourceSurface B) : Mon B.Obj :=
  letI := twistPivotal B.twist B.isRibbon.1
  ⟨SymmetricFrobeniusAlgebra.obj A⟩

/-- The labels of lines at which `n` surfaces meet.  For `n = 0` they are the objects of trivial
twist.  Otherwise they are lists of `n` algebras with signs and a module over the tensor product of
the list, in which the opposite algebra stands for a negative sign, that is equivariant for the
cyclic permutations that leave the list as it is.  Over a list that only the identity leaves as it
is, every module is equivariant in exactly one way:
`FurtherTheory.RTDefect.CyclicMultimodule.bijective_toMod`. -/
def SourceLine : ℕ → Type (v + 1)
  | 0 => {X : B.Obj // B.twist.hom.app X = 𝟙 X}
  | n + 1 => Σ (list : Fin (n + 1) → SourceSurface B × ℤˣ)
      (M : CategoryTheory.Mod B.Obj
        (tensorAlgebra fun i => signedAlgebra B SourceSurface.algebra (list i)).X), Equivariance M

variable {B} in
/-- The surfaces at a line, with their signs. -/
def SourceLine.surfaces : ∀ {n : ℕ}, SourceLine B n → Fin n → SourceSurface B × ℤˣ
  | 0, _ => Fin.elim0
  | _ + 1, x => x.1

variable {B} in
/-- The cyclic multimodule of a line. -/
def SourceLine.multimodule : ∀ {n : ℕ} (x : SourceLine B n),
    CyclicMultimodule B SourceSurface.algebra x.surfaces
  | 0, x => .ofEmpty _ x.1 x.2
  | _ + 1, x => .ofEquivariance x.2.1 x.2.2

variable {B} in
/-- The lines at which `n` surfaces meet are the cyclic multimodules over lists of length `n`. -/
theorem SourceLine.bijective_multimodule : ∀ n : ℕ, Function.Bijective fun x : SourceLine B n =>
    (⟨x.surfaces, x.multimodule⟩ : Σ list, CyclicMultimodule B SourceSurface.algebra list)
  | 0 => (Equiv.uniqueSigma fun list : Fin 0 → SourceSurface B × ℤˣ =>
      CyclicMultimodule B SourceSurface.algebra list).symm.bijective.comp
        (CyclicMultimodule.equivOfEmpty default).symm.bijective
  | n + 1 => (Equiv.sigmaCongrRight fun list : Fin (n + 1) → SourceSurface B × ℤˣ =>
      (CyclicMultimodule.equivEquivariance list).symm).bijective

/-- The labels of the strata of each dimension: there is one label of regions, and there are none of
points. -/
def sourceLabel : Fin 4 → Type (v + 1)
  | 0 => PEmpty
  | 1 => Σ n, SourceLine B n
  | 2 => SourceSurface B
  | 3 => PUnit

/-- The one region is on both sides of every surface, and around a line are the surfaces of its
list in their cyclic order. -/
def sourceAdjacency : ∀ i : Fin 3, sourceLabel B i.castSucc → ℤˣ → Class (sourceLabel B) (i + 1)
  | 0, x, _ => x.elim
  | 1, x, ε =>
    let S : StratifiedComplex (sourceLabel B) 2 := circleSphere x.2.surfaces fun _ => PUnit.unit
    if ε = 1 then .mk S.reverse else .mk S
  | 2, _, ε =>
    let S : StratifiedComplex (sourceLabel B) 3 := twoPointSphere PUnit.unit PUnit.unit
    if ε = 1 then .mk S else .mk S.reverse

/-- **The defect data of one ribbon category**, as Carqueville, Runkel and Schaumann state them.
Those of `rtDefectData` with the surfaces `A ⊠ 1` alone are the same:
`DefectTQFT.RTDefect.exists_defectMap_sourceData`.

See more: crs-orbifolds-reshetikhin-turaev p.13
Convention: for any ribbon category, modular or not; the source leaves the precise equivariance to another paper: here the automorphisms compose like the rotations, and the full turn is the twist. -/
def sourceData : DefectData.{v + 1} 3 where
  Label := sourceLabel B
  adjacency := sourceAdjacency B
  adjacency_neg i x := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x => exact congrArg Class.mk (reverse_reverse _).symm
    | 2, x => rfl
  exists_isDefectSphere i x ε := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x =>
      have h : IsDefectSphere (sourceAdjacency B) (i := 1)
          (circleSphere (L := sourceLabel B) (SourceLine.surfaces x.2) fun _ => PUnit.unit) :=
        isDefectSphere_circleSphere (sourceAdjacency B) (fun _ => PUnit.unit)
          (fun _ => PUnit.unit) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h.reverse⟩
      · exact ⟨_, (if_neg hε).symm, h⟩
    | 2, x =>
      have h : IsDefectSphere (sourceAdjacency B) (i := 2)
          (twoPointSphere (L := sourceLabel B) PUnit.unit PUnit.unit) :=
        isDefectSphere_twoPointSphere _ _ _
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h⟩
      · exact ⟨_, (if_neg hε).symm, h.reverse⟩

end DefectTQFT.RTDefect

end
