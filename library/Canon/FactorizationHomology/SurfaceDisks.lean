/-
The disks among the framed or oriented surfaces, and their algebras.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Disks in surfaces and disk algebras

## Main definitions

* `FactorizationHomology.Disk2Op s b`: the full symmetric monoidal subcategory of the
  ∞-category of surfaces spanned by the finite disjoint unions of copies of the plane (when
  `b` is `false`) or of the plane, the half-plane and the quadrant (when `b` is `true`), with
  their standard framings (when `s` is `true`) or orientations (when `s` is `false`).
* `FactorizationHomology.IsDiskAlgebra s b q A`: the map `A` from these disks is an algebra in
  the symmetric monoidal ∞-category `q`, a symmetric monoidal functor.

The kinds `s` and `b` are truth values: `s` is `true` for framed surfaces and `false` for
oriented ones; `b` is `true` when the disks may have boundary and corners.
-/

universe u

open CategoryTheory

noncomputable section

namespace FactorizationHomology

/-- The model disks of a kind of disk category, each given by its set of nonnegative
coordinates: the plane alone when boundaries are not allowed (`false`), and the plane `ℝ²`,
the half-plane `ℝ × ℝ≥0` and the quadrant `ℝ≥0 × ℝ≥0` when they are (`true`). -/
def Surface.diskModels : Bool → Finset (Finset (Fin 2))
  | false => {∅}
  | true => {∅, {1}, {0, 1}}

open Simplicial

/-- The surface `M` is a finite disjoint union of model disks of the kind `b`, each with its
standard framing or orientation: there are finitely many strict morphisms from model disks to
`M` whose images are pairwise disjoint and cover `M`.  The model disks are the copies of the
plane when `b` is `false`, and those of the plane, the half-plane and the quadrant when `b` is
`true`.  The number of disks may be zero, in which case `M` is empty. -/
def Surface.IsDiskUnion {s : Bool} (b : Bool) (M : Surface.{u} s) : Prop :=
  ∃ (k : ℕ) (σ : Fin k → Finset (Fin 2)) (φ : ∀ a, Surface.disk.{u} s (σ a) ⟶ M),
    (∀ a, σ a ∈ Surface.diskModels b) ∧ (∀ a, Surface.Hom.IsStrict (φ a)) ∧
      Pairwise (Function.onFun Disjoint fun a => Set.range (Surface.Hom.toContinuousMap (φ a))) ∧
      ⋃ a, Set.range (Surface.Hom.toContinuousMap (φ a)) = Set.univ

/-- The symmetric monoidal ∞-categories of disks `Disk₂^s` (when `b` is `false`) and
`Disk₂^{∂,s}` (when `b` is `true`), where `s` is `true` for `fr` and `false` for `or`: the
full simplicial subset of the simplicial set of `Mfld2Op s` spanned by the finite families of
surfaces each of whose members is a finite disjoint union of copies of the plane `ℝ²`,
respectively of the model disks `ℝ^k × ℝ≥0^(2-k)` with `0 ≤ k ≤ 2`, each carrying its standard
framing or its standard orientation.  The empty disjoint union is allowed.  Its structure map
to the nerve of pointed finite sets is the restriction of that of `Mfld2Op s`.

See more: bzbj-integrating-quantum-groups p.16; bzbj-integrating-quantum-groups p.16
Convention: `s` is `true` for framed and `false` for oriented disks, `b` is `true` when the half-plane `ℝ × ℝ≥0` and the quadrant `ℝ≥0 × ℝ≥0` are allowed beside the plane; a disjoint union of disks is a surface covered by disjoint images of structure preserving open embeddings of disks. -/
def Disk2Op (s b : Bool) : (Mfld2Op.{u} s).1.Subcomplex :=
  InfinityCat.fullSubcomplex (Mfld2Op.{u} s).1
    {S | ∀ i, Surface.IsDiskUnion b ((InfinityCat.OperadicNerve.family S).2 i)}

variable {V : SSet.{u + 1}}

/-- The map `A` from the disks `Disk2Op s b` to `V` is a *`Disk₂`-algebra* in the symmetric
monoidal ∞-category `q : V ⟶ N(Fin_*)`: the map `q` is a symmetric monoidal ∞-category, and
`A` is a symmetric monoidal functor, a map over the nerve of pointed finite sets that sends
coCartesian edges to coCartesian edges.

See more: bzbj-integrating-quantum-groups p.16; bzbj-integrating-quantum-groups p.16
Convention: `s` is `true` for framed and `false` for oriented disks, `b` is `true` for the disks with boundary and corners; the relation is false when `q` is not a symmetric monoidal ∞-category. -/
def IsDiskAlgebra (s b : Bool) (q : V ⟶ InfinityCat.NFin.{u + 1})
    (A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧
    InfinityCat.IsSymMonFunctor ((Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2) q A

end FactorizationHomology
