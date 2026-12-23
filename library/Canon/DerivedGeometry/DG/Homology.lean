import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.DerivedGeometry.DG.OperatorCategory
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Homology of dg modules, and quasi-isomorphisms

## Main definitions

* `DerivedGeometry.DGModule.cycles M n`, `DerivedGeometry.DGModule.boundaries M n` and their
  quotient `DerivedGeometry.DGModule.homology M n`;
* `DerivedGeometry.DGModule.HomologyVanishes M n`;
* `CommDGAlgCat.zeroHomology A`: the commutative algebra of homology in degree zero;
* `DerivedGeometry.ModuleTuple.IsQuasiIso f`: a map that is a relabelling of the positions with
  quasi-isomorphisms at each position.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

namespace DGModule

variable (M : DGModule A)

/-- The cycles of degree `n`. -/
def cycles (n : ℤ) : AddSubgroup M.carrier :=
  M.deg n ⊓ M.d.ker

/-- The boundaries in degree `n`. -/
def boundaries (n : ℤ) : AddSubgroup M.carrier :=
  (M.deg (n + 1)).map M.d

lemma boundaries_le_cycles (n : ℤ) : M.boundaries n ≤ M.cycles n := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨by simpa using M.d_mem hx, M.d_d x⟩

/-- The homology in degree `n`: cycles modulo boundaries.

See more: standard textbooks
Convention: homological degrees; the cohomology in degree `i` is the homology in degree `-i`. -/
abbrev homology (n : ℤ) : Type u :=
  M.cycles n ⧸ (M.boundaries n).addSubgroupOf (M.cycles n)

/-- The homology in degree `n` is zero.

See more: standard textbooks
Convention: homological degrees. -/
def HomologyVanishes (n : ℤ) : Prop :=
  M.cycles n ≤ M.boundaries n

/-- The zero element of degree zero. -/
def zeroHomog : M.Homog :=
  ⟨0, 0, zero_mem _⟩

end DGModule

namespace MultilinearMap

variable {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A} {S : Finset (Fin p)} {N : DGModule B}

/-- The map of a degree piece given by an input, the others being zero. -/
def single (f : MultilinearMap φ M S N) (a : Fin p) (n : ℤ) (u : (M a).carrier)
    (hu : u ∈ (M a).deg n) : N.carrier :=
  f.toFun (DGModule.slot (fun b => (M b).zeroHomog) a ⟨n, u, hu⟩)

/-- A map with one input induces isomorphisms on all homology groups: every cycle of the target
is homologous to the image of a cycle, and a cycle with a boundary as image is a boundary. -/
def IsQuasiIsoAt (f : MultilinearMap φ M S N) (a : Fin p) : Prop :=
  ∀ n : ℤ, (∀ y ∈ N.cycles n, ∃ (x : (M a).carrier) (hx : x ∈ (M a).cycles n),
      f.single a n x hx.1 - y ∈ N.boundaries n) ∧
    ∀ (x : (M a).carrier) (hx : x ∈ (M a).cycles n),
      f.single a n x hx.1 ∈ N.boundaries n → x ∈ (M a).boundaries n

end MultilinearMap

namespace ModuleTuple

/-- A map of tuples `(A, M₁, …, Mₘ) ⟶ (B, N₁, …, Nₘ)` is a *quasi-isomorphism* of the modules if
its map of positions is a bijection and its maps of modules induce isomorphisms on homology: its
image among the tuples of complexes is an equivalence.  Over the identity of an algebra these are
the maps that are inverted in the derived category; over a general map of algebras they are the
Cartesian maps of the family of modules over the algebras.

See more: standard textbooks
See more: lurie-ha p.605
Convention: the usual notion is over one algebra; here the map of algebras may be any; the algebras are not compared: homology groups are, as abelian groups along the semilinear maps. Over an isomorphism it is the usual notion, over other maps the source is a model of the restriction of scalars of the target. -/
def IsQuasiIso {X Y : ModuleTuple.{u} k} (f : X ⟶ Y) : Prop :=
  IsIso f.indexHom ∧ ∀ a j, f.indexHom a = some j → (f.maps j).IsQuasiIsoAt a

end ModuleTuple

end DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (A : CommDGAlgCat.{v} k)

/-- The ideal of boundaries among the cycles of degree zero. -/
noncomputable def zeroBoundaries : Ideal (zeroCycles A) where
  carrier := {x | ∃ y ∈ A.obj.deg 1, A.obj.d y = x.1}
  add_mem' := fun ⟨y, hy, e⟩ ⟨z, hz, e'⟩ =>
    ⟨y + z, add_mem hy hz, by rw [map_add, e, e']; rfl⟩
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  smul_mem' := fun r x ⟨y, hy, e⟩ => ⟨r.1 * y, by
    simpa using SetLike.mul_mem_graded r.2.1 hy, by
    rw [A.obj.d_mul y r.2.1, r.2.2, e]
    simp⟩

/-- The commutative algebra `H₀(A)` of homology in degree zero of a commutative dg algebra.

See more: standard textbooks
Convention: homological degrees; for a connective algebra it is the quotient of the part of degree zero by the boundaries. -/
def zeroHomology : Type v :=
  zeroCycles A ⧸ zeroBoundaries A

noncomputable instance zeroHomologyCommRing : CommRing A.zeroHomology :=
  inferInstanceAs (CommRing (zeroCycles A ⧸ zeroBoundaries A))

noncomputable instance zeroHomologyAlgebra : Algebra k A.zeroHomology :=
  inferInstanceAs (Algebra k (zeroCycles A ⧸ zeroBoundaries A))

/-- The class in `H₀(A)` of a cycle of degree zero. -/
noncomputable def toZeroHomology : zeroCycles A →ₐ[k] A.zeroHomology :=
  Ideal.Quotient.mkₐ k (zeroBoundaries A)

end CommDGAlgCat
