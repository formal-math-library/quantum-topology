/-
Counting the simplices and the colourings of the Crane–Yetter state sum.
-/
import Canon.CraneYetter.Colouring
import Canon.SimplicialComplex.OrdFourSimplex
import Mathlib.Data.Fintype.Prod

/-!
# Ordered simplices and colourings: finiteness and forced labels

* A complex on finitely many ordered vertices has finitely many ordered edges, triangles,
  tetrahedra and 4-simplices; a complex on at most one vertex has none.
* `CraneYetter.Colouring.unique`: with one label and one basis vector in each basis, a
  complex has exactly one colouring.
* `CraneYetter.Colouring.uniqueOfIsEmpty`: a complex without triangles has exactly one
  colouring.
-/

namespace CraneYetter

open PreAbstractSimplicialComplex

section Simplices

variable {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V)

instance [Finite V] : Finite K.OrdEdge := by
  unfold OrdEdge
  infer_instance

instance [Finite V] : Finite K.OrdTriangle := by
  unfold OrdTriangle
  infer_instance

instance [Finite V] : Finite K.OrdTetrahedron := by
  unfold OrdTetrahedron
  infer_instance

instance [Finite V] : Finite K.OrdFourSimplex := by
  unfold OrdFourSimplex
  infer_instance

instance [Subsingleton V] : IsEmpty K.OrdEdge :=
  ⟨fun e => absurd e.2.1 (by rw [Subsingleton.elim e.1.1 e.1.2]; exact lt_irrefl _)⟩

instance [Subsingleton V] : IsEmpty K.OrdTriangle :=
  ⟨fun σ => absurd σ.2.1 (by rw [Subsingleton.elim σ.1.1 σ.1.2.1]; exact lt_irrefl _)⟩

instance [Subsingleton V] : IsEmpty K.OrdTetrahedron :=
  ⟨fun τ => absurd τ.2.1 (by rw [Subsingleton.elim τ.1.1 τ.1.2.1]; exact lt_irrefl _)⟩

instance [Subsingleton V] : IsEmpty K.OrdFourSimplex :=
  ⟨fun ξ => absurd ξ.2.1 (by rw [Subsingleton.elim ξ.1.1 ξ.1.2.1]; exact lt_irrefl _)⟩

end Simplices

namespace Colouring

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*}
  {ι : I → I → I → Type*}

/-- With one label and one basis vector in each basis, a complex has exactly one colouring. -/
@[instance_reducible]
def unique [Unique I] [∀ a b c, Unique (ι a b c)] : Unique (Colouring K I ι) where
  default := ⟨fun _ => default, fun _ => default, fun _ => default, fun _ => default⟩
  uniq c := by
    obtain ⟨f, t, p, m⟩ := c
    obtain rfl : f = fun _ => default := funext fun _ => Subsingleton.elim _ _
    obtain rfl : t = fun _ => default := funext fun _ => Subsingleton.elim _ _
    obtain rfl : p = fun _ => default := funext fun _ => Subsingleton.elim _ _
    obtain rfl : m = fun _ => default := funext fun _ => Subsingleton.elim _ _
    rfl

/-- A complex without triangles, hence without tetrahedra, has exactly one colouring. -/
@[instance_reducible]
def uniqueOfIsEmpty [IsEmpty K.OrdTriangle] [IsEmpty K.OrdTetrahedron] :
    Unique (Colouring K I ι) where
  default := ⟨fun σ => isEmptyElim σ, fun τ => isEmptyElim τ, fun τ => isEmptyElim τ,
    fun τ => isEmptyElim τ⟩
  uniq c := by
    obtain ⟨f, t, p, m⟩ := c
    obtain rfl : f = fun σ => isEmptyElim σ := funext fun σ => isEmptyElim σ
    obtain rfl : t = fun τ => isEmptyElim τ := funext fun τ => isEmptyElim τ
    obtain rfl : p = fun τ => isEmptyElim τ := funext fun τ => isEmptyElim τ
    obtain rfl : m = fun τ => isEmptyElim τ := funext fun τ => isEmptyElim τ
    rfl

end Colouring

end CraneYetter
