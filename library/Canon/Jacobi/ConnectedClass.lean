/-
The projection of the space of trivalent graphs onto its connected part.
-/
import Canon.Jacobi.Connected
import Canon.Lemmas.Jacobi.Connected

/-!
# The projection onto the connected part

The space `A(∅; R)` of trivalent graphs modulo AS and IHX projects onto the submodule spanned by
the connected ones.  The projection `π_c` fixes the class of each connected graph and kills the
classes of the empty graph and of the graphs with several components.  It is well defined because
renaming the vertices, exchanging two half-edges at a vertex and the moves of the IHX relation
neither split nor merge components.

## Main definitions

* `Jacobi.connectedProjection R`: the linear map `π_c : A(∅; R) → A(∅; R)conn`.
* `Jacobi.connectedClass R D`: the value `π_c(D)` of this map on the class of a graph `D`, as an
  element of `A(∅; R)`.
-/

noncomputable section

namespace Jacobi

variable (R : Type*) [CommRing R]

open scoped Classical in
/-- The projection `π_c : A(∅; R) → A(∅; R)conn` onto the connected part of the space of trivalent
graphs modulo AS and IHX: the linear map that is the identity on the class of each non-empty
connected graph and sends to zero the class of the empty graph and of each graph with at least
two components.  It takes graphs of degree `n` to classes of degree `n`.

See more: standard textbooks
Convention: one map on the sum of the spaces of all degrees, over any commutative ring; the connected part is `Jacobi.connSubmodule`. -/
def connectedProjection : Space R Empty →ₗ[R] connSubmodule R Empty :=
  Space.lift
    (fun n D => if h : D.Connected then
        ⟨Space.of R n D, Submodule.subset_span ⟨n, D, h, rfl⟩⟩ else 0)
    (fun n D e => by
      by_cases h : D.Connected
      · rw [dif_pos h, dif_pos ((Diagram.connected_relabel_iff e).2 h)]
        exact Subtype.ext (Space.of_relabel n D e)
      · rw [dif_neg h, dif_neg (mt (Diagram.connected_relabel_iff e).1 h)])
    (fun n D v i j hij => by
      by_cases h : D.Connected
      · rw [dif_pos h, dif_pos ((Diagram.connected_conj_swap_slots_iff v i j).2 h)]
        exact Subtype.ext (Space.of_swap_slots n D v hij)
      · rw [dif_neg h, dif_neg (mt (Diagram.connected_conj_swap_slots_iff v i j).1 h), neg_zero])
    (fun n D v w hvw hD => by
      have h₁ := Diagram.connected_conj_swap_ihx_iff hD (i := 2) (j := 1) (by decide) (by decide)
      have h₂ := Diagram.connected_conj_swap_ihx_iff hD (i := 2) (j := 2) (by decide) (by decide)
      by_cases h : D.Connected
      · rw [dif_pos h, dif_pos (h₁.2 h), dif_pos (h₂.2 h)]
        exact Subtype.ext (Space.of_ihx n D hvw hD)
      · rw [dif_neg h, dif_neg (mt h₁.1 h), dif_neg (mt h₂.1 h), add_zero])

/-- The value `π_c(D)` of the projection onto the connected part on the class of a trivalent
graph `D`, read as an element of the space `A(∅; R)`: the class of `D` if `D` is connected and
not empty, and zero if `D` is the empty graph or has at least two components.

See more: ohtsuki-problems-invariants p.60 ; standard
See more: ohtsuki-problems-invariants p.146
Convention: the graph has a standard vertex set `Fin n`; the value is in the whole space, through the inclusion of the connected part; every trivalent graph is allowed, and the value is zero on the empty graph and on graphs with several components, which the projection kills. -/
def connectedClass {n : ℕ} (D : Diagram (Fin n) Empty) : Space R Empty :=
  connectedProjection R (Space.of R n D)

@[simp]
theorem connectedProjection_of_connected {n : ℕ} {D : Diagram (Fin n) Empty} (h : D.Connected) :
    (connectedProjection R (Space.of R n D) : Space R Empty) = Space.of R n D := by
  classical
  rw [connectedProjection, Space.lift_of, dif_pos h]

@[simp]
theorem connectedProjection_of_not_connected {n : ℕ} {D : Diagram (Fin n) Empty}
    (h : ¬ D.Connected) : connectedProjection R (Space.of R n D) = 0 := by
  classical
  rw [connectedProjection, Space.lift_of, dif_neg h]

theorem connectedClass_of_connected {n : ℕ} {D : Diagram (Fin n) Empty} (h : D.Connected) :
    connectedClass R D = Space.of R n D :=
  connectedProjection_of_connected R h

theorem connectedClass_of_not_connected {n : ℕ} {D : Diagram (Fin n) Empty}
    (h : ¬ D.Connected) : connectedClass R D = 0 :=
  congrArg Subtype.val (connectedProjection_of_not_connected R h)

end Jacobi
