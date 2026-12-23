import Canon.Jacobi.Space
import Canon.Jacobi.Operations

/-!
# Renaming of legs on the spaces of diagrams, and the connected part

The bijections of the legs act on the spaces `A(L; R)`; the classes of the connected diagrams
span the submodule `A(L; R)conn`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

theorem relabelLegs_relabel (e : L ≃ M) (f : V ≃ W) (D : Diagram V L) :
    (D.relabel f).relabelLegs e = (D.relabelLegs e).relabel f := by
  rw [relabelLegs, relabel, relabelLegs, relabel, map_map, map_map]
  congr 1
  ext x; rcases x with ⟨v, i⟩ | l <;> rfl

theorem relabelLegs_conj_swap [DecidableEq V] [DecidableEq L] [DecidableEq M] (e : L ≃ M)
    (a b : V × Fin 3) (D : Diagram V L) :
    (D.conj (Equiv.swap (Sum.inl a) (Sum.inl b))).relabelLegs e =
      (D.relabelLegs e).conj (Equiv.swap (Sum.inl a) (Sum.inl b)) :=
  map_conj_swap _ _ _ D

@[simp]
theorem relabelLegs_pair_inl (e : L ≃ M) (D : Diagram V L) (p : V × Fin 3) :
    (D.relabelLegs e).pair (Sum.inl p) = legEquiv V e (D.pair (Sum.inl p)) := by
  simp [relabelLegs, legEquiv]

@[simp]
theorem relabelLegs_pair_inr (e : L ≃ M) (D : Diagram V L) (l : L) :
    (D.relabelLegs e).pair (Sum.inr (e l)) = legEquiv V e (D.pair (Sum.inr l)) := by
  simp [relabelLegs, legEquiv]

end Diagram

variable (R : Type*) [CommRing R] {L M : Type*} [DecidableEq L] [DecidableEq M]

/-- The action of a bijection `e` of the legs on the spaces of diagrams: the class of a diagram
goes to the class of the same graph in which the leg `l` is renamed `e l`. -/
def Space.relabelLegs (e : L ≃ M) : Space R L →ₗ[R] Space R M :=
  Space.lift (fun n D => Space.of R n (D.relabelLegs e))
    (fun n D f => by rw [Diagram.relabelLegs_relabel, Space.of_relabel])
    (fun n D v i j hij => by
      rw [Diagram.relabelLegs_conj_swap, Space.of_swap_slots _ _ _ hij])
    (fun n D v w hvw h => by
      rw [Diagram.relabelLegs_conj_swap, Diagram.relabelLegs_conj_swap]
      refine Space.of_ihx _ _ hvw ?_
      rw [Diagram.relabelLegs_pair_inl, h]; rfl)

@[simp]
theorem Space.relabelLegs_of (e : L ≃ M) (n : ℕ) (D : Diagram (Fin n) L) :
    Space.relabelLegs R e (Space.of R n D) = Space.of R n (D.relabelLegs e) :=
  Space.lift_of _ _ _ _ n D

variable (L)

/-- The connected part `A(L; R)conn` of the space of diagrams: the submodule spanned by the
classes of the connected diagrams.

See more: ohtsuki-problems-invariants p.146 ; ohtsuki-problems-invariants p.148
Convention: as a submodule of the space of all diagrams with legs `L`; for `L = Empty` this is `A(∅; R)conn`, for `L = Fin 3` the space of connected diagrams on three fixed points modulo AS and IHX. -/
def connSubmodule : Submodule R (Space R L) :=
  Submodule.span R {x | ∃ (n : ℕ) (D : Diagram (Fin n) L), D.Connected ∧ x = Space.of R n D}

end Jacobi
