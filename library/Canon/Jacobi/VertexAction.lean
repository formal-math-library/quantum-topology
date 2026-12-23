import Canon.Jacobi.Vogel
import Canon.Lemmas.Jacobi.Vogel
import Canon.Lemmas.Jacobi.InsertAtConnected

/-!
# The action of Vogel's `Λ` by insertion at a trivalent vertex, and the product of `Λ`

An element of `Λ` acts on the spaces of diagrams: it is inserted at a trivalent vertex of a
connected diagram. Acting on `Λ` itself this gives the product of `Λ`, with the tripod as unit.
-/

noncomputable section

namespace Jacobi

namespace Lambda

/-- The action of `Λ` on the space of diagrams with legs `L` by insertion at a trivalent vertex:
`u` sends the class of a connected diagram with a trivalent vertex to the class obtained by
inserting `u` at one of its trivalent vertices, and the class of any other diagram to zero.

See more: ohtsuki-problems-invariants p.148 ; cdm-vassiliev-book p.223
Convention: defined on the whole space by sending the diagrams that are not connected or have no trivalent vertex to zero; on a connected diagram the insertion is made at the first vertex, every other vertex giving the same element. -/
def act (L : Type*) [DecidableEq L] : Lambda →ₗ[ℚ] Space ℚ L →ₗ[ℚ] Space ℚ L where
  toFun u := Space.lift (vertexInsert ℚ (val u)) (vertexInsert_relabel (relabelLegs_val u))
    (vertexInsert_swap_slots (relabelLegs_val u)) (vertexInsert_ihx (relabelLegs_val u))
  map_add' u u' := Space.hom_ext fun n D => by
    rw [LinearMap.add_apply, Space.lift_of, Space.lift_of, Space.lift_of, map_add,
      vertexInsert_add]
  map_smul' c u := Space.hom_ext fun n D => by
    rw [LinearMap.smul_apply, Space.lift_of, Space.lift_of, map_smul, RingHom.id_apply,
      vertexInsert_smul]

@[simp]
theorem act_of (L : Type*) [DecidableEq L] (u : Lambda) (n : ℕ) (D : Diagram (Fin n) L) :
    act L u (Space.of ℚ n D) = vertexInsert ℚ (val u) n D :=
  Space.lift_of (vertexInsert ℚ (val u)) (vertexInsert_relabel (relabelLegs_val u))
    (vertexInsert_swap_slots (relabelLegs_val u)) (vertexInsert_ihx (relabelLegs_val u)) n D

variable {L M : Type*} [DecidableEq L] [DecidableEq M]

/-- The action of `Λ` takes values in the connected part of the space of diagrams. -/
theorem act_mem_conn (u : Lambda) (x : Space ℚ L) : act L u x ∈ connSubmodule ℚ L := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof n D => rw [act_of]; exact vertexInsert_mem (val_mem_conn u) n D
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The action of `Λ` commutes with renaming the legs. -/
theorem relabelLegs_act (u : Lambda) (e : L ≃ M) (x : Space ℚ L) :
    Space.relabelLegs ℚ e (act L u x) = act M u (Space.relabelLegs ℚ e x) := by
  have h : (Space.relabelLegs ℚ e).comp (act L u) = (act M u).comp (Space.relabelLegs ℚ e) :=
    Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, act_of, Space.relabelLegs_of, act_of,
        vertexInsert_relabelLegs]
  exact LinearMap.congr_fun h x

/-- The action of an element of `Λ` on the space of diagrams with three legs maps `Λ` to
itself. -/
theorem act_mem (u y : Lambda) : act (Fin 3) u (val y) ∈ Lambda :=
  ⟨act_mem_conn u _, fun σ => by rw [relabelLegs_act, relabelLegs_val, map_zsmul_unit]⟩

/-- The product of `Λ`: `x * y` is obtained by inserting `x` at a trivalent vertex of `y`. -/
instance : Mul Lambda := ⟨fun x y => ⟨act (Fin 3) x (val y), act_mem x y⟩⟩

/-- The unit of `Λ`: the class of the tripod. -/
instance : One Lambda := ⟨⟨Diagram.tripod.cls ℚ, Diagram.tripod_cls_mem_lambda⟩⟩

theorem val_mul (x y : Lambda) : val (x * y) = act (Fin 3) x (val y) := rfl

theorem val_one : val (1 : Lambda) = Diagram.tripod.cls ℚ := rfl

end Lambda

end Jacobi
