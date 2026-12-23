import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.Cells.Semifree

/-!
# Free generators of cell extensions

The generators of a cell extension of a semifree algebra together with those of the base, with
their index type.

* `DerivedGeometry.groundGenerators k`: the ground ring, on no generators;
* `DerivedGeometry.CellExtension.generators E G`: the generators of an extension.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k]

/-- An order on the empty type. -/
@[instance_reducible] def emptyOrder : LinearOrder PEmpty.{u + 1} :=
  LinearOrder.lift' (fun i => (i.elim : ℕ)) fun i => i.elim

variable (k) in
/-- The ground ring has free generators, none of them. -/
noncomputable def groundGenerators : FreeGenerators (groundAlgebra k) :=
  let _ : Unique {e : PEmpty.{u + 1} →₀ ℕ // ∀ i, Odd (PEmpty.elim i : ℕ) → e i ≤ 1} :=
    { default := ⟨0, fun i => i.elim⟩
      uniq := fun e => Subtype.ext (Finsupp.ext fun i => i.elim) }
  { Index := PEmpty
    order := emptyOrder
    gen := PEmpty.elim
    degree := PEmpty.elim
    gen_mem := fun i => i.elim
    basis := Module.Basis.singleton _ k
    basis_eq := fun e => by simp [orderedMonomial, Subsingleton.elim e.1 0] }

variable [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B) (G : FreeGenerators B)

/-- The generators of the base and of the extension. -/
noncomputable def CellExtension.generators : FreeGenerators E.total where
  Index := Lex (G.Index ⊕ E.Index)
  order := inferInstance
  gen := E.sumGen G.gen
  degree := E.sumDegree G.degree
  gen_mem := E.sumGen_mem G.gen G.gen_mem
  basis := E.sumBasis G.basis
  basis_eq := E.sumBasis_apply G.gen G.basis G.basis_eq

namespace CellExtension

/-- The index of a generator of the base. -/
def baseIndex (i : G.Index) : (E.generators G).Index :=
  (toLex (Sum.inl i) : Lex (G.Index ⊕ E.Index))

/-- The index of a generator of the extension. -/
def cellIndex (i : E.Index) : (E.generators G).Index :=
  (toLex (Sum.inr i) : Lex (G.Index ⊕ E.Index))

theorem degree_baseIndex (i : G.Index) :
    (E.generators G).degree (E.baseIndex G i) = G.degree i := rfl

theorem degree_cellIndex (i : E.Index) :
    (E.generators G).degree (E.cellIndex G i) = E.degree i := rfl

theorem gen_baseIndex (i : G.Index) :
    (E.generators G).gen (E.baseIndex G i) = E.incl.hom.toAlgHom (G.gen i) := rfl

theorem gen_cellIndex (i : E.Index) : (E.generators G).gen (E.cellIndex G i) = E.gen i := rfl

/-- Every generator is one of the base or one of the extension. -/
theorem generators_cases (i : (E.generators G).Index) :
    (∃ j, i = E.baseIndex G j) ∨ ∃ j, i = E.cellIndex G j := by
  change G.Index ⊕ E.Index at i
  rcases i with j | j
  exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]

theorem baseIndex_inj {i j : G.Index} : E.baseIndex G i = E.baseIndex G j ↔ i = j :=
  ⟨fun h => Sum.inl_injective (toLex.injective h), fun h => h ▸ rfl⟩

theorem cellIndex_inj {i j : E.Index} : E.cellIndex G i = E.cellIndex G j ↔ i = j :=
  ⟨fun h => Sum.inr_injective (toLex.injective h), fun h => h ▸ rfl⟩

theorem baseIndex_ne_cellIndex (i : G.Index) (j : E.Index) :
    E.baseIndex G i ≠ E.cellIndex G j :=
  fun h => Sum.inl_ne_inr (toLex.injective h)

end CellExtension

end DerivedGeometry
