import Canon.Lemmas.CWComplex.CellularBasis

/-!
# The oriented lifted cells are a basis of the cellular chains of a covering

For a regular covering `p : E → X` of a CW complex with group `G`, the cells of a fundamental
family, one cell of `E` over each cell of `X`, form a basis of the cellular chains of `E` over
the group ring `ℤ[G]` (`Topology.RelCWComplex.exists_basis_equivariantCellularComplex`).
Here the cells are moreover oriented: the class of the lifted cell over the cell `i` is
multiplied by a sign `o i`.  The signed classes are again a basis
(`Topology.RelCWComplex.exists_basis_units_smul_equivariantCellClass`), so they are linearly
independent over `ℤ[G]` and span the module of cellular chains.
-/

open Set

universe u

namespace Topology.RelCWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- **The oriented lifted cells form a basis over the group ring.**  Let `p : E → X` be a
covering of a CW complex whose group `G` of deck transformations acts transitively on the fibres,
`f` a fundamental family of lifted cells and `o` a choice of a sign for every `n`-cell of `X`.
The classes of the lifted `n`-cells of the family, each multiplied by its sign, form a basis of
the module of cellular `n`-chains of `E` over the group ring `ℤ[G]`. -/
theorem exists_basis_units_smul_equivariantCellClass (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) (o : cell (univ : Set X) n → ℤˣ) :
    ∃ b : Module.Basis (cell (univ : Set X) n) (MonoidAlgebra ℤ G)
        ((equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g).X n),
      ∀ i, b i = o i • equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n i) := by
  obtain ⟨b, hb⟩ := exists_basis_equivariantCellularComplex ℤ hp f n
  have hu : ∀ i, IsUnit (((o i : ℤ) : MonoidAlgebra ℤ G)) := fun i =>
    (o i).isUnit.map (Int.castRingHom (MonoidAlgebra ℤ G))
  refine ⟨b.isUnitSMul hu, fun i => ?_⟩
  rw [Module.Basis.isUnitSMul_apply, hb, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- The classes of the lifted cells of a fundamental family, each multiplied by a sign, are
linearly independent over the group ring `ℤ[G]` of the covering. -/
theorem linearIndependent_units_smul_equivariantCellClass (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) (o : cell (univ : Set X) n → ℤˣ) :
    LinearIndependent (MonoidAlgebra ℤ G) fun i : cell (univ : Set X) n =>
      o i • equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n (f.lift n i) := by
  obtain ⟨b, hb⟩ := exists_basis_units_smul_equivariantCellClass hp f n o
  have h : (fun i : cell (univ : Set X) n =>
      o i • equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n i)) = b := funext fun i => (hb i).symm
  rw [h]
  exact b.linearIndependent

/-- The classes of the lifted cells of a fundamental family, each multiplied by a sign, span the
module of cellular chains of the covering space over the group ring `ℤ[G]`. -/
theorem top_le_span_units_smul_equivariantCellClass (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) (o : cell (univ : Set X) n → ℤˣ) :
    ⊤ ≤ Submodule.span (MonoidAlgebra ℤ G) (Set.range fun i : cell (univ : Set X) n =>
      o i • equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n (f.lift n i)) := by
  obtain ⟨b, hb⟩ := exists_basis_units_smul_equivariantCellClass hp f n o
  have h : (fun i : cell (univ : Set X) n =>
      o i • equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n i)) = b := funext fun i => (hb i).symm
  rw [h]
  exact b.span_eq.ge

end Topology.RelCWComplex
