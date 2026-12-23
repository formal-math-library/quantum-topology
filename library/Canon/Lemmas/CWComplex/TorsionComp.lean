/-
Reidemeister torsion with respect to a homomorphism that factors through an intermediate ring.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.Torsion.ExtendScalarsComp

/-!
# Reidemeister torsion through an intermediate ring

Let `p : E → X` be a quotient covering map, with group `G`, of a finite CW complex, and let the
ring homomorphism from `ℤ[G]` to a field `F` factor as `ι ∘ ψ` through a commutative ring `Λ`.
Then `D = Λ ⊗_ψ C_*(E)` is a complex of free `Λ`-modules, based by the lifted cells, the twisted
complex `F ⊗_{ι ∘ ψ} C_*(E)` is `F ⊗_ι D`, and every value of the Reidemeister torsion for
`ι ∘ ψ` is the torsion of `F ⊗_ι D` for the bases induced by `Λ`-bases of `D`:
`Topology.CWComplex.IsReidemeisterTorsion.exists_basis_of_comp`.
-/

open CategoryTheory Set

universe u v w

namespace Topology.RelCWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- **The lifted cells form a basis of the cellular chains with coefficients in a commutative
ring.**  For a quotient covering map `p : E → X` of a CW complex with group `G`, a ring
homomorphism `ψ : ℤ[G] → Λ` to a commutative ring, one lift of every cell, signs `o` and an
enumeration `ord` of the cells, the vectors `1 ⊗ (± lifted cell)` form bases of the modules
`Λ ⊗_ψ C_n(E)`. -/
theorem exists_basis_extendScalars_of_commRing {Λ : Type v} [CommRing Λ]
    (hp : IsQuotientCoveringMap p G)
    (ψ : MonoidAlgebra ℤ G →+* Λ) (f : Topology.CWComplex.FundamentalFamily p)
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set X) n) :
    ∃ d : ∀ n, Module.Basis (Fin (k n)) Λ
        ((ExtendScalars.complex ψ (equivariantCellularComplex ℤ (univ : Set X) G
          fun g _ => hp.map_smul g)).X n),
      ∀ n j, d n j = ExtendScalars.mk ψ (o n (ord n j) •
        equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f.lift n (ord n j))) := by
  choose B hB using fun n => exists_basis_equivariantCellularComplex ℤ hp f n
  have hu : ∀ n (j : Fin (k n)), IsUnit (((o n (ord n j) : ℤ) : Λ)) := fun n j =>
    (o n (ord n j)).isUnit.map (Int.castRingHom Λ)
  have key : ∀ n (j : Fin (k n)),
      ((ExtendScalars.basis ψ (B n)).reindex (ord n).symm).isUnitSMul (hu n) j =
        ExtendScalars.mk ψ (o n (ord n j) •
          equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
            (f.lift n (ord n j))) := by
    intro n j
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      ExtendScalars.basis_apply, hB, Units.smul_def, map_zsmul, Int.cast_smul_eq_zsmul]
  exact ⟨fun n => ((ExtendScalars.basis ψ (B n)).reindex (ord n).symm).isUnitSMul (hu n), key⟩

/-- **The torsion of the twisted cellular chains through an intermediate ring.**  If the ring
homomorphism to the field `F` is a composite `ι ∘ ψ` through a commutative ring `Λ`, the torsion
of `F ⊗_{ι ∘ ψ} C_*(E)` for the bases `c` of lifted cells is the torsion of `F ⊗_ι D` for the
bases induced by the `Λ`-bases of lifted cells of the complex `D = Λ ⊗_ψ C_*(E)`. -/
theorem exists_basis_acyclicTorsion_extendScalars_comp {Λ : Type v} [CommRing Λ] {F : Type v}
    [Field F] (hp : IsQuotientCoveringMap p G) (ψ : MonoidAlgebra ℤ G →+* Λ) (ι : Λ →+* F)
    (f : Topology.CWComplex.FundamentalFamily p) (o : ∀ n, cell (univ : Set X) n → ℤˣ)
    {k : ℕ → ℕ} (ord : ∀ n, Fin (k n) ≃ cell (univ : Set X) n)
    (c : ∀ n, Module.Basis (Fin (k n)) F
      ((ExtendScalars.complex (ι.comp ψ) (equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g)).X n))
    (hc : ∀ n j, c n j = ExtendScalars.mk (ι.comp ψ) (o n (ord n j) •
      equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n (ord n j))))
    (m : ℕ) (hm : ∀ i, m < i → k i = 0) :
    ∃ d : ∀ n, Module.Basis (Fin (k n)) Λ
        ((ExtendScalars.complex ψ (equivariantCellularComplex ℤ (univ : Set X) G
          fun g _ => hp.map_smul g)).X n),
      (∀ n j, d n j = ExtendScalars.mk ψ (o n (ord n j) •
        equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f.lift n (ord n j)))) ∧
      Torsion.acyclicTorsion _ c =
        Torsion.acyclicTorsion (ExtendScalars.complex ι (ExtendScalars.complex ψ
          (equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g)))
          (fun n => ExtendScalars.basis ι (d n)) := by
  obtain ⟨d, hd⟩ := exists_basis_extendScalars_of_commRing hp ψ f o ord
  exact ⟨d, hd, ExtendScalars.acyclicTorsion_complex_comp ψ ι _ d c _ hd hc m hm⟩

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- The twisted complex `F ⊗_{ι ∘ ψ} C_*(E)` is acyclic exactly when the complex `F ⊗_ι D`
obtained from `D = Λ ⊗_ψ C_*(E)` is. -/
theorem twistedCellularChainComplex_comp_acyclic_iff {Λ : Type v} [CommRing Λ] {F : Type v}
    [Field F] (hp : IsQuotientCoveringMap p G) (ψ : MonoidAlgebra ℤ G →+* Λ) (ι : Λ →+* F) :
    haveI := hp.toContinuousConstSMul
    (twistedCellularChainComplex hp (ι.comp ψ)).Acyclic ↔
      (ExtendScalars.complex ι (ExtendScalars.complex ψ
        (RelCWComplex.equivariantCellularComplex ℤ (univ : Set X) G
          fun g _ => hp.map_smul g))).Acyclic :=
  (ExtendScalars.acyclic_complex_comp_iff ψ ι _).symm

/-- **A Reidemeister torsion with respect to a composite homomorphism is the torsion of a based
complex of free modules over the intermediate ring.**  Let `τ` be a value of the Reidemeister
torsion of the finite CW complex `X` with respect to `ι ∘ ψ : ℤ[G] → Λ → F`.  Then the complex
`D = Λ ⊗_ψ C_*(E)` has `Λ`-bases `d`, finite in every degree and empty in large degrees, such
that `τ` is the torsion of `F ⊗_ι D` for the bases `1 ⊗ d`. -/
theorem IsReidemeisterTorsion.exists_basis_of_comp [Finite (univ : Set X)] {Λ : Type v}
    [CommRing Λ] {F : Type v} [Field F] {hp : IsQuotientCoveringMap p G}
    {ψ : MonoidAlgebra ℤ G →+* Λ} {ι : Λ →+* F} {τ : F}
    (h : IsReidemeisterTorsion hp (ι.comp ψ) τ) :
    haveI := hp.toContinuousConstSMul
    ∃ (k : ℕ → ℕ) (d : ∀ n, Module.Basis (Fin (k n)) Λ
        ((ExtendScalars.complex ψ (RelCWComplex.equivariantCellularComplex ℤ
          (univ : Set X) G fun g _ => hp.map_smul g)).X n)) (m : ℕ),
      (∀ i, m < i → k i = 0) ∧
      τ = Torsion.acyclicTorsion (ExtendScalars.complex ι (ExtendScalars.complex ψ
          (RelCWComplex.equivariantCellularComplex ℤ (univ : Set X) G
            fun g _ => hp.map_smul g)))
        (fun n => ExtendScalars.basis ι (d n)) := by
  obtain ⟨f, o, k, ord, c, hc, rfl⟩ := h
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have := hp.toContinuousConstSMul
  obtain ⟨d, -, hd⟩ := RelCWComplex.exists_basis_acyclicTorsion_extendScalars_comp hp ψ ι f o
    ord c hc m hk
  exact ⟨k, d, m, hk, hd⟩

end Topology.CWComplex
