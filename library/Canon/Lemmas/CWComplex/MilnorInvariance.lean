/-
Independence of the Milnor torsion of the cell structure.
-/
import Canon.Lemmas.CWComplex.MilnorTorsionUnique
import Canon.Lemmas.CWComplex.SingularComparison
import Canon.Lemmas.GroupRing.TrivialUnits
import Canon.Lemmas.Torsion.BasedHomotopyInvariance

/-!
# The Milnor torsion does not depend on the cell structure

The cellular chain complex of a maximal abelian covering maps by a quasi-isomorphism to its
singular chains.  So every complex of based free modules over `ℤ[H₁(X)]` which maps by a
quasi-isomorphism to the singular chains is homotopy equivalent to it, and, the units of the
group ring of `H = H₁(X) / Tors H₁(X)` being `± h`, computes the Milnor torsion up to a sign and
an element of `H` (`Topology.CWComplex.IsMilnorTorsion.exists_eq_mul_of_quasiIso`).  In particular
two finite CW structures on one space have the same torsion up to `± H`: no cellular
approximation and no common subdivision is needed.
-/

universe u

open CategoryTheory AlgebraicTopology Topology.RelCWComplex

namespace Topology.CWComplex

/-- The lifted cells of a fundamental family as a basis over the group ring, with the torsion they
give after an extension of scalars. -/
theorem FundamentalFamily.exists_basis_isTorsion {E X : Type u} [TopologicalSpace E]
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [RelCWComplex.FiniteDimensional (Set.univ : Set X)] {p : E → X} {G : Type u} [Group G]
    [MulAction G E] [ContinuousConstSMul G E] (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) {F : Type u} [Field F] (ψ : MonoidAlgebra ℤ G →+* F) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) :
    ∃ b : ∀ n, Module.Basis (Fin (k n)) (MonoidAlgebra ℤ G)
        ((coveringCellularChainComplex hp).X n),
      f.IsTorsion hp ψ (fun _ _ => 1) ord (Torsion.acyclicTorsion
        (ExtendScalars.complex ψ (coveringCellularChainComplex hp))
        fun n => ExtendScalars.basis ψ (b n)) := by
  choose B hB using fun n => RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp f n
  refine ⟨fun n => (B n).reindex (ord n).symm,
    fun n => ExtendScalars.basis ψ ((B n).reindex (ord n).symm), fun n j => ?_, rfl⟩
  refine (ExtendScalars.basis_apply ψ _ j).trans ?_
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, hB]
  unfold FundamentalFamily.twistedCellClass
  rw [one_smul]

namespace IsMilnorTorsion

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]

/-- A comparison map to the singular chains and bases computing a Milnor torsion, for one cell
structure and a given maximal abelian covering. -/
theorem exists_comparison [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]
    {E : Type u} [TopologicalSpace E] [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) :
    haveI := hp.1.toMultiplicative.toContinuousConstSMul
    ∃ (φ : coveringCellularChainComplex hp.1.toMultiplicative ⟶ equivariantSingularComplex ℤ E
        (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
      (N : ℕ → ℕ) (m : ℕ) (b : ∀ n, Module.Basis (Fin (N n))
        (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
        ((coveringCellularChainComplex hp.1.toMultiplicative).X n)),
      ChainComplex.InjectiveOnHomology φ ∧ ChainComplex.SurjectiveOnHomology φ ∧
      (∀ i, m < i → N i = 0) ∧
      IsMilnorTorsion (X := X) (Torsion.acyclicTorsion
        (ExtendScalars.complex (milnorHom X) (coveringCellularChainComplex hp.1.toMultiplicative))
        fun n => ExtendScalars.basis (milnorHom X) (b n)) := by
  have := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨τ, hτ⟩ := exists_of_connectedSpace (X := X)
  obtain ⟨f, o, k, ord, -⟩ := hτ.isReidemeisterTorsion hp
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  obtain ⟨φ, hi, hs⟩ :=
    RelCWComplex.exists_chainMap_equivariantSingularComplex ℤ hp.1.toMultiplicative f
  obtain ⟨b, hb⟩ := f.exists_basis_isTorsion hp.1.toMultiplicative (milnorHom X) ord
  exact ⟨φ, k, m, b, hi, hs, hk, E, inferInstance, inferInstance, p, hp, f, _, k, ord, hb⟩

/-- **A complex of based free modules quasi-isomorphic to the singular chains of a maximal abelian
covering computes the Milnor torsion** up to a sign and an element of `H`. -/
theorem exists_eq_mul_of_quasiIso [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]
    {E : Type u} [TopologicalSpace E] [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] [ContinuousConstSMul (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {τ} (h : IsMilnorTorsion (X := X) τ)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) ℕ}
    {g : P ⟶ equivariantSingularComplex ℤ E (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))}
    (hgi : ChainComplex.InjectiveOnHomology g) (hgs : ChainComplex.SurjectiveOnHomology g)
    {N : ℕ → ℕ} (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) (P.X n))
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    ∃ (ε : ℤˣ) (x : Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
      τ = ((ε : ℤ) : FractionRing _) * algebraMap _ _ (MonoidAlgebra.of ℤ _ x) *
        Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) P)
          fun n => ExtendScalars.basis (milnorHom X) (b n) := by
  obtain ⟨φ, N', m', b', hi, hs, hm', hT⟩ := exists_comparison hp
  obtain ⟨q, q', t, t', ht₀, ht, ht₀', ht'⟩ :=
    ChainComplex.exists_homotopy_inverse b' b hgi hgs hi hs
  obtain ⟨u, hu⟩ := Torsion.exists_unit_acyclicTorsion_extendScalars_eq_of_homotopy
    (MonoidAlgebra.mapDomainRingHom ℤ
      (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))))
    (K := FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))))
    (algebraMap _ _) b' b q q' t t' ht₀ ht ht₀' ht' (max m m')
    (fun i hi => hm' i ((le_max_right m m').trans_lt hi))
    (fun i hi => hm i ((le_max_left m m').trans_lt hi))
  obtain ⟨ε₁, g₁, e₁⟩ := exists_eq_mul hT h
  obtain ⟨ε₀, g₀, e₀⟩ := MonoidAlgebra.exists_map_units_eq (K := FractionRing (MonoidAlgebra ℤ
    (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
    AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))) (algebraMap _ _) u
  refine ⟨ε₁ * ε₀, g₁ * g₀, ?_⟩
  rw [e₁]
  refine (congrArg (_ * ·) (hu.trans (congrArg (· * _) e₀))).trans ?_
  rw [map_mul (MonoidAlgebra.of ℤ _), map_mul (algebraMap (MonoidAlgebra ℤ _) (FractionRing _))]
  push_cast [Units.val_mul]
  unfold milnorHom
  ring

/-- **The Milnor torsions for two finite CW structures on one space differ by a sign and an
element of `H`.** -/
theorem exists_eq_mul_of_structures (cw cw' : CWComplex (Set.univ : Set X))
    (fin : letI := cw; Finite (Set.univ : Set X)) (fin' : letI := cw'; Finite (Set.univ : Set X))
    {τ τ'} (h : letI := cw; letI := fin; IsMilnorTorsion (X := X) τ)
    (h' : letI := cw'; letI := fin'; IsMilnorTorsion (X := X) τ') :
    ∃ (ε : ℤˣ) (g : Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
      τ' = ((ε : ℤ) : FractionRing _) *
        algebraMap _ _ (MonoidAlgebra.of ℤ _ g) * τ := by
  obtain ⟨E, _, _, p, hp, -⟩ := id h
  have := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨φ, N, m, b, hi, hs, hm, hT⟩ := @exists_comparison X _ _ _ cw fin E _ _ p hp
  obtain ⟨ε₁, g₁, e₁⟩ := @exists_eq_mul X _ _ _ cw fin _ _ h hT
  obtain ⟨ε₂, g₂, e₂⟩ := @exists_eq_mul_of_quasiIso X _ _ _ cw' fin' E _ _ this p hp _ h' _ _
    hi hs _ b m hm
  refine ⟨ε₂ * ε₁, g₂ * g₁, ?_⟩
  refine (e₂.trans (congrArg (_ * ·) e₁)).trans ?_
  rw [map_mul (MonoidAlgebra.of ℤ _), map_mul (algebraMap (MonoidAlgebra ℤ _) (FractionRing _))]
  push_cast [Units.val_mul]
  ring

end IsMilnorTorsion

end Topology.CWComplex
