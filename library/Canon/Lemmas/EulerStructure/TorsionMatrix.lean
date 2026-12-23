/-
The torsions of an Euler structure for all ring homomorphisms at once, from one sequence of
matrices over the group ring.
-/
import Canon.Lemmas.EulerStructure.TorsionUnique
import Canon.Lemmas.Torsion.BasisMatrix

/-!
# The torsion of an Euler structure from matrices over the group ring

The torsion `τ^φ(X, e, ω)` is defined for one ring homomorphism `φ : ℤ[H₁(X)] → F` at a time,
and its definition involves choices.  To compare the torsions for different `φ`, as one must
for the maximal abelian torsion, the choices have to be made once: a maximal abelian covering,
a fundamental family of cells of the Euler structure, an order of the cells, and a sign that
comes from the real cellular chain complex and the homology orientation.  Then the cells of the
family give bases of the cellular chain complex of the covering over `ℤ[H₁(X)]`, its
differentials have matrices `∂_i` over `ℤ[H₁(X)]`, and for every `φ` the torsion is the sign
times the torsion of the complex of the matrices `φ(∂_i)` over `F`.

* `Topology.CWComplex.IsEulerTorsion.exists_basis_forall`: the statement.
-/

namespace Topology.CWComplex.IsEulerTorsion

universe u

open CategoryTheory AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]
  {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- **One choice for all coefficient fields.**  Let `p : E → X` be a maximal abelian covering of
a finite CW complex, `e` an Euler structure and `ω` a homology orientation of `X`.  There are a
fundamental family `f` of cells in `E`, an order `ord` of the cells of `X`, bases `b n` of the
cellular chain modules of `E` over the group ring `ℤ[H₁(X)]` made of the cells of `f` in the
order `ord`, and a sign `s`, such that for every field `F` and every ring homomorphism
`φ : ℤ[H₁(X)] → F` the torsion `τ^φ(X, e, ω)` is `s` times the torsion of the complex of the
matrices over `F` obtained by applying `φ` to the matrices of the differentials in the bases
`b n` (and `0` if this complex is not acyclic). -/
theorem exists_basis_forall (hp : IsMaximalAbelianCovering p)
    (e : EulerStructure X) (ω : HomologyOrientation X) :
    ∃ (f : FundamentalFamily p) (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
      (b : ∀ n, Module.Basis (Fin (N n))
        (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
        ((coveringCellularChainComplex hp.1.toMultiplicative).X n))
      (s : ℤ),
      IsEulerTorsion.IsFamilyOf f e ∧
      (∀ n j, haveI := hp.1.toMultiplicative.toContinuousConstSMul
        b n j = RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X)
        (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
        (fun g _ => hp.1.toMultiplicative.map_smul g) n (f.lift n (ord n j))) ∧
      ∀ (F : Type u) [Field F]
        (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F),
        IsEulerTorsion φ e ω ((s : F) * Torsion.acyclicTorsion
          (Torsion.matrixComplex
            (fun i => (Torsion.basisMatrix
              (coveringCellularChainComplex hp.1.toMultiplicative) b i).map φ)
            (Torsion.map_mul_map_eq_zero φ (Torsion.basisMatrix_mul _ b)))
          (Torsion.matrixBasis _ _ fun _ => Equiv.refl _)) := by
  classical
  have hq := hp.1.toMultiplicative
  have := hq.toContinuousConstSMul
  have hcell : ∀ n, _root_.Finite (cell (Set.univ : Set X) n) := fun n =>
    RelCWComplex.FiniteType.finite_cell n
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  obtain ⟨f, hf⟩ := exists_isFamilyOf_eq hp e
  obtain ⟨k, hS, hk⟩ := exists_gradedBasis (X := X)
  choose B hB using fun n => RelCWComplex.exists_basis_equivariantCellularComplex ℤ
    hp.1.toMultiplicative f n
  choose bR hbR using fun n =>
    RelCWComplex.exists_basis_cellularChainComplex_id ℝ (Set.univ : Set X) n
  choose hR hhR using fun n =>
    RelCWComplex.exists_basis_isCellularRepresentative_id ℝ n (hS n)
  set ord : ∀ n, Fin (Nat.card (cell (Set.univ : Set X) n)) ≃ cell (Set.univ : Set X) n :=
    fun n => (Finite.equivFin (cell (Set.univ : Set X) n)).symm with hord
  set b : ∀ n, Module.Basis (Fin (Nat.card (cell (Set.univ : Set X) n)))
      (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))
      ((coveringCellularChainComplex hp.1.toMultiplicative).X n) :=
    fun n => (B n).reindex (ord n).symm with hb
  set cR : ∀ n, Module.Basis (Fin (Nat.card (cell (Set.univ : Set X) n))) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (Set.univ : Set X)).X n) :=
    fun n => (bR n).reindex (Finite.equivFin (cell (Set.univ : Set X) n)) with hcR
  have hbapp : ∀ n j, b n j = RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X)
      (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
      (fun g _ => hp.1.toMultiplicative.map_smul g) n (f.lift n (ord n j)) := by
    intro n j
    rw [hb, Module.Basis.reindex_apply, Equiv.symm_symm, hB]
  have hNm : ∀ i, m < i → Nat.card (cell (Set.univ : Set X) i) = 0 := fun i hi =>
    Nat.card_eq_zero.2 (Or.inl (hm i hi.le))
  -- the value of the torsion for an orientation given by the basis `hS`
  have key : ∀ (ω' : HomologyOrientation X), ω'.IsPositive hS → ∀ (F : Type u) [Field F]
      (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F),
      IsEulerTorsion φ e ω' ((SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) *
        Torsion.acyclicTorsion
          (Torsion.matrixComplex
            (fun i => (Torsion.basisMatrix
              (coveringCellularChainComplex hp.1.toMultiplicative) b i).map φ)
            (Torsion.map_mul_map_eq_zero φ (Torsion.basisMatrix_mul _ b)))
          (Torsion.matrixBasis _ _ fun _ => Equiv.refl _)) := by
    intro ω' hω' F _ φ
    refine ⟨E, inferInstance, inferInstance, p, hp, f, _, ord, fun _ _ => 1, cR, k, hR, hS, m, _,
      hf, ⟨fun n => ExtendScalars.basis φ (b n), ?_,
        ((Torsion.acyclicTorsion_extendScalars_eq_matrixComplex φ
          (coveringCellularChainComplex hp.1.toMultiplicative) b m hNm).2).symm⟩, ?_, hhR, hω', ?_,
      rfl⟩
    · intro n j
      refine (ExtendScalars.basis_apply φ (b n) j).trans ?_
      rw [hbapp]
      unfold FundamentalFamily.twistedCellClass
      rw [one_smul]
    · intro n j
      rw [hcR, Module.Basis.reindex_apply,
        hbR n _ (p.comp (f.lift n _)) (fun x => f.apply_lift n _ x)]
      simp [hord]
    · intro n hn
      rw [Finset.mem_Iic]
      by_contra hmn
      exact hn (hNm n (not_le.1 hmn))
  rcases HomologyOrientation.isPositive_or_isPositive_neg hS hk ω with hω | hω
  · refine ⟨f, _, ord, b, ((SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : SignType) : ℤ),
      hf, hbapp, fun F _ φ => ?_⟩
    have h := key ω hω F φ
    convert h using 2
    cases SignType.sign (Torsion.signRefinedTorsion m _ cR hR) <;> simp
  · refine ⟨f, _, ord, b,
      -((SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : SignType) : ℤ),
      hf, hbapp, fun F _ φ => ?_⟩
    have h := neg_iff.1 (key (-ω) hω F φ)
    convert h using 1
    rw [← neg_mul]
    congr 1
    cases SignType.sign (Torsion.signRefinedTorsion m _ cR hR) <;> simp

end Topology.CWComplex.IsEulerTorsion
