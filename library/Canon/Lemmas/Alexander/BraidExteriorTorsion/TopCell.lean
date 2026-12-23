/-
The top differential of a compact 3-manifold with boundary over the Laurent polynomials.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Complex
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.CWComplex.ThreeManifoldTopMinors

/-!
# The top differential over `ℤ[t, t⁻¹]` splits

For a compact 3-manifold `X` with non-empty boundary and a finite CW structure, a regular
covering with group `G` and a homomorphism `ψ` from `G` onto the infinite cyclic group, the top
differential of `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` has a left inverse: in the bases of lifted cells it is
that of the infinite cyclic covering `E / ker ψ`, whose maximal minors generate the unit ideal.

* `Topology.CWComplex.exists_leftInverse_extendScalars_d_top`: the left inverse.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace Topology.CWComplex

/-- **The top differential over `ℤ[t, t⁻¹]` of a compact 3-manifold with boundary has a left
inverse.** -/
theorem exists_leftInverse_extendScalars_d_top {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [CWComplex (Set.univ : Set X)]
    [CWComplex.Finite (Set.univ : Set X)] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (hbd : ((𝓡∂ (2 + 1)).boundary X).Nonempty) [PathConnectedSpace E] {G : Type} [Group G]
    [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) :
    haveI := hp.toContinuousConstSMul
    ∃ L : (ExtendScalars.complex (Alexander.groupRingHom ψ)
          (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
            fun g _ => hp.map_smul g)).X 2 →ₗ[ℤ[T;T⁻¹]]
        (ExtendScalars.complex (Alexander.groupRingHom ψ)
          (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
            fun g _ => hp.map_smul g)).X 3,
      ∀ x, L (((ExtendScalars.complex (Alexander.groupRingHom ψ)
          (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
            fun g _ => hp.map_smul g)).d 3 2).hom x) = x := by
  have := hp.toContinuousConstSMul
  obtain ⟨Y, tY, aY, r, q, hq, hqr, hr, hrsurj⟩ := hp.exists_quotient_of_surjective ψ hψ
  have := hq.toContinuousConstSMul
  have : PathConnectedSpace Y := hrsurj.pathConnectedSpace r.continuous
  let p' : C(E, X) := ⟨p, hp.continuous⟩
  let q' : C(Y, X) := ⟨q, hq.continuous⟩
  have hp' : IsQuotientCoveringMap p' G := hp
  have hq' : IsQuotientCoveringMap q' (Multiplicative ℤ) := hq
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp'.isCoveringMap, hp'.surjective⟩
  let f' : FundamentalFamily q' :=
    .mk hq.isCoveringMap (fun n i => r.comp (f.lift n i)) fun n i v => by
      rw [ContinuousMap.comp_apply]
      exact (hqr _).trans (f.apply_lift n i v)
  choose B hB using fun n => RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp' f n
  choose B' hB' using fun n => RelCWComplex.exists_basis_equivariantCellularComplex ℤ hq' f' n
  have hfin : ∀ n, _root_.Finite (RelCWComplex.cell (Set.univ : Set X) n) :=
    fun n => RelCWComplex.FiniteType.finite_cell n
  let ord : ∀ n, Fin (Nat.card (RelCWComplex.cell (Set.univ : Set X) n)) ≃
      RelCWComplex.cell (Set.univ : Set X) n := fun n => (Finite.equivFin _).symm
  let b := fun n => (B' n).reindex (ord n).symm
  have hb : ∀ n j, b n j = RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X)
      (Multiplicative ℤ) (fun g _ => hq'.map_smul g) n (f'.lift n (ord n j)) := fun n j => by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hB']
  have key := one_mem_span_range_det_basisMatrix_top hq' f' ord b hb 2 hbd
  let e : ℤ[T;T⁻¹] ≃+* MonoidAlgebra ℤ (Multiplicative ℤ) := AddMonoidAlgebra.toMultiplicative ℤ ℤ
  have he : ∀ x : MonoidAlgebra ℤ G, e (Alexander.groupRingHom ψ x) =
      MonoidAlgebra.mapRingHom (Multiplicative ℤ) (Int.castRingHom ℤ)
        (MonoidAlgebra.mapDomainRingHom ℤ ψ x) := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [Alexander.groupRingHom_of]
      refine (AddMonoidAlgebra.toMultiplicative_single _ _).trans ?_
      simp [MonoidAlgebra.of_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul z x hx => simp only [map_zsmul, hx]
  let D := ExtendScalars.complex (Alexander.groupRingHom ψ)
    (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G fun g _ => hp'.map_smul g)
  let c : ∀ n, Module.Basis (Fin (Nat.card (RelCWComplex.cell (Set.univ : Set X) n))) ℤ[T;T⁻¹]
      (D.X n) :=
    fun n => ExtendScalars.basis (Alexander.groupRingHom ψ) ((B n).reindex (ord n).symm)
  refine Torsion.exists_leftInverse_d_of_one_mem_span_range_det D c 2 ?_
  have hAY : ∀ i j, Torsion.basisMatrix (coveringCellularChainComplex hq') b 2 j i =
      e (Torsion.basisMatrix D c 2 j i) := fun i j => by
    rw [Torsion.basisMatrix, Torsion.basisMatrix, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply,
      Equiv.symm_symm]
    refine (repr_d_eq_map_repr_d ℤ hp' hq' ψ r hqr hr f f' (fun _ _ _ => rfl) 2 (B 3) (hB 3)
      (B 2) (hB 2) (B' 3) (hB' 3) (B' 2) (hB' 2) _ _).trans ?_
    rw [← he]
    refine congrArg e ?_
    refine Eq.trans ?_ (congrArg (fun v => (c 2).repr v j)
      (congrArg ((ExtendScalars.complex (Alexander.groupRingHom ψ) _).d 3 2).hom
        (ExtendScalars.basis_apply (Alexander.groupRingHom ψ) ((B 3).reindex (ord 3).symm) i))).symm
    change _ = (c 2).repr (ExtendScalars.map _ _ (ExtendScalars.mk _ _)) j
    rw [ExtendScalars.map_mk]
    refine Eq.trans ?_ (ExtendScalars.coord_mk (Alexander.groupRingHom ψ)
      ((B 2).reindex (ord 2).symm) _ j).symm
    rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
    rfl
  have h : (Ideal.span (Set.range fun s => ((Torsion.basisMatrix D c 2).submatrix s id).det)).map
      (e : ℤ[T;T⁻¹] →+* MonoidAlgebra ℤ (Multiplicative ℤ)) =
      Ideal.span (Set.range fun s => ((Torsion.basisMatrix (coveringCellularChainComplex hq') b
        2).submatrix s id).det) := by
    rw [Ideal.map_span, ← Set.range_comp]
    refine congrArg (fun g => Ideal.span (Set.range g)) (funext fun s => ?_)
    rw [Function.comp_apply, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun j i => ?_)
    exact (hAY i (s j)).symm
  rw [← h] at key
  obtain ⟨x, hx, hx'⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).1 key
  rwa [e.injective (hx'.trans (map_one e).symm)] at hx

end Topology.CWComplex
