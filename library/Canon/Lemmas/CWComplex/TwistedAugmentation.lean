/-
The twisted cellular chain complex of a covering is not acyclic when the coefficients are not
twisted.
-/
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.EulerStructure.FamilyCoordinates
import Canon.Lemmas.Topology.SimplexToClosedBall
import Canon.Lemmas.Torsion.EulerCount

/-!
# The augmentation of the twisted cellular chain complex

Let `p : E → X` be a regular covering of a CW complex with group `G` and `φ : ℤ[G] → F` a ring
homomorphism to a field that sends every element of `G` to `1`.  The points of `E` over the
vertices of `X` all give the same vector of `F ⊗_φ C_0(E)` as the lifted vertex of a fundamental
family under them, so the linear form on `F ⊗_φ C_0(E)` with value `1` on the lifted vertices
kills the boundaries of the lifted edges.  Hence `F ⊗_φ C_*(E)` is not acyclic if `X` has a
vertex.

## Main results

* `Topology.CWComplex.FundamentalFamily.exists_smul_lift_zero_eq`: the points over the vertices
  are the translates of the lifted vertices.
* `Topology.CWComplex.not_acyclic_twistedCellularChainComplex_of_forall_eq_one`: the complex is
  not acyclic.
-/

open CategoryTheory AlgebraicTopology Set Metric

universe u v w

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : C(E, X)} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

/-- A point of the covering space over the `0`-skeleton is a translate of the vertex of a
fundamental family under it. -/
theorem FundamentalFamily.exists_smul_lift_zero_eq (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) {e : E}
    (he : e ∈ RelCWComplex.liftedSkeletonLT p (univ : Set X) 1) :
    ∃ (j : cell (univ : Set X) 0) (g : G), ∀ v, g • f.lift 0 j v = e := by
  have h1 : p e ∈ ⋃ j : cell (univ : Set X) 0, RelCWComplex.closedCell 0 j := by
    have h := RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ
      (C := (univ : Set X)) 0
    rw [Nat.cast_zero, zero_add, CWComplex.skeletonLT_zero_eq_empty, empty_union] at h
    rw [h]
    exact he
  obtain ⟨j, v, hv, hvp⟩ := mem_iUnion.1 h1
  have h2 : p e = p (f.lift 0 j ⟨v, hv⟩) := ((f.apply_lift 0 j _).trans hvp).symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hp.apply_eq_iff_mem_orbit.1 h2)
  refine ⟨j, g, fun w => ?_⟩
  rw [Subsingleton.elim w ⟨v, hv⟩]
  exact hg

/-- **Untwisted coefficients give a complex that is not acyclic.** Let `p : E → X` be a regular
covering of a CW complex with a vertex, with group `G`, and `φ : ℤ[G] → F` a ring homomorphism
to a field with `φ(g) = 1` for every `g` in `G`.  Then the complex `F ⊗_φ C_*(E)` is not
acyclic: the linear form on its chains of degree `0` with value `1` on the lifted vertices
vanishes on the boundaries. -/
theorem not_acyclic_twistedCellularChainComplex_of_forall_eq_one (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (hφ : ∀ g : G, φ (MonoidAlgebra.of ℤ G g) = 1) (i₀ : cell (univ : Set X) 0) :
    ¬ (twistedCellularChainComplex hp φ).Acyclic := by
  intro hC
  have := hp.toContinuousConstSMul
  obtain ⟨B₀, hB₀⟩ := RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp f 0
  obtain ⟨B₁, hB₁⟩ := RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp f 1
  let c₀ : Module.Basis (cell (univ : Set X) 0) F ((twistedCellularChainComplex hp φ).X 0) :=
    ExtendScalars.basis φ B₀
  let c₁ : Module.Basis (cell (univ : Set X) 1) F ((twistedCellularChainComplex hp φ).X 1) :=
    ExtendScalars.basis φ B₁
  have hc₀ : ∀ j, c₀ j = ExtendScalars.mk φ (RelCWComplex.equivariantCellClass ℤ
      (univ : Set X) G (fun g _ => hp.map_smul g) 0 (f.lift 0 j)) := fun j =>
    (ExtendScalars.basis_apply φ B₀ j).trans (congrArg _ (hB₀ j))
  have hc₁ : ∀ j, c₁ j = ExtendScalars.mk φ (RelCWComplex.equivariantCellClass ℤ
      (univ : Set X) G (fun g _ => hp.map_smul g) 1 (f.lift 1 j)) := fun j =>
    (ExtendScalars.basis_apply φ B₁ j).trans (congrArg _ (hB₁ j))
  let ε : (twistedCellularChainComplex hp φ).X 0 →ₗ[F] F := c₀.constr F fun _ => (1 : F)
  have hε : ∀ j, ε (c₀ j) = 1 := fun j => c₀.constr_basis F _ j
  -- the class of a point over a vertex has augmentation `1`
  have hpt : ∀ e : E, e ∈ RelCWComplex.liftedSkeletonLT p (univ : Set X) 1 →
      ε (ExtendScalars.mk φ (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) 0 (ContinuousMap.const _ e))) = 1 := by
    intro e he
    obtain ⟨j, g, hg⟩ := f.exists_smul_lift_zero_eq hp he
    have hconst : ContinuousMap.const _ e = (RelCWComplex.smulMap G g).comp (f.lift 0 j) := by
      ext v
      exact (hg v).symm
    rw [hconst, ← RelCWComplex.of_smul_equivariantCellClass, ExtendScalars.mk_smul, hφ,
      one_smul, ← hc₀]
    exact hε j
  -- the augmentation vanishes on the boundaries of the lifted edges
  have hd : ε ∘ₗ ((twistedCellularChainComplex hp φ).d 1 0).hom = 0 := by
    refine c₁.ext fun i => ?_
    have hn1 : ‖(stdSimplex.toClosedBall 1 (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) :
        Fin 1 → ℝ)‖ = 1 := by
      rw [stdSimplex.coe_toClosedBall_one_vertex_one, pi_norm_const, norm_one]
    have hn0 : ‖(stdSimplex.toClosedBall 1 (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) :
        Fin 1 → ℝ)‖ = 1 := by
      rw [stdSimplex.coe_toClosedBall_one_vertex_zero, pi_norm_const, norm_neg, norm_one]
    have h₁ := f.lift_mem_liftedSkeletonLT_of_norm_eq_one 1 i _ hn1
    have h₀ := f.lift_mem_liftedSkeletonLT_of_norm_eq_one 1 i _ hn0
    have h3 := RelCWComplex.cellularChainComplex_d_cellClass_one ℤ p (univ : Set X)
      (f.lift 1 i) (f.lift_mem_liftedSkeletonLT 1 i) h₀ h₁
    have h2 := congrArg (fun d => d.hom (RelCWComplex.cellClass ℤ p (univ : Set X) 1
      (f.lift 1 i))) (RelCWComplex.cellularChainComplex_dB ℤ p (univ : Set X) 0)
    have h4 : ((RelCWComplex.equivariantCellularComplex ℤ (univ : Set X) G
          fun g _ => hp.map_smul g).d 1 0).hom
        (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) 1
          (f.lift 1 i)) =
        RelCWComplex.equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) 0
            (ContinuousMap.const _
              (f.lift 1 i (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)))) -
          RelCWComplex.equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) 0
            (ContinuousMap.const _
              (f.lift 1 i (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)))) :=
      (RelCWComplex.equivariantCellularComplex_d_hom_apply ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) 0 _).trans (h2.symm.trans h3)
    let a₁ : (twistedCellularChainComplex hp φ).X 0 :=
      ExtendScalars.mk φ (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) 0 (ContinuousMap.const _
          (f.lift 1 i (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)))))
    let a₀ : (twistedCellularChainComplex hp φ).X 0 :=
      ExtendScalars.mk φ (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) 0 (ContinuousMap.const _
          (f.lift 1 i (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)))))
    have h5 : ((twistedCellularChainComplex hp φ).d 1 0).hom (c₁ i) = a₁ - a₀ := by
      rw [hc₁]
      exact (twistedCellularChainComplex_d_mk hp φ 0 _).trans
        ((congrArg (ExtendScalars.mk φ) h4).trans (map_sub (ExtendScalars.mk φ) _ _))
    rw [LinearMap.comp_apply, LinearMap.zero_apply, h5, map_sub]
    exact sub_eq_zero.2 ((hpt _ h₁).trans (hpt _ h₀).symm)
  have htop := Torsion.range_d_zero_of_acyclic hC
  obtain ⟨x, hx⟩ : c₀ i₀ ∈ LinearMap.range ((twistedCellularChainComplex hp φ).d 1 0).hom := by
    rw [htop]
    trivial
  have h1 := hε i₀
  rw [← hx] at h1
  have h0 : ε (((twistedCellularChainComplex hp φ).d 1 0).hom x) = 0 :=
    LinearMap.congr_fun hd x
  exact one_ne_zero (h1.symm.trans h0)

end Topology.CWComplex
