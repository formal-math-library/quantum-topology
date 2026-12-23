import Canon.Lemmas.CWComplex.TopCycle

/-!
# Vectors killed by the top differential of a covering

Let `p : E → X` be a regular covering with group `G` of a CW complex without cells of dimension
greater than `m + 1`, and let `P` be the matrix, over the group ring `R[G]`, of the
differential `C_{m+1}(E; R) → C_m(E; R)` in the bases of the cells of a fundamental family.
A vector `v` over `R[G]` with `∑ i, P j i * v i = 0` for all `j` is a cellular `(m + 1)`-cycle
`∑ i, v i • ẽ_i`, whose coefficient at the cell `g • ẽ_i` is the coefficient of `v i` at `g`.
The results of `Canon/Lemmas/CWComplex/TopCycle.lean` on such cycles become statements on these
vectors.

## Main results

* `Representation.repr_asModuleEquiv_smul`, `Representation.repr_asModuleEquiv_sum_smul`: the
  coordinates, over the ground ring, of a combination over the group ring of basis vectors.
* `Topology.RelCWComplex.eq_zero_of_coeff_eq_zero_of_detection`: when the homology of `E` in
  degree `m + 1` is detected at the centre of a cell, a vector killed by `P` with a vanishing
  coefficient at this cell is zero.
* `Topology.RelCWComplex.eq_zero_of_sum_mul_eq_zero_of_subsingleton`: when `H_{m+1}(E; R) = 0`,
  a vector killed by `P` is zero.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- Let `b` be a basis of a representation of `G` indexed by `ι × G`, whose vector of index
`(i, g)` is the translate by `g` of a vector `v i`.  The coordinate of index `(i', g)` of the
multiple `r • v i` by an element `r` of the group algebra is the coefficient of `r` at `g` if
`i' = i`, and zero otherwise. -/
theorem repr_asModuleEquiv_smul {ι : Type*} [DecidableEq ι] (b : Module.Basis (ι × G) k V)
    (v : ι → V)
    (h : ∀ i g, b (i, g) = ρ g (v i)) (r : MonoidAlgebra k G) (i i' : ι) (g : G) :
    b.repr (ρ.asModuleEquiv (r • ρ.asModuleEquiv.symm (v i))) (i', g) =
      if i' = i then r.coeff g else 0 := by
  classical
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_smul, map_add, map_add, Finsupp.add_apply, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    split_ifs <;> simp
  | single g' a =>
    have h1 : ρ.asModuleEquiv (MonoidAlgebra.single g' a • ρ.asModuleEquiv.symm (v i)) =
        a • b (i, g') := by
      rw [h]
      exact ρ.single_smul a g' _
    rw [h1, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
    by_cases hi : i' = i
    · subst hi
      by_cases hg : g' = g
      · subst hg
        simp
      · simp [hg]
    · have hne : ¬ (i, g') = (i', g) := fun hh => hi (Prod.mk.inj hh).1.symm
      simp [hi, hne]

/-- Let `b` be a basis of a representation of `G` indexed by `ι × G`, whose vector of index
`(i, g)` is the translate by `g` of a vector `v i`.  The coordinate of index `(i₀, g₀)` of a
combination `∑ i, r i • v i` with coefficients in the group algebra is the coefficient of
`r i₀` at `g₀`. -/
theorem repr_asModuleEquiv_sum_smul {ι : Type*} [Fintype ι] (b : Module.Basis (ι × G) k V)
    (v : ι → V) (h : ∀ i g, b (i, g) = ρ g (v i)) (r : ι → MonoidAlgebra k G) (i₀ : ι)
    (g₀ : G) :
    b.repr (ρ.asModuleEquiv (∑ i, r i • ρ.asModuleEquiv.symm (v i))) (i₀, g₀) =
      (r i₀).coeff g₀ := by
  classical
  rw [map_sum, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun i _ => repr_asModuleEquiv_smul ρ b v h (r i) i i₀ g₀,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

end Representation

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- The differential of a combination `∑ i, v i • ẽ_i` of the vectors of a basis of the
`(m + 1)`-chains over the group ring vanishes exactly when the vector `v` is killed by the
matrix of the differential. -/
theorem d_sum_smul_eq_zero_iff (hp : ∀ (g : G) (e : E), p (g • e) = p e) (m : ℕ)
    {ι₁ ι₀ : Type*} [Fintype ι₁]
    (b₁ : Module.Basis ι₁ (MonoidAlgebra R G)
      ((equivariantCellularComplex R (univ : Set X) G hp).X (m + 1)))
    (b₀ : Module.Basis ι₀ (MonoidAlgebra R G)
      ((equivariantCellularComplex R (univ : Set X) G hp).X m))
    (v : ι₁ → MonoidAlgebra R G) :
    ((equivariantCellularComplex R (univ : Set X) G hp).d (m + 1) m).hom
        (∑ i, v i • b₁ i) = 0 ↔
      ∀ j, ∑ i, v i * b₀.repr
        (((equivariantCellularComplex R (univ : Set X) G hp).d (m + 1) m).hom (b₁ i)) j =
          0 := by
  rw [← b₀.repr.map_eq_zero_iff, Finsupp.ext_iff]
  refine forall_congr' fun j => ?_
  rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.zero_apply]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The differential of the equivariant cellular chain complex is the cellular differential,
under the identification of the modules over the group algebra with the modules of cellular
chains. -/
theorem cellularChainComplex_d_asModuleEquiv (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ)
    (y : (equivariantCellularComplex R (univ : Set X) G hp).X (n + 1)) :
    ((cellularChainComplexB R p (univ : Set X)).d (n + 1) n).hom
        ((deckRepresentation R (univ : Set X) G hp (n + 1)).asModuleEquiv y) =
      (deckRepresentation R (univ : Set X) G hp n).asModuleEquiv
        (((equivariantCellularComplex R (univ : Set X) G hp).d (n + 1) n).hom y) :=
  (congrArg (fun φ : cellularChainGroup R p (univ : Set X) (n + 1) ⟶
      cellularChainGroup R p (univ : Set X) n => φ.hom y)
    (cellularChainComplex_dB R p (univ : Set X) n)).trans
    (equivariantCellularComplex_d_hom_apply R (univ : Set X) G hp n y).symm

section Top

variable (hp : IsQuotientCoveringMap p G) (f : Topology.CWComplex.FundamentalFamily p) (m : ℕ)
  (htop : ∀ k, m + 2 ≤ k → IsEmpty (cell (univ : Set X) k))
  [Fintype (cell (univ : Set X) (m + 1))] {ι₀ : Type*}
  (b₁ : Module.Basis (cell (univ : Set X) (m + 1)) (MonoidAlgebra R G)
    ((equivariantCellularComplex R (univ : Set X) G fun g _ => hp.map_smul g).X (m + 1)))
  (b₀ : Module.Basis ι₀ (MonoidAlgebra R G)
    ((equivariantCellularComplex R (univ : Set X) G fun g _ => hp.map_smul g).X m))

include htop in
/-- **A vector killed by the top differential is determined by one coefficient.**  Let
`p : E → X` be a regular covering with group `G` of a CW complex without cells of dimension
greater than `m + 1`, and `P` the matrix over `R[G]` of the differential
`C_{m+1}(E; R) → C_m(E; R)`, its columns indexed by the cells of a fundamental family.  Suppose
that a class of `H_{m+1}(E; R)` vanishes as soon as its image in the local homology at the
centre of the cell `g₀ • f.lift (m + 1) i₀` does.  Then a vector `v` over `R[G]` with
`∑ i, v i * P j i = 0` for all `j`, such that the coefficient of `v i₀` at `g₀` is zero,
vanishes. -/
theorem eq_zero_of_coeff_eq_zero_of_detection
    (hb₁ : ∀ i, b₁ i = equivariantCellClass R (univ : Set X) G (fun g _ => hp.map_smul g)
      (m + 1) (f.lift (m + 1) i))
    (i₀ : cell (univ : Set X) (m + 1)) (g₀ : G)
    (hdet : ∀ ζ : (singularChainComplexB R (univ : Set E)).homology (m + 1),
      (relativeHomology.fromAbsolute R (univ : Set E)
        {g₀ • f.lift (m + 1) i₀ ⟨0, mem_closedBall_self zero_le_one⟩}ᶜ (subset_univ _)
        (m + 1)).hom ζ = 0 → ζ = 0)
    (v : cell (univ : Set X) (m + 1) → MonoidAlgebra R G)
    (hv : ∀ j, ∑ i, v i * b₀.repr
      (((equivariantCellularComplex R (univ : Set X) G fun g _ => hp.map_smul g).d
        (m + 1) m).hom (b₁ i)) j = 0)
    (h0 : (v i₀).coeff g₀ = 0) : v = 0 := by
  obtain ⟨c, hc⟩ := exists_basis_cellularChainComplex R hp f (m + 1)
  have hz := (d_sum_smul_eq_zero_iff R (fun g _ => hp.map_smul g) m b₁ b₀ v).2 hv
  have hz' : ((cellularChainComplexB R p (univ : Set X)).d (m + 1) m).hom
      ((deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g) (m + 1)).asModuleEquiv
        (∑ i, v i • b₁ i)) = 0 :=
    (cellularChainComplex_d_asModuleEquiv R (fun g _ => hp.map_smul g) m _).trans
      ((congrArg _ hz).trans (map_zero _))
  have hsum : (∑ i, v i • b₁ i) = ∑ i, v i • (deckRepresentation R (univ : Set X) G
      (fun g _ => hp.map_smul g) (m + 1)).asModuleEquiv.symm
        (cellClass R p (univ : Set X) (m + 1) (f.lift (m + 1) i)) :=
    Finset.sum_congr rfl fun i _ => congrArg (fun y => v i • y) (hb₁ i)
  have h0' : c.repr ((deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g)
      (m + 1)).asModuleEquiv (∑ i, v i • b₁ i)) (i₀, g₀) = 0 :=
    (congrArg (fun y => c.repr ((deckRepresentation R (univ : Set X) G
      (fun g _ => hp.map_smul g) (m + 1)).asModuleEquiv y) (i₀, g₀)) hsum).trans
      ((Representation.repr_asModuleEquiv_sum_smul
        (deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g) (m + 1)) c
        (fun i => cellClass R p (univ : Set X) (m + 1) (f.lift (m + 1) i))
        (fun i g => (hc i g).trans (deckRepresentation_cellClass R (univ : Set X) G
          (fun g _ => hp.map_smul g) (m + 1) g (f.lift (m + 1) i)).symm) v i₀ g₀).trans h0)
  have hzero : (∑ i, v i • b₁ i) = 0 :=
    eq_zero_of_repr_eq_zero_of_detection R hp f m htop c hc i₀ g₀ hdet _ hz' h0'
  funext i
  have h1 := congrFun (b₁.repr_sum_self v) i
  rw [hzero, map_zero, Finsupp.zero_apply] at h1
  exact h1.symm

include htop f in
/-- **No vector is killed by the top differential when the top homology vanishes.**  Let
`p : E → X` be a regular covering with group `G` of a CW complex without cells of dimension
greater than `m + 1`, and `P` the matrix over `R[G]` of the differential
`C_{m+1}(E; R) → C_m(E; R)`.  If `H_{m+1}(E; R) = 0`, a vector `v` over `R[G]` with
`∑ i, v i * P j i = 0` for all `j` vanishes. -/
theorem eq_zero_of_sum_mul_eq_zero_of_subsingleton
    (hsub : Subsingleton ((singularChainComplexB R (univ : Set E)).homology (m + 1)))
    (v : cell (univ : Set X) (m + 1) → MonoidAlgebra R G)
    (hv : ∀ j, ∑ i, v i * b₀.repr
      (((equivariantCellularComplex R (univ : Set X) G fun g _ => hp.map_smul g).d
        (m + 1) m).hom (b₁ i)) j = 0) : v = 0 := by
  have hz := (d_sum_smul_eq_zero_iff R (fun g _ => hp.map_smul g) m b₁ b₀ v).2 hv
  have hz' : ((cellularChainComplexB R p (univ : Set X)).d (m + 1) m).hom
      ((deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g) (m + 1)).asModuleEquiv
        (∑ i, v i • b₁ i)) = 0 :=
    (cellularChainComplex_d_asModuleEquiv R (fun g _ => hp.map_smul g) m _).trans
      ((congrArg _ hz).trans (map_zero _))
  have hzero : (∑ i, v i • b₁ i) = 0 :=
    eq_zero_of_subsingleton_homology R hp f m htop hsub _ hz'
  funext i
  have h1 := congrFun (b₁.repr_sum_self v) i
  rw [hzero, map_zero, Finsupp.zero_apply] at h1
  exact h1.symm

end Top

end Topology.RelCWComplex
