/-
Tests of the transformed Hamiltonian of the honeycomb model.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.TransformedHamiltonian
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Sanity

/-!
# Tests for the transformed honeycomb Hamiltonian

The coefficients are antisymmetric, the bond operators in them are Hermitian involutions, the
operator is the spin Hamiltonian with the Pauli representatives substituted, on the periodic
lattice it is the substitution into `HoneycombLattice.hamiltonianPoly`, and on two spins with one
`z`-link it has the eigenvalues `-J_z`, `J_z` of an Ising bond.
-/

noncomputable section

namespace HoneycombLattice

open Complex

section General

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
  (S : MajoranaSpinRep V κ)

/-- The bond operator `i b^α_j b^α_k` of two different vertices is Hermitian and squares to `1`.
-/
theorem bond_hermitian_sq {j k : V} (h : j ≠ k) (α : Fin 3) :
    star (I • (S.b j α * S.b k α)) = I • (S.b j α * S.b k α) ∧
      I • (S.b j α * S.b k α) * (I • (S.b j α * S.b k α)) = 1 := by
  have ha : S.b k α * S.b j α = -(S.b j α * S.b k α) :=
    S.modes.majorana_anticomm (by fin_cases α <;> simp [h.symm])
  have hS := MajoranaSanity.fermionicModes_majorana_isMajoranaFamily S.modes
  have hj : S.b j α * S.b j α = 1 := hS.mul_self _
  have hk : S.b k α * S.b k α = 1 := hS.mul_self _
  constructor
  · rw [star_smul, star_mul]
    rw [show star (S.b j α) = S.b j α from hS.star_eq _,
      show star (S.b k α) = S.b k α from hS.star_eq _, ha]
    simp
  · have e : S.b j α * S.b k α * (S.b j α * S.b k α) = -1 := by
      calc _ = S.b j α * (S.b k α * S.b j α) * S.b k α := by simp only [mul_assoc]
        _ = -(S.b j α * S.b j α * (S.b k α * S.b k α)) := by rw [ha]; noncomm_ring
        _ = -1 := by rw [hj, hk, one_mul]
    rw [smul_mul_smul_comm, e, I_mul_I, neg_one_smul, neg_neg]

/-- The coefficients are antisymmetric, `Â_kj = -Â_jk`, so that `û_kj = -û_jk`. -/
theorem couplingMatrix_swap (G : SimpleGraph V) [DecidableRel G.Adj]
    (linkType : G.edgeSet → Fin 3) (J : Fin 3 → ℝ) (j k : V) :
    couplingMatrix S G linkType J k j = -couplingMatrix S G linkType J j k := by
  by_cases h : G.Adj j k
  · have e : (⟨s(k, j), G.mem_edgeSet.2 h.symm⟩ : G.edgeSet) =
        ⟨s(j, k), G.mem_edgeSet.2 h⟩ := Subtype.ext Sym2.eq_swap
    have hb : ∀ α, S.b k α * S.b j α = -(S.b j α * S.b k α) := fun α =>
      S.modes.majorana_anticomm (by fin_cases α <;> simp [h.ne'])
    simp [couplingMatrix, h, h.symm, e, hb]
  · simp [couplingMatrix, h, mt G.adj_symm h]

/-- Vertices without a link have coefficient zero, the same vertex twice in particular. -/
theorem couplingMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (linkType : G.edgeSet → Fin 3) (J : Fin 3 → ℝ) (j : V) :
    couplingMatrix S G linkType J j j = 0 := by
  simp [couplingMatrix]

/-- The operator is the spin Hamiltonian `-∑ J_α σ^α_j σ^α_k` over the links, here half the sum
over ordered pairs, with `σ̃` put for `σ`. -/
theorem extendedHamiltonian_eq_pauli (G : SimpleGraph V) [DecidableRel G.Adj]
    (linkType : G.edgeSet → Fin 3) (J : Fin 3 → ℝ) :
    extendedHamiltonian S G linkType J =
      -((1 / 2 : ℂ) • ∑ j, ∑ k, if h : G.Adj j k then
        let α := linkType ⟨s(j, k), G.mem_edgeSet.2 h⟩
        (J α : ℂ) • (S.pauli j α * S.pauli k α) else 0) := by
  rw [extendedHamiltonian, ← neg_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : G.Adj j k
  · simp only [couplingMatrix, Matrix.of_apply, dif_pos h, smul_mul_assoc, smul_smul,
      S.hopping_eq_pauli_mul_pauli h.ne]
    congr 1
    linear_combination ((J (linkType ⟨s(j, k), G.mem_edgeSet.2 h⟩) : ℂ) / 2) * I_mul_I
  · simp [couplingMatrix, h]

/-- A graph without links has `H̃ = 0`. -/
theorem transformedHamiltonian_bot (linkType : (⊥ : SimpleGraph V).edgeSet → Fin 3)
    (J : Fin 3 → ℝ) : transformedHamiltonian S ⊥ linkType J = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp [transformedHamiltonian, extendedHamiltonian, couplingMatrix]

end General

section Periodic

variable {L M : ℕ}

/-- The kind of the link from an even vertex to the odd vertex displaced by `d`. -/
def kindOfShift (d : ZMod L × ZMod M) : Option (Fin 3) :=
  if d = linkShift 0 then some 0 else if d = linkShift 1 then some 1
    else if d = linkShift 2 then some 2 else none

/-- A displacement of kind `α` is the shift of that kind. -/
theorem eq_linkShift_of_kindOfShift {d : ZMod L × ZMod M} {α : Fin 3}
    (h : kindOfShift d = some α) : d = linkShift α := by
  unfold kindOfShift at h
  split_ifs at h with h0 h1 h2 <;> obtain rfl := Option.some.inj h <;> assumption

/-- The kind of the link between two vertices of the periodic lattice, if there is one. -/
def periodicKind (j k : Vertex L M) : Option (Fin 3) :=
  if j.2 = 0 ∧ k.2 = 1 then kindOfShift (k.1 - j.1)
  else if j.2 = 1 ∧ k.2 = 0 then kindOfShift (j.1 - k.1) else none

/-- The kind does not depend on the order of the ends. -/
theorem periodicKind_symm (j k : Vertex L M) : periodicKind j k = periodicKind k j := by
  obtain ⟨p, s⟩ := j
  obtain ⟨q, t⟩ := k
  fin_cases s <;> fin_cases t <;> simp [periodicKind]

/-- The graph of the links of the periodic lattice. -/
def periodicGraph : SimpleGraph (Vertex L M) where
  Adj j k := (periodicKind j k).isSome
  symm := ⟨fun j k h => by rwa [periodicKind_symm] at h⟩
  loopless := ⟨fun ⟨p, s⟩ h => by fin_cases s <;> simp [periodicKind] at h⟩

instance : DecidableRel (periodicGraph (L := L) (M := M)).Adj :=
  fun j k => inferInstanceAs (Decidable ((periodicKind j k).isSome = true))

/-- The kinds of the links of the periodic lattice. -/
def periodicType (e : (periodicGraph (L := L) (M := M)).edgeSet) : Fin 3 :=
  (Sym2.lift ⟨periodicKind, periodicKind_symm⟩ (e : Sym2 (Vertex L M))).getD 0

/-- A term of a sum over ordered pairs, written with the kinds. -/
theorem dite_periodicGraph {A : Type*} [Zero A] (j k : Vertex L M) (F : Fin 3 → A) :
    (if h : periodicGraph.Adj j k then
        F (periodicType ⟨s(j, k), periodicGraph.mem_edgeSet.2 h⟩) else 0) =
      (periodicKind j k).elim 0 F := by
  rcases h : periodicKind j k with _ | α
  · rw [dif_neg (by simp [periodicGraph, h]), Option.elim_none]
  · rw [dif_pos (by simp [periodicGraph, h]), Option.elim_some]
    simp [periodicType, h]

/-- For `2 ≤ L, M` the three kinds have different displacements. -/
theorem linkShift_injective_of_two_le (hL : 2 ≤ L) (hM : 2 ≤ M) :
    Function.Injective (linkShift : Fin 3 → ZMod L × ZMod M) := by
  have : Fact (1 < L) := ⟨hL⟩
  have : Fact (1 < M) := ⟨hM⟩
  intro α β h
  fin_cases α <;> fin_cases β <;> simp [linkShift, Prod.ext_iff] at h ⊢

variable [NeZero L] [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (S : MajoranaSpinRep (Vertex L M) κ)

/-- On the periodic lattice the coefficient of a link is `2 J_α` times its bond operator
`HoneycombLattice.linkVariable`. -/
theorem couplingMatrix_periodic (hL : 2 ≤ L) (hM : 2 ≤ M) (J : Fin 3 → ℝ) (e : Link L M) :
    couplingMatrix S periodicGraph periodicType J (evenEnd e) (oddEnd e) =
      (2 * (J e.2 : ℂ)) • linkVariable S e := by
  have h : kindOfShift (linkShift e.2 : ZMod L × ZMod M) = some e.2 := by
    have inj := linkShift_injective_of_two_le hL hM
    obtain ⟨r, α⟩ := e
    fin_cases α <;> simp [kindOfShift, inj.eq_iff]
  have h' : periodicKind (evenEnd e) (oddEnd e) = some e.2 := by
    simp [periodicKind, evenEnd, oddEnd, h]
  rw [couplingMatrix, Matrix.of_apply]
  exact (dite_periodicGraph _ _ fun α =>
    (2 * (J α : ℂ)) • (I • (S.b (evenEnd e) α * S.b (oddEnd e) α))).trans (by rw [h']; rfl)

/-- On the periodic lattice `(i/4) ∑ Â_jk c_j c_k` is `H{σ̃}`, the substitution of the Pauli
representatives into the honeycomb Hamiltonian, each link being met once in both orders. -/
theorem extendedHamiltonian_periodic (hL : 2 ≤ L) (hM : 2 ≤ M) (J : Fin 3 → ℝ) :
    extendedHamiltonian S periodicGraph periodicType J = S.substitute (hamiltonianPoly J) := by
  have inj := linkShift_injective_of_two_le hL hM
  have hkind : ∀ α, kindOfShift (linkShift α : ZMod L × ZMod M) = some α := fun α => by
    fin_cases α <;> simp [kindOfShift, inj.eq_iff]
  have hsum : ∀ G : ZMod L × ZMod M → Fin 3 → Matrix κ κ ℂ,
      ∑ d, (kindOfShift d).elim 0 (G d) = ∑ α, G (linkShift α) α := by
    intro G
    have key : ∀ d, (kindOfShift d).elim 0 (G d) =
        ∑ α, if d = linkShift α then G d α else 0 := by
      intro d
      rcases h : kindOfShift d with _ | β
      · refine (Finset.sum_eq_zero fun α _ => if_neg fun e => ?_).symm
        rw [e, hkind] at h
        exact Option.some_ne_none α h
      · have e := eq_linkShift_of_kindOfShift h
        rw [Option.elim_some, Finset.sum_eq_single β]
        · rw [if_pos e]
        · exact fun α _ hα => if_neg fun e' => hα (inj (e'.symm.trans e))
        · simp
    simp only [key]
    rw [Finset.sum_comm]
    simp
  set P : Matrix κ κ ℂ := ∑ r : ZMod L × ZMod M, ∑ α : Fin 3,
    (J α : ℂ) • (S.pauli (r, 0) α * S.pauli (r + linkShift α, 1) α) with hP
  have hR : S.substitute (hamiltonianPoly J) = -P := by
    rw [hamiltonianPoly, map_neg, map_sum, hP, Fintype.sum_prod_type]
    simp only [bondPoly, evenEnd, oddEnd, MajoranaSpinRep.substitute, map_smul, map_mul,
      FreeAlgebra.lift_ι_apply]
  have h01 : ∑ r, ∑ q, (periodicKind (r, 0) (q, 1)).elim 0
      (fun α => (J α : ℂ) • (S.pauli (r, 0) α * S.pauli (q, 1) α)) = P := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft r)]
    simp only [periodicKind, Equiv.coe_addLeft, and_self, if_true, add_sub_cancel_left]
    exact hsum fun d α => (J α : ℂ) • (S.pauli (r, 0) α * S.pauli (r + d, 1) α)
  have h10 : ∑ r, ∑ q, (periodicKind (r, 1) (q, 0)).elim 0
      (fun α => (J α : ℂ) • (S.pauli (r, 1) α * S.pauli (q, 0) α)) = P := by
    rw [Finset.sum_comm, ← h01]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
    rw [periodicKind_symm (q, 1) (r, 0)]
    rcases h : periodicKind (r, 0) (q, 1) with _ | α
    · simp
    · rw [Option.elim_some, Option.elim_some, S.pauli_mul_pauli_comm (by simp) α]
  have hv : ∀ f : Vertex L M → Matrix κ κ ℂ, ∑ x, f x = (∑ r, f (r, 0)) + ∑ r, f (r, 1) :=
    fun f => by rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
  rw [extendedHamiltonian_eq_pauli, hR,
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      dite_periodicGraph j k fun α => (J α : ℂ) • (S.pauli j α * S.pauli k α)]
  simp only [hv, Finset.sum_add_distrib]
  rw [h01, h10]
  simp [periodicKind]
  module

/-- On the periodic lattice `H̃` acts on the physical subspace as `H{σ̃}`. -/
theorem transformedHamiltonian_periodic (hL : 2 ≤ L) (hM : 2 ≤ M) (J : Fin 3 → ℝ)
    (v : S.physicalSubspace) :
    (transformedHamiltonian S periodicGraph periodicType J v : κ → ℂ) =
      Matrix.toLin' (S.substitute (hamiltonianPoly J)) (v : κ → ℂ) := by
  rw [transformedHamiltonian, LinearMap.coe_restrict_apply, extendedHamiltonian_periodic S hL hM]

end Periodic

section TwoSpins

open MajoranaSanity

/-- The basis vectors with both indices among `1, 2` are physical for two spins. -/
theorem single_mem_physicalSubspace {i : Fin 4 × Fin 4} (h : IsPhysIdx i) :
    Pi.single i (1 : ℂ) ∈ twoSpinRep.physicalSubspace := by
  rw [twoSpinRep_mem_physicalSubspace, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [physDiag, h]
  · simp [hj]

/-- With one link of kind `α` between two spins `H̃` is `-J_α σ̃^α_0 σ̃^α_1`, in every
representation. -/
theorem transformedHamiltonian_oneLink {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : MajoranaSpinRep (Fin 2) κ) (α : Fin 3) (J : Fin 3 → ℝ) (v : S.physicalSubspace) :
    (transformedHamiltonian S (⊤ : SimpleGraph (Fin 2)) (fun _ => α) J v : κ → ℂ) =
      -(J α : ℂ) • Matrix.toLin' (S.pauli 0 α * S.pauli 1 α) (v : κ → ℂ) := by
  rw [transformedHamiltonian, LinearMap.coe_restrict_apply, extendedHamiltonian_eq_pauli]
  simp only [Fin.sum_univ_two, SimpleGraph.top_adj, ne_eq, Fin.reduceEq, not_true, not_false_iff,
    dite_true, dite_false, zero_add, add_zero,
    ← S.pauli_mul_pauli_comm (show (0 : Fin 2) ≠ 1 by decide), map_neg, map_smul,
    map_add, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.add_apply]
  module

/-- On two spins with one `z`-link there is a physical state on which `σ̃^z_0 σ̃^z_1 = 1`; its
energy is `-J_z = -1`, whatever the couplings of the absent kinds of link. -/
theorem transformedHamiltonian_zLink_aligned :
    ∃ (S : MajoranaSpinRep (Fin 2) (Fin 4 × Fin 4)) (v : S.physicalSubspace), v ≠ 0 ∧
        Matrix.toLin' (S.pauli 0 2 * S.pauli 1 2) (v : Fin 4 × Fin 4 → ℂ) = v ∧
        transformedHamiltonian S (⊤ : SimpleGraph (Fin 2)) (fun _ => 2) ![5, 7, 1] v = -v := by
  have hm := single_mem_physicalSubspace (i := (1, 1)) (by decide)
  have hfix : Matrix.toLin' (twoSpinRep.pauli 0 2 * twoSpinRep.pauli 1 2)
      (Pi.single (1, 1) 1) = Pi.single (1, 1) 1 := by
    have h0 : twoSpinRep.pauli 0 2 = MajoranaTwoSpins.pauliOp 0 2 := rfl
    have h1 : twoSpinRep.pauli 1 2 = MajoranaTwoSpins.pauliOp 1 2 := rfl
    rw [h0, h1, MajoranaTwoSpins.pauliOp_zero, MajoranaTwoSpins.pauliOp_one,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.col, MajoranaTwoSpins.B1, MajoranaTwoSpins.BZCC]
  refine ⟨twoSpinRep, ⟨_, hm⟩, fun e => ?_, hfix, Subtype.ext ?_⟩
  · simpa using congrFun (congrArg Subtype.val e) (1, 1)
  · rw [transformedHamiltonian_oneLink _ 2, hfix]
    simp

/-- On two spins with one `x`-link there is a physical state on which `σ̃^x_0 σ̃^x_1 = 1`; its
energy is `-J_x`. -/
theorem transformedHamiltonian_xLink_aligned :
    ∃ (S : MajoranaSpinRep (Fin 2) (Fin 4 × Fin 4)) (v : S.physicalSubspace), v ≠ 0 ∧
        Matrix.toLin' (S.pauli 0 0 * S.pauli 1 0) (v : Fin 4 × Fin 4 → ℂ) = v ∧
        transformedHamiltonian S (⊤ : SimpleGraph (Fin 2)) (fun _ => 0) ![5, 7, 1] v = (-5 : ℂ) • v := by
  have hm := add_mem (single_mem_physicalSubspace (i := (1, 1)) (by decide))
    (single_mem_physicalSubspace (i := (2, 2)) (by decide))
  have hfix : Matrix.toLin' (twoSpinRep.pauli 0 0 * twoSpinRep.pauli 1 0)
      (Pi.single (1, 1) 1 + Pi.single (2, 2) 1) = Pi.single (1, 1) 1 + Pi.single (2, 2) 1 := by
    have h0 : twoSpinRep.pauli 0 0 = MajoranaTwoSpins.pauliOp 0 0 := rfl
    have h1 : twoSpinRep.pauli 1 0 = MajoranaTwoSpins.pauliOp 1 0 := rfl
    rw [h0, h1, MajoranaTwoSpins.pauliOp_zero, MajoranaTwoSpins.pauliOp_one,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, map_add, Matrix.toLin'_apply,
      Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.col, MajoranaTwoSpins.B1, MajoranaTwoSpins.BX, MajoranaTwoSpins.CC]
  refine ⟨twoSpinRep, ⟨_, hm⟩, fun e => ?_, hfix, Subtype.ext ?_⟩
  · simpa using congrFun (congrArg Subtype.val e) (1, 1)
  · rw [transformedHamiltonian_oneLink _ 0, hfix]
    simp

/-- The anti-aligned state `|1⟩ ⊗ |2⟩` has energy `J_z`, so `H̃` is no multiple of the identity. -/
theorem transformedHamiltonian_zLink_antialigned (J : Fin 3 → ℝ) :
    (transformedHamiltonian twoSpinRep (⊤ : SimpleGraph (Fin 2)) (fun _ => 2) J
        ⟨Pi.single (1, 2) 1, single_mem_physicalSubspace (by decide)⟩ : Fin 4 × Fin 4 → ℂ) (1, 2) =
      (J 2 : ℂ) := by
  have h0 : twoSpinRep.pauli 0 2 = MajoranaTwoSpins.pauliOp 0 2 := rfl
  have h1 : twoSpinRep.pauli 1 2 = MajoranaTwoSpins.pauliOp 1 2 := rfl
  rw [transformedHamiltonian_oneLink, h0, h1, MajoranaTwoSpins.pauliOp_zero,
    MajoranaTwoSpins.pauliOp_one, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
    Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp [Matrix.col, MajoranaTwoSpins.B1, MajoranaTwoSpins.BZCC]

end TwoSpins

end HoneycombLattice

end
