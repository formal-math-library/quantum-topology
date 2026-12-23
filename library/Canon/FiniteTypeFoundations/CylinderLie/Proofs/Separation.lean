/-
The relations of Y_k-equivalence get strictly finer.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs
import Canon.Lemmas.FiniteTypeFoundations.Associator.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Grading
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Weight
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.StateSumValues

/-!
# `Y_k`-equivalence does not collapse

`Y_{k+1}`-equivalence implies `Y_k`-equivalence, and a connected diagram of internal degree `k`
that is not zero gives a cylinder of `C[k]` outside `C[k + 1]`, by the isomorphism of the graded
Lie algebra with the connected diagrams. The theta graph is such a diagram of degree two in every
genus, and the tripod one of degree one in genus at least two.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_mem_yTerm_notMem_yTerm_succ`: the criterion.
* `FiniteTypeFoundations.CylinderLie.exists_not_yEquivalent_of_three_le`: in every genus no
  `Y_k`-equivalence with `k ≥ 3` is total, and `Y₂`-equivalence has two classes of different
  cylinders joined.
* `FiniteTypeFoundations.CylinderLie.exists_not_yEquivalent_two`: `Y₂`-equivalence is not total
  in genus at least two.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open SymplecticJacobi StrandChord
open scoped TensorProduct

variable {g : ℕ}

/-- **A connected diagram of degree `k` that is not zero gives a cylinder in `C[k]` outside
`C[k + 1]`.** -/
theorem exists_mem_yTerm_notMem_yTerm_succ (k : ℕ+)
    {d : SymplecticJacobi.Space (RationalHomology g)}
    (hd : d ∈ Space.connectedPart (RationalHomology g) k) (hd0 : d ≠ 0) :
    ∃ x ∈ yTerm g k, x ∉ yTerm g ((k : ℕ) + 1) := by
  obtain ⟨Φ, hΦ, hgrp⟩ := exists_isAssociator_isGroupLike_rat
  obtain ⟨-, T, L, _, cl, ω, Z, hT, ⟨hadd, ⟨A, hA, hint⟩, -⟩, -, -, -, -, -, hk, e, he, -⟩ :=
    exists_rationalGr_equiv_connected_proved Φ hΦ hgrp g
  by_contra hcon
  push Not at hcon
  let F : ℚ ⊗[ℤ] L →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g) :=
    (Space.degreeProj (k : ℕ)).comp ((Submodule.subtype _).comp e.toLinearMap)
  have hF (n : ℕ+) (x : yTerm g n) : F (1 ⊗ₜ cl n x) = 0 := by
    change Space.degreeProj (k : ℕ) (e (1 ⊗ₜ cl n x) :
      SymplecticJacobi.Space (RationalHomology g)) = 0
    rw [he n x, Space.degreeProj_of_mem k (Space.connectedPart_le_degreePart n (hk n x x.2).2.1)]
    split_ifs with hnk
    · obtain rfl : n = k := PNat.coe_injective hnk
      have h := (T.rel ((n : ℕ) + 1)).mul
        ((hT.2 ⟨(n : ℕ) + 1, Nat.succ_pos _⟩ x 1).2 (hcon x x.2)) ((T.rel _).refl x)
      rw [one_mul] at h
      rw [← he n x, add_eq_left.1 ((hadd n x x x).2 ((hT.2 (n + 1) _ _).1 h)),
        TensorProduct.tmul_zero]
      exact congrArg Subtype.val (map_zero e)
    · rfl
  have hL (l : L) : F (1 ⊗ₜ l) = 0 := by
    obtain ⟨v, rfl⟩ := hint.2 l
    induction v using DirectSum.induction_on with
    | zero => rw [map_zero, TensorProduct.tmul_zero, map_zero]
    | of n b =>
      obtain ⟨x, hx⟩ := (hA n).le b.2
      rw [DirectSum.coeAddMonoidHom_of, ← hx]
      exact hF n x
    | add v w hv hw => rw [map_add, TensorProduct.tmul_add, map_add, hv, hw, add_zero]
  have key (u : ℚ ⊗[ℤ] L) : F u = 0 := by
    induction u with
    | zero => exact map_zero F
    | tmul q l =>
      rw [← mul_one q, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, hL, smul_zero]
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
  obtain ⟨u, hu⟩ := e.surjective ⟨d, Submodule.mem_iSup_of_mem (k : ℕ) hd⟩
  have : Space.degreeProj (k : ℕ) (e u : SymplecticJacobi.Space (RationalHomology g)) = 0 := key u
  rw [hu, Space.degreeProj_of_mem k (Space.connectedPart_le_degreePart _ hd), if_pos rfl] at this
  exact hd0 this

/-- The theta graph, without legs, is a connected diagram of degree two that is not zero. -/
theorem theta_mem_connectedPart_ne_zero (H : Type) [AddCommGroup H] [Module ℚ H] :
    Space.ofFin theta (Fin.elim0 : Fin 0 → H) ∈ Space.connectedPart H 2 ∧
      Space.ofFin theta (Fin.elim0 : Fin 0 → H) ≠ 0 := by
  have hc : theta.Connected := by
    refine ⟨⟨Sum.inl 0⟩, ?_⟩
    have h : ∀ a, theta.Linked a (Sum.inl 0) := by
      rintro (v | l)
      · fin_cases v
        · exact Jacobi.Diagram.Linked.of_eq rfl
        · exact theta.linked_pair (Sum.inl (1, 0))
      · exact l.elim0
    exact fun a b => (h a).trans (h b).symm
  refine ⟨Submodule.subset_span ⟨0, theta, _, hc, rfl⟩, fun h => ?_⟩
  have h6 : so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (Space.ofFin theta Fin.elim0) = 6 := by
    rw [so3Weight_ofFin _ _ theta_legsOnVertices, Fintype.sum_unique,
      Jacobi.Diagram.stateSum_eq_sum_comp (K := Fin 3) _ _ _
        (Sum.elim (fun p => p.2) Fin.elim0) (fun k => ⟨Sum.inl (0, k), rfl⟩) (by decide)]
    simp only [colourProduct, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Jacobi.Diagram.vertexProd, Jacobi.epsilon, Fin.prod_univ_two, IsEmpty.forall_iff, if_true,
      Function.comp_apply, Sum.elim_inl]
    rw [show (6 : ℚ) = ((∑ x : Fin 3 → Fin 3, Jacobi.epsilonInt (x 0) (x 1) (x 2) *
        Jacobi.epsilonInt (x 0) (x 1) (x 2) : ℤ) : ℚ) by
      rw [show (∑ x : Fin 3 → Fin 3, Jacobi.epsilonInt (x 0) (x 1) (x 2) *
        Jacobi.epsilonInt (x 0) (x 1) (x 2)) = 6 by decide]
      norm_num]
    push_cast
    rfl
  rw [h, map_zero] at h6
  norm_num at h6

/-- **In every genus `C[2]` has an element outside `C[3]`.** -/
theorem exists_mem_yTerm_two_notMem_three (g : ℕ) :
    ∃ x ∈ yTerm g 2, x ∉ yTerm g 3 :=
  exists_mem_yTerm_notMem_yTerm_succ 2 (theta_mem_connectedPart_ne_zero _).1
    (theta_mem_connectedPart_ne_zero _).2

/-- **In every genus no `Y_k`-equivalence with `k ≥ 3` is total**, though some of the pairs it
separates are `Y₂`-equivalent, so that `Y₂`-equivalence joins different cylinders. -/
theorem exists_not_yEquivalent_of_three_le (g : ℕ) :
    ∃ x : Cylinder g, x ≠ 1 ∧ YEquivalent 2 x 1 ∧ ∀ k, 3 ≤ k → ¬ YEquivalent k x 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_mem_yTerm_two_notMem_three g
  exact ⟨x, fun h => hx' (h ▸ Relation.EqvGen.refl _), hx,
    fun k hk h => hx' (yEquivalent_of_le yEquivalent_of_succ (by norm_num) hk h)⟩

/-- The meridians and parallels of two handles colour a tripod that is not zero. -/
theorem tripod_mem_connectedPart_ne_zero
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ} (hω : IsIntersectionForm ω)
    {i j : Fin g} (hij : i ≠ j) :
    Space.ofFin tripod ![rationalMeridian i, rationalParallel i, rationalMeridian j] ∈
        Space.connectedPart (RationalHomology g) 1 ∧
      Space.ofFin tripod ![rationalMeridian i, rationalParallel i, rationalMeridian j] ≠ 0 := by
  classical
  have hc : tripod.Connected := by
    refine ⟨⟨Sum.inl 0⟩, ?_⟩
    have h : ∀ a, tripod.Linked a (Sum.inl 0) := by
      rintro (v | l)
      · exact Jacobi.Diagram.Linked.of_eq (by rw [Subsingleton.elim v 0])
      · exact tripod.linked_pair (Sum.inr l)
    exact fun a b => (h a).trans (h b).symm
  let c : Fin 3 → RationalHomology g :=
    ![rationalMeridian i, rationalParallel i, rationalMeridian j]
  let φ : Fin 3 → RationalHomology g →ₗ[ℚ] ℚ :=
    ![ω.flip (rationalParallel i), ω (rationalMeridian i), ω.flip (rationalParallel j)]
  have hφ : ∀ a b, φ a (c b) = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [φ, c, LinearMap.flip_apply, (hω.2 _ _).1, (hω.2 _ _).2.1, (hω.2 _ _).2.2, hij,
        hij.symm]
  refine ⟨Submodule.subset_span ⟨3, tripod, c, hc, rfl⟩, fun h => ?_⟩
  have h1 : so3Weight φ (Space.ofFin tripod c) = 1 := by
    rw [so3Weight_ofFin _ _ tripod_legsOnVertices,
      Finset.sum_eq_single (id : Fin 3 → Fin 3)]
    · rw [Jacobi.Diagram.stateSum_eq_sum_comp (K := Fin 3) _ _ _
        (Sum.elim (fun p => p.2) id) (fun k => ⟨Sum.inr k, rfl⟩) (by decide),
        Finset.sum_eq_single (id : Fin 3 → Fin 3)]
      · simp [colourProduct, hφ, Jacobi.Diagram.vertexProd, Jacobi.epsilon,
          Jacobi.epsilonInt_zero_one_two]
      · intro k _ hk
        exact if_neg fun e => hk (funext e)
      · simp
    · intro a _ ha
      obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
      rw [colourProduct, Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hφ]; exact if_neg hl),
        zero_mul]
    · simp
  rw [show Space.ofFin tripod c = 0 from h, map_zero] at h1
  exact zero_ne_one h1

/-- **In genus at least two `Y₂`-equivalence is not total.** -/
theorem exists_not_yEquivalent_two (hg : 2 ≤ g) :
    ∃ x : Cylinder g, YEquivalent 1 x 1 ∧ ∀ k, 2 ≤ k → ¬ YEquivalent k x 1 := by
  obtain ⟨Φ, hΦ, hgrp⟩ := exists_isAssociator_isGroupLike_rat
  obtain ⟨-, -, -, -, -, ω, -, -, -, hω, -⟩ :=
    exists_rationalGr_equiv_connected_proved Φ hΦ hgrp g
  have hd := tripod_mem_connectedPart_ne_zero hω
    (i := ⟨0, by omega⟩) (j := ⟨1, hg⟩) (by simp [Fin.ext_iff])
  obtain ⟨x, hx, hx'⟩ := exists_mem_yTerm_notMem_yTerm_succ 1 hd.1 hd.2
  exact ⟨x, hx, fun k hk h => hx' (yEquivalent_of_le yEquivalent_of_succ (by norm_num) hk h)⟩

end FiniteTypeFoundations.CylinderLie

end
