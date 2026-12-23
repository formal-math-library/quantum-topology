/-
Induction along an added black strand on Grothendieck groups, in both parts of the library.
-/
import Canon.Bridge.Proofs.Stendhal.AddStrand
import Canon.Bridge.Proofs.Stendhal.K0
import Canon.KLR.TensorProductAction
import Canon.Lemmas.KTheory.Induction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Induction

/-!
# Induction along an added black strand on Grothendieck groups, in both parts of the library

The functor `F_j` of induction along the homomorphism that adds a black strand with label `j`
carries finitely generated projective modules to finitely generated projective modules, and on
classes it is the induction of the other part of the library. A map that sends the classes of triples to
standard vectors carries it therefore to the action of `F_j`.

## Main statements

* `KLR.TensorProductAlgebra.isFGProjective_induction_obj`: projectives go to projectives.
* `KLR.TensorProductAlgebra.k0OtherEquiv_induction`: the classes correspond.
* `KLR.TensorProductAlgebra.map_k0OtherEquiv_induction`: the classes are acted on by `F_j`.
-/

noncomputable section

universe u v

open scoped DirectSum

namespace KLR.TensorProductAlgebra

variable {I : Type u} {k : Type v} {l : ℕ}

section Flip

variable [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
  {ν : Multiset I}

/-- The reflection of diagrams fixes the unit. -/
theorem flip_one' : flip Q lam (1 : TensorProductAlgebra Q lam ν) = 1 := by
  rw [← sum_idem Q lam, map_sum]
  exact Finset.sum_congr rfl fun s _ => flip_idem Q lam s

/-- Reflecting diagrams commutes with adding a strand on the right. -/
theorem addStrand_flip (j : I) (z : TensorProductAlgebra Q lam ν) :
    addStrand Q lam ν j (flip Q lam z) = flip Q lam (addStrand Q lam ν j z) := by
  obtain ⟨y, rfl⟩ := mk_surjective Q lam z
  obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q lam y
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      map_smul, map_smul, flip_one', addStrand_one, map_sum]
    exact congrArg (r • ·) (Finset.sum_congr rfl fun s _ => (flip_idem Q lam _).symm)
  | grade1 x =>
    rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show addStrand Q lam ν j (flip Q lam (idem Q lam s)) =
        flip Q lam (addStrand Q lam ν j (idem Q lam s))
      rw [flip_idem, addStrand_idem, flip_idem]
    · show addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.dot Q lam a s))) =
        flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.dot Q lam a s)))
      rw [flip_mk, StendhalAlgebra.flip_dot, addStrand_mk_dot, flip_mk,
        StendhalAlgebra.flip_dot]
    · show addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.cross Q lam a s h))) =
        flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.cross Q lam a s h)))
      rw [flip_mk, StendhalAlgebra.flip_cross, addStrand_mk_cross, addStrand_mk_cross, flip_mk,
        StendhalAlgebra.flip_cross]
      exact congrArg _ (StendhalAlgebra.cross_cast Q lam
        ((StrandEmbedding.addRight j).triple_swap s a) _)
    · show addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.up Q lam h))) =
        flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.up Q lam h)))
      rw [flip_mk, StendhalAlgebra.flip_up, addStrand_mk_down, addStrand_mk_up, flip_mk,
        StendhalAlgebra.flip_up]
    · show addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.down Q lam h))) =
        flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.down Q lam h)))
      rw [flip_mk, StendhalAlgebra.flip_down, addStrand_mk_up, addStrand_mk_down, flip_mk,
        StendhalAlgebra.flip_down]
  | mul p q hp hq => simp only [map_mul, flip_mul, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

end Flip

variable {C : QuantumGroup.CartanDatum I} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [hQ : Fact (IsParameterPolynomials C Q)] (lam : Fin l → I → ℕ)

/-- The functor `F_j` carries finitely generated projective modules to finitely generated
projective modules. -/
theorem isFGProjective_induction_obj (ν : Multiset I) (j : I)
    {M : GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)}
    (hM : GradedModuleCatB.isFGProjective _ M) :
    GradedModuleCatB.isFGProjective _
      ((induction C.pairing (fun i => (C.d i : ℤ)) Q lam ν j).obj M) :=
  GradedModuleCatB.isFGProjective_induce _ _ hM

variable [DecidableEq I]

/-- The class of an idempotent matrix over a block goes to that of an object of the other part of the library
with the transposed reflected matrix and the opposite shifts. -/
theorem k0OtherEquiv_ofIdem_of_eq {μ : I →₀ ℕ} {ν : Multiset I}
    (hν : Finsupp.toMultiset μ = ν) {ι : Type} [Fintype ι]
    (P : IdemModule.Datum (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν) ι)
    (X : Canon.GradedProjective (Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam μ))
    (σ : ι ≃ X.index) (hdeg : ∀ i, X.deg (σ i) = -P.shift i)
    (hidem : ∀ i i', X.idem (σ i) (σ i') = otherEquiv hQ.out lam hν (flip Q lam (P.matrix i' i))) :
    k0OtherEquiv Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          ν (KTheory.GradedK0.ofIdem P)) =
      Canon.TensorProductAlgebra.K0.of hQ.out.toOther lam X := by
  subst hν
  rw [k0OtherEquiv_ofIdem]
  unfold Canon.TensorProductAlgebra.K0.of
  refine congrArg _ (Canon.GradedProjective.K0.of_eq_of_iso
    (Canon.GradedProjective.isoOfEquiv σ hdeg ?_))
  ext a b
  obtain ⟨i, rfl⟩ := σ.surjective a
  obtain ⟨i', rfl⟩ := σ.surjective b
  rw [hidem]
  show _ = (P.toOther (antiOther Q lam μ) (antiOther_mul Q lam μ) (antiOther_mem_iff Q lam μ)).idem
    (σ.symm (σ i)) (σ.symm (σ i'))
  erw [σ.symm_apply_apply, σ.symm_apply_apply]
  rfl

/-- The functor `F_j` is induction along a black strand in the other part of the library, on classes. -/
theorem k0OtherEquiv_induction (ν : Multiset I) (j : I)
    (M : GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
    (hM : GradedModuleCatB.isFGProjective _ M)
    (hM' : GradedModuleCatB.isFGProjective _
      ((induction C.pairing (fun i => (C.d i : ℤ)) Q lam ν j).obj M)) :
    k0OtherEquiv Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          (ν + {j}) (KTheory.GradedK0.of _ hM')) =
      Canon.TensorProductAlgebra.inductionClass hQ.out.toOther lam j
        (k0OtherEquiv Q lam (DirectSum.of
          (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) ν
          (KTheory.GradedK0.of M hM))) := by
  classical
  obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
    ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
  let φ : TensorProductAlgebra Q lam (Finsupp.toMultiset μ) →ₙ+*
      TensorProductAlgebra Q lam (Finsupp.toMultiset μ + {j}) :=
    (addStrand Q lam (Finsupp.toMultiset μ) j : _ →ₙ+* _)
  have hφ : ∀ n, ∀ a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ) n,
      φ a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ + {j}) n :=
    fun _ _ ha => addStrand_mem_grading Q lam j _ _ ha
  obtain ⟨n, P, hP⟩ := KTheory.GradedK0.exists_of_eq_ofIdem
    (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ)) ⟨M, hM⟩
  have hP' : (KTheory.GradedK0.of M hM :
      KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ))) =
        KTheory.GradedK0.ofIdem P := hP
  have hF : (KTheory.GradedK0.of _ hM' :
      KTheory.GradedK0
        (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ + {j}))) =
      KTheory.GradedK0.ofIdem (P.map φ.toAddMonoidHom (map_mul φ) hφ) := by
    rw [← KTheory.GradedK0.mapHom_ofIdem φ.toAddMonoidHom (map_mul φ) hφ P, ← hP',
      ← KTheory.GradedK0.map_induceFGProjective φ hφ]
    exact (KTheory.SplitK0.map_of (GradedModuleCatB.induceFGProjective φ hφ) ⟨M, hM⟩).symm
  rw [hF, hP', k0OtherEquiv_ofIdem, Canon.TensorProductAlgebra.inductionClass_of]
  refine k0OtherEquiv_ofIdem_of_eq Q lam (StendhalTriple.toMultiset_add_single rfl j) _ _
    (Equiv.refl _) (fun _ => rfl) fun i i' => ?_
  show Canon.TensorProductAlgebra.addStrand μ hQ.out.toOther lam j
      (otherEquiv hQ.out lam rfl (flip Q lam (P.matrix i' i))) =
    otherEquiv hQ.out lam _ (flip Q lam (addStrand Q lam (Finsupp.toMultiset μ) j (P.matrix i' i)))
  rw [← addStrand_flip, otherEquiv_addStrand hQ.out rfl j]

/-- A linear map that sends the classes of triples to standard vectors carries the functor `F_j`
to the action of `F_j`. -/
theorem map_k0OtherEquiv_induction
    (η : Canon.TensorProductAlgebra.K0 hQ.out.toOther lam →ₗ[LaurentPolynomial ℤ]
      Canon.QuantumGroup.HighestWeightTensor C.toOther lam)
    (hη : ∀ (μ : I →₀ ℕ) (w : Canon.Stendhal.Triple μ l),
      η (Canon.TensorProductAlgebra.K0.of hQ.out.toOther lam
        (Canon.TensorProductAlgebra.projective hQ.out.toOther lam w)) =
        Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam w.val)
    (ν : Multiset I) (j : I)
    (M : GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
    (hM : GradedModuleCatB.isFGProjective _ M)
    (hM' : GradedModuleCatB.isFGProjective _
      ((induction C.pairing (fun i => (C.d i : ℤ)) Q lam ν j).obj M)) :
    η (k0OtherEquiv Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          (ν + {j}) (KTheory.GradedK0.of _ hM'))) =
      Canon.QuantumGroup.HighestWeightTensor.lowering C.toOther lam j
        (η (k0OtherEquiv Q lam (DirectSum.of
          (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) ν
          (KTheory.GradedK0.of M hM)))) := by
  rw [k0OtherEquiv_induction Q lam ν j M hM hM',
    Canon.TensorProductAlgebra.map_inductionClass hQ.out.toOther lam η hη]
  rfl

end KLR.TensorProductAlgebra

end
