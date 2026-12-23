/-
Adding a black strand at the right, in both parts of the library.
-/
import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.Lemmas.KLR.StrandAddition
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand

/-!
# Adding a black strand at the right, in both parts of the library

The homomorphism that adds a black strand with label `j` at the far right of a diagram is the same
map in the two parts of the library, through the isomorphisms of the tensor product algebras: on words it
puts the letter `j` at the end.

## Main statements

* `KLR.StendhalTriple.word_addStrand`: the word of `s.addStrand j`.
* `KLR.TensorProductAlgebra.otherEquiv_addStrand`: the two homomorphisms correspond.
-/

noncomputable section

universe u v w

namespace KLR

open KLRAlgebra (Seq lo hi posLeft posRight crossLeft)
open StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalTriple

/-- An old black strand keeps its position when a strand is added on the right. -/
theorem blackPos_addStrand (j : I) (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    blackPos (s.addStrand j).kappa (posLeft ν {j} a) = blackPos s.kappa a :=
  rfl

/-- A red strand keeps its position when a strand is added on the right. -/
theorem redPos_addStrand (j : I) (s : StendhalTriple lam ν) (m : Fin l) :
    redPos (s.addStrand j).kappa m = redPos s.kappa m :=
  rfl

/-- The added strand is the last one. -/
theorem blackPos_addStrand_last (j : I) (s : StendhalTriple lam ν)
    (a : Fin (Multiset.card (ν + {j}))) (ha : (a : ℕ) = Multiset.card ν) :
    blackPos (s.addStrand j).kappa a = Multiset.card ν + l := by
  have h : kappaCount (s.addStrand j).kappa a = l := by
    rw [kappaCount, Finset.filter_true_of_mem fun m _ => ?_, Finset.card_univ, Fintype.card_fin]
    rw [addStrand_kappa, ha]
    exact Nat.le_of_lt_succ (s.kappa m).isLt
  rw [blackPos, h, ha]

/-- Adding a strand on the right puts its label at the end of the word. -/
theorem word_addStrand (j : I) (s : StendhalTriple lam ν) :
    (s.addStrand j).word = s.word ++ [some j] := by
  have hc : Multiset.card (ν + ({j} : Multiset I)) = Multiset.card ν + 1 := by simp
  refine List.ext_getElem? fun p => ?_
  rcases lt_trichotomy p (Multiset.card ν + l) with hp | hp | hp
  · rw [List.getElem?_append_left (by simpa using hp)]
    rcases exists_pos s.kappa hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · rw [← blackPos_addStrand j s a, getElem?_blackPos, blackPos_addStrand, getElem?_blackPos,
        addStrand_seq_posLeft]
    · rw [← redPos_addStrand j s m, getElem?_redPos, redPos_addStrand, getElem?_redPos]
  · subst hp
    rw [List.getElem?_append_right (by simp),
      ← blackPos_addStrand_last j s ⟨Multiset.card ν, by omega⟩ rfl, getElem?_blackPos,
      blackPos_addStrand_last j s ⟨Multiset.card ν, by omega⟩ rfl,
      addStrand_seq_last j s _ rfl]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

variable {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

include hν in
/-- The content of the triples with one more strand. -/
theorem toMultiset_add_single (j : I) :
    Finsupp.toMultiset (μ + Finsupp.single j 1) = ν + {j} := by
  rw [map_add, hν, Finsupp.toMultiset_single, one_nsmul]

/-- Adding a strand on the right is appending a black strand. -/
theorem toTriple_addStrand (j : I) (hν' : Finsupp.toMultiset (μ + Finsupp.single j 1) = ν + {j})
    (s : StendhalTriple lam ν) :
    (s.addStrand j).toTriple hν' = (s.toTriple hν).appendBlack j :=
  Canon.Stendhal.Triple.ext (word_addStrand j s)

end StendhalTriple

variable {k : Type v} [CommRing k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q)

namespace StendhalAlgebra

/-- Two linear multiplicative maps out of the algebra of Stendhal diagrams that agree on the
generators are equal, also if they do not preserve the unit. -/
theorem nonUnitalAlgHom_ext {A : Type w} [NonUnitalNonAssocSemiring A] [Module k A]
    {f g : StendhalAlgebra Q lam ν →ₙₐ[k] A}
    (h1 : ∀ s, f (idem Q lam s) = g (idem Q lam s))
    (h2 : ∀ a s, f (dot Q lam a s) = g (dot Q lam a s))
    (h3 : ∀ a s h, f (cross Q lam a s h) = g (cross Q lam a s h))
    (h4 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
      f (up Q lam h) = g (up Q lam h))
    (h5 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
      f (down Q lam h) = g (down Q lam h)) : f = g := by
  refine NonUnitalAlgHom.ext fun z => ?_
  obtain ⟨p, rfl⟩ := mk_surjective Q lam z
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, ← sum_idem Q lam,
      map_sum, map_sum, Finset.sum_congr rfl fun s _ => h1 s]
  | grade1 x =>
    rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact h1 s
    · exact h2 a s
    · exact h3 a s h
    · exact h4 m s t h
    · exact h5 m s t h
  | mul p q hp hq => rw [map_mul, map_mul, map_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

end StendhalAlgebra

namespace TensorProductAlgebra

variable {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) (j : I)

/-- A triple has one placement with a black strand on the right. -/
theorem idem_lastBlack (w : Canon.Stendhal.Triple μ l) :
    (Canon.Stendhal.Placement.lastBlack μ lam j).idem hQ.toOther w =
      Canon.StendhalAlgebra.e _ lam (w.appendBlack j) :=
  Fintype.sum_unique (ι := PUnit.{u + 1}) _

/-- The other part of the library's homomorphism on a dot with its idempotent. -/
theorem addStrand_x_mul_e {p : ℕ} (hp : p < Canon.KLR.size μ + l)
    (w : Canon.Stendhal.Triple μ l) :
    Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j
        (Canon.TensorProductAlgebra.ofStendhal _ lam μ
          (Canon.StendhalAlgebra.x _ lam μ p * Canon.StendhalAlgebra.e _ lam w)) =
      Canon.TensorProductAlgebra.ofStendhal _ lam _
        (Canon.StendhalAlgebra.x _ lam _ p * Canon.StendhalAlgebra.e _ lam (w.appendBlack j)) := by
  rw [Canon.TensorProductAlgebra.addStrand_ofStendhal, map_mul,
    Canon.Stendhal.Placement.hom_x _ _ hp, Canon.Stendhal.Placement.hom_e, mul_assoc,
    Canon.Stendhal.Placement.unit_mul_idem, idem_lastBlack]
  simp only [Canon.Stendhal.Placement.lastBlack, zero_add]

/-- The other part of the library's homomorphism on a crossing with its idempotent. -/
theorem addStrand_tau_mul_e {p : ℕ} (hp : p + 1 < Canon.KLR.size μ + l)
    (w : Canon.Stendhal.Triple μ l) :
    Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j
        (Canon.TensorProductAlgebra.ofStendhal _ lam μ
          (Canon.StendhalAlgebra.tau _ lam μ p * Canon.StendhalAlgebra.e _ lam w)) =
      Canon.TensorProductAlgebra.ofStendhal _ lam _
        (Canon.StendhalAlgebra.tau _ lam _ p * Canon.StendhalAlgebra.e _ lam
            (w.appendBlack j)) := by
  rw [Canon.TensorProductAlgebra.addStrand_ofStendhal, map_mul,
    Canon.Stendhal.Placement.hom_tau _ _ hp, Canon.Stendhal.Placement.hom_e, mul_assoc,
    Canon.Stendhal.Placement.unit_mul_idem, idem_lastBlack]
  simp only [Canon.Stendhal.Placement.lastBlack, zero_add]

/-- Through the isomorphisms of the tensor product algebras, the two homomorphisms that add a
black strand on the right are the same. -/
theorem otherEquiv_addStrand (hν' : Finsupp.toMultiset (μ + Finsupp.single j 1) = ν + {j})
    (z : TensorProductAlgebra Q lam ν) :
    otherEquiv hQ lam hν' (addStrand Q lam ν j z) =
      Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j (otherEquiv hQ lam hν z) := by
  obtain ⟨y, rfl⟩ := mk_surjective Q lam z
  let f : StendhalAlgebra Q lam ν →ₙₐ[k]
      Canon.TensorProductAlgebra hQ.toOther lam (μ + Finsupp.single j 1) :=
    (((toOther hQ lam hν').toNonUnitalAlgHom).comp (addStrand Q lam ν j)).comp
      (mk Q lam).toNonUnitalAlgHom
  let g : StendhalAlgebra Q lam ν →ₙₐ[k]
      Canon.TensorProductAlgebra hQ.toOther lam (μ + Finsupp.single j 1) :=
    (Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j).comp
      (((toOther hQ lam hν).comp (mk Q lam)).toNonUnitalAlgHom)
  have hc : Canon.KLR.size μ + l = Multiset.card ν + l := size_add_eq hν
  show f y = g y
  refine DFunLike.congr_fun (StendhalAlgebra.nonUnitalAlgHom_ext (f := f) (g := g) ?_ ?_ ?_ ?_ ?_) y
  · intro s
    show toOther hQ lam hν' (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.idem Q lam s))) =
      Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j
        (toOther hQ lam hν (mk Q lam (StendhalAlgebra.idem Q lam s)))
    rw [mk_idem, addStrand_idem, ← mk_idem, toOther_mk, StendhalAlgebra.toOther_idem, ← mk_idem,
      toOther_mk, StendhalAlgebra.toOther_idem, Canon.TensorProductAlgebra.addStrand_ofStendhal,
      Canon.Stendhal.Placement.hom_e, toTriple_addStrand hν j hν']
    exact congrArg _ (idem_lastBlack hQ j _).symm
  · intro a s
    show toOther hQ lam hν' (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.dot Q lam a s))) =
      Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j
        (toOther hQ lam hν (mk Q lam (StendhalAlgebra.dot Q lam a s)))
    rw [addStrand_mk_dot, toOther_mk, StendhalAlgebra.toOther_dot, toOther_mk,
      StendhalAlgebra.toOther_dot,
      addStrand_x_mul_e hQ j (hc ▸ blackPos_lt s.kappa a),
      toTriple_addStrand hν j hν', blackPos_addStrand]
  · intro a s h
    show toOther hQ lam hν' (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.cross Q lam a s h))) =
      Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j
        (toOther hQ lam hν (mk Q lam (StendhalAlgebra.cross Q lam a s h)))
    rw [addStrand_mk_cross, toOther_mk, StendhalAlgebra.toOther_cross, toOther_mk,
      StendhalAlgebra.toOther_cross,
      addStrand_tau_mul_e hQ j
        (hc ▸ h.blackPos_hi ▸ blackPos_lt s.kappa (hi a)),
      toTriple_addStrand hν j hν']
    rfl
  · intro m s t h
    show toOther hQ lam hν' (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.up Q lam h))) =
      Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j
        (toOther hQ lam hν (mk Q lam (StendhalAlgebra.up Q lam h)))
    rw [addStrand_mk_up, toOther_mk, StendhalAlgebra.toOther_up, toOther_mk,
      StendhalAlgebra.toOther_up,
      addStrand_tau_mul_e hQ j
        (hc ▸ h.blackPos_strand ▸ blackPos_lt s.kappa h.strand),
      toTriple_addStrand hν j hν', redPos_addStrand]
  · intro m s t h
    show toOther hQ lam hν' (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.down Q lam h))) =
      Canon.TensorProductAlgebra.addStrand μ hQ.toOther lam j
        (toOther hQ lam hν (mk Q lam (StendhalAlgebra.down Q lam h)))
    rw [addStrand_mk_down, toOther_mk, StendhalAlgebra.toOther_down, toOther_mk,
      StendhalAlgebra.toOther_down,
      addStrand_tau_mul_e hQ j
        (hc ▸ h.blackPos_strand ▸ blackPos_lt s.kappa h.strand),
      toTriple_addStrand hν j hν', redPos_addStrand]

end TensorProductAlgebra

end KLR

end
