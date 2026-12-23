import Canon.FoamCategories.Webster.Proofs.CupCapClasses.StrandFrames
import Canon.FoamCategories.Webster.Proofs.CupFirst.Action
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose

/-!
# The box of a cup at the first place, below

For a cup at the first place a diagram of the two red ends of the box and the strands between
them stands in front of every arrangement of the other strands. So the algebra of the box maps to
the algebra below, by a map that need not keep the unit.

## Main definitions

* `FloerLinks.Webster.CupFirst.placedBox`: the box in front of one arrangement.
* `FloerLinks.Webster.CupFirst.boxBelow`: the box in front of all arrangements.

## Main statements

* `FloerLinks.Webster.CupFirst.placedBox_mk`: a placed diagram is the diagram inserted below
  the maximum in front.
* `FloerLinks.Webster.CupFirst.capIdem_eq_placedBox`: the middle arrangements are placed.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open FloerLinks.Webster.Stendhal (frame insertBox)
open scoped Classical

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) {l : ℕ}
  (lamPlus : Fin (l + 2) → I → ℕ) {ν : Multiset I}

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A violated box in front gives a violated arrangement. -/
theorem isViolated_frame_place (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (c : (frame lamPlus (Multiset.toFinsupp (capContent C w lamPlus 0))
      (isGap_pos_add (Multiset.toFinsupp_toMultiset ν) (frontPlace t))).Context)
    (z : Canon.Stendhal.Triple (Multiset.toFinsupp (capContent C w lamPlus 0)) 2)
    (hz : z.IsViolated) :
    ((frame lamPlus (Multiset.toFinsupp (capContent C w lamPlus 0))
      (isGap_pos_add (Multiset.toFinsupp_toMultiset ν) (frontPlace t))).place c z).IsViolated := by
  obtain ⟨i, L, hL⟩ := hz
  refine ⟨i, L ++ (t.toTriple (Multiset.toFinsupp_toMultiset ν)).1, ?_⟩
  show List.take 0 _ ++ z.1 ++ List.drop 0 _ = _
  simp [hL]
  rfl

/-- The box in front of one arrangement of the strands beside it. -/
def placedBox (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙₐ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) :=
  (((TensorProductAlgebra.otherEquiv (Fact.out : IsParameterPolynomials C Q) lamPlus
      (toMultiset_add_capContent C w lamPlus 0 (Multiset.toFinsupp_toMultiset ν)
        (Multiset.toFinsupp_toMultiset
          (capContent C w lamPlus 0)))).symm.toAlgHom.toNonUnitalAlgHom).comp
    ((frame lamPlus (Multiset.toFinsupp (capContent C w lamPlus 0))
        (isGap_pos_add (Multiset.toFinsupp_toMultiset ν) (frontPlace t))).quotientHom
      (Fact.out : IsParameterPolynomials C Q).toOther
      (isViolated_frame_place C w lamPlus t))).comp
    (TensorProductAlgebra.otherEquiv (Fact.out : IsParameterPolynomials C Q)
      (capPair lamPlus (0 : Fin (l + 1)))
      (Multiset.toFinsupp_toMultiset (capContent C w lamPlus 0))).toAlgHom.toNonUnitalAlgHom

variable {C Q w lamPlus}

omit [Fintype I] in
/-- A placed diagram of words. -/
theorem placedBox_toOther (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (r : StendhalAlgebra Q (capPair lamPlus (0 : Fin (l + 1))) (capContent C w lamPlus 0)) :
    placedBox C Q w lamPlus t (TensorProductAlgebra.mk Q _ r) =
      toBelow C Q w lamPlus 0 (Multiset.toFinsupp_toMultiset ν) (Multiset.toFinsupp_toMultiset _)
        (Fact.out : IsParameterPolynomials C Q)
        ((frame lamPlus (Multiset.toFinsupp (capContent C w lamPlus 0))
            (isGap_pos_add (Multiset.toFinsupp_toMultiset ν) (frontPlace t))).hom
          (Fact.out : IsParameterPolynomials C Q).toOther
          (StendhalAlgebra.toOther (Fact.out : IsParameterPolynomials C Q) _
            (Multiset.toFinsupp_toMultiset _) r)) := by
  have e : TensorProductAlgebra.otherEquiv (Fact.out : IsParameterPolynomials C Q)
      (capPair lamPlus (0 : Fin (l + 1)))
      (Multiset.toFinsupp_toMultiset (capContent C w lamPlus 0))
      (TensorProductAlgebra.mk Q _ r) =
      Canon.TensorProductAlgebra.ofStendhal _ _ _ (StendhalAlgebra.toOther _ _ _ r) :=
    TensorProductAlgebra.toOther_mk _ _ r
  change (TensorProductAlgebra.otherEquiv _ lamPlus _).symm
    (Canon.Stendhal.Placement.quotientHom (Fact.out : IsParameterPolynomials C Q).toOther _
      (hπ := isViolated_frame_place C w lamPlus t) (TensorProductAlgebra.otherEquiv
        (Fact.out : IsParameterPolynomials C Q) (capPair lamPlus (0 : Fin (l + 1)))
        (Multiset.toFinsupp_toMultiset _) (TensorProductAlgebra.mk Q _ r))) = _
  rw [e, Canon.Stendhal.Placement.quotientHom_ofStendhal]
  rfl

omit [Fintype I] in
/-- The placed unit is the unit in front. -/
theorem placedBox_one (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    placedBox C Q w lamPlus t 1 = frontUnit (Multiset.toFinsupp_toMultiset ν)
      (Multiset.toFinsupp_toMultiset (capContent C w lamPlus 0))
      (Fact.out : IsParameterPolynomials C Q) t := by
  rw [← map_one (TensorProductAlgebra.mk Q (capPair lamPlus (0 : Fin (l + 1)))), placedBox_toOther,
    map_one, Canon.Stendhal.Placement.hom_one]

omit [Fintype I] in
/-- **A placed diagram is the diagram inserted below the maximum in front.** -/
theorem placedBox_mk (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus (0 : Fin (l + 1)))
      (capContent C w lamPlus 0))) :
    placedBox C Q w lamPlus t (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) =
      insertDiagram (frontPlace t) v * placedBox C Q w lamPlus t 1 := by
  rw [placedBox_one, placedBox_toOther]
  exact (insertDiagram_mul_toBelow_unit _ _ _ (frontPlace t) v).1.symm

omit [Fintype I] in
/-- A placed arrangement. -/
theorem placedBox_idem (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (s : StendhalTriple (capPair lamPlus (0 : Fin (l + 1))) (capContent C w lamPlus 0)) :
    placedBox C Q w lamPlus t (TensorProductAlgebra.idem Q _ s) =
      TensorProductAlgebra.idem Q lamPlus (insertTriple (frontPlace t) s) := by
  rw [← TensorProductAlgebra.mk_idem, placedBox_toOther, StendhalAlgebra.toOther_idem,
    Canon.Stendhal.Placement.hom_e, toBelow_idem]

omit [Fintype I] in
/-- The middle arrangements below the maximum in front are placed. -/
theorem capIdem_eq_placedBox (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    capIdem C Q w (frontPlace t) = placedBox C Q w lamPlus t
      (∑ᶠ s : {s : StendhalTriple (capPair lamPlus (0 : Fin (l + 1))) (capContent C w lamPlus 0) //
          (s.kappa 0 : ℕ) = 0 ∧
            (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus 0)},
        TensorProductAlgebra.idem Q _ s.1) := by
  rw [capIdem, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => placedBox_idem t s.1)).symm

omit [Fintype I] in
/-- The boxes in front of two arrangements are apart. -/
theorem placedBox_one_mul_placedBox_one
    {t t' : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν} (h : t ≠ t') :
    placedBox C Q w lamPlus t 1 * placedBox C Q w lamPlus t' 1 = 0 := by
  rw [← TensorProductAlgebra.sum_idem Q (capPair lamPlus (0 : Fin (l + 1))), map_sum, map_sum]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s' _ => ?_)
  rw [placedBox_idem, placedBox_idem, TensorProductAlgebra.idem_mul_idem_of_ne Q]
  intro e
  have e' := congrArg StendhalTriple.word e
  rw [word_insertTriple, word_insertTriple] at e'
  simp only [frontPlace, CapPlace.pos, CapPlace.triple, Fin.val_zero, List.take_zero,
    List.nil_append, List.drop_zero, Nat.add_zero] at e'
  have hlen : s.word.length = s'.word.length := by
    rw [StendhalTriple.length_word, StendhalTriple.length_word]
  exact h (word_injective (List.append_inj e' hlen).2)

variable (C Q w lamPlus)

variable (ν) in
/-- The box in front of all arrangements of the strands beside it. -/
def boxBelow :
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙₐ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) where
  toFun b := ∑ t, placedBox C Q w lamPlus (ν := ν) t b
  map_smul' c b := by simp only [map_smul, Finset.smul_sum, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero, Finset.sum_const_zero]
  map_add' a b := by simp only [map_add, Finset.sum_add_distrib]
  map_mul' a b := by
    refine ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_)).symm
    refine (Finset.mul_sum _ _ _).trans ?_
    rw [Finset.sum_eq_single t, map_mul]
    · intro t' _ hne
      rw [← mul_one a, map_mul, ← one_mul b, map_mul, mul_assoc,
        ← mul_assoc (placedBox C Q w lamPlus t 1), placedBox_one_mul_placedBox_one hne.symm,
        zero_mul, mul_zero]
    · simp

omit [Fintype I] in
/-- The box in front of all arrangements is the sum of the boxes in front of each. -/
theorem boxBelow_apply
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    boxBelow C Q w lamPlus ν b = ∑ t, placedBox C Q w lamPlus (ν := ν) t b :=
  rfl

end FloerLinks.Webster.CupFirst

end
