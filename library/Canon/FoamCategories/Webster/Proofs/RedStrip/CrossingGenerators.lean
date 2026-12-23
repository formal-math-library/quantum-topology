/-
The bare crossings of two red strands in the block of the triples.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockPull
import Canon.Lemmas.FloerLinks.Webster.RedKLR.Universal

/-!
# The generators of the bimodule of one crossing

The bare crossings span the bimodule of one crossing of red strands over the two algebras. In the
block of the triples the value of a bare crossing is the image of one crossing of the diagrams on
all strands, on the list of its colours.

## Main definitions

* `FloerLinks.Webster.RedStrip.bareCrossing`: the class of a bare crossing.

## Main statements

* `FloerLinks.Webster.RedStrip.mem_closure_bareCrossing`: they span.
* `FloerLinks.Webster.RedStrip.exists_sizeColours`: the colours of a triple in an order.
* `FloerLinks.Webster.RedStrip.braidingValue_bareCrossing`: the value.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (finP finColour finContent mapDomain_finContent Triple redQuotientMap)
open Canon.KLR (SizeAlgebra seqEquiv)
open KLR KLR.StendhalTriple RedKLR RedCut MulOpposite
open KLR.WStendhalDiagram (IsStack IsReducedFor redPerm redCross)
open KLR.StendhalAlgebra (Gen)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam' : Fin l → I → ℕ} {ν : Multiset I}

/-- The class in `B_σ` of the bare crossing of the red strands at `i` in the triple `t`. -/
def bareCrossing (Q : I → I → MvPolynomial (Fin 2) k) (i : Fin (l - 1))
    (t : StendhalTriple lam' ν) : BraidingBimodule Q lam' (crossingPerm i) ν :=
  BraidingBimodule.mk Q lam' (crossingPerm i) ν (crossingClass Q i t)

/-- **The bare crossings span the bimodule of one crossing** over the algebras at its two ends. -/
theorem mem_closure_bareCrossing (Q : I → I → MvPolynomial (Fin 2) k) (i : Fin (l - 1))
    (x : BraidingBimodule Q lam' (crossingPerm i) ν) :
    x ∈ AddSubgroup.closure (Set.range fun z : TensorProductAlgebra Q lam' ν ×
      TensorProductAlgebra Q (lam' ∘ ⇑(crossingPerm i)⁻¹) ν ×
        {t : StendhalTriple lam' ν // IsJoined i t} =>
      z.1 • op z.2.1 • bareCrossing Q i z.2.2.1) := by
  set S := AddSubgroup.closure (Set.range fun z : TensorProductAlgebra Q lam' ν ×
      TensorProductAlgebra Q (lam' ∘ ⇑(crossingPerm i)⁻¹) ν ×
        {t : StendhalTriple lam' ν // IsJoined i t} =>
      z.1 • op z.2.1 • bareCrossing Q i z.2.2.1) with hS
  have htop : ∀ (a : TensorProductAlgebra Q lam' ν) y, y ∈ S → a • y ∈ S := fun a y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨b, z⟩, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨(a * b, z), (BraidingBimodule.top_mul_smul _ _ _)⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | neg y _ hy => rw [smul_neg]; exact neg_mem hy
  have hbot : ∀ (a : TensorProductAlgebra Q (lam' ∘ ⇑(crossingPerm i)⁻¹) ν) y, y ∈ S →
      op a • y ∈ S := fun a y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨b, b', z⟩, rfl⟩ := hy
      refine AddSubgroup.subset_closure ⟨(b, b' * a, z), ?_⟩
      show b • op (b' * a) • _ = op a • b • op b' • _
      rw [BraidingBimodule.bottom_mul_smul, smul_comm b (op a)]
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | neg y _ hy => rw [smul_neg]; exact neg_mem hy
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  show BraidingBimodule.mk Q lam' (crossingPerm i) ν y ∈ S
  induction y using induction_crossing with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a ha =>
    rw [map_smul, ← algebraMap_smul_braiding]
    exact htop _ _ ha
  | crossing t ht =>
    exact AddSubgroup.subset_closure ⟨(1, 1, ⟨t, ht⟩), by simp only [op_one, one_smul]; rfl⟩
  | top g y hy =>
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
    have e := BraidingBimodule.gen_smul_mk (Q := Q) (w := crossingPerm i) g v
    refine (congrArg (· ∈ S) (e.trans ?_)).mp (htop _ _ hy)
    refine congrArg _ ?_
    exact ((LocalWQuotient.topAction_mk (FreeAlgebra.ι k g) v).trans
      (by rw [FreeAlgebra.lift_ι_apply])).symm
  | bot g y hy =>
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
    have e := BraidingBimodule.op_gen_smul_mk (Q := Q) (w := crossingPerm i) g v
    refine (congrArg (· ∈ S) (e.trans ?_)).mp (hbot _ _ hy)
    refine congrArg _ ?_
    exact ((LocalWQuotient.bottomAction_mk (FreeAlgebra.ι k g) v).trans
      (by rw [FreeAlgebra.lift_ι_apply])).symm

variable [Fintype I] {μ : I →₀ ℕ}

omit [Fintype I] in
/-- **The colours of a triple with the red strands in the order `π`**, among the black colours and
the red ones, form a list of that order. -/
theorem exists_sizeColours (π : Equiv.Perm (Fin l)) (z : Triple μ l) :
    ∃ L : List (I ⊕ Fin l), L.map (finColour I l) = (orderSeq μ π z).1 ∧
      L ∈ orderLists (redColours I l) (orderList (I := I) (π⁻¹).toEmbedding) := by
  have h : Canon.KLR.size μ + l = Canon.KLR.size μ + l := rfl
  let s := (seqEquiv (finColour I l) (mapDomain_finContent μ h)).symm z.toSeq
  have hs : seqEquiv (finColour I l) (mapDomain_finContent μ h) s = z.toSeq :=
    Equiv.apply_symm_apply _ _
  refine ⟨s.1.map (orderColours I (π⁻¹).toEmbedding), ?_,
    (map_mem_orderLists_iff s.1).2 ((Canon.Stendhal.exists_toSeq_eq_iff h s).1 ⟨z, hs.symm⟩)⟩
  rw [orderSeq_val, List.map_map]
  show _ = z.toSeq.1.map _
  rw [← hs, Canon.KLR.seqEquiv_val, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  rcases c with j | m
  · rfl
  · exact congrArg Sum.inr (labelPerm_val π m).symm

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (lam : Fin l → I → ℕ) (hν : Finsupp.toMultiset μ = ν)
  (π : Equiv.Perm (Fin l)) (h : lam' = lam ∘ ⇑π⁻¹) {n : ℕ} (hn : Canon.KLR.size μ + l = n)

/-- **The value of a bare crossing** is the image of one crossing of the diagrams on all strands,
on the colours of its triple in the order `π`. -/
theorem braidingValue_bareCrossing {i : Fin (l - 1)} {t : StendhalTriple lam' ν}
    (ht : IsJoined i t) {L : List (I ⊕ Fin l)}
    (hL : L.map (finColour I l) = (orderSeq μ π (t.toTriple hν)).1) :
    braidingValue hQ lam hν π (crossingPerm i) h (bareCrossing Q i t) =
      toBlock hQ.toOther lam hn (SizeAlgebra.E (finP hQ.toOther lam) L *
        SizeAlgebra.T (finP hQ.toOther lam) (redPos t.kappa (lo i))) := by
  have hr : IsReducedFor (crossingPerm i) [redCross i t] :=
    ⟨by simp [redPerm, redCross, WStendhalDiagram.Piece.redPerm, crossingPerm],
      by simp [redCross, WStendhalDiagram.Piece.redCount, crossingPerm,
        FoamCat.Webster.inversions_swap_lo_hi]⟩
  refine (braidingValue_class hQ lam hν π _ h (WStendhalDiagram.toSpan (crossingPerm i)
    (Finsupp.single (t, [redCross i t], t) 1))).trans ?_
  rw [quotientVal_mk, spanVal_toSpan, reducedPart_single, List.nil_append, if_pos hr, rawVal_single,
    if_pos (show IsStack [redCross i t] t t from ⟨ht, rfl, rfl⟩), stackVal, stackWord_cons,
    stackWord_nil, mul_one]
  have hm : (L : Multiset (I ⊕ Fin l)) = Finsupp.toMultiset (finContent μ hn).1 := by
    refine Multiset.map_injective (finColour I l).injective ?_
    rw [Multiset.map_coe, hL, (orderSeq μ π (t.toTriple hν)).2, ← mapDomain_finContent μ hn,
      ← Finsupp.toMultiset_map]
  show _ = blockMap hQ.toOther lam μ (redQuotientMap hQ.toOther lam μ
    (Canon.Stendhal.finRelabel hQ.toOther lam μ hn
      ((SizeAlgebra.E (finP hQ.toOther lam) L *
        SizeAlgebra.T (finP hQ.toOther lam) (redPos t.kappa (lo i)) :
          SizeAlgebra (finP hQ.toOther lam) n) (finContent μ hn))))
  refine congrArg (blockMap hQ.toOther lam μ) (congrArg (redQuotientMap hQ.toOther lam μ) ?_)
  rw [Pi.mul_apply, SizeAlgebra.E_apply _ ⟨L, hm⟩]
  refine Eq.symm ((map_mul (Canon.Stendhal.finRelabel hQ.toOther lam μ hn) _ _).trans
    (congrArg₂ (· * ·) ((Canon.KLR.relabel_e _ _ _ _).trans (congrArg _
      (Canon.KLR.Seq.ext ((Canon.KLR.seqEquiv_val _ _ _).trans hL))))
      (Canon.KLR.relabel_tau _ _ _ _)))

end FloerLinks.Webster.RedStrip

end
