import Canon.FoamCategories.Webster.Proofs.CapBoxLoops
import Canon.FoamCategories.Webster.Proofs.CapSpan
import Canon.Lemmas.FloerLinks.Webster.CapQuotient
import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CycleDegree

/-!
# The relations of a cap are homogeneous

A strand that slides across the box of a cap has degree zero, since the weights of the two red
ends and of the strands of the box cancel. So the relations of the bimodule of a coevaluation,
which move a strand under the cap, generate a left ideal that contains the homogeneous parts of
its elements, and the bimodule is the quotient by the relations themselves.

## Main statements

* `FloerLinks.Webster.Stendhal.slide_mul_e_mem_degreePiece`,
  `FloerLinks.Webster.Stendhal.slideBack_mul_e_mem_degreePiece`: the degree of a slide.
* `FloerLinks.Webster.capWeight_eq_zero`: the weights of a cap cancel.
* `FloerLinks.Webster.component_mem_span_capRelation`: the relations are homogeneous.
* `FloerLinks.Webster.capRelations_eq_span`: the bimodule is the quotient by the relations.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

open StendhalAlgebra (e tau)
open QuantumGroup.HighestWeightTensor (strandWeight factorValue redStrands
  strandWeight_append_some strandWeight_append_none)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

/-- The weight right of two lists of strands. -/
lemma strandWeight_append (z B : List (Option I)) (i : I) :
    strandWeight D lam (z ++ B) i = strandWeight D lam z i +
      (∑ m ∈ Finset.range (redStrands B), factorValue lam (redStrands z + m) i -
        (B.reduceOption.map (D.a i)).sum) := by
  induction B using List.reverseRecOn with
  | nil => simp [redStrands]
  | append_singleton B b ih =>
    rw [← List.append_assoc]
    rcases b with _ | m
    · rw [strandWeight_append_none, ih]
      simp [redStrands, Finset.sum_range_succ, List.reduceOption_append]
      ring
    · rw [strandWeight_append_some, ih]
      simp [redStrands, List.reduceOption_append]
      ring

/-- A black strand that slides to the front of a block has as degree the change of the weight
along the block. -/
theorem slide_mul_e_mem_degreePiece (i : I) : ∀ (B A C : List (Option I)) (z : Triple ν ℓ),
    z.1 = A ++ B ++ some i :: C →
      slide P lam ν A.length B.length * e P lam z ∈ StendhalAlgebra.degreePiece P lam ν
        (D.d i * (strandWeight D lam (A ++ B) i - strandWeight D lam A i)) := by
  intro B
  induction B using List.reverseRecOn with
  | nil =>
    intro A C z _
    simpa [slide] using e_mem_degreePiece (P := P) (lam := lam) z
  | append_singleton B b ih =>
    intro A C z hz
    have hz' : z.1 = (A ++ B) ++ b :: some i :: C := by simp [hz]
    have hsw : (z.swap (A.length + B.length)).1 = A ++ B ++ some i :: b :: C :=
      Triple.swap_val_append hz' (by simp)
    have hlast : tau P lam ν (A.length + B.length) * e P lam z ∈ StendhalAlgebra.degreePiece P lam ν
        (D.d i * (strandWeight D lam (A ++ B ++ [b]) i - strandWeight D lam (A ++ B) i)) := by
      rw [← crossingDegree_cons_some (A ++ B) C i b, List.length_append, ← hz']
      exact Submodule.subset_span (HasDegree.tau _ z)
    have h := SetLike.GradedMul.mul_mem (ih A (b :: C) _ hsw) hlast
    rw [← mul_add, add_comm, sub_add_sub_cancel, List.append_assoc, mul_tau_mul_e] at h
    rwa [List.length_append, List.length_singleton, slide, mul_assoc]

/-- A black strand that slides back behind a block has as degree the change of the weight along
the block. -/
theorem slideBack_mul_e_mem_degreePiece (i : I) : ∀ (B A C : List (Option I)) (z : Triple ν ℓ),
    z.1 = A ++ some i :: B ++ C →
      slideBack P lam ν A.length B.length * e P lam z ∈ StendhalAlgebra.degreePiece P lam ν
        (D.d i * (strandWeight D lam (A ++ B) i - strandWeight D lam A i)) := by
  intro B
  induction B using List.reverseRecOn with
  | nil =>
    intro A C z _
    simpa [slideBack] using e_mem_degreePiece (P := P) (lam := lam) z
  | append_singleton B b ih =>
    intro A C z hz
    obtain ⟨z', hz'⟩ : ∃ z' : Triple ν ℓ, z'.1 = A ++ B ++ some i :: b :: C := by
      refine ⟨⟨A ++ B ++ some i :: b :: C, ?_⟩, rfl⟩
      rw [← z.2, hz]
      refine Quot.sound ?_
      simp only [List.append_assoc, List.cons_append]
      exact (List.perm_middle).append_left A
    have hcyc := slideBack_mul_e_cycle (P := P) B (some i) z z' A (b :: C) (lam := lam)
      (by simp [hz]) hz'
    have hlast : tau P lam ν (A.length + B.length) * e P lam z' ∈
        StendhalAlgebra.degreePiece P lam ν
          (D.d i * (strandWeight D lam (A ++ B ++ [b]) i - strandWeight D lam (A ++ B) i)) := by
      rw [← crossingDegree_some_cons (A ++ B) C i b, List.length_append, ← hz']
      exact Submodule.subset_span (HasDegree.tau _ z')
    have h := SetLike.GradedMul.mul_mem hlast (ih A (b :: C) z (by simp [hz]))
    rw [← mul_add, sub_add_sub_cancel, List.append_assoc,
      mul_assoc, hcyc, ← mul_assoc (e P lam z'), StendhalAlgebra.e_mul_self, ← hcyc,
      ← mul_assoc] at h
    rwa [List.length_append, List.length_singleton, slideBack]

end FloerLinks.Webster.Stendhal

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open KLRAlgebra (lo hi)
open Canon.Stendhal (Placement redCount)
open FloerLinks.Webster.Stendhal (insertBox frame slide slideBack strandWeight_append)
open scoped TensorProduct

variable {I : Type u} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The labels of a sequence pair with a coroot as its simple roots do. -/
theorem sum_map_cartan_divContent (C : CartanDatum I) (i : I) : ∀ L : List (I × ℕ),
    ((KLRAlgebra.divContent L).map (C.cartan i)).sum =
      (L.map fun p => (p.2 : ℤ) • C.simpleRoot p.1).sum i
  | [] => by simp [KLRAlgebra.divContent]
  | p :: L => by
    simp [KLRAlgebra.divContent, sum_map_cartan_divContent C i L, Multiset.map_nsmul,
      Multiset.sum_nsmul, CartanDatum.simpleRoot]

/-- The weights of the ends of a cap and of its strands cancel. -/
theorem capWeight_eq_zero (C : CartanDatum I) {w : List I} (hw : C.IsLongestWord w)
    (lam : I → ℕ) (i : I) :
    (lam i : ℤ) + dualWeight C w lam i - ((content C w lam).map (C.cartan i)).sum = 0 := by
  have h := congrFun (sum_extremalSequence C (CartanDatum.IsLongestWord.isFiniteType C hw) lam
    [] w hw.1) i
  rw [content_eq_divContent, sum_map_cartan_divContent, natCast_dualWeight C hw]
  simp only [List.reverse_nil, List.nil_append] at h
  simp only [CartanDatum.weightWord, List.foldr_nil] at h ⊢
  rw [h, Pi.sub_apply]
  ring

variable {C : CartanDatum I} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}

section Generators

variable {n : ℕ} {lam : Fin n → I → ℕ} {ν : Multiset I} {s : StendhalTriple lam ν}

omit [Fintype I] [DecidableEq I] in
/-- The part of degree `n` lies in the part of degree `D n` in units of `1 / D`. -/
theorem grading_le_grading_scale (d : ℤ) :
    TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν d ≤
      grading C Q D lam ν (D * d) :=
  Submodule.map_mono (Submodule.span_mono fun _ ⟨L, hL, hy⟩ =>
    ⟨L, by rw [sum_genDegree_scale, hL], hy⟩)

omit [Fintype I] [DecidableEq I] in
/-- A crossing at one arrangement has the degree of its strands. -/
theorem crossAt_mul_idem_mem_grading (b : Fin (Multiset.card ν - 1)) :
    crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam s ∈
      grading C Q D lam ν (-form C D (s.seq (lo b)) (s.seq (hi b))) := by
  classical
  by_cases h : s.Adjacent b
  · rw [crossAt_mul_idem_eq h]
    exact TensorProductAlgebra.mk_mem_grading Q _ _ _
      (StendhalAlgebra.cross_mem_grading Q _ _ _ b s h)
  · rw [crossAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
    refine (congrArg (· ∈ _) (Finset.sum_mul _ _ _)).mpr (sum_mem fun u _ => ?_)
    rw [← TensorProductAlgebra.mk_idem, ← map_mul, ← StendhalAlgebra.cross_mul_idem, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q lam (fun e : u.1 = s => h (e ▸ u.2)), mul_zero,
      map_zero]
    exact zero_mem _

end Generators

variable {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}
  {x y : CapPlace lamPlus j ν}

section Places

variable {g : Multiset I}

omit [Fintype I] [DecidableEq I] in
/-- The strand above the cap keeps its label below it. -/
theorem seq_insertTriple_outerPlace (x : CapPlace lamPlus j ν)
    (s : StendhalTriple (capPair lamPlus j) g) {B : Fin (Multiset.card (ν + g))}
    {b : Fin (Multiset.card ν)} (hB : (B : ℕ) = outerPlace x g b) :
    (insertTriple x s).seq B = x.triple.seq b := by
  have h : some ((insertTriple x s).seq B) = (insertList x s.seq)[(B : ℕ)]? := by
    rw [← ofFn_seqOfList (insertList x s.seq) (coe_insertList x s.seq), List.getElem?_ofFn,
      dif_pos B.isLt]
    rfl
  rw [hB, insertList, outerPlace] at h
  have hp := pos_le_card x
  have hb := b.isLt
  have hA : ((List.ofFn x.triple.seq.1).take x.pos).length = x.pos := by simp [hp]
  have hs : (List.ofFn s.seq.1).length = Multiset.card g := List.length_ofFn
  have hv : (List.ofFn x.triple.seq.1)[(b : ℕ)]? = some (x.triple.seq b) := by simp [hb]
  refine Option.some_injective _ (h.trans ?_)
  split_ifs with hlt
  · rw [List.append_assoc, List.getElem?_append_left (by rw [hA]; exact hlt),
      List.getElem?_take_of_lt hlt, hv]
  · rw [List.getElem?_append_right (by rw [List.length_append, hA, hs]; omega), List.length_append,
      hA, hs, List.getElem?_drop, ← hv]
    congr 1
    omega

omit [Fintype I] [DecidableEq I] in
/-- The place of a strand below the cap. -/
theorem outerPlace_lt (x : CapPlace lamPlus j ν) (g : Multiset I) (b : Fin (Multiset.card ν)) :
    outerPlace x g b < Multiset.card (ν + g) := by
  have := b.isLt
  rw [Multiset.card_add, outerPlace]
  split_ifs <;> omega

end Places

omit [Fintype I] [DecidableEq I] in
/-- A crossing with a red strand outside the cap has below it the degree it has above. -/
theorem idem_mul_redAt_mul_idem_mem_grading {m : Fin l} (h : x.triple.Step m y.triple)
    (hpos : y.pos = x.pos)
    (s t : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :
    TensorProductAlgebra.idem Q lamPlus (insertTriple y t) * redAt Q lamPlus (gapSkip j m) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j)
        (symmetrizer C D (x.triple.seq h.strand) * lamPlus (gapSkip j m) (x.triple.seq h.strand)) ∧
    TensorProductAlgebra.idem Q lamPlus (insertTriple x s) * redAt Q lamPlus (gapSkip j m) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple y t) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j)
        (symmetrizer C D (x.triple.seq h.strand) *
          lamPlus (gapSkip j m) (x.triple.seq h.strand)) := by
  set A := insertTriple x s with hA
  set B := insertTriple y t with hB
  have hsucc : (y.triple.kappa m : ℕ) = (x.triple.kappa m : ℕ) + 1 := h.2.1
  have hk : (A.kappa (gapSkip j m) : ℕ) = outerPlace x (capContent C w lamPlus j) h.strand ∧
      (B.kappa (gapSkip j m) : ℕ) = outerPlace x (capContent C w lamPlus j) h.strand + 1 := by
    have hval : (h.strand : ℕ) = x.triple.kappa m := rfl
    simp only [hA, hB, outerPlace, hval]
    show insertKappa x s (gapSkip j m) = _ ∧ insertKappa y t (gapSkip j m) = _
    rcases lt_or_ge (m : ℕ) j with hm | hm
    · have h1 := kappa_le_pos y hm
      have h2 : (gapSkip j m : ℕ) = m := by rw [gapSkip_val, if_pos hm]
      simp only [insertKappa]
      rw [dif_pos (by omega), dif_pos (by omega), if_pos (by omega)]
      simp only [h2, Fin.eta]
      exact ⟨trivial, hsucc⟩
    · have h1 := pos_le_kappa x hm
      have h2 : (gapSkip j m : ℕ) = m + 2 := by rw [gapSkip_val, if_neg (by omega)]
      simp only [insertKappa]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        if_neg (by omega)]
      simp only [h2, Nat.add_sub_cancel, Fin.eta]
      exact ⟨trivial, by omega⟩
  have hn : ¬B.Step (gapSkip j m) A := fun hs => by have := hs.2.1; omega
  by_cases hs : A.Step (gapSkip j m) B
  · have hlab : A.seq hs.strand = x.triple.seq h.strand :=
      seq_insertTriple_outerPlace x s hk.1
    obtain ⟨e1, e2⟩ := idem_mul_redAt_mul_idem_eq (Q := Q) hs
    rw [e1, e2, ← hlab]
    exact ⟨TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.up_mem_grading Q _ _ _ hs),
      TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.down_mem_grading Q _ _ _ hs)⟩
  · rw [idem_mul_redAt_mul_idem_eq_zero hs hn, idem_mul_redAt_mul_idem_eq_zero hn hs]
    exact ⟨zero_mem _, zero_mem _⟩

omit [Fintype I] [DecidableEq I] in
/-- An element between two sums of arrangements is homogeneous if its parts are. -/
theorem capIdem_mul_mul_capIdem_mem {d : ℤ}
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (h : ∀ s t, TensorProductAlgebra.idem Q lamPlus (insertTriple x t) * z *
      TensorProductAlgebra.idem Q lamPlus (insertTriple y s) ∈
        grading C Q D lamPlus (ν + capContent C w lamPlus j) d) :
    capIdem C Q w x * (z * capIdem C Q w y) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) d := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (congrArg (· ∈ _) (Finset.sum_mul _ _ _)).mpr (sum_mem fun t _ => ?_)
  rw [capIdem, finsum_eq_sum_of_fintype, ← mul_assoc]
  exact (congrArg (· ∈ _) (Finset.mul_sum _ _ _)).mpr (sum_mem fun s _ => h s.1 t.1)

variable [Fact (IsParameterPolynomials C Q)] {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = capContent C w lamPlus j)
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram of words below the cap keeps its degree. -/
theorem toBelow_mem_grading {d : ℤ} {z : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)}
    (hz : z ∈ Canon.StendhalAlgebra.degreePiece hQ.toOther lamPlus (μ + g) d) :
    toBelow C Q w lamPlus j hν hg hQ z ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) (D * d) := by
  rw [toBelow_apply]
  exact grading_le_grading_scale d (TensorProductAlgebra.mk_mem_grading Q _ _ _
    (StendhalAlgebra.ofOther_mem_grading hQ _ hz))

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram placed in the box below the cap keeps its degree. -/
theorem toBelow_hom_mem_grading (x : CapPlace lamPlus j ν) {d : ℤ}
    {u : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
    (hu : u ∈ StendhalAlgebra.grading (form C D) (symmetrizer C D) Q (capPair lamPlus j)
      (capContent C w lamPlus j) d) :
    toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
        (StendhalAlgebra.toOther hQ _ hg u)) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) d := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨L, hL, rfl⟩ := hu
    rw [← hL, sum_genDegree_scale]
    exact toBelow_mem_grading hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom_mem_degreePiece
      hQ.toOther (StendhalAlgebra.toOther_mem_degreePiece hQ hg
        (Submodule.subset_span ⟨L, rfl, rfl⟩)))
  | zero => simp only [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => simp only [map_add]; exact add_mem ha hb
  | smul c a _ ha => simp only [map_smul]; exact Submodule.smul_mem _ c ha

include hν hg hQ in
omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Inserting a diagram below a maximum is placing it in the frame. -/
theorem capTensor_insertDiagram_mul (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capTensor C Q w a x (insertDiagram x v * z) = capTensor C Q w a x
      (toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
        (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.mk Q _ v))) * z) := by
  obtain ⟨h1, h2⟩ := insertDiagram_mul_toBelow_unit hν hg hQ x v
  rw [capTensor, capTensor, ← h1, h2.eq]
  simp only [← mul_assoc, capIdem_mul_toBelow_unit]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
include hg in
/-- The change of the weight along the box. -/
theorem strandWeight_take_append (x : CapPlace lamPlus j ν)
    (z : Canon.Stendhal.Triple g 2) (i : I) :
    Canon.QuantumGroup.HighestWeightTensor.strandWeight C.toOther lamPlus
        (((x.triple.toTriple hν).1.take (x.pos + j)) ++ z.1) i -
      Canon.QuantumGroup.HighestWeightTensor.strandWeight C.toOther lamPlus
        ((x.triple.toTriple hν).1.take (x.pos + j)) i =
      (lamPlus j.castSucc i : ℤ) + lamPlus j.succ i -
        ((capContent C w lamPlus j).map (C.cartan i)).sum := by
  obtain ⟨s, rfl⟩ := (tripleEquiv (lam := capPair lamPlus j) hg).surjective z
  rw [strandWeight_append, add_sub_cancel_left, ← Canon.Stendhal.redCount_eq_redStrands,
    ← Canon.Stendhal.redCount_eq_redStrands, (isGap_pos_add hν x).2,
    (tripleEquiv (lam := capPair lamPlus j) hg s).redCount_eq, Finset.sum_range_succ,
    Finset.sum_range_one, tripleEquiv_apply, toTriple_val, reduceOption_word]
  congr 1
  · congr 1 <;> rw [← Canon.Stendhal.redValue_eq_factorValue]
    · rw [Canon.Stendhal.redValue_fin (m' := j.castSucc) (by simp)]
    · rw [Canon.Stendhal.redValue_fin (m' := j.succ) (by simp)]
  · rw [← Multiset.sum_coe, ← Multiset.map_coe,
      show ((List.ofFn s.seq.1 : List I) : Multiset I) = capContent C w lamPlus j from
        (Fin.univ_val_map s.seq.1).symm.trans s.seq.2]
    rfl

variable (hw : C.IsLongestWord w)
  (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))

include hw hdual

omit [Fact (IsParameterPolynomials C Q)] in
/-- A strand on the right of a maximum slides across the box in degree zero. -/
theorem slide_mul_capIdem_mem (ht : y.triple = x.triple) {b : Fin (Multiset.card ν)}
    (hp : y.Passes x b) :
    toBelow C Q w lamPlus j hν hg hQ
        (slide _ lamPlus (μ + g) (y.pos + j) (Canon.KLR.size g + 2)) * capIdem C Q w y ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (congrArg (· ∈ _) (Finset.mul_sum _ _ _)).mpr (sum_mem fun s _ => ?_)
  rw [← toBelow_idem hν hg hQ, ← map_mul, Stendhal.idem_frame, ← (s.1.toTriple hg).length_eq]
  set A := (y.triple.toTriple hν).1.take (y.pos + j) with hA
  have hlen : A.length = y.pos + j := by
    rw [hA, List.length_take, min_eq_left]
    have := (isGap_pos_add hν y).1
    simpa [Canon.KLR.size, hν] using this
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.1 (getElem?_toTriple_passes hν ht hp)
  have h := Stendhal.slide_mul_e_mem_degreePiece (P := hQ.toOther) (lam := lamPlus)
    (y.triple.seq b) (s.1.toTriple hg).1 A ((y.triple.toTriple hν).1.drop (y.pos + j + 1))
    (insertBox (y.triple.toTriple hν) (y.pos + j) (s.1.toTriple hg))
    (by rw [Stendhal.insertBox_val, List.drop_eq_getElem_cons hlt, hv])
  rw [hlen, hA, strandWeight_take_append hν hg y, hdual, capWeight_eq_zero C hw, mul_zero] at h
  simpa using toBelow_mem_grading (D := D) hν hg hQ h

omit [Fact (IsParameterPolynomials C Q)] in
/-- A strand on the left of a maximum slides back across the box in degree zero. -/
theorem slideBack_mul_capIdem_mem (ht : x.triple = y.triple) {b : Fin (Multiset.card ν)}
    (hp : x.Passes y b) :
    toBelow C Q w lamPlus j hν hg hQ
        (slideBack _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) * capIdem C Q w y ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (congrArg (· ∈ _) (Finset.mul_sum _ _ _)).mpr (sum_mem fun s _ => ?_)
  rw [← toBelow_idem hν hg hQ, ← map_mul, Stendhal.idem_frame, ← (s.1.toTriple hg).length_eq]
  set A := (x.triple.toTriple hν).1.take (x.pos + j) with hA
  have hlen : A.length = x.pos + j := by
    rw [hA, List.length_take, min_eq_left]
    have := (isGap_pos_add hν x).1
    simpa [Canon.KLR.size, hν] using this
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.1 (getElem?_toTriple_passes hν ht hp)
  have hpy : y.pos + (j : ℕ) = x.pos + j + 1 := by
    obtain ⟨h0, h1⟩ := hp
    omega
  have h := Stendhal.slideBack_mul_e_mem_degreePiece (P := hQ.toOther) (lam := lamPlus)
    (x.triple.seq b) (s.1.toTriple hg).1 A ((x.triple.toTriple hν).1.drop (x.pos + j + 1))
    (insertBox (y.triple.toTriple hν) (y.pos + j) (s.1.toTriple hg))
    (by rw [Stendhal.insertBox_val, ← ht, hpy, List.take_succ_eq_append_getElem hlt, hv]
        simp [A])
  rw [hlen, hA, strandWeight_take_append hν hg x, hdual, capWeight_eq_zero C hw, mul_zero] at h
  simpa using toBelow_mem_grading (D := D) hν hg hQ h

omit hw hdual

variable (C Q D w lamPlus j ν) in
/-- The left ideal of the homogeneous elements in the left ideal of the relations. -/
def homogeneousRelations : Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).carrier :=
  Submodule.span _ {z | z ∈ Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} ∧
    ∃ n, z ∈ (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).deg n}

omit [Fintype I] in
/-- A homogeneous element of the left ideal of the relations is in the left ideal of these. -/
theorem mem_homogeneousRelations {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)} {n : ℤ}
    (h : z ∈ Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z})
    (hn : z ∈ capGrading C Q D w lamPlus j ν n) :
    z ∈ homogeneousRelations C Q D w lamPlus j ν :=
  Submodule.subset_span ⟨h, n, hn⟩

omit [Fintype I] in
/-- The homogeneous elements lie in the left ideal of the relations. -/
theorem homogeneousRelations_le :
    homogeneousRelations C Q D w lamPlus j ν ≤
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} :=
  Submodule.span_le.2 fun _ h => h.1

omit [Fintype I] [DecidableEq I] in
/-- An element with a place under the maximum has the sum of the degrees. -/
theorem capTensor_mem_grading_add {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν}
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)} {c d : ℤ}
    (ha : a ∈ grading C Q D (lamPlus ∘ gapSkip j) ν c)
    (hz : z ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) d) :
    capTensor C Q w a x z ∈ capGrading C Q D w lamPlus j ν (c + d) := by
  have h1 : (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := SetLike.GradedOne.one_mem
  have h := SetLike.mul_mem_graded (A := capGrading C Q D w lamPlus j ν) (pureTensor_mem ha h1)
    (capTensor_mem_grading x hz)
  rw [tmul_one_mul_capTensor, mul_one, add_zero] at h
  exact h

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Only what is between the red ends is seen below a maximum. -/
theorem capTensor_capIdem_mul (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capTensor C Q w a x (capIdem C Q w x * z) = capTensor C Q w a x z := by
  rw [capTensor, capTensor, ← mul_assoc, capIdem_mul_self]

omit [Fintype I] in
/-- A relation with sides of one degree is among the homogeneous ones. -/
theorem mem_homogeneousRelations_of_isHomogeneous_sides
    {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν}
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)} {d : ℤ}
    (hr : IsCapRelation C Q D w (capTensor C Q w a x 1 - capTensor C Q w 1 y z))
    (ha : a ∈ grading C Q D (lamPlus ∘ gapSkip j) ν d)
    (hz : capIdem C Q w y * z ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) d) :
    capTensor C Q w a x 1 - capTensor C Q w 1 y z ∈
      homogeneousRelations C Q D w lamPlus j ν := by
  refine mem_homogeneousRelations (n := d) (Submodule.subset_span hr) (sub_mem ?_ ?_)
  · have h1 : (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) ∈
        grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := SetLike.GradedOne.one_mem
    have h := capTensor_mem_grading_add (x := x) ha h1
    rwa [add_zero] at h
  · rw [← capTensor_capIdem_mul]
    exact capTensor_mem_grading y hz

omit [Fintype I] in
include hν hg hQ in
/-- A relation of the box is a sum of homogeneous ones. -/
theorem capTensor_insertDiagram_mem_homogeneousRelations (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (hv : TensorProductAlgebra.flip Q (capPair lamPlus j)
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
      Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
        (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
          Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))) :
    capTensor C Q w 1 x (insertDiagram x v) ∈ homogeneousRelations C Q D w lamPlus j ν := by
  classical
  let M := GradedModuleCatB.regular (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
    ![lamPlus j.castSucc, lamPlus j.succ] (content C w (lamPlus j.castSucc)))
  have hN : M.IsHomogeneous (Submodule.span
      (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
      (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ))) :=
    GradedModuleCatB.isHomogeneous_span (exists_deg_of_mem_killed C Q D w _ _)
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _
    (StendhalAlgebra.mk Q (capPair lamPlus j) v)).1 (by
      rw [StendhalAlgebra.iSup_grading (c := form C D) (d := symmetrizer C D)]; trivial)
  set P : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) → _ := fun u =>
    toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
      (StendhalAlgebra.toOther hQ _ hg u)) with hP
  let φ : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) → M.carrier := fun u =>
    TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _ u)
  have hφ : ∀ m, φ (f m) ∈ M.deg m := fun m =>
    TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D) (form_comm C D)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _ (hf m))
  have key : ∀ m ∈ f.support, φ (f m) ∈ Submodule.span
      (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
      (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ)) := by
    intro m hm
    have hc := (GradedModuleCatB.isHomogeneous_iff_component_mem _).1 hN m
      (φ (StendhalAlgebra.mk Q _ v)) hv
    have e : φ (StendhalAlgebra.mk Q _ v) = ∑ i ∈ f.support, φ (f i) := by
      simp only [φ, ← hsum, Finsupp.sum, map_sum]
      rfl
    rwa [e, map_sum, Finset.sum_eq_single_of_mem m hm
      (fun i _ hi => GradedModule.component_of_mem_ne _ (hφ i) hi),
      GradedModule.component_of_mem _ (hφ m)] at hc
  have hx : capTensor C Q w 1 x (insertDiagram x v) =
      ∑ m ∈ f.support, capTensor C Q w 1 x (P (f m)) := by
    have h := capTensor_insertDiagram_mul hν hg hQ 1 x v 1
    rw [mul_one, mul_one] at h
    simp only [h, hP, ← hsum, Finsupp.sum, map_sum]
    exact map_sum (AddMonoidHom.mk' _ (capTensor_add x)) _ _
  rw [hx]
  refine sum_mem fun m hm => ?_
  obtain ⟨u, hu⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) (f m)
  refine mem_homogeneousRelations (n := m) ?_
    (capTensor_mem_grading x (toBelow_hom_mem_grading hν hg hQ x (hf m)))
  have h := capTensor_insertDiagram_mul hν hg hQ 1 x u 1
  rw [mul_one, mul_one, hu] at h
  simp only [hP, ← h]
  exact Submodule.subset_span (IsCapRelation.box x u (by rw [hu]; exact key m hm))

omit [Fintype I] in
include hν hg hQ in
/-- What the box kills is a sum of homogeneous relations. -/
theorem capTensor_mem_homogeneousRelations
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : z ∈ boxKilled C Q D w x) :
    capTensor C Q w 1 x z ∈ homogeneousRelations C Q D w lamPlus j ν := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · rw [capTensor_sub, capTensor, capTensor, mul_one, capIdem_mul_self, sub_self]
      exact zero_mem _
    · exact capTensor_insertDiagram_mem_homogeneousRelations hν hg hQ x v hv
  | zero => simp only [capTensor, mul_zero, map_zero, TensorProduct.tmul_zero]; exact zero_mem _
  | add z z' _ _ h h' => rw [capTensor_add]; exact add_mem h h'
  | smul c z _ h =>
    rw [MulOpposite.smul_eq_mul_unop, ← one_tmul_mul_capTensor]
    exact Submodule.smul_mem _ _ h

omit [Fintype I] in
include hν hg hQ in
/-- A relation of a strand under the cap is a sum of homogeneous ones, if the chain below the
maximum has degree zero. -/
theorem capTensor_passes_mem_homogeneousRelations (x y : CapPlace lamPlus j ν) (c : k)
    (K : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (hK : capIdem C Q w x * K ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) 0)
    (hr : ∀ v, IsCapRelation C Q D w
      (capTensor C Q w 1 x (insertDiagram x v * K) -
        c • capTensor C Q w 1 y (insertDiagram y v)))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    capTensor C Q w 1 x (insertDiagram x v * K) - c • capTensor C Q w 1 y (insertDiagram y v) ∈
      homogeneousRelations C Q D w lamPlus j ν := by
  set P : CapPlace lamPlus j ν →
      StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) → _ := fun p u =>
    toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν p)).hom hQ.toOther
      (StendhalAlgebra.toOther hQ _ hg u)) with hP
  set H := homogeneousRelations C Q D w lamPlus j ν
  set F : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) → _ := fun u =>
    capTensor C Q w 1 x (P x u * (capIdem C Q w x * K)) - c • capTensor C Q w 1 y (P y u) with hF
  have hrel : ∀ v, capTensor C Q w 1 x (insertDiagram x v * K) -
      c • capTensor C Q w 1 y (insertDiagram y v) - F (StendhalAlgebra.mk Q _ v) ∈ H := by
    intro v
    have h := capTensor_insertDiagram_mul hν hg hQ 1 y v 1
    rw [mul_one, mul_one] at h
    simp only [hF, hP, ← capTensor_insertDiagram_mul hν hg hQ 1 x v, ← h, sub_sub_sub_cancel_right,
      ← capTensor_sub]
    exact capTensor_mem_homogeneousRelations hν hg hQ (insertDiagram_mul_sub_mem hν hg hQ v K)
  have hall : ∀ u, F u ∈ H := by
    intro u
    have hu : u ∈ ⨆ n, StendhalAlgebra.grading (form C D) (symmetrizer C D) Q (capPair lamPlus j)
        (capContent C w lamPlus j) n := by
      rw [StendhalAlgebra.iSup_grading]; trivial
    refine Submodule.iSup_induction (motive := fun u => F u ∈ H) _ hu (fun n u hu => ?_) ?_ ?_
    · obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) u
      refine mem_homogeneousRelations (n := n) ?_ (sub_mem ?_ (Submodule.smul_mem _ c
        (capTensor_mem_grading y (toBelow_hom_mem_grading hν hg hQ y hu))))
      · rw [← sub_sub_cancel (capTensor C Q w 1 x (insertDiagram x v * K) -
          c • capTensor C Q w 1 y (insertDiagram y v)) (F (StendhalAlgebra.mk Q _ v))]
        exact sub_mem (Submodule.subset_span (hr v)) (homogeneousRelations_le (hrel v))
      · have h := SetLike.mul_mem_graded (toBelow_hom_mem_grading (D := D) hν hg hQ x hu) hK
        rw [add_zero] at h
        exact capTensor_mem_grading x h
    · rw [show F 0 = 0 by simp [hF, hP, capTensor]]
      exact zero_mem _
    · intro u u' hu hu'
      have e : F (u + u') = F u + F u' := by
        simp only [hF, hP, map_add, add_mul, capTensor_add, smul_add]
        abel
      rw [e]
      exact add_mem hu hu'
  have := add_mem (hrel v) (hall (StendhalAlgebra.mk Q _ v))
  exact (congrArg (· ∈ H) (sub_add_cancel _ _)).mp this

include hw hdual

/-- **Every relation of the cap is a sum of homogeneous relations.** -/
theorem mem_homogeneousRelations_of_isCapRelation
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z) :
    z ∈ homogeneousRelations C Q D w lamPlus j ν := by
  classical
  have hQ : IsParameterPolynomials C Q := Fact.out
  set g := Multiset.toFinsupp (capContent C w lamPlus j)
  have hg : Finsupp.toMultiset g = capContent C w lamPlus j := Multiset.toFinsupp_toMultiset _
  set μ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset _
  have hI : ∀ (y : CapPlace lamPlus j ν) (z : TensorProductAlgebra Q lamPlus
      (ν + capContent C w lamPlus j)) {d : ℤ}, z ∈ grading C Q D lamPlus _ d →
      capIdem C Q w y * z ∈ grading C Q D lamPlus _ d := fun y z d hz => by
    have h := SetLike.mul_mem_graded (capIdem_mem_grading (D := D) y) hz
    rwa [zero_add] at h
  cases hz with
  | unit =>
    refine mem_homogeneousRelations (n := 0) (Submodule.subset_span IsCapRelation.unit)
      (sub_mem SetLike.GradedOne.one_mem (finsum_induction _ (zero_mem _)
        (fun _ _ ha hb => add_mem ha hb) fun x => capTensor_mem_grading x ?_))
    exact SetLike.GradedOne.one_mem
  | box x v hv => exact capTensor_insertDiagram_mem_homogeneousRelations hν hg hQ x v hv
  | dot x b =>
    refine mem_homogeneousRelations_of_isHomogeneous_sides (IsCapRelation.dot x b)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _
        (StendhalAlgebra.dot_mem_grading Q _ _ _ b x.triple)) (hI x _ ?_)
    rw [capIdem, finsum_eq_sum_of_fintype]
    refine (congrArg (· ∈ _) (Finset.mul_sum _ _ _)).mpr (sum_mem fun s _ => ?_)
    let B : Fin (Multiset.card (ν + capContent C w lamPlus j)) :=
      ⟨outerPlace x (capContent C w lamPlus j) b, outerPlace_lt x _ b⟩
    rw [show outerPlace x (capContent C w lamPlus j) b = (B : ℕ) from rfl, dotAt_mul_idem_eq,
      ← seq_insertTriple_outerPlace x s.1 (B := B) rfl]
    exact TensorProductAlgebra.mk_mem_grading Q _ _ _
      (StendhalAlgebra.dot_mem_grading Q _ _ _ B _)
  | cross x y b h hy hpos hb =>
    refine mem_homogeneousRelations_of_isHomogeneous_sides
      (IsCapRelation.cross x y b h hy hpos hb) (TensorProductAlgebra.mk_mem_grading Q _ _ _
        (StendhalAlgebra.cross_mem_grading Q _ _ _ b x.triple h)) (hI y _ ?_)
    rw [capIdem, finsum_eq_sum_of_fintype]
    refine (congrArg (· ∈ _) (Finset.mul_sum _ _ _)).mpr (sum_mem fun s _ => ?_)
    have hb' := b.isLt
    have hlo : ((lo b : Fin (Multiset.card ν)) : ℕ) = b := KLRAlgebra.lo_val b
    have hhi : ((hi b : Fin (Multiset.card ν)) : ℕ) = b + 1 := KLRAlgebra.hi_val b
    have hne : (b : ℕ) + 1 ≠ x.pos := hb
    let B : Fin (Multiset.card (ν + capContent C w lamPlus j) - 1) :=
      ⟨outerPlace x (capContent C w lamPlus j) b, by
        rw [Multiset.card_add, outerPlace]; split_ifs <;> omega⟩
    rw [show outerPlace x (capContent C w lamPlus j) b = (B : ℕ) from rfl,
      ← seq_insertTriple_outerPlace x s.1 (B := lo B) (b := lo b)
        (by rw [KLRAlgebra.lo_val, hlo]),
      ← seq_insertTriple_outerPlace x s.1 (B := hi B) (b := hi b) (by
        rw [KLRAlgebra.hi_val, hhi]
        show outerPlace x _ b + 1 = _
        simp only [outerPlace]
        split_ifs <;> omega)]
    exact crossAt_mul_idem_mem_grading B
  | up x y m h hpos =>
    exact mem_homogeneousRelations_of_isHomogeneous_sides (IsCapRelation.up x y m h hpos)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.up_mem_grading Q _ _ _ h))
      (capIdem_mul_mul_capIdem_mem fun s t =>
        (idem_mul_redAt_mul_idem_mem_grading h hpos s t).1)
  | down x y m h hpos =>
    exact mem_homogeneousRelations_of_isHomogeneous_sides (IsCapRelation.down x y m h hpos)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.down_mem_grading Q _ _ _ h))
      (capIdem_mul_mul_capIdem_mem fun s t =>
        (idem_mul_redAt_mul_idem_mem_grading h hpos t s).2)
  | fromLeft x y b hy hp v =>
    refine capTensor_passes_mem_homogeneousRelations hν hg hQ x y _ (chainFromLeft C Q w y) ?_
      (fun v => IsCapRelation.fromLeft x y b hy hp v) v
    rw [capIdem_mul_chainFromLeft hν hg hQ hy hp]
    exact slide_mul_capIdem_mem hν hg hQ hw hdual hy hp
  | fromRight x y b hy hp v =>
    have h := capTensor_passes_mem_homogeneousRelations (D := D) hν hg hQ x y (1 : k)
      (chainFromRight C Q w x y) (by
        rw [capIdem_mul_chainFromRight hν hg hQ hy.symm hp]
        exact slideBack_mul_capIdem_mem hν hg hQ hw hdual hy.symm hp)
      (fun v => by rw [one_smul]; exact IsCapRelation.fromRight x y b hy hp v) v
    rwa [one_smul] at h

/-- **The relations of the cap are homogeneous**: the parts of a relation lie in their left
ideal. -/
theorem component_mem_span_capRelation
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z) (n : ℤ) :
    GradedModule.component
        (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal n z ∈
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} :=
  homogeneousRelations_le ((GradedModuleCatB.isHomogeneous_iff_component_mem _).1
    (GradedModuleCatB.isHomogeneous_span fun _ h => h.2) n z
      (mem_homogeneousRelations_of_isCapRelation hw hdual hz))

/-- **The bimodule of a coevaluation is the quotient by its relations.** -/
theorem capRelations_eq_span :
    capRelations C Q D w lamPlus j ν =
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_le.2 fun z hz => mem_capRelations D hz)
  rintro _ ⟨z, hz, n, rfl⟩
  exact component_mem_span_capRelation hw hdual hz n

end FloerLinks.Webster

end
