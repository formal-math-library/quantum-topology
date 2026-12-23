import Canon.FoamCategories.Webster.Proofs.RedOrder.Recursion
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedDimension

/-!
# Colour sequences after one red strand

With one red strand, standing first, colour sequences are triples. If its weight is `1` on a set
`S` of colours that occur once, the graded dimensions modulo the dots of `S` satisfy the recursion
of a black last strand for the other colours and that of a red last strand for the colours in
`S`, whatever their order.

## Main definitions

* `FloerLinks.Webster.RedOrder.originTriple`: the triple of a colour sequence.
* `FloerLinks.Webster.RedOrder.seqGdim`: the graded dimension modulo dots.

## Main statements

* `FloerLinks.Webster.RedOrder.seqGdim_eq_one`: no strands.
* `FloerLinks.Webster.RedOrder.one_sub_mul_seqGdim_snoc`: a last colour outside `S`.
* `FloerLinks.Webster.RedOrder.seqGdim_snoc_of_mem`: a last colour in `S`.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open Canon.IsCrossingFamily (cycleProd)
open Canon.QuantumGroup.HighestWeightTensor (strandWeight)
open LaurentPolynomial (T)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- The triple of a colour sequence: a red strand, then the sequence. -/
def originTriple {μ : I →₀ ℕ} (s : KLR.Seq μ) : Triple μ 1 where
  val := none :: s.1.map some
  coe_val := by
    rw [← Multiset.cons_coe, ← Multiset.map_coe, s.2, Multiset.replicate_one,
      ← Multiset.singleton_add, add_comm]

/-- Its strands. -/
@[simp] theorem originTriple_val {μ : I →₀ ℕ} (s : KLR.Seq μ) :
    (originTriple s).1 = none :: s.1.map some := rfl

/-- Appending a colour. -/
def seqSnoc {μ : I →₀ ℕ} (s : KLR.Seq μ) (j : I) : KLR.Seq (μ + Finsupp.single j 1) where
  val := s.1 ++ [j]
  coe_val := by
    rw [← Multiset.coe_add, s.2, map_add, Finsupp.toMultiset_single, one_smul,
      Multiset.coe_singleton]

/-- Removing an occurrence of a colour. -/
def seqErase {μ : I →₀ ℕ} {j : I} (t : KLR.Seq (μ + Finsupp.single j 1)) (a : ℕ)
    (ha : t.1[a]? = some j) : KLR.Seq μ where
  val := t.1.eraseIdx a
  coe_val := by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 ha
    have e : ({j} : Multiset I) + ((t.1.eraseIdx a : List I) : Multiset I) =
        Finsupp.toMultiset (μ + Finsupp.single j 1) := by
      rw [← t.2, Multiset.singleton_add]
      exact (congrArg (fun x => x ::ₘ _) he.symm).trans
        (Multiset.coe_eq_coe.2 (List.getElem_cons_eraseIdx_perm hlt))
    rw [map_add, Finsupp.toMultiset_single, one_smul] at e
    have h : ({j} : Multiset I) + ((t.1.eraseIdx a : List I) : Multiset I) = {j} + Finsupp.toMultiset μ :=
      e.trans (add_comm _ _)
    exact add_left_cancel h

variable {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (S : Set I)

/-- The graded dimension of the diagrams between two colour sequences after a red strand, modulo
the dots of colours in `S`. -/
def seqGdim {μ : I →₀ ℕ} (s t : KLR.Seq μ) : LaurentPolynomial ℤ :=
  modGdim P lam S (originTriple s) (originTriple t)

variable {P lam S}

/-- Without strands after the red one there is only the empty diagram. -/
theorem seqGdim_eq_one {μ : I →₀ ℕ} (hμ : μ = 0) (s t : KLR.Seq μ) :
    seqGdim P lam S s t = 1 := by
  subst hμ
  have hd : dotSpace P lam (0 : I →₀ ℕ) S = ⊥ := by
    rw [dotSpace, iSup_eq_bot]
    intro i
    rw [singleDot_eq_zero (show (0 : I →₀ ℕ) i = 0 from rfl), map_zero]
    exact LinearMap.range_eq_bot.2 (LinearMap.ext fun a => zero_mul a)
  have e : modGdim P lam S (originTriple s) (originTriple t) =
      TensorProductAlgebra.gdim P lam (originTriple s) (originTriple t) := by
    refine LaurentPolynomial.ext fun n => ?_
    rw [coeff_modGdim, TensorProductAlgebra.coeff_gdim, modCorner]
    congr 1
    refine (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.1 ?_) _).finrank_eq.symm
    rw [Submodule.ker_mkQ, hd]
  rw [seqGdim, e]
  have hs : (originTriple s).1 = [] ++ [none] := by
    have h0 : s.1 = [] := List.length_eq_zero_iff.1 (by simp [KLR.size])
    simp [h0]
  obtain ⟨w, hw⟩ := (addsLastStrandLastRed lam 0).exists_extend (z := originTriple s)
    (by rw [hs]; rfl)
  obtain ⟨w', hw'⟩ := (addsLastStrandLastRed lam 0).exists_extend (z := originTriple t)
    (by
      have h0 : t.1 = [] := List.length_eq_zero_iff.1 (by simp [KLR.size])
      simp [h0])
  set h := addsLastStrandLastRed lam (0 : I →₀ ℕ)
  have hz : (originTriple t).1 = [none] := by
    have h0 : t.1 = [] := List.length_eq_zero_iff.1 (by simp [KLR.size])
    simp [h0]
  have hsize : KLR.size (0 : I →₀ ℕ) + 0 = 0 := by simp [KLR.size]
  let g := h.redDegrees (P := P) rfl (originTriple t) 0 fun d => by
    have hd0 : (d : ℕ) = 0 := by
      have := h.le_of_mem_lengths d
      omega
    rw [hd0, IsCrossingFamily.cycleProd, one_mul]
    exact Submodule.subset_span (HasDegree.e _)
  have hmem : 0 ∈ h.lengths (originTriple t) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by simp [CrossesRed], ?_⟩
    show (originTriple t).1.getLast? = _
    rw [hz]
    rfl
  have hsum := h.gdim_extend_of_none g w rfl
  rw [hw] at hsum
  rw [hsum, Fintype.sum_eq_single (⟨0, hmem⟩ : h.lengths (originTriple t)) fun d hd =>
    absurd (Subtype.ext (by have := h.le_of_mem_lengths d; simp; omega)) hd]
  simp [g, AddsLastStrand.redDegrees, TensorProductAlgebra.gdim_eq_one P hsize]

/-- The weight to the left of a strand, among strands after the red one. -/
theorem strandWeight_origin (l : List I) (j : I) :
    strandWeight D lam (none :: l.map some) j = lam 0 j - (l.map (D.a j)).sum := by
  simp [strandWeight, QuantumGroup.HighestWeightTensor.redStrands,
    QuantumGroup.HighestWeightTensor.factorValue, List.map_map, Function.comp_def]

/-- The positions of a colour after the red strand. -/
theorem exists_position {μ : I →₀ ℕ} {j : I} (t : KLR.Seq (μ + Finsupp.single j 1))
    (d : (addsLastStrandLeft lam μ j).lengths (originTriple t)) :
    ∃ a, t.1[a]? = some j ∧ KLR.size μ + 1 - d = a + 1 := by
  obtain ⟨hget, -⟩ := (addsLastStrandLeft lam μ j).getElem?_position (originTriple t) d
  rcases hb : KLR.size μ + 1 - (d : ℕ) with _ | a
  · rw [hb] at hget
    simp at hget
  · rw [hb] at hget
    exact ⟨a, by simpa using hget, rfl⟩

/-- The strands left over when a colour is taken to the end. -/
theorem inner_originTriple {μ : I →₀ ℕ} {j : I} (t : KLR.Seq (μ + Finsupp.single j 1))
    (d : (addsLastStrandLeft lam μ j).lengths (originTriple t)) {a : ℕ} (ha : t.1[a]? = some j)
    (had : KLR.size μ + 1 - (d : ℕ) = a + 1) :
    (addsLastStrandLeft lam μ j).inner (originTriple t) d = originTriple (seqErase t a ha) := by
  refine Triple.ext ?_
  rw [((addsLastStrandLeft lam μ j).getElem?_position (originTriple t) d).2, had]
  simp [seqErase, List.eraseIdx_map]

/-- Sums over the cycle words are sums over the positions of the colour. -/
theorem sum_lengths {μ : I →₀ ℕ} {j : I} (t : KLR.Seq (μ + Finsupp.single j 1))
    {A : Type*} [AddCommMonoid A] (F : ℕ → A) :
    ∑ d : (addsLastStrandLeft lam μ j).lengths (originTriple t),
        F (KLR.size μ + 1 - (d : ℕ) - 1) =
      ∑ a ∈ (Finset.range t.1.length).filter (fun a => t.1[a]? = some j), F a := by
  set h := addsLastStrandLeft lam μ j
  refine Finset.sum_bij' (fun d _ => KLR.size μ + 1 - (d : ℕ) - 1)
    (fun a ha => ⟨KLR.size μ + 1 - (a + 1), (h.sub_mem_lengths (by simp) (originTriple t)
      (a := a + 1) (by simpa using (Finset.mem_filter.1 ha).2)).2⟩)
    (fun d _ => ?_) (fun _ _ => Finset.mem_univ _) (fun d _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · obtain ⟨a, ha, had⟩ := exists_position t d
    rw [had, Nat.add_sub_cancel]
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 ha).1, ha⟩
  · obtain ⟨a, ha, had⟩ := exists_position t d
    have := h.le_of_mem_lengths d
    exact Subtype.ext (by simp; omega)
  · have hlt : a < KLR.size μ + 1 := by
      have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      simpa [KLR.size] using this
    simp
    omega

/-- The degree of a crossing word that takes the colour in position `a` to the end. -/
def cycleExponent (D : Canon.CartanDatum I) (l : List I) (j : I) (a : ℕ) : ℤ :=
  D.d j * ((l.take a).map (D.a j)).sum - D.d j * ((l.eraseIdx a).map (D.a j)).sum

/-- The degree of the relation for the colour in position `a`. -/
def relationExponent (D : Canon.CartanDatum I) (lam : Fin 1 → I → ℕ) (l : List I) (j : I)
    (a : ℕ) : ℤ :=
  D.d j * (2 * lam 0 j - ((l.take a).map (D.a j)).sum - ((l.eraseIdx a).map (D.a j)).sum)

/-- The degrees at a last strand after the red one. -/
theorem blackDegrees_origin {μ : I →₀ ℕ} {j : I} (t : KLR.Seq (μ + Finsupp.single j 1))
    (d : (addsLastStrandLeft lam μ j).lengths (originTriple t)) {a : ℕ}
    (had : KLR.size μ + 1 - (d : ℕ) = a + 1) :
    ((addsLastStrandLeft lam μ j).blackDegrees (P := P) rfl (originTriple t)).cycle d =
        cycleExponent D t.1 j a ∧
      ((addsLastStrandLeft lam μ j).blackDegrees (P := P) rfl (originTriple t)).rel d =
        relationExponent D lam t.1 j a := by
  have e : KLR.size μ + 1 - (d : ℕ) = a + 1 := had
  simp only [AddsLastStrand.blackDegrees, e, originTriple_val, List.eraseIdx_cons_succ,
    List.take_succ_cons, ← List.map_take, List.eraseIdx_map, strandWeight_origin, cycleExponent,
    relationExponent]
  constructor <;> ring

/-- The recursion at a last colour outside the set. -/
theorem one_sub_mul_seqGdim_snoc {μ : I →₀ ℕ} {j : I}
    (hS : ∀ i ∈ S, (μ + Finsupp.single j 1 : I →₀ ℕ) i ≤ 1) (hj : j ∉ S) (s : KLR.Seq μ)
    (t : KLR.Seq (μ + Finsupp.single j 1)) :
    (1 - T (2 * (D.d j : ℤ))) * seqGdim P lam S (seqSnoc s j) t =
      ∑ a ∈ (Finset.range t.1.length).filter (fun a => t.1[a]? = some j),
        if ha : t.1[a]? = some j then
          (T (cycleExponent D t.1 j a) - T (relationExponent D lam t.1 j a)) *
            seqGdim P lam S s (seqErase t a ha)
        else 0 := by
  set h := addsLastStrandLeft lam μ j
  let g := h.blackDegrees (P := P) rfl (originTriple t)
  have hext : originTriple (seqSnoc s j) = h.extend (originTriple s) :=
    Triple.ext (by simp [h.extend_val, seqSnoc])
  have hd := D.d_pos j
  have hrec := one_sub_mul_modGdim_extend h (S := S) g (originTriple s) (by simp)
    (fun _ => show (0 : ℤ) < 2 * D.d j by omega) hS fun i hi e => hj (Option.some.inj e ▸ hi)
  rw [← hext] at hrec
  refine hrec.trans ?_
  rw [← sum_lengths (lam := lam) t]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain ⟨a, ha, had⟩ := exists_position t d
  rw [had, Nat.add_sub_cancel, dif_pos ha, (blackDegrees_origin (P := P) t d had).1,
    (blackDegrees_origin (P := P) t d had).2, inner_originTriple t d ha had]
  rfl

/-- The relation of a colour whose first crossing with the red strand is one dot is a multiple of
that dot. -/
theorem exists_relation_eq {μ : I →₀ ℕ} {j : I} (hμ : μ j = 0) (hlam : lam 0 j = 1)
    (t : KLR.Seq (μ + Finsupp.single j 1))
    (d : (addsLastStrandLeft lam μ j).lengths (originTriple t)) :
    ∃ r, (addsLastStrandLeft lam μ j).relation P (originTriple t) d =
      singleDot P lam (μ + Finsupp.single j 1) j * r := by
  set n := KLR.size μ + 1
  obtain ⟨a, ha, had⟩ := exists_position t d
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 ha
  set A := (t.1.take a).map some
  set B := (t.1.drop (a + 1)).map some
  have hz : (originTriple t).1 = (none :: A) ++ some j :: B := by
    have : t.1 = t.1.take a ++ j :: t.1.drop (a + 1) :=
      ((List.take_append_drop a t.1).symm.trans (by rw [List.drop_eq_getElem_cons hlt])).trans
        (congrArg (fun x => t.1.take a ++ x :: t.1.drop (a + 1)) hget)
    conv_lhs => rw [originTriple_val, this, List.map_append, List.map_cons]
    rfl
  have hA : (none :: A).length = a + 1 := by simp [A]; omega
  obtain ⟨z', hz', he⟩ := exists_firstCycle_mul_e P lam (n := n) (d := a + 1)
    (by have := (addsLastStrandLeft lam μ j).le_of_mem_lengths d; omega) (originTriple t) (none :: A) B (some j) hz hA
  -- the violated triple under the cycle word begins with the colour and the red strand
  have hz'2 : z'.1 = [] ++ some j :: none :: (A ++ B) := by simpa using hz'
  have hv : (z'.swap 0).1 = [] ++ none :: some j :: (A ++ B) :=
    Triple.swap_val_append hz'2 rfl
  have hsq := StendhalAlgebra.tau_sq_red_black P lam (m := (0 : Fin 1)) hv rfl rfl
  have hrc : lam 0 j = 1 := hlam
  simp only [List.length_nil, Nat.zero_add] at hsq
  have hdot : x P lam (μ + Finsupp.single j 1) 1 * e P lam (z'.swap 0) =
      singleDot P lam (μ + Finsupp.single j 1) j * e P lam (z'.swap 0) := by
    rw [singleDot_mul_e, hv]
    have hne : (none : Option I) ≠ some j := by simp
    rw [List.nil_append, List.idxOf_cons_ne _ hne, List.idxOf_cons_self]
  have hcomm := commute_singleDot (P := P) (lam := lam) (ν := (μ + Finsupp.single j 1)) (i := j) (by simp [hμ])
  have hW : cycleProd (tau P lam (μ + Finsupp.single j 1)) n n =
      cycleProd (tau P lam (μ + Finsupp.single j 1)) n (KLR.size μ) * tau P lam (μ + Finsupp.single j 1) 0 := by
    conv_lhs => rw [show cycleProd (tau P lam (μ + Finsupp.single j 1)) n n =
      cycleProd (tau P lam (μ + Finsupp.single j 1)) n (KLR.size μ + 1) from rfl, cycleProd]
    rw [show n - 1 - KLR.size μ = 0 by omega]
  have hsplit : ∀ b, b + 1 ≤ n →
      ∃ G, cycleProd (tauFromRight P lam (μ + Finsupp.single j 1) n) n (b + 1) = tau P lam (μ + Finsupp.single j 1) 0 * G := by
    intro b
    induction b with
    | zero =>
      intro _
      refine ⟨1, ?_⟩
      rw [IsCrossingFamily.cycleProd, IsCrossingFamily.cycleProd, one_mul, mul_one, tauFromRight,
        IsCrossingFamily.reverseFamily, if_pos (by omega)]
      congr 1
      omega
    | succ b ih =>
      intro hb
      obtain ⟨G, hG⟩ := ih (by omega)
      exact ⟨G * tauFromRight P lam (μ + Finsupp.single j 1) n (n - 1 - (b + 1)), by
        rw [IsCrossingFamily.cycleProd, hG, mul_assoc]⟩
  obtain ⟨G, hG⟩ := hsplit a (by have := (addsLastStrandLeft lam μ j).le_of_mem_lengths d; omega)
  refine ⟨cycleProd (tau P lam (μ + Finsupp.single j 1)) n (KLR.size μ) * (e P lam (z'.swap 0) * G), ?_⟩
  have hswap : e P lam z' * tau P lam (μ + Finsupp.single j 1) 0 = tau P lam (μ + Finsupp.single j 1) 0 * e P lam (z'.swap 0) := by
    rw [StendhalAlgebra.tau_mul_e, show (z'.swap 0).swap 0 = z' from
      Triple.ext (KLR.swapAt_swapAt z'.1 0)]
  rw [AddsLastStrand.relation, show KLR.size μ + 1 - (d : ℕ) = a + 1 from had, mul_assoc, he, hG,
    hW, ← mul_assoc (e P lam z'), hswap, mul_assoc (cycleProd _ _ _),
    ← mul_assoc (tau P lam (μ + Finsupp.single j 1) 0), ← mul_assoc (tau P lam (μ + Finsupp.single j 1) 0) (tau P lam (μ + Finsupp.single j 1) 0), hsq, hrc, pow_one,
    hdot, mul_assoc (singleDot P lam (μ + Finsupp.single j 1) j), ← mul_assoc (cycleProd _ _ _),
    ← (hcomm (cycleProd (tau P lam (μ + Finsupp.single j 1)) n (KLR.size μ))).eq, mul_assoc]

/-- A list with the same entry at two positions has it twice. -/
theorem two_le_count_of_getElem {l : List I} {i : I} {b a : ℕ} (hba : b < a) (ha : a < l.length)
    (hb : l[b]'(by omega) = i) (he : l[a] = i) : l.count i ≠ 1 := by
  have h1 : i ∈ l.take a :=
    List.mem_iff_getElem.2 ⟨b, by simp; omega, by simpa using hb⟩
  have h2 : i ∈ l.drop a := List.mem_iff_getElem.2 ⟨0, by simp; omega, by simpa using he⟩
  rw [← List.take_append_drop a l, List.count_append]
  have := List.count_pos_iff.2 h1
  have := List.count_pos_iff.2 h2
  omega

/-- The recursion at a last colour in the set. -/
theorem seqGdim_snoc_of_mem {μ : I →₀ ℕ} {j : I}
    (hS : ∀ i ∈ S, (μ + Finsupp.single j 1 : I →₀ ℕ) i ≤ 1) (hj : j ∈ S) (hlam : lam 0 j = 1)
    (s : KLR.Seq μ) (t : KLR.Seq (μ + Finsupp.single j 1)) {a : ℕ} (ha : t.1[a]? = some j) :
    seqGdim P lam S (seqSnoc s j) t =
      T (cycleExponent D t.1 j a) * seqGdim P lam S s (seqErase t a ha) := by
  have hμ : μ j = 0 := by
    have := hS j hj
    simp at this
    omega
  set h := addsLastStrandLeft lam μ j
  let g := h.blackDegrees (P := P) rfl (originTriple t)
  have hext : originTriple (seqSnoc s j) = h.extend (originTriple s) :=
    Triple.ext (by simp [h.extend_val, seqSnoc])
  have hrec := modGdim_extend_of_mem h (S := S) g (originTriple s) (j := j) rfl hj hμ
    (show (2 * D.d j : ℤ) = D.dot j j by rw [show D.dot j j = D.d j * D.a j j from rfl, D.a_self]; ring)
    hS (exists_relation_eq hμ hlam t)
  rw [← hext] at hrec
  refine hrec.trans ?_
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 ha
  have huniq : ∀ b, t.1[b]? = some j → b = a := fun b hb => by
    obtain ⟨hlt', hget'⟩ := List.getElem?_eq_some_iff.1 hb
    have hc : t.1.count j = 1 := by
      rw [← Multiset.coe_count, t.2, Finsupp.count_toMultiset]
      simp [hμ]
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hba | hba
    · exact absurd hc (two_le_count_of_getElem hba hlt hget' hget)
    · exact absurd hc (two_le_count_of_getElem hba hlt' hget hget')
  have hmem := (h.sub_mem_lengths (by simp) (originTriple t) (a := a + 1) (by simpa using ha)).2
  rw [Fintype.sum_eq_single (⟨_, hmem⟩ : h.lengths (originTriple t)) fun d hd => ?_]
  · obtain ⟨b, hb, hbd⟩ := exists_position t ⟨_, hmem⟩
    obtain rfl := huniq b hb
    rw [(blackDegrees_origin (P := P) t ⟨_, hmem⟩ hbd).1, inner_originTriple t ⟨_, hmem⟩ hb hbd]
    rfl
  · obtain ⟨b, hb, hbd⟩ := exists_position t d
    obtain rfl := huniq b hb
    have := h.le_of_mem_lengths d
    exact absurd (Subtype.ext (by simp; omega)) hd

end FloerLinks.Webster.RedOrder

end
