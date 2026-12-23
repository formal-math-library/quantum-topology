import Canon.FoamCategories.Webster.Proofs.RedKLR.Crossing

/-!
# Degrees of diagrams with one crossing of red strands

The KLR algebra of the extended datum is graded, a crossing of two different red colours having
degree `0`.  The algebras of Stendhal diagrams map to it degree by degree for every order of the
red strands, so a diagram of `B̃_w`, `w` one crossing of red strands, goes to an element whose
degree is that of the diagram with the red crossing left out.  In units of `1 / D` the degree of
the diagram is `D` times this, less the pairing of the two red labels.

## Main definitions

* `FloerLinks.Webster.RedKLR.redDegreePiece`: the pieces of one degree modulo red dots.

## Main results

* `FloerLinks.Webster.RedKLR.orderEmbedding_mem_redDegreePiece`: the orders keep degrees.
* `FloerLinks.Webster.RedKLR.crossingMap_mem_redDegreePiece`: so does the map of the crossing.
* `FloerLinks.Webster.RedKLR.crossingDegree_eq`: the degree in units of `1 / D`.
* `FloerLinks.Webster.RedKLR.crossingMap_mem_redDegreePiece_of_crossingDegree`: the two
  together, the degree shifted by the pairing of the labels.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (RedAlgebra redIdeal redQuotientMap redEmbedding Realises)
open KLR KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

section Order

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {l : ℕ} (lam : Fin l → I → ℕ) (μ : I →₀ ℕ)

/-- The piece of degree `n` of the KLR algebra of the extended datum modulo red dots. -/
def redDegreePiece (n : ℤ) : Submodule k (RedAlgebra P lam μ ⧸ redIdeal P lam μ) :=
  (Canon.KLR.degreePiece (Canon.Stendhal.extParams P lam) (Canon.Stendhal.redContent μ l) n).map
    (redQuotientMap P lam μ).toLinearMap

variable {P lam μ} (w : Equiv.Perm (Fin l))

/-- Degrees add up modulo red dots. -/
theorem mul_mem_redDegreePiece {m n : ℤ} {a b : RedAlgebra P lam μ ⧸ redIdeal P lam μ}
    (ha : a ∈ redDegreePiece P lam μ m) (hb : b ∈ redDegreePiece P lam μ n) :
    a * b ∈ redDegreePiece P lam μ (m + n) := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, map_mul (redQuotientMap P lam μ) a b⟩

/-- The change to the given order changes nothing. -/
theorem orderQuotientIso_one (r : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    orderQuotientIso P lam μ 1 r = r := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) r
  refine (orderQuotientIso_mk P lam μ 1 r).trans (congrArg _ ?_)
  have hc : ∀ c, orderColour I (1 : Equiv.Perm (Fin l)) c = c := by
    rintro (c | c)
    · rfl
    · by_cases h : c < l
      · exact congrArg Sum.inr ((labelPerm_val 1 ⟨c, h⟩).trans rfl)
      · exact congrArg Sum.inr (labelPerm_of_le 1 (not_lt.1 h))
  have h : (orderIso P lam μ 1).toAlgHom = AlgHom.id k _ := Canon.KLR.algHom_ext
    (fun s => (orderIso_e P lam μ 1 s).trans (congrArg _ (Canon.KLR.Seq.ext
      ((List.map_congr_left fun c _ => hc c).trans (List.map_id _)))))
    (orderIso_x P lam μ 1) (orderIso_tau P lam μ 1)
  exact DFunLike.congr_fun h r

/-- **The orders of the red strands keep degrees.** -/
theorem orderEmbedding_mem_redDegreePiece {n : ℤ} {y : Canon.StendhalAlgebra P (lam ∘ ⇑w⁻¹) μ}
    (hy : y ∈ Canon.StendhalAlgebra.degreePiece P (lam ∘ ⇑w⁻¹) μ n) :
    orderEmbedding P lam μ w y ∈ redDegreePiece P lam μ n := by
  suffices h : (Canon.StendhalAlgebra.degreePiece P (lam ∘ ⇑w⁻¹) μ n).map
      (orderEmbedding P lam μ w) ≤ redDegreePiece P lam μ n from h ⟨y, hy, rfl⟩
  refine (Submodule.map_span_le _ _ _).2 fun r hr => ?_
  clear hy
  induction hr with
  | e z =>
    rw [orderEmbedding_e]
    exact ⟨_, Canon.KLR.e_mem_degreePiece _ _, rfl⟩
  | x a z =>
    rcases h : z.1[a]? with _ | _ | i
    · -- outside the strands
      rw [Canon.StendhalAlgebra.x_out P (lam ∘ ⇑w⁻¹) (by rw [← z.length_eq]; exact List.getElem?_eq_none_iff.1 h),
        zero_mul, map_zero]
      exact zero_mem _
    · -- a red strand
      obtain ⟨ha, hz⟩ := List.getElem?_eq_some_iff.1 h
      rw [Canon.StendhalAlgebra.x_red P (lam ∘ ⇑w⁻¹) (l₁ := z.1.take a) (l₂ := z.1.drop (a + 1))
        (by rw [← hz, ← List.drop_eq_getElem_cons ha, List.take_append_drop])
        (by rw [List.length_take]; omega), map_zero]
      exact zero_mem _
    · rw [orderEmbedding_x_mul_e]
      refine ⟨_, ?_, rfl⟩
      obtain ⟨ha, hz⟩ := List.getElem?_eq_some_iff.1 h
      have hc : (orderSeq μ w z).1[a]? = some (Sum.inl i) := by
        have hz' : z.1 = z.1.take a ++ some i :: z.1.drop (a + 1) := by
          rw [← hz, ← List.drop_eq_getElem_cons ha, List.take_append_drop]
        rw [orderSeq_val, hz', Canon.Stendhal.colours_append, List.map_append,
          List.getElem?_append_right (by simp)]
        rw [List.length_map, Canon.Stendhal.length_colours, List.length_take, Nat.min_eq_left ha.le,
          Nat.sub_self]
        simp [Canon.Stendhal.colours, orderColour]
      rw [show Canon.Stendhal.dotDegree D z.1 a = Canon.KLR.dotDegree
          (Canon.Stendhal.redDatum D (Canon.Stendhal.redValue lam)) (orderSeq μ w z).1 a by
        simp [Canon.KLR.dotDegree, Canon.Stendhal.dotDegree, h, hc, Canon.Stendhal.redDatum,
          Canon.CartanDatum.dot]]
      exact Canon.KLR.x_mul_e_mem_degreePiece (Canon.Stendhal.extParams P lam) a _
  | tau a z =>
    rcases lt_or_ge (a + 1) (Canon.KLR.size μ + l) with ha | ha
    swap
    · rw [Canon.StendhalAlgebra.tau_out P (lam ∘ ⇑w⁻¹) ha, zero_mul, map_zero]
      exact zero_mem _
    obtain ⟨l₁, l₂, p, q, hz, hl⟩ := z.exists_split₂ ha
    by_cases hpq : p = none ∧ q = none
    · obtain ⟨rfl, rfl⟩ := hpq
      rw [Canon.StendhalAlgebra.tau_red P (lam ∘ ⇑w⁻¹) hz hl, map_zero]
      exact zero_mem _
    rw [orderEmbedding_tau_mul_e _ hz hl (not_and_or.1 hpq)]
    refine ⟨_, ?_, rfl⟩
    have hs := Canon.Stendhal.Triple.toSeq_pair hz
    rw [show z.toSeq.1 = Canon.Stendhal.colours 0 z.1 from rfl] at hs
    rw [show Canon.Stendhal.crossingDegree D (lam ∘ ⇑w⁻¹) z.1 a = Canon.KLR.crossingDegree
        (Canon.Stendhal.redDatum D (Canon.Stendhal.redValue lam)) (orderSeq μ w z).1 a by
      rw [orderSeq_val, hs]
      rcases p with _ | i <;> rcases q with _ | j <;>
        simp [Canon.KLR.crossingDegree, Canon.Stendhal.crossingDegree, hz, hl,
          orderColour, Canon.Stendhal.colourOf, Canon.Stendhal.redCount, Canon.Stendhal.redDatum,
          Canon.CartanDatum.dot, redValue_labelPerm] at hpq ⊢]
    exact Canon.KLR.tau_mul_e_mem_degreePiece (Canon.Stendhal.extParams P lam) a _
  | mul _ _ h h' =>
    rw [orderEmbedding_mul]
    exact mul_mem_redDegreePiece h h'

/-- The order of the labels itself keeps degrees. -/
theorem redEmbedding_mem_redDegreePiece {n : ℤ} {y : Canon.StendhalAlgebra P lam μ}
    (hy : y ∈ Canon.StendhalAlgebra.degreePiece P lam μ n) :
    (redEmbedding P lam μ y).val ∈ redDegreePiece P lam μ n := by
  have h := orderEmbedding_mem_redDegreePiece (P := P) (lam := lam) 1 (y := y) hy
  have e : orderEmbedding P lam μ 1 y = (redEmbedding P lam μ y).val :=
    orderQuotientIso_one _
  exact e ▸ h

end Order

section Pieces

open WStendhalDiagram (stackDegree)

variable {I : Type u} {k : Type v} [CommRing k] (C : QuantumGroup.CartanDatum I)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} {lam lam' : Fin l → I → ℕ} {ν : Multiset I}

/-- The value of a list of pieces has the degree of the list, for labels that stand as the
permutation says. -/
theorem listVal_mem_grading (σ : Equiv.Perm (Fin l)) (hσ : ∀ m, lam' m = lam (σ m))
    (L : List (WStendhalDiagram.Piece lam ν)) :
    listVal Q lam' L ∈ StendhalAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam' ν
      (stackDegree C (0 : Fin l → Fin l → ℤ) σ L) := by
  induction L with
  | nil =>
    rw [listVal_nil, stackDegree, ← StendhalAlgebra.sum_idem Q lam']
    exact sum_mem fun s _ => StendhalAlgebra.idem_mem_grading Q lam' _ _ s
  | cons p L ih =>
    rw [listVal_cons, stackDegree]
    rcases p with p | p
    swap
    · rw [pieceVal_inr, zero_mul]
      exact zero_mem _
    rw [show WStendhalDiagram.Piece.redPerm (Sum.inl p : WStendhalDiagram.Piece lam ν) = 1 from rfl,
      mul_one]
    refine StendhalAlgebra.mul_mem_grading Q lam' _ _ ?_ ih
    rcases p with ⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩ <;>
      simp only [pieceVal, Sum.elim_inl, Sum.elim_inr, WStendhalDiagram.Piece.degree]
    · convert StendhalAlgebra.dot_mem_grading Q lam' _ _ a (s.relabel lam') using 2
      simp [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
    · split_ifs with h
      · exact StendhalAlgebra.cross_mem_grading Q lam' _ _ a (s.relabel lam') h
      · exact zero_mem _
    all_goals
      split_ifs with h
      swap
      · exact zero_mem _
    · convert StendhalAlgebra.up_mem_grading Q lam' C.pairing (fun i => (C.d i : ℤ)) h using 2
      simp [WStendhalDiagram.redBlackDegree, dif_pos (show (s.kappa m : ℕ) < Multiset.card ν from
        h.strand.isLt), hσ, StendhalTriple.Step.strand]
    · convert StendhalAlgebra.down_mem_grading Q lam' C.pairing (fun i => (C.d i : ℤ)) h using 2
      simp [WStendhalDiagram.redBlackDegree, dif_pos (show (s.kappa m : ℕ) < Multiset.card ν from
        h.strand.isLt), hσ, StendhalTriple.Step.strand]

end Pieces

section Crossing

open WStendhalDiagram (stackDegree pairDegree IsStack Raw toSpan)

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : Fin (l - 1)) {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- The algebra at the top keeps degrees. -/
theorem topEmbedding_mem_redDegreePiece {n : ℤ} {y : StendhalAlgebra Q lam ν}
    (hy : y ∈ StendhalAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n) :
    topEmbedding hQ lam hν y ∈ redDegreePiece hQ.toOther lam μ n :=
  redEmbedding_mem_redDegreePiece (StendhalAlgebra.toOther_mem_degreePiece hQ hν hy)

/-- The algebra at the bottom keeps degrees. -/
theorem bottomEmbedding_mem_redDegreePiece {n : ℤ}
    {y : StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν}
    (hy : y ∈ StendhalAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q
      (lam ∘ ⇑(crossingPerm i)⁻¹) ν n) :
    bottomEmbedding hQ lam i hν y ∈ redDegreePiece hQ.toOther lam μ n :=
  orderEmbedding_mem_redDegreePiece _ (StendhalAlgebra.toOther_mem_degreePiece hQ hν hy)

variable {lam i} in
/-- The crossing of the two red colours has degree `0`. -/
theorem crossingElt_mem_redDegreePiece {s : StendhalTriple lam ν} (h : IsJoined i s) :
    (crossingElt hQ lam i hν s).1 ∈ redDegreePiece hQ.toOther lam μ 0 := by
  rw [coe_crossingElt hν h]
  refine ⟨_, ?_, rfl⟩
  have e : Canon.KLR.crossingDegree (Canon.Stendhal.redDatum C.toOther
      (Canon.Stendhal.redValue lam)) (bottomSeq lam i hν s).1 (redPos s.kappa (lo i)) = 0 := by
    have h₁ := getElem?_orderSeq_redPos hν (crossingPerm i) s (lo i)
    have h₂ := getElem?_orderSeq_redPos hν (crossingPerm i) s (hi i)
    rw [redPos_hi_of_isJoined h] at h₂
    have hne : ((crossingPerm i)⁻¹ (lo i) : ℕ) ≠ ((crossingPerm i)⁻¹ (hi i) : ℕ) := fun e =>
      KLRAlgebra.lo_ne_hi i ((crossingPerm i)⁻¹.injective (Fin.ext e))
    simp only [Canon.KLR.crossingDegree, bottomSeq, h₁, h₂, Canon.CartanDatum.dot,
      Canon.Stendhal.redDatum, if_neg hne, mul_zero, neg_zero]
  rw [← e]
  exact Canon.KLR.tau_mul_e_mem_degreePiece (Canon.Stendhal.extParams hQ.toOther lam) _ _

variable {lam i} in
/-- The value of a list has its degree, the crossing of red strands not counted. -/
theorem eval_mem_redDegreePiece (L : List (WStendhalDiagram.Piece lam ν)) :
    ((crossingData hQ lam i hν).eval L).1 ∈
      redDegreePiece hQ.toOther lam μ (stackDegree C (0 : Fin l → Fin l → ℤ) 1 L) := by
  induction L with
  | nil => exact zero_mem _
  | cons p L ih =>
    rw [stackDegree]
    rcases p with p | ⟨m, s⟩
    · rw [CrossingData.eval, show WStendhalDiagram.Piece.redPerm
        (Sum.inl p : WStendhalDiagram.Piece lam ν) = 1 from rfl, mul_one]
      refine mul_mem_redDegreePiece (topEmbedding_mem_redDegreePiece hQ lam hν ?_) ih
      simpa [stackDegree] using listVal_mem_grading C Q (lam' := lam) 1 (fun _ => rfl)
        [(Sum.inl p : WStendhalDiagram.Piece lam ν)]
    · rw [CrossingData.eval]
      split_ifs with hm
      swap
      · exact zero_mem _
      subst hm
      rw [CrossingData.eltJoined]
      split_ifs with hj
      swap
      · rw [map_zero]
        exact zero_mem _
      simp only [WStendhalDiagram.Piece.degree, Sum.elim_inr, Pi.zero_apply, neg_zero, one_mul]
      rw [zero_add, ← add_zero (stackDegree C _ _ L), add_comm]
      refine mul_mem_redDegreePiece (crossingElt_mem_redDegreePiece hQ hν hj)
        (bottomEmbedding_mem_redDegreePiece hQ lam m hν (listVal_mem_grading C Q _ (fun x => ?_) L))
      show lam ((crossingPerm m)⁻¹ x) = lam (Equiv.swap (lo m) (hi m) x)
      rw [Equiv.swap_inv]

/-- **The map of the crossing keeps degrees**, the crossing of red strands not counted. -/
theorem crossingMap_mem_redDegreePiece {n : ℤ} {y : LocalWQuotient Q lam (crossingPerm i) ν}
    (hy : y ∈ (WStendhalModule.degreePiece k lam (crossingPerm i) ν
      (fun x => pairDegree C (0 : Fin l → Fin l → ℤ) x.2.2) n).map LocalWQuotient.mk) :
    (crossingMap hQ lam i hν y).1 ∈ redDegreePiece hQ.toOther lam μ n := by
  suffices h : (WStendhalModule.degreePiece k lam (crossingPerm i) ν
      (fun x => pairDegree C (0 : Fin l → Fin l → ℤ) x.2.2) n).map LocalWQuotient.mk ≤
      (redDegreePiece hQ.toOther lam μ n).comap
        ((crossingSpace hQ lam i μ).subtype ∘ₗ crossingMap hQ lam i hν) from h hy
  refine (Submodule.map_span_le _ _ _).2 ?_
  rintro _ ⟨⟨a, b, L⟩, hL, rfl⟩
  induction L using Quot.ind with
  | mk L =>
    have hraw : LocalWQuotient.mk (WStendhalModule.of (⟨a, b, Quot.mk _ L⟩ :
        WStendhalModule.Index lam (crossingPerm i) ν)) =
        rawClass Q lam ν i (Finsupp.single (a.relabel lam, L.1, b) 1) := by
      rw [rawClass, LinearMap.comp_apply, WStendhalDiagram.toSpan_of L.2.1 L.2.2]
      rfl
    rw [Submodule.mem_comap, LinearMap.comp_apply, Submodule.subtype_apply, hraw, crossingMap,
      CrossingData.lift_rawClass, CrossingData.rawEval_single]
    have h := mul_mem_redDegreePiece
      (mul_mem_redDegreePiece (topEmbedding_mem_redDegreePiece hQ lam hν
        (StendhalAlgebra.idem_mem_grading Q lam _ _ b)) (eval_mem_redDegreePiece hQ (i := i) hν L.1))
      (bottomEmbedding_mem_redDegreePiece hQ lam i hν
        (StendhalAlgebra.idem_mem_grading Q _ _ _ ((a.relabel lam).relabel _)))
    rw [zero_add, add_zero, show stackDegree C (0 : Fin l → Fin l → ℤ) 1 L.1 = n from hL,
      mul_assoc] at h
    exact h

variable [Fintype I] [DecidableEq I] (D : ℕ) [NeZero D]

/-- A list with one crossing of red strands has `D` times the degree without it, less the pairing
of the labels that end at the crossing. -/
theorem stackDegree_eq_of_one {L : List (WStendhalDiagram.Piece lam ν)}
    (hc : (L.map WStendhalDiagram.Piece.redCount).sum = 1)
    (hp : WStendhalDiagram.redPerm L = crossingPerm i) :
    stackDegree (FoamCat.Webster.scaledDatum C D) (FoamCat.Webster.redPair C D lam) 1 L =
      D * stackDegree C (0 : Fin l → Fin l → ℤ) 1 L -
        FoamCat.Webster.redPair C D lam (lo i) (hi i) := by
  have black : ∀ (σ : Equiv.Perm (Fin l)) (p : StendhalDiagram.Piece lam ν),
      WStendhalDiagram.Piece.degree (FoamCat.Webster.scaledDatum C D)
        (FoamCat.Webster.redPair C D lam) σ (Sum.inl p) =
      D * WStendhalDiagram.Piece.degree C (0 : Fin l → Fin l → ℤ) σ (Sum.inl p) :=
    fun σ p => by
    rcases p with p | p | p | p <;>
      simp only [WStendhalDiagram.Piece.degree, Sum.elim_inl, Sum.elim_inr,
        WStendhalDiagram.redBlackDegree, FoamCat.Webster.scaledDatum,
        QuantumGroup.CartanDatum.pairing, Int.cast_id] <;>
      (try split_ifs) <;> push_cast <;> ring
  induction L with
  | nil => simp at hc
  | cons p L ih =>
    simp only [stackDegree]
    rcases p with p | ⟨m, s⟩
    · rw [show WStendhalDiagram.Piece.redPerm (Sum.inl p : WStendhalDiagram.Piece lam ν) = 1
        from rfl, mul_one, black, ih (by simpa [WStendhalDiagram.Piece.redCount] using hc)
          (by simpa [WStendhalDiagram.redPerm, WStendhalDiagram.Piece.redPerm] using hp)]
      ring
    · have h0 : ∀ q ∈ L, WStendhalDiagram.Piece.redCount q = 0 := by
        have h : (L.map WStendhalDiagram.Piece.redCount).sum = 0 := by
          simpa [WStendhalDiagram.Piece.redCount] using hc
        exact fun q hq => List.sum_eq_zero_iff.1 h _ (List.mem_map_of_mem hq)
      have hv : ∀ (σ : Equiv.Perm (Fin l)),
          stackDegree (FoamCat.Webster.scaledDatum C D) (FoamCat.Webster.redPair C D lam) σ L =
            D * stackDegree C (0 : Fin l → Fin l → ℤ) σ L := by
        clear hc hp ih
        induction L with
        | nil => simp [stackDegree]
        | cons q L ih =>
          intro σ
          rcases q with q | q
          · simp only [stackDegree]
            rw [black, ih fun r hr => h0 r (List.mem_cons_of_mem _ hr)]
            ring
          · exact absurd (h0 _ (List.mem_cons_self ..)) Nat.one_ne_zero
      obtain rfl : m = i := by
        rw [WStendhalDiagram.redPerm, List.map_cons, List.prod_cons,
          List.prod_eq_one (l := L.map _) fun x hx => ?_, mul_one] at hp
        · have h2 := DFunLike.congr_fun hp (lo m)
          have h3 : ((hi m : Fin l) : ℕ) = (lo m : ℕ) + 1 := rfl
          have h4 : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
          simp only [crossingPerm, WStendhalDiagram.Piece.redPerm, Sum.elim_inr,
            Equiv.swap_apply_left] at h2
          rw [Equiv.swap_apply_def] at h2
          refine Fin.ext ?_
          show (lo m : ℕ) = (lo i : ℕ)
          split_ifs at h2 <;> simp only [Fin.ext_iff] at * <;> omega
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          rcases q with q | q
          · rfl
          · exact absurd (h0 _ hq) Nat.one_ne_zero
      rw [hv]
      simp only [WStendhalDiagram.Piece.degree, Sum.elim_inr, Equiv.Perm.one_apply, Pi.zero_apply]
      ring

/-- **The degree of a diagram in units of `1 / D`.** -/
theorem crossingDegree_eq {s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν}
    {t : StendhalTriple lam ν} (x : WStendhalDiagram lam (crossingPerm i) s t) :
    FoamCat.Webster.crossingDegree C D lam i x =
      D * pairDegree C (0 : Fin l → Fin l → ℤ) x -
        FoamCat.Webster.redPair C D lam (lo i) (hi i) := by
  induction x using Quot.ind with
  | mk L =>
    exact stackDegree_eq_of_one lam i D
      (L.2.2.2.trans (FoamCat.Webster.inversions_swap_lo_hi i)) (L.2.2.1.trans (Equiv.swap_inv _ _))

/-- **The map of the crossing keeps degrees, shifted by the pairing of the two red labels.** -/
theorem crossingMap_mem_redDegreePiece_of_crossingDegree {n : ℤ}
    {y : LocalWQuotient Q lam (crossingPerm i) ν}
    (hy : y ∈ (WStendhalModule.degreePiece k lam (crossingPerm i) ν
      (fun x => FoamCat.Webster.crossingDegree C D lam i x.2.2)
      (D * n - FoamCat.Webster.redPair C D lam (lo i) (hi i))).map LocalWQuotient.mk) :
    (crossingMap hQ lam i hν y).1 ∈ redDegreePiece hQ.toOther lam μ n := by
  refine crossingMap_mem_redDegreePiece hQ lam i hν (Submodule.map_mono ?_ hy)
  refine Submodule.span_mono (Set.image_mono fun x hx => ?_)
  have h := (crossingDegree_eq lam i D x.2.2).symm.trans hx
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne D)) (sub_left_inj.1 h)

end Crossing

end FloerLinks.Webster.RedKLR
