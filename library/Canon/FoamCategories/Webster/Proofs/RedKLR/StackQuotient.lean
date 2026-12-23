/-
Values of diagrams with crossing red strands and the relations between them.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.StackValue
import Canon.FoamCategories.Webster.Proofs.RedKLR.Violated
import Canon.Lemmas.FloerLinks.Webster.BraidingCompose

/-!
# Relations between diagrams with crossing red strands in the extended KLR algebra

Read in the KLR algebra of the extended datum modulo red dots, the two sides of a relation of
Stendhal diagrams at any height and those of a move through the crossing points of red strands
agree, and a violated diagram factors through a sequence with a black colour in front.

## Main statements

* `FloerLinks.Webster.RedKLR.spanVal_localRelationSpan`: local relations have value zero.
* `FloerLinks.Webster.RedKLR.spanVal_violated`: violated diagrams begin with a black colour.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit redEmbedding Realises
  colours)
open KLR KLR.StendhalTriple
open KLR.WStendhalDiagram (IsStack IsReducedFor Raw redPerm redCross genPieces rawWord rawGen
  prepend toSpan CrossingMove IsViolatedStack)
open KLR.StendhalAlgebra (Gen genTop genBottom)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ} {lam' : Fin l → I → ℕ} {ν : Multiset I} {k : Type v} [Field k]

/-- The lists of a combination that are reduced under the pieces `U`. -/
def reducedPart (w : Equiv.Perm (Fin l)) (U : List (WStendhalDiagram.Piece lam' ν)) :
    (Raw lam' ν →₀ k) →ₗ[k] Raw lam' ν →₀ k :=
  Finsupp.linearCombination k fun x =>
    if IsReducedFor w (U ++ x.2.1) then Finsupp.single x 1 else 0

variable {w : Equiv.Perm (Fin l)} {U : List (WStendhalDiagram.Piece lam' ν)}

/-- The value on a list. -/
theorem reducedPart_single (x : Raw lam' ν) :
    reducedPart (k := k) w U (Finsupp.single x 1) =
      if IsReducedFor w (U ++ x.2.1) then Finsupp.single x 1 else 0 :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- Lists of pieces of Stendhal diagrams do not count for reducedness. -/
theorem isReducedFor_append_black (V : List (StendhalDiagram.Piece lam' ν))
    (L : List (WStendhalDiagram.Piece lam' ν)) :
    IsReducedFor w (U ++ (V.map Sum.inl ++ L)) ↔ IsReducedFor w (U ++ L) := by
  simp only [IsReducedFor, WStendhalDiagram.redPerm_append, WStendhalDiagram.redPerm_map_inl,
    one_mul, List.map_append, List.sum_append, WStendhalDiagram.sum_redCount_map_inl, zero_add]

/-- Words of generating diagrams keep what is reduced. -/
theorem reducedPart_rawWord {lam'' : Fin l → I → ℕ} (p : FreeAlgebra k (Gen lam'' ν))
    (y : Raw lam' ν →₀ k) :
    reducedPart w U (rawWord p y) = rawWord p (reducedPart w U y) := by
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g =>
    refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
      (f := reducedPart w U ∘ₗ rawWord (FreeAlgebra.ι k g))
      (g := rawWord (FreeAlgebra.ι k g) ∘ₗ reducedPart w U) fun ⟨a, L, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, reducedPart_single]
    rw [rawWord, FreeAlgebra.lift_ι_apply, apply_ite (rawGen g), map_zero, rawGen,
      Finsupp.linearCombination_single, one_smul]
    by_cases h : b = (genBottom g).relabel lam'
    · rw [if_pos h, reducedPart_single, if_congr (isReducedFor_append_black _ L) rfl rfl]
    · rw [if_neg h, map_zero, ite_self]
  | mul p q hp hq => simp only [map_mul, Module.End.mul_apply, hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- What lists put below the pieces give. -/
theorem reducedPart_prepend (u : List (WStendhalDiagram.Piece lam' ν))
    (t : StendhalTriple lam' ν) (y : Raw lam' ν →₀ k) :
    reducedPart w [] (prepend u t y) = prepend u t (reducedPart w u y) := by
  refine LinearMap.congr_fun (WStendhalDiagram.raw_ext (f := reducedPart w [] ∘ₗ prepend u t)
    (g := prepend u t ∘ₗ reducedPart w u) fun ⟨a, L, b⟩ => ?_) y
  simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul,
    reducedPart_single]
  by_cases h : IsStack u b t
  · rw [if_pos h, reducedPart_single, List.nil_append]
    split_ifs with h'
    · rw [Finsupp.linearCombination_single, one_smul, if_pos h]
    · rw [map_zero]
  · rw [if_neg h, map_zero]
    split_ifs
    · rw [Finsupp.linearCombination_single, one_smul, if_neg h]
    · rw [map_zero]

/-- Where the black strand is to the right of two joined red strands they are joined, and so where
it is to their left. -/
theorem isJoined_iff_of_steps {m : Fin (l - 1)} {s u t : StendhalTriple lam' ν}
    (h₁ : s.Step (hi m) u) (h₂ : u.Step (lo m) t) :
    s.kappa (lo m) = s.kappa (hi m) ↔ t.kappa (lo m) = t.kappa (hi m) := by
  have e1 := congrArg Fin.val (h₁.2.2 _ (KLRAlgebra.lo_ne_hi m))
  have e2 := congrArg Fin.val (h₂.2.2 _ (KLRAlgebra.lo_ne_hi m).symm)
  have e3 := h₁.2.1
  have e4 := h₂.2.1
  constructor <;> intro h <;> have e := congrArg Fin.val h <;> apply Fin.ext <;> omega

/-- The two sides of a move through crossing points have the same ends. -/
theorem isStack_crossingMove_iff {p q : List (WStendhalDiagram.Piece lam' ν)}
    (h : CrossingMove p q) {a d : StendhalTriple lam' ν} : IsStack p a d ↔ IsStack q a d := by
  rcases h with ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, s, u, t, h1, h2, rfl, rfl⟩ |
    ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, -, e, e', rfl, rfl⟩
  · constructor
    · rintro ⟨-, rfl, -, -, hr, -, rfl⟩
      exact ⟨(isJoined_iff_of_steps h1 h2).1 hr, rfl, h2, rfl, h1, rfl, rfl⟩
    · rintro ⟨hr, rfl, -, -, -, -, rfl⟩
      exact ⟨h2, rfl, h1, rfl, (isJoined_iff_of_steps h1 h2).2 hr, rfl, rfl⟩
  · constructor
    · rintro ⟨-, rfl, -, -, hr, -, rfl⟩
      exact ⟨(isJoined_iff_of_steps h1 h2).2 hr, rfl, h1, rfl, h2, rfl, rfl⟩
    · rintro ⟨hr, rfl, -, -, -, -, rfl⟩
      exact ⟨h1, rfl, h2, rfl, (isJoined_iff_of_steps h1 h2).1 hr, rfl, rfl⟩
  · constructor
    · rintro ⟨-, rfl, hr, -, -, -, rfl⟩
      exact ⟨h1, rfl, (isJoined_iff_of_steps h1 h2).2 hr, rfl, h1, rfl, rfl⟩
    · rintro ⟨-, rfl, hr, -, -, -, rfl⟩
      exact ⟨h2, rfl, (isJoined_iff_of_steps h1 h2).1 hr, rfl, h2, rfl, rfl⟩
  · constructor <;> rintro ⟨-, rfl, -, -, -, -, rfl⟩ <;>
      first | exact ⟨e', rfl, e, rfl, e', rfl, rfl⟩ | exact ⟨e, rfl, e', rfl, e, rfl, rfl⟩

/-- The two sides of a move through crossing points make the same permutation with as many
crossings. -/
theorem redPerm_crossingMove {p q : List (WStendhalDiagram.Piece lam' ν)}
    (h : CrossingMove p q) : redPerm p = redPerm q ∧
      (p.map WStendhalDiagram.Piece.redCount).sum =
        (q.map WStendhalDiagram.Piece.redCount).sum := by
  rcases h with ⟨m, s, u, t, -, -, rfl, rfl⟩ | ⟨m, s, u, t, -, -, rfl, rfl⟩ |
    ⟨m, s, u, t, -, -, rfl, rfl⟩ | ⟨m, m', s, e, -, -, rfl, rfl⟩
  rotate_left 3
  · refine ⟨?_, rfl⟩
    simp only [redPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      redCross, WStendhalDiagram.Piece.redPerm, Sum.elim_inr, ← e]
    have n1 : lo m ≠ hi m' := fun h => by
      have := congrArg Fin.val h; have := congrArg Fin.val e
      simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at *; omega
    have n3 : hi m' ≠ hi m := fun h => by
      have := congrArg Fin.val h; have := congrArg Fin.val e
      simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at *; omega
    rw [← mul_assoc, ← mul_assoc, Equiv.swap_mul_swap_mul_swap (KLRAlgebra.lo_ne_hi m) n1,
      Equiv.swap_comm (lo m), Equiv.swap_comm (hi m) (hi m'),
      Equiv.swap_mul_swap_mul_swap n3 n1.symm, Equiv.swap_comm]
  all_goals simp [redPerm, redCross, WStendhalDiagram.Piece.redPerm,
    WStendhalDiagram.Piece.redCount, StendhalDiagram.left, StendhalDiagram.right]

/-- Exchanging the two sides of a move keeps reducedness. -/
theorem isReducedFor_crossingMove_iff {p q : List (WStendhalDiagram.Piece lam' ν)}
    (h : CrossingMove p q) (u D : List (WStendhalDiagram.Piece lam' ν)) :
    IsReducedFor w (u ++ p ++ D) ↔ IsReducedFor w (u ++ q ++ D) := by
  simp only [IsReducedFor, WStendhalDiagram.redPerm_append, (redPerm_crossingMove h).1,
    List.map_append, List.sum_append, (redPerm_crossingMove h).2]

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (lam : Fin l → I → ℕ) {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (π : Equiv.Perm (Fin l))

/-- The two sides of a move through crossing points have the same value. -/
theorem stackVal_crossingMove {p q : List (WStendhalDiagram.Piece lam' ν)}
    (h : CrossingMove p q) {a d : StendhalTriple lam' ν} (hp : IsStack p a d) :
    stackVal hν hQ.toOther lam π p d = stackVal hν hQ.toOther lam π q d := by
  rw [stackVal, stackVal, e_mul_stackWord hν hQ.toOther lam π hp,
    e_mul_stackWord hν hQ.toOther lam π ((isStack_crossingMove_iff h).1 hp)]
  rw [← (redPerm_crossingMove h).1]
  generalize (redPerm p)⁻¹ * π = π'
  refine congrArg (redQuotientMap hQ.toOther lam μ) ?_
  rcases h with ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, s, u, t, h1, h2, rfl, rfl⟩ |
    ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, e, j1, j2, rfl, rfl⟩
  all_goals
    simp only [stackWord_cons, stackWord_nil, mul_one, pieceWord, redCross, StendhalDiagram.left,
      StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr, ← mul_assoc]
  · obtain ⟨-, -, -, -, hr, -, ha⟩ := hp
    rw [show a = s from ha]
    obtain ⟨e1, e2, e3, -⟩ := slide_positions h1 h2 hr
    rw [e1, e2, e3]
    have hb : (orderSeq μ π' (s.toTriple hν)).1[redPos s.kappa (lo m) + 2]? =
        some (Sum.inl (s.seq h1.strand)) := by
      rw [show redPos s.kappa (lo m) + 2 = blackPos s.kappa h1.strand by
        rw [h1.blackPos_strand]; omega]
      exact getElem?_orderSeq_blackPos hν π' s h1.strand
    exact tau_braid_mul_e (getElem?_orderSeq_redPos hν π' _ (lo m)) hb Sum.inr_ne_inl
  · obtain ⟨-, -, -, -, hr, -, ha⟩ := hp
    rw [show a = t from ha]
    have hs := (isJoined_iff_of_steps h1 h2).2 hr
    obtain ⟨e1, e2, e3, -⟩ := slide_positions h1 h2 hs
    have e5 : redPos t.kappa (hi m) = redPos s.kappa (lo m) + 2 := by
      rw [redPos_hi_of_isJoined (show IsJoined m t from hr), e3]
    rw [e1, e2, e3]
    have hb : (orderSeq μ π' (t.toTriple hν)).1[redPos s.kappa (lo m)]? =
        some (Sum.inl (u.seq h2.strand)) := by
      rw [show redPos s.kappa (lo m) = blackPos t.kappa h2.strand by
        rw [h2.blackPos_strand_target, e1]]
      exact (getElem?_orderSeq_blackPos hν π' t h2.strand).trans (by rw [h2.seq_eq])
    exact (tau_braid_mul_e hb (e5 ▸ getElem?_orderSeq_redPos hν π' _ (hi m))
      Sum.inl_ne_inr).symm
  · obtain ⟨-, -, hr, -, -, -, ha⟩ := hp
    rw [show a = u from ha]
    have hs := (isJoined_iff_of_steps h1 h2).2 hr
    obtain ⟨e1, e2, e3, e4⟩ := slide_positions h1 h2 hs
    rw [e1, e2, e3]
    exact tau_braid_mul_e (e1 ▸ getElem?_orderSeq_redPos hν π' u (lo m))
      (e4 ▸ getElem?_orderSeq_redPos hν π' u (hi m)) fun ec => by
        have h0 := (π')⁻¹.injective (Fin.val_injective (Sum.inr_injective ec))
        exact KLRAlgebra.lo_ne_hi m h0
  · obtain ⟨-, -, -, -, -, -, ha⟩ := hp
    rw [show a = s from ha]
    have e5 := redPos_hi_of_isJoined (show IsJoined m s from j1)
    have e6 := redPos_hi_of_isJoined (show IsJoined m' s from j2)
    rw [← e] at e6 ⊢
    rw [e5]
    refine tau_braid_mul_e (getElem?_orderSeq_redPos hν π' s (lo m))
      (show _ from (congrArg (_[·]?) (e5 ▸ e6).symm).trans
        (getElem?_orderSeq_redPos hν π' s (hi m'))) fun ec => ?_
    have h0 := (π')⁻¹.injective (Fin.val_injective (Sum.inr_injective ec))
    have := congrArg Fin.val h0
    have := congrArg Fin.val e
    simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at *
    omega

/-- The value of the diagram of a combination of lists is that of its reduced lists. -/
theorem spanVal_toSpan (y : Raw lam' ν →₀ k) :
    spanVal hQ lam lam' hν π w (toSpan w y) =
      rawVal hQ lam hν π (reducedPart w [] y) := by
  refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
    (f := spanVal hQ lam lam' hν π w ∘ₗ toSpan w)
    (g := rawVal hQ lam hν π ∘ₗ reducedPart w []) fun x => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, spanVal_toSpan_single, reducedPart_single,
    List.nil_append, apply_ite (rawVal hQ lam hν π), map_zero]

/-- Related words of generating diagrams have the same values over lists. -/
theorem rawVal_rawWord_of_rel {lam'' : Fin l → I → ℕ} (e : lam'' = lam ∘ ⇑π⁻¹)
    {p q : FreeAlgebra k (Gen lam'' ν)} (h : StendhalAlgebra.Rel Q lam'' ν p q)
    (y : Raw lam' ν →₀ k) :
    rawVal hQ lam hν π (rawWord p y) = rawVal hQ lam hν π (rawWord q y) := by
  subst e
  rw [rawVal_rawWord, rawVal_rawWord,
    show StendhalAlgebra.mk Q _ p = StendhalAlgebra.mk Q _ q from
      RingQuot.mkAlgHom_rel k h]

/-- **Local relations have value zero.** -/
theorem spanVal_localRelationSpan {x : WStendhalModule k (lam ∘ ⇑π⁻¹) w ν}
    (hx : x ∈ WStendhalDiagram.localRelationSpan Q (lam ∘ ⇑π⁻¹) w ν) :
    spanVal hQ lam (lam ∘ ⇑π⁻¹) hν π w x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (spanVal hQ lam (lam ∘ ⇑π⁻¹) hν π w))).2 ?_ hx
  rintro _ (⟨u, t, z, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩) <;>
    rw [SetLike.mem_coe, LinearMap.mem_ker, spanVal_toSpan]
  · rw [reducedPart_prepend, LinearMap.sub_apply, map_sub, reducedPart_rawWord,
      reducedPart_rawWord, rawVal_prepend, map_sub]
    rw [rawVal_rawWord_of_rel hQ lam hν _ ?_ h, sub_self, mul_zero]
    rw [mul_inv_rev, inv_inv]
    rfl
  · rw [map_sub, reducedPart_single, reducedPart_single, List.nil_append, List.nil_append,
      if_congr (isReducedFor_crossingMove_iff h u D) rfl rfl]
    split_ifs with hr
    swap
    · simp
    rw [map_sub, rawVal_single, rawVal_single]
    have key : ∀ {p' q' : List (WStendhalDiagram.Piece (lam ∘ ⇑π⁻¹) ν)},
        CrossingMove p q → (p' = p ∧ q' = q ∨ p' = q ∧ q' = p) →
        IsStack (u ++ p' ++ D) s t → IsStack (u ++ q' ++ D) s t ∧
          stackVal hν hQ.toOther lam π (u ++ p' ++ D) t =
            stackVal hν hQ.toOther lam π (u ++ q' ++ D) t := by
      intro p' q' h hpq hs
      obtain ⟨c, hup, hD⟩ := IsStack.split hs
      obtain ⟨d, hu, hp⟩ := IsStack.split hup
      have hperm : redPerm p' = redPerm q' := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (redPerm_crossingMove h).1
        · exact (redPerm_crossingMove h).1.symm
      have hq : IsStack q' c d ∧ stackVal hν hQ.toOther lam ((redPerm u)⁻¹ * π) p' d =
          stackVal hν hQ.toOther lam ((redPerm u)⁻¹ * π) q' d := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(isStack_crossingMove_iff h).1 hp, stackVal_crossingMove hQ lam hν _ h hp⟩
        · have hp' := (isStack_crossingMove_iff h).2 hp
          exact ⟨hp', (stackVal_crossingMove hQ lam hν _ h hp').symm⟩
      refine ⟨(hu.append hq.1).append hD, ?_⟩
      rw [stackVal_append hν _ _ π (hu.append hp), stackVal_append hν _ _ π hu,
        stackVal_append hν _ _ π (hu.append hq.1), stackVal_append hν _ _ π hu, hq.2,
        WStendhalDiagram.redPerm_append, WStendhalDiagram.redPerm_append, hperm]
    by_cases hp : IsStack (u ++ p ++ D) s t
    · obtain ⟨hq, e⟩ := key h (.inl ⟨rfl, rfl⟩) hp
      rw [if_pos hp, if_pos hq, e, sub_self]
    · rw [if_neg hp, if_neg fun hq => hp (key h (.inr ⟨rfl, rfl⟩) hq).1, sub_self]

/-- A violated idempotent lies in what begins with a black colour, in every order. -/
theorem orderIdem_mem_blackFirstImage {s : StendhalTriple lam' ν} (hs : s.IsViolated) :
    redQuotientMap hQ.toOther lam μ (Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther lam)
        (orderSeq μ π (s.toTriple hν))) ∈ blackFirstImage hQ.toOther lam μ := by
  obtain ⟨c, L, hL⟩ := exists_orderSeq_eq_inl_cons π
    ((TensorProductAlgebra.isViolated_toTriple hν s).2 hs)
  exact ⟨_, Submodule.subset_span ⟨1, 1, _, c, L, hL, (by rw [one_mul, mul_one])⟩, rfl⟩

/-- A stack through a violated triple has its value in what begins with a black colour. -/
theorem stackVal_mem_blackFirstImage {L : List (WStendhalDiagram.Piece lam' ν)}
    {a b : StendhalTriple lam' ν} (hL : IsStack L a b) (hv : IsViolatedStack a L) :
    stackVal hν hQ.toOther lam π L b ∈ blackFirstImage hQ.toOther lam μ := by
  rcases hv with hv | ⟨p, hp, hv⟩
  · rw [stackVal, e_mul_stackWord hν hQ.toOther lam π hL, map_mul]
    exact mul_left_mem_blackFirstImage (orderIdem_mem_blackFirstImage hQ lam hν _ hv) _
  · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hp
    obtain ⟨c, h1, -, rfl, -⟩ := IsStack.split hL
    rw [stackVal_append hν _ _ π h1]
    refine mul_left_mem_blackFirstImage ?_ _
    rw [stackVal, map_mul]
    exact mul_right_mem_blackFirstImage (orderIdem_mem_blackFirstImage hQ lam hν _ hv) _

/-- **Violated diagrams begin with a black colour.** -/
theorem spanVal_violated {x : WStendhalModule k lam' w ν}
    (hx : x ∈ WStendhalDiagram.violatedSubmodule k lam' w ν) :
    spanVal hQ lam lam' hν π w x ∈ blackFirstImage hQ.toOther lam μ := by
  refine (Submodule.span_le (p := (blackFirstImage hQ.toOther lam μ).comap
    (spanVal hQ lam lam' hν π w))).2 ?_ hx
  rintro _ ⟨s, t, L, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, spanVal_toSpan, reducedPart_single]
  split_ifs
  · rw [rawVal_single]
    split_ifs with hL
    · exact stackVal_mem_blackFirstImage hQ lam hν π hL hv
    · exact zero_mem _
  · rw [map_zero]
    exact zero_mem _

end FloerLinks.Webster.RedKLR

end
