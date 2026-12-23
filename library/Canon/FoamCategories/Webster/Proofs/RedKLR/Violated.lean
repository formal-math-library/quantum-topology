import Canon.FoamCategories.Webster.Proofs.RedKLR.Injective
import Canon.FoamCategories.Webster.Proofs.RedKLR.Surjective
import Canon.Lemmas.KLR.BraidingBimoduleActions

/-!
# Violated diagrams with one crossing of red strands

The map of the crossing sends the violated diagrams of `B̃_w` exactly to those diagrams between
the two orders that factor through a colour sequence with a black colour in front.

## Main definitions

* `FloerLinks.Webster.RedKLR.blackFirstImage`: what begins with a black colour, modulo red dots.

## Main statements

* `FloerLinks.Webster.RedKLR.crossingMap_mem_blackFirstImage`: violated diagrams go there.
* `FloerLinks.Webster.RedKLR.map_violated_crossingMap`: and onto what lies between the orders.
* `FloerLinks.Webster.RedKLR.crossingMap_mem_blackFirstImage_iff`: nothing else goes there.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit extParams redContent colours
  colourOf redCount blackFirst toSeq_mul_toSeq_mem mem_embeddedImage)
open Canon.KLR (crossingWord wordSeq)
open KLR KLR.StendhalTriple KLR.StendhalAlgebra
open KLR.WStendhalDiagram (toSpan IsViolatedStack)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

section Image

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {l : ℕ} (lam : Fin l → I → ℕ) (μ : I →₀ ℕ)

/-- What factors through a sequence with a black colour in front, modulo red dots. -/
def blackFirstImage : Submodule k (RedAlgebra P lam μ ⧸ redIdeal P lam μ) :=
  (blackFirst P lam μ).map (redQuotientMap P lam μ).toLinearMap

variable {P lam μ}

/-- It is an ideal. -/
theorem mul_mul_mem_blackFirstImage {y : RedAlgebra P lam μ ⧸ redIdeal P lam μ}
    (hy : y ∈ blackFirstImage P lam μ) (a b : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    a * y * b ∈ blackFirstImage P lam μ := by
  obtain ⟨r, hr, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) b
  exact ⟨a * r * b, Canon.Stendhal.mul_mul_mem_blackFirst hr a b,
    by rw [AlgHom.toLinearMap_apply, map_mul, map_mul]; rfl⟩

/-- It is stable on the left. -/
theorem mul_left_mem_blackFirstImage {y : RedAlgebra P lam μ ⧸ redIdeal P lam μ}
    (hy : y ∈ blackFirstImage P lam μ) (a : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    a * y ∈ blackFirstImage P lam μ := by
  simpa only [mul_one] using mul_mul_mem_blackFirstImage hy a 1

/-- It is stable on the right. -/
theorem mul_right_mem_blackFirstImage {y : RedAlgebra P lam μ ⧸ redIdeal P lam μ}
    (hy : y ∈ blackFirstImage P lam μ) (b : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    y * b ∈ blackFirstImage P lam μ := by
  simpa only [one_mul] using mul_mul_mem_blackFirstImage hy 1 b

/-- The sequence of a violated triple has a black colour in front, in every order. -/
theorem exists_orderSeq_eq_inl_cons (w : Equiv.Perm (Fin l)) {z : Triple μ l}
    (hz : z.IsViolated) : ∃ c L, (orderSeq μ w z).1 = Sum.inl c :: L := by
  obtain ⟨c, L, hL⟩ := hz
  exact ⟨c, (colours 0 L).map (orderColour I w), by rw [orderSeq_val, hL]; rfl⟩

end Image

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {hQ : IsParameterPolynomials C Q} {l : ℕ}
  {lam : Fin l → I → ℕ} {i : Fin (l - 1)} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- A violated idempotent at the top lands there. -/
theorem topEmbedding_idem_mem_blackFirstImage {s : StendhalTriple lam ν} (hs : s.IsViolated) :
    topEmbedding hQ lam hν (idem Q lam s) ∈ blackFirstImage hQ.toOther lam μ := by
  obtain ⟨c, L, hL⟩ := (TensorProductAlgebra.isViolated_toTriple hν s).2 hs
  rw [topEmbedding_idem]
  exact ⟨_, Submodule.subset_span ⟨1, 1, (s.toTriple hν).toSeq, c, colours 0 L,
    (show colours 0 (s.toTriple hν).1 = _ by rw [hL]; rfl), (by rw [one_mul, mul_one])⟩, rfl⟩

/-- A violated idempotent at the bottom lands there. -/
theorem bottomEmbedding_idem_mem_blackFirstImage {s : StendhalTriple lam ν} (hs : s.IsViolated) :
    bottomEmbedding hQ lam i hν (idem Q _ (s.relabel _)) ∈
      blackFirstImage hQ.toOther lam μ := by
  obtain ⟨c, L, hL⟩ := exists_orderSeq_eq_inl_cons (crossingPerm i)
    ((TensorProductAlgebra.isViolated_toTriple hν s).2 hs)
  rw [bottomEmbedding_idem]
  exact ⟨_, Submodule.subset_span ⟨1, 1, _, c, L, hL, (by rw [one_mul, mul_one])⟩, rfl⟩

/-- Pieces below the crossing with a violated triple among them land there. -/
theorem bottomEmbedding_listVal_mem_blackFirstImage
    {L : List (WStendhalDiagram.Piece lam ν)} (h : ∃ p ∈ L, p.top.IsViolated) :
    bottomEmbedding hQ lam i hν (listVal Q _ L) ∈ blackFirstImage hQ.toOther lam μ := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    obtain ⟨q, hq, hv⟩ := h
    rw [listVal_cons, bottomEmbedding_mul]
    rcases List.mem_cons.1 hq with rfl | hq
    · refine mul_right_mem_blackFirstImage ?_ _
      rw [← (pieceVal_eq (μ := lam ∘ ⇑(crossingPerm i)⁻¹) Q q).1, bottomEmbedding_mul]
      exact mul_right_mem_blackFirstImage (bottomEmbedding_idem_mem_blackFirstImage hν hv) _
    · exact mul_left_mem_blackFirstImage (ih ⟨q, hq, hv⟩) _

/-- A list with a violated triple among its pieces has its value there. -/
theorem eval_mem_blackFirstImage {L : List (WStendhalDiagram.Piece lam ν)}
    (h : ∃ p ∈ L, p.top.IsViolated) :
    ((crossingData hQ lam i hν).eval L).1 ∈ blackFirstImage hQ.toOther lam μ := by
  induction L with
  | nil => exact zero_mem _
  | cons p L ih =>
    obtain ⟨q, hq, hv⟩ := h
    rcases p with p | ⟨m, s⟩
    · show topEmbedding hQ lam hν (pieceVal Q lam (Sum.inl p)) *
        ((crossingData hQ lam i hν).eval L).1 ∈ _
      rcases List.mem_cons.1 hq with rfl | hq
      · refine mul_right_mem_blackFirstImage ?_ _
        rw [← (pieceVal_eq (μ := lam) Q (Sum.inl p : WStendhalDiagram.Piece lam ν)).1,
          topEmbedding_mul]
        exact mul_right_mem_blackFirstImage (topEmbedding_idem_mem_blackFirstImage hν hv) _
      · exact mul_left_mem_blackFirstImage (ih ⟨q, hq, hv⟩) _
    · rw [CrossingData.eval]
      split_ifs
      swap
      · exact zero_mem _
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [← CrossingData.top_idem_eltJoined]
        show topEmbedding hQ lam hν (idem Q lam s) * _ * _ ∈ _
        exact mul_right_mem_blackFirstImage
          (mul_right_mem_blackFirstImage (topEmbedding_idem_mem_blackFirstImage hν hv) _) _
      · show _ * bottomEmbedding hQ lam i hν (listVal Q _ L) ∈ _
        exact mul_left_mem_blackFirstImage
          (bottomEmbedding_listVal_mem_blackFirstImage hν ⟨q, hq, hv⟩) _

/-- **Violated diagrams go to what begins with a black colour.** -/
theorem crossingMap_mem_blackFirstImage {y : LocalWQuotient Q lam (crossingPerm i) ν}
    (hy : y ∈ LocalWQuotient.violated Q lam (crossingPerm i) ν) :
    (crossingMap hQ lam i hν y).1 ∈ blackFirstImage hQ.toOther lam μ := by
  suffices h : LocalWQuotient.violated Q lam (crossingPerm i) ν ≤
      (blackFirstImage hQ.toOther lam μ).comap
        ((crossingSpace hQ lam i μ).subtype ∘ₗ crossingMap hQ lam i hν) from h hy
  refine (Submodule.map_span_le _ _ _).2 ?_
  rintro _ ⟨s, t, L, hv, rfl⟩
  rw [Submodule.mem_comap, LinearMap.comp_apply, Submodule.subtype_apply,
    show LocalWQuotient.mk (toSpan (crossingPerm i) (Finsupp.single (s, L, t) (1 : k))) =
      rawClass Q lam ν i (Finsupp.single (s, L, t) 1) from rfl,
    crossingMap, CrossingData.lift_rawClass, CrossingData.rawEval_single]
  show topEmbedding hQ lam hν (idem Q lam t) * (((crossingData hQ lam i hν).eval L).1 *
    bottomEmbedding hQ lam i hν (idem Q _ (s.relabel _))) ∈ _
  refine mul_left_mem_blackFirstImage ?_ _
  rcases hv with hv | hv
  · exact mul_left_mem_blackFirstImage (bottomEmbedding_idem_mem_blackFirstImage hν hv) _
  · exact mul_right_mem_blackFirstImage (eval_mem_blackFirstImage hν hv) _

/-- A violated idempotent at the bottom sends `B̃_w` into the violated diagrams. -/
theorem bottomAction_idem_mem_violated
    {s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν} (hs : s.IsViolated)
    (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν (idem Q _ s)).unop y ∈
      LocalWQuotient.violated Q lam (crossingPerm i) ν := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨_, BraidingBimodule.bottom_idem_mem s hs y, (LocalWQuotient.bottomAction_mk _ y).symm⟩

variable (hQ lam i) in
/-- The values of the violated diagrams. -/
abbrev violatedValues : Submodule k (RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) :=
  (LocalWQuotient.violated Q lam (crossingPerm i) ν).map
    ((crossingSpace hQ lam i μ).subtype ∘ₗ crossingMap hQ lam i hν)

/-- Diagrams between the orders through a black colour in front come from violated diagrams. -/
theorem toSeq_mul_e_mul_orderSeq_mem {f : Canon.KLR.Seq (redContent μ l)} {c : I}
    {L : List (I ⊕ ℕ)} (hf : f.1 = Sum.inl c :: L) (a b : RedAlgebra hQ.toOther lam μ)
    (w z : Triple μ l) :
    redQuotientMap hQ.toOther lam μ (Canon.KLR.e (extParams hQ.toOther lam) w.toSeq * a *
        Canon.KLR.e (extParams hQ.toOther lam) f * b *
        Canon.KLR.e (extParams hQ.toOther lam) (orderSeq μ (crossingPerm i) z)) ∈
      violatedValues hQ lam i hν := by
  set P := extParams hQ.toOther lam
  set τ := Canon.KLR.tau P (redContent μ l)
  obtain ⟨N, hN⟩ : ∃ N, Canon.KLR.size (redContent μ l) = N + 1 := by
    have := f.length_eq
    rw [hf] at this
    exact ⟨L.length, this.symm⟩
  have hrev := (Canon.KLR.isCrossingFamily P (redContent μ l)).reverse (N - 1)
  have hb : b ∈ Canon.IsCrossingFamily.cycleSpan (Canon.KLR.dotAlgebra P _)
      (Canon.IsCrossingFamily.reverseFamily τ (N - 1)) N N := by
    refine Canon.IsCrossingFamily.span_succ_le hrev N ?_
    have htop : Canon.IsCrossingFamily.strandSpan (Canon.KLR.dotAlgebra P _)
        (Canon.IsCrossingFamily.reverseFamily τ (N - 1)) (N + 1) = ⊤ := by
      rw [eq_top_iff, ← Canon.KLR.strandAlgebra_eq_top P, hN, Canon.KLR.strandAlgebra,
        Algebra.adjoin_le_iff]
      rintro y ((⟨p, rfl⟩ | ⟨s, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact Canon.IsCrossingFamily.le_strandSpan _ (Canon.KLR.x_mem_dotAlgebra P p)
      · exact Canon.IsCrossingFamily.le_strandSpan _ (Canon.KLR.e_mem_dotAlgebra P s)
      · simp only [Set.mem_ofPred_eq] at hp
        have := Canon.IsCrossingFamily.mem_strandSpan
          (B := Canon.KLR.dotAlgebra P (redContent μ l))
          (T := Canon.IsCrossingFamily.reverseFamily τ (N - 1)) (j := N - 1 - p) (n := N + 1)
          (by omega)
        simpa [Canon.IsCrossingFamily.reverseFamily, τ,
          show N - 1 - (N - 1 - p) = p by omega] using this
    rw [htop]
    trivial
  refine Canon.IsCrossingFamily.cycleSpan_induction (k := k)
    (C := fun r => redQuotientMap hQ.toOther lam μ (Canon.KLR.e P w.toSeq * a *
      Canon.KLR.e P f * r * Canon.KLR.e P (orderSeq μ (crossingPerm i) z)) ∈
        violatedValues hQ lam i hν)
    hb (fun r hr d hd => ?_)
    fun y y' hy hy' => by rw [mul_add, add_mul, map_add]; exact add_mem hy hy'
  have hcy : ∀ d ≤ N, Canon.IsCrossingFamily.cycleProd
      (Canon.IsCrossingFamily.reverseFamily τ (N - 1)) N d = crossingWord P _ (List.range d) := by
    intro d hd
    induction d with
    | zero => simp [Canon.IsCrossingFamily.cycleProd, crossingWord]
    | succ d ih =>
      rw [Canon.IsCrossingFamily.cycleProd, ih (by omega), Canon.IsCrossingFamily.reverseFamily,
        if_pos (by omega), show N - 1 - (N - 1 - d) = d by omega]
      simp [crossingWord, List.range_succ, τ]
  have hfront : ∀ (d : ℕ) (A C : List (I ⊕ ℕ)) (p : I ⊕ ℕ)
      (s : Canon.KLR.Seq (redContent μ l)), A.length = d → s.1 = A ++ p :: C →
        (wordSeq (List.range d) s).1 = p :: A ++ C := by
    intro d
    induction d with
    | zero =>
      intro A C p s hA hs
      obtain rfl := List.length_eq_zero_iff.1 hA
      simpa [wordSeq] using hs
    | succ d ih =>
      intro A C p s hA hs
      obtain ⟨A', c', rfl⟩ : ∃ A' c', A = A' ++ [c'] := by
        rcases List.eq_nil_or_concat' A with rfl | h
        · simp at hA
        · exact h
      have hA' : A'.length = d := by simpa using hA
      rw [List.range_succ, Canon.KLR.wordSeq_append,
        ih A' (c' :: C) p _ hA' (show (wordSeq [d] s).1 = _ by
          show Canon.KLR.swapAt s.1 d = _
          rw [hs, ← hA']
          simp [Canon.KLR.swapAt_append])]
      simp
  rw [hcy d hd, ← mul_assoc, mul_assoc _ (crossingWord _ _ _), Canon.KLR.crossingWord_mul_e]
  set t := wordSeq (List.range d) (orderSeq μ (crossingPerm i) z)
  have hd' : d < z.1.length := by
    rw [z.length_eq]
    rw [Canon.Stendhal.size_redContent] at hN
    omega
  by_cases h0 : Canon.KLR.e P f * r * Canon.KLR.e P t = 0
  · rw [← mul_assoc, mul_assoc (Canon.KLR.e P w.toSeq * a),
      mul_assoc (Canon.KLR.e P w.toSeq * a), h0]
    simp
  have hfirst : t.1[0]? = f.1[0]? := by
    by_contra hne
    refine h0 (Canon.KLR.e_mul_mul_e_eq_zero_of_avoid P (q := 0) (S := {p | 0 < p})
      (fun p hp => by simp only [Set.mem_ofPred_eq] at hp; omega) ?_ _ _ (Ne.symm hne))
    refine SetLike.le_def.1 (Algebra.adjoin_le (R := k) (S := Algebra.adjoin k (Set.range
      (Canon.KLR.x P (redContent μ l)) ∪ Set.range (Canon.KLR.e P) ∪
        τ '' {p | 0 < p})) ?_) hr
    rintro y (hy | ⟨j, hj, rfl⟩)
    · exact Algebra.adjoin_mono Set.subset_union_left hy
    · simp only [Set.mem_ofPred_eq] at hj
      rw [Canon.IsCrossingFamily.reverseFamily, if_pos (by omega)]
      exact Algebra.subset_adjoin (.inr ⟨_, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩)
  have hzs : z.1 = z.1.take d ++ z.1[d] :: z.1.drop (d + 1) := by
    rw [← List.drop_eq_getElem_cons hd', List.take_append_drop]
  have hzc : (orderSeq μ (crossingPerm i) z).1 =
      (colours 0 (z.1.take d)).map (orderColour I (crossingPerm i)) ++
      orderColour I (crossingPerm i) (colourOf (redCount (z.1.take d)) z.1[d]) ::
      (colours (redCount (z.1.take d) + redCount [z.1[d]]) (z.1.drop (d + 1))).map
        (orderColour I (crossingPerm i)) := by
    rw [orderSeq_val]
    conv_lhs => rw [hzs, Canon.Stendhal.colours_append, zero_add, List.map_append]
    rcases z.1[d] with _ | _ <;> simp [colours, colourOf, redCount]
  have ht : t.1 = _ := hfront d _ _ _ _
    (by simp [z.length_eq]; have := z.length_eq; omega) hzc
  rw [ht, hf] at hfirst
  simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hfirst
  obtain ⟨c', hc'⟩ : ∃ c', z.1[d] = some c' := by
    rcases hzd : z.1[d] with _ | c'
    · simp [hzd, colourOf, orderColour] at hfirst
    · exact ⟨c', rfl⟩
  let g : Triple μ l := ⟨some c' :: (z.1.take d ++ z.1.drop (d + 1)), by
    rw [← z.2, Multiset.coe_eq_coe]
    conv_rhs => rw [hzs, hc']
    exact List.perm_middle.symm⟩
  have hg : orderSeq μ (crossingPerm i) g = t := by
    refine Canon.KLR.Seq.ext ?_
    rw [ht, orderSeq_val, show g.1 = some c' :: (z.1.take d ++ z.1.drop (d + 1)) from rfl, hc',
      colours, List.map_cons, Canon.Stendhal.colours_append]
    simp [colourOf, redCount]
  -- the part above the sequence of `g`, then the part below it
  obtain ⟨y, hy⟩ := (mem_crossingImage hν).1 (toSeq_mul_mul_orderSeq_mem hν (i := i)
    (m := Canon.KLR.size (redContent μ l)) (Canon.Stendhal.size_redContent μ l).le
    (b := a * Canon.KLR.e P f * r) (by rw [Canon.KLR.strandAlgebra_eq_top]; trivial) w g)
  obtain ⟨u, hu⟩ := exists_orderEmbedding_eq (w := crossingPerm i)
    (redQuotientMap hQ.toOther lam μ (crossingWord P _ (List.range d)))
  let s := (tripleEquiv (lam := lam ∘ ⇑(crossingPerm i)⁻¹) hν).symm g
  have hs : s.toTriple hν = g :=
    (tripleEquiv (lam := lam ∘ ⇑(crossingPerm i)⁻¹) hν).apply_symm_apply g
  have hsv : s.IsViolated :=
    (TensorProductAlgebra.isViolated_toTriple hν s).1 (hs ▸ ⟨c', _, rfl⟩)
  let below := ofOther hQ (lam ∘ ⇑(crossingPerm i)⁻¹) hν
    (u * Canon.StendhalAlgebra.e hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) z)
  refine ⟨(LocalWQuotient.bottomAction Q lam (crossingPerm i) ν (idem Q _ s * below)).unop y,
    ?_, ?_⟩
  · rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply]
    exact LocalWQuotient.violated_le_comap_bottom Q lam (crossingPerm i) ν below
      (bottomAction_idem_mem_violated hsv y)
  · have hmid : bottomEmbedding hQ lam i hν (idem Q _ s * below) =
        redQuotientMap hQ.toOther lam μ (Canon.KLR.e P t * crossingWord P _ (List.range d) *
          Canon.KLR.e P (orderSeq μ (crossingPerm i) z)) := by
      rw [bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, toOther_idem,
        hs, show toOther hQ _ hν below = u * Canon.StendhalAlgebra.e hQ.toOther
            (lam ∘ ⇑(crossingPerm i)⁻¹) z from AlgHom.congr_fun (toOther_comp_ofOther hQ hν) _,
        orderEmbedding_mul, orderEmbedding_mul, hu, map_mul, map_mul, ← hg,
        ← orderEmbedding_e (P := hQ.toOther) (lam := lam) (crossingPerm i) g,
        ← orderEmbedding_e (P := hQ.toOther) (lam := lam) (crossingPerm i) z,
        ← orderEmbedding_one]
      conv_rhs =>
        rw [← mul_one (Canon.StendhalAlgebra.e hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) g),
          ← one_mul (Canon.StendhalAlgebra.e hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) z),
          orderEmbedding_mul, orderEmbedding_mul]
      simp only [mul_assoc]
    rw [LinearMap.comp_apply, Submodule.subtype_apply, crossingMap_bottom, hy, hmid, hg,
      ← map_mul]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc (Canon.KLR.e P t) (Canon.KLR.e P t), Canon.KLR.e_mul_self,
      ← mul_assoc (Canon.KLR.e P t), ← Canon.KLR.crossingWord_mul_e, mul_assoc,
      Canon.KLR.e_mul_self]

/-- The violated diagrams fill what begins with a black colour between the orders. -/
theorem map_violated_crossingMap :
    (LocalWQuotient.violated Q lam (crossingPerm i) ν).map (crossingMap hQ lam i hν) =
      (blackFirstImage hQ.toOther lam μ).comap (crossingSpace hQ lam i μ).subtype := by
  refine le_antisymm ?_ fun r hr => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact crossingMap_mem_blackFirstImage hν hy
  obtain ⟨x, hx, hxr⟩ := hr
  suffices h : redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) *
      redQuotientMap hQ.toOther lam μ x * orderUnit hQ.toOther lam μ (crossingPerm i) ∈
      violatedValues hQ lam i hν by
    obtain ⟨y, hy, hyr⟩ := h
    refine ⟨y, hy, Subtype.ext (hyr.trans ?_)⟩
    rw [show redQuotientMap hQ.toOther lam μ x = r.1 from hxr, r.2.1, r.2.2]
  clear hxr r
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, f, c, L, hf, rfl⟩ := hx
    rw [orderUnit, ← map_mul, ← map_mul, redUnit, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine sum_mem fun w _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine sum_mem fun z _ => ?_
    simpa only [mul_assoc] using toSeq_mul_e_mul_orderSeq_mem hν hf a b w z
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, mul_add, add_mul]; exact add_mem hp hq
  | smul c p _ hp => rw [map_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hp

/-- **A diagram is violated exactly when its value begins with a black colour.** -/
theorem crossingMap_mem_blackFirstImage_iff {y : LocalWQuotient Q lam (crossingPerm i) ν} :
    (crossingMap hQ lam i hν y).1 ∈ blackFirstImage hQ.toOther lam μ ↔
      y ∈ LocalWQuotient.violated Q lam (crossingPerm i) ν := by
  refine ⟨fun h => ?_, crossingMap_mem_blackFirstImage hν⟩
  obtain ⟨y', hy', e⟩ : crossingMap hQ lam i hν y ∈
      (LocalWQuotient.violated Q lam (crossingPerm i) ν).map (crossingMap hQ lam i hν) := by
    rw [map_violated_crossingMap]
    exact h
  exact crossingMap_injective hQ hν e ▸ hy'

end FloerLinks.Webster.RedKLR

end
