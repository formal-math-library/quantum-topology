import Canon.FoamCategories.Webster.Proofs.CupFirst.RedDots
import Canon.FoamCategories.Webster.Proofs.CupMiddle.Colours
import Canon.FoamCategories.Webster.Proofs.RedKLR.CornerValue
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours
import Canon.FoamCategories.Webster.Proofs.RedKLR.SlideMove

/-!
# The box of a cup at a gap, in the block of coloured strands

A diagram of the box between straight strands with the colours of those beside a maximum is, in
the block, the value of the diagram placed at the maximum.

## Main definitions

* `FloerLinks.Webster.CupMiddle.placedBox`: the diagrams of the box between straight strands.

## Main statements

* `FloerLinks.Webster.CupMiddle.blockMap_orderEmbedding_hom`: they are the placed diagrams.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR
open KLR.StendhalTriple
open Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {lam lam' : Fin (l + 2) → I → ℕ}
  {π : Equiv.Perm (Fin (l + 2))} {j : Fin (l + 1)} {ν c : Multiset I} {μ g N : I →₀ ℕ}

/-- The value of a dot in an order. -/
theorem orderEmbedding_x (a : ℕ) :
    orderEmbedding P lam N π (Canon.StendhalAlgebra.x P (lam ∘ ⇑π⁻¹) N a) =
      orderUnit P lam N π * redQuotientMap P lam N (Canon.KLR.x _ _ a) *
        orderUnit P lam N π := by
  rw [orderEmbedding_apply, redEmbedding_x, orderUnit_eq, ← orderIso_x P lam N π,
    ← orderQuotientIso_mk, ← map_mul, ← map_mul]
  rfl

/-- The value of a crossing in an order. -/
theorem orderEmbedding_tau (a : ℕ) :
    orderEmbedding P lam N π (Canon.StendhalAlgebra.tau P (lam ∘ ⇑π⁻¹) N a) =
      orderUnit P lam N π * redQuotientMap P lam N (Canon.KLR.tau _ _ a) *
        orderUnit P lam N π := by
  rw [orderEmbedding_apply, redEmbedding_tau, orderUnit_eq, ← orderIso_tau P lam N π,
    ← orderQuotientIso_mk, ← map_mul, ← map_mul]
  rfl

variable (x : CapPlace lam' j ν) (hg : Finsupp.toMultiset g = c)
  (hN : Finsupp.toMultiset N = ν + c)

variable (π P lam) in
/-- The diagrams of the box between the straight strands beside a maximum, in the block. -/
def placedBox : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2) →ₗ[k]
    CutBlock P lam N where
  toFun a := gapMap lam π P x hg hN (Canon.KLR.juxtapose _ _ _
    (Canon.KLR.e _ (leftColours π x) ⊗ₜ Canon.KLR.juxtapose _ _ _
      (a ⊗ₜ Canon.KLR.e _ (rightColours π x))))
  map_add' a b := by simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
  map_smul' r a := by simp [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- The value on a diagram. -/
theorem placedBox_apply (a : Canon.KLR.KLRAlgebra (extParams P lam)
      (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN a = gapMap lam π P x hg hN (Canon.KLR.juxtapose _ _ _
      (Canon.KLR.e _ (leftColours π x) ⊗ₜ Canon.KLR.juxtapose _ _ _
        (a ⊗ₜ Canon.KLR.e _ (rightColours π x)))) := rfl

/-- Products go to products. -/
theorem placedBox_mul (a b : Canon.KLR.KLRAlgebra (extParams P lam)
      (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN (a * b) =
      placedBox P lam π x hg hN a * placedBox P lam π x hg hN b := by
  rw [placedBox_apply, placedBox_apply, placedBox_apply, ← map_mul,
    ← Canon.KLR.juxtapose_mul_mul, ← Canon.KLR.juxtapose_mul_mul, Canon.KLR.e_mul_self,
    Canon.KLR.e_mul_self]

/-- Diagrams in the middle multiply in the box. -/
theorem placedBox_mul_inMiddle (a b : Canon.KLR.KLRAlgebra (extParams P lam)
      (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN a *
        gapMap lam π P x hg hN (inMiddle (gapLeft π x) (gapRight π x) b) =
      placedBox P lam π x hg hN (a * b) := by
  rw [placedBox_apply, placedBox_apply, inMiddle, ← map_mul, ← Canon.KLR.juxtapose_mul_mul,
    ← Canon.KLR.juxtapose_mul_mul, mul_one, mul_one]

/-- An idempotent of the box. -/
theorem placedBox_e (t : Canon.KLR.Seq (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN (Canon.KLR.e _ t) = gapMap lam π P x hg hN
      (Canon.KLR.e _ ((leftColours π x).append (t.append (rightColours π x)))) := by
  rw [placedBox_apply, Canon.KLR.juxtapose_e, Canon.KLR.juxtapose_e]

omit hg hN in
/-- The strands on the left of a maximum. -/
theorem size_gapLeft : Canon.KLR.size (gapLeft π x) = x.pos + j := by
  rw [← (leftColours π x).length_eq, leftColours, List.length_map, length_colours,
    List.length_take, StendhalTriple.length_word]
  have := pos_le_card x
  have := j.isLt
  omega

/-- A dot in the box. -/
theorem placedBox_x_mul {a : ℕ} (ha : a < Canon.KLR.size (embedContent (pairColour π j) g 2))
    (b : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN (Canon.KLR.x _ _ a * b) =
      blockMap P lam N (redQuotientMap P lam N (Canon.KLR.x _ _ (x.pos + j + a))) *
        placedBox P lam π x hg hN b := by
  rw [placedBox_apply, placedBox_apply, Canon.KLR.juxtapose_x_mul _ ha, Canon.KLR.juxtapose_mul_x,
    map_mul, gapMap_apply, Canon.KLR.weightCast_x, size_gapLeft]

/-- A crossing in the box. -/
theorem placedBox_tau_mul {a : ℕ}
    (ha : a + 1 < Canon.KLR.size (embedContent (pairColour π j) g 2))
    (b : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN (Canon.KLR.tau _ _ a * b) =
      blockMap P lam N (redQuotientMap P lam N (Canon.KLR.tau _ _ (x.pos + j + a))) *
        placedBox P lam π x hg hN b := by
  rw [placedBox_apply, placedBox_apply, Canon.KLR.juxtapose_tau_mul _ ha,
    Canon.KLR.juxtapose_mul_tau, map_mul, gapMap_apply, Canon.KLR.weightCast_tau, size_gapLeft]

omit hg hN in
/-- The colour of an end of the box is none of those before the maximum. -/
theorem inr_notMem_leftColours {d : ℕ} (hd : d < 2) :
    Sum.inr (pairColour π j d) ∉ (leftColours π x).1 := fun h => by
  obtain ⟨e, he, hed⟩ := List.mem_map.1 h
  rcases e with i | m
  · simp [orderColour] at hed
  · have hm : m ∈ List.range' 0 (redCount (x.triple.word.take (x.pos + j))) :=
      filterMap_getRight_colours 0 (x.triple.word.take (x.pos + j)) ▸
        List.mem_filterMap.2 ⟨_, he, rfl⟩
    rw [redCount_take_pos_add, List.mem_range'_1] at hm
    rw [pairColour_of_lt π hd] at hed
    have := (labelPerm π).injective (Sum.inr.inj hed)
    omega

/-- Red dots of the box are red dots. -/
theorem placedBox_redIdeal (h : lam' = lam ∘ ⇑π⁻¹) {r : RedAlgebra P (boxLabels lam' j) g}
    (hr : r ∈ redIdeal P (boxLabels lam' j) g) :
    placedBox P lam π x hg hN (pairEquiv π g P h r) = 0 := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨d, rfl⟩ := hr
    beta_reduce
    rw [← mul_one (redDot P (boxLabels lam' j) g d),
      ← Canon.KLR.sum_e (extParams P (boxLabels lam' j)), Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hmem : Sum.inr (pairColour π j d) ∈ a.1.map (strandColour I (pairColour π j)) :=
      List.mem_map.2 ⟨_, (CupFirst.mem_inr_iff a d).2 d.isLt, rfl⟩
    have hlt : a.1.idxOf (Sum.inr (d : ℕ)) <
        Canon.KLR.size (embedContent (pairColour π j) g 2) := by
      rw [← CupFirst.idxOf_map_strandColour (pairColour π j),
        ← (Canon.KLR.seqEquiv (strandColour I (pairColour π j)) rfl a).length_eq,
        Canon.KLR.seqEquiv_val]
      exact List.idxOf_lt_length_of_mem hmem
    rw [CupFirst.redDot_mul_e, pairEquiv, map_mul, embedIso_x, embedIso_e,
      placedBox_x_mul x hg hN hlt, placedBox_e, gapMap_apply, Canon.KLR.weightCast_e, ← map_mul,
      ← map_mul]
    set s : Canon.KLR.Seq (redContent N (l + 2)) := ⟨_, _⟩ with hs
    have hidx : x.pos + j + a.1.idxOf (Sum.inr (d : ℕ)) =
        s.1.idxOf (Sum.inr (pairColour π j d)) := by
      show _ = ((leftColours π x).1 ++
        (a.1.map (strandColour I (pairColour π j)) ++ (rightColours π x).1)).idxOf _
      rw [List.idxOf_append_of_notMem (inr_notMem_leftColours x d.isLt),
        List.idxOf_append_of_mem hmem, CupFirst.idxOf_map_strandColour,
        (leftColours π x).length_eq, size_gapLeft]
    rw [hidx, ← CupFirst.redDot_mul_e]
    have hlt' : pairColour π j d < l + 2 := by
      rw [pairColour_of_lt π d.isLt, show (j : ℕ) + d = ((⟨j + d, by omega⟩ : Fin (l + 2)) : ℕ)
        from rfl, labelPerm_val]
      exact Fin.isLt _
    have hz : redQuotientMap P lam N (redDot P lam N (pairColour π j d) * Canon.KLR.e _ s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨_, hlt'⟩, rfl⟩))
    rw [hz, map_zero]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul a r _ hr => rw [smul_eq_mul, map_mul, placedBox_mul, hr, mul_zero]

omit x hg hN

section Placed

variable (x : CapPlace (lam ∘ ⇑π⁻¹) j ν) (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = c) (hN : Finsupp.toMultiset (μ + g) = ν + c)

/-- The placed arrangements are the arrangements of the box in the middle. -/
theorem blockMap_orderEmbedding_idem (z : Triple g 2) :
    blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π
        ((frame (lam ∘ ⇑π⁻¹) g (isGap_pos_add hν x)).idem P z)) =
      placedBox P lam π x hg hN (pairEquiv π g P rfl (Canon.KLR.e _ z.toSeq)) := by
  rw [idem_frame, orderEmbedding_e, orderSeq_insertBox π x hν hg hN, pairEquiv, embedIso_e,
    placedBox_e, gapMap_apply]
  rfl

/-- The unit of the placed box. -/
theorem blockMap_orderEmbedding_unit :
    blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π
        ((frame (lam ∘ ⇑π⁻¹) g (isGap_pos_add hν x)).unit P)) =
      placedBox P lam π x hg hN (pairEquiv π g P rfl (redUnit P _ g)) := by
  rw [← Placement.sum_idem, map_sum, map_sum,
    show redUnit P (boxLabels (lam ∘ ⇑π⁻¹) j) g = ∑ z : Triple g 2, Canon.KLR.e _ z.toSeq from rfl,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun z _ => blockMap_orderEmbedding_idem x hν hg hN z

/-- **A diagram of the box between straight strands is the diagram placed at the maximum.** -/
theorem blockMap_orderEmbedding_hom
    (r : RedAlgebra P (boxLabels (lam ∘ ⇑π⁻¹) j) g) :
    blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π
        ((frame (lam ∘ ⇑π⁻¹) g (isGap_pos_add hν x)).hom P
          (cornerValue P (boxLabels (lam ∘ ⇑π⁻¹) j) g r))) =
      placedBox P lam π x hg hN (pairEquiv π g P rfl (redUnit P _ g * r * redUnit P _ g)) := by
  set F := frame (lam ∘ ⇑π⁻¹) g (isGap_pos_add hν x)
  set u := redUnit P (boxLabels (lam ∘ ⇑π⁻¹) j) g with hu
  set φ := pairEquiv π g P (rfl : (lam ∘ ⇑π⁻¹) = _) (j := j)
  set E := placedBox P lam π x hg hN (φ u) with hE
  have huu : u * u = u := (isIdempotentElem_redUnit P _ g).eq
  have hval : ∀ a b, blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π (F.hom P (a * b))) =
      blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π (F.hom P a)) *
        blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π (F.hom P b)) := fun a b => by
    rw [map_mul (F.hom P), orderEmbedding_mul, map_mul]
  have hone : blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π (F.hom P 1)) = E := by
    rw [Placement.hom_one]
    exact blockMap_orderEmbedding_unit x hν hg hN
  have hUE : blockUnit P lam (μ + g) π * E = E ∧ E * blockUnit P lam (μ + g) π = E := by
    rw [← hone, blockUnit, ← map_mul, ← map_mul, ← orderEmbedding_one, ← orderEmbedding_mul,
      ← orderEmbedding_mul, one_mul, mul_one]
    exact ⟨rfl, rfl⟩
  have hsz : Canon.KLR.size (embedContent (pairColour π j) g 2) = Canon.KLR.size g + 2 := by
    rw [← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (pairColour π j)) rfl, size_redContent]
  -- enough: one diagram for each value
  suffices h : ∀ v, ∃ y, cornerValue P (boxLabels (lam ∘ ⇑π⁻¹) j) g y = v ∧
      blockMap P lam (μ + g) (orderEmbedding P lam (μ + g) π (F.hom P v)) =
        placedBox P lam π x hg hN (φ (u * y * u)) by
    obtain ⟨y, hy, he⟩ := h (cornerValue P _ g r)
    rw [he, ← sub_eq_zero, ← map_sub, ← map_sub]
    refine placedBox_redIdeal x hg hN rfl ?_
    have := redUnit_mul_mul_mem_redIdeal (r := y - r) (by rw [map_sub, hy, sub_self])
    rwa [mul_sub, sub_mul] at this
  intro v
  induction v using Canon.StendhalAlgebra.induction with
  | algebraMap a =>
    refine ⟨a • u, by rw [map_smul, hu, cornerValue_redUnit, Algebra.algebraMap_eq_smul_one], ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul (F.hom P), map_smul, map_smul, hone,
      mul_smul_comm, smul_mul_assoc, huu, huu, map_smul, map_smul]
  | add a b ha hb =>
    obtain ⟨⟨y, hy, he⟩, ⟨y', hy', he'⟩⟩ := And.intro ha hb
    refine ⟨y + y', by rw [map_add, hy, hy'], ?_⟩
    rw [map_add (F.hom P), map_add, map_add, he, he', mul_add, add_mul, map_add, map_add]
  | mul a b ha hb =>
    obtain ⟨⟨y, hy, he⟩, ⟨y', hy', he'⟩⟩ := And.intro ha hb
    refine ⟨y * u * y', by rw [hu, cornerValue_mul, hy, hy'], ?_⟩
    rw [hval, he, he', ← placedBox_mul, ← map_mul φ]
    congr 2
    simp only [mul_assoc]
    rw [← mul_assoc u u, huu]
  | e z =>
    refine ⟨Canon.KLR.e _ z.toSeq, cornerValue_e z, ?_⟩
    rw [Placement.hom_e, hu, redUnit_mul_toSeq, toSeq_mul_redUnit]
    exact blockMap_orderEmbedding_idem x hν hg hN z
  | x a =>
    refine ⟨Canon.KLR.x _ _ a, cornerValue_x a, ?_⟩
    rcases le_or_gt (Canon.KLR.size g + 2) a with ha | ha
    · rw [Canon.KLR.x_out _ (by rw [size_redContent]; omega),
        Canon.StendhalAlgebra.x_out P _ ha]
      simp only [map_zero, mul_zero, zero_mul]
    have h1 : φ (u * Canon.KLR.x _ _ a * u) =
        φ u * (Canon.KLR.x (extParams P lam) (embedContent (pairColour π j) g 2) a * φ u) := by
      rw [mul_assoc, map_mul, map_mul]
      exact congrArg (fun q => φ u * (q * φ u)) (embedIso_x _ _ _ _)
    rw [h1, placedBox_mul, placedBox_x_mul x hg hN (by rw [hsz]; exact ha), ← hE,
      ← one_mul (Canon.StendhalAlgebra.x P _ g a), hval, hone, Placement.hom_x _ _ ha,
      orderEmbedding_mul, map_mul, ← Placement.hom_one, hone, orderEmbedding_x, map_mul, map_mul,
      ← blockUnit]
    simp only [← mul_assoc, hUE.2]
    rw [mul_assoc _ (blockUnit P lam (μ + g) π), hUE.1]
    rfl
  | tau a =>
    refine ⟨Canon.KLR.tau _ _ a, cornerValue_tau a, ?_⟩
    rcases le_or_gt (Canon.KLR.size g + 2) (a + 1) with ha | ha
    · rw [Canon.KLR.tau_out _ (by rw [size_redContent]; omega),
        Canon.StendhalAlgebra.tau_out P _ ha]
      simp only [map_zero, mul_zero, zero_mul]
    have h1 : φ (u * Canon.KLR.tau _ _ a * u) =
        φ u * (Canon.KLR.tau (extParams P lam) (embedContent (pairColour π j) g 2) a * φ u) := by
      rw [mul_assoc, map_mul, map_mul]
      exact congrArg (fun q => φ u * (q * φ u)) (embedIso_tau _ _ _ _)
    rw [h1, placedBox_mul, placedBox_tau_mul x hg hN (by rw [hsz]; exact ha), ← hE,
      ← one_mul (Canon.StendhalAlgebra.tau P _ g a), hval, hone, Placement.hom_tau _ _ ha,
      orderEmbedding_mul, map_mul, ← Placement.hom_one, hone, orderEmbedding_tau, map_mul,
      map_mul, ← blockUnit]
    simp only [← mul_assoc, hUE.2]
    rw [mul_assoc _ (blockUnit P lam (μ + g) π), hUE.1]
    rfl

end Placed

end FloerLinks.Webster.CupMiddle

end
