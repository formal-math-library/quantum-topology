import Canon.FoamCategories.Webster.Proofs.CupFirst.OrderKernel
import Canon.FoamCategories.Webster.Proofs.CupMiddle.Values
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBijective
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso

/-!
# A cup at the first place above crossed red strands

Let `τ` keep the order of the two ends of a cup at the first place and that of the other red
strands. A diagram of coloured strands from the order of `τ` up to the box of the cup juxtaposed
with the other strands gives an element of the product of the cup with the bimodule of the
crossings. It is zero exactly when the diagram is killed in one of the two parts.

## Main definitions

* `FloerLinks.Webster.CupFirst.crossedClass`: the element of a diagram.

## Main statements

* `FloerLinks.Webster.CupFirst.crossedClass_eq_zero_iff`: the kernel.
* `FloerLinks.Webster.CupFirst.crossedClass_surjective`: the elements are everything.
* `FloerLinks.Webster.CupFirst.op_smul_crossedClass`: the algebra below multiplies diagrams.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redIdeal redQuotientMap Triple extParams toSeq_mul_redUnit)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open RightGradedModuleCat.GradedBimodule (tmulHom_smul)
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ}

/-- The labels of the box are the first two. -/
theorem label_lt_two_of_mem {g₀ : I →₀ ℕ}
    (v : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g₀ 2)) {c : ℕ}
    (hc : Sum.inr c ∈ v.1) : c < 2 := by
  obtain ⟨v, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl
    ).surjective v
  obtain ⟨_ | d, hd, e⟩ := List.mem_map.1 (show Sum.inr c ∈ v.1.map _ from hc)
  · simp at e
  rw [strandColour_inr, Sum.inr.injEq,
    show boxColour (0 : Fin (l + 1)) d = if d < 2 then 0 + d else l + 2 + d from rfl] at e
  have := (mem_inr_iff v d).1 hd
  rw [if_pos this] at e
  omega

/-- The labels beside the box are the later ones. -/
theorem two_le_label_of_mem {μ₀ : I →₀ ℕ}
    (v : Canon.KLR.Seq (embedContent (restColour (0 : Fin (l + 1))) μ₀ l)) {c : ℕ}
    (hc : Sum.inr c ∈ v.1) : 2 ≤ c := by
  obtain ⟨v, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I (restColour (0 : Fin (l + 1)))) rfl
    ).surjective v
  obtain ⟨_ | d, hd, e⟩ := List.mem_map.1 (show Sum.inr c ∈ v.1.map _ from hc)
  · simp at e
  rw [strandColour_inr, Sum.inr.injEq] at e
  rw [← e]
  exact Nat.le_add_left 2 d

variable [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I}
  {lam : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q) (τ : Equiv.Perm (Fin (l + 2)))

omit [Fintype I] in
/-- The labels in their own order. -/
theorem comp_one_inv : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹ := rfl

variable (C Q D w lam ν) in
/-- The product of the cup at the first place with the crossings of `τ` below it. -/
abbrev crossedCup : RightGradedModuleCat.GradedBimodule
    (grading C Q D (lam ∘ gapSkip (0 : Fin (l + 1))) ν)
    (grading C Q D (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) ℤ :=
  prodBimodule (cupBimodule C Q D w lam 0 ν)
    (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0))

/-- The scalars of the field on the product, through the algebra below. -/
@[instance_reducible]
def instModuleCrossedCup : Module k (crossedCup C Q D w lam ν τ).carrier :=
  Module.compHom _ (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
    (ν + capContent C w lam 0))ᵐᵒᵖ)

attribute [local instance] instModuleCrossedCup


omit [Fact (IsParameterPolynomials C Q)] in
/-- The values of the crossings determine them. -/
theorem braidingValue_injective :
    Function.Injective (braidingValue (lam' := lam) hQ lam
      (toMultiset_add_capContent C w lam 0 hν hg) 1 τ comp_one_inv) := fun _ _ h =>
  (braidingStrip_bijective hQ lam (toMultiset_add_capContent C w lam 0 hν hg) 1 τ comp_one_inv
    (mul_one τ).symm).1 (Strip.ext h)

/-- The class of a diagram in the block of the crossings, between the two orders. -/
def orderedValue : RedAlgebra hQ.toOther lam (μ + g) →ₗ[k] CutBlock hQ.toOther lam (μ + g) :=
  LinearMap.mulLeft k (blockUnit hQ.toOther lam (μ + g) 1) ∘ₗ
    LinearMap.mulRight k (blockUnit hQ.toOther lam (μ + g) τ) ∘ₗ
      ((blockMap hQ.toOther lam (μ + g)).comp (redQuotientMap hQ.toOther lam (μ + g))).toLinearMap

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The class between the orders, spelled out. -/
theorem orderedValue_apply (r : RedAlgebra hQ.toOther lam (μ + g)) :
    orderedValue hQ τ r = blockUnit hQ.toOther lam (μ + g) 1 *
      (blockMap hQ.toOther lam (μ + g) (redQuotientMap hQ.toOther lam (μ + g) r) *
        blockUnit hQ.toOther lam (μ + g) τ) := rfl

omit [Fact (IsParameterPolynomials C Q)] in
/-- Every class between the orders is the value of crossings. -/
theorem orderedValue_mem_range (r : RedAlgebra hQ.toOther lam (μ + g)) :
    orderedValue hQ τ r ∈ LinearMap.range (braidingValue (lam' := lam) hQ lam
      (toMultiset_add_capContent C w lam 0 hν hg) 1 τ comp_one_inv) := by
  obtain ⟨x, hx⟩ := (braidingStrip_bijective hQ lam
    (toMultiset_add_capContent C w lam 0 hν hg) 1 τ
    (lam' := lam) comp_one_inv (mul_one τ).symm).2
    (Strip.mk (orderedValue hQ τ r)
      (show blockUnit hQ.toOther lam (μ + g) 1 * orderedValue hQ τ r = orderedValue hQ τ r by
        rw [orderedValue_apply, ← mul_assoc, (isIdempotentElem_blockUnit _).eq])
      (show orderedValue hQ τ r * blockUnit hQ.toOther lam (μ + g) τ = orderedValue hQ τ r by
        rw [orderedValue_apply, mul_assoc, mul_assoc, (isIdempotentElem_blockUnit _).eq]))
  exact ⟨x, congrArg Strip.val hx⟩

/-- A diagram on coloured strands, as an element of the bimodule of the crossings. -/
def crossedDiagram : RedAlgebra hQ.toOther lam (μ + g) →ₗ[k]
    BraidingBimodule Q lam τ (ν + capContent C w lam 0) :=
  (LinearEquiv.ofInjective _ (braidingValue_injective hν hg hQ τ)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (orderedValue hQ τ) (orderedValue_mem_range hν hg hQ τ)

omit [Fact (IsParameterPolynomials C Q)] in
/-- The value of the element of a diagram. -/
theorem braidingValue_crossedDiagram (r : RedAlgebra hQ.toOther lam (μ + g)) :
    braidingValue hQ lam (toMultiset_add_capContent C w lam 0 hν hg) 1 τ comp_one_inv
        (crossedDiagram hν hg hQ τ r) = orderedValue hQ τ r :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _
    (braidingValue_injective hν hg hQ τ)).apply_symm_apply
      ⟨_, orderedValue_mem_range hν hg hQ τ r⟩)

omit [Fact (IsParameterPolynomials C Q)] in
include hν hg hQ in
/-- Every element of the crossings is that of a diagram. -/
theorem crossedDiagram_surjective :
    Function.Surjective (crossedDiagram hν hg hQ τ) := fun x => by
  obtain ⟨z, hz⟩ := blockMap_surjective (braidingValue hQ lam
    (toMultiset_add_capContent C w lam 0 hν hg) 1 τ comp_one_inv x)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal hQ.toOther lam (μ + g)) z
  refine ⟨r, braidingValue_injective hν hg hQ τ ?_⟩
  rw [braidingValue_crossedDiagram, orderedValue_apply]
  let S := braidingStrip hQ lam (toMultiset_add_capContent C w lam 0 hν hg) 1 τ
    (lam' := lam) comp_one_inv
    (mul_one τ).symm x
  refine Eq.trans ?_ (S.left_val.trans rfl)
  refine congrArg (_ * ·) ?_
  exact (congrArg (· * _) hz).trans S.val_right

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram of words in an order, as a class of coloured strands. -/
theorem val_algebraValue_belowValue (r : RedAlgebra hQ.toOther lam (μ + g)) :
    (algebraValue hQ lam (toMultiset_add_capContent C w lam 0 hν hg) 1 (lam' := lam) comp_one_inv
      (belowValue C Q w lam hν hg hQ r)).val = blockMap hQ.toOther lam (μ + g)
        (redQuotientMap hQ.toOther lam (μ + g)
          (redUnit hQ.toOther lam (μ + g) * r * redUnit hQ.toOther lam (μ + g))) := by
  refine (CupMiddle.val_algebraValue_toBelow (π := (1 : Equiv.Perm (Fin (l + 2)))) hQ hν hg
    (toMultiset_add_capContent C w lam 0 hν hg)
      (cornerValue hQ.toOther lam (μ + g) r)).trans (congrArg _ ?_)
  refine (orderEmbedding_one_perm hQ lam (cornerValue hQ.toOther lam (μ + g) r)).trans ?_
  exact (congrArg IsIdempotentElem.Corner.val
    ((Canon.Stendhal.redEquiv hQ.toOther lam (μ + g)).apply_symm_apply _)).trans
      (Canon.Stendhal.val_cornerProj r)

omit [Fact (IsParameterPolynomials C Q)] in
/-- Diagrams that stay among triples on the right give values of the algebra above. -/
theorem crossedDiagram_mul {r : RedAlgebra hQ.toOther lam (μ + g)}
    (hr : redUnit hQ.toOther lam (μ + g) * r * redUnit hQ.toOther lam (μ + g) =
      redUnit hQ.toOther lam (μ + g) * r) (r' : RedAlgebra hQ.toOther lam (μ + g)) :
    crossedDiagram hν hg hQ τ (r * r') =
      belowValue C Q w lam hν hg hQ r • crossedDiagram hν hg hQ τ r' := by
  refine braidingValue_injective hν hg hQ τ ?_
  rw [braidingValue_smul, braidingValue_crossedDiagram, braidingValue_crossedDiagram,
    val_algebraValue_belowValue, orderedValue_apply, orderedValue_apply]
  rw [show blockUnit hQ.toOther lam (μ + g) 1 = blockMap hQ.toOther lam (μ + g)
    (redQuotientMap hQ.toOther lam (μ + g) (redUnit hQ.toOther lam (μ + g))) from
      congrArg _ orderUnit_one]
  simp only [← mul_assoc, ← map_mul]
  rw [mul_assoc _ (redUnit _ _ _) (redUnit _ _ _),
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq, hr]

/-- A diagram on coloured strands below the maxima in front and above the crossings. -/
def crossedClass : RedAlgebra hQ.toOther lam (μ + g) →ₗ[k]
    (crossedCup C Q D w lam ν τ).carrier where
  toFun r := prodTmul (cupBimodule C Q D w lam 0 ν)
    (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0))
    (frontClass C Q D w lam ν 1) (crossedDiagram hν hg hQ τ r)
  map_add' a b := by rw [map_add]; exact map_add _ _ _
  map_smul' c r := by
    rw [map_smul, ← op_algebraMap_smul_braiding]
    rfl

variable {τ}

omit [Fintype I] [NeZero D] in
/-- The algebra below the cup acts on the generator by the classes in front. -/
theorem op_smul_frontClass_one (z : TensorProductAlgebra Q lam (ν + capContent C w lam 0)) :
    op z • (show (cupBimodule C Q D w lam 0 ν).carrier from frontClass C Q D w lam ν 1) =
      frontClass C Q D w lam ν z :=
  (belowAction_frontClass z 1).trans (congrArg _ (one_mul z))

/-- An element in the middle moves to the classes in front. -/
theorem prodTmul_frontClass_smul (z : TensorProductAlgebra Q lam (ν + capContent C w lam 0))
    (b : BraidingBimodule Q lam τ (ν + capContent C w lam 0)) :
    prodTmul (cupBimodule C Q D w lam 0 ν)
        (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0))
        (frontClass C Q D w lam ν 1) (z • b) =
      prodTmul (cupBimodule C Q D w lam 0 ν)
        (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0))
        (frontClass C Q D w lam ν z) b :=
  (tmulHom_smul (show (cupBimodule C Q D w lam 0 ν).carrier from frontClass C Q D w lam ν 1) z
      b).symm.trans (congrArg (fun m => prodTmul (cupBimodule C Q D w lam 0 ν)
    (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) m b)
      (op_smul_frontClass_one z))

include hν hg hQ in
/-- What is zero over the generator comes from what is zero on the cup. -/
theorem mem_closure_of_prodTmul_eq_zero (hmod : HasCapModules C Q D w lam 0 ν)
    {b : BraidingBimodule Q lam τ (ν + capContent C w lam 0)}
    (hb : prodTmul (cupBimodule C Q D w lam 0 ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0))
      (frontClass C Q D w lam ν 1) b = 0) :
    b ∈ AddSubgroup.closure {y | ∃ z, frontClass C Q D w lam ν z = 0 ∧
      ∃ b' : BraidingBimodule Q lam τ (ν + capContent C w lam 0), y = z • b'} := by
  set N := AddSubgroup.closure {y | ∃ z, frontClass C Q D w lam ν z = 0 ∧
    ∃ b' : BraidingBimodule Q lam τ (ν + capContent C w lam 0), y = z • b'}
  have hker : ∀ z z', frontClass C Q D w lam ν z = frontClass C Q D w lam ν z' →
      ∀ b, QuotientAddGroup.mk' N (z • b) = QuotientAddGroup.mk' N (z' • b) := fun z z' e b =>
    (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure
      ⟨z - z', by rw [map_sub, e, sub_self], b, (sub_smul z z' b).symm⟩)
  have hsur : ∀ m : (cupBimodule C Q D w lam 0 ν).carrier,
      ∃ z : TensorProductAlgebra Q lam (ν + capContent C w lam 0),
        frontClass C Q D w lam ν z = m := fun m => frontClass_surjective hν hg hQ hmod m
  choose s hs using hsur
  let f : (cupBimodule C Q D w lam 0 ν).carrier →+
      BraidingBimodule Q lam τ (ν + capContent C w lam 0) →+ (_ ⧸ N) :=
    AddMonoidHom.mk' (fun m : (cupBimodule C Q D w lam 0 ν).carrier =>
        (QuotientAddGroup.mk' N).comp (DistribSMul.toAddMonoidHom
          (BraidingBimodule Q lam τ (ν + capContent C w lam 0)) (s m)))
      fun m m' => AddMonoidHom.ext fun b => by
        show QuotientAddGroup.mk' N (s (m + m') • b) = _ + _
        rw [hker (s (m + m')) (s m + s m') ((hs _).trans (by rw [map_add, hs, hs]; rfl)) b,
          add_smul, map_add]
        rfl
  have hf : ∀ (m : (cupBimodule C Q D w lam 0 ν).carrier)
      (a : TensorProductAlgebra Q lam (ν + capContent C w lam 0))
      (b : BraidingBimodule Q lam τ (ν + capContent C w lam 0)),
      f (op a • m) b = f m (a • b) := by
    intro m a b
    show QuotientAddGroup.mk' N (s (op a • m) • b) = QuotientAddGroup.mk' N (s m • a • b)
    rw [smul_smul, hker (s (op a • m)) (s m * a) ((hs _).trans ?_) b]
    rw [← belowAction_frontClass, hs]
    rfl
  have h0 : f (frontClass C Q D w lam ν 1) b = 0 :=
    (congrArg (BalancedTensorProduct.lift f hf) hb).trans (map_zero _)
  change QuotientAddGroup.mk' N (s _ • b) = 0 at h0
  rw [hker _ 1 (hs _) b, one_smul] at h0
  exact (QuotientAddGroup.eq_zero_iff b).1 h0

omit [Fintype I] in
/-- A sublist of the colours of an order increases if the order is monotone on its labels. -/
theorem pairwise_getRight_orderSeq {z : Triple (μ + g) (l + 2)} {L : List (I ⊕ ℕ)}
    (hL : L.Sublist (orderSeq (μ + g) τ z).1) {p : ℕ → Prop}
    (hp : ∀ c, Sum.inr c ∈ L → p c)
    (hmono : ∀ a b : Fin (l + 2), p a → p b → τ a < τ b → a < b) :
    (L.filterMap Sum.getRight?).Pairwise (· < ·) := by
  have e : (orderSeq (μ + g) τ z).1.filterMap Sum.getRight? =
      ((Canon.Stendhal.colours 0 z.1).filterMap Sum.getRight?).map (labelPerm τ) := by
    rw [orderSeq_val, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun c _ => ?_
    rcases c with i | c <;> rfl
  have h : ((orderSeq (μ + g) τ z).1.filterMap Sum.getRight?).Pairwise
      (fun a b => p a → p b → a < b) := by
    rw [e, filterMap_getRight_colours, List.pairwise_map, z.redCount_eq]
    refine (List.pairwise_lt_range' (s := 0) (n := l + 2)).imp_of_mem fun {a b} ha hb hab => ?_
    simp only [List.mem_range'_1, zero_add] at ha hb
    obtain ⟨a, rfl⟩ : ∃ a' : Fin (l + 2), (a' : ℕ) = a := ⟨⟨a, ha.2⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b' : Fin (l + 2), (b' : ℕ) = b := ⟨⟨b, hb.2⟩, rfl⟩
    rw [labelPerm_val, labelPerm_val]
    exact fun ha hb => hmono _ _ ha hb (by simpa using hab)
  refine (h.sublist (hL.filterMap _)).imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨_ | a', ha', ea⟩ := List.mem_filterMap.1 ha
  · simp at ea
  obtain ⟨_ | b', hb', eb⟩ := List.mem_filterMap.1 hb
  · simp at eb
  simp only [Sum.getRight?_inr, Option.some.injEq] at ea eb
  subst ea eb
  exact hab (hp _ ha') (hp _ hb')

omit [Fintype I] in
/-- An order that keeps that of the two ends and that of the others keeps those of the parts. -/
theorem keepsOrders_orderSeq (hbox : τ 0 < τ 1)
    (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (l + 1)) c))
    {s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l)} {z : Triple (μ + g) (l + 2)}
    (hs : s.1 = (orderSeq (μ + g) τ z).1) : KeepsOrders s := fun f =>
  ⟨exists_embedSeq_eq (strictMono_boxColour (j := (0 : Fin (l + 1)))) f.leftSeq
    (pairwise_getRight_orderSeq (τ := τ) (z := z) (p := fun c => c < 2)
      (hs ▸ leftPart_sublist f.1 s.1)
      (fun c hc => label_lt_two_of_mem f.leftSeq hc) fun a b ha hb hab => by
        have h2 : ∀ c : Fin (l + 2), (c : ℕ) < 2 → c = 0 ∨ c = 1 := fun c hc => by
          simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
          omega
        rcases h2 a ha with rfl | rfl <;> rcases h2 b hb with rfl | rfl
        · exact absurd hab (lt_irrefl _)
        · simp
        · exact absurd hab (lt_asymm hbox)
        · exact absurd hab (lt_irrefl _)),
  exists_embedSeq_eq (strictMono_restColour (j := (0 : Fin (l + 1)))) f.rightSeq
    (pairwise_getRight_orderSeq (τ := τ) (z := z) (p := fun c => 2 ≤ c)
      (hs ▸ rightPart_sublist f.1 s.1)
      (fun c hc => two_le_label_of_mem f.rightSeq hc) fun a b ha hb hab => by
        obtain ⟨a', rfl⟩ : ∃ a', gapSkip (0 : Fin (l + 1)) a' = a :=
          ⟨⟨(a : ℕ) - 2, by omega⟩, Fin.ext (by simp [gapSkip_val]; omega)⟩
        obtain ⟨b', rfl⟩ : ∃ b', gapSkip (0 : Fin (l + 1)) b' = b :=
          ⟨⟨(b : ℕ) - 2, by omega⟩, Fin.ext (by simp [gapSkip_val]; omega)⟩
        have := hrest.lt_iff_lt.1 hab
        simp only [Fin.lt_def, gapSkip_val, Fin.val_zero, Nat.not_lt_zero, if_false] at this ⊢
        omega)⟩

/-- A diagram goes to zero exactly when its value is that of what the cup kills, followed by
diagrams. -/
theorem crossedClass_eq_zero_iff_mem_cupKilled (hmod : HasCapModules C Q D w lam 0 ν)
    (r : RedAlgebra hQ.toOther lam (μ + g)) :
    crossedClass (D := D) hν hg hQ τ r = 0 ↔
      orderedValue hQ τ r ∈ cupKilled C Q D w lam hν hg hQ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← braidingValue_crossedDiagram hν hg hQ τ r]
    have hb := mem_closure_of_prodTmul_eq_zero hν hg hQ hmod h
    generalize crossedDiagram hν hg hQ τ r = b at hb ⊢
    induction hb using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨z, hz, b', rfl⟩ := hb
      obtain ⟨y, rfl⟩ := toBelow_surjective hν hg hQ z
      obtain ⟨rz, rfl⟩ := cornerValue_surjective y
      rw [braidingValue_smul]
      exact Submodule.subset_span
        ⟨rz, _, hz, congrArg (· * _) (val_algebraValue_belowValue hν hg hQ rz)⟩
    | zero => simp
    | add b b' _ _ h h' => rw [map_add]; exact add_mem h h'
    | neg b _ h => rw [map_neg]; exact neg_mem h
  obtain ⟨x, hx, hx0⟩ : ∃ x, orderedValue hQ τ x =
      orderedValue hQ τ r * blockUnit hQ.toOther lam (μ + g) τ ∧
        crossedClass (D := D) hν hg hQ τ x = 0 := by
    generalize orderedValue hQ τ r = y at h ⊢
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨rz, c, hz, rfl⟩ := hy
      obtain ⟨c, rfl⟩ := blockMap_surjective c
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ c
      set U := redUnit hQ.toOther lam (μ + g)
      have hUU : U * U = U := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
      refine ⟨U * rz * U * c, ?_, ?_⟩
      · rw [orderedValue_apply, blockUnit, orderUnit_one]
        simp only [colourValue, AlgHom.comp_apply, ← map_mul, ← mul_assoc, U,
          (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq]
      · show prodTmul (cupBimodule C Q D w lam 0 ν)
          (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) _
            (crossedDiagram hν hg hQ τ _) = 0
        rw [crossedDiagram_mul hν hg hQ τ (by simp only [← mul_assoc]; rw [mul_assoc, hUU])]
        refine (prodTmul_frontClass_smul _ _).trans ?_
        rw [show belowValue C Q w lam hν hg hQ (U * rz * U) =
            belowValue C Q w lam hν hg hQ rz from
          congrArg (toBelow C Q w lam 0 hν hg hQ) (cornerValue_redUnit_mul_mul rz), hz]
        exact DFunLike.congr_fun (map_zero (prodTmul _ _)) _
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add y y' _ _ h h' =>
      obtain ⟨x, hx, hx0⟩ := h
      obtain ⟨x', hx', hx0'⟩ := h'
      refine ⟨x + x', by rw [map_add, hx, hx', add_mul], ?_⟩
      rw [map_add, hx0, hx0', add_zero]
    | smul a y _ h =>
      obtain ⟨x, hx, hx0⟩ := h
      exact ⟨a • x, by rw [map_smul, hx, smul_mul_assoc], by rw [map_smul, hx0, smul_zero]⟩
  have : crossedDiagram hν hg hQ τ x = crossedDiagram hν hg hQ τ r := by
    refine braidingValue_injective hν hg hQ τ ?_
    rw [braidingValue_crossedDiagram, braidingValue_crossedDiagram, hx, orderedValue_apply,
      mul_assoc, mul_assoc, (isIdempotentElem_blockUnit _).eq]
  refine Eq.trans ?_ hx0
  exact congrArg (prodTmul (cupBimodule C Q D w lam 0 ν)
    (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0))
    (frontClass C Q D w lam ν 1)) this.symm

/-- **A diagram goes to zero exactly when it is killed in the box or beside it.** -/
theorem crossedClass_eq_zero_iff (hmod : HasCapModules C Q D w lam 0 ν)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (l + 1)) c))
    (y : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
        embedContent (restColour (0 : Fin (l + 1))) μ l))
    (S : Finset (Triple (μ + g) (l + 2)))
    (hy : y = y * (Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)).symm
      (∑ z ∈ S, Canon.KLR.e _ (orderSeq (μ + g) τ z))) :
    crossedClass (D := D) hν hg hQ τ (Canon.KLR.weightCast _
        (embedContent_add (0 : Fin (l + 1)) μ g) (restTop lam μ g hQ * y)) = 0 ↔
      restTop lam μ g hQ * y ∈
        juxtaposedKilled hQ.toOther lam 0 μ g (boxSubmodule C Q D w lam hg hQ) := by
  rw [crossedClass_eq_zero_iff_mem_cupKilled hν hg hQ hmod]
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lam)
    (embedContent_add (0 : Fin (l + 1)) μ g) with hφ
  set U := redUnit hQ.toOther lam (μ + g)
  let s (z : Triple (μ + g) (l + 2)) : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1)))
      g 2
      + embedContent (restColour (0 : Fin (l + 1))) μ l) :=
    ⟨(orderSeq (μ + g) τ z).1, (orderSeq (μ + g) τ z).2.trans
      (congrArg _ (embedContent_add (0 : Fin (l + 1)) μ g).symm)⟩
  have hs : ∀ z, φ (Canon.KLR.e _ (s z)) = Canon.KLR.e _ (orderSeq (μ + g) τ z) := fun z => by
    rw [hφ, Canon.KLR.weightCast_e]
  have hk : ∀ z, KeepsOrders (s z) := fun z => keepsOrders_orderSeq hbox hrest rfl
  have hsum : restTop lam μ g hQ * y =
      ∑ z ∈ S, restTop lam μ g hQ * y * Canon.KLR.e _ (s z) := by
    conv_lhs => rw [hy, map_sum, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [← hs, AlgEquiv.symm_apply_apply]
  -- the value at one sequence
  have hval : ∀ z, orderedValue hQ τ (φ (restTop lam μ g hQ * y * Canon.KLR.e _ (s z))) =
      colourValue hQ.toOther lam (μ + g) (U * φ (restTop lam μ g hQ * y * Canon.KLR.e _ (s z))) :=
    fun z => by
    have he : Canon.KLR.e (extParams hQ.toOther lam) (orderSeq (μ + g) τ z) *
        ∑ z' : Triple (μ + g) (l + 2), Canon.KLR.e _ (orderSeq (μ + g) τ z') =
          Canon.KLR.e _ (orderSeq (μ + g) τ z) := by
      rw [Finset.mul_sum, Finset.sum_eq_single z]
      · exact Canon.KLR.e_mul_self _ _
      · exact fun z' _ hne => Canon.KLR.e_mul_of_ne _
          fun e => hne (orderSeq_injective (μ + g) τ e).symm
      · simp
    rw [orderedValue_apply, blockUnit, orderUnit_one, blockUnit, orderUnit]
    simp only [colourValue, AlgHom.comp_apply, ← map_mul]
    rw [map_mul φ, hs, mul_assoc (φ _), he]
  constructor
  · intro h
    rw [hsum]
    refine sum_mem fun z hz => (colourValue_mem_cupKilled_iff hν hg hQ hmod (hk z) y).1 ?_
    rw [← hval]
    have := mul_mem_cupKilled hν hg hQ h (colourValue hQ.toOther lam (μ + g)
      (Canon.KLR.e _ (orderSeq (μ + g) τ z)))
    convert this using 1
    rw [orderedValue_apply, orderedValue_apply, map_mul φ, hs, map_mul (redQuotientMap _ _ _),
      map_mul (blockMap _ _ _)]
    have hEz : blockUnit hQ.toOther lam (μ + g) τ *
        colourValue hQ.toOther lam (μ + g) (Canon.KLR.e _ (orderSeq (μ + g) τ z)) =
          colourValue hQ.toOther lam (μ + g) (Canon.KLR.e _ (orderSeq (μ + g) τ z)) *
            blockUnit hQ.toOther lam (μ + g) τ := by
      rw [blockUnit, orderUnit]
      simp only [colourValue, AlgHom.comp_apply, ← map_mul]
      refine congrArg _ (congrArg _ ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rcases eq_or_ne (orderSeq (μ + g) τ z') (orderSeq (μ + g) τ z) with e | e
      · rw [e]
      · rw [Canon.KLR.e_mul_of_ne _ e, Canon.KLR.e_mul_of_ne _ e.symm]
    simp only [colourValue, AlgHom.comp_apply] at hEz ⊢
    simp only [mul_assoc, hEz]
  · intro h
    rw [hsum, map_sum, map_sum]
    refine sum_mem fun z _ => ?_
    rw [hval]
    exact (colourValue_mem_cupKilled_iff hν hg hQ hmod (hk z) y).2
      (mul_mem_juxtaposeKilled _ _ h _)

/-- The classes are all of the product. -/
theorem crossedClass_surjective (hmod : HasCapModules C Q D w lam 0 ν) :
    Function.Surjective (crossedClass (D := D) hν hg hQ τ) := fun m => by
  induction m using tmulHom_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨r', rfl⟩ := hb
    exact ⟨r + r', map_add _ r r'⟩
  | tmul m b =>
    obtain ⟨z, rfl⟩ := frontClass_surjective hν hg hQ hmod m
    obtain ⟨r, hr⟩ := crossedDiagram_surjective hν hg hQ τ (z • b)
    refine ⟨r, ?_⟩
    show prodTmul (cupBimodule C Q D w lam 0 ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) _
        (crossedDiagram hν hg hQ τ r) = _
    rw [hr]
    exact prodTmul_frontClass_smul z b

/-- The algebra below multiplies the diagram by its value in the order of `τ`. -/
theorem op_smul_crossedClass
    (a : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))
    (r r' : RedAlgebra hQ.toOther lam (μ + g))
    (hr' : blockMap hQ.toOther lam (μ + g) (redQuotientMap hQ.toOther lam (μ + g) r') =
      (algebraValue hQ lam (toMultiset_add_capContent C w lam 0 hν hg) τ rfl a).val) :
    op a • crossedClass (D := D) hν hg hQ τ r = 
      crossedClass (D := D) hν hg hQ τ (r * r') := by
  show prodTmul (cupBimodule C Q D w lam 0 ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) _
        (op a • crossedDiagram hν hg hQ τ r) =
    prodTmul (cupBimodule C Q D w lam 0 ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) _
        (crossedDiagram hν hg hQ τ (r * r'))
  refine congrArg _ (braidingValue_injective hν hg hQ τ ?_)
  rw [braidingValue_op_smul hQ lam (toMultiset_add_capContent C w lam 0 hν hg) 1 τ
      (lam' := lam) comp_one_inv (mul_one τ).symm rfl,
    braidingValue_crossedDiagram, braidingValue_crossedDiagram, orderedValue_apply,
    orderedValue_apply, map_mul (redQuotientMap _ _ _), map_mul (blockMap _ _ _), hr']
  set A := algebraValue hQ lam (toMultiset_add_capContent C w lam 0 hν hg) τ rfl a
  simp only [mul_assoc, IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self]

end FloerLinks.Webster.CupFirst

end
