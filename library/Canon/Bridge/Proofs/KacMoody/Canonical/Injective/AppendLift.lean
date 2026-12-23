import Canon.Bridge.Proofs.KacMoody.Canonical.Injective.JuxtaposeIdeal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CornerMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.OneRedStrand

/-!
# KLR diagrams on the right in the extended KLR algebra

Putting KLR diagrams of the old colours to the right of diagrams of the extended datum is
carried by the map onto `T^lam` to putting them to the right of Stendhal diagrams.

## Main definitions

* `Canon.Stendhal.blackLift`: KLR diagrams as diagrams of the extended datum.
* `Canon.Stendhal.appendLift`: juxtaposition with them on the right.

## Main statements

* `Canon.Stendhal.cornerMap_appendLift`: it becomes `appendBlack` in `T^lam`.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace Canon.Stendhal

universe u v

open scoped TensorProduct
open scoped Classical
open KLR (KLRAlgebra)

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν μ : I →₀ ℕ)

/-- KLR diagrams as diagrams of the extended datum. -/
def blackLift : KLRAlgebra P μ ≃ₐ[k] KLRAlgebra (extParams P lam) (μ.mapDomain Sum.inl) :=
  KLR.relabel (extParams P lam) (J := I) ⟨Sum.inl, Sum.inl_injective⟩ rfl

/-- The weight of a juxtaposition of the two kinds of contents. -/
lemma redContent_add_mapDomain :
    redContent ν ℓ + μ.mapDomain Sum.inl = redContent (ν + μ) ℓ := by
  rw [redContent, redContent, Finsupp.mapDomain_add, add_right_comm]

variable {P lam ν μ}

@[simp] lemma blackLift_e (t : KLR.Seq μ) : blackLift P lam μ (KLR.e P t) =
    KLR.e (extParams P lam) (KLR.seqEquiv ⟨Sum.inl, Sum.inl_injective⟩ rfl t) :=
  KLR.relabel_e (extParams P lam) _ rfl t

@[simp] lemma blackLift_x (a : ℕ) :
    blackLift P lam μ (KLR.x P μ a) = KLR.x (extParams P lam) (μ.mapDomain Sum.inl) a :=
  KLR.relabel_x (extParams P lam) _ rfl a

@[simp] lemma blackLift_tau (a : ℕ) :
    blackLift P lam μ (KLR.tau P μ a) = KLR.tau (extParams P lam) (μ.mapDomain Sum.inl) a :=
  KLR.relabel_tau (extParams P lam) _ rfl a

/-- A diagram of the extended datum with a KLR diagram to its right. -/
def appendLift (y : RedAlgebra P lam ν) (r : KLRAlgebra P μ) : RedAlgebra P lam (ν + μ) :=
  KLR.weightCast (extParams P lam) (redContent_add_mapDomain ν μ)
    (KLR.juxtapose (extParams P lam) _ _ (y ⊗ₜ blackLift P lam μ r))

lemma appendLift_mul (y y' : RedAlgebra P lam ν) (r r' : KLRAlgebra P μ) :
    appendLift (y * y') (r * r') = appendLift y r * appendLift y' r' := by
  rw [appendLift, appendLift, appendLift, ← map_mul, map_mul (blackLift P lam μ),
    KLR.juxtapose_mul_mul]

lemma appendLift_add (y y' : RedAlgebra P lam ν) (r : KLRAlgebra P μ) :
    appendLift (y + y') r = appendLift y r + appendLift y' r := by
  simp [appendLift, TensorProduct.add_tmul]

lemma appendLift_add_right (y : RedAlgebra P lam ν) (r r' : KLRAlgebra P μ) :
    appendLift y (r + r') = appendLift y r + appendLift y r' := by
  simp [appendLift, TensorProduct.tmul_add]

lemma appendLift_smul (c : k) (y : RedAlgebra P lam ν) (r : KLRAlgebra P μ) :
    appendLift (c • y) r = c • appendLift y r := by
  simp [appendLift, ← TensorProduct.smul_tmul']

lemma appendLift_smul_right (c : k) (y : RedAlgebra P lam ν) (r : KLRAlgebra P μ) :
    appendLift y (c • r) = c • appendLift y r := by
  simp [appendLift]

lemma appendLift_zero (r : KLRAlgebra P μ) :
    appendLift (0 : RedAlgebra P lam ν) r = 0 := by
  simp [appendLift]

/-- The colour sequence of a juxtaposition. -/
def appendSeq (s : KLR.Seq (redContent ν ℓ)) (t : KLR.Seq μ) :
    KLR.Seq (redContent (ν + μ) ℓ) :=
  ⟨s.1 ++ t.1.map Sum.inl, by
    rw [← Multiset.coe_add, s.2, ← Multiset.map_coe, t.2, ← redContent_add_mapDomain, map_add,
      ← Finsupp.toMultiset_map]⟩

lemma appendLift_e (s : KLR.Seq (redContent ν ℓ)) (t : KLR.Seq μ) :
    appendLift (KLR.e (extParams P lam) s) (KLR.e P t) =
      KLR.e (extParams P lam) (appendSeq s t) := by
  rw [appendLift, blackLift_e, KLR.juxtapose_e, KLR.weightCast_e]
  exact congrArg _ (KLR.Seq.ext rfl)

lemma colours_map_some : ∀ (m : ℕ) (l : List I),
    colours m (l.map some) = l.map (Sum.inl : I → I ⊕ ℕ)
  | _, [] => rfl
  | m, i :: l => by simp [colours, colours_map_some m l]

/-- A juxtaposed sequence is that of a triple exactly when its left part is. -/
lemma appendSeq_mem_range_toSeq (s : KLR.Seq (redContent ν ℓ)) (t : KLR.Seq μ) :
    (∃ z : Triple (ν + μ) ℓ, z.toSeq = appendSeq s t) ↔ ∃ w : Triple ν ℓ, w.toSeq = s := by
  constructor
  · rintro ⟨z, hz⟩
    have hz' : colours 0 z.1 = s.1 ++ t.1.map Sum.inl := congrArg KLR.Seq.val hz
    let w : Triple ν ℓ := ⟨s.1.map strandOfColour, by
      rw [← Multiset.map_coe, s.2, toMultiset_redContent, Multiset.map_add, Multiset.map_map,
        Multiset.map_map]
      congr 1
      exact (Multiset.map_const' _ _).trans (by rw [Multiset.card_range])⟩
    have hz1 : z.1 = w.1 ++ t.1.map some := by
      have := congrArg (List.map strandOfColour) hz'
      rw [map_strandOfColour_colours, List.map_append, List.map_map] at this
      exact this
    refine ⟨w, KLR.Seq.ext (List.append_cancel_right (bs := t.1.map Sum.inl) ?_)⟩
    rw [← hz', hz1, colours_append, colours_map_some]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨(w.append (Triple.ofSeq t) : Triple (ν + μ) ℓ), KLR.Seq.ext ?_⟩
    show colours 0 (w.1 ++ t.1.map some) = colours 0 w.1 ++ _
    rw [colours_append, colours_map_some]

/-- The idempotent of triples keeps or kills the idempotent of a colour sequence. -/
lemma redUnit_mul_e (q : KLR.Seq (redContent ν ℓ)) :
    redUnit P lam ν * KLR.e (extParams P lam) q =
      if ∃ w : Triple ν ℓ, w.toSeq = q then KLR.e (extParams P lam) q else 0 := by
  split_ifs with h
  · obtain ⟨w, rfl⟩ := h
    exact redUnit_mul_toSeq w
  · rw [redUnit, Finset.sum_mul]
    exact Finset.sum_eq_zero fun w _ => KLR.e_mul_of_ne _ fun e => h ⟨w, e⟩

lemma e_mul_redUnit (q : KLR.Seq (redContent ν ℓ)) :
    KLR.e (extParams P lam) q * redUnit P lam ν =
      if ∃ w : Triple ν ℓ, w.toSeq = q then KLR.e (extParams P lam) q else 0 := by
  split_ifs with h
  · obtain ⟨w, rfl⟩ := h
    exact toSeq_mul_redUnit w
  · rw [redUnit, Finset.mul_sum]
    exact Finset.sum_eq_zero fun w _ => KLR.e_mul_of_ne _ fun e => h ⟨w, e.symm⟩

variable (P lam ν μ) in
lemma appendLift_one_one :
    appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) =
      ∑ s : KLR.Seq (redContent ν ℓ), ∑ t : KLR.Seq μ,
        KLR.e (extParams P lam) (appendSeq s t) := by
  simp only [← appendLift_e]
  rw [appendLift, map_one, ← KLR.sum_e (extParams P lam) (ν := redContent ν ℓ),
    TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [appendLift]
  rw [← map_sum, ← map_sum, ← TensorProduct.tmul_sum, ← map_sum, KLR.sum_e, map_one]

lemma appendLift_redUnit_one :
    appendLift (redUnit P lam ν) (1 : KLRAlgebra P μ) =
        redUnit P lam (ν + μ) * appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) ∧
      appendLift (redUnit P lam ν) (1 : KLRAlgebra P μ) =
        appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) * redUnit P lam (ν + μ) := by
  have h : ∀ s : KLR.Seq (redContent ν ℓ),
      appendLift (redUnit P lam ν * KLR.e (extParams P lam) s) (1 : KLRAlgebra P μ) =
        ∑ t : KLR.Seq μ, if ∃ w : Triple ν ℓ, w.toSeq = s then
          KLR.e (extParams P lam) (appendSeq s t) else 0 := fun s => by
    rw [redUnit_mul_e]
    split_ifs
    · simp only [← appendLift_e]
      simp only [appendLift]
      rw [← map_sum, ← map_sum, ← TensorProduct.tmul_sum, ← map_sum, KLR.sum_e]
    · simp [appendLift_zero]
  have hU : appendLift (redUnit P lam ν) (1 : KLRAlgebra P μ) =
      ∑ s : KLR.Seq (redContent ν ℓ),
        appendLift (redUnit P lam ν * KLR.e (extParams P lam) s) (1 : KLRAlgebra P μ) := by
    simp only [appendLift]
    rw [← map_sum, ← map_sum, ← TensorProduct.sum_tmul, ← Finset.mul_sum, KLR.sum_e, mul_one]
  constructor <;> rw [hU, appendLift_one_one]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [redUnit_mul_e]
    exact if_congr (appendSeq_mem_range_toSeq s t).symm rfl rfl
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [e_mul_redUnit]
    exact if_congr (appendSeq_mem_range_toSeq s t).symm rfl rfl

/-- The idempotent of triples cuts out a juxtaposition from its left factor. -/
lemma redUnit_mul_appendLift_mul_redUnit (y : RedAlgebra P lam ν) (r : KLRAlgebra P μ) :
    redUnit P lam (ν + μ) * appendLift y r * redUnit P lam (ν + μ) =
      appendLift (redUnit P lam ν * y * redUnit P lam ν) r := by
  conv_lhs => rw [← one_mul y, ← one_mul r, ← mul_one (1 * y), ← mul_one (1 * r)]
  conv_rhs => rw [← one_mul r, ← mul_one (1 * r)]
  simp only [appendLift_mul]
  rw [appendLift_redUnit_one.1]
  conv_rhs => arg 2; rw [← appendLift_redUnit_one.1, appendLift_redUnit_one.2]
  simp only [mul_assoc]

/-- Juxtapositions with multiples of red dots are multiples of red dots. -/
lemma appendLift_mem_redIdeal {z : RedAlgebra P lam ν} (hz : z ∈ redIdeal P lam ν)
    (r : KLRAlgebra P μ) : appendLift z r ∈ redIdeal P lam (ν + μ) := by
  induction hz using Submodule.span_induction generalizing r with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    show appendLift (redDot P lam ν (m : ℕ)) r ∈ _
    have hm : (Sum.inr (m : ℕ) : I ⊕ ℕ) ∈ (redContent ν ℓ).support := by
      rw [← Finsupp.mem_toMultiset, toMultiset_redContent, Multiset.mem_add]
      exact .inr (Multiset.mem_map_of_mem _ (Multiset.mem_range.2 m.2))
    have hcast : ∀ {α β : I ⊕ ℕ →₀ ℕ} (h : α = β),
        KLR.weightCast (extParams P lam) h (∑ s : KLR.Seq α,
          KLR.x (extParams P lam) α (s.1.idxOf (Sum.inr (m : ℕ))) *
            KLR.e (extParams P lam) s) =
        ∑ s : KLR.Seq β, KLR.x (extParams P lam) β (s.1.idxOf (Sum.inr (m : ℕ))) *
            KLR.e (extParams P lam) s := fun h => by subst h; rfl
    have e : appendLift (redDot P lam ν (m : ℕ)) (1 : KLRAlgebra P μ) =
        appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) *
          redDot P lam (ν + μ) (m : ℕ) := by
      rw [appendLift, appendLift, map_one, redDot, redDot,
        ← KLR.concatUnit_mul_sum_dot_left (extParams P lam) _ hm, KLR.juxtapose_one, map_mul,
        hcast]
    rw [show redDot P lam ν (m : ℕ) = 1 * redDot P lam ν (m : ℕ) from (one_mul _).symm,
      show r = r * 1 from (mul_one r).symm, appendLift_mul, e, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  | zero => rw [appendLift_zero]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [appendLift_add]; exact add_mem (hx r) (hx' r)
  | smul c x _ hx =>
    rw [smul_eq_mul, show r = r * 1 from (mul_one r).symm, appendLift_mul]
    exact Ideal.mul_mem_left _ _ (hx 1)

/-- Juxtapositions of diagrams that vanish in `T^lam` vanish. -/
theorem cornerMap_appendLift_eq_zero {y : RedAlgebra P lam ν} (hy : cornerMap P lam ν y = 0)
    (r : KLRAlgebra P μ) : cornerMap P lam (ν + μ) (appendLift y r) = 0 := by
  rw [← cornerMap_redUnit_mul_mul, redUnit_mul_appendLift_mul_redUnit]
  obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (cornerMap_eq_zero_iff.1 hy)
  rw [← hbz, appendLift_add, map_add]
  have h1 : cornerMap P lam (ν + μ) (appendLift b r) = 0 := by
    refine cornerMap_eq_zero_of_mem_blackFirst ?_
    clear hbz
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, c, f, i, l, hf, rfl⟩ := hx
      rw [show r = r * 1 * 1 by simp, appendLift_mul, appendLift_mul]
      refine mul_mul_mem_blackFirst ?_ _ _
      have e : appendLift (KLR.e (extParams P lam) f) (1 : KLRAlgebra P μ) =
          ∑ t : KLR.Seq μ, KLR.e (extParams P lam) (appendSeq f t) := by
        simp only [← appendLift_e]
        simp only [appendLift]
        rw [← map_sum, ← map_sum, ← TensorProduct.tmul_sum, ← map_sum, KLR.sum_e]
      rw [e]
      refine sum_mem fun t _ => Submodule.subset_span
        ⟨1, 1, appendSeq f t, i, l ++ t.1.map Sum.inl, ?_, by simp⟩
      show f.1 ++ _ = _
      rw [hf, List.cons_append]
    | zero => rw [appendLift_zero]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [appendLift_add]; exact add_mem hx hx'
    | smul c x _ hx => rw [appendLift_smul]; exact Submodule.smul_mem _ c hx
  have h2 : appendLift z r ∈ redIdeal P lam (ν + μ) := appendLift_mem_redIdeal hz r
  rw [h1, cornerMap_eq_zero_of_mem_redIdeal h2, add_zero]

lemma cornerMap_appendLift_mul (y y' : RedAlgebra P lam ν) (r r' : KLRAlgebra P μ) :
    cornerMap P lam (ν + μ) (appendLift (y * redUnit P lam ν * y') (r * r')) =
      cornerMap P lam (ν + μ) (appendLift y r) *
        cornerMap P lam (ν + μ) (appendLift y' r') := by
  rw [show r * r' = r * 1 * r' by simp, appendLift_mul, appendLift_mul,
    appendLift_redUnit_one.1, mul_assoc, mul_assoc (redUnit P lam (ν + μ)), ← appendLift_mul,
    one_mul, one_mul, ← mul_assoc, cornerMap_mul]

lemma cornerMap_redUnit : cornerMap P lam ν (redUnit P lam ν) = 1 := by
  rw [redUnit, map_sum]
  simp only [cornerMap_e, TensorProductAlgebra.e]
  rw [← map_sum, StendhalAlgebra.sum_e, map_one]

/-- Independence of the lift. -/
lemma cornerMap_appendLift_congr {y y' : RedAlgebra P lam ν}
    (h : cornerMap P lam ν y = cornerMap P lam ν y') (r : KLRAlgebra P μ) :
    cornerMap P lam (ν + μ) (appendLift y r) = cornerMap P lam (ν + μ) (appendLift y' r) := by
  have h0 : cornerMap P lam ν ((-1 : k) • y' + y) = 0 := by
    rw [map_add, map_smul, h, neg_one_smul, neg_add_cancel]
  have := cornerMap_appendLift_eq_zero h0 r
  rwa [appendLift_add, appendLift_smul, map_add, map_smul, neg_one_smul, neg_add_eq_zero,
    eq_comm] at this

/-- Multiplying by the juxtaposed units may be done through the idempotent of triples. -/
lemma cornerMap_mul_appendLift_one (X : RedAlgebra P lam (ν + μ)) :
    cornerMap P lam (ν + μ) (X * appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ)) =
      cornerMap P lam (ν + μ) X *
        cornerMap P lam (ν + μ) (appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ)) := by
  rw [← cornerMap_mul, ← cornerMap_redUnit_mul_mul]
  conv_rhs => rw [← cornerMap_redUnit_mul_mul]
  simp only [mul_assoc]
  rw [← appendLift_redUnit_one.2, appendLift_redUnit_one.1, ← mul_assoc (redUnit P lam (ν + μ))
    (redUnit P lam (ν + μ)), (isIdempotentElem_redUnit P lam (ν + μ)).eq]

lemma cornerMap_appendLift_toSeq (w : Triple ν ℓ) (t : KLR.Seq μ) :
    cornerMap P lam (ν + μ) (appendLift (KLR.e (extParams P lam) w.toSeq) (KLR.e P t)) =
      TensorProductAlgebra.appendBlack P lam ν μ
        (TensorProductAlgebra.e P lam w ⊗ₜ KLR.e P t) := by
  rw [appendLift_e, TensorProductAlgebra.appendBlack_e,
    show appendSeq w.toSeq t = (w.append (Triple.ofSeq t) : Triple (ν + μ) ℓ).toSeq from
      KLR.Seq.ext (by
        show _ = colours 0 (w.1 ++ t.1.map some)
        rw [colours_append, colours_map_some]
        rfl)]
  exact cornerMap_e _

lemma cornerMap_appendLift_one :
    cornerMap P lam (ν + μ) (appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ)) =
      TensorProductAlgebra.appendBlack P lam ν μ (1 ⊗ₜ (1 : KLRAlgebra P μ)) := by
  rw [cornerMap_appendLift_congr (y' := redUnit P lam ν) (by
    rw [← cornerMap_redUnit_mul_mul, mul_one, (isIdempotentElem_redUnit P lam ν).eq])]
  have e1 : (1 : TensorProductAlgebra P lam ν) = ∑ w, TensorProductAlgebra.e P lam w := by
    rw [← cornerMap_redUnit, redUnit, map_sum]
    exact Finset.sum_congr rfl fun w _ => cornerMap_e w
  conv_rhs => rw [e1, TensorProduct.sum_tmul, map_sum]
  simp only [appendLift, redUnit, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← KLR.sum_e P (ν := μ), TensorProduct.tmul_sum, map_sum, map_sum,
    TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => cornerMap_appendLift_toSeq w t

lemma appendBlack_ofStendhal (t : StendhalAlgebra P lam ν) (r : KLRAlgebra P μ) :
    TensorProductAlgebra.appendBlack P lam ν μ
        (TensorProductAlgebra.ofStendhal P lam ν t ⊗ₜ r) =
      TensorProductAlgebra.ofStendhal P lam (ν + μ)
        (((Placement.left (ℓ := ℓ) (m := 0) ν μ lam).hom P t) *
          ((Placement.right (ℓ := ℓ) (m := 0) ν μ lam).hom P
            (StendhalAlgebra.ofKLR P μ (fun b => lam (Fin.natAdd ℓ b)) r))) :=
  TensorProductAlgebra.juxtapose_ofStendhal P (ℓ := ℓ) (m := 0) lam ν μ t _

lemma appendBlack_one_one :
    TensorProductAlgebra.appendBlack P lam ν μ (1 ⊗ₜ (1 : KLRAlgebra P μ)) =
      TensorProductAlgebra.ofStendhal P lam (ν + μ)
        ((Placement.left (ℓ := ℓ) (m := 0) ν μ lam).unit P) := by
  rw [← map_one (TensorProductAlgebra.ofStendhal P lam ν), appendBlack_ofStendhal,
    map_one (StendhalAlgebra.ofKLR P μ _),
    Placement.hom_one, Placement.hom_one,
    ← Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν μ lam P,
    Placement.unit_mul_unit]

lemma cornerMap_appendLift_left (y : RedAlgebra P lam ν) :
    cornerMap P lam (ν + μ) (appendLift y (1 : KLRAlgebra P μ)) =
      TensorProductAlgebra.appendBlack P lam ν μ
        (cornerMap P lam ν y ⊗ₜ (1 : KLRAlgebra P μ)) := by
  obtain ⟨t, ht⟩ := TensorProductAlgebra.ofStendhal_surjective P lam (cornerMap P lam ν y)
  rw [← ht]
  replace ht := ht.symm
  induction t using StendhalAlgebra.induction generalizing y with
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at ht ⊢
    rw [cornerMap_appendLift_congr (y' := c • 1) (by
      rw [ht, map_smul, ← cornerMap_redUnit_mul_mul (1 : RedAlgebra P lam ν), mul_one,
        (isIdempotentElem_redUnit P lam ν).eq, cornerMap_redUnit]), appendLift_smul, map_smul,
      cornerMap_appendLift_one, ← map_smul, TensorProduct.smul_tmul']
  | add t t' h h' =>
    obtain ⟨y₁, hy₁⟩ := cornerMap_surjective (TensorProductAlgebra.ofStendhal P lam ν t)
    obtain ⟨y₂, hy₂⟩ := cornerMap_surjective (TensorProductAlgebra.ofStendhal P lam ν t')
    rw [cornerMap_appendLift_congr (y' := y₁ + y₂) (by rw [ht, map_add, map_add, hy₁, hy₂]),
      appendLift_add, map_add, h y₁ hy₁, h' y₂ hy₂, map_add, TensorProduct.add_tmul, map_add]
  | mul t t' h h' =>
    obtain ⟨y₁, hy₁⟩ := cornerMap_surjective (TensorProductAlgebra.ofStendhal P lam ν t)
    obtain ⟨y₂, hy₂⟩ := cornerMap_surjective (TensorProductAlgebra.ofStendhal P lam ν t')
    rw [cornerMap_appendLift_congr (y' := y₁ * redUnit P lam ν * y₂) (by
      rw [ht, cornerMap_mul, map_mul, hy₁, hy₂]),
      show (1 : KLRAlgebra P μ) = 1 * 1 from (one_mul 1).symm, cornerMap_appendLift_mul,
      h y₁ hy₁, h' y₂ hy₂, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, map_mul]
  | e w =>
    rw [cornerMap_appendLift_congr (y' := KLR.e (extParams P lam) w.toSeq)
      (ht.trans (cornerMap_e w).symm), ← KLR.sum_e P (ν := μ), TensorProduct.tmul_sum, map_sum,
      appendLift, map_sum, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => cornerMap_appendLift_toSeq w t
  | x a =>
    rw [cornerMap_appendLift_congr (y' := KLR.x (extParams P lam) _ a)
      (ht.trans (cornerMap_x a).symm)]
    rcases lt_or_ge a (KLR.size ν + ℓ) with ha | ha
    · have e : appendLift (KLR.x (extParams P lam) (redContent ν ℓ) a) (1 : KLRAlgebra P μ) =
          KLR.x (extParams P lam) _ a *
            appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) := by
        rw [appendLift, appendLift, map_one,
          KLR.juxtapose_x_one _ (by rwa [size_redContent]), map_mul, KLR.weightCast_x,
          KLR.juxtapose_one]
      rw [e, cornerMap_mul_appendLift_one, cornerMap_x, cornerMap_appendLift_one,
        appendBlack_one_one, appendBlack_ofStendhal,
    map_one (StendhalAlgebra.ofKLR P μ _), Placement.hom_one,
        ← Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν μ lam P]
      erw [(Placement.left (ℓ := ℓ) (m := 0) ν μ lam).hom_x P ha]
      rw [mul_assoc, Placement.unit_mul_unit, map_mul]
      simp [Placement.left]
    · rw [KLR.x_out _ (by rwa [size_redContent]), StendhalAlgebra.x_out P lam ha, map_zero,
        appendLift_zero, map_zero, TensorProduct.zero_tmul, map_zero]
  | tau a =>
    rw [cornerMap_appendLift_congr (y' := KLR.tau (extParams P lam) _ a)
      (ht.trans (cornerMap_tau a).symm)]
    rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with ha | ha
    · have e : appendLift (KLR.tau (extParams P lam) (redContent ν ℓ) a) (1 : KLRAlgebra P μ) =
          KLR.tau (extParams P lam) _ a *
            appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) := by
        rw [appendLift, appendLift, map_one,
          KLR.juxtapose_tau_one _ (by rwa [size_redContent]), map_mul, KLR.weightCast_tau,
          KLR.juxtapose_one]
      rw [e, cornerMap_mul_appendLift_one, cornerMap_tau, cornerMap_appendLift_one,
        appendBlack_one_one, appendBlack_ofStendhal,
    map_one (StendhalAlgebra.ofKLR P μ _), Placement.hom_one,
        ← Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν μ lam P]
      erw [(Placement.left (ℓ := ℓ) (m := 0) ν μ lam).hom_tau P ha]
      rw [mul_assoc, Placement.unit_mul_unit, map_mul]
      simp [Placement.left]
    · rw [KLR.tau_out _ (by rwa [size_redContent]), StendhalAlgebra.tau_out P lam ha, map_zero,
        appendLift_zero, map_zero, TensorProduct.zero_tmul, map_zero]

lemma cornerMap_appendLift_right (r : KLRAlgebra P μ) :
    cornerMap P lam (ν + μ) (appendLift (1 : RedAlgebra P lam ν) r) =
      TensorProductAlgebra.appendBlack P lam ν μ (1 ⊗ₜ r) := by
  induction r using KLR.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, appendLift_smul_right, map_smul, cornerMap_appendLift_one,
      TensorProduct.tmul_smul, map_smul]
  | add r r' h h' => rw [appendLift_add_right, map_add, h, h', TensorProduct.tmul_add, map_add]
  | mul r r' h h' =>
    have e : cornerMap P lam ν (1 : RedAlgebra P lam ν) =
        cornerMap P lam ν (1 * redUnit P lam ν * 1) := by
      rw [one_mul, mul_one, cornerMap_redUnit, ← cornerMap_redUnit_mul_mul, mul_one,
        (isIdempotentElem_redUnit P lam ν).eq, cornerMap_redUnit]
    rw [cornerMap_appendLift_congr e, cornerMap_appendLift_mul, h, h', ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | e t =>
    rw [cornerMap_appendLift_congr (y' := redUnit P lam ν) (by
      rw [← cornerMap_redUnit_mul_mul, mul_one, (isIdempotentElem_redUnit P lam ν).eq])]
    have e1 : (1 : TensorProductAlgebra P lam ν) = ∑ w, TensorProductAlgebra.e P lam w := by
      rw [← cornerMap_redUnit, redUnit, map_sum]
      exact Finset.sum_congr rfl fun w _ => cornerMap_e w
    conv_rhs => rw [e1, TensorProduct.sum_tmul, map_sum]
    simp only [appendLift, redUnit, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun w _ => cornerMap_appendLift_toSeq w t
  | x a =>
    rcases lt_or_ge a (KLR.size μ) with ha | ha
    · have e : appendLift (1 : RedAlgebra P lam ν) (KLR.x P μ a) =
          KLR.x (extParams P lam) _ (KLR.size ν + ℓ + a) *
            appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) := by
        rw [appendLift, appendLift, blackLift_x, map_one, KLR.juxtapose_one_x, map_mul,
          KLR.weightCast_x, KLR.juxtapose_one, size_redContent]
      rw [e, cornerMap_mul_appendLift_one, cornerMap_x, cornerMap_appendLift_one,
        appendBlack_one_one, ← map_one (TensorProductAlgebra.ofStendhal P lam ν),
        appendBlack_ofStendhal, StendhalAlgebra.ofKLR_x, Placement.hom_one,
        Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν μ lam P, ← Placement.hom_one (π :=
          Placement.right (ℓ := ℓ) (m := 0) ν μ lam), ← map_mul
        ((Placement.right (ℓ := ℓ) (m := 0) ν μ lam).hom P), one_mul, Placement.hom_one,
        Placement.hom_x _ _ (show a < KLR.size μ + 0 from ha), map_mul]
      simp [Placement.right]
    · rw [KLR.x_out P ha]
      simp [appendLift]
  | tau a =>
    rcases lt_or_ge (a + 1) (KLR.size μ) with ha | ha
    · have e : appendLift (1 : RedAlgebra P lam ν) (KLR.tau P μ a) =
          KLR.tau (extParams P lam) _ (KLR.size ν + ℓ + a) *
            appendLift (1 : RedAlgebra P lam ν) (1 : KLRAlgebra P μ) := by
        rw [appendLift, appendLift, blackLift_tau, map_one, KLR.juxtapose_one_tau, map_mul,
          KLR.weightCast_tau, KLR.juxtapose_one, size_redContent]
      rw [e, cornerMap_mul_appendLift_one, cornerMap_tau, cornerMap_appendLift_one,
        appendBlack_one_one, ← map_one (TensorProductAlgebra.ofStendhal P lam ν),
        appendBlack_ofStendhal, StendhalAlgebra.ofKLR_tau, Placement.hom_one,
        Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν μ lam P, ← Placement.hom_one (π :=
          Placement.right (ℓ := ℓ) (m := 0) ν μ lam), ← map_mul
        ((Placement.right (ℓ := ℓ) (m := 0) ν μ lam).hom P), one_mul, Placement.hom_one,
        Placement.hom_tau _ _ (show a + 1 < KLR.size μ + 0 from ha), map_mul]
      simp [Placement.right]
    · rw [KLR.tau_out P ha]
      simp [appendLift]

/-- Juxtaposition with KLR diagrams becomes `appendBlack` in `T^lam`. -/
theorem cornerMap_appendLift (y : RedAlgebra P lam ν) (r : KLRAlgebra P μ) :
    cornerMap P lam (ν + μ) (appendLift y r) =
      TensorProductAlgebra.appendBlack P lam ν μ (cornerMap P lam ν y ⊗ₜ r) := by
  have e : cornerMap P lam ν y = cornerMap P lam ν (y * redUnit P lam ν * 1) := by
    rw [cornerMap_mul, ← cornerMap_redUnit_mul_mul (1 : RedAlgebra P lam ν), mul_one,
      (isIdempotentElem_redUnit P lam ν).eq, cornerMap_redUnit, mul_one]
  conv_lhs => rw [← one_mul r]
  rw [cornerMap_appendLift_congr e, cornerMap_appendLift_mul, cornerMap_appendLift_left,
    cornerMap_appendLift_right, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Canon.Stendhal

end
