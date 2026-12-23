/-
Fullness of the diagrams to the right of the second red strand on a lowest weight projective.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Injective.AppendLift
import Canon.Bridge.Proofs.KacMoody.Canonical.Lowest.BlockCorner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CornerMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedCorner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose

/-!
# Diagrams on a lowest weight projective of a tensor product algebra

In `T^(μ₁, μ₂)(ν₀ + β)` take the triples with `size ν₀` black strands between the two red ones.
If more than `ν₀` between the red strands gives zero, as for the lowest weight space of `V(μ₁)`,
every diagram between such triples is one of `T^μ₁(ν₀)` next to one of `R(β)`.

## Main definitions

* `Canon.TensorProductAlgebra.appendLowest`: `T^μ₁(ν₀) ⊗ R(β) → T^(μ₁, μ₂)(ν₀ + β)`.

## Main statements

* `Canon.TensorProductAlgebra.appendRed_appendBlack_full`: the map is onto its corner.
* `Canon.TensorProductAlgebra.exists_lowestCorner_eq`: below an idempotent with scalar corner,
  the homogeneous diagrams come from `R(β)` in the same degree.
-/

noncomputable section

namespace Canon

universe u v

open KLR (KLRAlgebra)
open Stendhal
open scoped Classical TensorProduct

variable {I : Type u}

namespace Stendhal

/-- A list of old colours comes from a list of vertices. -/
lemma exists_eq_map_inl {α β : Type*} {l : List (α ⊕ β)} {M : Multiset α}
    (h : ∀ c ∈ l, c ∈ M.map Sum.inl) : ∃ B : List α, l = B.map Sum.inl := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons c l ih =>
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (h c List.mem_cons_self)
    obtain ⟨B, rfl⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ⟨i :: B, rfl⟩

/-- A colour sequence for two red strands with the second one not in front begins with a black
colour or is that of a triple with the first red strand in front. -/
lemma exists_triple_of_getElem? {N : I →₀ ℕ} (g : KLR.Seq (redContent N 2)) {q : ℕ} (hq : 0 < q)
    (hg : g.1[q]? = some (Sum.inr 1)) :
    (∃ i l, g.1 = Sum.inl i :: l) ∨ ∃ (w : Triple N 2) (B C : List I), w.toSeq = g ∧
      w.1 = none :: (B.map some ++ none :: C.map some) ∧ B.length + 1 = q := by
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.1 hg
  have hsplit : g.1 = g.1.take q ++ Sum.inr 1 :: g.1.drop (q + 1) := by
    rw [← hval, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hlen : (g.1.take q).length = q := by simp only [List.length_take]; omega
  have hcont := g.2
  rw [toMultiset_redContent, hsplit, show Multiset.range 2 = {0, 1} from rfl] at hcont
  rcases hT : g.1.take q with _ | ⟨c, A⟩
  · rw [hT, List.length_nil] at hlen
    omega
  rw [hT] at hsplit hlen hcont
  rcases c with i | r
  · exact Or.inl ⟨i, _, hsplit⟩
  set M := (Finsupp.toMultiset N).map (Sum.inl : I → I ⊕ ℕ)
  have hM : ∀ j : ℕ, Sum.inr j ∉ M := fun j => by simp [M]
  have hc : Sum.inr r ::ₘ (Sum.inr 1 ::ₘ (((A ++ g.1.drop (q + 1)) : List _) : Multiset _)) =
      Sum.inr 0 ::ₘ (Sum.inr 1 ::ₘ M) := by
    refine Eq.trans ?_ (hcont.trans ?_)
    · rw [Multiset.cons_coe, Multiset.cons_coe, Multiset.coe_eq_coe, List.cons_append]
      exact (List.perm_middle.symm).cons _
    · rw [add_comm]
      simp
  have hr : r = 0 := by
    have h1 : Sum.inr r ∈ Sum.inr 0 ::ₘ (Sum.inr 1 ::ₘ M) := hc ▸ Multiset.mem_cons_self _ _
    rcases eq_or_ne r 1 with rfl | hr1
    · have h2 := congrArg (Multiset.count (Sum.inr 1)) hc
      simp [Multiset.count_eq_zero.2 (hM 1)] at h2
    · simpa [hM, hr1] using h1
  subst hr
  have hAD := (Multiset.cons_inj_right _).1 ((Multiset.cons_inj_right _).1 hc)
  obtain ⟨B, hB⟩ := exists_eq_map_inl (l := A) (M := Finsupp.toMultiset N) fun c hc => by
    show c ∈ M
    rw [← hAD, Multiset.mem_coe]
    exact List.mem_append_left _ hc
  obtain ⟨C, hC⟩ := exists_eq_map_inl (l := g.1.drop (q + 1)) (M := Finsupp.toMultiset N)
    fun c hc => by
      show c ∈ M
      rw [← hAD, Multiset.mem_coe]
      exact List.mem_append_right _ hc
  have hN : ((B ++ C : List I) : Multiset I) = Finsupp.toMultiset N :=
    Multiset.map_injective Sum.inl_injective (by
      rw [Multiset.map_coe, List.map_append, ← hB, ← hC]
      exact hAD)
  refine Or.inr ⟨⟨none :: (B.map some ++ none :: C.map some), ?_⟩, B, C,
    KLR.Seq.ext ?_, rfl, by simp [hB] at hlen; exact hlen⟩
  · rw [← hN, Multiset.map_coe, ← Multiset.coe_replicate, Multiset.coe_add, Multiset.coe_eq_coe,
      List.map_append]
    exact (List.perm_middle.cons none).trans
      (List.perm_append_comm (l₁ := [none, none]) (l₂ := B.map some ++ C.map some))
  · show colours 0 (none :: (B.map some ++ none :: C.map some)) = g.1
    rw [hsplit, hB, hC]
    simp only [colours, colours_append, colours_map_some, List.cons_append]
    have : ∀ B : List I, redCount (B.map some) = 0 := fun B => by
      induction B with
      | nil => rfl
      | cons i B ih => exact ih
    rw [this]

end Stendhal

namespace TensorProductAlgebra

variable {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 2 → I → ℕ) (ν₀ β : I →₀ ℕ)

/-- A diagram of `T^μ₁(ν₀)`, the second red strand and a diagram of `R(β)` side by side. -/
def appendLowest : TensorProductAlgebra P (Fin.init lam) ν₀ ⊗[k] KLRAlgebra P β →ₗ[k]
    TensorProductAlgebra P lam (ν₀ + β) :=
  LinearMapClass.linearMap (appendBlack P lam ν₀ β) ∘ₗ
    LinearMap.rTensor _ (LinearMapClass.linearMap (appendRed P ν₀ lam))

variable {P lam ν₀ β}

/-- Its value on a pure tensor. -/
lemma appendLowest_tmul (a : TensorProductAlgebra P (Fin.init lam) ν₀) (r : KLRAlgebra P β) :
    appendLowest P lam ν₀ β (a ⊗ₜ r) =
      appendBlack P lam ν₀ β (appendRed P ν₀ lam a ⊗ₜ r) := rfl

/-- It is multiplicative. -/
lemma appendLowest_mul (p q : TensorProductAlgebra P (Fin.init lam) ν₀ ⊗[k] KLRAlgebra P β) :
    appendLowest P lam ν₀ β (p * q) = appendLowest P lam ν₀ β p * appendLowest P lam ν₀ β q := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p p' hp hp' => rw [add_mul, map_add, map_add, hp, hp', add_mul]
  | tmul a r =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q q' hq hq' => rw [mul_add, map_add, map_add, hq, hq', mul_add]
    | tmul b s =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, appendLowest_tmul, appendLowest_tmul,
        appendLowest_tmul, map_mul, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]

/-- It keeps the degree of the right factor below an element of degree zero. -/
lemma appendLowest_mem_degreePiece {a : TensorProductAlgebra P (Fin.init lam) ν₀}
    (ha : a ∈ degreePiece P (Fin.init lam) ν₀ 0) {n : ℤ} {r : KLRAlgebra P β}
    (hr : r ∈ KLR.degreePiece P β n) :
    appendLowest P lam ν₀ β (a ⊗ₜ r) ∈ degreePiece P lam (ν₀ + β) n := by
  simpa [appendLowest_tmul] using
    appendBlack_mem_degreePiece P lam ν₀ β (appendRed_mem_degreePiece P ν₀ lam ha) hr

/-- Products of values are values. -/
lemma mul_mem_range_appendLowest {y z : TensorProductAlgebra P lam (ν₀ + β)}
    (hy : y ∈ LinearMap.range (appendLowest P lam ν₀ β))
    (hz : z ∈ LinearMap.range (appendLowest P lam ν₀ β)) :
    y * z ∈ LinearMap.range (appendLowest P lam ν₀ β) := by
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨q, rfl⟩ := hz
  exact ⟨p * q, appendLowest_mul p q⟩

private lemma unit_mul_appendLowest
    (p : TensorProductAlgebra P (Fin.init lam) ν₀ ⊗[k] KLRAlgebra P β) :
    appendLowest P lam ν₀ β 1 * appendLowest P lam ν₀ β p = appendLowest P lam ν₀ β p := by
  rw [← appendLowest_mul, one_mul]

private lemma appendLowest_mul_unit
    (p : TensorProductAlgebra P (Fin.init lam) ν₀ ⊗[k] KLRAlgebra P β) :
    appendLowest P lam ν₀ β p * appendLowest P lam ν₀ β 1 = appendLowest P lam ν₀ β p := by
  rw [← appendLowest_mul, mul_one]

/-- On representatives it is the product of the two placed diagrams. -/
private lemma appendLowest_ofStendhal (a : StendhalAlgebra P (Fin.init lam) ν₀)
    (r : KLRAlgebra P β) :
    appendLowest P lam ν₀ β (ofStendhal P _ ν₀ a ⊗ₜ r) = ofStendhal P lam (ν₀ + β)
      ((Placement.left ν₀ β (ℓ := 2) (m := 0) lam).hom P ((Placement.lastRed ν₀ lam).hom P a) *
        (Placement.right ν₀ β (ℓ := 2) (m := 0) lam).hom P
          (StendhalAlgebra.ofKLR P β (fun b => lam (Fin.natAdd 2 b)) r)) := by
  rw [appendLowest_tmul, appendRed, Placement.quotientHom_ofStendhal]
  exact (juxtapose_ofStendhal P (ℓ := 2) (m := 0) lam ν₀ β _ _).trans
    (congrArg _ (StendhalAlgebra.juxtapose_tmul P (ℓ := 2) (m := 0) lam ν₀ β _ _))

/-- The dots and crossings left of the second red strand act through the left factor. -/
private lemma left_mul_mem_range {g : StendhalAlgebra P lam (ν₀ + β)}
    {g' : StendhalAlgebra P lam ν₀} {a : StendhalAlgebra P (Fin.init lam) ν₀}
    (ha : (Placement.lastRed ν₀ lam).hom P a = g' * (Placement.lastRed ν₀ lam).unit P)
    (hg : (Placement.left ν₀ β (ℓ := 2) (m := 0) lam).hom P g' =
      g * (Placement.left ν₀ β (ℓ := 2) (m := 0) lam).unit P)
    {y : TensorProductAlgebra P lam (ν₀ + β)}
    (hy : y ∈ LinearMap.range (appendLowest P lam ν₀ β)) :
    ofStendhal P lam (ν₀ + β) g * y ∈ LinearMap.range (appendLowest P lam ν₀ β) := by
  obtain ⟨p, rfl⟩ := hy
  set L := Placement.left ν₀ β (ℓ := 2) (m := 0) lam
  set u : StendhalAlgebra P lam ν₀ := (Placement.lastRed ν₀ lam).unit P
  have hL : L.hom P (g' * u) = g * L.hom P u := by
    refine (map_mul (L.hom P) g' u).trans ?_
    rw [hg, mul_assoc]
    exact congrArg (g * ·) ((congrArg (· * L.hom P u) (L.hom_one P).symm).trans
      ((map_mul (L.hom P) 1 u).symm.trans (congrArg _ (one_mul u))))
  refine ⟨(ofStendhal P _ ν₀ a ⊗ₜ 1) * p, ?_⟩
  rw [appendLowest_mul, ← unit_mul_appendLowest p, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [appendLowest_mul_unit, Algebra.TensorProduct.one_def,
    ← map_one (ofStendhal P (Fin.init lam) ν₀), appendLowest_ofStendhal, appendLowest_ofStendhal,
    ← map_mul, ha, Placement.hom_one]
  exact congrArg _ ((congrArg (· * _) hL).trans (mul_assoc _ _ _))

/-- The dots and crossings right of the second red strand act through the right factor. -/
private lemma right_mul_mem_range {g : StendhalAlgebra P lam (ν₀ + β)} {r : KLRAlgebra P β}
    (hg : (Placement.right ν₀ β (ℓ := 2) (m := 0) lam).hom P
        (StendhalAlgebra.ofKLR P β (fun b => lam (Fin.natAdd 2 b)) r) =
      g * (Placement.right ν₀ β (ℓ := 2) (m := 0) lam).unit P)
    {y : TensorProductAlgebra P lam (ν₀ + β)}
    (hy : y ∈ LinearMap.range (appendLowest P lam ν₀ β)) :
    ofStendhal P lam (ν₀ + β) g * y ∈ LinearMap.range (appendLowest P lam ν₀ β) := by
  obtain ⟨p, rfl⟩ := hy
  refine ⟨(1 ⊗ₜ r) * p, ?_⟩
  rw [appendLowest_mul, ← unit_mul_appendLowest p, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [appendLowest_mul_unit, Algebra.TensorProduct.one_def,
    ← map_one (ofStendhal P (Fin.init lam) ν₀), appendLowest_ofStendhal, appendLowest_ofStendhal,
    ← map_mul, map_one (StendhalAlgebra.ofKLR P β _),
    (StendhalAlgebra.commute_left_right P (ℓ := 2) (m := 0) lam ν₀ β _ _).eq, hg,
    (StendhalAlgebra.commute_left_right P (ℓ := 2) (m := 0) lam ν₀ β _ (1 : _)).eq,
    Placement.hom_one, Placement.hom_one, mul_assoc]

variable (hvan : ∀ (w : Triple (ν₀ + β) 2) (u : List I) (z : List (Option I)),
  w.1 = none :: (u.map some ++ none :: z) → ¬ ((u : Multiset I) ≤ Finsupp.toMultiset ν₀) →
    e P lam w = 0)

include hvan in
/-- The vertical strands with the second red one after `size ν₀ + 1` strands are values. -/
private lemma e_mem_range {w : Triple (ν₀ + β) 2} {B C : List I}
    (hw : w.1 = none :: (B.map some ++ none :: C.map some)) (hB : B.length = KLR.size ν₀) :
    e P lam w ∈ LinearMap.range (appendLowest P lam ν₀ β) := by
  by_cases hle : (B : Multiset I) ≤ Finsupp.toMultiset ν₀
  swap
  · rw [hvan w B _ hw hle]
    exact zero_mem _
  have hB' : (B : Multiset I) = Finsupp.toMultiset ν₀ :=
    Multiset.eq_of_le_of_card_le hle (by simpa [KLR.size] using hB.ge)
  have hC : (C : Multiset I) = Finsupp.toMultiset β := by
    have h := w.2
    rw [hw, map_add, Multiset.map_add, ← hB', add_assoc, Multiset.map_coe,
      ← Multiset.coe_replicate, show List.replicate 2 (none : Option I) = [none, none] from rfl]
      at h
    refine Multiset.map_injective (Option.some_injective I) ?_
    rw [Multiset.map_coe]
    have h' : Multiset.ofList (none :: (B.map some ++ none :: C.map some)) =
        Multiset.ofList (B.map some) +
          (Multiset.ofList (C.map some) + Multiset.ofList [none, none]) := by
      rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_eq_coe]
      exact (List.perm_middle.cons none).trans
        ((List.perm_append_comm (l₁ := [none, none]) (l₂ := B.map some ++ C.map some)).trans
          (List.append_assoc _ _ _ ▸ List.Perm.refl _))
    exact add_right_cancel (add_left_cancel (h'.symm.trans h))
  let w₀ : Triple ν₀ 1 := ⟨none :: B.map some, by
    rw [← hB', ← Multiset.cons_coe, Multiset.map_coe, Multiset.replicate_one, add_comm,
      Multiset.singleton_add]⟩
  refine ⟨e P (Fin.init lam) w₀ ⊗ₜ KLR.e P ⟨C, hC⟩, ?_⟩
  rw [appendLowest_tmul, appendRed_e, appendBlack_e]
  exact congrArg _ (Triple.ext (by simp [hw, w₀, Placement.lastRed]))

include hvan in
/-- Cut-out vertical strands are values. -/
private lemma cornerMap_e_mem_range (g : KLR.Seq (redContent (ν₀ + β) 2))
    (hg : g.1[KLR.size ν₀ + 1]? = some (Sum.inr 1)) :
    cornerMap P lam (ν₀ + β) (KLR.e (extParams P lam) g) ∈
      LinearMap.range (appendLowest P lam ν₀ β) := by
  rcases exists_triple_of_getElem? g (Nat.succ_pos _) hg with
    ⟨i, l, hl⟩ | ⟨w, B, C, rfl, hw, hB⟩
  · rw [cornerMap_eq_zero_of_mem_blackFirst (Submodule.subset_span
      ⟨1, 1, g, i, l, hl, by rw [one_mul, mul_one]⟩)]
    exact zero_mem _
  · rw [cornerMap_e]
    exact e_mem_range hvan hw (by omega)

include hvan in
/-- Dots and crossings that leave the second red strand in place give values. -/
private lemma cornerMap_mul_e_mem_range {y : RedAlgebra P lam (ν₀ + β)}
    (hy : y ∈ KLR.strandsAt (extParams P lam) _
      {c | c + 1 < KLR.size ν₀ + 1 ∨ KLR.size ν₀ + 1 < c}) :
    ∀ g : KLR.Seq (redContent (ν₀ + β) 2), g.1[KLR.size ν₀ + 1]? = some (Sum.inr 1) →
      cornerMap P lam (ν₀ + β) (y * KLR.e (extParams P lam) g) ∈
        LinearMap.range (appendLowest P lam ν₀ β) := by
  induction hy using Algebra.adjoin_induction with
  | algebraMap c =>
    intro g hg
    rw [← Algebra.smul_def, map_smul]
    exact Submodule.smul_mem _ c (cornerMap_e_mem_range hvan g hg)
  | add a b _ _ ha hb => intro g hg; rw [add_mul, map_add]; exact add_mem (ha g hg) (hb g hg)
  | mem a ha =>
    intro g hg
    have hblack : ∀ i l, g.1 = Sum.inl i :: l →
        cornerMap P lam (ν₀ + β) (a * KLR.e (extParams P lam) g) = 0 := fun i l hl =>
      cornerMap_eq_zero_of_mem_blackFirst (Submodule.subset_span
        ⟨a, 1, g, i, l, hl, by rw [mul_one]⟩)
    rcases exists_triple_of_getElem? g (Nat.succ_pos _) hg with
      ⟨i, l, hl⟩ | ⟨w, B, C, rfl, hw, hB⟩
    · rw [hblack i l hl]
      exact zero_mem _
    have he := e_mem_range hvan hw (by omega)
    have hN : KLR.size (ν₀ + β) = KLR.size ν₀ + KLR.size β := by simp [KLR.size]
    rw [← redUnit_mul_toSeq w, ← mul_assoc, cornerMap_mul, cornerMap_e]
    rcases ha with (⟨c, rfl⟩ | ⟨s, rfl⟩) | ⟨c, hc, rfl⟩
    · rw [cornerMap_x]
      rcases lt_trichotomy c (KLR.size ν₀ + 1) with hlt | heq | hgt
      · exact left_mul_mem_range (Placement.hom_x (Placement.lastRed ν₀ lam) P hlt)
          (((Placement.left ν₀ β (ℓ := 2) (m := 0) lam).hom_x P (by
              simp [Placement.lastRed]; omega)).trans (by
            simp [Placement.left, Placement.lastRed])) he
      · rw [e, ← map_mul, StendhalAlgebra.x_red P lam (l₁ := none :: B.map some)
          (l₂ := C.map some) (by simp [hw]) (by simp; omega), map_zero]
        exact zero_mem _
      · rcases lt_or_ge (c - (KLR.size ν₀ + 2)) (KLR.size β) with hb | hb
        · refine right_mul_mem_range (r := KLR.x P β (c - (KLR.size ν₀ + 2))) ?_ he
          rw [StendhalAlgebra.ofKLR_x, Placement.hom_x _ P (by simpa using hb)]
          congr 2
          simp [Placement.right]
          omega
        · rw [StendhalAlgebra.x_out P lam (by simp [hN] at hb ⊢; omega), map_zero, zero_mul]
          exact zero_mem _
    · rcases eq_or_ne s w.toSeq with rfl | hne
      · rw [cornerMap_e, e_mul_self]
        exact he
      · rw [← cornerMap_e w, ← cornerMap_mul, mul_assoc, redUnit_mul_toSeq,
          KLR.e_mul_of_ne _ hne, map_zero]
        exact zero_mem _
    · rw [cornerMap_tau]
      rcases hc with hlt | hgt
      · exact left_mul_mem_range (Placement.hom_tau (Placement.lastRed ν₀ lam) P hlt)
          (((Placement.left ν₀ β (ℓ := 2) (m := 0) lam).hom_tau P (by
              simp [Placement.lastRed]; omega)).trans (by
            simp [Placement.left, Placement.lastRed])) he
      · rcases lt_or_ge (c - (KLR.size ν₀ + 2) + 1) (KLR.size β) with hb | hb
        · refine right_mul_mem_range (r := KLR.tau P β (c - (KLR.size ν₀ + 2))) ?_ he
          rw [StendhalAlgebra.ofKLR_tau, Placement.hom_tau _ P (by simpa using hb)]
          congr 2
          simp [Placement.right]
          omega
        · rw [StendhalAlgebra.tau_out P lam (by simp [hN] at hb ⊢; omega), map_zero, zero_mul]
          exact zero_mem _
  | mul a b _ hbS ha hb =>
    intro g hg
    have hsum : a * b * KLR.e (extParams P lam) g = ∑ f,
        a * KLR.e (extParams P lam) f * (b * KLR.e (extParams P lam) g) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, KLR.sum_e, mul_one, mul_assoc]
    rw [hsum, map_sum]
    refine sum_mem fun f _ => ?_
    by_cases hf : f.1[KLR.size ν₀ + 1]? = some (Sum.inr 1)
    swap
    · rw [mul_assoc, ← mul_assoc (KLR.e _ f) b, KLR.e_mul_mul_e_eq_zero_of_avoid _
        (q := KLR.size ν₀ + 1) (S := {c | c + 1 < KLR.size ν₀ + 1 ∨ KLR.size ν₀ + 1 < c})
        (fun c hc => by simp only [Set.mem_ofPred_eq] at hc; omega) hbS f g (by rw [hg]; exact hf),
        mul_zero, map_zero]
      exact zero_mem _
    rcases exists_triple_of_getElem? f (Nat.succ_pos _) hf with
      ⟨i, l, hl⟩ | ⟨w, B, C, rfl, hw, hB⟩
    · rw [cornerMap_eq_zero_of_mem_blackFirst (Submodule.subset_span ⟨a, _, f, i, l, hl, rfl⟩)]
      exact zero_mem _
    · rw [show ∀ c, a * KLR.e (extParams P lam) w.toSeq * c =
        a * KLR.e (extParams P lam) w.toSeq * redUnit P lam (ν₀ + β) * c from fun c => by
          rw [mul_assoc a _ (redUnit P lam _), toSeq_mul_redUnit], cornerMap_mul]
      exact mul_mem_range_appendLowest (ha _ hf) (hb g hg)

include hvan in
/-- Diagrams between two such sequences give values. -/
private lemma cornerMap_e_mul_mul_e_mem_range (g' g : KLR.Seq (redContent (ν₀ + β) 2))
    (hg' : g'.1[KLR.size ν₀ + 1]? = some (Sum.inr 1))
    (hg : g.1[KLR.size ν₀ + 1]? = some (Sum.inr 1)) (r : RedAlgebra P lam (ν₀ + β)) :
    cornerMap P lam (ν₀ + β)
        (KLR.e (extParams P lam) g' * r * KLR.e (extParams P lam) g) ∈
      LinearMap.range (appendLowest P lam ν₀ β) := by
  set n := KLR.size ν₀ + 1 with hn
  let Bad : Set (KLR.Seq (redContent (ν₀ + β) 2)) := {f | ∀ a b,
    cornerMap P lam (ν₀ + β) (a * KLR.e (extParams P lam) f * b) = 0}
  have hblack : ∀ f i l, f.1 = Sum.inl i :: l → f ∈ Bad := fun f i l hl a b =>
    cornerMap_eq_zero_of_mem_blackFirst (Submodule.subset_span ⟨a, b, f, i, l, hl, rfl⟩)
  have hzero : ∀ (w : Triple (ν₀ + β) 2), e P lam w = 0 → w.toSeq ∈ Bad := fun w hw a b => by
    rw [← toSeq_mul_redUnit w, ← mul_assoc, cornerMap_mul, ← redUnit_mul_toSeq w, ← mul_assoc,
      cornerMap_mul, cornerMap_e, hw, mul_zero, zero_mul]
  have hgood : ∀ f, f.1[n]? = some (Sum.inr 1) → f ∈ Bad ∨
      (((f.1.take n : List _) : Multiset _) = Finsupp.toMultiset (redContent ν₀ 1) ∧
        (f.1.drop n).head? = some (Sum.inr 1)) := fun f hf => by
    rcases exists_triple_of_getElem? f (Nat.succ_pos _) hf with
      ⟨i, l, hl⟩ | ⟨w, B, C, rfl, hw, hB⟩
    · exact Or.inl (hblack f i l hl)
    by_cases hle : (B : Multiset I) ≤ Finsupp.toMultiset ν₀
    swap
    · exact Or.inl (hzero w (hvan w B _ hw hle))
    refine Or.inr ⟨?_, by rw [List.head?_drop]; exact hf⟩
    have hB' : (B : Multiset I) = Finsupp.toMultiset ν₀ :=
      Multiset.eq_of_le_of_card_le hle (by simp [KLR.size] at hn ⊢; omega)
    have hsq : w.toSeq.1 = (Sum.inr 0 :: B.map Sum.inl) ++
        colours (1 + redCount (B.map some)) (none :: C.map some) := by
      show colours 0 w.1 = _
      simp [hw, colours, colours_append, colours_map_some]
    rw [hsq, List.take_left' (by simp; omega), ← Multiset.cons_coe, ← Multiset.map_coe, hB',
      toMultiset_redContent, show Multiset.range 1 = {0} from rfl, Multiset.map_singleton,
      add_comm, Multiset.singleton_add]
  rcases hgood g' hg' with hb | ⟨hgt', hgh'⟩
  · have := hb 1 (r * KLR.e (extParams P lam) g)
    rw [one_mul, ← mul_assoc] at this
    rw [this]
    exact zero_mem _
  rcases hgood g hg with hb | ⟨hgt, hgh⟩
  · have := hb (KLR.e (extParams P lam) g' * r) 1
    rw [mul_one] at this
    rw [this]
    exact zero_mem _
  have hsize : KLR.size (redContent ν₀ 1) = n := size_redContent ν₀ 1
  have hC : redContent (ν₀ + β) 2 =
      redContent ν₀ 1 + (Finsupp.single (Sum.inr 1) 1 + β.mapDomain Sum.inl) := by
    simp only [redContent, Finsupp.mapDomain_add, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    abel
  have hmem := KLR.e_mul_mul_e_mem_strandsAt_sup hC g' g (by rw [hsize]; exact hgt')
    (by rw [hsize]; exact hgt) Bad ?_ {a | 1 ≤ a}
    (fun t' t ht' ht b => KLR.e_mul_mul_e_mem_strandsAt_of_head rfl
      (Finsupp.mapDomain_of_notMem_range _ _ (by simp))
      (by rw [ht', hsize]; exact hgh') (by rw [ht, hsize]; exact hgh) b) r
  · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
    rw [← KLR.e_mul_self (extParams P lam) g, ← mul_assoc, ← hyz, add_mul, map_add]
    refine add_mem (cornerMap_mul_e_mem_range hvan ?_ g hg) ?_
    · refine Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono ?_)) hy
      rintro c (hc | ⟨a, ha, rfl⟩)
      · exact Or.inl (by simp only [hsize, Set.mem_ofPred_eq] at hc; omega)
      · simp only [Set.mem_ofPred_eq] at ha ⊢
        omega
    · clear hyz hy
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, f, b, hf, rfl⟩ := hz
        rw [mul_assoc _ b, hf a _]
        exact zero_mem _
      | zero => simp
      | add p q _ _ hp hq => rw [add_mul, map_add]; exact add_mem hp hq
      | smul c p _ hp => rw [smul_mul_assoc, map_smul]; exact Submodule.smul_mem _ c hp
  · intro f hft hfd
    obtain ⟨i', l, hl, hi'⟩ := hfd
    rw [hsize] at hft hl hi'
    have hD : ((f.1.drop n : List _) : Multiset _) =
        Sum.inr 1 ::ₘ (Finsupp.toMultiset β).map Sum.inl := by
      have := f.2
      rw [← List.take_append_drop n f.1, ← Multiset.coe_add, hft] at this
      rw [add_left_cancel (this.trans ((congrArg Finsupp.toMultiset hC).trans (map_add _ _ _))),
        map_add, Finsupp.toMultiset_single, one_smul, ← Finsupp.toMultiset_map,
        Multiset.singleton_add]
    have h1 : Sum.inr 1 ∈ f.1.drop n := by
      rw [← Multiset.mem_coe, hD]
      exact Multiset.mem_cons_self _ _
    have hne : i' ≠ Sum.inr 1 := by
      rintro rfl
      rw [← Multiset.mem_coe, hgt, toMultiset_redContent] at hi'
      simp at hi'
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 h1
    rw [List.getElem?_drop] at hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [← List.getElem?_drop, hl] at hq
      exact hne (by simpa using hq)
    rcases exists_triple_of_getElem? f (by omega) hq with
      ⟨i, l, hl⟩ | ⟨w, B, C, rfl, hw, hB⟩
    · exact hblack f i l hl
    refine hzero w (hvan w B _ hw fun hle => ?_)
    have := Multiset.card_le_card hle
    simp [KLR.size] at hn this
    omega

include hvan in
/-- Every diagram between the triples with `size ν₀` black strands between the two red ones is
one of `T^μ₁(ν₀)` next to one of `R(β)`. -/
theorem appendRed_appendBlack_full (y : TensorProductAlgebra P lam (ν₀ + β)) :
    appendLowest P lam ν₀ β (1 ⊗ₜ 1) * y * appendLowest P lam ν₀ β (1 ⊗ₜ 1) ∈
      LinearMap.range (appendLowest P lam ν₀ β) := by
  obtain ⟨r, rfl⟩ := cornerMap_surjective (P := P) (lam := lam) (ν := ν₀ + β) y
  have hU : appendLowest P lam ν₀ β (1 ⊗ₜ 1) = ∑ s : KLR.Seq β, ∑ w : Triple ν₀ 1,
      e P lam (((Placement.lastRed ν₀ lam).place ⟨⟩ w).append (Triple.ofSeq s)) := by
    rw [← map_one (ofStendhal P (Fin.init lam) ν₀), ← StendhalAlgebra.sum_e P (Fin.init lam),
      ← KLR.sum_e P, map_sum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [appendLowest_tmul]
    exact (congrArg (fun a => appendBlack P lam ν₀ β (a ⊗ₜ KLR.e P s))
      (appendRed_e P ν₀ lam w)).trans (appendBlack_e P lam ν₀ β _ s)
  have hpos : ∀ (w : Triple ν₀ 1) (s : KLR.Seq β),
      ((((Placement.lastRed ν₀ lam).place ⟨⟩ w).append (Triple.ofSeq s)) :
        Triple (ν₀ + β) 2).toSeq.1[KLR.size ν₀ + 1]? = some (Sum.inr 1) := fun w s => by
    show (colours 0 ((w.1 ++ [none]) ++ s.1.map some))[_]? = _
    rw [List.append_assoc, colours_append, List.getElem?_append_right (by simp)]
    simp [colours, w.redCount_eq]
  rw [hU]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun s _ => sum_mem fun w _ => sum_mem fun t _ => sum_mem fun z _ => ?_
  rw [← cornerMap_e, ← cornerMap_e, ← cornerMap_mul, toSeq_mul_redUnit, ← cornerMap_mul,
    mul_assoc _ (redUnit P lam _), redUnit_mul_toSeq]
  exact cornerMap_e_mul_mul_e_mem_range hvan _ _ (hpos _ _) (hpos _ _) r

include hvan in
/-- Below an idempotent of degree zero with scalar corner, a homogeneous diagram between the
triples of two colour sequences comes from a diagram of `R(β)` of the same degree. -/
theorem exists_lowestCorner_eq {ε : TensorProductAlgebra P (Fin.init lam) ν₀}
    (hε : IsIdempotentElem ε) (hd : ε ∈ degreePiece P (Fin.init lam) ν₀ 0)
    (hend : ∀ a, ε * a * ε = a → ∃ c : k, a = c • ε) (u v : KLR.Seq β) {n : ℤ}
    {y : TensorProductAlgebra P lam (ν₀ + β)} (hy : y ∈ degreePiece P lam (ν₀ + β) n)
    (hcut : appendLowest P lam ν₀ β (ε ⊗ₜ KLR.e P u) * y *
      appendLowest P lam ν₀ β (ε ⊗ₜ KLR.e P v) = y) :
    ∃ r ∈ KLR.degreePiece P β n, KLR.e P u * r * KLR.e P v = r ∧
      appendLowest P lam ν₀ β (ε ⊗ₜ r) = y := by
  obtain ⟨p, hp⟩ := appendRed_appendBlack_full hvan y
  have hp' : appendLowest P lam ν₀ β ((ε ⊗ₜ KLR.e P u) * p * (ε ⊗ₜ KLR.e P v)) = y := by
    rw [appendLowest_mul, appendLowest_mul, hp, ← mul_assoc, ← mul_assoc,
      ← Algebra.TensorProduct.one_def, appendLowest_mul_unit,
      mul_assoc _ _ (appendLowest _ _ _ _ _), unit_mul_appendLowest, hcut]
  obtain ⟨r, hr⟩ : ∃ r, (ε ⊗ₜ KLR.e P u) * p * (ε ⊗ₜ KLR.e P v) = ε ⊗ₜ[k] r := by
    clear hp hp'
    induction p using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [mul_add, add_mul, ha, hb, TensorProduct.tmul_add]⟩
    | tmul a b =>
      obtain ⟨c, hc⟩ := hend (ε * a * ε) (by
        rw [← mul_assoc, ← mul_assoc, hε.eq, mul_assoc _ ε ε, hε.eq])
      exact ⟨c • (KLR.e P u * b * KLR.e P v), by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hc,
          TensorProduct.smul_tmul]⟩
  rw [hr] at hp'
  set π := GradedRing.proj (degreePiece P lam (ν₀ + β)) n
  obtain ⟨r', hr', hπ⟩ : ∃ r' ∈ KLR.degreePiece P β n,
      π (appendLowest P lam ν₀ β (ε ⊗ₜ r)) = appendLowest P lam ν₀ β (ε ⊗ₜ r') := by
    refine Submodule.iSup_induction _ (motive := fun r => ∃ r' ∈ KLR.degreePiece P β n,
      π (appendLowest P lam ν₀ β (ε ⊗ₜ r)) = appendLowest P lam ν₀ β (ε ⊗ₜ r'))
      ((KLR.iSup_degreePiece P (ν := β)).symm ▸ Submodule.mem_top : r ∈ _) (fun m b hb => ?_)
      ⟨0, zero_mem _, by simp⟩ ?_
    · rcases eq_or_ne m n with rfl | hne
      · exact ⟨b, hb, DirectSum.decompose_of_mem_same _ (appendLowest_mem_degreePiece hd hb)⟩
      · exact ⟨0, zero_mem _, (DirectSum.decompose_of_mem_ne _
          (appendLowest_mem_degreePiece hd hb) hne).trans (by simp)⟩
    · rintro a b ⟨a', ha', ha⟩ ⟨b', hb', hb⟩
      exact ⟨a' + b', add_mem ha' hb', by
        rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, TensorProduct.tmul_add, map_add]⟩
  rw [hp', show π y = y from DirectSum.decompose_of_mem_same _ hy] at hπ
  refine ⟨KLR.e P u * r' * KLR.e P v, ?_, ?_, ?_⟩
  · simpa using SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem (KLR.e_mem_degreePiece P u) hr') (KLR.e_mem_degreePiece P v)
  · simp only [← mul_assoc, KLR.e_mul_self]
    rw [mul_assoc _ (KLR.e P v), KLR.e_mul_self]
  · rw [← hcut, hπ, ← appendLowest_mul, ← appendLowest_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hε.eq, hε.eq]

end TensorProductAlgebra

end Canon

end
