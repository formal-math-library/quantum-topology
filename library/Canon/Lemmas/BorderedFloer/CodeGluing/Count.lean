/-
The count of polygons of a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Polygons

/-!
# Counting polygons of the glued code

Sorted by its corners at the extra points, the count of empty bigons and squares of a glued code
is a combination of the counts of counted polygons of the two pieces.  Only five sets of labels
occur, and each fixes the change of the idempotent.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.natCast_polygonCount`: the count.
* `BorderedFloer.CodeGluing.idem_of_labelCount_ne_zero`: the idempotents along the counted ones.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}

/-- The counted polygons from `x` to `y` with corners `J` at the extra point. -/
def labelledPolygons (p₀ : Fin m₁) (edge₀ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4)
    (P₀ : Finset (Fin m₁ × ZMod 4)) (J : Finset (ZMod 4)) (x y : Finset (Fin m₁)) :
    Finset (Finset (Fin m₁ × ZMod 4)) :=
  Finset.univ.filter fun S =>
    IsFaceUnion edge₀ P₀ S ∧ IsCountedPolygon p₀ edge₀ S x y ∧ pointLabels p₀ S = J

/-- Their number modulo two. -/
theorem natCast_card_labelledPolygons {J : Finset (ZMod 4)} {x y : Finset (Fin m₁)} :
    ((labelledPolygons p₁ edge₁ P₁ J x y).card : ZMod 2) = labelCount p₁ edge₁ P₁ J x y :=
  rfl

/-- A counted polygon with labels `J` changes the idempotent as `J` says. -/
theorem idem_of_mem_labelledPolygons (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) {J : Finset (ZMod 4)}
    {x y : Finset (Fin m₁)} (hx : IsBorderedGenerator p₁ low₁ up₁ x)
    (hy : IsBorderedGenerator p₁ low₁ up₁ y) {S : Finset (Fin m₁ × ZMod 4)}
    (hS : S ∈ labelledPolygons p₁ edge₁ P₁ J x y) :
    0 ∉ J ∧ (if generatorIdem low₁ y = 0 then 1 else 0 : ℤ) -
        (if generatorIdem low₁ x = 0 then 1 else 0) =
      (if 2 ∈ J then 1 else 0) - (if 1 ∈ J then 1 else 0) - (if 3 ∈ J then 1 else 0) := by
  obtain ⟨-, hu, hc, rfl⟩ := Finset.mem_filter.1 hS
  refine ⟨fun h => hu.2 _ (Finset.mem_filter.1 h).2 h₁.base_mem, ?_⟩
  simpa [pointLabels] using
    idem_change h₁ hu hx hy ((isCountedPolygon_iff h₁ hu).1 hc).1.domain

/-- **The idempotents along counted polygons with given labels.** -/
theorem idem_of_labelCount_ne_zero (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) {J : Finset (ZMod 4)}
    {x y : Finset (Fin m₁)} (hx : IsBorderedGenerator p₁ low₁ up₁ x)
    (hy : IsBorderedGenerator p₁ low₁ up₁ y) (h : labelCount p₁ edge₁ P₁ J x y ≠ 0) :
    (J = ∅ ∨ J = {1, 2} ∨ J = {2, 3}) ∧ generatorIdem low₁ x = generatorIdem low₁ y ∨
      (J = {1} ∨ J = {3} ∨ J = {1, 2, 3}) ∧ generatorIdem low₁ x = 0 ∧ generatorIdem low₁ y = 1 ∨
      J = {2} ∧ generatorIdem low₁ x = 1 ∧ generatorIdem low₁ y = 0 := by
  rw [← natCast_card_labelledPolygons] at h
  obtain ⟨S, hS⟩ : (labelledPolygons p₁ edge₁ P₁ J x y).Nonempty :=
    Finset.card_ne_zero.1 fun hc => h (by rw [hc, Nat.cast_zero])
  obtain ⟨h0, hd⟩ := idem_of_mem_labelledPolygons h₁ hx hy hS
  have key : ∀ J : Finset (ZMod 4), 0 ∉ J →
      (J = ∅ ∨ J = {1, 2} ∨ J = {2, 3}) ∧
          ((if 2 ∈ J then 1 else 0) - (if 1 ∈ J then 1 else 0) - (if 3 ∈ J then 1 else 0) : ℤ) = 0 ∨
        (J = {1} ∨ J = {3} ∨ J = {1, 2, 3}) ∧
          ((if 2 ∈ J then 1 else 0) - (if 1 ∈ J then 1 else 0) - (if 3 ∈ J then 1 else 0) : ℤ) =
            -1 ∨
        J = {2} ∧
          ((if 2 ∈ J then 1 else 0) - (if 1 ∈ J then 1 else 0) - (if 3 ∈ J then 1 else 0) : ℤ) = 1 ∨
        ((if 2 ∈ J then 1 else 0) - (if 1 ∈ J then 1 else 0) - (if 3 ∈ J then 1 else 0) : ℤ) =
          -2 := by decide
  have bit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases key J h0 with ⟨hJ, hv⟩ | ⟨hJ, hv⟩ | ⟨hJ, hv⟩ | hv <;> rw [hv] at hd <;>
    rcases bit (generatorIdem low₁ x) with hi | hi <;>
    rcases bit (generatorIdem low₁ y) with hk | hk <;> simp [hi, hk] at hd ⊢ <;> tauto

namespace IsGluedCode

variable (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
  (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  {x₁ y₁ : Finset (Fin m₁)} {x₂ y₂ : Finset (Fin m₂)}

include H h₁ h₂ in
/-- The polygons in the first piece. -/
theorem card_filter_left :
    (univ.filter fun S => IsFaceUnion edge P S ∧ IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S)
        x₁ y₁ ∧ rightHalf edge₂ e S = ∅ ∧ x₂ = y₂).card =
      if x₂ = y₂ then (labelledPolygons p₁ edge₁ P₁ ∅ x₁ y₁).card else 0 := by
  split_ifs with hxy
  · have hempty : IsFaceUnion edge₂ P₂ (∅ : Finset (Fin m₂ × ZMod 4)) :=
      ⟨fun d => by simp, fun d hd => absurd hd (Finset.notMem_empty d)⟩
    refine Finset.card_bij' (fun S _ => leftHalf edge₁ e S) (fun S₁ _ => joinHalves e S₁ ∅)
      (fun S hS => ?_) (fun S₁ hS₁ => ?_) (fun S hS => ?_) (fun S₁ hS₁ => ?_)
    · obtain ⟨-, hu, hc, hR, -⟩ := Finset.mem_filter.1 hS
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, H.isFaceUnion_leftHalf h₁ h₂ hu, hc, ?_⟩
      exact Finset.filter_eq_empty_iff.2 fun j _ hj => Finset.notMem_empty (p₂, -j)
        (hR ▸ (H.mem_rightHalf_iff h₁ h₂ hu _).2 (by rwa [neg_neg]))
    · obtain ⟨-, hu, hc, hJ⟩ := Finset.mem_filter.1 hS₁
      have hlab : ∀ j, (p₂, j) ∈ (∅ : Finset (Fin m₂ × ZMod 4)) ↔ (p₁, -j) ∈ S₁ := fun j =>
        iff_of_false (Finset.notMem_empty _) fun h =>
          Finset.notMem_empty (-j) (hJ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ (-j), h⟩)
      refine Finset.mem_filter.2
        ⟨Finset.mem_univ _, H.isFaceUnion_joinHalves h₁ h₂ hu hempty hlab, ?_, ?_, hxy⟩
      · rwa [leftHalf_joinHalves h₁ _ hu]
      · exact rightHalf_joinHalves h₂ _ hempty
    · obtain ⟨-, -, -, hR, -⟩ := Finset.mem_filter.1 hS
      have := joinHalves_halves (edge₁ := edge₁) (edge₂ := edge₂) (e := e) (S := S)
      rwa [hR] at this
    · exact leftHalf_joinHalves h₁ _ (Finset.mem_filter.1 hS₁).2.1
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S _ h => hxy h.2.2.2)

include H h₁ h₂ in
/-- The polygons across the extra points. -/
theorem card_filter_cross :
    (univ.filter fun S => IsFaceUnion edge P S ∧ IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S)
        x₁ y₁ ∧ IsCountedPolygon p₂ edge₂ (rightHalf edge₂ e S) x₂ y₂ ∧
          pointLabels p₁ (leftHalf edge₁ e S) ≠ ∅).card =
      ∑ J ∈ univ.filter (fun J : Finset (ZMod 4) => J ≠ ∅),
        (labelledPolygons p₁ edge₁ P₁ J x₁ y₁).card *
          (labelledPolygons p₂ edge₂ P₂ (J.image Neg.neg) x₂ y₂).card := by
  simp only [← Finset.card_product]
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun S _ => ⟨pointLabels p₁ (leftHalf edge₁ e S),
      leftHalf edge₁ e S, rightHalf edge₂ e S⟩)
    (fun z _ => joinHalves e z.2.1 z.2.2) (fun S hS => ?_) (fun z hz => ?_) (fun S _ => ?_)
    (fun z hz => ?_)
  · obtain ⟨-, hu, hc, hc', hJ⟩ := Finset.mem_filter.1 hS
    have hR : IsFaceUnion edge₂ P₂ (rightHalf edge₂ e S) := H.symm.isFaceUnion_leftHalf h₂ h₁ hu
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩, Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, H.isFaceUnion_leftHalf h₁ h₂ hu, hc, rfl⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hR, hc', ?_⟩⟩⟩
    ext j
    simp only [pointLabels, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      H.mem_rightHalf_iff h₁ h₂ hu]
    exact ⟨fun h => ⟨-j, h, neg_neg j⟩, by rintro ⟨i, hi, rfl⟩; rwa [neg_neg]⟩
  · obtain ⟨J, S₁, S₂⟩ := z
    obtain ⟨hJ, hmem⟩ := Finset.mem_sigma.1 hz
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_product.1 hmem
    obtain ⟨-, hu, hc, (hJeq : pointLabels p₁ S₁ = J)⟩ := Finset.mem_filter.1 hm₁
    subst hJeq
    obtain ⟨-, hu', hc', hlabels⟩ := Finset.mem_filter.1 hm₂
    have hlab : ∀ j, (p₂, j) ∈ S₂ ↔ (p₁, -j) ∈ S₁ := fun j => by
      have := Finset.ext_iff.1 hlabels j
      simp only [pointLabels, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        at this
      exact this.trans ⟨by rintro ⟨i, hi, rfl⟩; rwa [neg_neg], fun h => ⟨-j, h, neg_neg j⟩⟩
    refine Finset.mem_filter.2
      ⟨Finset.mem_univ _, H.isFaceUnion_joinHalves h₁ h₂ hu hu' hlab, ?_, ?_, ?_⟩
    · rwa [leftHalf_joinHalves h₁ _ hu]
    · rwa [rightHalf_joinHalves h₂ _ hu']
    · rw [leftHalf_joinHalves h₁ _ hu]
      exact (Finset.mem_filter.1 hJ).2
  · exact joinHalves_halves
  · obtain ⟨J, S₁, S₂⟩ := z
    obtain ⟨-, hmem⟩ := Finset.mem_sigma.1 hz
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_product.1 hmem
    obtain ⟨-, hu, -, (hJeq : pointLabels p₁ S₁ = J)⟩ := Finset.mem_filter.1 hm₁
    subst hJeq
    simp only [leftHalf_joinHalves h₁ _ hu,
      rightHalf_joinHalves h₂ _ (Finset.mem_filter.1 hm₂).2.1]

include H h₁ h₂ in
/-- **The count of empty bigons and squares of the glued code.** -/
theorem natCast_polygonCount (hx₁ : IsBorderedGenerator p₁ low₁ up₁ x₁)
    (hy₁ : IsBorderedGenerator p₁ low₁ up₁ y₁) (hx₂ : IsBorderedGenerator p₂ low₂ up₂ x₂)
    (hy₂ : IsBorderedGenerator p₂ low₂ up₂ y₂) :
    (polygonCount edge P (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂) : ZMod 2) =
      (if x₂ = y₂ then labelCount p₁ edge₁ P₁ ∅ x₁ y₁ else 0) +
        (if x₁ = y₁ then labelCount p₂ edge₂ P₂ ∅ x₂ y₂ else 0) +
        ∑ J ∈ univ.filter (fun J : Finset (ZMod 4) => J ≠ ∅),
          labelCount p₁ edge₁ P₁ J x₁ y₁ * labelCount p₂ edge₂ P₂ (J.image Neg.neg) x₂ y₂ := by
  have hright : (univ.filter fun S => IsFaceUnion edge P S ∧ IsCountedPolygon p₂ edge₂
      (rightHalf edge₂ e S) x₂ y₂ ∧ leftHalf edge₁ e S = ∅ ∧ x₁ = y₁).card =
        if x₁ = y₁ then (labelledPolygons p₂ edge₂ P₂ ∅ x₂ y₂).card else 0 :=
    H.symm.card_filter_left h₂ h₁ (x₁ := x₂) (y₁ := y₂) (x₂ := x₁) (y₂ := y₁)
  have hne : ∀ {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
      {low₀ : Fin m → Fin g ⊕ Fin 2} {x y : Finset (Fin m)} (S : Finset (Fin m × ZMod 4)),
      IsCountedPolygon p₀ edge₀ S x y → S ≠ ∅ := fun S h h0 => by
    obtain ⟨d, hd, -⟩ := h.2.2.2.1.2.2
    exact Finset.notMem_empty d (h0 ▸ hd)
  have hcount : polygonCount edge P (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂) =
      (if x₂ = y₂ then (labelledPolygons p₁ edge₁ P₁ ∅ x₁ y₁).card else 0) +
        (if x₁ = y₁ then (labelledPolygons p₂ edge₂ P₂ ∅ x₂ y₂).card else 0) +
        ∑ J ∈ univ.filter (fun J : Finset (ZMod 4) => J ≠ ∅),
          (labelledPolygons p₁ edge₁ P₁ J x₁ y₁).card *
            (labelledPolygons p₂ edge₂ P₂ (J.image Neg.neg) x₂ y₂).card := by
    rw [polygonCount, Finset.card_eq_sum_ones,
      sum_faces_eq H.edge_edge (H.faceNext_mem h₁ h₂)
        (fun S => IsEmptyPolygon edge P 1 S _ _ ∨ IsEmptyPolygon edge P 2 S _ _) (fun _ => 1),
      ← Finset.card_eq_sum_ones, ← H.card_filter_left h₁ h₂ (x₂ := x₂) (y₂ := y₂), ← hright,
      ← H.card_filter_cross h₁ h₂ (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂),
      ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card (Finset.ext fun S => ?_)
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      rw [and_congr_right fun hS => H.isEmptyPolygon_iff h₁ h₂ hS hx₁ hy₁ hx₂ hy₂]
      simp only [and_or_left, or_assoc]
    · rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨-, hu, -, hc, hJ⟩ := Finset.mem_filter.1 hS'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨-, -, hR, -⟩ | ⟨-, -, hL, -⟩
      · exact hne (low₀ := low₂) _ hc hR
      · exact hJ (by simp [pointLabels, hL])
    · rw [Finset.disjoint_left]
      intro S hS hS'
      exact hne (low₀ := low₁) _ (Finset.mem_filter.1 hS).2.2.1 (Finset.mem_filter.1 hS').2.2.2.1
  rw [hcount]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_sum, Nat.cast_mul,
    natCast_card_labelledPolygons]

end IsGluedCode

end BorderedFloer.CodeGluing
