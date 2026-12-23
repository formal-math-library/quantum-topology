/-
Colourings of traces linked to their ends.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Colouring

/-!
# Colourings of linked sets

If every point of a set is linked inside it to one of finitely many ends, the colourings with given
values at the ends are one, when the values agree on linked ends, and none otherwise.

## Main results

* `DefectTQFT.FrobeniusNetwork.card_colourings_of_linked`: the count.
* `DefectTQFT.FrobeniusNetwork.card_colourings_eq_of_linked`: equal links give equal counts.
-/

open Set

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {α : Type*}

/-- A colouring is constant on the connected parts. -/
theorem apply_eq_of_mem_connectedComponentIn {T : Set (ℝ × ℝ)} {f : T → Bool}
    (hf : IsLocallyConstant f) {x y : T} (h : y.1 ∈ connectedComponentIn T x.1) : f y = f x := by
  refine hf.apply_eq_of_isPreconnected
    (s := Subtype.val ⁻¹' connectedComponentIn T x.1) ?_ h (mem_connectedComponentIn x.2)
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rw [Subtype.image_preimage_coe, inter_eq_right.2 (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

open Classical in
/-- **The colourings of a linked set.** -/
theorem card_colourings_of_linked [Finite α] {T : Set (ℝ × ℝ)} {e : α → ℝ × ℝ}
    (he : ∀ i, e i ∈ T) (hlink : ∀ x ∈ T, ∃ i, x ∈ connectedComponentIn T (e i)) (g : α → Bool) :
    Nat.card (colourings T e g) =
      if ∀ i j, e j ∈ connectedComponentIn T (e i) → g i = g j then 1 else 0 := by
  split
  · next hg =>
    choose i hi using fun x : T => hlink x x.2
    have hcomp : ∀ x : T, ∀ j, x.1 ∈ connectedComponentIn T (e j) → g (i x) = g j := fun x j hj =>
      hg _ _ (by
        rw [connectedComponentIn_eq (hi x), ← connectedComponentIn_eq hj]
        exact mem_connectedComponentIn (he j))
    let f : T → Bool := fun x => g (i x)
    have hcl : ∀ b, IsClosed (f ⁻¹' {b}) := fun b => by
      have : f ⁻¹' {b} = ⋃ j ∈ {j | g j = b}, connectedComponent (⟨e j, he j⟩ : T) := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, exists_prop, f]
        constructor
        · intro hb
          refine ⟨i x, hb, ?_⟩
          have := hi x
          rw [connectedComponentIn_eq_image (he _)] at this
          obtain ⟨y, hy, hyx⟩ := this
          exact Subtype.ext hyx ▸ hy
        · rintro ⟨j, rfl, hj⟩
          refine hcomp x j ?_
          rw [connectedComponentIn_eq_image (he j)]
          exact ⟨x, hj, rfl⟩
      rw [this]
      exact (toFinite _).isClosed_biUnion fun j _ => isClosed_connectedComponent
    have hf : IsLocallyConstant f := IsLocallyConstant.iff_isOpen_fiber.2 fun b => by
      have : f ⁻¹' {b} = (f ⁻¹' {!b})ᶜ := by
        ext x
        cases h : f x <;> cases b <;> simp [h]
      rw [this]
      exact (hcl _).isOpen_compl
    have : colourings T e g = {f} := by
      ext f'
      refine ⟨fun hf' => funext fun x => ?_, ?_⟩
      · rw [apply_eq_of_mem_connectedComponentIn hf'.1 (x := ⟨e (i x), he _⟩) (hi x)]
        exact hf'.2 _ _
      · rintro rfl
        exact ⟨hf, fun j h => hcomp ⟨e j, h⟩ j (mem_connectedComponentIn h)⟩
    rw [this]; simp
  · next hg =>
    push Not at hg
    obtain ⟨i, j, hij, hne⟩ := hg
    have : colourings T e g = ∅ := by
      refine eq_empty_of_forall_notMem fun f hf => hne ?_
      rw [← hf.2 i (he i), ← hf.2 j (he j)]
      exact (apply_eq_of_mem_connectedComponentIn hf.1 (x := ⟨e i, he i⟩) (y := ⟨e j, he j⟩)
        hij).symm
    rw [this]; simp

/-- **Equally linked ends give equal counts.** -/
theorem card_colourings_eq_of_linked [Finite α] {T T' : Set (ℝ × ℝ)} {e : α → ℝ × ℝ}
    (he : ∀ i, e i ∈ T) (he' : ∀ i, e i ∈ T')
    (hlink : ∀ x ∈ T, ∃ i, x ∈ connectedComponentIn T (e i))
    (hlink' : ∀ x ∈ T', ∃ i, x ∈ connectedComponentIn T' (e i))
    (h : ∀ i j, e j ∈ connectedComponentIn T (e i) ↔ e j ∈ connectedComponentIn T' (e i))
    (g : α → Bool) : Nat.card (colourings T e g) = Nat.card (colourings T' e g) := by
  classical
  rw [card_colourings_of_linked he hlink, card_colourings_of_linked he' hlink']
  simp only [h]

end DefectTQFT.FrobeniusNetwork

end
