/-
An atlas of star charts with the charts of the nodes rotated by whole slots.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Coords
import Canon.Lemmas.Clasper.TurnOver

/-!
# Rotating the charts of nodes

The standard disc with its three slots is invariant under the rotations by multiples of a third of
a turn.  Composing the chart of each node with such a rotation and shifting the slots of the node
gives another atlas of the same decomposed surface, with the same twists and the same tubes.

## Main results

* `Clasper.IsAtlas.rotate`.
-/

open Set Function
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Clasper

variable {nl nd nn : ℕ}

/-- The rotation applied at a constituent: `r v` at the node `v`, none elsewhere. -/
def rotateAt (r : Fin nn → Fin 3) : Fin nl ⊕ Fin nd ⊕ Fin nn → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) r)

/-- The shift of the slots of the nodes. -/
def rotatePlace (r : Fin nn → Fin 3) :
    Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 where
  toFun := Sum.map id (Sum.map id fun vk => (vk.1, r vk.1 + vk.2))
  invFun := Sum.map id (Sum.map id fun vk => (vk.1, -r vk.1 + vk.2))
  left_inv := by rintro (l | d | ⟨v, k⟩) <;> simp
  right_inv := by rintro (l | d | ⟨v, k⟩) <;> simp

/-- Rotating the slots keeps the constituent of a place. -/
theorem endConstituent_rotatePlace (r : Fin nn → Fin 3)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    endConstituent (rotatePlace r x) = endConstituent x := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The slot of a place after rotating the slots. -/
theorem endSlot_rotatePlace (r : Fin nn → Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    endSlot (rotatePlace r x) = rotateAt r (endConstituent x) + endSlot x := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The rotations by whole slots keep the standard disc. -/
theorem slotRot_mem_stdDisc (m : Fin 3) {p : ℝ × ℂ} (hp : p ∈ stdDisc) : slotRot m p ∈ stdDisc := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, by simpa [slotRot, norm_slotDir] using h2, fun k => ?_⟩
  have e : conj (slotDir k) * (slotRot m p).2 = conj (slotDir (k - m)) * p.2 := by
    show conj (slotDir k) * (slotDir m * p.2) = _
    rw [← mul_assoc, conj_slotDir, conj_slotDir, ← slotDir_add]
    congr 2
    abel
  rw [e]
  exact h3 (k - m)

/-- A set invariant under the rotations is mapped onto itself by each of them. -/
theorem slotRot_image_eq {X : Set (ℝ × ℂ)} (h : ∀ m, ∀ p ∈ X, slotRot m p ∈ X) (m : Fin 3) :
    slotRot m '' X = X := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => h m p hp) fun p hp =>
    ⟨slotRot (-m) p, h _ p hp, ?_⟩
  rw [slotRot_slotRot, add_neg_cancel, slotRot_zero]

/-- The rotations of the slots keep the chart domains. -/
theorem slotRot_mem_chartDomain_rotateAt (r : Fin nn → Fin 3) (c : Fin nl ⊕ Fin nd ⊕ Fin nn)
    {p : ℝ × ℂ} (hp : p ∈ chartDomain c) : slotRot (rotateAt r c) p ∈ chartDomain c := by
  rcases c with l | d | v
  · simpa [rotateAt, slotRot_zero] using hp
  · simpa [rotateAt, slotRot_zero] using hp
  · rcases hp with ⟨h1, h2⟩ | hp
    · exact Or.inl ⟨h1, by simpa [slotRot, norm_slotDir] using h2⟩
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
      rw [slotRot_slotRot]
      exact Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ hq⟩)

/-- The rotations of the slots map each chart domain onto itself. -/
theorem slotRot_image_chartDomain (r : Fin nn → Fin 3) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    slotRot (rotateAt r c) '' chartDomain c = chartDomain c := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => slotRot_mem_chartDomain_rotateAt r c hp)
    fun p hp => ⟨slotRot (-rotateAt r c) p, ?_, ?_⟩
  · have e : -rotateAt r c = rotateAt (fun v => -r v) c := by
      rcases c with l | d | v <;> simp [rotateAt]
    rw [e]
    exact slotRot_mem_chartDomain_rotateAt _ c hp
  · rw [slotRot_slotRot, add_neg_cancel, slotRot_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **Rotating the charts of nodes by whole slots.** -/
theorem IsAtlas.rotate (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (r : Fin nn → Fin 3) :
    IsAtlas o γ leaf diskLeaf node edge ((rotatePlace r).trans ends) twist
      (fun c => χ c ∘ slotRot (rotateAt r c)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun c => ?_, fun c p hp => ?_, fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_,
    fun c c' p p' hp hp' => ?_, fun l p hp => ?_, fun v p hp => ?_, fun d => ?_⟩
  · exact (h1 c).comp (contDiff_slotRot _).contMDiff.contMDiffOn
      fun p hp => slotRot_mem_chartDomain_rotateAt r c hp
  · have hq := slotRot_mem_chartDomain_rotateAt r c hp
    exact ⟨(h2 c _ hq).1, (h2 c _ hq).2.comp (preservesAt_slotRot _ p)
      (((h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hq)).mdifferentiableAt (by simp))
      ((contDiff_slotRot _).contMDiff.mdifferentiableAt (by simp))⟩
  · simpa [rotateAt, funext slotRot_zero, image_comp] using h3 l
  · simpa [rotateAt, funext slotRot_zero, image_comp] using h4 d
  · rw [image_comp, slotRot_image_eq (fun m _ hp => slotRot_mem_stdDisc m hp)]
    exact h5 v
  · have h := h6 (rotatePlace r x)
    rw [endConstituent_rotatePlace, endSlot_rotatePlace] at h
    rw [image_comp, Equiv.trans_apply, h, image_image, image_image, image_image]
    simp only [slotRot_slotRot]
  · show χ c (slotRot _ p) = χ c' (slotRot _ p') ↔ _
    rw [h7 c c' _ _ (slotRot_mem_chartDomain_rotateAt r c hp)
      (slotRot_mem_chartDomain_rotateAt r c' hp')]
    constructor
    · rintro (⟨rfl, he⟩ | ⟨x, y, hxy, hedge, rfl, rfl, q, hq, hpq, hpq'⟩)
      · exact Or.inl ⟨rfl, slotRot_injective _ he⟩
      · obtain ⟨x, rfl⟩ := (rotatePlace r).surjective x
        obtain ⟨y, rfl⟩ := (rotatePlace r).surjective y
        simp only [endConstituent_rotatePlace, endSlot_rotatePlace, ← slotRot_slotRot] at hpq hpq'
        exact Or.inr ⟨x, y, fun e => hxy (by rw [e]), hedge,
          (endConstituent_rotatePlace r x).symm, (endConstituent_rotatePlace r y).symm, q, hq,
          slotRot_injective _ hpq, slotRot_injective _ hpq'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨x, y, hxy, hedge, rfl, rfl, q, hq, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨rotatePlace r x, rotatePlace r y, fun e => hxy ((rotatePlace r).injective e),
          hedge, endConstituent_rotatePlace r x, endConstituent_rotatePlace r y, q, hq, ?_, ?_⟩
        · rw [endSlot_rotatePlace, ← slotRot_slotRot]
        · rw [endSlot_rotatePlace, ← slotRot_slotRot]
          rfl
  · exact h8 l _ (slotRot_mem_chartDomain_rotateAt r (Sum.inl l) hp)
  · exact h9 v _ (slotRot_mem_chartDomain_rotateAt r (Sum.inr (Sum.inr v)) hp)
  · simpa [rotateAt, funext slotRot_zero] using h10 d

end Clasper
