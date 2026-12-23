/-
The order of the faces on the rim of a box.
-/
import Canon.Lemmas.FerromagneticPoint.Pieces
import Canon.Lemmas.FerromagneticPoint.Rim

/-!
# The order of the faces on the rim of a box

The rim of a box on the torus is the boundary of a planar network: two paths in the box whose ends
alternate on the rim meet.

## Main definitions

* `AdditionalLemmas.RandomBond.IsRimOrder`: an order on the boundary of a planar network.
* `AdditionalLemmas.RandomBond.boxRim`, `AdditionalLemmas.RandomBond.boxPlace`: the faces on the rim of a box
  and their places.

## Main results

* `AdditionalLemmas.RandomBond.isRimOrder_boxPlace`: the rim of a box is such a boundary.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Order

variable {V E : Type*} {ends : E → V × V} {p : E → ℝ} {R R' : Set V} {r : V → ℤ}

/-- The vertices in `R` lie in the order `r` on the boundary of a planar network. -/
def IsRimOrder (ends : E → V × V) (p : E → ℝ) (R : Set V) (r : V → ℤ) : Prop :=
  Set.InjOn r R ∧ ∀ σ, ∀ u₁ ∈ R, ∀ u₂ ∈ R, ∀ u₃ ∈ R, ∀ u₄ ∈ R, r u₁ < r u₂ → r u₂ < r u₃ →
    r u₃ < r u₄ → Joined ends p σ u₁ u₃ → Joined ends p σ u₂ u₄ → Joined ends p σ u₁ u₂

/-- The opposite order. -/
theorem IsRimOrder.neg (h : IsRimOrder ends p R r) : IsRimOrder ends p R fun v => -r v :=
  ⟨fun _ hu _ hv huv => h.1 hu hv (neg_injective huv), fun σ u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ h₁₂ h₂₃ h₃₄ h₁₃
    h₂₄ => (h₁₃.trans (h.2 σ u₄ h₄ u₃ h₃ u₂ h₂ u₁ h₁ (neg_lt_neg_iff.1 h₃₄) (neg_lt_neg_iff.1 h₂₃)
      (neg_lt_neg_iff.1 h₁₂) h₂₄.symm h₁₃.symm).symm).trans h₂₄.symm⟩

/-- Fewer vertices. -/
theorem IsRimOrder.mono (h : IsRimOrder ends p R r) (hR : R' ⊆ R) : IsRimOrder ends p R' r :=
  ⟨h.1.mono hR, fun σ u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ => h.2 σ u₁ (hR h₁) u₂ (hR h₂) u₃ (hR h₃) u₄ (hR h₄)⟩

end Order

variable {L x₁ x₂ y₁ y₂ : ℕ}

/-- The faces on the rim of a box. -/
def boxRim (L x₁ x₂ y₁ y₂ : ℕ) : Set (ZMod L × ZMod L) :=
  {v | v ∈ box L x₁ x₂ y₁ y₂ ∧ (v.1.val = x₁ ∨ v.1.val = x₂ ∨ v.2.val = y₁ ∨ v.2.val = y₂)}

/-- The place of a face on the rim of a box, counted against the clock from the place `c`. -/
def boxPlace (x₁ x₂ y₁ y₂ : ℕ) (c : ℤ) (v : ZMod L × ZMod L) : ℤ :=
  if rimIndex x₁ x₂ y₁ y₂ (coord v) < c then
    rimIndex x₁ x₂ y₁ y₂ (coord v) + 2 * ((x₂ - x₁) + (y₂ - y₁))
  else rimIndex x₁ x₂ y₁ y₂ (coord v)

/-- The place of a face on the rim of a box in terms of its coordinates. -/
theorem exists_boxPlace_eq (x₁ x₂ y₁ y₂ : ℕ) (c : ℤ) (v : ZMod L × ZMod L) :
    ∃ i, boxPlace x₁ x₂ y₁ y₂ c v = (if i < c then i + 2 * ((x₂ - x₁) + (y₂ - y₁)) else i) ∧
      (v.2.val = y₂ ∧ i = 2 * (y₂ - y₁) + (x₂ - x₁) + (x₂ - v.1.val) ∨
        v.2.val ≠ y₂ ∧ v.1.val = x₁ ∧ i = y₂ - v.2.val ∨
        v.2.val ≠ y₂ ∧ v.1.val ≠ x₁ ∧ v.2.val = y₁ ∧ i = y₂ - y₁ + (v.1.val - x₁) ∨
        v.2.val ≠ y₂ ∧ v.1.val ≠ x₁ ∧ v.2.val ≠ y₁ ∧
          i = y₂ - y₁ + (x₂ - x₁) + (v.2.val - y₁)) := by
  refine ⟨_, rfl, ?_⟩
  simpa [coord] using rimIndex_cases x₁ x₂ y₁ y₂ (coord v)

variable [NeZero L]

/-- The rim of a box on the torus is the boundary of a planar network. -/
theorem isRimOrder_boxPlace (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₂ : x₂ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L)
    (c : ℤ) {p : ZMod L × ZMod L × Fin 2 → ℝ}
    (hp : ∀ e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), p e = 1 / 2) :
    IsRimOrder (edgeFaces L) p (boxRim L x₁ x₂ y₁ y₂) (boxPlace x₁ x₂ y₁ y₂ c) := by
  obtain ⟨x, hx'⟩ := Nat.exists_eq_add_of_lt hx
  obtain ⟨y, hy'⟩ := Nat.exists_eq_add_of_lt hy
  set z : ZMod L × ZMod L := (x₁, y₁) with hz
  have hsub : ∀ v ∈ box L x₁ x₂ y₁ y₂, (v - z).1.val = v.1.val - x₁ ∧
      (v - z).2.val = v.2.val - y₁ := fun v hv => by
    rw [mem_box] at hv
    have h1 : ((x₁ : ZMod L)).val = x₁ := ZMod.val_natCast_of_lt (by omega)
    have h2 : ((y₁ : ZMod L)).val = y₁ := ZMod.val_natCast_of_lt (by omega)
    refine ⟨(ZMod.val_sub ?_).trans ?_, (ZMod.val_sub ?_).trans ?_⟩
    · rw [h1]; exact hv.1.1
    · rw [h1]
    · rw [h2]; exact hv.2.1
    · rw [h2]
  have hrim : ∀ v ∈ boxRim L x₁ x₂ y₁ y₂, v - z ∈ rim L (x + 1) (y + 1) := fun v hv => by
    have h1 := hsub v hv.1
    obtain ⟨h2, h3⟩ := hv
    rw [mem_box] at h2
    exact ⟨by rw [mem_box]; omega, by omega⟩
  have hplace : ∀ v ∈ boxRim L x₁ x₂ y₁ y₂,
      boxPlace x₁ x₂ y₁ y₂ c v = rimPlace (x + 1) (y + 1) c (v - z) := fun v hv => by
    have h1 := hsub v hv.1
    obtain ⟨h2, h3⟩ := hv
    rw [mem_box] at h2
    have h4 : rimIndex x₁ x₂ y₁ y₂ (coord v) =
        rimIndex 0 (x + 1 : ℕ) 0 (y + 1 : ℕ) (coord (v - z)) := by
      have h5 := rimIndex_cases x₁ x₂ y₁ y₂ (coord v)
      have h6 := rimIndex_cases 0 (x + 1 : ℕ) 0 (y + 1 : ℕ) (coord (v - z))
      simp only [coord, h1] at h5 h6 ⊢
      omega
    unfold boxPlace rimPlace
    rw [h4]
    split_ifs <;> omega
  -- paths that cross
  have hX : ∀ σ u v, Joined (edgeFaces L) p σ u v → Linked (edgeFaces L) (box L 0 (x + 1) 0 (y + 1))
      (fun w => Joined (edgeFaces L) p σ u (w + z)) (u - z) (v - z) := fun σ u v huv => by
    induction huv with
    | refl => exact .refl
    | @tail v w hv hvw ih =>
      have h1 : ∀ {v w : ZMod L × ZMod L} (g : ZMod L × ZMod L × Fin 2), edgeFaces L g = (v, w) →
          edgeFaces L (g.1 - z.1, g.2.1 - z.2, g.2.2) = (v - z, w - z) := by
        rintro v w ⟨k, l, m⟩ hg
        fin_cases m <;> cases hg
        · exact Prod.ext rfl (Prod.ext rfl (sub_right_comm _ _ _))
        · exact Prod.ext rfl (Prod.ext (sub_right_comm _ _ _) rfl)
      have h2 : ∀ v ∈ box L x₁ x₂ y₁ y₂, v - z ∈ box L 0 (x + 1) 0 (y + 1) := fun v hv => by
        have h3 := hsub v hv
        rw [mem_box] at hv ⊢
        omega
      obtain ⟨hvw', g, hg, hg'⟩ := hvw
      have h3 : g ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) := not_not.1 (mt (hp g) hg)
      refine ih.tail ⟨⟨?_, ?_⟩, (g.1 - z.1, g.2.1 - z.2, g.2.2), ?_, hg'.imp (h1 g) (h1 g)⟩
      · dsimp only
        rwa [sub_add_cancel]
      · dsimp only
        rw [sub_add_cancel]
        exact hv.tail ⟨hvw', g, hg, hg'⟩
      · have h4 := h1 g rfl
        exact ⟨by rw [h4]; exact h2 _ h3.1, by rw [h4]; exact h2 _ h3.2⟩
  refine ⟨fun u hu v hv huv => ?_, fun σ u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ h₁₂ h₂₃ h₃₄ h₁₃ h₂₄ => ?_⟩
  · rw [hplace u hu, hplace v hv] at huv
    exact sub_left_injective (injOn_rimPlace _ (hrim u hu) (hrim v hv) huv)
  · rw [hplace u₁ h₁, hplace u₂ h₂] at h₁₂
    rw [hplace u₂ h₂, hplace u₃ h₃] at h₂₃
    rw [hplace u₃ h₃, hplace u₄ h₄] at h₃₄
    obtain ⟨v, hv, hv'⟩ := exists_of_linked_of_rimPlace (by omega) (by omega) (by omega)
      (by omega) _ (hrim _ h₁) (hrim _ h₂) (hrim _ h₃) (hrim _ h₄) h₁₂ h₂₃ h₃₄ (hX _ _ _ h₁₃)
      (hX _ _ _ h₂₄)
    exact hv.trans hv'.symm

/-- A box without erased bonds is connected. -/
theorem joined_box (hx₂ : x₂ + 2 ≤ L) {p : ZMod L × ZMod L × Fin 2 → ℝ}
    {σ : ZMod L × ZMod L → ZMod 2}
    (hp : ∀ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), p e ≠ 1 / 2)
    (hσ : ∀ u ∈ box L x₁ x₂ y₁ y₂, ∀ v ∈ box L x₁ x₂ y₁ y₂, σ u = σ v) {u v : ZMod L × ZMod L}
    (hu : u ∈ box L x₁ x₂ y₁ y₂) (hv : v ∈ box L x₁ x₂ y₁ y₂) : Joined (edgeFaces L) p σ u v :=
  Relation.ReflTransGen.mono (fun v w h => ⟨hσ v h.1.1 w h.1.2, h.2.imp fun e he =>
    ⟨hp e he.1, he.2⟩⟩) _ _ (linked_box hx₂ subset_rfl subset_rfl hu hv)

end AdditionalLemmas.RandomBond
