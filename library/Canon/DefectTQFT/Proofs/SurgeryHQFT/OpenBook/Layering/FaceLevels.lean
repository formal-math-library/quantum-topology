/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Heights
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.System

/-!
# The heights at the middles of the faces

When the heights of a layering rise by whole shares over cores that contain the middles of the
faces next to them, the height of a stage stands still around the middle of each of its triangles
that is a face of a flip.  At two glued faces the heights agree, or are one and zero across the
ends.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.faceLevel`: the height at the middle of a face.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.eventually_height_stageOf`: the heights stand still.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.stageHeight_partner`: the heights at glued faces.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.faceLevel_first`, `faceLevel_last`, `faceLevel_next`:
  the heights at the faces that follow each other at a triangle.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)

/-- The inside of a quadrilateral is open in the page. -/
theorem isOpen_quad_inner (hU : IsOpen U) (k : Fin L.flips) :
    IsOpen (L.quad k '' innerSquare) := by
  have e : L.quad k '' innerSquare =
      U ∩ (fun p => L.height (k + 1) p - L.height k p) ⁻¹' Ioi (0 : ℝ) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hp := L.quad_mem k x hx
      exact ⟨hp, sub_pos.2 ((L.height_lt_succ_iff k _ hp).2 ⟨x, hx, rfl⟩)⟩
    · exact fun ⟨hp, h⟩ => (L.height_lt_succ_iff k p hp).1 (sub_pos.1 h)
  rw [e]
  exact ((L.height_continuousOn _ k.isLt).sub
    (L.height_continuousOn _ k.isLt.le)).isOpen_inter_preimage
    hU isOpen_Ioi

/-- A kept open triangle keeps away from the quadrilateral. -/
theorem notMem_closure_quad [T2Space Y] (k : Fin L.flips) {i : Fin L.size}
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ m, 0 < q m) (h : L.Keeps k i) :
    L.tri k i q ∉ closure (L.quad k '' innerSquare) := by
  have hs : Function.Surjective (proj (L.order k) (L.ratios k)) := fun x =>
    ⟨_, (exists_proj_eq _ _ x 0).1⟩
  have hc : IsCompact (range (L.quad k)) := by
    rw [← hs.range_comp]
    exact isCompact_range ((L.quad k).continuous.comp (continuous_proj _ _))
  refine fun hp => ?_
  obtain ⟨x, hx⟩ := closure_minimal (image_subset_range _ _) hc.isClosed hp
  obtain ⟨hy, hlow, -⟩ := exists_proj_eq (L.order k) (L.ratios k) x 0
  obtain ⟨b, q', hq'⟩ := exists_lowerFace (L.order k) (L.ratios k) _ (by simpa using hlow)
  rw [← hy, ← hq', ← L.tri_lower] at hx
  exact h b (L.tri_eq k k.isLt.le _ _ _ _ hq hx.symm).1.symm

/-- **Around the middle of a face the height of its stage stands still.** -/
theorem eventually_height_stageOf [T2Space Y] {C : Fin L.flips → Set Y}
    (hh : IsHeights (fun k => L.quad k '' innerSquare) C L.height) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m, 0 < q m)
    (hcore : ∀ a : Fin L.flips × Fin 4,
      L.tri (L.stageOf a).1 (L.stageOf a).2 q ∈ interior (C a.1))
    (a : Fin L.flips × Fin 4) :
    ∀ᶠ p in 𝓝 (L.tri (L.stageOf a).1 (L.stageOf a).2 q),
      L.height (L.stageOf a).1 p =
        L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) := by
  classical
  have self : ∀ {j : ℕ} {p : Y} {c : ℝ}, (∀ᶠ p' in 𝓝 p, L.height j p' = c) →
      ∀ᶠ p' in 𝓝 p, L.height j p' = L.height j p := fun h =>
    h.mono fun p' hp' => hp'.trans h.self_of_nhds.symm
  obtain ⟨k, j⟩ := a
  rcases eq_lowerFace_or_eq_upperFace (L.order k) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · -- the faces before
    have hk := hcore (k, lowerFace (L.order k) b)
    simp only [stageOf_lowerFace] at hk ⊢
    set i := L.pair k b
    set s := Finset.univ.filter fun l : Fin L.flips => l < k ∧ ¬ L.Keeps l i
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine self (hh.eventually_eq_zero k k.isLt.le _ fun l hl => ?_)
      have keep : ∀ l' : Fin L.flips, l' < k → L.Keeps l' i := fun l' hl' => by
        by_contra hn
        simp only [s, Finset.filter_eq_empty_iff] at hs
        exact hs (Finset.mem_univ l') ⟨hl', hn⟩
      obtain ⟨e, -⟩ := L.stable_of_keeps (Nat.le_of_lt hl) k.isLt.le
        fun l' _ h => keep l' (Fin.lt_def.2 h)
      rw [← e]
      exact L.notMem_closure_quad l hq (keep l (Fin.lt_def.2 hl))
    · have hm := Finset.max'_mem s hs
      have hmax : ∀ l ∈ s, l ≤ s.max' hs := fun l hl => Finset.le_max' s l hl
      generalize s.max' hs = m at hm hmax
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm hmax
      obtain ⟨b', hb'⟩ := not_forall_not.1 hm.2
      have keep : ∀ l : Fin L.flips, m < l → l < k → L.Keeps l i := fun l h₁ h₂ => by
        by_contra hn
        exact (hmax l ⟨h₂, hn⟩).not_gt h₁
      have hm' := hcore (m, upperFace (L.order m) b')
      simp only [stageOf_upperFace, hb'] at hm'
      obtain ⟨e, -⟩ := L.stable_of_keeps (show m.1 + 1 ≤ k from hm.1) k.isLt.le
        fun l h₁ h₂ => keep l (Fin.lt_def.2 h₁) (Fin.lt_def.2 h₂)
      rw [e] at hm'
      refine self (hh.eventually_eq m k k hm.1 le_rfl _ hm' hk fun l h₁ h₂ => ?_)
      obtain ⟨e, -⟩ := L.stable_of_keeps (Nat.le_of_lt h₂) k.isLt.le
        fun l' h h' => keep l' (Fin.lt_def.2 (h₁.trans_le h)) (Fin.lt_def.2 h')
      rw [← e]
      exact L.notMem_closure_quad l hq (keep l (Fin.lt_def.2 h₁) (Fin.lt_def.2 h₂))
  · -- the faces after
    have hk := hcore (k, upperFace (L.order k) b)
    simp only [stageOf_upperFace] at hk ⊢
    set i := L.pair k b
    set s := Finset.univ.filter fun l : Fin L.flips => k < l ∧ ¬ L.Keeps l i
    rcases s.eq_empty_or_nonempty with hs | hs
    · have keep : ∀ l' : Fin L.flips, k < l' → L.Keeps l' i := fun l' hl' => by
        by_contra hn
        simp only [s, Finset.filter_eq_empty_iff] at hs
        exact hs (Finset.mem_univ l') ⟨hl', hn⟩
      refine self (hh.eventually_eq_one k (k + 1) (Nat.lt_succ_self _) k.isLt _ hk fun l hl => ?_)
      obtain ⟨e, -⟩ := L.stable_of_keeps (show k.1 + 1 ≤ l from hl) l.isLt.le
        fun l' h _ => keep l' (Fin.lt_def.2 h)
      rw [e]
      exact L.notMem_closure_quad l hq (keep l (Fin.lt_def.2 hl))
    · have hm := Finset.min'_mem s hs
      have hmin : ∀ l ∈ s, s.min' hs ≤ l := fun l hl => Finset.min'_le s l hl
      generalize s.min' hs = m at hm hmin
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
      obtain ⟨b', hb'⟩ := not_forall_not.1 hm.2
      have hm' := hcore (m, lowerFace (L.order m) b')
      simp only [stageOf_lowerFace, hb'] at hm'
      obtain ⟨e, -⟩ := L.stable_of_keeps (show k.1 + 1 ≤ m from hm.1) m.isLt.le
        fun l' h h' => by
          by_contra hn
          exact (hmin l' ⟨Fin.lt_def.2 h, hn⟩).not_gt (Fin.lt_def.2 h')
      rw [← e] at hm'
      exact self (hh.eventually_eq k m (k + 1) (Nat.lt_succ_self _) hm.1 _ hk hm'
        fun l h₁ h₂ => by omega)

theorem barycenter_pos (m : Fin 3) : 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) m := by
  show (0 : ℝ) < (Fintype.card (Fin 3) : ℝ)⁻¹
  simp

/-- The height at the middle of a face. -/
def faceLevel (a : Fin L.flips × Fin 4) : ℝ :=
  L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter)

theorem faceLevel_mem (a : Fin L.flips × Fin 4) : L.faceLevel a ∈ Icc (0 : ℝ) 1 :=
  L.height_mem (L.stageOf_le a) _

theorem faceLevel_le {C : Fin L.flips → Set Y}
    (hh : IsHeights (fun k => L.quad k '' innerSquare) C L.height) (k : Fin L.flips) (b : Bool)
    (h : L.tri k (L.pair k b) stdSimplex.barycenter ∈ C k) :
    L.faceLevel (k, lowerFace (L.order k) b) ≤ k / L.flips := by
  rw [faceLevel, stageOf_lowerFace]
  exact hh.le_of_mem k _ h

theorem le_faceLevel {C : Fin L.flips → Set Y}
    (hh : IsHeights (fun k => L.quad k '' innerSquare) C L.height) (k : Fin L.flips) (b : Bool)
    (h : L.tri (k + 1) (L.pair k b) stdSimplex.barycenter ∈ C k) :
    ((k : ℝ) + 1) / L.flips ≤ L.faceLevel (k, upperFace (L.order k) b) := by
  rw [faceLevel, stageOf_upperFace]
  exact hh.ge_of_mem k _ h

/-- The first face at a triangle is at the start. -/
theorem faceLevel_first (k : Fin L.flips) (b : Bool)
    (h : ∀ m : Fin L.flips, m < k → L.Keeps m (L.pair k b)) :
    L.faceLevel (k, lowerFace (L.order k) b) = 0 := by
  rw [faceLevel, stageOf_lowerFace]
  obtain ⟨-, -, e⟩ := L.stable_of_keeps (Nat.zero_le k) k.isLt.le
    fun m _ hm => h m (Fin.lt_def.2 hm)
  rw [← e _ barycenter_pos, L.height_zero]

/-- The last face at a triangle is at the end. -/
theorem faceLevel_last (k : Fin L.flips) (b : Bool)
    (h : ∀ m : Fin L.flips, k < m → L.Keeps m (L.pair k b)) :
    L.faceLevel (k, upperFace (L.order k) b) = 1 := by
  rw [faceLevel, stageOf_upperFace]
  obtain ⟨-, -, e⟩ := L.stable_of_keeps (show k.1 + 1 ≤ L.flips from k.isLt) le_rfl
    fun m hm _ => h m (Fin.lt_def.2 hm)
  rw [e _ barycenter_pos, L.height_flips _ (L.tri_mem _ le_rfl _ _ barycenter_pos)]

/-- **Faces that follow each other at a triangle have one height.** -/
theorem faceLevel_next {k k' : Fin L.flips} {b b' : Bool} (hk : k < k')
    (he : L.pair k' b' = L.pair k b)
    (h : ∀ m : Fin L.flips, k < m → m < k' → L.Keeps m (L.pair k b)) :
    L.faceLevel (k, upperFace (L.order k) b) = L.faceLevel (k', lowerFace (L.order k') b') := by
  rw [faceLevel, faceLevel, stageOf_upperFace, stageOf_lowerFace, he]
  obtain ⟨-, -, e⟩ := L.stable_of_keeps (show k.1 + 1 ≤ k' from hk) k'.isLt.le
    fun m hm hm' => h m (Fin.lt_def.2 hm) (Fin.lt_def.2 hm')
  exact e _ barycenter_pos

variable {M : Type} [TopologicalSpace M] {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

include hf in
/-- **The heights at glued faces** agree, or are one and zero across the ends. -/
theorem stageHeight_partner (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m, 0 < q m) :
    let p := L.tri (L.stageOf a).1 (L.stageOf a).2 q
    let p' := L.tri (L.stageOf (L.partner a)).1 (L.stageOf (L.partner a)).2 q
    let t := L.height (L.stageOf a).1 p
    let t' := L.height (L.stageOf (L.partner a)).1 p'
    (p = p' ∧ t = t') ∨ (t = 1 ∧ t' = 0 ∧ μ p = p') ∨ (t = 0 ∧ t' = 1 ∧ μ p' = p) := by
  intro p p' t t'
  have e := (L.stagePoint_atFace hf (L.stageOf_le a) (L.partner_spec a).2.1 hq).symm
  rw [L.cellMap_face hf] at e
  rcases (hf.eq_iff p (L.tri_mem _ (L.stageOf_le a) _ q hq) _ _ _).1 e with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · refine Or.inl ⟨h₁, ?_⟩
    have := congrArg Subtype.val h₂
    rwa [L.stageHeight_coe (L.stageOf_le a), L.stageHeight_coe (L.stageOf_le _)] at this
  · rw [L.stageHeight_coe (L.stageOf_le a)] at h₁
    rw [L.stageHeight_coe (L.stageOf_le _)] at h₂
    exact Or.inr (Or.inl ⟨h₁, h₂, h₃⟩)
  · rw [L.stageHeight_coe (L.stageOf_le a)] at h₁
    rw [L.stageHeight_coe (L.stageOf_le _)] at h₂
    exact Or.inr (Or.inr ⟨h₁, h₂, h₃⟩)

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

end
