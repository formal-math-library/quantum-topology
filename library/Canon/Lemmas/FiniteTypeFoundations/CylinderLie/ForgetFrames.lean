/-
Frame braids with a family of leaves forgotten.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FrameBraid
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands

/-!
# Forgetting a family of leaves

The clasps of two families of leaves side by side never join the two families, so forgetting the
strands of one family leaves the braid of the frame of the other, placed on the remaining strands.
Two braids which agree after forgetting either family differ by a product of conjugates of twists
of a strand of one family with a strand of the other.

## Main results

* `FiniteTypeFoundations.CylinderLie.forget_frameBraid_left`, `forget_frameBraid_right`.
* `FiniteTypeFoundations.CylinderLie.mem_normalClosure_of_blocks`.
-/

open Braid Braid.PureBraidGroup
open FiniteTypeFoundations

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m n : ℕ}

/-- The strands of the leaves `lo ≤ a < hi` in a frame with `M` leaves: both legs. -/
def leafStrands (g M lo hi : ℕ) : Finset (Fin (2 * (g + M + g))) :=
  Finset.univ.filter fun p => 2 * (g + lo) ≤ p.val ∧ p.val < 2 * (g + hi)

/-- The clasp has no strand of the leaves `lo ≤ a < hi`. -/
def avoids (g lo hi : ℕ) (pq : ℕ × ℕ) : Bool :=
  decide ((pq.1 < 2 * (g + lo) ∨ 2 * (g + hi) ≤ pq.1) ∧
    (pq.2 < 2 * (g + lo) ∨ 2 * (g + hi) ≤ pq.2))

/-- A list over two blocks of indices is the list over the first followed by that over the
second. -/
theorem flatMap_finRange_add {β : Type*} (F : Fin (m + n) → List β) :
    (List.finRange (m + n)).flatMap F =
      ((List.finRange m).flatMap fun a => F (Fin.castAdd n a)) ++
        (List.finRange n).flatMap fun b => F (Fin.natAdd m b) := by
  simp only [← List.ofFn_id, List.flatMap_def, List.map_ofFn, ← List.flatten_append]
  rw [List.ofFn_add]
  rfl

/-- The clasps of a forgotten leaf are left out. -/
theorem filter_strands_inside {M lo hi : ℕ} {a : Fin M} (hlo : lo ≤ a.val) (hhi : a.val < hi)
    (x : LeafSite g M) :
    (pairStrands a x).filter (avoids g lo hi) = [] ∧
      (∀ i, (bottomStrands i a x).filter (avoids g lo hi) = []) ∧
        ∀ i, (topStrands i a x).filter (avoids g lo hi) = [] := by
  cases x <;> simp only [pairStrands, bottomStrands, topStrands, List.filter_nil, true_and,
    implies_true, and_true]
  case bottom j σ =>
    intro i
    have := (!σ).toNat_le
    split_ifs <;> simp [avoids, leafLeg]
    omega
  case top j σ =>
    intro i
    have := σ.toNat_le
    split_ifs <;> simp [avoids, leafLeg]
    omega
  case pair b σ =>
    have := σ.toNat_le
    split_ifs <;> simp [avoids, leafLeg]
    omega

/-- The clasps of a remaining leaf are its clasps, renumbered. -/
theorem filter_strands_outside {M K lo hi : ℕ} (ι : Fin K → Fin M) (E : ℕ → ℕ)
    (hι : ∀ a b, ι a < ι b ↔ a < b) (hout : ∀ a, (ι a).val < lo ∨ hi ≤ (ι a).val) (hhi : hi ≤ M)
    (hlow : ∀ p < 2 * g, E p = p)
    (hleaf : ∀ a : Fin K, ∀ d < 2, E (2 * (g + a) + d) = 2 * (g + ι a) + d)
    (htop : ∀ i, E (2 * (g + K + i)) = 2 * (g + M + i)) (a : Fin K) (x : LeafSite g K) :
    (pairStrands (ι a) (x.move ι)).filter (avoids g lo hi) =
        (pairStrands a x).map (Prod.map E E) ∧
      (∀ i, (bottomStrands i (ι a) (x.move ι)).filter (avoids g lo hi) =
        (bottomStrands i a x).map (Prod.map E E)) ∧
        ∀ i, (topStrands i (ι a) (x.move ι)).filter (avoids g lo hi) =
          (topStrands i a x).map (Prod.map E E) := by
  cases x <;> simp only [LeafSite.move, pairStrands, bottomStrands, topStrands, List.filter_nil,
    List.map_nil, true_and, implies_true, and_true]
  case bottom j σ =>
    intro i
    have := (!σ).toNat_le
    have := hout a
    have := hlow (2 * i.val + 1) (by omega)
    have := hleaf a (!σ).toNat (by omega)
    split_ifs <;> simp [avoids, leafLeg, *]
    omega
  case top j σ =>
    intro i
    have := σ.toNat_le
    have := hout a
    have := hleaf a σ.toNat (by omega)
    split_ifs <;> simp [avoids, leafLeg, *]
    omega
  case pair b σ =>
    have := σ.toNat_le
    have := hout a
    have := hout b
    have := hleaf a σ.toNat (by omega)
    have : E (2 * (g + b)) = 2 * (g + ι b) := by simpa using hleaf b 0 (by omega)
    simp only [hι]
    split_ifs <;> simp [avoids, leafLeg, *]
    omega

/-- The clasps of a frame which avoid a block of leaves are those of the frame of the other
leaves. -/
theorem filter_framePairs {M K lo hi : ℕ} (col : Fin M → LeafSite g M)
    (col' : Fin K → LeafSite g K) (ι : Fin K → Fin M) (E : ℕ → ℕ)
    (hcol : ∀ a, col (ι a) = (col' a).move ι)
    (hι : ∀ a b, ι a < ι b ↔ a < b) (hout : ∀ a, (ι a).val < lo ∨ hi ≤ (ι a).val) (hhi : hi ≤ M)
    (hlow : ∀ p < 2 * g, E p = p)
    (hleaf : ∀ a : Fin K, ∀ d < 2, E (2 * (g + a) + d) = 2 * (g + ι a) + d)
    (htop : ∀ i, E (2 * (g + K + i)) = 2 * (g + M + i))
    (hsplit : ∀ F : Fin M → List (ℕ × ℕ), (∀ a : Fin M, lo ≤ a.val → a.val < hi → F a = []) →
      (List.finRange M).flatMap F = (List.finRange K).flatMap fun a => F (ι a)) :
    (framePairs col).filter (avoids g lo hi) = (framePairs col').map (Prod.map E E) := by
  have hkeep := fun a => filter_strands_outside ι E hι hout hhi hlow hleaf htop a (col' a)
  simp only [framePairs, List.filter_append, List.filter_flatMap, List.map_append,
    List.map_flatMap]
  refine congrArg₂ _ ?_ (List.flatMap_congr fun i _ =>
    congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_))
  · rw [hsplit _ fun a h h' => (filter_strands_inside h h' (col a)).1]
    exact List.flatMap_congr fun a _ => by rw [hcol, (hkeep a).1]
  · rw [hsplit _ fun a h h' => (filter_strands_inside h h' (col a)).2.1 i]
    exact List.flatMap_congr fun a _ => by rw [hcol, (hkeep a).2.1 i]
  · simp [avoids, hlow (2 * i.val + 1) (by omega), htop]
    omega
  · rw [hsplit _ fun a h h' => (filter_strands_inside h h' (col a)).2.2 i]
    exact List.flatMap_congr fun a _ => by rw [hcol, (hkeep a).2.2 i]

/-- A frame whose clasps, when those meeting the forgotten strands are left out, are the
clasps of another frame on the remaining strands. -/
theorem forget_frameBraid_of_filter {M K lo hi : ℕ} (col : Fin M → LeafSite g M)
    (col' : Fin K → LeafSite g K) (E : ℕ → ℕ)
    (hfilter : (framePairs col).filter (avoids g lo hi) = (framePairs col').map (Prod.map E E))
    (r : ↥(PureBraidGroup (2 * (g + M + g))) →* ↥(PureBraidGroup (2 * (g + M + g))))
    (hr : ∀ (a b : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
      r x = if a ∈ leafStrands g M lo hi ∨ b ∈ leafStrands g M lo hi then 1 else x)
    (e : Fin (2 * (g + K + g)) → Fin (2 * (g + M + g))) (he : ∀ p, (e p).val = E p.val)
    (φ : ↥(PureBraidGroup (2 * (g + K + g))) →* ↥(PureBraidGroup (2 * (g + M + g))))
    (hφ : ∀ (s t : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A s t →
      (φ x : BraidGroup _) = A (e s) (e t)) :
    r (frameBraid col) = φ (frameBraid col') := by
  have hk : ∀ pq, r (claspBraid _ pq) =
      if avoids g lo hi pq then claspBraid _ pq else 1 := by
    intro pq
    unfold claspBraid
    split
    next h =>
      have hA := hr ⟨pq.1, h.1⟩ ⟨pq.2, h.2⟩ ⟨_, A_mem _ _⟩ rfl
      rw [show (⟨(A (⟨pq.1, h.1⟩ : Fin _) ⟨pq.2, h.2⟩)⁻¹, inv_mem (A_mem _ _)⟩ :
          ↥(PureBraidGroup (2 * (g + M + g)))) = ⟨_, A_mem _ _⟩⁻¹ from rfl, map_inv, hA]
      simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and, avoids,
        decide_eq_true_eq]
      split_ifs <;> first | rfl | exact inv_one | omega
    next => simp
  have hrprod : ∀ l : List (ℕ × ℕ), r ((l.map (claspBraid _)).prod) =
      ((l.filter (avoids g lo hi)).map (claspBraid _)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons pq l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, hk, List.filter_cons]
      split_ifs <;> simp
  rw [frameBraid, hrprod, List.filter_reverse, hfilter, frameBraid, map_list_prod,
    ← List.map_reverse, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun pq hpq => ?_)
  obtain ⟨h, h'⟩ := lt_of_mem_framePairs (List.mem_reverse.1 hpq)
  have h1 : pq.1 < 2 * (g + K + g) := h.trans h'
  simp only [Function.comp_apply, claspBraid, dif_pos (And.intro h1 h'), Prod.map_fst,
    Prod.map_snd, dif_pos (And.intro (he ⟨pq.1, h1⟩ ▸ (e ⟨pq.1, h1⟩).isLt)
      (he ⟨pq.2, h'⟩ ▸ (e ⟨pq.2, h'⟩).isLt))]
  rw [← inv_inj, ← map_inv]
  refine Subtype.ext (Eq.trans ?_ (hφ ⟨pq.1, h1⟩ ⟨pq.2, h'⟩ _ (by simp)).symm)
  simp only [InvMemClass.coe_inv, inv_inv]
  exact congrArg₂ A (Fin.ext (he ⟨pq.1, h1⟩).symm) (Fin.ext (he ⟨pq.2, h'⟩).symm)

/-- Forgetting the first family. -/
theorem forget_frameBraid_left (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n)
    (e : Fin (2 * (g + n + g)) → Fin (2 * (g + (m + n) + g)))
    (he : ∀ p, (e p).val = if p.val < 2 * g then p.val else p.val + 2 * m)
    (r : ↥(PureBraidGroup (2 * (g + (m + n) + g))) →* ↥(PureBraidGroup (2 * (g + (m + n) + g))))
    (hr : ∀ (a b : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
      r x = if a ∈ leafStrands g (m + n) 0 m ∨ b ∈ leafStrands g (m + n) 0 m then 1 else x)
    (φ : ↥(PureBraidGroup (2 * (g + n + g))) →* ↥(PureBraidGroup (2 * (g + (m + n) + g))))
    (hφ : ∀ (s t : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A s t →
      (φ x : BraidGroup _) = A (e s) (e t)) :
    r (frameBraid (besideSites col col')) = φ (frameBraid col') := by
  refine forget_frameBraid_of_filter _ col' (fun p => if p < 2 * g then p else p + 2 * m)
    (filter_framePairs _ col' (Fin.natAdd m) _ (fun b => Fin.addCases_right b)
      (fun a b => Fin.natAdd_lt_natAdd_iff m) (fun a => Or.inr (by simp)) (by omega)
      (fun p hp => if_pos hp) (fun a d hd => ?_) (fun i => ?_) fun F hF => ?_) r hr e he φ hφ
  · simp only [Fin.val_natAdd]
    split_ifs <;> omega
  · split_ifs <;> omega
  · rw [flatMap_finRange_add, List.flatMap_eq_nil_iff.2 fun a _ => hF _ (Nat.zero_le _) a.isLt,
      List.nil_append]

/-- Forgetting the second family. -/
theorem forget_frameBraid_right (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n)
    (r : ↥(PureBraidGroup (2 * (g + (m + n) + g))) →* ↥(PureBraidGroup (2 * (g + (m + n) + g))))
    (hr : ∀ (a b : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
      r x = if a ∈ leafStrands g (m + n) m (m + n) ∨ b ∈ leafStrands g (m + n) m (m + n) then 1
        else x)
    (e : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + n) + g)))
    (he : ∀ p, (e p).val = if p.val < 2 * (g + m) then p.val else p.val + 2 * n)
    (φ : ↥(PureBraidGroup (2 * (g + m + g))) →* ↥(PureBraidGroup (2 * (g + (m + n) + g))))
    (hφ : ∀ (s t : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A s t →
      (φ x : BraidGroup _) = A (e s) (e t)) :
    r (frameBraid (besideSites col col')) = φ (frameBraid col) := by
  refine forget_frameBraid_of_filter _ col (fun p => if p < 2 * (g + m) then p else p + 2 * n)
    (filter_framePairs _ col (Fin.castAdd n) _ (fun a => Fin.addCases_left a)
      (fun a b => Iff.rfl) (fun a => Or.inl (by simp)) le_rfl
      (fun p hp => if_pos (by omega)) (fun a d hd => ?_) (fun i => ?_) fun F hF => ?_) r hr e he
    φ hφ
  · simp only [Fin.val_castAdd]
    split_ifs <;> omega
  · split_ifs <;> omega
  · rw [flatMap_finRange_add, List.flatMap_eq_nil_iff.2 fun b _ => hF _
      (Nat.le_add_right m b.val) (Fin.natAdd m b).isLt, List.append_nil]

/-- Two braids which agree after forgetting either of two blocks of leaves differ by crossed
clasps. -/
theorem mem_normalClosure_of_blocks
    (x y : ↥(PureBraidGroup (2 * (g + (m + n) + g))))
    (h : ∀ r : ↥(PureBraidGroup (2 * (g + (m + n) + g))) →*
        ↥(PureBraidGroup (2 * (g + (m + n) + g))),
      (∀ (a b : Fin _) (z : ↥(PureBraidGroup _)), (z : BraidGroup _) = A a b →
        r z = if a ∈ leafStrands g (m + n) 0 m ∨ b ∈ leafStrands g (m + n) 0 m then 1 else z) →
      r x = r y)
    (h' : ∀ r : ↥(PureBraidGroup (2 * (g + (m + n) + g))) →*
        ↥(PureBraidGroup (2 * (g + (m + n) + g))),
      (∀ (a b : Fin _) (z : ↥(PureBraidGroup _)), (z : BraidGroup _) = A a b →
        r z = if a ∈ leafStrands g (m + n) m (m + n) ∨ b ∈ leafStrands g (m + n) m (m + n) then 1
          else z) →
      r x = r y) :
    x⁻¹ * y ∈ Subgroup.normalClosure
      {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) | ∃ a ∈ leafStrands g (m + n) 0 m,
        ∃ b ∈ leafStrands g (m + n) m (m + n), (z : BraidGroup _) = A a b} := by
  obtain ⟨rU, hU⟩ := PureBraid.exists_forget (leafStrands g (m + n) 0 m)
  obtain ⟨rV, hV⟩ := PureBraid.exists_forget (leafStrands g (m + n) m (m + n))
  refine PureBraid.mem_normalClosure_of_forget _ _ (Finset.disjoint_left.2 fun a ha hb => ?_)
    rU rV hU hV (by rw [map_mul, map_inv, h rU hU, inv_mul_cancel])
    (by rw [map_mul, map_inv, h' rV hV, inv_mul_cancel])
  simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  omega

end FiniteTypeFoundations.CylinderLie

end
