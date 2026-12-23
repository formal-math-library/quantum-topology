/-
The page of coupons side by side between passing strands.
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing

/-!
# Coupons side by side

The segments of a page with all coupons in one band of consecutive slots, strands passing before
and after it: the places of the inputs and the rows of the layer.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.bandSegments`: the segments.

## Main results

* `FieldTheoryResults.SurgeryHQFT.firstSlot_bandSegments`: where the coupons are.
* `FieldTheoryResults.SurgeryHQFT.layerTop_bandSegments`, `layerBottom_bandSegments`: the rows of the layer.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} (P : Filling S φ)

/-- Coupons after passing strands start so many slots later. -/
theorem firstSlot_inr_append {α : Type*} (L : List (Fin P.graph.coupons ⊕ α))
    (c : Fin P.graph.coupons) :
    ∀ A : List α, P.firstSlot (A.map Sum.inr ++ L) c = A.length + P.firstSlot L c
  | [] => by simp
  | a :: A => by
    simp only [List.map_cons, List.cons_append, Filling.firstSlot, List.length_cons]
    rw [firstSlot_inr_append L c A]
    omega

/-- What follows a coupon does not move it, and coupons in a row are placed the same way. -/
theorem firstSlot_inl_append {α : Type*} (B : List (Fin P.graph.coupons ⊕ α))
    {c : Fin P.graph.coupons} :
    ∀ l : List (Fin P.graph.coupons), c ∈ l →
      P.firstSlot (l.map Sum.inl ++ B) c = P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c
  | [], h => by simp at h
  | b :: l, h => by
    simp only [List.map_cons, List.cons_append, Filling.firstSlot]
    split_ifs with hb
    · rfl
    · rw [firstSlot_inl_append B l ((List.mem_cons.1 h).resolve_left fun e => hb e.symm)]

/-- A coupon of a row ends within the row. -/
theorem firstSlot_add_size_le {c : Fin P.graph.coupons} :
    ∀ l : List (Fin P.graph.coupons), c ∈ l →
      P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c + P.graph.size c ≤
        (l.map P.graph.size).sum
  | [], h => by simp at h
  | b :: l, h => by
    simp only [List.map_cons, Filling.firstSlot, List.sum_cons]
    split_ifs with hb
    · subst hb
      omega
    · have := firstSlot_add_size_le l ((List.mem_cons.1 h).resolve_left fun e => hb e.symm)
      omega

/-- A place in a row is in a coupon of the row. -/
theorem exists_firstSlot_add_eq : ∀ (l : List (Fin P.graph.coupons)), l.Nodup → ∀ i : ℕ,
    i < (l.map P.graph.size).sum → ∃ c ∈ l, ∃ j < P.graph.size c,
      P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c + j = i
  | [], _, i, h => by simp at h
  | b :: l, hl, i, h => by
    rw [List.map_cons, List.sum_cons] at h
    rcases lt_or_ge i (P.graph.size b) with hi | hi
    · exact ⟨b, List.mem_cons_self .., i, hi, by simp [Filling.firstSlot]⟩
    · obtain ⟨c, hc, j, hj, e⟩ := exists_firstSlot_add_eq l (List.nodup_cons.1 hl).2
        (i - P.graph.size b) (by omega)
      refine ⟨c, List.mem_cons_of_mem _ hc, j, hj, ?_⟩
      have hbc : b ≠ c := fun e => (List.nodup_cons.1 hl).1 (e ▸ hc)
      simp only [List.map_cons, Filling.firstSlot, if_neg hbc]
      omega

/-- The places of all coupons. -/
theorem ports_eq_sum : P.ports = ((List.finRange P.graph.coupons).map P.graph.size).sum := by
  rw [Filling.ports, ← List.ofFn_eq_map, List.sum_ofFn]

/-- The coupons end within the band. -/
theorem portStart_add_size_le (c : Fin P.graph.coupons) :
    P.portStart c + P.graph.size c ≤ P.ports := by
  rw [ports_eq_sum]
  exact firstSlot_add_size_le P _ (List.mem_finRange c)

/-- Every place of the band is a port. -/
theorem exists_port {i : ℕ} (hi : i < P.ports) :
    ∃ a : P.graph.Arc, P.portStart a.1 + a.2 = i := by
  rw [ports_eq_sum] at hi
  obtain ⟨c, -, j, hj, e⟩ := exists_firstSlot_add_eq P _ (List.nodup_finRange _) i hi
  exact ⟨⟨c, j, hj⟩, e⟩

/-- The row below a layer is built from the outputs as the row above from the inputs. -/
theorem layerBottom_eq_layerTop {ι : Type} {m : ℕ} (out : Fin m → List (G × ι)) (s : Fin m → G) :
    ∀ segs, layerBottom out s segs = layerTop out s segs
  | [] => rfl
  | .inl c :: r => by simp only [layerBottom, layerTop, layerBottom_eq_layerTop out s r]
  | .inr a :: r => by simp only [layerBottom, layerTop, layerBottom_eq_layerTop out s r]

/-- The layer of a concatenation. -/
theorem layerTop_append {ι : Type} {m : ℕ} (inp : Fin m → List (G × ι)) (s : Fin m → G) :
    ∀ A B, layerTop inp s (A ++ B) = layerTop inp s A ++ layerTop inp s B
  | [], _ => rfl
  | .inl c :: A, B => by simp [layerTop, layerTop_append inp s A B]
  | .inr a :: A, B => by simp [layerTop, layerTop_append inp s A B]

/-- The layer of passing strands. -/
theorem layerTop_map_inr {ι : Type} {m : ℕ} (inp : Fin m → List (G × ι)) (s : Fin m → G) :
    ∀ A : List (G × ι), layerTop inp s (A.map Sum.inr) = A
  | [] => rfl
  | a :: A => by simp [layerTop, layerTop_map_inr inp s A]

variable {ι : Type} (inp : Fin P.graph.coupons → List (G × ι))
  (hlen : ∀ c, (inp c).length = P.graph.size c) (shift : Fin P.graph.coupons → G)

include hlen in
/-- The layer of a row of coupons, entry by entry. -/
theorem layerTop_row_map_some : ∀ (l : List (Fin P.graph.coupons)), l.Nodup →
    ∀ (s : ℕ) (F : ℕ → Option (G × ι)),
    (∀ c ∈ l, ∀ j, (hj : j < (inp c).length) →
      F (s + P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c + j) =
        some (moveLabel (shift c) (inp c)[j])) →
    (layerTop inp shift (l.map Sum.inl)).map some =
      (List.range' s (l.map P.graph.size).sum).map F
  | [], _, s, F, _ => by simp [layerTop]
  | b :: l, hl, s, F, h => by
    rw [List.map_cons (f := Sum.inl), layerTop, List.map_cons (f := P.graph.size), List.sum_cons,
      ← List.range'_append_1, List.map_append, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_range'_1]
      have hj : j < (inp b).length := by simpa using h₁
      have e := h b (List.mem_cons_self ..) j hj
      rw [show P.firstSlot ((b :: l).map (Sum.inl (β := PUnit.{1}))) b = 0 by
        simp [Filling.firstSlot], add_zero] at e
      exact e.symm
    · refine layerTop_row_map_some l (List.nodup_cons.1 hl).2 _ F fun c hc j hj => ?_
      have hbc : b ≠ c := fun e => (List.nodup_cons.1 hl).1 (e ▸ hc)
      have e := h c (List.mem_cons_of_mem _ hc) j hj
      simp only [List.map_cons, Filling.firstSlot, if_neg hbc] at e
      rw [← e]
      congr 1
      omega

/-- All coupons in their order from the slot `a`, the strands of `R` passing before and after. -/
def bandSegments {n : ℕ} (a : ℕ) (R : Fin n → G × ι) : List (Fin P.graph.coupons ⊕ (G × ι)) :=
  ((List.ofFn R).take a).map Sum.inr ++
    ((List.finRange P.graph.coupons).map Sum.inl ++
      ((List.ofFn R).drop (a + P.ports)).map Sum.inr)

/-- The coupons of the band are all coupons. -/
theorem filterMap_bandSegments {n : ℕ} (a : ℕ) (R : Fin n → G × ι) :
    (bandSegments P a R).filterMap Sum.getLeft? = List.finRange P.graph.coupons := by
  have h : ∀ A : List (G × ι),
      (A.map (Sum.inr (α := Fin P.graph.coupons))).filterMap Sum.getLeft? = [] := fun A => by
    simp [List.filterMap_map, Function.comp_def]
  rw [bandSegments, List.filterMap_append, List.filterMap_append, h, h]
  simp [List.filterMap_map, Function.comp_def]

/-- The coupons of the band stand in their places. -/
theorem firstSlot_bandSegments {n a : ℕ} (ha : a ≤ n) (R : Fin n → G × ι)
    (c : Fin P.graph.coupons) : P.firstSlot (bandSegments P a R) c = a + P.portStart c := by
  rw [bandSegments, firstSlot_inr_append, firstSlot_inl_append P _ _ (List.mem_finRange c)]
  simp [Filling.portStart, ha]

include hlen in
/-- **The row of a band**: the given row, if at the ports it has the moved labels. -/
theorem layerTop_bandSegments {n a : ℕ} (ha : a + P.ports ≤ n) (R : Fin n → G × ι)
    (h : ∀ c j, (hj : j < (inp c).length) → ∀ i : Fin n, (i : ℕ) = a + P.portStart c + j →
      R i = moveLabel (shift c) (inp c)[j]) :
    layerTop inp shift (bandSegments P a R) = List.ofFn R := by
  have hmid : layerTop inp shift ((List.finRange P.graph.coupons).map Sum.inl) =
      ((List.ofFn R).drop a).take P.ports := by
    refine (List.map_injective_iff.2 (Option.some_injective _)) ?_
    rw [layerTop_row_map_some P inp hlen shift _ (List.nodup_finRange _) a
      (fun i => (List.ofFn R)[i]?) fun c _ j hj => ?_, ← ports_eq_sum]
    · refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
      have hi : a + i < (List.ofFn R).length := by
        simp at h₁
        simp
        omega
      simp only [List.getElem_map, List.getElem_range'_1, List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem hi]
    · have hb := portStart_add_size_le P c
      have hlt : a + P.portStart c + j < n := by
        have := hlen c
        omega
      show (List.ofFn R)[a + P.portStart c + j]? = _
      rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_ofFn]
      exact congrArg some (h c j hj _ rfl)
  rw [bandSegments, layerTop_append, layerTop_append, layerTop_map_inr, layerTop_map_inr, hmid,
    ← List.drop_drop, List.take_append_drop, List.take_append_drop]

include hlen in
/-- The row below a band. -/
theorem layerBottom_bandSegments {n a : ℕ} (ha : a + P.ports ≤ n) (R R' : Fin n → G × ι)
    (hout : ∀ i : Fin n, (i : ℕ) < a ∨ a + P.ports ≤ i → R i = R' i)
    (h : ∀ c j, (hj : j < (inp c).length) → ∀ i : Fin n, (i : ℕ) = a + P.portStart c + j →
      R' i = moveLabel (shift c) (inp c)[j]) :
    layerBottom inp shift (bandSegments P a R) = List.ofFn R' := by
  rw [layerBottom_eq_layerTop, show bandSegments P a R = bandSegments P a R' from ?_,
    layerTop_bandSegments P inp hlen shift ha R' h]
  rw [bandSegments, bandSegments]
  congr 2
  · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_take, List.getElem_ofFn]
    refine hout _ (Or.inl ?_)
    simp at h₁
    exact h₁.1
  · congr 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact hout _ (Or.inr (by simp))

end FieldTheoryResults.SurgeryHQFT

end
