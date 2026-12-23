/-
Charts of renamed complexes and of complexes meeting along marked simplices.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Glue
import Canon.Lemmas.DefectTQFT.Bord.Gluing

/-!
# Charts of renamings and of unions

Renaming the vertices carries charts along, and charts of two complexes meeting along marked
simplices that send the marked points to the same places and meet only there glue to a chart of
the union.

## Main results

* `DefectTQFT.StratifiedComplex.SpaceChart.exists_map`.
* `DefectTQFT.StratifiedComplex.SpaceChart.exists_union`.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*}
  {lab : (ι → ℝ) → Option (Σ i, L i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ}

/-- The point with the weights `w` on a marked simplex has its support in the image. -/
theorem markPoint_ne_zero {f : ℕ → ℕ} {t : Finset ℕ} {w : ℕ → ℝ} {p : ℕ}
    (h : markPoint f t w p ≠ 0) : p ∈ t.image f := by
  by_contra hp
  exact h (Finset.sum_eq_zero fun v hv =>
    absurd (Finset.mem_image.2 ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩) hp)

namespace SpaceChart

variable {P Q : StratifiedComplex L c} {X Y : Set (ι → ℝ)}

/-- A chart of a complex gives one of its renaming, with the same values at marked points. -/
theorem exists_map (C : SpaceChart P X lab vol) (hvol : IsVolume X lab vol) {f : ℕ → ℕ}
    (hf : Set.InjOn f P.vertices) :
    ∃ C' : SpaceChart (P.map f) X lab vol, ∀ (m : ℕ → ℕ) (t : Finset ℕ) (w : ℕ → ℝ) (x : P.Space)
      (x' : (P.map f).Space), x.1 = markPoint m t w → x'.1 = markPoint (f ∘ m) t w →
      t.image m ⊆ P.vertexFinset → (C'.toHomeomorph x').1 = (C.toHomeomorph x).1 := by
  obtain ⟨e, he⟩ := exists_iso_map P hf
  obtain ⟨C', hC'⟩ := C.exists_comp_iso e.symm hvol
  refine ⟨C', fun m t w x x' hx hx' ht => ?_⟩
  rw [hC' x']
  have hxe : e.toHomeomorph x = x' := Subtype.ext (by
    rw [he, hx, hx', markPoint_markPoint fun v hv _ => ht (Finset.mem_image_of_mem m hv)])
  rw [← hxe]
  exact congrArg (fun z => (C.toHomeomorph z).1) (e.toHomeomorph.symm_apply_apply x)

/-- Charts of complexes meeting along marked simplices glue when they agree at the marked points
and meet nowhere else. -/
theorem exists_union {B : Set (Finset ℕ)} {f : ℕ → ℕ} (hm : MeetAlong P Q B f)
    (C₁ : SpaceChart P X lab vol) (C₂ : SpaceChart Q Y lab vol)
    (agree : ∀ t ∈ B, ∀ (w : ℕ → ℝ) (y : P.Space) (z : Q.Space), (∀ v, 0 ≤ w v) →
      ∑ v ∈ t, w v = 1 → y.1 = markPoint f t w → z.1 = markPoint f t w →
      (C₁.toHomeomorph y).1 = (C₂.toHomeomorph z).1)
    (meet : ∀ y z, (C₁.toHomeomorph y).1 = (C₂.toHomeomorph z).1 →
      ∃ t ∈ B, t.image f ∈ Q.faces ∧ Set.InjOn f t ∧ ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧
        ∑ v ∈ t, w v = 1 ∧ y.1 = markPoint f t w) :
    ∃ C : SpaceChart (P.union Q) (X ∪ Y) lab vol,
      (∀ (x : (P.union Q).Space) (y : P.Space), x.1 = y.1 →
        (C.toHomeomorph x).1 = (C₁.toHomeomorph y).1) ∧
      ∀ (x : (P.union Q).Space) (z : Q.Space), x.1 = z.1 →
        (C.toHomeomorph x).1 = (C₂.toHomeomorph z).1 := by
  have hagree : ∀ (y : P.Space) (z : Q.Space), y.1 = z.1 →
      (C₁.toHomeomorph y).1 = (C₂.toHomeomorph z).1 := by
    intro y z hyz
    have hsupp : P.support y.1 = Q.support z.1 := by
      ext v
      rw [← ne_zero_iff_mem_support, ← ne_zero_iff_mem_support, hyz]
    obtain ⟨t, ht, hts, hinj⟩ := hm.exists_image _ y.2.2.2.1 (hsupp ▸ z.2.2.2.1)
    obtain ⟨hw, hw1⟩ := eq_markPoint_of_support y (hts.symm ▸ y.2.2.2.1) hts.ge hinj
    exact agree t ht _ y z (fun v => y.2.1 _) hw1 hw (hyz ▸ hw)
  obtain ⟨C, h1, h2⟩ := C₁.exists_glue (Sub.union_left P Q)
    (Sub.union_right hm.label_eq hm.orient_eq) (faces_union P Q).subset C₂ hagree fun y z h => by
      obtain ⟨t, ht, htQ, hinj, w, hw, hw1, hy⟩ := meet y z h
      let z' : Q.Space := ⟨y.1, hy ▸ markPoint_mem_points htQ hinj hw hw1⟩
      rw [← C₂.toHomeomorph.injective (a₁ := z') (Subtype.ext ((hagree y z' rfl).symm.trans h))]
  refine ⟨C, fun x y hxy => ?_, fun x z hxz => ?_⟩
  · rw [← h1 y, show x = (Sub.union_left P Q).point y from Subtype.ext hxy]
  · rw [← h2 z, show x = (Sub.union_right hm.label_eq hm.orient_eq).point z from Subtype.ext hxz]

end SpaceChart

end DefectTQFT.StratifiedComplex

end
