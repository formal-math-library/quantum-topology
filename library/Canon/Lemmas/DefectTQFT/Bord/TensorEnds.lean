/-
The ends of a disjoint union of prebordisms.
-/
import Canon.DefectTQFT.Bord.Monoidal

/-!
# The ends of a disjoint union

* `DefectTQFT.mem_vertices_tensor`: the vertices of a disjoint union of objects.
* `DefectTQFT.Prebordism.HasEnds.tensor`: a disjoint union has embedded, disjoint ends.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M M' N N' : DefectObj D}

/-- A map of a disjoint union at a vertex of the first part. -/
theorem ite_two_mul (g h : ℕ → ℕ) (v : ℕ) :
    (if (2 * v) % 2 = 0 then 2 * g (2 * v / 2) else 2 * h (2 * v / 2) + 1) = 2 * g v := by
  rw [if_pos (by omega), show 2 * v / 2 = v by omega]

/-- A map of a disjoint union at a vertex of the second part. -/
theorem ite_two_mul_add_one (g h : ℕ → ℕ) (v : ℕ) : (if (2 * v + 1) % 2 = 0
    then 2 * g ((2 * v + 1) / 2) else 2 * h ((2 * v + 1) / 2) + 1) = 2 * h v + 1 := by
  rw [if_neg (by omega), show (2 * v + 1) / 2 = v by omega]

/-- A vertex of a disjoint union of objects comes from one of them. -/
theorem mem_vertices_tensor (X Y : DefectObj D) (u : ℕ) (hu : u ∈ (X.tensor Y).complex.vertices) :
    (∃ v ∈ X.complex.vertices, u = 2 * v) ∨ ∃ v ∈ Y.complex.vertices, u = 2 * v + 1 := by
  rcases (vertices_union (P := X.complex.map (2 * ·)) (Q := Y.complex.map (2 * · + 1))).subset hu
    with h | h
  · rw [vertices_map (injOn_two_mul _)] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact Or.inl ⟨v, hv, rfl⟩
  · rw [vertices_map (injOn_two_mul_add_one _)] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact Or.inr ⟨v, hv, rfl⟩

namespace Prebordism

/-- A disjoint union of prebordisms with embedded, disjoint ends has them. -/
theorem HasEnds.tensor {W : Prebordism M N} {V : Prebordism M' N'} (hW : W.HasEnds)
    (hV : V.HasEnds) : (W.tensor V).HasEnds := by
  have i2 := injOn_two_mul
  have i21 := injOn_two_mul_add_one
  have sA : Sub (W.complex.map (2 * ·)) (W.tensor V).complex := Sub.union_left _ _
  have sB : Sub (V.complex.map (2 * · + 1)) (W.tensor V).complex :=
    Sub.union_right_of_disjoint (disjoint_map_two _ _)
  have labels : ∀ {X : DefectObj D} {Y : DefectObj D} (g h : ℕ → ℕ),
      (∀ s ∈ X.complex.faces, W.complex.label (s.image g) = X.complex.label s) →
      (∀ s ∈ Y.complex.faces, V.complex.label (s.image h) = Y.complex.label s) →
      ∀ t ∈ (X.tensor Y).complex.faces, (W.tensor V).complex.label
        (t.image fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1) =
          (X.tensor Y).complex.label t := by
    intro X Y g h hg hh t ht
    rcases (faces_union (X.complex.map (2 * ·)) (Y.complex.map (2 * · + 1))).subset ht with h' | h'
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map h'
      have hgs : s.image g ∈ W.complex.faces := by rw [mem_faces, hg s hs]; exact hs
      rw [show (X.tensor Y).complex.label (s.image (2 * ·)) = _ from
          (Sub.union_left _ _).label_eq _ h', label_map_image (i2 _) (subset_vertexFinset hs),
        image_image, show (s.image ((fun v => if v % 2 = 0 then 2 * g (v / 2)
          else 2 * h (v / 2) + 1) ∘ fun x => 2 * x)) = (s.image g).image (2 * ·) by
          rw [image_image]; exact image_congr fun v _ => ite_two_mul g h v,
        sA.label_eq _ ((mem_faces_map (i2 _)).2 ⟨_, hgs, rfl⟩),
        label_map_image (i2 _) (subset_vertexFinset hgs)]
      exact hg s hs
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map h'
      have hgs : s.image h ∈ V.complex.faces := by rw [mem_faces, hh s hs]; exact hs
      rw [show (X.tensor Y).complex.label (s.image (2 * · + 1)) = _ from
          (Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _ h',
        label_map_image (i21 _) (subset_vertexFinset hs),
        image_image, show (s.image ((fun v => if v % 2 = 0 then 2 * g (v / 2)
          else 2 * h (v / 2) + 1) ∘ fun x => 2 * x + 1)) = (s.image h).image (2 * · + 1) by
          rw [image_image]; exact image_congr fun v _ => ite_two_mul_add_one g h v,
        sB.label_eq _ ((mem_faces_map (i21 _)).2 ⟨_, hgs, rfl⟩),
        label_map_image (i21 _) (subset_vertexFinset hgs)]
      exact hh s hs
  have inj : ∀ {X Y : DefectObj D} (g h : ℕ → ℕ), Set.InjOn g X.complex.vertices →
      Set.InjOn h Y.complex.vertices → Set.InjOn
        (fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1)
        (X.tensor Y).complex.vertices := by
    intro X Y g h hg hh u hu u' hu' he
    simp only at he
    rcases mem_vertices_tensor X Y u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
      rcases mem_vertices_tensor X Y u' hu' with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
      simp only [ite_two_mul, ite_two_mul_add_one] at he
    · have := hg hv hw (by omega); omega
    · omega
    · omega
    · have := hh hv hw (by omega); omega
  refine { injOn_in := inj _ _ hW.injOn_in hV.injOn_in,
           injOn_out := inj _ _ hW.injOn_out hV.injOn_out,
           label_in := labels _ _ hW.label_in hV.label_in,
           label_out := labels _ _ hW.label_out hV.label_out, disjoint_ends := ?_ }
  refine Set.disjoint_left.2 fun p ⟨a, ha, hap⟩ ⟨b, hb, hbp⟩ => ?_
  simp only [Prebordism.tensor, Prebordism.inMap_mk, Prebordism.outMap_mk] at hap hbp
  rcases mem_vertices_tensor M M' a ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases mem_vertices_tensor N N' b hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    simp only [ite_two_mul, ite_two_mul_add_one] at hap hbp
  · exact Set.disjoint_left.1 hW.disjoint_ends ⟨x, hx, rfl⟩ ⟨y, hy, by omega⟩
  · omega
  · omega
  · exact Set.disjoint_left.1 hV.disjoint_ends ⟨x, hx, rfl⟩ ⟨y, hy, by omega⟩

end Prebordism

end DefectTQFT

end
