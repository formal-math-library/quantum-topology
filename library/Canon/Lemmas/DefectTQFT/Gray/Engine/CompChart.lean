/-
Charts of composites of bordisms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.UnionChart

/-!
# A composite is drawn as a union

The composite of two charted bordisms is charted in the union of their drawings and of a drawing
of the cylinder between them, when the three charts put the common end at the same places and the
drawings meet only there.

## Main results

* `DefectTQFT.Prebordism.exists_comp_chart`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT.Prebordism

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N P : DefectObj D} {ι : Type*}
  {lab : (ι → ℝ) → Option (Σ i, D.Label i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ}

/-- The composite of charted bordisms is charted in the union of the drawings. -/
theorem exists_comp_chart {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) {X₁ X₂ X₃ : Set (ι → ℝ)} (CW : SpaceChart W.complex X₁ lab vol)
    (CN : SpaceChart (prism N.complex) X₂ lab vol) (CV : SpaceChart V.complex X₃ lab vol)
    (hv₁ : IsVolume X₁ lab vol) (hv₂ : IsVolume X₂ lab vol) (hv₃ : IsVolume X₃ lab vol)
    (low : ∀ s ∈ N.complex.faces, ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      ∀ (x : W.complex.Space) (y : (prism N.complex).Space), x.1 = markPoint W.outMap s w →
        y.1 = markPoint (3 * ·) s w → (CW.toHomeomorph x).1 = (CN.toHomeomorph y).1)
    (high : ∀ s ∈ N.complex.faces, ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      ∀ (y : (prism N.complex).Space) (z : V.complex.Space), y.1 = markPoint (3 * · + 2) s w →
        z.1 = markPoint V.inMap s w → (CN.toHomeomorph y).1 = (CV.toHomeomorph z).1)
    (meet₁ : ∀ y, (CN.toHomeomorph y).1 ∈ X₁ → ∃ s ∈ N.complex.faces, ∃ w : ℕ → ℝ,
      (∀ v, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ y.1 = markPoint (3 * ·) s w)
    (meet₂ : ∀ y, (CN.toHomeomorph y).1 ∈ X₃ → ∃ s ∈ N.complex.faces, ∃ w : ℕ → ℝ,
      (∀ v, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ y.1 = markPoint (3 * · + 2) s w)
    (apart : Disjoint X₁ X₃) :
    ∃ C : SpaceChart (W.comp V).complex (X₁ ∪ X₂ ∪ X₃) lab vol,
      (∀ (m : ℕ → ℕ) (t : Finset ℕ) (w : ℕ → ℝ) (x : W.complex.Space)
        (x' : (W.comp V).complex.Space), x.1 = markPoint m t w →
        x'.1 = markPoint (fun v => 3 * m v) t w → t.image m ⊆ W.complex.vertexFinset →
        (C.toHomeomorph x').1 = (CW.toHomeomorph x).1) ∧
      ∀ (m : ℕ → ℕ) (t : Finset ℕ) (w : ℕ → ℝ) (z : V.complex.Space)
        (z' : (W.comp V).complex.Space), z.1 = markPoint m t w →
        z'.1 = markPoint (fun v => 3 * m v + 2) t w → t.image m ⊆ V.complex.vertexFinset →
        (C.toHomeomorph z').1 = (CV.toHomeomorph z).1 := by
  classical
  obtain ⟨C₁, hC₁⟩ := CW.exists_map hv₁ (injOn_three _)
  obtain ⟨C₂, hC₂⟩ := CN.exists_map hv₂ (injOn_collarMap hW hV)
  obtain ⟨C₃, hC₃⟩ := CV.exists_map hv₃ (injOn_three_add_two _)
  have hcyl := hasEnds_cylinder N
  -- the value of the renamed cylinder at the marked points of either end
  have endVal : ∀ (e : ℕ → ℕ) (e' : ℕ → ℕ), (∀ v, collarMap W V (e v) = e' v) →
      (∀ s ∈ N.complex.faces, s.image e ∈ (prism N.complex).faces ∧ Set.InjOn e s) →
      ∀ s ∈ N.complex.faces, ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      ∀ y : ((prism N.complex).map (collarMap W V)).Space, y.1 = markPoint e' s w →
        ∃ y₀ : (prism N.complex).Space, y₀.1 = markPoint e s w ∧
          (C₂.toHomeomorph y).1 = (CN.toHomeomorph y₀).1 := by
    intro e e' he hmem s hs w h0 h1 y hy
    refine ⟨⟨_, markPoint_mem_points (hmem s hs).1 (hmem s hs).2 h0 h1⟩, rfl,
      hC₂ e s w _ y rfl (hy.trans (markPoint_congr (fun v _ => (he v).symm) w)) ?_⟩
    exact subset_vertexFinset (hmem s hs).1
  have elow : ∀ v, collarMap W V (3 * v) = 3 * W.outMap v := fun v => by
    rw [collarMap_low W V (by omega), show 3 * v / 3 = v by omega]
  have ehigh : ∀ v, collarMap W V (3 * v + 2) = 3 * V.inMap v + 2 := fun v => by
    rw [collarMap_high W V (by omega), show (3 * v + 2) / 3 = v by omega]
  have mlow : ∀ s ∈ N.complex.faces,
      s.image (3 * ·) ∈ (prism N.complex).faces ∧ Set.InjOn (3 * ·) (s : Set ℕ) :=
    fun s hs => ⟨image_in_mem_faces hcyl hs, injOn_three _⟩
  have mhigh : ∀ s ∈ N.complex.faces,
      s.image (3 * · + 2) ∈ (prism N.complex).faces ∧ Set.InjOn (3 * · + 2) (s : Set ℕ) :=
    fun s hs => ⟨image_out_mem_faces hcyl hs, injOn_three_add_two _⟩
  obtain ⟨C₁₂, h₁, h₂⟩ := C₁.exists_union (meet_left hW hV) C₂
    (fun t ht w y z h0 h1 hy hz => by
      obtain ⟨z₀, hz₀, hz'⟩ := endVal _ _ elow mlow t ht w h0 h1 z hz
      let y₀ : W.complex.Space := ⟨_, markPoint_mem_points (image_out_mem_faces hW ht)
        (hW.injOn_out.mono (coe_subset_vertices ht)) h0 h1⟩
      rw [hz', hC₁ W.outMap t w y₀ y rfl hy (subset_vertexFinset (image_out_mem_faces hW ht))]
      exact low t ht w h0 h1 y₀ z₀ rfl hz₀)
    fun y z hyz => by
      obtain ⟨y₀, hy₀⟩ := pushPoint_surjective (injOn_collarMap hW hV) z
      have hz : z.1 = markPoint (collarMap W V) (prism N.complex).vertexFinset y₀.1 := by
        rw [← hy₀]; rfl
      have hmarkid : y₀.1 = markPoint id (prism N.complex).vertexFinset y₀.1 := funext fun v => by
        by_cases hv : v ∈ (prism N.complex).vertexFinset
        · exact (markPoint_apply (f := id) (Set.injOn_id _) hv _).symm
        · rw [y₀.2.2.1 v hv]
          exact (markPoint_eq_zero (f := id) (by rwa [Finset.image_id]) _).symm
      have hv : (C₂.toHomeomorph z).1 = (CN.toHomeomorph y₀).1 :=
        hC₂ id _ y₀.1 y₀ z hmarkid hz (by rw [Finset.image_id])
      obtain ⟨s, hs, w, h0, h1, hw⟩ := meet₁ y₀ (by
        rw [← hv, ← hyz]; exact (C₁.toHomeomorph y).2)
      let yW : W.complex.Space := ⟨_, markPoint_mem_points (image_out_mem_faces hW hs)
        (hW.injOn_out.mono (coe_subset_vertices hs)) h0 h1⟩
      have hinj : Set.InjOn (fun v => 3 * W.outMap v) s :=
        (injOn_three Set.univ).comp (hW.injOn_out.mono (coe_subset_vertices hs))
          (Set.mapsTo_univ _ _)
      refine ⟨s, hs, ?_, hinj, w, h0, h1, ?_⟩
      · rw [show s.image (fun v => 3 * W.outMap v) = (s.image (3 * ·)).image (collarMap W V) from by
          rw [Finset.image_image]; exact Finset.image_congr fun v _ => (elow v).symm]
        exact (mem_faces_map (injOn_collarMap hW hV)).2 ⟨_, (mlow s hs).1, rfl⟩
      · have hW' : markPoint (fun v => 3 * W.outMap v) s w ∈ (W.complex.map (3 * ·)).points :=
          markPoint_mem_points (by
            rw [show s.image (fun v => 3 * W.outMap v) = (s.image W.outMap).image (3 * ·) from
              Finset.image_image.symm]
            exact (mem_faces_map (injOn_three _)).2 ⟨_, image_out_mem_faces hW hs, rfl⟩) hinj h0 h1
        refine congrArg Subtype.val (C₁.toHomeomorph.injective (a₂ := ⟨_, hW'⟩) (Subtype.ext ?_))
        rw [hyz, hv, hC₁ W.outMap s w yW _ rfl rfl (subset_vertexFinset
            (image_out_mem_faces hW hs))]
        exact (low s hs w h0 h1 yW y₀ rfl hw).symm
  obtain ⟨C, g₁, g₃⟩ := C₁₂.exists_union (meet_right hW hV) C₃
    (fun t ht w y z h0 h1 hy hz => by
      let y' : ((prism N.complex).map (collarMap W V)).Space :=
        ⟨markPoint (fun v => 3 * V.inMap v + 2) t w, markPoint_mem_points (by
          refine (mem_faces_map (injOn_collarMap hW hV)).2 ⟨_, (mhigh t ht).1, ?_⟩
          rw [Finset.image_image]; exact Finset.image_congr fun v _ => ehigh v)
          ((injOn_three_add_two Set.univ).comp (hV.injOn_in.mono (coe_subset_vertices ht))
            (Set.mapsTo_univ _ _)) h0 h1⟩
      obtain ⟨y₀, hy₀, hy'⟩ := endVal _ _ ehigh mhigh t ht w h0 h1 y' rfl
      let z₀ : V.complex.Space := ⟨_, markPoint_mem_points (image_in_mem_faces hV ht)
        (hV.injOn_in.mono (coe_subset_vertices ht)) h0 h1⟩
      rw [h₂ y y' hy, hy',
        hC₃ V.inMap t w z₀ z rfl hz (subset_vertexFinset (image_in_mem_faces hV ht))]
      exact high t ht w h0 h1 y₀ z₀ hy₀ rfl)
    fun y z hyz => by
      have hz3 : (C₃.toHomeomorph z).1 ∈ X₃ := (C₃.toHomeomorph z).2
      rcases exists_point_of_cover (Sub.union_left _ _)
        (Sub.union_right (meet_left hW hV).label_eq (meet_left hW hV).orient_eq)
        (faces_union _ _).subset y with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
      · exact absurd ((h₁ _ y₁ rfl).symm.trans hyz ▸ hz3)
          (Set.disjoint_left.1 apart (C₁.toHomeomorph y₁).2)
      obtain ⟨y₀, hy₀⟩ := pushPoint_surjective (injOn_collarMap hW hV) y₂
      have hmarkid : y₀.1 = markPoint id (prism N.complex).vertexFinset y₀.1 := funext fun v => by
        by_cases hv : v ∈ (prism N.complex).vertexFinset
        · exact (markPoint_apply (f := id) (Set.injOn_id _) hv _).symm
        · rw [y₀.2.2.1 v hv]
          exact (markPoint_eq_zero (f := id) (by rwa [Finset.image_id]) _).symm
      have hv : (C₂.toHomeomorph y₂).1 = (CN.toHomeomorph y₀).1 :=
        hC₂ id _ y₀.1 y₀ y₂ hmarkid (by rw [← hy₀]; rfl) (by rw [Finset.image_id])
      obtain ⟨s, hs, w, h0, h1, hw⟩ := meet₂ y₀ (by
        rw [← hv, ← h₂ ((Sub.union_right (meet_left hW hV).label_eq
          (meet_left hW hV).orient_eq).point y₂) y₂ rfl, hyz]
        exact hz3)
      refine ⟨s, hs, ?_, (injOn_three_add_two Set.univ).comp
        (hV.injOn_in.mono (coe_subset_vertices hs)) (Set.mapsTo_univ _ _), w, h0, h1, ?_⟩
      · rw [show s.image (fun v => 3 * V.inMap v + 2) = (s.image V.inMap).image (3 * · + 2) from
          by rw [Finset.image_image]; rfl]
        exact (mem_faces_map (injOn_three_add_two _)).2 ⟨_, image_in_mem_faces hV hs, rfl⟩
      · show y₂.1 = _
        rw [← hy₀]
        show markPoint (collarMap W V) (prism N.complex).vertexFinset y₀.1 = _
        rw [hw, markPoint_markPoint fun v hv _ => subset_vertexFinset (mhigh s hs).1
          (Finset.mem_image_of_mem (3 * · + 2) hv)]
        exact markPoint_congr (fun v _ => ehigh v) w
  refine ⟨C, fun m t w x x' hx hx' ht => ?_, fun m t w z z' hz hz' ht => ?_⟩
  · let x₁ : (W.complex.map (3 * ·)).Space := pushPoint (injOn_three _) x
    have hx₁ : x₁.1 = markPoint (fun v => 3 * m v) t w := by
      show markPoint (3 * ·) W.complex.vertexFinset x.1 = _
      rw [hx, markPoint_markPoint fun v hv _ => ht (Finset.mem_image_of_mem m hv)]
      rfl
    exact ((g₁ x' ((Sub.union_left _ _).point x₁) (hx'.trans hx₁.symm)).trans
      (h₁ _ x₁ rfl)).trans (hC₁ m t w x x₁ hx hx₁ ht)
  · let z₁ : (V.complex.map (3 * · + 2)).Space := pushPoint (injOn_three_add_two _) z
    have hz₁ : z₁.1 = markPoint (fun v => 3 * m v + 2) t w := by
      show markPoint (3 * · + 2) V.complex.vertexFinset z.1 = _
      rw [hz, markPoint_markPoint fun v hv _ => ht (Finset.mem_image_of_mem m hv)]
      rfl
    exact (g₃ z' z₁ (hz'.trans hz₁.symm)).trans (hC₃ m t w z z₁ hz hz₁ ht)

end DefectTQFT.Prebordism

end
