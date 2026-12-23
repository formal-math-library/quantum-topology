/-
The cylinder on an object is a bordism.
-/
import Canon.Lemmas.DefectTQFT.Bord.ProductLinks
import Canon.Lemmas.DefectTQFT.Bord.Staircase
import Canon.Lemmas.DefectTQFT.Bord.Disjoint

/-!
# Local models in the cylinder

* `DefectTQFT.StratifiedComplex.IsProduct.restrict`: cutting a product at heights through vertices
  gives products.
* `DefectTQFT.Prebordism.cone_in_cylinder`, `cone_out_cylinder`, `isModelledAt_cylinder`: at the
  two ends the links in the cylinder are end cones, in the middle they are modelled on the data.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

namespace IsProduct

variable {M : StratifiedComplex L (c + 1)} {W : StratifiedComplex L c} {i o : ℕ → ℕ}
  {g : ℕ → (ℕ → ℝ) × ℝ} {a b a' b' : ℝ}

/-- The part of a product between two heights at which no simplex is cut is a product. -/
theorem restrict (h : IsProduct M W i o g a b) {i' o' : ℕ → ℕ}
    (ha : a ≤ a') (hb : b' ≤ b) (p : Finset ℕ → Prop) (hp)
    (hmem : ∀ s ∈ W.faces, p s ↔ ∀ q ∈ s, (g q).2 ∈ Set.Icc a' b')
    (hsplit : ∀ s ∈ W.faces, (∀ q ∈ s, (g q).2 ∈ Set.Icc a' b') ∨ (∀ q ∈ s, (g q).2 ≤ a') ∨
      ∀ q ∈ s, b' ≤ (g q).2)
    (hi : ∀ v ∈ M.vertices, i' v ∈ W.vertices ∧ g (i' v) = (Pi.single v 1, a'))
    (ho : ∀ v ∈ M.vertices, o' v ∈ W.vertices ∧ g (o' v) = (Pi.single v 1, b'))
    (hexi : ∀ q ∈ W.vertices, (g q).2 = a' → ∃ v ∈ M.vertices, i' v = q)
    (hexo : ∀ q ∈ W.vertices, (g q).2 = b' → ∃ v ∈ M.vertices, o' v = q)
    (hab : a' ≤ b') : IsProduct M (W.restrict p hp) i' o' g a' b' := by
  classical
  have hsub := sub_restrict W p hp
  have hV : (W.restrict p hp).vertexFinset ⊆ W.vertexFinset := fun q hq =>
    mem_vertexFinset.2 (hsub.mem_faces (mem_vertexFinset.1 hq))
  have heval : ∀ z : (W.restrict p hp).Space,
      evalAt W g (hsub.point z) = evalAt (W.restrict p hp) g z := fun z =>
    (evalAt_eq_sum W g (hsub.point z) hV (fun q hq => by
      by_contra hqV
      exact (mem_filter.1 hq).2 (z.2.2.1 q hqV))).trans
        (evalAt_eq_sum _ g z subset_rfl (filter_subset _ _)).symm
  have hvert : ∀ {r : ℝ} {e : ℕ → ℕ}, r ∈ Set.Icc a' b' →
      (∀ v ∈ M.vertices, e v ∈ W.vertices ∧ g (e v) = (Pi.single v 1, r)) →
      ∀ v ∈ M.vertices, e v ∈ (W.restrict p hp).vertices ∧ g (e v) = (Pi.single v 1, r) :=
    fun {r e} hr he v hv => ⟨mem_faces_restrict.2 ⟨(he v hv).1,
      (hmem _ (he v hv).1).2 fun q hq => by
      rw [mem_singleton.1 hq, (he v hv).2]
      exact hr⟩, (he v hv).2⟩
  refine
    { injective := fun z z' hz => hsub.injective_point
        (h.injective ((heval z).trans (hz.trans (heval z').symm)))
      range_eq := Set.Subset.antisymm (Set.range_subset_iff.2 fun z => ?_) fun y hy => ?_
      labelAt_eq := fun z y hy => by
        rw [← hsub.labelAt_point z, h.labelAt_eq (hsub.point z) y (by rw [heval]; exact hy)]
      frame_pos := fun s k hs hsT => by
        obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s k hs (hsub.isTop hsT)
        exact ⟨u, hu, hgu, by rwa [← hsub.orient_eq s hsT]⟩
      left_apply := hvert (Set.left_mem_Icc.2 hab) hi
      right_apply := hvert (Set.right_mem_Icc.2 hab) ho
      exists_left := fun q hq hqa => hexi q (hsub.mem_faces hq) hqa
      exists_right := fun q hq hqb => hexo q (hsub.mem_faces hq) hqb }
  · have hmemI := (hmem _ (hsub.mem_faces z.2.2.2.1)).1 (mem_faces_restrict.1 z.2.2.2.1).2
    refine ⟨(heval z ▸ h.range_eq.subset ⟨_, rfl⟩ :
      evalAt (W.restrict p hp) g z ∈ M.points ×ˢ Set.Icc a b).1, ?_⟩
    rw [evalAt_eq_sum _ g z (filter_subset _ _) subset_rfl, Prod.snd_sum]
    have h1 := sum_eq_one _ z (filter_subset _ _) subset_rfl
    constructor
    · calc a' = ∑ q ∈ (W.restrict p hp).support z.1, z.1 q * a' := by
            rw [← sum_mul, show ∑ q ∈ (W.restrict p hp).support z.1, z.1 q = 1 from h1, one_mul]
        _ ≤ _ := sum_le_sum fun q hq => by
            simpa using mul_le_mul_of_nonneg_left (hmemI q hq).1 (z.2.1 q)
    · calc _ ≤ ∑ q ∈ (W.restrict p hp).support z.1, z.1 q * b' := sum_le_sum fun q hq => by
            simpa using mul_le_mul_of_nonneg_left (hmemI q hq).2 (z.2.1 q)
        _ = b' := by
            rw [← sum_mul, show ∑ q ∈ (W.restrict p hp).support z.1, z.1 q = 1 from h1, one_mul]
  · obtain ⟨x, hx⟩ := h.range_eq.symm.subset
      (show y ∈ M.points ×ˢ Set.Icc a b from ⟨hy.1, ha.trans hy.2.1, hy.2.2.trans hb⟩)
    have hsupp : ∀ q ∈ W.support x.1, (g q).2 ∈ Set.Icc a' b' := by
      have hsnd : (∑ q ∈ W.support x.1, x.1 q * (g q).2) = y.2 := by
        rw [← hx, evalAt_eq_sum W g x (filter_subset _ _) subset_rfl, Prod.snd_sum]
        rfl
      have h1 : ∑ q ∈ W.support x.1, x.1 q = 1 := sum_eq_one _ x (filter_subset _ _) subset_rfl
      have hpos : ∀ q ∈ W.support x.1, 0 < x.1 q := fun q hq =>
        (x.2.1 q).lt_of_ne' ((ne_zero_iff_mem_support x q).2 hq)
      rcases hsplit _ x.2.2.2.1 with hI | hI | hI
      · exact hI
      · intro q hq
        refine ⟨not_lt.1 fun hlt => hy.2.1.not_gt ?_, (hI q hq).trans hab⟩
        calc y.2 = _ := hsnd.symm
          _ < ∑ q ∈ W.support x.1, x.1 q * a' :=
            sum_lt_sum (fun p hp => mul_le_mul_of_nonneg_left (hI p hp) (x.2.1 p))
              ⟨q, hq, mul_lt_mul_of_pos_left hlt (hpos q hq)⟩
          _ = a' := by rw [← sum_mul, h1, one_mul]
      · intro q hq
        refine ⟨hab.trans (hI q hq), not_lt.1 fun hlt => hy.2.2.not_gt ?_⟩
        calc b' = ∑ q ∈ W.support x.1, x.1 q * b' := by rw [← sum_mul, h1, one_mul]
          _ < ∑ q ∈ W.support x.1, x.1 q * (g q).2 :=
            sum_lt_sum (fun p hp => mul_le_mul_of_nonneg_left (hI p hp) (x.2.1 p))
              ⟨q, hq, mul_lt_mul_of_pos_left hlt (hpos q hq)⟩
          _ = y.2 := hsnd
    obtain ⟨z, rfl⟩ : ∃ z, hsub.point z = x :=
      ⟨⟨x.1, hsub.mem_points_of_support x
        (mem_faces_restrict.2 ⟨x.2.2.2.1, (hmem _ x.2.2.2.1).2 hsupp⟩) subset_rfl⟩, rfl⟩
    exact ⟨z, (heval z).symm.trans hx⟩

end IsProduct

end StratifiedComplex

namespace Prebordism

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- At an incoming end vertex the link in the cylinder is the incoming end cone. -/
theorem cone_in_cylinder (M : DefectObj D) {v : ℕ} (hv : v ∈ M.complex.vertices) :
    EquivalentRel (M.complex.link v).faces ((prism M.complex).link (3 * v), (3 * ·))
      (M.complex.endCone v (-1), (· + 1)) :=
  (isProduct_prism (M := M.complex) zero_lt_two).link_left zero_lt_two hv

/-- At an outgoing end vertex the link in the cylinder is the outgoing end cone. -/
theorem cone_out_cylinder (M : DefectObj D) {v : ℕ} (hv : v ∈ M.complex.vertices) :
    EquivalentRel (M.complex.link v).faces ((prism M.complex).link (3 * v + 2), (3 * · + 2))
      (M.complex.endCone v 1, (· + 1)) :=
  (isProduct_prism (M := M.complex) zero_lt_two).link_right zero_lt_two hv

/-- A vertex in the middle level of the cylinder is modelled on the defect data. -/
theorem isModelledAt_cylinder (M : DefectObj D) {v : ℕ} (hv : v ∈ M.complex.vertices) :
    IsModelledAt D.adjacency (prism M.complex) (3 * v + 1) := by
  classical
  have hP := isProduct_prism (M := M.complex) (a := 0) (b := 2) zero_lt_two
  have hlev : ∀ q, (prismPlace (0 : ℝ) 2 q).2 = ((q % 3 : ℕ) : ℝ) := fun q => by
    simp [prismPlace]
  have happ : ∀ k ≤ 2, ∀ u ∈ M.complex.vertices, 3 * u + k ∈ (prism M.complex).vertices ∧
      prismPlace (0 : ℝ) 2 (3 * u + k) = (Pi.single u 1, (k : ℝ)) := fun k hk u hu => by
    have h1 : (3 * u + k) / 3 = u := by omega
    refine ⟨mem_vertices_prism.2 (by rwa [h1]), Prod.ext ?_ ?_⟩
    · simp [prismPlace, h1]
    · rw [hlev, show (3 * u + k) % 3 = k by omega]
  have hex : ∀ k : ℕ, ∀ q ∈ (prism M.complex).vertices, (prismPlace (0 : ℝ) 2 q).2 = (k : ℝ) →
      ∃ u ∈ M.complex.vertices, 3 * u + k = q := fun k q hq hqk => by
    rw [hlev, Nat.cast_inj] at hqk
    exact ⟨q / 3, mem_vertices_prism.1 hq, by omega⟩
  have hsplit : ∀ s ∈ (prism M.complex).faces, (∀ q ∈ s, q % 3 ≤ 1) ∨ ∀ q ∈ s, 1 ≤ q % 3 :=
    fun s hs => by
    obtain ⟨t, ht, hst⟩ := exists_subset_layer hs
    interval_cases t
    · refine Or.inl fun q hq => ?_
      rcases mem_union.1 (hst hq) with h | h <;> obtain ⟨u, -, rfl⟩ := mem_image.1 h <;> omega
    · refine Or.inr fun q hq => ?_
      rcases mem_union.1 (hst hq) with h | h <;> obtain ⟨u, -, rfl⟩ := mem_image.1 h <;> omega
  have hlow : IsProduct M.complex ((prism M.complex).restrict (fun s => ∀ q ∈ s, q % 3 ≤ 1)
      fun _ _ _ h hts _ q hq => h q (hts hq)) (3 * · + 0) (3 * · + 1) (prismPlace 0 2) 0 1 := by
    refine hP.restrict le_rfl one_le_two _ _ (fun s _ => forall₂_congr fun q _ => ?_)
      (fun s hs => ?_) (fun u hu => by simpa using happ 0 zero_le_two u hu)
      (fun u hu => by simpa using happ 1 one_le_two u hu)
      (fun q hq h => hex 0 q hq (by simpa using h)) (fun q hq h => hex 1 q hq (by simpa using h))
      zero_le_one
    · rw [hlev, Set.mem_Icc]
      exact ⟨fun h => ⟨Nat.cast_nonneg _, by exact_mod_cast h⟩, fun h => by exact_mod_cast h.2⟩
    · rcases hsplit s hs with h | h
      · exact Or.inl fun q hq => by
          rw [hlev]; exact ⟨Nat.cast_nonneg _, by exact_mod_cast h q hq⟩
      · exact Or.inr (Or.inr fun q hq => by rw [hlev]; exact_mod_cast h q hq)
  have hhigh : IsProduct M.complex ((prism M.complex).restrict (fun s => ∀ q ∈ s, 1 ≤ q % 3)
      fun _ _ _ h hts _ q hq => h q (hts hq)) (3 * · + 1) (3 * · + 2) (prismPlace 0 2) 1 2 := by
    refine hP.restrict zero_le_one le_rfl _ _ (fun s _ => forall₂_congr fun q _ => ?_)
      (fun s hs => ?_) (fun u hu => by simpa using happ 1 one_le_two u hu)
      (fun u hu => by simpa using happ 2 le_rfl u hu)
      (fun q hq h => hex 1 q hq (by simpa using h)) (fun q hq h => hex 2 q hq (by simpa using h))
      one_le_two
    · rw [hlev, Set.mem_Icc]
      exact ⟨fun h => ⟨by exact_mod_cast h, by exact_mod_cast (show q % 3 ≤ 2 by omega)⟩,
        fun h => by exact_mod_cast h.1⟩
    · rcases hsplit s hs with h | h
      · exact Or.inr (Or.inl fun q hq => by rw [hlev]; exact_mod_cast h q hq)
      · exact Or.inl fun q hq => by
          rw [hlev]
          exact ⟨by exact_mod_cast h q hq, by exact_mod_cast (show q % 3 ≤ 2 by omega)⟩
  refine isModelledAt_of_link_cones hv (prism M.complex) (3 * v + 1) ?_ _ _
    ((sub_restrict (prism M.complex) (fun s => ∀ q ∈ s, 1 ≤ q % 3)
      fun _ _ _ h hts _ q hq => h q (hts hq)).link _)
    ((sub_restrict (prism M.complex) (fun s => ∀ q ∈ s, q % 3 ≤ 1)
      fun _ _ _ h hts _ q hq => h q (hts hq)).link _)
    (fun s hs => ?_) (3 * · + 1) (fun s hs hs' => ?_)
    (hhigh.link_left one_lt_two hv) (hlow.link_right zero_lt_one hv)
  · change prismLabel M.complex {3 * v + 1} = _
    rw [prismLabel, if_pos ⟨by simp, by simp⟩, image_singleton,
      show (3 * v + 1) / 3 = v by omega]
  · obtain ⟨hvs, hne, hins⟩ := mem_faces_link.1 hs
    rcases hsplit _ hins with h | h
    · exact Or.inr (mem_faces_link.2 ⟨hvs, hne, mem_faces_restrict.2 ⟨hins, h⟩⟩)
    · exact Or.inl (mem_faces_link.2 ⟨hvs, hne, mem_faces_restrict.2 ⟨hins, h⟩⟩)
  · obtain ⟨hvs, hne, hins⟩ := mem_faces_link.1 hs
    obtain ⟨hins, h1⟩ := mem_faces_restrict.1 hins
    obtain ⟨-, h2⟩ := mem_faces_restrict.1 (mem_faces_link.1 hs').2.2
    obtain ⟨hface, himg, -⟩ := exists_of_level hins (r := 1) fun q hq =>
      le_antisymm (h2 q hq) (h1 q hq)
    have himg : (s.image (· / 3)).image (3 * · + 1) = s := by
      rw [image_image]
      refine (image_congr fun q hq => ?_).trans image_id
      have := h1 q (mem_insert_of_mem hq)
      have := h2 q (mem_insert_of_mem hq)
      simp only [Function.comp_apply, id]
      omega
    refine ⟨s.image (· / 3), mem_faces_link.2 ⟨fun h => ?_, hne.image _, ?_⟩, himg⟩
    · exact hvs (himg ▸ mem_image_of_mem (3 * · + 1) h)
    · rwa [image_insert, show (3 * v + 1) / 3 = v by omega] at hface

end Prebordism

end DefectTQFT

end
