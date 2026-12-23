/-
The two staircase products at the ends of a collared bordism.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.PrismCollar
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallVertices

/-!
# The two staircase products at the ends of a collared bordism

A collared bordism contains near each end the product of the end with an interval.  Reading the
front sides of walls there as products and elsewhere as the front side of the complex gives a set
that is the front side at every point of a wall with a wall vertex and the front side of the
circles on the ends.

## Main definitions and results

* `FieldTheoryResults.RTDefect.inPrism`, `FieldTheoryResults.RTDefect.outPrism`: the products.
* `FieldTheoryResults.RTDefect.endFront`: the front side.
* `FieldTheoryResults.RTDefect.mem_endFront_inPrism`, `FieldTheoryResults.RTDefect.mem_endFront_outPrism`,
  `FieldTheoryResults.RTDefect.eventually_mem_endFront_iff`: its values.
-/

open Set Topology Filter DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

section

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} (W : DefectBordism M N)

/-- The product at the incoming end is a subcomplex. -/
theorem sub_inPrism :
    Sub ((prism M.complex).map (9 * ·)) W.collaredBordism.complex := by
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  have h := ((subs_comp hM W.hasEnds).1.map (injOn_three _)).trans
    (subs_comp (hM.comp W.hasEnds) hN).1
  rw [map_map (injOn_three _) (injOn_three _)] at h
  have e : ((fun x => 3 * x) ∘ fun x => 3 * x) = fun x : ℕ => 9 * x :=
    funext fun x => by simp only [Function.comp_apply]; omega
  rwa [e] at h

/-- The product at the outgoing end is a subcomplex. -/
theorem sub_outPrism :
    Sub ((prism N.complex).map (3 * · + 2)) W.collaredBordism.complex :=
  (subs_comp ((hasEnds_cylinder M).comp W.hasEnds) (hasEnds_cylinder N)).2.2

theorem strictMono_nine : StrictMono fun x : ℕ => 9 * x := fun _ _ h => by simp only; omega

theorem strictMono_three_add_two : StrictMono fun x : ℕ => 3 * x + 2 :=
  fun _ _ h => by simp only; omega

/-- Near the incoming end there is only the product. -/
theorem star_inPrism {s : Finset ℕ} (hs : s ∈ W.collaredBordism.complex.faces) {v : ℕ}
    (hv : 9 * (3 * v + 0) ∈ s) : s ∈ ((prism M.complex).map (9 * ·)).faces := by
  classical
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  have hs' : s ∈ (((Prebordism.cylinder M).comp W.toPrebordism).comp
    (Prebordism.cylinder N)).complex.faces := hs
  rw [comp_complex, faces_union, faces_union] at hs'
  rcases hs' with (hs' | hs') | hs'
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs'
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.1 hv
    rw [comp_complex, faces_union, faces_union] at ht
    rcases ht with (ht | ht) | ht
    · obtain ⟨t', ht', rfl⟩ := exists_of_mem_faces_map ht
      rw [Finset.image_image, show ((fun x => 3 * x) ∘ fun x => 3 * x) = fun x : ℕ => 9 * x from
        funext fun x => by simp only [Function.comp_apply]; omega, mem_faces,
        label_map_image (P := prism M.complex) strictMono_nine.injective.injOn
          (subset_vertexFinset ht')]
      exact ht'
    · obtain ⟨b, -, hb⟩ := mem_vertices_collar hM W.hasEnds (mem_vertices_of_mem ht hp)
      simp only [Prebordism.cylinder, Prebordism.outMap_mk] at hb
      omega
    · have := mod_of_mem_map_three_add_two (mem_vertices_of_mem ht hp)
      omega
  · obtain ⟨b, -, hb⟩ := mem_vertices_collar (hM.comp W.hasEnds) hN (mem_vertices_of_mem hs' hv)
    simp only [Prebordism.comp, Prebordism.cylinder, Prebordism.inMap_mk,
      Prebordism.outMap_mk] at hb
    omega
  · have := mod_of_mem_map_three_add_two (mem_vertices_of_mem hs' hv)
    omega

/-- Near the outgoing end there is only the product. -/
theorem star_outPrism {s : Finset ℕ} (hs : s ∈ W.collaredBordism.complex.faces) {v : ℕ}
    (hv : 3 * (3 * v + 2) + 2 ∈ s) : s ∈ ((prism N.complex).map (3 * · + 2)).faces := by
  have hs' : s ∈ (((Prebordism.cylinder M).comp W.toPrebordism).comp
    (Prebordism.cylinder N)).complex.faces := hs
  rw [comp_complex, faces_union, faces_union] at hs'
  rcases hs' with (hs' | hs') | hs'
  · have := mod_of_mem_map_three (mem_vertices_of_mem hs' hv)
    omega
  · obtain ⟨b, -, hb⟩ := mem_vertices_collar ((hasEnds_cylinder M).comp W.hasEnds)
      (hasEnds_cylinder N) (mem_vertices_of_mem hs' hv)
    simp only [Prebordism.cylinder, Prebordism.inMap_mk] at hb
    omega
  · exact hs'

/-- A property that holds near a point of the half of a product at its end holds near it in the
complex. -/
theorem eventually_prismMap {E : StratifiedComplex D.Label 1} {P : StratifiedComplex D.Label 0}
    {r : ℕ → ℕ} (hr : StrictMono r) (hsub : Sub ((prism E).map r) P) {e : ℕ} (he : e = 0 ∨ e = 2)
    (hstar : ∀ s ∈ P.faces, ∀ v, r (3 * v + e) ∈ s → s ∈ ((prism E).map r).faces)
    {q₀ : E.Space × Icc (0 : ℝ) 2} (hlt : |(q₀.2 : ℝ) - e| < 1) {R : P.Space → Prop}
    (h : ∀ᶠ q in 𝓝 q₀, R (prismMap hr hsub q)) : ∀ᶠ w in 𝓝 (prismMap hr hsub q₀), R w := by
  obtain ⟨U, hUsub, hU, hq₀U⟩ := _root_.mem_nhds_iff.1 (inter_mem h
    ((isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs
      continuous_const).mem_nhds hlt))
  filter_upwards [(isOpen_image_prismMap hr hsub he (fun s hs v _ hv => hstar s hs v hv) hU
    fun q hq => (hUsub hq).2).mem_nhds (mem_image_of_mem _ hq₀U)] with w hw
  obtain ⟨q, hq, rfl⟩ := hw
  exact (hUsub hq).1

/-- The product at the incoming end. -/
def inPrism : M.complex.Space × Icc (0 : ℝ) 2 → W.collaredBordism.complex.Space :=
  prismMap strictMono_nine (sub_inPrism W)

/-- The product at the outgoing end. -/
def outPrism : N.complex.Space × Icc (0 : ℝ) 2 → W.collaredBordism.complex.Space :=
  prismMap strictMono_three_add_two (sub_outPrism W)

/-- The two products have no common point. -/
theorem inPrism_ne_outPrism (p : M.complex.Space × Icc (0 : ℝ) 2)
    (q : N.complex.Space × Icc (0 : ℝ) 2) : inPrism W p ≠ outPrism W q := fun h => by
  classical
  have hp := support_prismMap strictMono_nine (sub_inPrism W) p
  have hq := support_prismMap strictMono_three_add_two (sub_outPrism W) q
  change W.collaredBordism.complex.support (inPrism W p).1 = _ at hp
  change W.collaredBordism.complex.support (outPrism W q).1 = _ at hq
  rw [h, hq] at hp
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces ((prismSpace N.complex).symm q).2.2.2.1
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (hp.subset (Finset.mem_image_of_mem _ ha))
  omega

/-- A point of the product at depth zero is the point of the incoming end. -/
theorem inPrism_zero (z : M.complex.Space) :
    (inPrism W (z, ⟨0, by norm_num⟩)).1 =
      markPoint W.collaredBordism.inMap M.complex.vertexFinset z.1 := by
  classical
  have hz : evalAt (prism M.complex) (prismPlace 0 2) ((prismSpace M.complex).symm
      (z, ⟨0, by norm_num⟩)) = (z.1, (0 : ℝ)) := by
    have h := (prismSpace M.complex).apply_symm_apply (z, ⟨0, by norm_num⟩)
    exact Prod.ext (congrArg (fun p : M.complex.Space × Icc (0 : ℝ) 2 => p.1.1) h)
      (congrArg (fun p : M.complex.Space × Icc (0 : ℝ) 2 => (p.2 : ℝ)) h)
  have hh := isProduct_prism (M := M.complex) two_pos
  have hval : ((prismSpace M.complex).symm (z, ⟨0, by norm_num⟩)).1 =
      markPoint (3 * ·) M.complex.vertexFinset z.1 := funext fun p => by
    rw [IsProduct.apply_of_snd_eq hh.left_apply hh.exists_left hh.left_side _ (by rw [hz]) p, hz]
    rfl
  show markPoint (9 * ·) (prism M.complex).vertexFinset _ = _
  rw [hval, markPoint_markPoint fun v hv _ => mem_vertexFinset.2 (hh.left_apply v
    (mem_vertexFinset.1 hv)).1, inMap_collaredBordism]
  exact congrArg (markPoint · _ _) (funext fun v => by simp only [Function.comp_apply]; omega)

/-- A point of the product at depth two is the point of the outgoing end. -/
theorem outPrism_two (z : N.complex.Space) :
    (outPrism W (z, ⟨2, by norm_num⟩)).1 =
      markPoint W.collaredBordism.outMap N.complex.vertexFinset z.1 := by
  classical
  have hz : evalAt (prism N.complex) (prismPlace 0 2) ((prismSpace N.complex).symm
      (z, ⟨2, by norm_num⟩)) = (z.1, (2 : ℝ)) := by
    have h := (prismSpace N.complex).apply_symm_apply (z, ⟨2, by norm_num⟩)
    exact Prod.ext (congrArg (fun p : N.complex.Space × Icc (0 : ℝ) 2 => p.1.1) h)
      (congrArg (fun p : N.complex.Space × Icc (0 : ℝ) 2 => (p.2 : ℝ)) h)
  have hh := isProduct_prism (M := N.complex) two_pos
  have hval : ((prismSpace N.complex).symm (z, ⟨2, by norm_num⟩)).1 =
      markPoint (3 * · + 2) N.complex.vertexFinset z.1 := funext fun p => by
    rw [IsProduct.apply_of_snd_eq hh.right_apply hh.exists_right hh.right_side _ (by rw [hz]) p,
      hz]
    rfl
  show markPoint (3 * · + 2) (prism N.complex).vertexFinset _ = _
  rw [hval, markPoint_markPoint fun v hv _ => mem_vertexFinset.2 (hh.right_apply v
    (mem_vertexFinset.1 hv)).1, outMap_collaredBordism]
  exact congrArg (markPoint · _ _) (funext fun v => by simp only [Function.comp_apply]; omega)

end

variable {D : DefectData.{u} 3} {M N : DefectObj D} (W : DefectBordism M N)

/-- A point of a product over a wall vertex point: the front side there is that of the end. -/
theorem eventually_mem_frontSet_endPrism {E : DefectObj D} {P : StratifiedComplex D.Label 0}
    {r : ℕ → ℕ} (hr : StrictMono r) (hsub : Sub ((prism E.complex).map r) P) {e : ℕ}
    (he : e = 0 ∨ e = 2)
    (hstar : ∀ s ∈ P.faces, ∀ v, r (3 * v + e) ∈ s → s ∈ ((prism E.complex).map r).faces)
    (hlow : ∀ s x, E.complex.label s = some x → (2 : Fin 4) ≤ x.1)
    (hadj : ∀ y, ∃ la lb, D.adjacency 2 y 1 = Class.mk (twoPointSphere la lb))
    {q₀ : E.complex.Space × Icc (0 : ℝ) 2} (hlt : |(q₀.2 : ℝ) - e| < 1) {y : D.Label 2}
    (hx : P.labelAt (prismMap hr hsub q₀) = some ⟨2, y⟩)
    (hv : ∃ v, 0 < (prismMap hr hsub q₀).1 v ∧ IsWallVertex P v) :
    ∀ᶠ q in 𝓝 q₀, prismMap hr hsub q ∈ frontSet P ↔ q.1 ∈ frontSet E.complex :=
  have hy := (labelAt_prismMap hr hsub q₀).symm.trans hx
  eventually_mem_frontSet_prismMap hr hsub he (fun s hs v _ hv => hstar s hs v hv) hlt hy hv
    (exists_isWallVertex_surface hlow hadj hy)

/-- **The front side of the walls of a collared bordism**: products near the ends, elsewhere the
front side of the complex. -/
def endFront : Set W.collaredBordism.complex.Space :=
  inPrism W '' {q | (q.2 : ℝ) ≤ 1 / 2 ∧ q.1 ∈ frontSet M.complex} ∪
    outPrism W '' {q | 3 / 2 ≤ (q.2 : ℝ) ∧ q.1 ∈ frontSet N.complex} ∪
      frontSet W.collaredBordism.complex \
        (inPrism W '' {q | (q.2 : ℝ) ≤ 1 / 2} ∪ outPrism W '' {q | 3 / 2 ≤ (q.2 : ℝ)})

/-- Near the incoming end the front side is the product. -/
theorem mem_endFront_inPrism {q : M.complex.Space × Icc (0 : ℝ) 2} (hq : (q.2 : ℝ) ≤ 1 / 2) :
    inPrism W q ∈ endFront W ↔ q.1 ∈ frontSet M.complex := by
  have hinj := (isClosedEmbedding_prismMap strictMono_nine (sub_inPrism W)).injective
  refine ⟨?_, fun h => Or.inl (Or.inl ⟨q, ⟨hq, h⟩, rfl⟩)⟩
  rintro ((⟨p, hp, e⟩ | ⟨p, -, e⟩) | ⟨-, hno⟩)
  · exact hinj e ▸ hp.2
  · exact absurd e.symm (inPrism_ne_outPrism W q p)
  · exact absurd (Or.inl ⟨q, hq, rfl⟩) hno

/-- Near the outgoing end the front side is the product. -/
theorem mem_endFront_outPrism {q : N.complex.Space × Icc (0 : ℝ) 2} (hq : 3 / 2 ≤ (q.2 : ℝ)) :
    outPrism W q ∈ endFront W ↔ q.1 ∈ frontSet N.complex := by
  have hinj := (isClosedEmbedding_prismMap strictMono_three_add_two (sub_outPrism W)).injective
  refine ⟨?_, fun h => Or.inl (Or.inr ⟨q, ⟨hq, h⟩, rfl⟩)⟩
  rintro ((⟨p, -, e⟩ | ⟨p, hp, e⟩) | ⟨-, hno⟩)
  · exact absurd e (inPrism_ne_outPrism W p q)
  · exact hinj e ▸ hp.2
  · exact absurd (Or.inr ⟨q, hq, rfl⟩) hno

/-- A simplex of the end has the labels of the bordism. -/
theorem low_of_collared (hlow : ∀ s x, W.collaredBordism.complex.label s = some x →
    (2 : Fin 4) ≤ x.1) :
    (∀ s x, M.complex.label s = some x → (2 : Fin 4) ≤ x.1) ∧
      ∀ s x, N.complex.label s = some x → (2 : Fin 4) ≤ x.1 :=
  ⟨fun s x h => hlow _ x ((W.collaredBordism.label_in s (mem_faces.2 (by rw [h]; rfl))).trans h),
    fun s x h => hlow _ x ((W.collaredBordism.label_out s (mem_faces.2 (by rw [h]; rfl))).trans h)⟩

/-- **At a wall point with a wall vertex it is the front side of the complex.** -/
theorem eventually_mem_endFront_iff
    (hlow : ∀ s x, W.collaredBordism.complex.label s = some x → (2 : Fin 4) ≤ x.1)
    (hadj : ∀ y, ∃ la lb, D.adjacency 2 y 1 = Class.mk (twoPointSphere la lb))
    {x : W.collaredBordism.complex.Space} {y : D.Label 2}
    (hx : W.collaredBordism.complex.labelAt x = some ⟨2, y⟩)
    (hv : ∃ v, 0 < x.1 v ∧ IsWallVertex W.collaredBordism.complex v) :
    ∀ᶠ w in 𝓝 x, w ∈ endFront W ↔ w ∈ frontSet W.collaredBordism.complex := by
  have hi := isClosedEmbedding_prismMap strictMono_nine (sub_inPrism W)
  have ho := isClosedEmbedding_prismMap strictMono_three_add_two (sub_outPrism W)
  have hKi : IsClosed (inPrism W '' {q | (q.2 : ℝ) ≤ 1 / 2}) := hi.isClosedMap _
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hKo : IsClosed (outPrism W '' {q | 3 / 2 ≤ (q.2 : ℝ)}) := ho.isClosedMap _
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
  have hmid : ∀ w, w ∉ inPrism W '' {q | (q.2 : ℝ) ≤ 1 / 2} →
      w ∉ outPrism W '' {q | 3 / 2 ≤ (q.2 : ℝ)} →
        (w ∈ endFront W ↔ w ∈ frontSet W.collaredBordism.complex) := fun w h1 h2 => by
    refine ⟨?_, fun h => Or.inr ⟨h, fun h' => h'.elim h1 h2⟩⟩
    rintro ((⟨p, hp, e⟩ | ⟨p, hp, e⟩) | h)
    · exact absurd ⟨p, hp.1, e⟩ h1
    · exact absurd ⟨p, hp.1, e⟩ h2
    · exact h.1
  by_cases h1 : x ∈ inPrism W '' {q | (q.2 : ℝ) ≤ 1 / 2}
  · obtain ⟨q₀, hq₀, rfl⟩ := h1
    have hq₀' : (q₀.2 : ℝ) ≤ 1 / 2 := hq₀
    have hlt : |(q₀.2 : ℝ) - (0 : ℕ)| < 1 := by
      rw [Nat.cast_zero, sub_zero, abs_of_nonneg q₀.2.2.1]; linarith
    refine eventually_prismMap (P := W.collaredBordism.complex) strictMono_nine (sub_inPrism W)
      (Or.inl rfl) (fun _ hs _ hv => star_inPrism W hs hv) hlt
      (R := fun w => w ∈ endFront W ↔ w ∈ frontSet W.collaredBordism.complex) ?_
    filter_upwards [eventually_mem_frontSet_endPrism (P := W.collaredBordism.complex)
      strictMono_nine (sub_inPrism W) (Or.inl rfl) (fun _ hs _ hv => star_inPrism W hs hv)
      (low_of_collared W hlow).1 hadj hlt hx hv] with q hq
    by_cases hh : (q.2 : ℝ) ≤ 1 / 2
    · exact (mem_endFront_inPrism W hh).trans hq.symm
    · exact hmid _ (fun ⟨p, hp, e⟩ => hh ((hi.injective e) ▸ hp))
        fun ⟨p, _, e⟩ => inPrism_ne_outPrism W q p e.symm
  by_cases h2 : x ∈ outPrism W '' {q | 3 / 2 ≤ (q.2 : ℝ)}
  · obtain ⟨q₀, hq₀, rfl⟩ := h2
    have hq₀' : 3 / 2 ≤ (q₀.2 : ℝ) := hq₀
    have hlt : |(q₀.2 : ℝ) - (2 : ℕ)| < 1 := by
      rw [abs_lt, Nat.cast_ofNat]; constructor <;> linarith [q₀.2.2.2]
    refine eventually_prismMap (P := W.collaredBordism.complex) strictMono_three_add_two
      (sub_outPrism W) (Or.inr rfl) (fun _ hs _ hv => star_outPrism W hs hv) hlt
      (R := fun w => w ∈ endFront W ↔ w ∈ frontSet W.collaredBordism.complex) ?_
    filter_upwards [eventually_mem_frontSet_endPrism (P := W.collaredBordism.complex)
      strictMono_three_add_two (sub_outPrism W) (Or.inr rfl)
      (fun _ hs _ hv => star_outPrism W hs hv) (low_of_collared W hlow).2 hadj hlt hx hv]
      with q hq
    by_cases hh : 3 / 2 ≤ (q.2 : ℝ)
    · exact (mem_endFront_outPrism W hh).trans hq.symm
    · exact hmid _ (fun ⟨p, _, e⟩ => inPrism_ne_outPrism W p q e)
        fun ⟨p, hp, e⟩ => hh ((ho.injective e) ▸ hp)
  filter_upwards [hKi.isOpen_compl.mem_nhds h1, hKo.isOpen_compl.mem_nhds h2] with w hw1 hw2
  exact hmid w hw1 hw2

end FieldTheoryResults.RTDefect
