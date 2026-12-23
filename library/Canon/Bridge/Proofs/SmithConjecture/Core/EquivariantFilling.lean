/-
The surfaces of patterns under simplicial permutations.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.PatternMap
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Fold

/-!
# Surfaces of images

The disc filling a curve does not depend on the choice of its diagonal, as when both diagonals are
allowed the four places lie in one plane. So a simplicial permutation that carries one pattern to
another, points keeping their numbers, carries the surface of the one to that of the other.

## Main results

* `SmithConjecture.Engine.iUnion_convexHull_eq`: all fillings of a curve fill the same set.
* `SmithConjecture.Engine.IsPatternMap.image_discSpace`: surfaces go to surfaces.
-/

open Set

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {σ : Equiv.Perm V} {s : Finset V} {C : Finset (Finset V × ℤ)}

/-- Combinations of places on a tetrahedron are weights on it. -/
theorem isWeight_sum_place {t : Finset (Finset V × ℤ)} {w : Finset V × ℤ → ℝ}
    (hw : PLDisc.IsWeight t w) (ht : ∀ y ∈ t, y.1.card = 2 ∧ y.1 ⊆ s) :
    PLDisc.IsWeight s (∑ y ∈ t, w y • place y) := by
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hw.nonneg y) (place_nonneg y v)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun y hy => by
      rw [place_of_notMem fun h => hv ((ht y hy).2 h), mul_zero]
  · have h := sum_mul_sum_place (s := s) (fun _ => (1 : ℝ)) t w
    simp only [one_mul] at h
    rw [h, ← hw.sum_eq]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.sum_subset (ht y hy).2 fun v _ hv => place_of_notMem hv,
      (isWeight_place (ht y hy).1).sum_eq, mul_one]

/-- **All fillings of a curve fill the same set.** -/
theorem iUnion_convexHull_eq {T T' : Finset (Finset (Finset V × ℤ))} (hT : IsTriangulation s C T)
    (hT' : IsTriangulation s C T') (hC : ∀ y ∈ C, y.1.card = 2 ∧ y.1 ⊆ s) (hne : C.Nonempty)
    (hsep : ∀ y ∈ C, ∃ a ∈ curvePart s C, a ∈ y.1) (hv : ∃ v ∈ s, v ∉ curvePart s C) :
    ⋃ t ∈ T, convexHull ℝ (place '' (t : Set (Finset V × ℤ))) =
      ⋃ t ∈ T', convexHull ℝ (place '' (t : Set (Finset V × ℤ))) := by
  classical
  suffices key : ∀ {T T' : Finset (Finset (Finset V × ℤ))}, IsTriangulation s C T →
      IsTriangulation s C T' →
      ⋃ t ∈ T, convexHull ℝ (place '' (t : Set (Finset V × ℤ))) ⊆
        ⋃ t ∈ T', convexHull ℝ (place '' (t : Set (Finset V × ℤ))) from
    Subset.antisymm (key hT hT') (key hT' hT)
  intro T T' hT hT' z hz
  obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
  choose! g hg using fun u (hu : u ∈ T) => hT.exists_signed_form hC hsep hu
  choose! g' hg' using fun u (hu : u ∈ T') => hT'.exists_signed_form hC hsep hu
  have hw' : PLDisc.IsWeight s (∑ y ∈ t, w y • place y) :=
    isWeight_sum_place hw fun y hy => hC y ((hT.basic.1 t ht).1 hy)
  set z := ∑ y ∈ t, w y • place y with hzdef
  have hle : ∀ u ∈ T', ∑ v ∈ s, g' u v * z v ≤ 0 := fun u hu => by
    rw [hzdef, sum_mul_sum_place]
    exact Finset.sum_nonpos fun y hy => mul_nonpos_of_nonneg_of_nonpos (hw.nonneg y)
      ((hg' u hu).2.2.1 y ((hT.basic.1 t ht).1 hy))
  by_cases h0 : ∃ u ∈ T', ∑ v ∈ s, g' u v * z v = 0
  · obtain ⟨u, hu, hmem⟩ := hT'.exists_mem_convexHull hC hg' hw' hle h0
    exact mem_iUnion₂.2 ⟨u, hu, hmem⟩
  exfalso
  simp only [not_exists, not_and] at h0
  obtain ⟨v₀, hv₀, hv₀'⟩ := hv
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨u₀, hu₀, -⟩ := hT'.basic.2.1 y₀ hy₀
  -- the first zero on the way to a vertex of the rest
  let A : Finset (Finset V × ℤ) → ℝ := fun u => ∑ v ∈ s, g' u v * z v
  let ε : Finset (Finset V × ℤ) → ℝ := fun u => -A u / (g' u v₀ - A u)
  obtain ⟨u₁, hu₁, hmin⟩ := Finset.exists_min_image T' ε ⟨u₀, hu₀⟩
  have hA : ∀ u ∈ T', A u < 0 ∧ 0 < g' u v₀ := fun u hu =>
    ⟨(hle u hu).lt_of_ne (h0 u hu), (hg' u hu).2.1 v₀ hv₀ hv₀'⟩
  have hε : ∀ u ∈ T', 0 < ε u ∧ ε u < 1 := fun u hu => by
    obtain ⟨h₁, h₂⟩ := hA u hu
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  set e := ε u₁ with he
  obtain ⟨he₀, he₁⟩ := hε u₁ hu₁
  let z' : V → ℝ := fun v => (1 - e) * z v + e * if v = v₀ then 1 else 0
  have hval : ∀ γ : V → ℝ,
      ∑ v ∈ s, γ v * z' v = (1 - e) * ∑ v ∈ s, γ v * z v + e * γ v₀ := fun γ => by
    simp only [z', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => by ring) ?_
    simp [mul_ite, hv₀, mul_comm]
  have hz' : PLDisc.IsWeight s z' := by
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) (hw'.nonneg v))
        (mul_nonneg he₀.le (by split_ifs <;> norm_num))
    · simp [z', hw'.eq_zero v hv, show v ≠ v₀ from fun h => hv (h ▸ hv₀)]
    · simpa [hw'.sum_eq] using hval fun _ => 1
  have hle' : ∀ u ∈ T', ∑ v ∈ s, g' u v * z' v ≤ 0 := fun u hu => by
    obtain ⟨h₁, h₂⟩ := hA u hu
    have := hmin u hu
    rw [le_div_iff₀ (by linarith)] at this
    rw [hval]
    nlinarith [this, show (∑ v ∈ s, g' u v * z v) = A u from rfl]
  have heq : ∑ v ∈ s, g' u₁ v * z' v = 0 := by
    obtain ⟨h₁, h₂⟩ := hA u₁ hu₁
    have : e * (g' u₁ v₀ - A u₁) = -A u₁ := div_mul_cancel₀ _ (by linarith)
    rw [hval]
    linear_combination this
  obtain ⟨u, hu, hmem⟩ := hT'.exists_mem_convexHull hC hg' hz' hle' ⟨u₁, hu₁, heq⟩
  obtain ⟨w'', hw'', hw''z⟩ := PLDisc.exists_weight_of_mem_convexHull hmem
  have h₁ : ∑ v ∈ s, g t v * z' v ≤ 0 := by
    rw [← hw''z, sum_mul_sum_place]
    exact Finset.sum_nonpos fun y hy => mul_nonpos_of_nonneg_of_nonpos (hw''.nonneg y)
      ((hg t ht).2.2.1 y ((hT'.basic.1 u hu).1 hy))
  have h₂ : ∑ v ∈ s, g t v * z v = 0 := by
    rw [hzdef, sum_mul_sum_place]
    exact Finset.sum_eq_zero fun y hy => by rw [(hg t ht).2.2.2 y hy, mul_zero]
  rw [hval, h₂] at h₁
  nlinarith [(hg t ht).2.1 v₀ hv₀ hv₀']

variable (σ) in
/-- The permutation of coordinates. -/
def permCoord : (V → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.funLeft ℝ ℝ σ.symm

/-- The place of an image point. -/
theorem place_mapPoint (hσ : StrictMonoOn σ (s : Set V)) {y : Finset V × ℤ} (hy : y.1 ⊆ s) :
    place (mapPoint σ y) = permCoord σ (place y) := by
  funext v
  obtain ⟨v, rfl⟩ := σ.surjective v
  simp only [permCoord, LinearMap.funLeft_apply, Equiv.symm_apply_apply]
  have hmem : σ v ∈ (mapPoint σ y).1 ↔ v ∈ y.1 := σ.injective.mem_finset_image
  unfold place
  by_cases hv : v ∈ y.1
  · rw [if_pos (hmem.2 hv), if_pos hv]
    refine congrArg (· / _) (if_congr ?_ rfl rfl)
    refine Finset.forall_mem_image.trans ?_
    exact forall₂_congr fun u hu => hσ.le_iff_le (hy hv) (hy hu)
  · rw [if_neg (hmem.not.2 hv), if_neg hv]

/-- The colour of an image vertex. -/
theorem vertexColour_image (hσ : StrictMonoOn σ (s : Set V)) {v : V} :
    vertexColour (s.image σ) (C.image (mapPoint σ)) (σ v) = vertexColour s C v := by
  unfold vertexColour
  by_cases hne : s.Nonempty
  · rw [dif_pos (hne.image σ), dif_pos hne]
    have hmin : (s.image σ).min' (hne.image σ) = σ (s.min' hne) := by
      refine IsLeast.unique ((s.image σ).isLeast_min' _) ?_
      rw [Finset.coe_image]
      exact hσ.monotoneOn.map_isLeast (s.isLeast_min' hne)
    have hpair : ({σ (s.min' hne), σ v} : Finset V) = ({s.min' hne, v} : Finset V).image σ := by
      simp [Finset.image_insert]
    rw [hmin, hpair, Finset.filter_image, Finset.card_image_of_injective _
      (Function.LeftInverse.injective (mapPoint_symm_mapPoint σ))]
    refine congrArg (fun n : ℕ => (n : ZMod 2)) (congrArg Finset.card ?_)
    exact Finset.filter_congr fun y _ => (Finset.image_injective σ.injective).eq_iff
  · rw [dif_neg hne, dif_neg (by simpa using hne)]

/-- The part cut off by an image curve. -/
theorem curvePart_image (hσ : StrictMonoOn σ (s : Set V)) :
    curvePart (s.image σ) (C.image (mapPoint σ)) = (curvePart s C).image σ := by
  have h0 : {u ∈ s.image σ | vertexColour (s.image σ) (C.image (mapPoint σ)) u = 0} =
      {u ∈ s | vertexColour s C u = 0}.image σ := by
    rw [Finset.filter_image]
    simp only [vertexColour_image hσ]
  unfold curvePart
  rw [h0, Finset.card_image_of_injective _ σ.injective]
  split_ifs
  · rw [Finset.image_sdiff _ _ σ.injective]
  · rfl

/-- The image of a filling is a filling. -/
theorem isTriangulation_image (hσ : StrictMonoOn σ (s : Set V))
    {T : Finset (Finset (Finset V × ℤ))} (h : IsTriangulation s C T) :
    IsTriangulation (s.image σ) (C.image (mapPoint σ))
      (T.image fun t => t.image (mapPoint σ)) := by
  have hpl : ∀ {y : Finset V × ℤ}, y.1 ⊆ s → ∀ v, place (mapPoint σ y) (σ v) = place y v :=
    fun hy v => by simp [place_mapPoint hσ hy, permCoord, LinearMap.funLeft_apply]
  cases h with
  | @triangle a b c d x y z hnd hs hx hy hz hC hU =>
    rw [show ({C} : Finset (Finset (Finset V × ℤ))).image (fun t => t.image (mapPoint σ)) =
      {C.image (mapPoint σ)} from Finset.image_singleton _ _]
    exact .triangle (a := σ a) (b := σ b) (c := σ c) (d := σ d) (x := mapPoint σ x)
      (y := mapPoint σ y) (z := mapPoint σ z) (by simpa using hnd) (by simp [hs])
      (by simp [mapPoint, hx]) (by simp [mapPoint, hy]) (by simp [mapPoint, hz]) (by simp [hC])
      (by simp [curvePart_image hσ, hU])
  | @quadrilateral a b c d p q r u hnd hs hp hq hr hu hC hU hbend =>
    rw [show ({{p, q, u}, {p, r, u}} : Finset (Finset (Finset V × ℤ))).image
        (fun t => t.image (mapPoint σ)) = {{mapPoint σ p, mapPoint σ q, mapPoint σ u},
          {mapPoint σ p, mapPoint σ r, mapPoint σ u}} by simp]
    refine .quadrilateral (a := σ a) (b := σ b) (c := σ c) (d := σ d) (by simpa using hnd)
      (by simp [hs]) (by simp [mapPoint, hp]) (by simp [mapPoint, hq]) (by simp [mapPoint, hr])
      (by simp [mapPoint, hu]) (by simp [hC]) (by simp [curvePart_image hσ, hU]) ?_
    have sub : ∀ {y : Finset V × ℤ} {i j : V}, y.1 = {i, j} → i ∈ s → j ∈ s → y.1 ⊆ s :=
      fun e hi hj => by simp [e, Finset.insert_subset_iff, hi, hj]
    have ha : a ∈ s := by simp [hs]
    have hb : b ∈ s := by simp [hs]
    have hc : c ∈ s := by simp [hs]
    have hd : d ∈ s := by simp [hs]
    rwa [hpl (sub hp ha hc), hpl (sub hp ha hc), hpl (sub hq ha hd), hpl (sub hq ha hd),
      hpl (sub hr hb hc), hpl (sub hr hb hc), hpl (sub hu hb hd), hpl (sub hu hb hd)]

/-- The surface of a pattern goes into that of its image. -/
theorem IsPatternMap.image_discSpace_subset [Nonempty V] {φ : Finset V × ℤ → Finset V × ℤ}
    (h : IsPatternMap σ φ P Q) (hφ : ∀ x ∈ P.pts, φ x = mapPoint σ x) (hR : P.IsReduced) :
    permCoord σ '' P.discSpace ⊆ Q.discSpace := by
  classical
  rintro _ ⟨z, hz, rfl⟩
  rw [discSpace_eq] at hz ⊢
  simp only [mem_iUnion] at hz
  obtain ⟨s, hs, C, hC, hz⟩ := hz
  have hR' := h.isReduced hR
  have hmono := h.simplicial.strictMonoOn s hs
  have hs' := h.simplicial.map_mem s hs
  obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
  obtain ⟨hx, hxs⟩ := Finset.mem_filter.1 x.2
  -- the image curve
  let y : Q.ptsIn (s.image σ) := ⟨mapPoint σ x, Finset.mem_filter.2
    ⟨hφ x hx ▸ h.bijOn.mapsTo hx, Finset.image_subset_image hxs⟩⟩
  have hback : (s.image σ).image σ.symm = s := image_symm_image σ s
  have hsub₁ : Q.curve hs' y ⊆ (P.curve hs x).image (mapPoint σ) := by
    refine (h.curve_subset_image hs' hs rfl y x (hφ x hx)).trans_eq ?_
    exact Finset.image_congr fun a ha =>
      hφ a ((isClosedIn_curve hs x).mem_pts a (Finset.mem_coe.1 ha))
  have hsub₂ : (P.curve hs x).image (mapPoint σ) ⊆ Q.curve hs' y := by
    have e := h.symm.curve_subset_image hs hs' hback x y
      (by rw [show (y : Finset V × ℤ) = φ x from (hφ x hx).symm,
        h.bijOn.invOn_invFunOn.1 hx])
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 (e ha)
    have hcQ : c ∈ Q.pts := (isClosedIn_curve hs' y).mem_pts c hc
    rwa [← hca, ← hφ _ (Function.invFunOn_mem (h.bijOn.surjOn hcQ)),
      Function.invFunOn_eq (h.bijOn.surjOn hcQ)]
  have hcurve : (P.curve hs x).image (mapPoint σ) = Q.curve hs' y :=
    Finset.Subset.antisymm hsub₂ hsub₁
  simp only [mem_iUnion]
  refine ⟨s.image σ, hs', Q.curve hs' y, (mem_curvesIn hs').2 ⟨y, rfl⟩, ?_⟩
  obtain ⟨hmem, -, hU, hedge⟩ := hR'.curve_edges hs' ((mem_curvesIn hs').2 ⟨y, rfl⟩)
  have hCe : ∀ b ∈ Q.curve hs' y, b.1.card = 2 ∧ b.1 ⊆ s.image σ := fun b hb =>
    ⟨Q.card_fst (hmem b hb).1, (hmem b hb).2⟩
  have hsep : ∀ b ∈ Q.curve hs' y, ∃ a ∈ curvePart (s.image σ) (Q.curve hs' y), a ∈ b.1 := by
    intro b hb
    obtain ⟨a, c, hac, e⟩ := Finset.card_eq_two.1 (hCe b hb).1
    have := (hedge ((hCe b hb).2 (by simp [e])) ((hCe b hb).2 (by simp [e])) hac).1 ⟨b, hb, e⟩
    by_cases ha : a ∈ curvePart (s.image σ) (Q.curve hs' y)
    · exact ⟨a, ha, by simp [e]⟩
    · exact ⟨c, not_not.1 fun hc => this (iff_of_false ha hc), by simp [e]⟩
  have hout : ∃ v ∈ s.image σ, v ∉ curvePart (s.image σ) (Q.curve hs' y) := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    obtain ⟨-, h1⟩ := Finset.mem_filter.1 hU
    have := K.card_of_mem _ hs'
    omega
  have hT := isTriangulation_image hmono
    (hR.isTriangulation_cells hs ((mem_curvesIn hs).2 ⟨x, rfl⟩))
  rw [hcurve] at hT
  rw [curveDisc, ← iUnion_convexHull_eq hT (hR'.isTriangulation_cells hs'
    ((mem_curvesIn hs').2 ⟨y, rfl⟩)) hCe ⟨y, self_mem_curve hs' y⟩ hsep hout]
  simp only [curveDisc, mem_iUnion] at hz
  obtain ⟨t, ht, hzt⟩ := hz
  refine mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩
  have hts : ∀ b ∈ t, b.1 ⊆ s := fun b hb => (Finset.mem_filter.1 (mem_curve.1
    (((hR.isTriangulation_cells hs ((mem_curvesIn hs).2 ⟨x, rfl⟩)).basic.1 t ht).1 hb)).1).2
  rw [Finset.coe_image, image_image, show (fun b => place (mapPoint σ b)) '' (t : Set _) =
      permCoord σ '' (place '' (t : Set _)) by
    rw [image_image]
    exact image_congr fun b hb => place_mapPoint hmono (hts b hb),
    ← LinearMap.image_convexHull]
  exact mem_image_of_mem _ hzt

/-- **Surfaces go to surfaces.** -/
theorem IsPatternMap.image_discSpace [Nonempty V] {φ : Finset V × ℤ → Finset V × ℤ}
    (h : IsPatternMap σ φ P Q) (hφ : ∀ x ∈ P.pts, φ x = mapPoint σ x) (hR : P.IsReduced) :
    permCoord σ '' P.discSpace = Q.discSpace := by
  refine Subset.antisymm (h.image_discSpace_subset hφ hR) fun z hz => ?_
  refine ⟨permCoord σ.symm z, h.symm.image_discSpace_subset (fun y hy => ?_) (h.isReduced hR)
    (mem_image_of_mem _ hz), ?_⟩
  · have hm := Function.invFunOn_mem (h.bijOn.surjOn hy)
    conv_rhs => rw [← Function.invFunOn_eq (h.bijOn.surjOn hy), hφ _ hm, mapPoint_symm_mapPoint]
  · funext v
    simp [permCoord, LinearMap.funLeft_apply]

end SmithConjecture.Engine
