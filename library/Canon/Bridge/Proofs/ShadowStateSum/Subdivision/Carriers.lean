/-
The edges of a refinement of a complex of dimension two.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Legs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedSubdivision

/-!
# Refinements in dimension two

In a refinement of a finite complex of dimension at most two each face has a smallest face around
it.  An edge inside a triangle is in two triangles at most, an edge inside an edge is in one
triangle for each triangle at that edge, so the singular edges of the refinement are exactly the
pieces of the singular edges.

## Main definitions

* `Geometry.SimplicialComplex.IsSurfaceRefinement`: refinements of complexes of dimension two.

## Main results

* `Geometry.SimplicialComplex.IsSurfaceRefinement.exists_carrier`
* `Geometry.SimplicialComplex.IsSurfaceRefinement.isSingularEdge_iff`
-/

open Set Filter Topology Canon HandleCalculus.Shadow

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T' T : SimplicialComplex ℝ E}

/-- A finite refinement of a finite complex of dimension at most two. -/
structure IsSurfaceRefinement (T' T : SimplicialComplex ℝ E) : Prop
    extends IsSubdivision T' T where
  finite : T.faces.Finite
  finite' : T'.faces.Finite
  card_le : ∀ t ∈ T.faces, t.card ≤ 3

namespace IsSurfaceRefinement

variable (h : IsSurfaceRefinement T' T)

include h

/-- A face lies in a smallest face. -/
theorem exists_carrier {r : Finset E} (hr : r ∈ T'.faces) :
    ∃ s ∈ T.faces, r.card ≤ s.card ∧
      ∀ t ∈ T.faces, (r : Set E) ⊆ convexHull ℝ (t : Set E) ↔ s ⊆ t := by
  classical
  have hn : (0 : ℝ) < r.card := Nat.cast_pos.2 (T'.nonempty_of_mem_faces hr).card_pos
  have hm : (∑ v ∈ r, (r.card : ℝ)⁻¹ • v) ∈ openFace r :=
    ⟨fun _ => (r.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hn, by simp [hn.ne'], rfl⟩
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace T
    (h.space_eq ▸ openFace_subset_space (K := T') hr hm)
  have hsub := (subset_convexHull ℝ (r : Set E)).trans
    (convexHull_subset_of_mem_openFace h.exists_face hr hs hm (openFace_subset_convexHull s hxs))
  refine ⟨s, hs, (T'.indep hr).card_le_card_of_subset_affineSpan
    (hsub.trans (convexHull_subset_affineSpan _)), fun t ht => ⟨fun hrt => ?_,
      fun hst => hsub.trans (convexHull_mono (Finset.coe_subset.2 hst))⟩⟩
  exact face_subset_of_mem hs ht hxs
    (convexHull_min hrt (convex_convexHull ℝ _) (openFace_subset_convexHull r hm))

/-- The faces of a refinement have at most three points. -/
theorem card_le' {r : Finset E} (hr : r ∈ T'.faces) : r.card ≤ 3 := by
  obtain ⟨s, hs, hc, -⟩ := h.exists_carrier hr
  exact hc.trans (h.card_le s hs)

/-- A triangle lies in one triangle. -/
theorem existsUnique_triangle {r : Finset E} (hr : r ∈ T'.faces) (h3 : r.card = 3) :
    ∃! t, t ∈ T.faces ∧ (r : Set E) ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨s, hs, hc, hiff⟩ := h.exists_carrier hr
  refine ⟨s, ⟨hs, (hiff s hs).2 subset_rfl⟩, fun t ⟨ht, hrt⟩ => ?_⟩
  exact (Finset.eq_of_subset_of_card_le ((hiff t ht).1 hrt) (by
    have := h.card_le t ht; omega)).symm

/-- The triangle around a triangle has three points. -/
theorem card_triangle {r t : Finset E} (hr : r ∈ T'.faces) (h3 : r.card = 3) (ht : t ∈ T.faces)
    (hrt : (r : Set E) ⊆ convexHull ℝ (t : Set E)) : t.card = 3 :=
  le_antisymm (h.card_le t ht) (h3 ▸ (T'.indep hr).card_le_card_of_subset_affineSpan
    (hrt.trans (convexHull_subset_affineSpan _)))

variable [DecidableEq E]

omit h [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A listed triangle as a set. -/
theorem image_triple (a b c : E) : Finset.univ.image ![a, b, c] = ({a, b, c} : Finset E) := by
  ext z
  simp [Fin.exists_fin_succ, eq_comm]

omit h in
/-- The determinant of a triangle inside another is not zero. -/
theorem baryDet_ne {p v : Fin 3 → E} (hp : T.IsOrderedFace p) (hv : T'.IsOrderedFace v)
    (hvp : ∀ j, v j ∈ convexHull ℝ (Set.range p)) : baryDet T p v ≠ 0 := by
  have e : ((Finset.univ.image p : Finset E) : Set E) = Set.range p := by simp
  refine baryDet_ne_zero hp.2 hp.1 (fun z hz => by simpa [eq_comm] using hz) (fun i => by simp)
    (fun j => e ▸ hvp j) ?_
  exact (T'.indep hv.2).comp_embedding
    ⟨fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩,
      fun i j h => hv.1 (congrArg Subtype.val h)⟩

/-- Two triangles at an edge inside one triangle, on the same side, are one. -/
theorem eq_of_side {p : Fin 3 → E} (hp : T.IsOrderedFace p) {x y a b : E}
    (ha : T'.IsOrderedFace ![a, x, y]) (hb : T'.IsOrderedFace ![b, x, y])
    (hap : ∀ j, ![a, x, y] j ∈ convexHull ℝ (Set.range p))
    (hbp : b ∈ convexHull ℝ (Set.range p))
    (hs : 0 < baryDet T p ![a, x, y] * baryDet T p ![b, x, y]) : a = b := by
  classical
  have e : ((Finset.univ.image p : Finset E) : Set E) = Set.range p := by simp
  obtain ⟨hax, hay, hxy, hf⟩ := isOrderedFace_triple.1 ha
  have hne := baryDet_ne hp ha hap
  obtain ⟨k, hk⟩ : ∃ k, 0 < baryDet T p ![a, x, y] * baryDet T p ![p k, x, y] := by
    by_contra! hcon
    have h₂ := mul_self_pos.2 hne
    nth_rw 2 [baryDet_expand hp.2 hp.1 rfl] at h₂
    rw [Finset.mul_sum] at h₂
    refine h₂.not_ge (Finset.sum_nonpos fun i _ => ?_)
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos ((bary_spec hp.2 (e ▸ hap 0)).1 _) (hcon i)
  obtain ⟨q, -, huniq⟩ := exists_side_triangle h.finite' h.space_eq h.exists_face hp.2 hp.1 rfl
    hxy (T'.down_closed hf (Finset.subset_insert _ _) (Finset.insert_nonempty _ _))
    (by
      rw [e]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      exacts [hap 1, hap 2]) k hk
  exact (huniq a ⟨ha, e ▸ hap 0, mul_self_pos.2 hne⟩).trans (huniq b ⟨hb, e ▸ hbp, hs⟩).symm

omit h in
/-- A triangle through two points is listed from its third. -/
theorem exists_listing_of_mem {K : SimplicialComplex ℝ E} {r : Finset E} {x y : E}
    (hr : r ∈ K.faces) (h3 : r.card = 3) (hx : x ∈ r) (hy : y ∈ r) (hxy : x ≠ y) :
    ∃ a, K.IsOrderedFace ![a, x, y] ∧ r = {a, x, y} := by
  obtain ⟨a, hax, hay, rfl⟩ := exists_third h3 hx hy hxy
  have e : ({x, y, a} : Finset E) = {a, x, y} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨a, isOrderedFace_triple.2 ⟨hax, hay, hxy, e ▸ hr⟩, e⟩

omit h [DecidableEq E] in
/-- The determinant over an edge of two points on that edge and a third point. -/
theorem baryDet_edge {p : Fin 3 → E} {a x y : E} (hx : bary T (p 2) x = 0)
    (hy : bary T (p 2) y = 0) :
    baryDet T p ![a, x, y] = bary T (p 2) a *
      (bary T (p 0) x * bary T (p 1) y - bary T (p 1) x * bary T (p 0) y) := by
  simp [baryDet, Matrix.det_fin_three, hx, hy]
  ring

/-- An edge inside a triangle is not singular. -/
theorem not_isSingularEdge_of_card {x y : E} {s : Finset E} (hs : s ∈ T.faces) (h3 : s.card = 3)
    (hxy : ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E) → y ∈ convexHull ℝ (t : Set E) → s ⊆ t) :
    ¬T'.IsSingularEdge x y := by
  rintro ⟨hne, h3'⟩
  obtain ⟨p, hp, hps⟩ := exists_listing h3
  have hpf : T.IsOrderedFace p := ⟨hp, by rwa [hps]⟩
  have e : (s : Set E) = Set.range p := by rw [← hps]; simp
  have key : ∀ r ∈ {t | t ∈ T'.faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t},
      ∃ a, T'.IsOrderedFace ![a, x, y] ∧ r = {a, x, y} ∧
        ∀ j, ![a, x, y] j ∈ convexHull ℝ (Set.range p) := by
    rintro r ⟨hr, hr3, hxr, hyr⟩
    obtain ⟨a, ha, rfl⟩ := exists_listing_of_mem hr hr3 hxr hyr hne
    obtain ⟨t, ⟨ht, hrt⟩, -⟩ := h.existsUnique_triangle hr hr3
    have hts : s = t := Finset.eq_of_subset_of_card_le
      (hxy t ht (hrt (by simp)) (hrt (by simp))) (h3 ▸ h.card_le t ht)
    refine ⟨a, ha, rfl, fun j => ?_⟩
    rw [← e, hts]
    fin_cases j <;> exact hrt (by simp)
  obtain ⟨S, hS, hSc'⟩ := Set.exists_subset_encard_eq h3'
  obtain ⟨r₁, r₂, r₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Set.encard_eq_three.1 hSc'
  obtain ⟨a, ha, rfl, hap⟩ := key r₁ (hS (by simp))
  obtain ⟨b, hb, rfl, hbp⟩ := key r₂ (hS (by simp))
  obtain ⟨c, hc, rfl, hcp⟩ := key r₃ (hS (by simp))
  have na := baryDet_ne hpf ha hap
  have nb := baryDet_ne hpf hb hbp
  have nc := baryDet_ne hpf hc hcp
  rcases lt_or_gt_of_ne (mul_ne_zero na nb) with hab | hab
  · rcases lt_or_gt_of_ne (mul_ne_zero na nc) with hac | hac
    · have hbc : 0 < baryDet T p ![b, x, y] * baryDet T p ![c, x, y] := by
        by_contra hbc
        nlinarith [mul_pos_of_neg_of_neg hab hac, mul_self_pos.2 na, not_lt.1 hbc]
      exact h₂₃ (by rw [h.eq_of_side hpf hb hc hbp (hcp 0) hbc])
    · exact h₁₃ (by rw [h.eq_of_side hpf ha hc hap (hcp 0) hac])
  · exact h₁₂ (by rw [h.eq_of_side hpf ha hb hap (hbp 0) hab])

/-- Over an edge inside an edge: one triangle in each triangle at that edge. -/
theorem existsUnique_third {x y u v z : E} (hxy : x ≠ y) (he : ({x, y} : Finset E) ∈ T'.faces)
    (ht : T.IsOrderedFace ![u, v, z]) (hx : x ∈ convexHull ℝ ({u, v} : Set E))
    (hy : y ∈ convexHull ℝ ({u, v} : Set E)) :
    ∃! a, T'.IsOrderedFace ![a, x, y] ∧ a ∈ convexHull ℝ ({u, v, z} : Set E) := by
  obtain ⟨huv, huz, hvz, hf⟩ := isOrderedFace_triple.1 ht
  have he' : ({u, v} : Finset E) ∈ T.faces :=
    T.down_closed hf (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
  have hR : Set.range ![u, v, z] = ({u, v, z} : Set E) := by
    ext w; simp [eq_comm]; tauto
  have hx' : x ∈ convexHull ℝ (({u, v} : Finset E) : Set E) := by simpa using hx
  have hy' : y ∈ convexHull ℝ (({u, v} : Finset E) : Set E) := by simpa using hy
  have hzx := (bary_spec he' hx').2.1 z (by simp [huz.symm, hvz.symm])
  have hzy := (bary_spec he' hy').2.1 z (by simp [huz.symm, hvz.symm])
  set m := bary T u x * bary T v y - bary T v x * bary T u y with hm
  have hd : ∀ a, baryDet T ![u, v, z] ![a, x, y] = bary T z a * m := fun a => by
    rw [baryDet_edge (p := ![u, v, z]) (by simpa using hzx) (by simpa using hzy)]
    simp [hm]
  have hm0 : m ≠ 0 := by
    intro h0
    obtain ⟨-, -, h1x, hsx⟩ := bary_spec he' hx'
    obtain ⟨-, -, h1y, hsy⟩ := bary_spec he' hy'
    rw [Finset.sum_pair huv] at h1x hsx h1y hsy
    have e1 : bary T u x = bary T u y := by
      rw [hm] at h0
      linear_combination h0 - bary T u x * h1y + bary T u y * h1x
    have e2 : bary T v x = bary T v y := by linarith
    exact hxy (by rw [← hsx, ← hsy, e1, e2])
  have hedge : convexHull ℝ (({x, y} : Finset E) : Set E) ⊆
      convexHull ℝ ((Finset.univ.image ![u, v, z] : Finset E) : Set E) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    have hm' : convexHull ℝ ({u, v} : Set E) ⊆
        convexHull ℝ ((Finset.univ.image ![u, v, z] : Finset E) : Set E) := convexHull_mono (by
      rw [image_triple]
      intro w hw
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> simp)
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    exacts [hm' hx, hm' hy]
  have hz1 : bary T z z = 1 := by
    have := bary_eq (K := T) (T.down_closed hf (Finset.singleton_subset_iff.2 (by simp))
      (Finset.singleton_nonempty z)) (w := fun _ => 1) (fun _ _ => zero_le_one) (by simp) z
    simpa using this
  obtain ⟨a, ⟨ha, hat, -⟩, huniq⟩ := exists_side_triangle h.finite' h.space_eq h.exists_face ht.2
    ht.1 rfl hxy he hedge 2 (c := m) (by
      show 0 < m * baryDet T ![u, v, z] ![z, x, y]
      rw [hd, hz1, one_mul]
      exact mul_self_pos.2 hm0)
  have eimg : ((Finset.univ.image ![u, v, z] : Finset E) : Set E) = ({u, v, z} : Set E) := by
    rw [image_triple]; simp
  refine ⟨a, ⟨ha, eimg ▸ hat⟩, fun b ⟨hb, hbt⟩ => huniq b ⟨hb, eimg ▸ hbt, ?_⟩⟩
  have hb' : ∀ j, ![b, x, y] j ∈ convexHull ℝ (Set.range ![u, v, z]) := by
    intro j
    rw [hR, ← eimg]
    fin_cases j
    · exact eimg ▸ hbt
    · exact hedge (subset_convexHull ℝ _ (by simp))
    · exact hedge (subset_convexHull ℝ _ (by simp))
  have hne := baryDet_ne ht hb hb'
  rw [hd] at hne ⊢
  have hpos : 0 < bary T z b :=
    lt_of_le_of_ne ((bary_spec ht.2 (eimg ▸ hbt)).1 z) fun e => hne (by rw [← e, zero_mul])
  rw [mul_left_comm]
  exact mul_pos hpos (mul_self_pos.2 hm0)

/-- **The singular edges of a refinement are the pieces of the singular edges.** -/
theorem isSingularEdge_iff {x y : E} :
    T'.IsSingularEdge x y ↔ x ≠ y ∧ ({x, y} : Finset E) ∈ T'.faces ∧
      ∃ u v, T.IsSingularEdge u v ∧ x ∈ convexHull ℝ ({u, v} : Set E) ∧
        y ∈ convexHull ℝ ({u, v} : Set E) := by
  constructor
  · intro hs
    obtain ⟨r, hr, hr3, hxr, hyr⟩ := Set.encard_ne_zero.1
      (fun h0 => absurd (h0 ▸ hs.2) (by norm_num))
    have he : ({x, y} : Finset E) ∈ T'.faces :=
      T'.down_closed hr (by simp [Finset.insert_subset_iff, hxr, hyr]) (Finset.insert_nonempty _ _)
    obtain ⟨s, hsT, hc, hiff⟩ := h.exists_carrier he
    have hin : ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E) → y ∈ convexHull ℝ (t : Set E) →
        s ⊆ t := fun t ht hxt hyt => (hiff t ht).1 (by
      simp [Set.insert_subset_iff, hxt, hyt])
    rw [Finset.card_pair hs.1] at hc
    have hs2 : s.card = 2 := by
      by_contra hne
      exact h.not_isSingularEdge_of_card hsT (by have := h.card_le s hsT; omega) hin hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hs2
    have hmem := (hiff _ hsT).2 subset_rfl
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff] at hmem
    refine ⟨hs.1, he, u, v, ⟨huv, hs.2.trans ?_⟩, hmem⟩
    have hfun : ∀ r ∈ {t | t ∈ T'.faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t}, ∃ t,
        t ∈ {t | t ∈ T.faces ∧ t.card = 3 ∧ u ∈ t ∧ v ∈ t} ∧
          (r : Set E) ⊆ convexHull ℝ (t : Set E) := by
      rintro r ⟨hr, hr3, hxr, hyr⟩
      obtain ⟨t, ⟨ht, hrt⟩, -⟩ := h.existsUnique_triangle hr hr3
      have := hin t ht (hrt hxr) (hrt hyr)
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at this
      exact ⟨t, ⟨ht, h.card_triangle hr hr3 ht hrt, this⟩, hrt⟩
    choose! f hf hfsub using hfun
    refine le_trans (le_of_eq (Set.InjOn.encard_image (f := f) ?_).symm)
      (Set.encard_le_encard (Set.image_subset_iff.2 fun r hr => hf r hr))
    intro r hr r' hr' e
    obtain ⟨ht, ht3, hut, hvt⟩ := hf r hr
    obtain ⟨z, hzu, hzv, hz⟩ := exists_third ht3 hut hvt huv
    have hto : T.IsOrderedFace ![u, v, z] :=
      isOrderedFace_triple.2 ⟨huv, hzu.symm, hzv.symm, hz ▸ ht⟩
    obtain ⟨a, -, huniq⟩ := h.existsUnique_third hs.1 he hto hmem.1 hmem.2
    obtain ⟨b, hb, rfl⟩ := exists_listing_of_mem hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hs.1
    obtain ⟨b', hb', rfl⟩ := exists_listing_of_mem hr'.1 hr'.2.1 hr'.2.2.1 hr'.2.2.2 hs.1
    have eb : b ∈ convexHull ℝ ({u, v, z} : Set E) := by
      have := hfsub _ hr (by simp : b ∈ (({b, x, y} : Finset E) : Set E))
      rw [hz] at this; simpa using this
    have eb' : b' ∈ convexHull ℝ ({u, v, z} : Set E) := by
      have := hfsub _ hr' (by simp : b' ∈ (({b', x, y} : Finset E) : Set E))
      rw [← e, hz] at this; simpa using this
    rw [huniq b ⟨hb, eb⟩, huniq b' ⟨hb', eb'⟩]
  · rintro ⟨hxy, he, u, v, ⟨huv, h3⟩, hx, hy⟩
    refine ⟨hxy, h3.trans ?_⟩
    have hfun : ∀ t ∈ {t | t ∈ T.faces ∧ t.card = 3 ∧ u ∈ t ∧ v ∈ t}, ∃ r,
        r ∈ {t | t ∈ T'.faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t} ∧
          (r : Set E) ⊆ convexHull ℝ (t : Set E) := by
      rintro t ⟨ht, ht3, hut, hvt⟩
      obtain ⟨z, hzu, hzv, rfl⟩ := exists_third ht3 hut hvt huv
      obtain ⟨a, ⟨ha, hat⟩, -⟩ := h.existsUnique_third hxy he
        (isOrderedFace_triple.2 ⟨huv, hzu.symm, hzv.symm, ht⟩) hx hy
      obtain ⟨h1, h2, h3, hf⟩ := isOrderedFace_triple.1 ha
      refine ⟨{a, x, y}, ⟨hf, by simp [Finset.card_insert_of_notMem, h1, h2, h3], by simp,
        by simp⟩, ?_⟩
      have hm : convexHull ℝ ({u, v} : Set E) ⊆ convexHull ℝ ({u, v, z} : Set E) :=
        convexHull_mono (by simp [Set.insert_subset_iff])
      simp [Set.insert_subset_iff, hat, hm hx, hm hy]
    choose! f hf hfsub using hfun
    refine le_trans (le_of_eq (Set.InjOn.encard_image (f := f) ?_).symm)
      (Set.encard_le_encard (Set.image_subset_iff.2 fun t ht => hf t ht))
    intro t ht t' ht' e
    obtain ⟨s, -, huniq⟩ := h.existsUnique_triangle (hf t ht).1 (hf t ht).2.1
    exact (huniq t ⟨ht.1, hfsub t ht⟩).trans (huniq t' ⟨ht'.1, e ▸ hfsub t' ht'⟩).symm

end IsSurfaceRefinement

end Geometry.SimplicialComplex

end
