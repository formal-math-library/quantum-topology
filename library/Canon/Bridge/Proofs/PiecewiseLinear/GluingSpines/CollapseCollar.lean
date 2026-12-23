/-
The complement of a polyhedron onto which a manifold collapses.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.LevelBoundary

/-!
# Collapses and collars

A three-manifold that collapses onto a polyhedron in its interior is a derived neighbourhood of it,
formed by the points at which the vertices in the polyhedron have weight at least one half.  Its
points off the polyhedron slide to the level one half, the boundary, so they form the product of the
boundary and a half open interval.

## Main results

* `Canon.GluingSpines.exists_bijOn_superlevel_of_collapses`: the neighbourhood.
* `Canon.GluingSpines.nonempty_collar_of_collapses`: the product.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon.Ends Canon.ShadowRow HandleCalculus

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {X : Set E} {s t : ℝ} {y : E}

/-- The point in the face of `y` at which the vertices in `X` have total weight `s`, while the
ratios of the weights in `X` and of those outside are as at `y`. -/
def slide (K : SimplicialComplex ℝ E) (X : Set E) (s : ℝ) (y : E) : E :=
  (s / weightIn K X y) • vertexMap K (X.indicator id) y +
    ((1 - s) / (1 - weightIn K X y)) • (y - vertexMap K (X.indicator id) y)

/-- Sliding a point changes its weight in `X` and scales its part there. -/
theorem slide_spec (hy : y ∈ K.space) (hw : weightIn K X y ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) : slide K X s y ∈ K.space ∧ weightIn K X (slide K X s y) = s ∧
      vertexMap K (X.indicator id) (slide K X s y) =
        (s / weightIn K X y) • vertexMap K (X.indicator id) y := by
  classical
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
  obtain ⟨hnn, -, hsum, hrep⟩ := bary_spec ht hyt
  have hwt := weightIn_eq_sum (X := X) ht hyt
  set w := weightIn K X y
  have hin : vertexMap K (X.indicator id) y = ∑ v ∈ t with v ∈ X, bary K v y • v := by
    rw [vertexMap_eq_sum ht hyt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ X <;> simp [hv]
  have hout : y - vertexMap K (X.indicator id) y = ∑ v ∈ t with v ∉ X, bary K v y • v := by
    rw [hin, sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not, hrep]
  have hw' : ∑ v ∈ t with v ∉ X, bary K v y = 1 - w := by
    rw [hwt, eq_sub_iff_add_eq', Finset.sum_filter_add_sum_filter_not, hsum]
  let l : E → ℝ := fun v ↦ (if v ∈ X then s / w else (1 - s) / (1 - w)) * bary K v y
  have hl : ∀ v ∈ t, 0 ≤ l v := fun v _ ↦ mul_nonneg (by
    split_ifs
    exacts [div_nonneg hs.1.le hw.1.le, div_nonneg (by linarith [hs.2]) (by linarith [hw.2])])
    (hnn v)
  have hlX : ∑ v ∈ t with v ∈ X, l v = s := by
    rw [Finset.sum_congr rfl fun v hv ↦ show l v = s / w * bary K v y by
      simp [l, (Finset.mem_filter.1 hv).2], ← Finset.mul_sum, ← hwt, div_mul_cancel₀ _ hw.1.ne']
  have hl1 : ∑ v ∈ t, l v = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not t (· ∈ X), hlX, Finset.sum_congr rfl fun v hv ↦
      show l v = (1 - s) / (1 - w) * bary K v y by simp [l, (Finset.mem_filter.1 hv).2],
      ← Finset.mul_sum, hw', div_mul_cancel₀ _ (sub_pos.2 hw.2).ne', add_sub_cancel]
  have hpart : ∑ v ∈ t with v ∈ X, l v • v = (s / w) • vertexMap K (X.indicator id) y := by
    rw [hin, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [l, (Finset.mem_filter.1 hv).2, mul_smul]
  have heq : ∑ v ∈ t, l v • v = slide K X s y := by
    rw [← Finset.sum_filter_add_sum_filter_not t (· ∈ X), hpart, slide, hout, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun v hv ↦ by
      simp [l, w, (Finset.mem_filter.1 hv).2, mul_smul])
  have hmem : slide K X s y ∈ convexHull ℝ (t : Set E) :=
    Finset.mem_convexHull'.2 ⟨l, hl, hl1, heq⟩
  have hb : ∀ v ∈ t, bary K v (slide K X s y) = l v := fun v hv ↦ by
    rw [← heq, bary_eq ht hl hl1, if_pos hv]
  refine ⟨K.convexHull_subset_space ht hmem, ?_, ?_⟩
  · rw [weightIn_eq_sum ht hmem, Finset.sum_congr rfl fun v hv ↦ hb v (Finset.mem_filter.1 hv).1,
      hlX]
  · rw [vertexMap_eq_sum ht hmem, ← hpart, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [hb v hv]; by_cases hvX : v ∈ X <;> simp [hvX]

/-- Sliding to the weight of the point does nothing. -/
theorem slide_weightIn (hw : weightIn K X y ∈ Ioo (0 : ℝ) 1) :
    slide K X (weightIn K X y) y = y := by
  rw [slide, div_self hw.1.ne', div_self (sub_pos.2 hw.2).ne', one_smul, one_smul,
    add_sub_cancel]

/-- Of two slides only the last counts. -/
theorem slide_slide (hy : y ∈ K.space) (hw : weightIn K X y ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) : slide K X t (slide K X s y) = slide K X t y := by
  obtain ⟨-, h1, h2⟩ := slide_spec hy hw hs
  have h3 : slide K X s y - (s / weightIn K X y) • vertexMap K (X.indicator id) y =
      ((1 - s) / (1 - weightIn K X y)) • (y - vertexMap K (X.indicator id) y) := by
    rw [slide, add_sub_cancel_left]
  rw [slide, h1, h2, h3, smul_smul, smul_smul, div_mul_div_cancel₀ hs.1.ne',
    div_mul_div_cancel₀ (sub_pos.2 hs.2).ne', slide]

/-- Sliding is continuous. -/
theorem continuousOn_slide [FiniteDimensional ℝ E] (hK : K.faces.Finite) :
    ContinuousOn (fun p : ℝ × E ↦ slide K X p.1 p.2)
      (univ ×ˢ {y ∈ K.space | weightIn K X y ∈ Ioo (0 : ℝ) 1}) := by
  set A : Set (ℝ × E) := univ ×ˢ {y ∈ K.space | weightIn K X y ∈ Ioo (0 : ℝ) 1}
  have hw : ContinuousOn (fun p : ℝ × E ↦ weightIn K X p.2) A :=
    (isPiecewiseAffineOn_vertexMap hK _).1.comp continuousOn_snd fun p hp ↦ hp.2.1
  have hp : ContinuousOn (fun p : ℝ × E ↦ vertexMap K (X.indicator id) p.2) A :=
    (isPiecewiseAffineOn_vertexMap hK _).1.comp continuousOn_snd fun p hp ↦ hp.2.1
  exact ((continuousOn_fst.div hw fun p hp ↦ hp.2.2.1.ne').smul hp).add
    (((continuousOn_const.sub continuousOn_fst).div (continuousOn_const.sub hw)
      fun p hp ↦ (sub_pos.2 hp.2.2.2).ne').smul (continuousOn_snd.sub hp))

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- A three-manifold that collapses onto a polyhedron in its interior is carried, fixing it, onto
the part of a triangulated space where the vertices in the polyhedron have weight at least one half,
and the boundary onto the level one half. -/
theorem exists_bijOn_superlevel_of_collapses {N : SimplicialComplex ℝ E}
    (hN : N.IsCombinatorialManifoldWithBoundary 3) {Q : Set E}
    (hQ : Disjoint Q (N.boundary 3).space) (hcol : PolyhedronCollapses N.space Q) :
    ∃ (D : SimplicialComplex ℝ E) (g : E → E), D.faces.Finite ∧ fullSet D Q = Q ∧
      IsPiecewiseAffineBijOn g N.space {y ∈ D.space | 1 / 2 ≤ weightIn D Q y} ∧ EqOn g id Q ∧
        g '' (N.boundary 3).space = levelSet D Q := by
  have hbd := HandleCalculus.plBoundary_eq_space_boundary (m := 2) hN
  rw [← hbd] at hQ ⊢
  obtain ⟨D, e, f, hD, hDs, hDQ, he, hf, hfQ, -⟩ :=
    exists_bijOn_near_collapsed (m := 1) hN hQ hcol
  have hDm : D.IsCombinatorialManifoldWithBoundary 3 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 2) hN hD
      (f := ContinuousAffineMap.id ℝ E) (.of_affine _ (by rw [hDs]; exact bijOn_id _))
  obtain ⟨d, hd, hlev, hkeep⟩ := exists_levelCentres he (Q.indicator 1) (1 / 2)
  obtain ⟨h, hh, hhV, -, hhid⟩ := exists_bijOn_centres hD he hd
  have hS := derivedNhd_eq_superlevel hd (fun v _ ↦ indicator_one_ne_half Q v) hlev
  rw [derivedNhd_congr (V' := Q) fun v _ ↦ by by_cases hv : v ∈ Q <;> simp [hv]; norm_num] at hS
  have hg : IsPiecewiseAffineBijOn (h ∘ f) N.space {y ∈ D.space | 1 / 2 ≤ weightIn D Q y} := by
    refine IsPiecewiseAffineBijOn.comp ⟨hh.isPiecewiseAffineOn.mono (derivedNhd_subset_space he),
      ?_⟩ hf
    refine (hS ▸ hhV Q : h '' derivedNhd D e Q = {y ∈ D.space | 1 / 2 ≤ weightIn D Q y}) ▸ ?_
    exact (hh.bijOn.injOn.mono (derivedNhd_subset_space he)).bijOn_image
  refine ⟨D, h ∘ f, hD, hDQ, hg, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hDQ.symm ▸ hx : x ∈ fullSet D Q)
    exact (congrArg h (hfQ hx)).trans (hhid t ht.1 (fun r _ hrt ↦
      (hkeep r (.inl fun a ha ↦ by simp [ht.2 (hrt ha)]; norm_num)).symm) hxt)
  · rw [image_plBoundary ⟨N, hN.1, rfl⟩ (hS ▸ isCompactPolyhedron_derivedNhd hD :
      IsCompactPolyhedron {y ∈ D.space | 1 / 2 ≤ weightIn D Q y}) hg]
    exact (plBoundary_superlevel (m := 2) hDm (hDs ▸ hQ)).2

/-- **The complement is a collar**: a three-manifold without a polyhedron in its interior onto which
it collapses is the product of the boundary and a half open interval. -/
theorem nonempty_collar_of_collapses {N : SimplicialComplex ℝ E}
    (hN : N.IsCombinatorialManifoldWithBoundary 3) {Q : Set E}
    (hQ : Q ⊆ N.space \ (N.boundary 3).space) (hcol : PolyhedronCollapses N.space Q) :
    Nonempty (↥(N.space \ Q) ≃ₜ ↥(N.boundary 3).space × ↥(Ico (0 : ℝ) 1)) := by
  classical
  obtain ⟨D, g, hD, hDQ, hg, hgQ, hgb⟩ := exists_bijOn_superlevel_of_collapses hN
    (disjoint_left.2 fun x hx ↦ (hQ hx).2) hcol
  obtain ⟨p, hp, hpg⟩ := exists_symm_space hN.1 hg
  have hbs : (N.boundary 3).space ⊆ N.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact N.convexHull_subset_space hs.1 hxs
  -- the weight is one on the polyhedron only
  have hone : ∀ y ∈ D.space, weightIn D Q y ≤ 1 ∧ (weightIn D Q y = 1 ↔ y ∈ Q) := fun y hy ↦ by
    rw [weightIn, show Q.indicator 1 = setValue Q from
      funext fun v ↦ by by_cases hv : v ∈ Q <;> simp [setValue, hv]]
    exact ⟨vertexMap_setValue_le_one hy, vertexMap_setValue_eq_one_iff hDQ hy⟩
  have hin : ∀ x : ↥(N.space \ Q), g x ∈ D.space ∧ weightIn D Q (g x) ∈ Ico (1 / 2 : ℝ) 1 :=
    fun ⟨x, hx, hxQ⟩ ↦ by
      obtain ⟨h1, h2⟩ := hg.bijOn.mapsTo hx
      refine ⟨h1, h2, (hone _ h1).1.lt_of_ne fun h3 ↦ hxQ ?_⟩
      have hgx := (hone _ h1).2.1 h3
      rwa [← hg.bijOn.injOn (hQ hgx).1 hx (hgQ hgx)]
  have hout : ∀ y ∈ D.space, weightIn D Q y ∈ Ico (1 / 2 : ℝ) 1 →
      p y ∈ N.space \ Q ∧ g (p y) = y := fun y hy hwy ↦ by
    have hgp : g (p y) = y := hpg.2 ⟨hy, hwy.1⟩
    refine ⟨⟨hp.bijOn.mapsTo ⟨hy, hwy.1⟩, fun hpy ↦ hwy.2.ne ((hone y hy).2.2 ?_)⟩, hgp⟩
    rwa [← hgp, hgQ hpy]
  have hlevel : ∀ z : (N.boundary 3).space, g z ∈ D.space ∧ weightIn D Q (g z) = 1 / 2 :=
    fun z ↦ hgb.subset (mem_image_of_mem g z.2)
  have hb : ∀ y ∈ levelSet D Q, p y ∈ (N.boundary 3).space := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hgb.symm.subset hy
    rwa [hpg.1 (hbs hx)]
  -- the points reached by sliding
  have hIoo : ∀ {a : ℝ}, a ∈ Ico (1 / 2 : ℝ) 1 → a ∈ Ioo (0 : ℝ) 1 := fun h ↦
    ⟨by linarith [h.1], h.2⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hmean : ∀ t : Ico (0 : ℝ) 1, (1 + (t : ℝ)) / 2 ∈ Ico (1 / 2 : ℝ) 1 := fun t ↦
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hdown : ∀ x : ↥(N.space \ Q), slide D Q (1 / 2) (g x) ∈ levelSet D Q := fun x ↦
    have h := slide_spec (hin x).1 (hIoo (hin x).2) hhalf
    ⟨h.1, h.2.1⟩
  have hup : ∀ (z : (N.boundary 3).space) (t : Ico (0 : ℝ) 1),
      slide D Q ((1 + t) / 2) (g z) ∈ D.space ∧
        weightIn D Q (slide D Q ((1 + t) / 2) (g z)) = (1 + t) / 2 := fun z t ↦
    have h := slide_spec (hlevel z).1 ((hlevel z).2 ▸ hhalf) (hIoo (hmean t))
    ⟨h.1, h.2.1⟩
  have hcg : Continuous fun x : ↥(N.space \ Q) ↦ g x :=
    hg.isPiecewiseAffineOn.1.comp_continuous continuous_subtype_val fun x ↦ x.2.1
  have hcb : Continuous fun q : (N.boundary 3).space × Ico (0 : ℝ) 1 ↦ g q.1 :=
    hg.isPiecewiseAffineOn.1.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun q ↦ hbs q.1.2
  refine ⟨{
    toFun := fun x ↦ (⟨p (slide D Q (1 / 2) (g x)), hb _ (hdown x)⟩,
      ⟨2 * weightIn D Q (g x) - 1, by linarith [(hin x).2.1], by linarith [(hin x).2.2]⟩)
    invFun := fun q ↦ ⟨p (slide D Q ((1 + q.2) / 2) (g q.1)),
      (hout _ (hup q.1 q.2).1 ((hup q.1 q.2).2.symm ▸ hmean q.2)).1⟩
    left_inv := fun x ↦ Subtype.ext ?_
    right_inv := fun q ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · obtain ⟨h1, h2⟩ := hin x
    have h3 := (hout _ (hdown x).1 ((hdown x).2.symm ▸ ⟨le_rfl, hhalf.2⟩)).2
    simp only [h3]
    rw [slide_slide h1 (hIoo h2) hhalf, show (1 + (2 * weightIn D Q (g x) - 1)) / 2 =
      weightIn D Q (g x) by ring, slide_weightIn (hIoo h2)]
    exact hpg.1 x.2.1
  · obtain ⟨h1, h2⟩ := hlevel q.1
    have h3 := (hout _ (hup q.1 q.2).1 ((hup q.1 q.2).2.symm ▸ hmean q.2)).2
    have h4 := slide_weightIn (K := D) (X := Q) (y := g q.1) (h2.symm ▸ hhalf)
    rw [h2] at h4
    simp only [h3]
    rw [slide_slide h1 (h2.symm ▸ hhalf) (hIoo (hmean q.2)), h4]
    exact hpg.1 (hbs q.1.2)
  · have h3 := (hout _ (hup q.1 q.2).1 ((hup q.1 q.2).2.symm ▸ hmean q.2)).2
    simp only [h3, (hup q.1 q.2).2]
    ring
  · refine (Continuous.subtype_mk (hp.isPiecewiseAffineOn.1.comp_continuous
      ((continuousOn_slide hD).comp_continuous (continuous_const.prodMk hcg) fun x ↦
        ⟨trivial, (hin x).1, hIoo (hin x).2⟩) fun x ↦ ⟨(hdown x).1, (hdown x).2.ge⟩) _).prodMk
      (Continuous.subtype_mk ?_ _)
    exact (continuous_const.mul ((isPiecewiseAffineOn_vertexMap hD _).1.comp_continuous hcg
      fun x ↦ (hin x).1)).sub continuous_const
  · refine Continuous.subtype_mk (hp.isPiecewiseAffineOn.1.comp_continuous
      ((continuousOn_slide hD).comp_continuous (Continuous.prodMk ?_ hcb) fun q ↦
        ⟨trivial, (hlevel q.1).1, (hlevel q.1).2.symm ▸ hhalf⟩) fun q ↦
          ⟨(hup q.1 q.2).1, (hup q.1 q.2).2.symm ▸ (hmean q.2).1⟩) _
    fun_prop

end Canon.GluingSpines
