/-
Bijections made to carry the dual cells at a bipartite graph onto each other.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LinearCentres
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Labels
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Transfer
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Uniqueness

/-!
# Exact junctions

Let `Φ` be a piecewise affine bijection of two complexes that carries the faces spanned by two
sets of vertices `U`, `W` affinely onto faces, centres to centres, where neither set holds two
adjacent vertices.  Changes of centres before and after `Φ` make it carry the dual cell of each
vertex in `U ∪ W` onto the dual cell of its image, and so also the meets of these cells.  Neither
the spanned faces nor the faces without vertices in `U ∪ W` are moved.

The changes come from three functions affine on the faces: multiples of the coordinate sums over
`U`, over `W` and over the other vertices, the last scaled up.  The regions where one of them is
largest are at once unions of dual cells of the complexes and of common subdivisions.

## Main results

* `HandleCalculus.exists_exact`: the changes.
* `HandleCalculus.image_derivedNhd`: images of derived neighbourhoods.
-/

noncomputable section

open Set Function Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet exists_common_subdivisions apply_mem_openFace_image)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F} {c : Finset E → E} {c' : Finset F → F}

/-- A map that carries the cells of vertices to those of their images carries the neighbourhoods
of corresponding sets of vertices. -/
theorem image_derivedNhd {h : E → F} {p : E → F}
    (hcell : ∀ v, ({v} : Finset E) ∈ T.faces → h '' dualCell T c {v} = dualCell T' c' {p v})
    (hp : ∀ v, ({v} : Finset E) ∈ T.faces → ({p v} : Finset F) ∈ T'.faces)
    {V : Set E} {V' : Set F}
    (hV : ∀ w, ({w} : Finset F) ∈ T'.faces →
      (w ∈ V' ↔ ∃ v ∈ V, ({v} : Finset E) ∈ T.faces ∧ p v = w)) :
    h '' derivedNhd T c V = derivedNhd T' c' V' := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, hC, hne, ⟨v, hv, hCv⟩, hxC⟩ := mem_derivedNhd.1 hx
    obtain ⟨r, hr⟩ := hne
    have hvT : ({v} : Finset E) ∈ T.faces := T.down_closed (hC.1 r hr)
      (Finset.singleton_subset_iff.2 (hCv r hr)) (Finset.singleton_nonempty v)
    exact mem_iUnion₂.2 ⟨p v, (hV _ (hp v hvT)).2 ⟨v, hv, hvT, rfl⟩, hcell v hvT ▸
      mem_image_of_mem h (mem_dualCell.2
        ⟨C, hC, ⟨r, hr⟩, fun q hq ↦ Finset.singleton_subset_iff.2 (hCv q hq), hxC⟩)⟩
  · obtain ⟨C, hC, hne, ⟨w, hw, hCw⟩, hyC⟩ := mem_derivedNhd.1 hy
    obtain ⟨r, hr⟩ := hne
    have hwT : ({w} : Finset F) ∈ T'.faces := T'.down_closed (hC.1 r hr)
      (Finset.singleton_subset_iff.2 (hCw r hr)) (Finset.singleton_nonempty w)
    obtain ⟨v, hv, hvT, rfl⟩ := (hV w hwT).1 hw
    obtain ⟨x, hx, rfl⟩ := (hcell v hvT).ge (mem_dualCell.2
      ⟨C, hC, ⟨r, hr⟩, fun q hq ↦ Finset.singleton_subset_iff.2 (hCw q hq), hyC⟩)
    exact mem_image_of_mem h (mem_iUnion₂.2 ⟨v, hv, hx⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- Membership read through the identity. -/
private theorem exists_eq_id {p : E → Prop} {V : Set E} {w : E} (hw : p w) :
    w ∈ V ↔ ∃ v ∈ V, p v ∧ id v = w :=
  ⟨fun h ↦ ⟨w, h, hw, rfl⟩, fun ⟨_, h, _, (he : _ = w)⟩ ↦ he ▸ h⟩

omit [DecidableEq E] in
/-- A constant factor passes through a map with given vertex values. -/
theorem vertexMap_mul (r : ℝ) (P : E → ℝ) (x : E) :
    vertexMap T (fun v ↦ r * P v) x = r * vertexMap T P x := by
  simp only [vertexMap, smul_eq_mul, mul_finsum, mul_left_comm]

omit [DecidableEq E] in
/-- Values that are not negative give a map that is not negative, and where it vanishes on an open
face the values at the vertices vanish. -/
theorem vertexMap_nonneg_and_eq_zero {P : E → ℝ} (hP : ∀ v, 0 ≤ P v) {x : E} (hx : x ∈ T.space) :
    0 ≤ vertexMap T P x ∧
      ∀ s ∈ T.faces, x ∈ openFace s → (vertexMap T P x = 0 ↔ ∀ v ∈ s, P v = 0) := by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
  refine ⟨?_, fun s hs hxs ↦ ?_⟩
  · rw [vertexMap_eq_sum ht hxt]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg ((bary_spec ht hxt).1 v) (hP v)
  · have hxs' := openFace_subset_convexHull s hxs
    rw [vertexMap_eq_sum hs hxs']
    simp only [smul_eq_mul]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg ((bary_spec hs hxs').1 v) (hP v)]
    exact forall₂_congr fun v hv ↦ by
      simp [((bary_pos_iff hs hxs v).2 hv).ne']

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
/-- In each face on which the difference of two functions takes both signs at vertices there is a
centre at which they agree. -/
theorem exists_tieCentres (hc : IsCentreMap T c) (a b : E → ℝ) (S : Set (Finset E)) :
    ∃ d, IsCentreMap T d ∧ (∀ r, r ∉ S → d r = c r) ∧
      ∀ r ∈ T.faces, r ∈ S → (∃ v ∈ r, b v < a v) → (∃ v ∈ r, a v < b v) →
        vertexMap T a (d r) = vertexMap T b (d r) := by
  classical
  have key : ∀ r : Finset E, ∃ z, r ∈ T.faces → (z ∈ openFace r ∧ ((∃ v ∈ r, b v < a v) →
      (∃ v ∈ r, a v < b v) → vertexMap T a z = vertexMap T b z)) := fun r ↦ by
    by_cases hr : r ∈ T.faces
    swap
    · exact ⟨c r, fun h ↦ absurd h hr⟩
    by_cases hboth : (∃ v ∈ r, b v < a v) ∧ ∃ v ∈ r, a v < b v
    swap
    · exact ⟨c r, fun _ ↦ ⟨hc r hr, fun h h' ↦ absurd ⟨h, h'⟩ hboth⟩⟩
    obtain ⟨ga, hga⟩ := exists_affine_interpolation (T.indep hr) a
    obtain ⟨gb, hgb⟩ := exists_affine_interpolation (T.indep hr) b
    have hcr := openFace_subset_convexHull r (hc r hr)
    suffices h : ∃ z ∈ openFace r, (ga - gb) z = 0 by
      obtain ⟨z, hz, hz0⟩ := h
      refine ⟨z, fun _ ↦ ⟨hz, fun _ _ ↦ ?_⟩⟩
      rw [vertexMap_eq_affine hr (openFace_subset_convexHull r hz) hga,
        vertexMap_eq_affine hr (openFace_subset_convexHull r hz) hgb]
      exact sub_eq_zero.1 hz0
    have hvert : ∀ v ∈ r, (ga - gb) v = a v - b v := fun v hv ↦ by
      simp [hga v hv, hgb v hv]
    obtain ⟨⟨p, hp, hpa⟩, q, hq, hqb⟩ := hboth
    rcases eq_or_ne ((ga - gb) (c r)) 0 with h0 | h0
    · exact ⟨c r, hc r hr, h0⟩
    obtain ⟨v, hv, hsgn⟩ : ∃ v ∈ r, (ga - gb) v * (ga - gb) (c r) < 0 := by
      rcases h0.lt_or_gt with h | h
      · exact ⟨p, hp, mul_neg_of_pos_of_neg (by rw [hvert p hp]; linarith) h⟩
      · exact ⟨q, hq, mul_neg_of_neg_of_pos (by rw [hvert q hq]; linarith) h⟩
    set A := (ga - gb) v
    set B := (ga - gb) (c r)
    have hAB : B - A ≠ 0 := fun h ↦ by
      rw [sub_eq_zero] at h
      rw [h] at hsgn
      exact (mul_self_nonneg A).not_gt hsgn
    have hl : 0 < -A / (B - A) ∧ -A / (B - A) ≤ 1 := by
      rcases mul_neg_iff.1 hsgn with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · refine ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
        rw [div_le_one_of_neg (by linarith)]
        linarith
      · refine ⟨div_pos (by linarith) (by linarith), ?_⟩
        rw [div_le_one (by linarith)]
        linarith
    refine ⟨_, combo_mem_openFace (subset_convexHull ℝ _ hv) (hc r hr) hl.1 hl.2, ?_⟩
    have hcombo := Convex.combo_affine_apply (f := ((ga - gb : E →ᴬ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ))
      (x := v) (y := c r) (show 1 - -A / (B - A) + -A / (B - A) = 1 by ring)
    simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at hcombo
    rw [hcombo]
    show (1 - -A / (B - A)) * A + -A / (B - A) * B = 0
    field_simp
    ring
  choose z hz using key
  refine ⟨fun r ↦ if r ∈ S then z r else c r, fun r hr ↦ ?_, fun r hr ↦ if_neg hr,
    fun r hr hrS ↦ by simp only [if_pos hrS]; exact (hz r hr).2⟩
  dsimp only
  split_ifs
  exacts [(hz r hr).1, hc r hr]

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- At a point of an open face without vertices in the subcomplex the third function wins for
small scales. -/
theorem eventually_isLabelledCentre_of_pos {a b o : E → ℝ} {r : Finset E} (hr : r ∈ T.faces)
    {x : E} (hx : x ∈ openFace r) (ho : ∀ v ∈ r, 0 < o v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLabelledCentre T (classValues a b o ε) (classLabel a b o) r x := by
  have hxr := openFace_subset_convexHull r hx
  have hpos : 0 < vertexMap T o x := by
    rw [vertexMap_eq_sum hr hxr]
    exact Finset.sum_pos (fun v hv ↦ mul_pos ((bary_pos_iff hr hx v).2 hv) (ho v hv))
      (T.nonempty_of_mem_faces hr)
  have htend : Tendsto (fun ε : ℝ ↦ ε⁻¹ * vertexMap T o x) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_const hpos
  filter_upwards [htend.eventually_gt_atTop (vertexMap T a x),
    htend.eventually_gt_atTop (vertexMap T b x)] with ε ha hb
  have hlab : ∀ v ∈ r, classLabel a b o v = 2 := fun v hv ↦ by simp [classLabel, ho v hv]
  have h2 : vertexMap T (classValues a b o ε 2) x = ε⁻¹ * vertexMap T o x :=
    vertexMap_mul ε⁻¹ o x
  refine ⟨fun v hv i ↦ ?_, fun i hi v hv ↦ ?_⟩
  · rw [hlab v hv, h2]
    fin_cases i
    exacts [ha.le, hb.le, h2.le]
  · rw [hlab v hv, h2]
    fin_cases i
    exacts [ha, hb, absurd (hlab v hv) (hi v hv)]

section Graded

variable {L L₁ : SimplicialComplex ℝ E} {U W : Set E} {τ : ℝ} {d e : Finset E → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E] in
/-- The indicator of a complement vanishes exactly on the set. -/
theorem indicator_one_compl_eq_zero_iff {S : Set E} {v : E} :
    Sᶜ.indicator (fun _ ↦ (1 : ℝ)) v = 0 ↔ v ∈ S := by
  rw [indicator_apply_eq_zero]
  exact ⟨fun h ↦ by_contra fun hv ↦ one_ne_zero (h hv), fun h h' ↦ absurd h h'⟩

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- The three functions of two sets of vertices, at a point of a face and of a subdivision. -/
theorem vertexMap_indicator_spec {x : E} (hx : x ∈ L.space) (hUW : Disjoint U W) :
    0 ≤ vertexMap L (U.indicator fun _ ↦ (1 : ℝ)) x ∧
      0 ≤ vertexMap L (W.indicator fun _ ↦ (1 : ℝ)) x ∧
      0 ≤ vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ)) x ∧
      vertexMap L (U.indicator fun _ ↦ (1 : ℝ)) x + vertexMap L (W.indicator fun _ ↦ (1 : ℝ)) x +
        vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ)) x = 1 ∧
      ∀ s ∈ L.faces, x ∈ openFace s →
        (vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ)) x = 0 ↔ (s : Set E) ⊆ U ∪ W) := by
  have h0 : ∀ (S : Set E) v, 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) v := fun S v ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) v
  refine ⟨(vertexMap_nonneg_and_eq_zero (h0 U) hx).1, (vertexMap_nonneg_and_eq_zero (h0 W) hx).1,
    (vertexMap_nonneg_and_eq_zero (h0 _) hx).1, ?_, fun s hs hxs ↦ ?_⟩
  · obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    rw [vertexMap_eq_sum ht hxt, vertexMap_eq_sum ht hxt, vertexMap_eq_sum ht hxt,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    conv_rhs => rw [← (bary_spec ht hxt).2.2.1]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hU : v ∈ U
    · simp [hU, disjoint_left.1 hUW hU]
    · by_cases hW : v ∈ W <;> simp [hU, hW]
  · rw [(vertexMap_nonneg_and_eq_zero (h0 _) hx).2 s hs hxs]
    exact forall₂_congr fun v _ ↦ indicator_one_compl_eq_zero_iff

variable (hL : L.faces.Finite) (hL₁ : L₁.faces.Finite) (hsub : IsSubdivision L₁ L)
  (hd : IsCentreMap L d) (he : IsCentreMap L₁ e) (hUW : Disjoint U W)
  (hτ : τ ∈ Ioo (0 : ℝ) 1)
  (hne : ∀ w, ({w} : Finset E) ∈ L₁.faces →
    vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ)) w = 0 →
      vertexMap L (U.indicator fun _ ↦ 1 - τ) w ≠ vertexMap L (W.indicator fun _ ↦ τ) w)
  (htie : ∀ r ∈ L.faces, (r : Set E) ⊆ U ∪ W → (∃ v ∈ r, v ∈ U) → (∃ v ∈ r, v ∈ W) →
    vertexMap L (U.indicator fun _ ↦ 1 - τ) (d r) = vertexMap L (W.indicator fun _ ↦ τ) (d r))
  (htie₁ : ∀ r ∈ L₁.faces,
    (∀ w ∈ r, vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ)) w = 0) →
    (∃ w ∈ r, vertexMap L (W.indicator fun _ ↦ τ) w < vertexMap L (U.indicator fun _ ↦ 1 - τ) w) →
    (∃ w ∈ r, vertexMap L (U.indicator fun _ ↦ 1 - τ) w < vertexMap L (W.indicator fun _ ↦ τ) w) →
    vertexMap L (U.indicator fun _ ↦ 1 - τ) (e r) = vertexMap L (W.indicator fun _ ↦ τ) (e r))

include hL hL₁ hsub hd he hUW hτ hne htie htie₁

/-- There are centres of a complex and of a subdivision in which the
neighbourhoods of `U` and of `W` are those of the fine vertices with their labels, the given ones
on the spanned faces and away from them. -/
theorem exists_graded : ∃ d₁ e₁, IsCentreMap L d₁ ∧ IsCentreMap L₁ e₁ ∧
      (derivedNhd L d₁ U = derivedNhd L₁ e₁ {w | classLabel
        (vertexMap L (U.indicator fun _ ↦ 1 - τ)) (vertexMap L (W.indicator fun _ ↦ τ))
        (vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ))) w = 0}) ∧
      (derivedNhd L d₁ W = derivedNhd L₁ e₁ {w | classLabel
        (vertexMap L (U.indicator fun _ ↦ 1 - τ)) (vertexMap L (W.indicator fun _ ↦ τ))
        (vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ))) w = 1}) ∧
      (∀ r ∈ L.faces, (r : Set E) ⊆ U ∪ W ∨ Disjoint (r : Set E) (U ∪ W) → d₁ r = d r) ∧
      ∀ r ∈ L₁.faces, (∀ w ∈ r, vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ)) w = 0) ∨
        (∀ w ∈ r, 0 < vertexMap L ((U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ)) w) → e₁ r = e r := by
  classical
  set a := U.indicator fun _ ↦ 1 - τ with ha
  set b := W.indicator fun _ ↦ τ with hb
  set o := (U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ) with ho
  have h0 : ∀ v, 0 ≤ a v ∧ 0 ≤ b v ∧ 0 ≤ o v := fun v ↦
    ⟨indicator_nonneg (fun _ _ ↦ by linarith [hτ.2]) v, indicator_nonneg (fun _ _ ↦ hτ.1.le) v,
      indicator_nonneg (fun _ _ ↦ zero_le_one) v⟩
  have ho0 : ∀ v, o v = 0 ↔ v ∈ U ∪ W := fun v ↦ indicator_one_compl_eq_zero_iff
  have hval : ∀ v ∈ U ∪ W, (v ∈ U → b v < a v) ∧ (v ∈ W → a v < b v) := fun v _ ↦
    ⟨fun hv ↦ by simp [ha, hb, hv, disjoint_left.1 hUW hv, hτ.2],
      fun hv ↦ by simp [ha, hb, hv, disjoint_right.1 hUW hv, hτ.1]⟩
  have hneab : ∀ v, o v = 0 → a v ≠ b v := fun v hv ↦ by
    rcases (ho0 v).1 hv with h | h
    · exact ((hval v (.inl h)).1 h).ne'
    · exact ((hval v (.inr h)).2 h).ne
  have hsp : ∀ {w}, ({w} : Finset E) ∈ L₁.faces → w ∈ L.space := fun hw ↦
    hsub.space_eq ▸ L₁.convexHull_subset_space hw (subset_convexHull ℝ _ (by simp))
  have hmemU : ∀ {r : Finset E}, (∀ v ∈ r, o v = 0) → (∃ v ∈ r, b v < a v) → ∃ v ∈ r, v ∈ U :=
    fun hr ⟨v, hv, hlt⟩ ↦ ⟨v, hv, ((ho0 v).1 (hr v hv)).resolve_right fun hW ↦
      hlt.not_gt ((hval v (.inr hW)).2 hW)⟩
  have hmemW : ∀ {r : Finset E}, (∀ v ∈ r, o v = 0) → (∃ v ∈ r, a v < b v) → ∃ v ∈ r, v ∈ W :=
    fun hr ⟨v, hv, hlt⟩ ↦ ⟨v, hv, ((ho0 v).1 (hr v hv)).resolve_left fun hU ↦
      hlt.not_gt ((hval v (.inl hU)).1 hU)⟩
  have hnn₁ : ∀ w, ({w} : Finset E) ∈ L₁.faces →
      0 ≤ vertexMap L a w ∧ 0 ≤ vertexMap L b w ∧ 0 ≤ vertexMap L o w := fun w hw ↦
    ⟨(vertexMap_nonneg_and_eq_zero (fun v ↦ (h0 v).1) (hsp hw)).1,
      (vertexMap_nonneg_and_eq_zero (fun v ↦ (h0 v).2.1) (hsp hw)).1,
      (vertexMap_nonneg_and_eq_zero (fun v ↦ (h0 v).2.2) (hsp hw)).1⟩
  have htie₁' : ∀ r ∈ L₁.faces, (∀ w ∈ r, vertexMap L o w = 0) →
      (∃ w ∈ r, vertexMap L b w < vertexMap L a w) →
      (∃ w ∈ r, vertexMap L a w < vertexMap L b w) →
      vertexMap L₁ (vertexMap L a) (e r) = vertexMap L₁ (vertexMap L b) (e r) :=
    fun r hr h h' h'' ↦ by
      rw [vertexMap_subdivision hsub _ (openFace_subset_space hr (he r hr)),
        vertexMap_subdivision hsub _ (openFace_subset_space hr (he r hr))]
      exact htie₁ r hr h h' h''
  have hposL : ∀ r ∈ L.faces, (∀ v ∈ r, 0 < o v) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsLabelledCentre L (classValues a b o ε) (classLabel a b o) r (d r) := fun r hr h ↦
    eventually_isLabelledCentre_of_pos hr (hd r hr) h
  have hposL₁ : ∀ r ∈ L₁.faces, (∀ v ∈ r, 0 < vertexMap L o v) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsLabelledCentre L₁ (classValues (vertexMap L a) (vertexMap L b) (vertexMap L o) ε)
        (classLabel (vertexMap L a) (vertexMap L b) (vertexMap L o)) r (e r) := fun r hr h ↦
    eventually_isLabelledCentre_of_pos hr (he r hr) h
  obtain ⟨ε, ⟨d₁, hd₁, hlab, hd₁Q, hd₁c⟩, ⟨e₁, he₁, hlab₁, he₁Q, he₁c⟩, hfree, hfree₁⟩ :=
    ((exists_labelledCentres (a := a) (b := b) (o := o) hd (fun v _ ↦ h0 v)
      (fun v _ ↦ hneab v) (fun r hr h h' h'' ↦ htie r hr (fun v hv ↦ (ho0 v).1 (h v hv))
        (hmemU h h') (hmemW h h'')) hL).and <|
    (exists_labelledCentres (a := vertexMap L a) (b := vertexMap L b) (o := vertexMap L o) he
      hnn₁ hne htie₁' hL₁).and <|
    ((eventually_all_finite hL).2 fun r hr ↦ eventually_imp_distrib_left.2 (hposL r hr)).and <|
    (eventually_all_finite hL₁).2 fun r hr ↦ 
      eventually_imp_distrib_left.2 (hposL₁ r hr)).exists
  have hP : classValues (vertexMap L a) (vertexMap L b) (vertexMap L o) ε =
      fun i ↦ vertexMap L (classValues a b o ε i) := by
    funext i
    fin_cases i
    exacts [rfl, rfl, funext fun x ↦ (vertexMap_mul ε⁻¹ o x).symm]
  have hregion : ∀ (V : Set E) (j : Fin 3),
      (∀ v, ({v} : Finset E) ∈ L.faces → (classLabel a b o v = j ↔ v ∈ V)) →
      derivedNhd L d₁ V = derivedNhd L₁ e₁
        {w | classLabel (vertexMap L a) (vertexMap L b) (vertexMap L o) w = j} := by
    intro V j hV
    rw [derivedNhd_congr (V' := {v | classLabel a b o v = j}) fun v hv ↦ (hV v hv).symm,
      derivedNhd_eq_maximisers hd₁ hlab, derivedNhd_eq_maximisers he₁ hlab₁, hP,
      hsub.space_eq]
    ext y
    exact and_congr_right fun hy ↦ forall_congr' fun i ↦ by
      rw [vertexMap_subdivision hsub _ (hsub.space_eq.symm ▸ hy),
        vertexMap_subdivision hsub _ (hsub.space_eq.symm ▸ hy)]
  refine ⟨d₁, e₁, hd₁, he₁, hregion U 0 fun v _ ↦ ?_, hregion W 1 fun v _ ↦ ?_,
    fun r hr h ↦ ?_, fun r hr h ↦ ?_⟩
  · by_cases hU : v ∈ U
    · simp [classLabel, (ho0 v).2 (.inl hU), (hval v (.inl hU)).1 hU, hU]
    · by_cases hW : v ∈ W
      · simp [classLabel, (ho0 v).2 (.inr hW), ((hval v (.inr hW)).2 hW).not_gt, hU]
      · simp [classLabel, ho, hU, hW]
  · by_cases hU : v ∈ U
    · simp [classLabel, (ho0 v).2 (.inl hU), (hval v (.inl hU)).1 hU, disjoint_left.1 hUW hU]
    · by_cases hW : v ∈ W
      · simp [classLabel, (ho0 v).2 (.inr hW), ((hval v (.inr hW)).2 hW).not_gt, hW]
      · simp [classLabel, ho, hU, hW]
  · rcases h with h | h
    · exact hd₁Q r hr fun v hv ↦ (ho0 v).2 (h hv)
    · refine hd₁c r (hfree r hr fun v hv ↦ (h0 v).2.2.lt_of_ne fun h' ↦ ?_)
      exact disjoint_left.1 h hv ((ho0 v).1 h'.symm)
  · exact h.elim (he₁Q r hr) fun h ↦ he₁c r (hfree₁ r hr h)

end Graded

variable [FiniteDimensional ℝ F] {L : SimplicialComplex ℝ E} {L' : SimplicialComplex ℝ F}
  {Φ : E → F} {U W : Set E}

/-- **Exact junctions.**  Changes of centres before and after a bijection make it carry the dual
cells at two sets of non-adjacent vertices onto those of the images. -/
theorem exists_exact (hL : L.faces.Finite) (hL' : L'.faces.Finite) (hc : IsCentreMap L c)
    (hc' : IsCentreMap L' c') (hΦ : IsPiecewiseAffineBijOn Φ L.space L'.space)
    (hUW : Disjoint U W) (hverts : ∀ w ∈ U ∪ W, ({w} : Finset E) ∈ L.faces)
    (hU : ∀ u ∈ U, ∀ v ∈ U, ({u, v} : Finset E) ∈ L.faces → u = v)
    (hW : ∀ u ∈ W, ∀ v ∈ W, ({u, v} : Finset E) ∈ L.faces → u = v)
    (hiso : {t ∈ L'.faces | (t : Set F) ⊆ Φ '' (U ∪ W)} =
      Finset.image Φ '' {t ∈ L.faces | (t : Set E) ⊆ U ∪ W})
    (haff : ∀ t ∈ L.faces, (t : Set E) ⊆ U ∪ W →
      ∃ g : E →ᴬ[ℝ] F, EqOn Φ g (convexHull ℝ (t : Set E)))
    (hcent : ∀ t ∈ L.faces, (t : Set E) ⊆ U ∪ W → c' (t.image Φ) = Φ (c t)) :
    ∃ (g : E → E) (k : F → F), IsPiecewiseAffineBijOn g L.space L.space ∧
      IsPiecewiseAffineBijOn k L'.space L'.space ∧
      (∀ t ∈ L.faces, Disjoint (t : Set E) (U ∪ W) → EqOn g id (convexHull ℝ (t : Set E))) ∧
      (∀ t ∈ L'.faces, Disjoint (t : Set F) (Φ '' (U ∪ W)) →
        EqOn k id (convexHull ℝ (t : Set F))) ∧
      (∀ t ∈ L.faces, (t : Set E) ⊆ U ∪ W → EqOn (k ∘ Φ ∘ g) Φ (convexHull ℝ (t : Set E))) ∧
      ∀ w ∈ U ∪ W, (k ∘ Φ ∘ g) '' dualCell L c {w} = dualCell L' c' {Φ w} := by
  classical
  obtain ⟨L₁, L₁', hL₁, hL₁', hsub, hsub', hfaces, hLaff⟩ := exists_common_subdivisions hL hL' hΦ
  obtain ⟨ψ, -, hψ⟩ := exists_symm_space hL hΦ
  have hinj := hΦ.bijOn.injOn
  have hinv₁ : LeftInvOn ψ Φ L₁.space := hsub.space_eq.symm ▸ hψ.1
  have hvsp : ∀ {t : Finset E} {v}, t ∈ L.faces → v ∈ t → v ∈ L.space := fun ht hv ↦
    L.convexHull_subset_space ht (subset_convexHull ℝ _ hv)
  have hVsp : ∀ v ∈ U ∪ W, v ∈ L.space := fun v hv ↦
    hvsp (hverts v hv) (Finset.mem_singleton_self v)
  have himgU : ∀ {V : Set E}, V ⊆ U ∪ W → ∀ v ∈ L.space, Φ v ∈ Φ '' V → v ∈ V := by
    rintro V hV v hv ⟨z, hz, he⟩
    exact hinj (hVsp z (hV hz)) hv he ▸ hz
  have himg : ∀ t ∈ L.faces, (t : Set E) ⊆ U ∪ W →
      t.image Φ ∈ L'.faces ∧ ((t.image Φ : Finset F) : Set F) ⊆ Φ '' (U ∪ W) := fun t ht htV ↦ by
    have : t.image Φ ∈ {t ∈ L'.faces | (t : Set F) ⊆ Φ '' (U ∪ W)} :=
      hiso ▸ mem_image_of_mem _ ⟨ht, htV⟩
    exact this
  have hUW' : Disjoint (Φ '' U) (Φ '' W) :=
    disjoint_left.2 fun _ ⟨u, hu, he⟩ hw ↦ disjoint_left.1 hUW hu
      (himgU subset_union_right u (hVsp u (.inl hu)) (he ▸ hw))
  -- a level that no fine vertex has
  set θU : E → ℝ := vertexMap L (U.indicator fun _ ↦ (1 : ℝ))
  obtain ⟨τ, hτ, hτΘ⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, τ ∉ θU '' {w | ({w} : Finset E) ∈ L₁.faces} :=
    (Ioo_infinite zero_lt_one).exists_notMem_finite
      ((hL₁.preimage Finset.singleton_injective.injOn).image θU)
  set o := (U ∪ W)ᶜ.indicator fun _ ↦ (1 : ℝ) with ho
  set a := U.indicator fun _ ↦ 1 - τ with ha
  set b := W.indicator fun _ ↦ τ with hb
  set o' := (Φ '' U ∪ Φ '' W)ᶜ.indicator fun _ ↦ (1 : ℝ) with ho'
  set a' := (Φ '' U).indicator fun _ ↦ 1 - τ with ha'
  set b' := (Φ '' W).indicator fun _ ↦ τ with hb'
  have hne : ∀ w, ({w} : Finset E) ∈ L₁.faces → vertexMap L o w = 0 →
      vertexMap L a w ≠ vertexMap L b w := by
    intro w hw h0 he
    obtain ⟨-, -, -, h1, -⟩ := vertexMap_indicator_spec (L := L) (U := U) (W := W)
      (hsub.space_eq ▸ L₁.convexHull_subset_space hw
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self w)))) hUW
    have hA : a = fun v ↦ (1 - τ) * U.indicator (fun _ ↦ (1 : ℝ)) v := by
      funext v; by_cases hv : v ∈ U <;> simp [ha, hv]
    have hB : b = fun v ↦ τ * W.indicator (fun _ ↦ (1 : ℝ)) v := by
      funext v; by_cases hv : v ∈ W <;> simp [hb, hv]
    rw [hA, hB, vertexMap_mul, vertexMap_mul] at he
    rw [← ho, h0, add_zero] at h1
    refine hτΘ ⟨w, hw, ?_⟩
    show θU w = τ
    linear_combination he + τ * h1
  -- the values are carried on the spanned faces, and only there is the third one zero
  have hcarry : ∀ x ∈ L.space, (vertexMap L' o' (Φ x) = 0 ↔ vertexMap L o x = 0) ∧
      (vertexMap L o x = 0 →
        vertexMap L' a' (Φ x) = vertexMap L a x ∧ vertexMap L' b' (Φ x) = vertexMap L b x) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L hx
    have hzero := (vertexMap_indicator_spec (U := U) (W := W) hx hUW).2.2.2.2 s hs hxs
    have hval : (s : Set E) ⊆ U ∪ W → ∀ {P : E → ℝ} {P' : F → ℝ},
        (∀ v ∈ s, P' (Φ v) = P v) → vertexMap L' P' (Φ x) = vertexMap L P x := by
      intro hsV P P' hP
      obtain ⟨φ, hφ⟩ := haff s hs hsV
      obtain ⟨g', hg'⟩ := exists_affine_interpolation (L'.indep (himg s hs hsV).1) P'
      have hxs' := openFace_subset_convexHull s hxs
      have hΦx : Φ x ∈ convexHull ℝ ((s.image Φ : Finset F) : Set F) := by
        obtain ⟨w, hw, hw1, hwx⟩ := hxs
        rw [← hwx, map_sum_smul_of_affineOn hφ (fun v hv ↦ (hw v hv).le) hw1 fun v hv ↦
          subset_convexHull ℝ _ hv]
        exact (convex_convexHull ℝ _).sum_mem (fun v hv ↦ (hw v hv).le) hw1 fun v hv ↦
          subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem Φ hv))
      rw [vertexMap_eq_affine (himg s hs hsV).1 hΦx hg',
        vertexMap_eq_affine hs hxs' (g := g'.comp φ) fun v hv ↦ ?_]
      · exact congrArg g' (hφ hxs')
      · show g' (φ v) = P v
        rw [← hφ (subset_convexHull ℝ _ hv), hg' _ (Finset.mem_image_of_mem Φ hv), hP v hv]
    refine ⟨⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩, fun h0 ↦ ?_⟩
    · obtain ⟨s', hs', hxs'⟩ := exists_face_mem_openFace L' (hΦ.bijOn.mapsTo hx)
      have hs'V : (s' : Set F) ⊆ Φ '' (U ∪ W) := image_union Φ U W ▸
        ((vertexMap_indicator_spec (hΦ.bijOn.mapsTo hx) hUW').2.2.2.2 s' hs' hxs').1 h0
      obtain ⟨t, ⟨ht, htV⟩, rfl⟩ := hiso.subset ⟨hs', hs'V⟩
      obtain ⟨φ, hφ⟩ := haff t ht htV
      obtain ⟨w, hw, hw1, hwx⟩ := hxs'
      have hinjt : InjOn Φ ↑t := hinj.mono fun v hv ↦ hvsp ht hv
      rw [Finset.sum_image hinjt] at hw1 hwx
      have hmem := (convex_convexHull ℝ (t : Set E)).sum_mem
        (fun v hv ↦ (hw _ (Finset.mem_image_of_mem Φ hv)).le) hw1
        fun v hv ↦ subset_convexHull ℝ _ hv
      rw [← map_sum_smul_of_affineOn hφ (fun v hv ↦ (hw _ (Finset.mem_image_of_mem Φ hv)).le) hw1
        fun v hv ↦ subset_convexHull ℝ _ hv] at hwx
      rw [← hinj hx (L.convexHull_subset_space ht hmem) hwx.symm] at hmem
      exact hzero.2 ((Finset.coe_subset.2 (face_subset_of_mem hs ht hxs hmem)).trans htV)
    · rw [hval (hzero.1 h0) (P := o) fun v hv ↦ ?_, h0]
      have hv' := hzero.1 h0 hv
      rw [ho, ho', ← image_union, indicator_one_compl_eq_zero_iff.2 hv',
        indicator_one_compl_eq_zero_iff.2 (mem_image_of_mem Φ hv')]
    · have hVs := hzero.1 h0
      exact ⟨hval hVs fun v hv ↦ by
          rw [ha, ha', indicator_apply, indicator_apply]
          exact if_congr ⟨himgU subset_union_left v (hvsp hs hv), mem_image_of_mem Φ⟩ rfl rfl,
        hval hVs fun v hv ↦ by
          rw [hb, hb', indicator_apply, indicator_apply]
          exact if_congr ⟨himgU subset_union_right v (hvsp hs hv), mem_image_of_mem Φ⟩ rfl rfl⟩
  -- centres at the ties
  obtain ⟨d, hd, hdc, hdtie⟩ := exists_tieCentres hc a b {r | (r : Set E) ⊆ U ∪ W}
  obtain ⟨e₀, he₀⟩ : ∃ e₀, IsCentreMap L₁ e₀ := by
    choose e he using fun s : Finset E ↦ show ∃ z, s ∈ L₁.faces → z ∈ openFace s from
      if hs : s ∈ L₁.faces then
        (openFace_nonempty (L₁.nonempty_of_mem_faces hs)).imp fun z hz _ ↦ hz
      else ⟨0, fun h ↦ absurd h hs⟩
    exact ⟨e, he⟩
  obtain ⟨e, he, -, hetie⟩ := exists_tieCentres he₀ (vertexMap L a) (vertexMap L b) univ
  set e' : Finset F → F := fun r ↦ Φ (e (r.image ψ)) with he'def
  have he' : IsCentreMap L₁' e' := isCentreMap_image he hinv₁ hLaff hfaces
  let d' : Finset F → F := fun r ↦
    if (r : Set F) ⊆ Φ '' (U ∪ W) then Φ (d (r.image ψ)) else c' r
  have hback : ∀ t ∈ L.faces, (t.image Φ).image ψ = t := fun t ht ↦ by
    rw [Finset.image_image]
    exact (Finset.image_congr fun v hv ↦ hψ.1 (hvsp ht hv)).trans Finset.image_id
  have hd'V : ∀ t ∈ L.faces, (t : Set E) ⊆ U ∪ W → d' (t.image Φ) = Φ (d t) := fun t ht htV ↦ by
    simp only [d', if_pos (himg t ht htV).2, hback t ht]
  have hd' : IsCentreMap L' d' := fun r hr ↦ by
    by_cases hrV : (r : Set F) ⊆ Φ '' (U ∪ W)
    · obtain ⟨t, ⟨ht, htV⟩, rfl⟩ := hiso.subset ⟨hr, hrV⟩
      obtain ⟨φ, hφ⟩ := haff t ht htV
      have hts : EqOn Φ φ t := hφ.mono (subset_convexHull ℝ _)
      rw [hd'V t ht htV, hφ (openFace_subset_convexHull t (hd t ht)), Finset.image_congr hts]
      exact apply_mem_openFace_image φ ((hinj.mono fun v hv ↦ hvsp ht hv).congr hts) (hd t ht)
    · simp only [d', if_neg hrV]
      exact hc' r hr
  have hpre : ∀ r ∈ L₁'.faces, r.image ψ ∈ L₁.faces ∧ (r.image ψ).image Φ = r := fun r hr ↦ by
    obtain ⟨q, hq, rfl⟩ := hfaces.subset hr
    have : (q.image Φ).image ψ = q := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun v hv ↦
        hinv₁ (L₁.convexHull_subset_space hq (subset_convexHull ℝ _ hv))).trans Finset.image_id
    rw [this]
    exact ⟨hq, rfl⟩
  have hfine : ∀ {q : Finset E} {w}, q ∈ L₁.faces → w ∈ q → w ∈ L.space := fun hq hw ↦
    hsub.space_eq ▸ L₁.convexHull_subset_space hq (subset_convexHull ℝ _ hw)
  have hpre₀ : ∀ z, ({z} : Finset F) ∈ L₁'.faces → ∃ w ∈ L.space,
      ({w} : Finset E) ∈ L₁.faces ∧ Φ w = z := fun z hz ↦ by
    obtain ⟨hq, hqz⟩ := hpre {z} hz
    rw [Finset.image_singleton] at hq hqz
    exact ⟨ψ z, hfine hq (by simp), hq, by simpa using hqz⟩
  -- centres adapted to the regions, on both sides
  have htieL : ∀ r ∈ L.faces, (r : Set E) ⊆ U ∪ W → (∃ v ∈ r, v ∈ U) → (∃ v ∈ r, v ∈ W) →
      vertexMap L a (d r) = vertexMap L b (d r) := by
    rintro r hr hrV ⟨u, hur, hu⟩ ⟨w, hwr, hw⟩
    exact hdtie r hr hrV ⟨u, hur, by simp [ha, hb, hu, disjoint_left.1 hUW hu, hτ.2]⟩
      ⟨w, hwr, by simp [ha, hb, hw, disjoint_right.1 hUW hw, hτ.1]⟩
  have hzero_of : ∀ r ∈ L₁.faces, (∀ w ∈ r, vertexMap L o w = 0) →
      vertexMap L o (e r) = 0 := fun r hr h ↦ by
    rw [← vertexMap_subdivision hsub o (openFace_subset_space hr (he r hr)),
      vertexMap_eq_sum hr (openFace_subset_convexHull r (he r hr))]
    exact Finset.sum_eq_zero fun w hw ↦ by rw [h w hw, smul_zero]
  have htie₁ : ∀ r ∈ L₁.faces, (∀ w ∈ r, vertexMap L o w = 0) →
      (∃ w ∈ r, vertexMap L b w < vertexMap L a w) →
      (∃ w ∈ r, vertexMap L a w < vertexMap L b w) →
      vertexMap L a (e r) = vertexMap L b (e r) := fun r hr _ h h' ↦ by
    have := hetie r hr (mem_univ r) h h'
    rwa [vertexMap_subdivision hsub _ (openFace_subset_space hr (he r hr)),
      vertexMap_subdivision hsub _ (openFace_subset_space hr (he r hr))] at this
  have htieL' : ∀ r ∈ L'.faces, (r : Set F) ⊆ Φ '' U ∪ Φ '' W → (∃ v ∈ r, v ∈ Φ '' U) →
      (∃ v ∈ r, v ∈ Φ '' W) → vertexMap L' a' (d' r) = vertexMap L' b' (d' r) := by
    intro r hr hrV
    obtain ⟨t, ⟨ht, htV⟩, rfl⟩ := hiso.subset ⟨hr, (image_union Φ U W).symm ▸ hrV⟩
    simp only [Finset.exists_mem_image]
    rintro ⟨u, hut, hu⟩ ⟨w, hwt, hw⟩
    have hdt := hd t ht
    have h0 : vertexMap L o (d t) = 0 :=
      ((vertexMap_indicator_spec (openFace_subset_space ht hdt) hUW).2.2.2.2 t ht hdt).2 htV
    obtain ⟨h₁, h₂⟩ := (hcarry _ (openFace_subset_space ht hdt)).2 h0
    rw [hd'V t ht htV, h₁, h₂]
    exact htieL t ht htV ⟨u, hut, himgU subset_union_left u (hvsp ht hut) hu⟩
      ⟨w, hwt, himgU subset_union_right w (hvsp ht hwt) hw⟩
  have htie₁' : ∀ r ∈ L₁'.faces, (∀ z ∈ r, vertexMap L' o' z = 0) →
      (∃ z ∈ r, vertexMap L' b' z < vertexMap L' a' z) →
      (∃ z ∈ r, vertexMap L' a' z < vertexMap L' b' z) →
      vertexMap L' a' (e' r) = vertexMap L' b' (e' r) := by
    intro r hr h0 h h'
    obtain ⟨hq, hqr⟩ := hpre r hr
    obtain ⟨q, hqdef⟩ : ∃ q, r.image ψ = q := ⟨_, rfl⟩
    rw [hqdef] at hq hqr
    rw [← hqr] at h0 h h'
    simp only [Finset.forall_mem_image] at h0
    simp only [Finset.exists_mem_image] at h h'
    obtain ⟨u, hu, hu'⟩ := h
    obtain ⟨w, hw, hw'⟩ := h'
    have h0' : ∀ z ∈ q, vertexMap L o z = 0 := fun z hz ↦
      (hcarry z (hfine hq hz)).1.1 (h0 hz)
    obtain ⟨u₁, u₂⟩ := (hcarry u (hfine hq hu)).2 (h0' u hu)
    obtain ⟨w₁, w₂⟩ := (hcarry w (hfine hq hw)).2 (h0' w hw)
    obtain ⟨r₁, r₂⟩ := (hcarry _ (hsub.space_eq ▸ openFace_subset_space hq (he _ hq))).2
      (hzero_of _ hq h0')
    show vertexMap L' a' (Φ _) = vertexMap L' b' (Φ _)
    rw [hqdef, r₁, r₂]
    exact htie₁ _ hq h0' ⟨u, hu, u₁ ▸ u₂ ▸ hu'⟩ ⟨w, hw, w₁ ▸ w₂ ▸ hw'⟩
  have hne' : ∀ z, ({z} : Finset F) ∈ L₁'.faces → vertexMap L' o' z = 0 →
      vertexMap L' a' z ≠ vertexMap L' b' z := fun z hz h0 ↦ by
    obtain ⟨w, hw, hwL, rfl⟩ := hpre₀ z hz
    obtain ⟨h₁, h₂⟩ := (hcarry w hw).2 ((hcarry w hw).1.1 h0)
    rw [h₁, h₂]
    exact hne w hwL ((hcarry w hw).1.1 h0)
  obtain ⟨d₁, e₁, hd₁, he₁, hregU, hregW, hd₁d, he₁e⟩ :=
    exists_graded hL hL₁ hsub hd he hUW hτ hne htieL htie₁
  obtain ⟨d₁', e₁', hd₁', he₁', hregU', hregW', hd₁d', he₁e'⟩ :=
    exists_graded hL' hL₁' hsub' hd' he' hUW' hτ hne' htieL' htie₁'
  set e₂ : Finset F → F := fun r ↦ Φ (e₁ (r.image ψ)) with he₂def
  have he₂ : IsCentreMap L₁' e₂ := isCentreMap_image he₁ hinv₁ hLaff hfaces
  obtain ⟨g, hg, hgcell, hglin⟩ := exists_bijOn_centres_linear hL hc hd₁
  obtain ⟨m, hm, hmcell, hmlin⟩ := exists_bijOn_centres_linear hL₁' he₂ he₁'
  obtain ⟨k, hk, hkcell, hklin⟩ := exists_bijOn_centres_linear hL' hd₁' hc'
  rw [hsub'.space_eq] at hm
  -- nothing fine is moved where the third function vanishes or is positive throughout
  have hmid : ∀ t ∈ L'.faces, ((t : Set F) ⊆ Φ '' (U ∪ W) ∨
      Disjoint (t : Set F) (Φ '' (U ∪ W))) → EqOn m id (convexHull ℝ (t : Set F)) := by
    intro t ht hcase y hy
    obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace L₁'
      (hsub'.space_eq.symm ▸ L'.convexHull_subset_space ht hy : y ∈ L₁'.space)
    obtain ⟨s, hs, hus⟩ := hsub'.exists_openFace_subset hu
    have hst : s ⊆ t := face_subset_of_mem hs ht (hus hyu) hy
    refine eqOn_id_of_linear he₂ hmlin hu (fun r hr hru ↦ ?_) (openFace_subset_convexHull u hyu)
    obtain ⟨hq, hqr⟩ := hpre r hr
    have hsign : ∀ z ∈ r, z ∈ L'.space ∧
        ((t : Set F) ⊆ Φ '' (U ∪ W) → vertexMap L' o' z = 0) ∧
        (Disjoint (t : Set F) (Φ '' (U ∪ W)) → 0 < vertexMap L' o' z) := by
      intro z hz
      have hzt : z ∈ convexHull ℝ (t : Set F) := convexHull_mono (Finset.coe_subset.2 hst)
        (convexHull_subset_of_openFace_subset hus (subset_convexHull ℝ _ (hru hz)))
      have hz' := L'.convexHull_subset_space ht hzt
      obtain ⟨p, hp, hzp⟩ := exists_face_mem_openFace L' hz'
      have hpt := Finset.coe_subset.2 (face_subset_of_mem hp ht hzp hzt)
      have hspec := vertexMap_indicator_spec (U := Φ '' U) (W := Φ '' W) hz' hUW'
      refine ⟨hz', fun h ↦ (hspec.2.2.2.2 p hp hzp).2 (image_union Φ U W ▸ hpt.trans h),
        fun h ↦ hspec.2.2.1.lt_of_ne fun h0 ↦ ?_⟩
      obtain ⟨v, hv⟩ := L'.nonempty_of_mem_faces hp
      exact disjoint_left.1 h (hpt hv)
        ((image_union Φ U W).symm ▸ (hspec.2.2.2.2 p hp hzp).1 h0.symm hv)
    show Φ (e₁ (r.image ψ)) = e₁' r
    rcases hcase with h | h
    · rw [he₁e _ hq (.inl fun w hw ↦ (hcarry w (hfine hq hw)).1.1
        ((hsign _ (hqr ▸ Finset.mem_image_of_mem Φ hw)).2.1 h)),
        he₁e' r hr (.inl fun z hz ↦ (hsign z hz).2.1 h)]
    · rw [he₁e _ hq (.inr fun w hw ↦ ?_), he₁e' r hr (.inr fun z hz ↦ (hsign z hz).2.2 h)]
      refine ((vertexMap_indicator_spec (hfine hq hw) hUW).2.2.1).lt_of_ne fun h0 ↦ ?_
      exact ((hsign _ (hqr ▸ Finset.mem_image_of_mem Φ hw)).2.2 h).ne'
        ((hcarry w (hfine hq hw)).1.2 h0.symm)
  have hQ : ∀ t ∈ L.faces, (t : Set E) ⊆ U ∪ W →
      EqOn ((k ∘ m) ∘ Φ ∘ g) Φ (convexHull ℝ (t : Set E)) := by
    intro t ht htV x hxt
    have hmem : x ∈ chainSet L c {r | r ⊆ t} := by
      rw [chainSet_eq_biUnion (S := {r | r ⊆ t}) hc fun r hr q hq _ ↦ hq.trans hr]
      exact mem_biUnion (x := t) (show t ∈ {r ∈ L.faces | r ∈ {r | r ⊆ t}} from
        ⟨ht, Finset.Subset.refl t⟩) hxt
    obtain ⟨C, l, hC, hCt, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc hmem
    obtain ⟨φ, hφ⟩ := haff t ht htV
    have hrV : ∀ r ∈ C, (r : Set E) ⊆ U ∪ W := fun r hr ↦
      (Finset.coe_subset.2 (hCt hr)).trans htV
    have hin : ∀ {c₀ : Finset E → E}, IsCentreMap L c₀ → ∀ r ∈ C,
        c₀ r ∈ convexHull ℝ (t : Set E) := fun hc₀ r hr ↦
      convexHull_mono (Finset.coe_subset.2 (hCt hr))
        (openFace_subset_convexHull r (hc₀ r (hC.1 r hr)))
    simp only [Function.comp_apply]
    rw [hglin C hC l (fun r _ ↦ hl r) hl1,
      map_sum_smul_of_affineOn hφ (fun r _ ↦ hl r) hl1 (hin hd₁),
      hmid _ (himg t ht htV).1 (.inl (himg t ht htV).2) ((convex_convexHull ℝ _).sum_mem
        (fun r _ ↦ hl r) hl1 fun r hr ↦ ?_), id,
      map_sum_smul_of_affineOn hφ (fun r _ ↦ hl r) hl1 (hin hc)]
    swap
    · obtain ⟨w, hw, hw1, hwr⟩ := Finset.mem_convexHull'.1 (hin hd₁ r hr)
      rw [← hwr, map_sum_smul_of_affineOn hφ hw hw1 fun v hv ↦ subset_convexHull ℝ _ hv]
      exact (convex_convexHull ℝ _).sum_mem hw hw1 fun v hv ↦
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem Φ hv))
    have hinjC : InjOn (Finset.image Φ) ↑C := fun r hr q hq h ↦ by
      rw [← hback r (hC.1 r hr), h, hback q (hC.1 q hq)]
    have hC' : IsFaceChain L' (C.image (Finset.image Φ)) := by
      refine ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
      · exact fun r hr ↦ (himg r (hC.1 r hr) (hrV r hr)).1
      · exact fun r hr q hq ↦ (hC.2 r hr q hq).imp Finset.image_subset_image
          Finset.image_subset_image
    let l' : Finset F → ℝ := fun p ↦ l (invFunOn (Finset.image Φ) ↑C p)
    have hl' : ∀ r ∈ C, l' (r.image Φ) = l r := fun r hr ↦
      congrArg l (hinjC.leftInvOn_invFunOn hr)
    have hd₁' : ∀ r ∈ C, d₁' (r.image Φ) = Φ (d₁ r) := fun r hr ↦ by
      obtain ⟨h₁, h₂⟩ := himg r (hC.1 r hr) (hrV r hr)
      rw [hd₁d' _ h₁ (.inl (image_union Φ U W ▸ h₂)), hd₁d r (hC.1 r hr) (.inl (hrV r hr)),
        hd'V r (hC.1 r hr) (hrV r hr)]
    have hlk := hklin _ hC' l' (fun p _ ↦ hl _) (by
      rw [Finset.sum_image hinjC, Finset.sum_congr rfl hl', hl1])
    rw [Finset.sum_image hinjC, Finset.sum_image hinjC,
      Finset.sum_congr rfl fun r hr ↦ by rw [hl' r hr, hd₁' r hr]] at hlk
    rw [hlk]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [hl' r hr, hcent r (hC.1 r hr) (hrV r hr)]
  refine ⟨g, k ∘ m, hg, hk.comp hm, fun t ht hfr ↦ eqOn_id_of_linear hc hglin ht
    fun r hr hrt ↦ ?_, fun t ht hfr y hy ↦ ?_, hQ, ?_⟩
  · have hdis : Disjoint (r : Set E) (U ∪ W) := hfr.mono_left (Finset.coe_subset.2 hrt)
    rw [hd₁d r hr (.inr hdis), hdc r fun h ↦ ?_]
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hr
    exact disjoint_left.1 hdis hv (h hv)
  · rw [Function.comp_apply, hmid t ht (.inr hfr) hy]
    refine eqOn_id_of_linear hd₁' hklin ht (fun r hr hrt ↦ ?_) hy
    have hdis : Disjoint (r : Set F) (Φ '' (U ∪ W)) :=
      hfr.mono_left (Finset.coe_subset.2 hrt)
    obtain ⟨v, hv⟩ := L'.nonempty_of_mem_faces hr
    rw [hd₁d' r hr (.inr (image_union Φ U W ▸ hdis))]
    exact if_neg fun h ↦ disjoint_left.1 hdis hv (h hv)
  -- the regions, hence the cells
  have hHv : ∀ v ∈ U ∪ W, ((k ∘ m) ∘ Φ ∘ g) v = Φ v := fun v hv ↦
    hQ {v} (hverts v hv) (by simpa using hv) (by simp)
  have hlab : ∀ z, ({z} : Finset F) ∈ L₁'.faces → ∀ j,
      (classLabel (vertexMap L' a') (vertexMap L' b') (vertexMap L' o') z = j ↔
        ∃ w ∈ {w | classLabel (vertexMap L a) (vertexMap L b) (vertexMap L o) w = j},
          ({w} : Finset E) ∈ L₁.faces ∧ Φ w = z) := by
    intro z hz j
    obtain ⟨w, hw, hwL, rfl⟩ := hpre₀ z hz
    have he : classLabel (vertexMap L' a') (vertexMap L' b') (vertexMap L' o') (Φ w) =
        classLabel (vertexMap L a) (vertexMap L b) (vertexMap L o) w := by
      have hnn : 0 ≤ vertexMap L o w :=
        (vertexMap_indicator_spec (U := U) (W := W) hw hUW).2.2.1
      have hnn' : 0 ≤ vertexMap L' o' (Φ w) := (vertexMap_indicator_spec (U := Φ '' U)
        (W := Φ '' W) (hΦ.bijOn.mapsTo hw) hUW').2.2.1
      rcases hnn.eq_or_lt with h | h
      · obtain ⟨h₁, h₂⟩ := (hcarry w hw).2 h.symm
        simp only [classLabel, h₁, h₂, (hcarry w hw).1.2 h.symm]
        rw [show vertexMap L o w = 0 from h.symm]
      · simp only [classLabel, if_pos h, if_pos (hnn'.lt_of_ne fun h' ↦
          h.ne' ((hcarry w hw).1.1 h'.symm))]
    refine ⟨fun h ↦ ⟨w, he.symm.trans h, hwL, rfl⟩, fun ⟨v, hv, hvL, hvw⟩ ↦ ?_⟩
    rw [he, hinj hw (hfine hvL (by simp)) hvw.symm]
    exact hv
  have hchain : ∀ (V : Set E) (V' : Set F) (j : Fin 3), V ⊆ U ∪ W → V' = Φ '' V →
      derivedNhd L d₁ V = derivedNhd L₁ e₁
        {w | classLabel (vertexMap L a) (vertexMap L b) (vertexMap L o) w = j} →
      derivedNhd L' d₁' V' = derivedNhd L₁' e₁'
        {w | classLabel (vertexMap L' a') (vertexMap L' b') (vertexMap L' o') w = j} →
      ((k ∘ m) ∘ Φ ∘ g) '' derivedNhd L c V =
        derivedNhd L' c' (((k ∘ m) ∘ Φ ∘ g) '' V) := by
    intro V V' j hV hV' hreg hreg'
    rw [show ((k ∘ m) ∘ Φ ∘ g) '' V = V' from hV' ▸ image_congr fun v hv ↦ hHv v (hV hv),
      image_comp, image_comp, image_comp,
      image_derivedNhd (p := id) (fun v hv ↦ hgcell _ hv) (fun _ hv ↦ hv) (V' := V)
        (fun _ hw ↦ exists_eq_id hw), hreg,
      image_derivedNhd (T' := L₁') (c' := e₂) (p := Φ)
        (V' := {w | classLabel (vertexMap L' a') (vertexMap L' b') (vertexMap L' o') w = j})
        (fun v hv ↦ by
          rw [image_dualCell_of_affineOn he₁ hinv₁ hLaff hfaces hv, Finset.image_singleton])
        (fun v hv ↦ by
          rw [hfaces]
          exact ⟨{v}, hv, Finset.image_singleton ..⟩) (fun z hz ↦ hlab z hz j),
      image_derivedNhd (p := id) (fun v hv ↦ hmcell _ hv) (fun _ hv ↦ hv)
        (fun _ hw ↦ exists_eq_id hw), ← hreg',
      image_derivedNhd (p := id) (fun v hv ↦ hkcell _ hv) (fun _ hv ↦ hv)
        (fun _ hw ↦ exists_eq_id hw)]
  have hcont : ContinuousOn ((k ∘ m) ∘ Φ ∘ g) L.space :=
    ((hk.comp hm).comp (hΦ.comp hg)).isPiecewiseAffineOn.1
  have hcells : ∀ (V : Set E), V ⊆ U ∪ W →
      (∀ u ∈ V, ∀ v ∈ V, ({u, v} : Finset E) ∈ L.faces → u = v) →
      ((k ∘ m) ∘ Φ ∘ g) '' derivedNhd L c V = derivedNhd L' c' (((k ∘ m) ∘ Φ ∘ g) '' V) →
      ∀ w ∈ V, ((k ∘ m) ∘ Φ ∘ g) '' dualCell L c {w} = dualCell L' c' {Φ w} := by
    intro V hV hsep hN w hw
    rw [← hHv w (hV hw)]
    refine image_dualCell_of_derivedNhd hL' hc hc' (fun v hv ↦ hverts v (hV hv))
      (fun v hv ↦ ?_) hcont hN (fun u hu v hv hne huv ↦ hne ?_) hw
    · rw [hHv v (hV hv)]
      simpa using (himg {v} (hverts v (hV hv)) (by simpa using hV hv)).1
    rw [hHv u (hV hu), hHv v (hV hv)] at huv
    obtain ⟨t, ⟨ht, -⟩, hte⟩ := hiso.subset ⟨huv, fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      exacts [mem_image_of_mem Φ (hV hu), mem_image_of_mem Φ (hV hv)]⟩
    have hin : ∀ x ∈ U ∪ W, Φ x ∈ ({Φ u, Φ v} : Finset F) → x ∈ t := fun x hx hxuv ↦ by
      rw [← hte] at hxuv
      obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hxuv
      exact hinj (hvsp ht hz) (hVsp x hx) hze ▸ hz
    exact hsep u hu v hv (L.down_closed ht (Finset.insert_subset (hin u (hV hu) (by simp))
      (Finset.singleton_subset_iff.2 (hin v (hV hv) (by simp)))) (Finset.insert_nonempty _ _))
  rintro w (hw | hw)
  · exact hcells U subset_union_left hU (hchain U _ 0 subset_union_left rfl hregU hregU') w hw
  · exact hcells W subset_union_right hW (hchain W _ 1 subset_union_right rfl hregW hregW') w hw

end HandleCalculus
