/-
Isotopies fixing marked vertices made to keep their cells.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.DiscCones
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.CubeSphere

/-!
# Straightening

Let a bijection of a polyhedron fix marked vertices, keep their dual cells and be isotopic to the
identity fixing these vertices.  Then a bijection of the prism, the identity at the bottom and the
given one at the top, fixes the marked lines and keeps the prisms over the cells.

The top is first made linear on the radii of the cells, so that it keeps all levels of the
function of the marked vertices in them.  At a level close to the maximum the isotopy then
carries the superlevel set onto one that a change of centres brings back without moving the ends,
and a change of centres in the prism carries this level to the one of the cells.

## Main results

* `HandleCalculus.exists_straightened`: the bijection.
-/

noncomputable section

open Set Function Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.MarkedSphere
open Canon.GluingSpines (chainSet fullSet exists_common_subdivisions)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A function affine on a face that takes a bound of its values at an inner point takes it on
the whole face. -/
theorem eq_on_face_of_openFace_eq {f : E → ℝ} {m : ℝ} {t : Finset E}
    {a : E →ᴬ[ℝ] ℝ} (ha : EqOn f a (convexHull ℝ (t : Set E)))
    (hle : ∀ v ∈ t, f v ≤ m) {y : E} (hy : y ∈ openFace t) (hfy : f y = m) :
    ∀ z ∈ convexHull ℝ (t : Set E), f z = m := by
  obtain ⟨w, hw, hw1, hwy⟩ := hy
  have hall : ∀ v ∈ t, f v = m := fun v hv ↦ (hle v hv).antisymm <| not_lt.1 fun hlt ↦ by
    have hy' : y ∈ convexHull ℝ (t : Set E) :=
      openFace_subset_convexHull t ⟨w, hw, hw1, hwy⟩
    rw [ha hy', ← hwy, affine_sum_smul a hw1] at hfy
    have : ∑ z ∈ t, w z • a z < ∑ z ∈ t, w z * m := Finset.sum_lt_sum
      (fun z hz ↦ mul_le_mul_of_nonneg_left
        (ha (subset_convexHull ℝ _ hz) ▸ hle z hz) (hw z hz).le)
      ⟨v, hv, mul_lt_mul_of_pos_left (ha (subset_convexHull ℝ _ hv) ▸ hlt) (hw v hv)⟩
    rw [hfy, ← Finset.sum_mul, hw1, one_mul] at this
    exact lt_irrefl _ this
  intro z hz
  obtain ⟨u, hu, hu1, huz⟩ := Finset.mem_convexHull'.1 hz
  rw [ha hz, ← huz, affine_sum_smul a hu1, Finset.sum_congr rfl fun v hv ↦ by
    rw [← ha (subset_convexHull ℝ _ hv), hall v hv], ← Finset.sum_smul, hu1, one_smul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Disjoint preconnected sets are each kept by a map that keeps their union and a point of
each. -/
theorem image_eq_of_disjoint {ι : Type*} [Finite ι] {D : ι → Set E} {g : E → E}
    (hcl : ∀ i, IsClosed (D i)) (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hconn : ∀ i, IsPreconnected (D i)) (hcont : ∀ i, ContinuousOn g (D i))
    (hU : g '' (⋃ i, D i) = ⋃ i, D i) (hpt : ∀ i, ∃ x ∈ D i, g x = x) (i : ι) :
    g '' D i = D i := by
  have hsub : ∀ j, g '' D j ⊆ D j := fun j ↦ by
    obtain ⟨x, hx, hgx⟩ := hpt j
    have hcover : g '' D j ⊆ D j ∪ ⋃ k ∈ {k | k ≠ j}, D k := by
      refine (image_mono (subset_iUnion D j)).trans (hU.subset.trans (iUnion_subset fun k ↦ ?_))
      rcases eq_or_ne k j with rfl | h
      · exact subset_union_left
      · exact subset_union_of_subset_right (subset_biUnion_of_mem (u := D) h) _
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 ((hconn j).image g (hcont j)) _ _
      (hcl j) ((Set.toFinite _).isClosed_biUnion fun k _ ↦ hcl k) hcover) ?_).resolve_right
      fun h ↦ ?_
    · rw [(disjoint_iUnion₂_right.2 fun k (hk : k ∈ {k | k ≠ j}) ↦ hdisj j k (Ne.symm hk)).inter_eq,
        inter_empty]
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (h ⟨x, hx, hgx⟩)
      exact disjoint_left.1 (hdisj j k (Ne.symm hk)) hx hxk
  refine (hsub i).antisymm fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hU.superset (mem_iUnion.2 ⟨i, hy⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain rfl : j = i := by
    by_contra h
    exact disjoint_left.1 (hdisj j i h) (hsub j (mem_image_of_mem g hj)) hy
  exact mem_image_of_mem g hj

variable {L : SimplicialComplex ℝ E} {c : Finset E → E} {P : Set E} {ψ : E → E}

/-- Straightening, with the centres of the mixed faces at one half. -/
theorem exists_straightened_level (hL : L.faces.Finite) (hc : IsCentreMap L c)
    (hP : ∀ p ∈ P, ({p} : Finset E) ∈ L.faces)
    (hsep : ∀ u ∈ P, ∀ v ∈ P, ({u, v} : Finset E) ∈ L.faces → u = v)
    (hne : ∀ p ∈ P, (upperLink L c hc {p}).space.Nonempty)
    (hlev : ∀ r ∈ L.faces, (∃ a ∈ r, a ∈ P) → (∃ b ∈ r, b ∉ P) →
      vertexMap L (setValue P) (c r) = 1 / 2)
    (hψ : IsPiecewiseAffineBijOn ψ L.space L.space)
    (hψD : ∀ p ∈ P, ψ '' dualCell L c {p} = dualCell L c {p})
    (hiso : IsotopicToId L.space P ψ) :
    ∃ H : E × ℝ → E × ℝ,
      IsPiecewiseAffineBijOn H (L.space ×ˢ Icc (0 : ℝ) 1) (L.space ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ L.space, H (x, 0) = (x, 0) ∧ H (x, 1) = (ψ x, 1)) ∧
      (∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, H (p, t) = (p, t)) ∧
      ∀ p ∈ P, H '' (dualCell L c {p} ×ˢ Icc (0 : ℝ) 1) = dualCell L c {p} ×ˢ Icc (0 : ℝ) 1 := by
  classical
  set S := L.space with hS
  set ρ := vertexMap L (setValue P) with hρdef
  have h01 : ((0 : ℝ) ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hPS : ∀ p ∈ P, p ∈ S := fun p hp ↦
    L.convexHull_subset_space (hP p hp) (subset_convexHull ℝ _ (by simp))
  have hψP : ∀ p ∈ P, ψ p = p := fun p hp ↦ hiso.eq_self hp (hPS p hp)
  have hfull : fullSet L P = P := by
    refine Subset.antisymm (iUnion₂_subset fun s hs ↦ ?_) fun p hp ↦
      mem_iUnion₂.2 ⟨{p}, ⟨hP p hp, by simpa using hp⟩, by simp⟩
    obtain ⟨a, ha⟩ := L.nonempty_of_mem_faces hs.1
    have hsa : s = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb ↦
      hsep b (hs.2 hb) a (hs.2 ha) (L.down_closed hs.1
        (Finset.insert_subset hb (Finset.singleton_subset_iff.2 ha)) (Finset.insert_nonempty _ _))⟩
    simpa [hsa] using hs.2 ha
  have hρ1 : ∀ x ∈ S, (ρ x = 1 ↔ x ∈ P) ∧ ρ x ≤ 1 := fun x hx ↦
    ⟨vertexMap_setValue_eq_one_iff hfull hx, vertexMap_setValue_le_one hx⟩
  have hval : ∀ v : E, setValue P v = 0 ∨ setValue P v = 1 := fun v ↦ by
    unfold setValue; split_ifs <;> simp
  have hlev' : ∀ r ∈ L.faces, (∃ a ∈ r, 1 / 2 < setValue P a) → (∃ b ∈ r, setValue P b < 1 / 2) →
      vertexMap L (setValue P) (c r) = 1 / 2 := by
    rintro r hr ⟨a, ha, haP⟩ ⟨b, hb, hbP⟩
    refine hlev r hr ⟨a, ha, ?_⟩ ⟨b, hb, fun h ↦ ?_⟩
    · by_contra h
      simp [setValue, h] at haP
      linarith
    · simp [setValue, h] at hbP
      linarith
  have hne' : ∀ v, ({v} : Finset E) ∈ L.faces → setValue P v ≠ 1 / 2 := fun v _ h ↦ by
    rcases hval v with h' | h' <;> rw [h'] at h <;> norm_num at h
  have hDrho : derivedNhd L c P = {y ∈ S | 1 / 2 ≤ ρ y} := by
    rw [← derivedNhd_eq_superlevel hc hne' hlev']
    exact derivedNhd_congr fun v _ ↦ by
      by_cases h : v ∈ P <;> simp [setValue, h]
      norm_num
  have hRrho : derivedNhd L c Pᶜ = {y ∈ S | ρ y ≤ 1 / 2} := by
    rw [← derivedNhd_eq_sublevel hc hne' hlev']
    exact derivedNhd_congr fun v _ ↦ by
      by_cases h : v ∈ P <;> simp [setValue, h]
      norm_num
  -- the closure of the outside
  have hclos : closure (S \ derivedNhd L c P) = derivedNhd L c Pᶜ := by
    refine Subset.antisymm (closure_minimal (fun x hx ↦ ?_)
      (Canon.GluingSpines.isCompact_of_isCompactPolyhedron
        (isCompactPolyhedron_derivedNhd hL)).isClosed) fun y hy ↦ ?_
    · rw [hDrho] at hx
      rw [hRrho]
      exact ⟨hx.1, le_of_not_ge fun h ↦ hx.2 ⟨hx.1, h⟩⟩
    rw [hRrho] at hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy.1
    obtain ⟨q, hq, hqP⟩ : ∃ q ∈ t, q ∉ P := by
      by_contra! h
      have : ρ y = 1 := (hρ1 y hy.1).1.2 (hfull ▸ mem_iUnion₂.2 ⟨t, ⟨ht, h⟩, hyt⟩)
      linarith [hy.2]
    obtain ⟨g, hg⟩ := exists_affine_interpolation (L.indep ht) (setValue P)
    have hqt := subset_convexHull ℝ (t : Set E) hq
    have htend : Tendsto (fun s : ℝ ↦ y + s • (q - y)) (𝓝[>] 0) (𝓝 y) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 y
        (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have hmem := (convex_convexHull ℝ (t : Set E)).add_smul_sub_mem hyt hqt ⟨hs.1.le, hs.2.le⟩
    have hcombo := Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] ℝ)) (x := y) (y := q)
      (show (1 - s) + s = 1 by ring)
    simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at hcombo
    have hlt : ρ (y + s • (q - y)) < 1 / 2 := by
      rw [hρdef, vertexMap_eq_affine ht hmem hg,
        show y + s • (q - y) = (1 - s) • y + s • q by module, hcombo, hg q hq,
        ← vertexMap_eq_affine ht hyt hg]
      simp only [setValue, hqP, if_false, mul_zero, add_zero]
      nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 hs.2.le)]
    exact ⟨L.convexHull_subset_space ht hmem, fun h ↦ by
      rw [hDrho] at h
      linarith [h.2]⟩
  -- the bases are kept
  have hunion : ∀ {g : E → E}, (∀ p ∈ P, g '' dualCell L c {p} = dualCell L c {p}) →
      g '' derivedNhd L c P = derivedNhd L c P := fun h ↦ by
    rw [derivedNhd, image_iUnion₂]
    exact iUnion₂_congr h
  have hψR : ψ '' derivedNhd L c Pᶜ = derivedNhd L c Pᶜ := by
    have hScpt : IsCompact S := (isConvexUnion_space hL).isCompact
    have himg : ψ '' (S \ derivedNhd L c P) = S \ derivedNhd L c P := by
      rw [hψ.bijOn.injOn.image_sdiff_subset (derivedNhd_subset_space hc), hψ.bijOn.image_eq,
        hunion hψD]
    rw [← hclos]
    refine Subset.antisymm ?_ ?_
    · refine ((hψ.isPiecewiseAffineOn.1.mono ?_).image_closure).trans (closure_mono himg.subset)
      exact closure_minimal sdiff_subset hScpt.isClosed
    · have hcpt : IsCompact (closure (S \ derivedNhd L c P)) :=
        hScpt.of_isClosed_subset isClosed_closure (closure_minimal sdiff_subset hScpt.isClosed)
      exact closure_minimal (himg.symm.subset.trans (image_mono subset_closure))
        (hcpt.image_of_continuousOn (hψ.isPiecewiseAffineOn.1.mono
          (closure_minimal sdiff_subset hScpt.isClosed))).isClosed
  have hbase : ∀ p ∈ P, (upperLink L c hc {p}).space = dualCell L c {p} ∩ derivedNhd L c Pᶜ := by
    intro p hp
    refine Subset.antisymm (fun y hy ↦ ⟨space_upperLink_subset hy, ?_⟩) ?_
    · rw [hRrho]
      refine ⟨dualCell_subset_space hc (space_upperLink_subset hy), ?_⟩
      have := vertexMap_radius hc hsep hlev hp hy (u := 1) (by simp)
      simp only [one_smul, add_sub_cancel] at this
      rw [hρdef, this]
      norm_num
    · rintro y ⟨hy, hyR⟩
      obtain ⟨C, hC, -, ⟨q, hq, hCq⟩, hyC⟩ := mem_derivedNhd.1 hyR
      have hy' : y ∈ chainSet L c {r | {p} ⊆ r} ∩ chainSet L c {r | q ∈ r} :=
        ⟨dualCell_eq_chainSet.subset hy, mem_iUnion₂.2 ⟨C, ⟨hC, hCq⟩, hyC⟩⟩
      rw [chainSet_inter hc] at hy'
      rw [space_upperLink hc]
      refine chainSet_mono (fun r hr ↦ ?_) hy'
      refine (show ({p} : Finset E) ⊆ r from hr.1).ssubset_of_ne fun h ↦ hq ?_
      have hqr : q ∈ r := hr.2
      rw [← h, Finset.mem_singleton] at hqr
      exact hqr ▸ hp
  have hψB : ∀ p ∈ P, ψ '' (upperLink L c hc {p}).space = (upperLink L c hc {p}).space := by
    intro p hp
    rw [hbase p hp, hψ.bijOn.injOn.image_inter (dualCell_subset_space hc)
      (derivedNhd_subset_space hc), hψD p hp, hψR]
  -- the top made linear on the radii
  obtain ⟨H₁, hH₁, hH₁top, hH₁P, hH₁lev⟩ :=
    exists_conedFamily hL hc hP hsep hne hlev hψ hψP hψD hψB
  set χ : E → E := fun x ↦ H₁ (x, 0) with hχdef
  have hχ : IsPiecewiseAffineBijOn χ S S := hH₁.isPiecewiseAffineBijOn_level h01.1
  have hχP : ∀ p ∈ P, χ p = p := fun p hp ↦ (hH₁P p hp 0 h01.1).1
  have hχD : χ '' derivedNhd L c P = derivedNhd L c P := hunion fun p hp ↦ (hH₁P p hp 0 h01.1).2
  obtain ⟨χ', hχ', hχinv⟩ := (isConvexUnion_space hL).exists_inverse hχ
  have hχ'S : ∀ x ∈ S, χ' x ∈ S ∧ χ (χ' x) = x := fun x hx ↦
    ⟨hχ'.bijOn.mapsTo hx, hχinv.2 hx⟩
  have hχiso : IsotopicToId S P χ := by
    obtain ⟨ψ', hψ', hψinv⟩ := (isConvexUnion_space hL).exists_inverse hψ
    have hrev := hH₁.reparam (a := 1) (b := 0) h01.2 h01.1
    have h0 := hrev.isotopicToId (A := P) hψ' (fun x hx ↦ by
      simp only [zero_mul, add_zero]
      rw [hH₁top x hx, hψinv.1 hx]) fun a ha t ht ↦ by
      simp only [zero_mul, add_zero]
      rw [(hH₁P a ha.1 _ (by constructor <;> linarith [ht.1, ht.2])).1, (hH₁P a ha.1 1 h01.2).1]
    refine (hiso.comp h0).congr fun x hx ↦ ?_
    simp only [Function.comp_apply, one_mul, zero_sub, add_neg_cancel, hχdef]
    exact (hψinv.2 (hH₁.bijOn_level h01.1 |>.mapsTo hx)).symm
  obtain ⟨H₂, hH₂, hH₂bot, hH₂top, hH₂P⟩ := hχiso
  -- the triangulations of the prism
  obtain ⟨M, hM, hMs, hMf⟩ := exists_prism hL
  set Φ : E × ℝ → E × ℝ := levelMap H₂ with hΦdef
  have hΦ : IsPiecewiseAffineBijOn Φ M.space M.space := hMs.symm ▸ hH₂
  obtain ⟨T₁, T₂, hT₁, hT₂, hsub₁, hsub₂, hfaces, haff⟩ := exists_common_subdivisions hM hM hΦ
  obtain ⟨T₃, T₄, hT₃, -, hsub₃, hsub₄, hfaces', -⟩ := exists_common_subdivisions hT₂ hM (φ := id)
    (hsub₂.space_eq.symm ▸ (.of_affine (ContinuousAffineMap.id ℝ (E × ℝ)) (bijOn_id _)))
  obtain rfl : T₄ = T₃ := SimplicialComplex.ext (by simpa using hfaces')
  have hT₄s : T₄.space = S ×ˢ Icc (0 : ℝ) 1 := hsub₄.space_eq.trans hMs
  -- the two functions
  let θ₁ : E × ℝ → ℝ := fun z ↦ ρ z.1
  let fst : E × ℝ →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  let snd : E × ℝ →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  have hθ₁M : ∀ u ∈ M.faces,
      ∃ a : E × ℝ →ᴬ[ℝ] ℝ, EqOn θ₁ a (convexHull ℝ (u : Set (E × ℝ))) := fun u hu ↦ by
    obtain ⟨g, hg⟩ := exists_affine_interpolation (L.indep (hMf u hu).1) (setValue P)
    refine ⟨g.comp fst, fun z hz ↦ ?_⟩
    have : z.1 ∈ convexHull ℝ ((u.image Prod.fst : Finset E) : Set E) := by
      rw [Finset.coe_image]
      exact (LinearMap.fst ℝ E ℝ).image_convexHull _ ▸ mem_image_of_mem Prod.fst hz
    exact vertexMap_eq_affine (hMf u hu).1 this hg
  have hdown : ∀ {A B : SimplicialComplex ℝ (E × ℝ)} {f : E × ℝ → ℝ}, IsSubdivision A B →
      (∀ u ∈ B.faces, ∃ a : E × ℝ →ᴬ[ℝ] ℝ, EqOn f a (convexHull ℝ (u : Set (E × ℝ)))) →
      ∀ u ∈ A.faces, ∃ a : E × ℝ →ᴬ[ℝ] ℝ, EqOn f a (convexHull ℝ (u : Set (E × ℝ))) :=
    fun hAB h u hu ↦ by
      obtain ⟨t, ht, hut⟩ := hAB.exists_face u hu
      obtain ⟨a, ha⟩ := h t ht
      exact ⟨a, ha.mono (convexHull_min hut (convex_convexHull ℝ _))⟩
  obtain ⟨Φ', hΦ', hΦinv⟩ := exists_symm_space hM hΦ
  set θ₂ : E × ℝ → ℝ := vertexMap T₂ (fun v ↦ θ₁ (Φ' v)) with hθ₂def
  have hθ₂T : ∀ u ∈ T₂.faces,
      ∃ a : E × ℝ →ᴬ[ℝ] ℝ, EqOn θ₂ a (convexHull ℝ (u : Set (E × ℝ))) := fun u hu ↦ by
    obtain ⟨g, hg⟩ := exists_affine_interpolation (T₂.indep hu) fun v ↦ θ₁ (Φ' v)
    exact ⟨g, fun z hz ↦ vertexMap_eq_affine hu hz hg⟩
  have hθ₂Φ : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1, θ₂ (Φ z) = θ₁ z := fun z hz ↦ by
    obtain ⟨r, hr, hzr⟩ := mem_space_iff.1 (hsub₁.space_eq.symm ▸ hMs.symm ▸ hz : z ∈ T₁.space)
    have hs : r.image Φ ∈ T₂.faces := hfaces ▸ mem_image_of_mem _ hr
    obtain ⟨a, ha⟩ := haff r hr
    obtain ⟨w, hw, hw1, hwz⟩ := Finset.mem_convexHull'.1 hzr
    obtain ⟨b, hb⟩ := hdown hsub₁ hθ₁M r hr
    obtain ⟨g, hg⟩ := exists_affine_interpolation (T₂.indep hs) fun v ↦ θ₁ (Φ' v)
    have hsum := map_sum_smul_of_affineOn ha hw hw1 fun v hv ↦ subset_convexHull ℝ _ hv
    rw [hwz] at hsum
    have hmem : Φ z ∈ convexHull ℝ ((r.image Φ : Finset (E × ℝ)) : Set (E × ℝ)) := hsum ▸
      (convex_convexHull ℝ _).sum_mem hw hw1 fun v hv ↦
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem Φ hv))
    rw [hθ₂def, vertexMap_eq_affine hs hmem hg, hsum, affine_map_finsetSum g r hw1, hb hzr, ← hwz,
      affine_map_finsetSum b r hw1]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hg _ (Finset.mem_image_of_mem Φ hv), ← hb (subset_convexHull ℝ _ hv),
      hΦinv.1 (hsub₁.space_eq ▸ T₁.convexHull_subset_space hr (subset_convexHull ℝ _ hv))]
  have hθ₁T := hdown hsub₄ hθ₁M
  have hθ₂T' := hdown hsub₃ hθ₂T
  have hsurj : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1, ∃ w ∈ S ×ˢ Icc (0 : ℝ) 1, Φ w = z := fun z hz ↦
    hH₂.bijOn.surjOn hz
  have hone : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1,
      θ₁ z ≤ 1 ∧ θ₂ z ≤ 1 ∧ (θ₂ z = 1 ↔ θ₁ z = 1) := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := hsurj z hz
    rw [hθ₂Φ w hw]
    have hw' : (Φ w).1 ∈ S := (hH₂.bijOn.mapsTo hw).1
    refine ⟨(hρ1 _ hw').2, (hρ1 _ hw.1).2, ?_⟩
    show ρ w.1 = 1 ↔ ρ (Φ w).1 = 1
    rw [(hρ1 _ hw.1).1, (hρ1 _ hw').1]
    refine ⟨fun h ↦ by simpa [hΦdef, levelMap, hH₂P w.1 ⟨h, hw.1⟩ w.2 hw.2] using h, fun h ↦ ?_⟩
    have he : w = ((Φ w).1, w.2) := hH₂.bijOn.injOn hw ⟨hw', hw.2⟩
      (Prod.ext (hH₂P _ ⟨h, hw'⟩ w.2 hw.2).symm rfl)
    rw [he]
    simpa using h
  -- a level near the maximum
  have hvfin : {v : E × ℝ | ({v} : Finset (E × ℝ)) ∈ T₄.faces}.Finite :=
    hT₃.preimage (Finset.singleton_injective.injOn)
  obtain ⟨l, hl, hlv⟩ : ∃ l ∈ Ioo (1 / 2 : ℝ) 1, ∀ v ∈ {v : E × ℝ | ({v} : Finset _) ∈ T₄.faces},
      (θ₁ v < 1 → θ₁ v < l) ∧ (θ₂ v < 1 → θ₂ v < l) := by
    have hev : ∀ a : ℝ, ∀ᶠ l in 𝓝[<] (1 : ℝ), a < 1 → a < l := fun a ↦ by
      by_cases h : a < 1
      · filter_upwards [Ioo_mem_nhdsLT h] with l hl _ using hl.1
      · exact .of_forall fun l h' ↦ absurd h' h
    exact ((Filter.Eventually.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
      ((Set.Finite.eventually_all hvfin).2 fun v _ ↦ (hev _).and (hev _)))).exists
  have hlhalf : 1 / 2 ≤ l := hl.1.le
  -- matching the level near the maximum
  obtain ⟨G, hG, hGreg, -, hGid⟩ := exists_bijOn_superlevel hT₃ hθ₁T hθ₂T' (θ := l) fun v hv ↦ by
    obtain ⟨h₁, h₂, h₁₂⟩ := hone v (hT₄s ▸ T₄.convexHull_subset_space hv
      (subset_convexHull ℝ _ (by simp)))
    obtain ⟨g₁, g₂⟩ := hlv v hv
    rcases h₁.eq_or_lt with he | hlt
    · have he₂ := h₁₂.2 he
      exact ⟨he ▸ hl.2.ne', he₂ ▸ hl.2.ne', iff_of_true (he ▸ hl.2) (he₂ ▸ hl.2)⟩
    · have hlt₂ : θ₂ v < 1 := h₂.lt_of_ne fun h ↦ hlt.ne (h₁₂.1 h)
      exact ⟨(g₁ hlt).ne, (g₂ hlt₂).ne, iff_of_false (g₁ hlt).not_gt (g₂ hlt₂).not_gt⟩
  rw [hT₄s] at hG hGreg
  have hρχ : ∀ x ∈ S, (ρ x = l ↔ ρ (χ' x) = l) ∧
      (x ∈ derivedNhd L c P → ρ (χ' x) = ρ x) ∧
      (x ∈ derivedNhd L c P ↔ χ' x ∈ derivedNhd L c P) := fun x hx ↦ by
    obtain ⟨hx', hxe⟩ := hχ'S x hx
    have hiff : x ∈ derivedNhd L c P ↔ χ' x ∈ derivedNhd L c P := by
      conv_lhs => rw [← hxe]
      rw [← hχD]
      exact hχ.bijOn.injOn.mem_image_iff (derivedNhd_subset_space hc) hx' |>.trans
        (by rw [hχD])
    have heq : x ∈ derivedNhd L c P → ρ (χ' x) = ρ x := fun h ↦ by
      conv_rhs => rw [← hxe]
      exact (hH₁lev _ (hiff.1 h)).symm
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, heq, hiff⟩
    · rw [heq (hDrho ▸ ⟨hx, h ▸ hlhalf⟩), h]
    · rw [← heq (hiff.2 (hDrho ▸ ⟨hx', h ▸ hlhalf⟩)), h]
  -- what does not move
  have hlevels : ∀ (T : SimplicialComplex ℝ (E × ℝ)), T.space = S ×ˢ Icc (0 : ℝ) 1 →
      ∀ z ∈ T.space, ∀ e : ℝ, (e = 0 ∨ e = 1) → z.2 = e →
      ∃ t ∈ T.faces, z ∈ convexHull ℝ (t : Set (E × ℝ)) ∧
        ∀ y ∈ convexHull ℝ (t : Set (E × ℝ)), y.1 ∈ S ∧ y.2 = e := by
    intro T hTs z hz e he hze
    obtain ⟨t, ht, hzt⟩ := exists_face_mem_openFace T hz
    have hin : ∀ y ∈ convexHull ℝ (t : Set (E × ℝ)), y ∈ S ×ˢ Icc (0 : ℝ) 1 := fun y hy ↦
      hTs ▸ T.convexHull_subset_space ht hy
    refine ⟨t, ht, openFace_subset_convexHull t hzt, fun y hy ↦ ⟨(hin y hy).1, ?_⟩⟩
    rcases he with rfl | rfl
    · have := eq_on_face_of_openFace_eq (f := fun y ↦ -y.2) (m := 0)
        (a := (-ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap) (fun _ _ ↦ rfl)
        (fun v hv ↦ by linarith [(hin v (subset_convexHull ℝ _ hv)).2.1]) hzt
        (by simp [hze]) y hy
      simpa using this
    · exact eq_on_face_of_openFace_eq (f := fun y ↦ y.2) (m := 1) (a := snd) (fun _ _ ↦ rfl)
        (fun v hv ↦ (hin v (subset_convexHull ℝ _ hv)).2.2) hzt hze y hy
  have hlines : ∀ (T : SimplicialComplex ℝ (E × ℝ)), T.space = S ×ˢ Icc (0 : ℝ) 1 →
      (∀ u ∈ T.faces, ∃ a : E × ℝ →ᴬ[ℝ] ℝ, EqOn θ₁ a (convexHull ℝ (u : Set (E × ℝ)))) →
      ∀ p ∈ P, ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ T.faces, (p, s) ∈ convexHull ℝ (t : Set (E × ℝ)) ∧
        ∀ y ∈ convexHull ℝ (t : Set (E × ℝ)), y ∈ S ×ˢ Icc (0 : ℝ) 1 ∧ θ₁ y = 1 := by
    intro T hTs hTa p hp s hs
    obtain ⟨t, ht, hzt⟩ := exists_face_mem_openFace T (hTs ▸ mk_mem_prod (hPS p hp) hs)
    obtain ⟨a, ha⟩ := hTa t ht
    have hin : ∀ y ∈ convexHull ℝ (t : Set (E × ℝ)), y ∈ S ×ˢ Icc (0 : ℝ) 1 := fun y hy ↦
      hTs ▸ T.convexHull_subset_space ht hy
    refine ⟨t, ht, openFace_subset_convexHull t hzt, fun y hy ↦ ⟨hin y hy, ?_⟩⟩
    exact eq_on_face_of_openFace_eq ha
      (fun v hv ↦ (hρ1 _ (hin v (subset_convexHull ℝ _ hv)).1).2) hzt
      ((hρ1 p (hPS p hp)).1.2 hp) y hy
  have hGbot : ∀ x ∈ S, G (x, 0) = (x, 0) := fun x hx ↦ by
    obtain ⟨t, ht, hxt, hall⟩ := hlevels T₄ hT₄s (x, 0) (hT₄s ▸ mk_mem_prod hx h01.1) 0 (.inl rfl) rfl
    refine hGid t ht (fun y hy ↦ ?_) hxt
    obtain ⟨hy1, hy2⟩ := hall y hy
    have hy' : y = Φ (y.1, 0) := Prod.ext (hH₂bot _ hy1).symm hy2
    conv_rhs => rw [hy', hθ₂Φ _ (mk_mem_prod hy1 h01.1)]
  have hGtop : ∀ x ∈ S, G (x, 1) = (x, 1) := fun x hx ↦ by
    obtain ⟨t, ht, hxt, hall⟩ := hlevels T₄ hT₄s (x, 1) (hT₄s ▸ mk_mem_prod hx h01.2) 1 (.inr rfl) rfl
    refine hGid t ht (fun y hy ↦ ?_) hxt
    obtain ⟨hy1, hy2⟩ := hall y hy
    obtain ⟨hy', hye⟩ := hχ'S _ hy1
    have he : y = Φ (χ' y.1, 1) := Prod.ext ((hH₂top _ hy').trans hye).symm hy2
    conv_rhs => rw [he, hθ₂Φ _ (mk_mem_prod hy' h01.2)]
    exact (hρχ _ hy1).1
  have hGP : ∀ p ∈ P, ∀ s ∈ Icc (0 : ℝ) 1, G (p, s) = (p, s) := fun p hp s hs ↦ by
    obtain ⟨t, ht, hpt, hall⟩ := hlines T₄ hT₄s hθ₁T p hp s hs
    refine hGid t ht (fun y hy ↦ ?_) hpt
    obtain ⟨hyS, hy1⟩ := hall y hy
    rw [hy1, ((hone y hyS).2.2).2 hy1]
  let K : E × ℝ → E × ℝ := G ∘ Φ
  have hK : IsPiecewiseAffineBijOn K (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1) := hG.comp hH₂
  have hKreg : K '' {z ∈ S ×ˢ Icc (0 : ℝ) 1 | l ≤ θ₁ z} =
      {z ∈ S ×ˢ Icc (0 : ℝ) 1 | l ≤ θ₁ z} := by
    conv_rhs => rw [← hGreg]
    rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwl⟩, rfl⟩
      exact ⟨hH₂.bijOn.mapsTo hw, (hθ₂Φ w hw).symm ▸ hwl⟩
    · rintro ⟨hz, hzl⟩
      obtain ⟨w, hw, rfl⟩ := hsurj z hz
      exact ⟨w, ⟨hw, hθ₂Φ w hw ▸ hzl⟩, rfl⟩
  -- from one half to the level
  let f : E × ℝ → ℝ := fun z ↦ θ₁ z - 1 / 2 - z.2 * (l - 1 / 2)
  let g : E × ℝ → ℝ := fun z ↦ θ₁ z - 1 / 2
  obtain ⟨Q, hQ, hQreg, hQface, hQid⟩ := exists_bijOn_superlevel hM (f := f) (g := g) (θ := 0)
    (fun u hu ↦ (hθ₁M u hu).elim fun a ha ↦
      ⟨a - ContinuousAffineMap.const ℝ (E × ℝ) (1 / 2 : ℝ) - (l - 1 / 2) • snd, fun z hz ↦ by
        simp [f, ha hz, snd, mul_comm]⟩)
    (fun u hu ↦ (hθ₁M u hu).elim fun a ha ↦
      ⟨a - ContinuousAffineMap.const ℝ (E × ℝ) (1 / 2 : ℝ), fun z hz ↦ by simp [g, ha hz]⟩)
    fun v hv ↦ by
      obtain ⟨hvL, hv2⟩ := hMf _ hv
      have hv1 : ({v.1} : Finset E) ∈ L.faces := by simpa using hvL
      have hθv : θ₁ v = setValue P v.1 := by
        show ρ v.1 = _
        obtain ⟨g, hg⟩ := exists_affine_interpolation (L.indep hv1) (setValue P)
        rw [hρdef, vertexMap_eq_affine hv1 (subset_convexHull ℝ _ (by simp)) hg, hg _ (by simp)]
      simp only [f, g, hθv]
      rcases hval v.1 with h | h <;> rcases hv2 v (by simp) with h' | h' <;> rw [h, h'] <;>
        refine ⟨by intro; linarith [hl.1, hl.2], by intro; linarith [hl.1, hl.2], ?_⟩ <;>
        constructor <;> intro <;> linarith [hl.1, hl.2]
  rw [hMs] at hQ hQreg
  have hQbot : ∀ x ∈ S, Q (x, 0) = (x, 0) := fun x hx ↦ by
    obtain ⟨t, ht, hxt, hall⟩ := hlevels M hMs (x, 0) (hMs ▸ mk_mem_prod hx h01.1) 0 (.inl rfl) rfl
    refine hQid t ht (fun y hy ↦ ?_) hxt
    simp [f, g, (hall y hy).2]
  have hQP : ∀ p ∈ P, ∀ s ∈ Icc (0 : ℝ) 1, Q (p, s) = (p, s) := fun p hp s hs ↦ by
    obtain ⟨t, ht, hpt, hall⟩ := hlines M hMs hθ₁M p hp s hs
    refine hQid t ht (fun y hy ↦ ?_) hpt
    obtain ⟨hyS, hy1⟩ := hall y hy
    simp only [f, g, hy1]
    constructor <;> intro h
    · nlinarith [hyS.2.1, hyS.2.2, hl.1, hl.2]
    · norm_num at h
  obtain ⟨Q', hQ', hQinv⟩ := ((isConvexUnion_space hL).prod_Icc 0 1).exists_inverse hQ
  set R : E → E := fun x ↦ (Q (x, 1)).1 with hRdef
  have hQtop : ∀ x ∈ S, Q (x, 1) = (R x, 1) := fun x hx ↦ by
    obtain ⟨t, ht, hxt, hall⟩ := hlevels M hMs (x, 1) (hMs ▸ mk_mem_prod hx h01.2) 1 (.inr rfl) rfl
    exact Prod.ext rfl (hall _ (hQface t ht ▸ mem_image_of_mem Q hxt)).2
  have hR : IsPiecewiseAffineBijOn R S S := by
    refine ⟨(isPiecewiseAffineOn_continuousAffineMap fst univ).comp
      (hQ.isPiecewiseAffineOn.comp ((isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E (1 : ℝ))) S).congr
          fun x _ ↦ rfl) fun x hx ↦ mk_mem_prod hx h01.2) (mapsTo_univ _ _),
      fun x hx ↦ (hQ.bijOn.mapsTo (mk_mem_prod hx h01.2)).1, fun x hx y hy h ↦ ?_, fun y hy ↦ ?_⟩
    · have := hQ.bijOn.injOn (mk_mem_prod hx h01.2) (mk_mem_prod hy h01.2)
        (by rw [hQtop x hx, hQtop y hy, h])
      exact congrArg Prod.fst this
    · obtain ⟨t, ht, hyt, hall⟩ :=
        hlevels M hMs (y, 1) (hMs ▸ mk_mem_prod hy h01.2) 1 (.inr rfl) rfl
      rw [← hQface t ht] at hyt
      obtain ⟨w, hw, hwe⟩ := hyt
      obtain ⟨hw1, hw2⟩ := hall w hw
      exact ⟨w.1, hw1, by rw [hRdef]; simp only; rw [show (w.1, (1 : ℝ)) = w from Prod.ext rfl hw2.symm, hwe]⟩
  obtain ⟨R', hR', hRinv⟩ := (isConvexUnion_space hL).exists_inverse hR
  have hQ'top : ∀ x ∈ S, Q' (x, 1) = (R' x, 1) := fun x hx ↦ by
    have hx' := hR'.bijOn.mapsTo hx
    conv_lhs => rw [← hRinv.2 hx, ← hQtop _ hx']
    exact hQinv.1 (mk_mem_prod hx' h01.2)
  have hRP : ∀ p ∈ P, R p = p ∧ R' p = p := fun p hp ↦ by
    have h : R p = p := by rw [hRdef]; simp only; rw [hQP p hp 1 h01.2]
    exact ⟨h, by conv_lhs => rw [← h]; exact hRinv.1 (hPS p hp)⟩
  set D := derivedNhd L c P ×ˢ Icc (0 : ℝ) 1 with hD
  have hDsub : D ⊆ S ×ˢ Icc (0 : ℝ) 1 := prod_mono (derivedNhd_subset_space hc) subset_rfl
  have hDeq : D = {z ∈ S ×ˢ Icc (0 : ℝ) 1 | 0 ≤ g z} := by
    ext z
    rw [hD, mem_prod, hDrho]
    simp only [mem_ofPred_eq, g, θ₁, mem_prod, sub_nonneg]
    tauto
  have hQD : Q '' D = {z ∈ S ×ˢ Icc (0 : ℝ) 1 | 0 ≤ f z} := hDeq ▸ hQreg
  have hRD : R '' derivedNhd L c P = {x ∈ S | l ≤ ρ x} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := derivedNhd_subset_space hc hx
      have h := hQD.subset ⟨(x, 1), mk_mem_prod hx h01.2, rfl⟩
      rw [hQtop x hx'] at h
      exact ⟨h.1.1, by simpa [f, θ₁] using h.2⟩
    · rintro ⟨hy, hyl⟩
      obtain ⟨x, hx, rfl⟩ := hR.bijOn.surjOn hy
      refine ⟨x, ?_, rfl⟩
      have h : Q (x, 1) ∈ Q '' D := hQD.symm ▸ ⟨hQ.bijOn.mapsTo (mk_mem_prod hx h01.2),
        by simpa [f, θ₁, hQtop x hx] using hyl⟩
      exact ((hQ.bijOn.injOn.mem_image_iff hDsub (mk_mem_prod hx h01.2)).1 h).1
  -- the factors
  have hprod : ∀ {a : E → E}, IsPiecewiseAffineBijOn a S S →
      IsPiecewiseAffineBijOn (fun z : E × ℝ ↦ (a z.1, z.2)) (S ×ˢ Icc (0 : ℝ) 1)
        (S ×ˢ Icc (0 : ℝ) 1) := fun ha ↦ IsFamily.const ha
  let A : E × ℝ → E × ℝ := (fun z ↦ (R' z.1, z.2)) ∘ K ∘ fun z ↦ (R z.1, z.2)
  let B : E × ℝ → E × ℝ := Q' ∘ (fun z ↦ (χ' z.1, z.2)) ∘ Q
  have hRDl : (fun z : E × ℝ ↦ (R z.1, z.2)) '' D = {z ∈ S ×ˢ Icc (0 : ℝ) 1 | l ≤ θ₁ z} := by
    ext ⟨y, s⟩
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have := hRD.subset (mem_image_of_mem R hz.1)
      exact ⟨⟨this.1, hz.2⟩, this.2⟩
    · rintro ⟨⟨hy, hs⟩, hl'⟩
      obtain ⟨x, hx, rfl⟩ := hRD.superset ⟨hy, hl'⟩
      exact ⟨(x, s), ⟨hx, hs⟩, rfl⟩
  have hAD : A '' D = D := by
    rw [image_comp, image_comp, hRDl, hKreg, ← hRDl, ← image_comp]
    refine Subset.antisymm ?_ fun z hz ↦ ⟨z, hz, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simpa [Function.comp_apply, hRinv.1 (derivedNhd_subset_space hc hz.1)] using hz
    · simp [hRinv.1 (derivedNhd_subset_space hc hz.1)]
  have hχY : (fun z : E × ℝ ↦ (χ' z.1, z.2)) '' {z ∈ S ×ˢ Icc (0 : ℝ) 1 | 0 ≤ f z} =
      {z ∈ S ×ˢ Icc (0 : ℝ) 1 | 0 ≤ f z} := by
    have hD' : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1, 0 ≤ f z → z.1 ∈ derivedNhd L c P := fun z hz h ↦ by
      rw [hDrho]
      simp only [f, θ₁] at h
      exact ⟨hz.1, by nlinarith [hz.2.1, hl.1]⟩
    refine Subset.antisymm ?_ fun z ⟨hz, hzf⟩ ↦ ?_
    · rintro _ ⟨z, ⟨hz, hzf⟩, rfl⟩
      refine ⟨⟨(hχ'S _ hz.1).1, hz.2⟩, ?_⟩
      simpa [f, θ₁, (hρχ _ hz.1).2.1 (hD' z hz hzf)] using hzf
    · refine ⟨(χ z.1, z.2), ⟨⟨hχ.bijOn.mapsTo hz.1, hz.2⟩, ?_⟩, Prod.ext (hχinv.1 hz.1) rfl⟩
      simpa [f, θ₁, hρdef, hχdef, hH₁lev _ (hD' z hz hzf)] using hzf
  have hBD : B '' D = D := by
    rw [image_comp, image_comp, hQD, hχY, ← hQD]
    exact (hQinv.1.mono hDsub).image_image
  have hΓD : levelMap H₁ '' D = D := by
    ext ⟨y, s⟩
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz.1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨mem_iUnion₂.2 ⟨p, hp, (hH₁P p hp z.2 hz.2).2.subset ⟨z.1, hzp, rfl⟩⟩, hz.2⟩
    · rintro ⟨hy, hs⟩
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
      obtain ⟨x, hx, rfl⟩ := (hH₁P p hp s hs).2.superset hyp
      exact ⟨(x, s), ⟨mem_iUnion₂.2 ⟨p, hp, hx⟩, hs⟩, rfl⟩
  let H : E × ℝ → E × ℝ := levelMap H₁ ∘ B ∘ A
  have hH : IsPiecewiseAffineBijOn H (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1) :=
    IsPiecewiseAffineBijOn.comp hH₁
      ((hQ'.comp ((hprod hχ').comp hQ)).comp ((hprod hR').comp (hK.comp (hprod hR))))
  have hHP : ∀ p ∈ P, ∀ s ∈ Icc (0 : ℝ) 1, H (p, s) = (p, s) := fun p hp s hs ↦ by
    have hKp : K (p, s) = (p, s) := by
      simp only [K, Function.comp_apply, hΦdef, levelMap]
      rw [hH₂P p ⟨hp, hPS p hp⟩ s hs, hGP p hp s hs]
    have hχ'p : χ' p = p := by
      conv_lhs => rw [← hχP p hp]
      exact hχinv.1 (hPS p hp)
    simp only [H, A, B, Function.comp_apply, (hRP p hp).1, hKp, (hRP p hp).2, hQP p hp s hs, hχ'p]
    conv_lhs => rw [← hQP p hp s hs, hQinv.1 (mk_mem_prod (hPS p hp) hs)]
    simp [levelMap, (hH₁P p hp s hs).1]
  refine ⟨H, hH, fun x hx ↦ ⟨?_, ?_⟩, hHP, fun p hp ↦ ?_⟩
  · have hRx := hR.bijOn.mapsTo hx
    have hKx : K (R x, 0) = (R x, 0) := by
      simp only [K, Function.comp_apply, hΦdef, levelMap]
      rw [hH₂bot _ hRx, hGbot _ hRx]
    have hQ'bot : Q' (χ' x, 0) = (χ' x, 0) := by
      conv_lhs => rw [← hQbot _ (hχ'S x hx).1]
      exact hQinv.1 (mk_mem_prod (hχ'S x hx).1 h01.1)
    simp only [H, A, B, Function.comp_apply, hKx, hRinv.1 hx, hQbot x hx, hQ'bot]
    simpa [levelMap, hχdef] using (hχ'S x hx).2
  · have hRx := hR.bijOn.mapsTo hx
    have hz := hχ.bijOn.mapsTo hRx
    have hKx : K (R x, 1) = (χ (R x), 1) := by
      simp only [K, Function.comp_apply, hΦdef, levelMap]
      rw [hH₂top _ hRx, hGtop _ hz]
    simp only [H, A, B, Function.comp_apply, hKx, hQtop _ (hR'.bijOn.mapsTo hz), hRinv.2 hz,
      hχinv.1 hRx, hQ'top _ hRx, hRinv.1 hx]
    simp [levelMap, hH₁top x hx]
  · -- each cell
    have hPfin : Finite P := Set.Finite.to_subtype <| (hL.biUnion fun s _ ↦ s.finite_toSet).subset
      fun q hq ↦ mem_biUnion (hP q hq) (Finset.mem_coe.2 (Finset.mem_singleton_self q))
    have hDU : (⋃ q : P, dualCell L c {(q : E)} ×ˢ Icc (0 : ℝ) 1) = D := by
      ext ⟨x, s⟩
      simp only [hD, derivedNhd, mem_iUnion, mem_prod]
      exact ⟨fun ⟨q, h, hs⟩ ↦ ⟨⟨q, q.2, h⟩, hs⟩, fun ⟨⟨q, hq, h⟩, hs⟩ ↦ ⟨⟨q, hq⟩, h, hs⟩⟩
    refine image_eq_of_disjoint (D := fun q : P ↦ dualCell L c {(q : E)} ×ˢ Icc (0 : ℝ) 1)
      (fun q ↦ ((Canon.GluingSpines.isCompact_of_isCompactPolyhedron
        (isCompactPolyhedron_dualCell hL)).prod isCompact_Icc).isClosed)
      (fun q q' hqq ↦ Disjoint.set_prod_left (disjoint_dualCell hc fun he ↦
        hqq (Subtype.ext (hsep _ q.2 _ q'.2 he))) _ _)
      (fun q ↦ ((starConvex_dualCell (hP q q.2)).isPathConnected
        (centre_mem_dualCell (hP q q.2))).isConnected.isPreconnected.prod isPreconnected_Icc)
      (fun q ↦ hH.isPiecewiseAffineOn.1.mono (prod_mono (dualCell_subset_space hc) subset_rfl))
      ?_ (fun q ↦ ⟨((q : E), 0), ⟨?_, h01.1⟩, hHP q q.2 0 h01.1⟩) ⟨p, hp⟩
    · rw [hDU, image_comp, image_comp, hAD, hBD, hΓD]
    · simpa [hc.apply_singleton (hP q q.2)] using centre_mem_dualCell (c := c) (hP q q.2)

/-- **Straightening.**  A bijection that fixes marked vertices, keeps their cells and is isotopic
to the identity fixing them is the top of a bijection of the prism that is the identity at the
bottom, fixes the marked lines and keeps the prisms over the cells. -/
theorem exists_straightened (hL : L.faces.Finite) (hc : IsCentreMap L c)
    (hP : ∀ p ∈ P, ({p} : Finset E) ∈ L.faces)
    (hsep : ∀ u ∈ P, ∀ v ∈ P, ({u, v} : Finset E) ∈ L.faces → u = v)
    (hne : ∀ p ∈ P, (upperLink L c hc {p}).space.Nonempty)
    (hψ : IsPiecewiseAffineBijOn ψ L.space L.space)
    (hψD : ∀ p ∈ P, ψ '' dualCell L c {p} = dualCell L c {p})
    (hiso : IsotopicToId L.space P ψ) :
    ∃ H : E × ℝ → E × ℝ,
      IsPiecewiseAffineBijOn H (L.space ×ˢ Icc (0 : ℝ) 1) (L.space ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ L.space, H (x, 0) = (x, 0) ∧ H (x, 1) = (ψ x, 1)) ∧
      (∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, H (p, t) = (p, t)) ∧
      ∀ p ∈ P, H '' (dualCell L c {p} ×ˢ Icc (0 : ℝ) 1) = dualCell L c {p} ×ˢ Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨d, hd, hlev, -⟩ := exists_levelCentres hc (setValue P) (1 / 2)
  obtain ⟨h, hh, hcell, hlin⟩ := exists_bijOn_centres_linear hL hc hd
  obtain ⟨h', hh', hinv⟩ := (isConvexUnion_space hL).exists_inverse hh
  have hPS : ∀ p ∈ P, p ∈ L.space := fun p hp ↦
    L.convexHull_subset_space (hP p hp) (subset_convexHull ℝ _ (by simp))
  have hhP : ∀ p ∈ P, h p = p ∧ h' p = p := fun p hp ↦ by
    have he : h p = p := eqOn_id_of_linear hc hlin (hP p hp) (fun r hr hrp ↦ by
      obtain rfl := Finset.eq_of_subset_of_card_le hrp
        (by simpa using (L.nonempty_of_mem_faces hr).card_pos)
      rw [hc.apply_singleton (hP p hp), hd.apply_singleton (hP p hp)]) (by simp)
    exact ⟨he, by conv_lhs => rw [← he]; exact hinv.1 (hPS p hp)⟩
  have hcell' : ∀ p ∈ P, h' '' dualCell L d {p} = dualCell L c {p} := fun p hp ↦ by
    rw [← hcell _ (hP p hp)]
    exact (hinv.1.mono (dualCell_subset_space hc)).image_image
  have hne' : ∀ p ∈ P, (upperLink L d hd {p}).space.Nonempty := fun p hp ↦ by
    obtain ⟨f, hf⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := {p}) hL
    obtain ⟨f', hf'⟩ := exists_bijOn_upperLink (c := d) (hc := hd) (s := {p}) hL
    obtain ⟨y, hy⟩ := hne p hp
    obtain ⟨z, hz, -⟩ := hf'.bijOn.surjOn (hf.bijOn.mapsTo hy)
    exact ⟨z, hz⟩
  obtain ⟨H, hH, hend, hHP, hHD⟩ := exists_straightened_level hL hd hP hsep hne'
    (fun r hr ⟨a, ha, haP⟩ ⟨b, hb, hbP⟩ ↦ hlev r hr
      ⟨a, ha, by rw [setValue, if_pos haP]; norm_num⟩ ⟨b, hb, by rw [setValue, if_neg hbP]; norm_num⟩)
    (hh.comp (hψ.comp hh')) (fun p hp ↦ by
      rw [image_comp, image_comp, hcell' p hp, hψD p hp, hcell _ (hP p hp)])
    ((hiso.transport hh hh' hinv (f' := h ∘ ψ ∘ h') fun x hx ↦ by
      simp [hinv.1 hx]).mono fun a ha ↦ ⟨a, ⟨ha.1, ha.2⟩, (hhP a ha.1).1⟩)
  have hprod : ∀ {a : E → E}, IsPiecewiseAffineBijOn a L.space L.space →
      IsPiecewiseAffineBijOn (fun z : E × ℝ ↦ (a z.1, z.2)) (L.space ×ˢ Icc (0 : ℝ) 1)
        (L.space ×ˢ Icc (0 : ℝ) 1) := fun ha ↦ IsFamily.const ha
  refine ⟨_, (hprod hh').comp (hH.comp (hprod hh)), fun x hx ↦ ?_, fun p hp t ht ↦ ?_,
    fun p hp ↦ ?_⟩
  · have hx' := hh.bijOn.mapsTo hx
    simp [(hend _ hx').1, (hend _ hx').2, hinv.1 hx, hinv.1 (hψ.bijOn.mapsTo hx)]
  · simp [(hhP p hp).1, (hhP p hp).2, hHP p hp t ht]
  · rw [image_comp, image_comp]
    have himg : ∀ {a : E → E} {A B : Set E}, a '' A = B →
        (fun z : E × ℝ ↦ (a z.1, z.2)) '' (A ×ˢ Icc (0 : ℝ) 1) = B ×ˢ Icc (0 : ℝ) 1 :=
      fun {a A B} he ↦ by
        rw [← he, show (fun z : E × ℝ ↦ (a z.1, z.2)) = Prod.map a id from rfl, prodMap_image_prod,
          image_id]
    rw [himg (hcell _ (hP p hp)), hHD p hp, himg (hcell' p hp)]

end HandleCalculus
