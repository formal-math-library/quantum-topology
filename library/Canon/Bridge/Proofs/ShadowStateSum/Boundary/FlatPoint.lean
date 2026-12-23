/-
Flat points of the level set around a shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.LevelBoundary

/-!
# Flat points of the level set

Where the bijection of a 4-manifold onto the part of weight at least one half is affine, it reads
the orientation of the boundary, outward normal first, on flat tetrahedra of the level set.

## Main results

* `Canon.ShadowRow.exists_affine_boundary_simplex`: small positive simplices at the boundary.
* `Canon.ShadowRow.exists_flatPoint`: every open part of the level set has such a simplex.
-/

open Set Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {W : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- A point between one of an open face and a further vertex lies in the larger open face. -/
theorem combo_mem_openFace_insert {t : Finset E} {y b : E} (hy : y ∈ openFace t) (hb : b ∉ t)
    {e : ℝ} (he : 0 < e) (he1 : e < 1) : (1 - e) • y + e • b ∈ openFace (insert b t) := by
  obtain ⟨l, hl, hl1, rfl⟩ := hy
  refine ⟨fun z ↦ if z = b then e else (1 - e) * l z, fun z hz ↦ ?_, ?_, ?_⟩
  · simp only
    split_ifs with h
    · exact he
    · exact mul_pos (by linarith) (hl z ((Finset.mem_insert.1 hz).resolve_left h))
  · rw [Finset.sum_insert hb, if_pos rfl, Finset.sum_congr rfl fun z hz ↦
      if_neg (ne_of_mem_of_not_mem hz hb), ← Finset.mul_sum, hl1]
    ring
  · simp only
    rw [Finset.sum_insert hb, if_pos rfl, Finset.sum_congr rfl fun z hz ↦ by
      rw [if_neg (ne_of_mem_of_not_mem hz hb), mul_smul], ← Finset.smul_sum, add_comm]

/-- Near a point of an open simplex, the simplex is its copy shrunk towards that point. -/
theorem exists_nhds_shrunk {S : SimplicialComplex ℝ E} {t : Finset E} (ht : t ∈ S.faces) {y : E}
    (hy : y ∈ openFace t) {e : ℝ} (he : 0 < e) :
    ∃ U, IsOpen U ∧ y ∈ U ∧
      openFace t ∩ U ⊆ convexHull ℝ ((fun q ↦ (1 - e) • y + e • q) '' (t : Set E)) := by
  obtain ⟨l, hl, hl1, hly⟩ := hy
  choose A hA using fun q : E ↦
    exists_affine_interpolation (S.indep ht) fun z ↦ if z = q then (1 : ℝ) else 0
  have hAval : ∀ (l' : E → ℝ), ∑ z ∈ t, l' z = 1 → ∀ q ∈ t, A q (∑ z ∈ t, l' z • z) = l' q :=
    fun l' h1 q hq ↦ by
      rw [affine_sum_smul (A q) h1, Finset.sum_congr rfl fun z hz ↦ by rw [hA q z hz]]
      simp [hq]
  refine ⟨⋂ q ∈ t, {z | (1 - e) * l q < A q z},
    isOpen_biInter_finset fun q _ ↦ isOpen_lt continuous_const (A q).continuous,
    mem_iInter₂.2 fun q hq ↦ ?_, ?_⟩
  · show (1 - e) * l q < A q y
    rw [← hly, hAval l hl1 q hq]
    exact mul_lt_of_lt_one_left (hl q hq) (by linarith)
  rintro _ ⟨⟨l', -, hl'1, rfl⟩, hz⟩
  have hterm : ∀ q ∈ t, ((l' q - (1 - e) * l q) / e) • ((1 - e) • y + e • q) =
      ((l' q - (1 - e) * l q) / e * (1 - e)) • y + (l' q • q - (1 - e) • l q • q) := fun q _ ↦ by
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ he.ne', sub_smul (l' q) ((1 - e) * l q),
      mul_smul (1 - e) (l q)]
  have hsum : ∑ q ∈ t, (l' q - (1 - e) * l q) / e = 1 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hl1, hl'1,
      div_eq_one_iff_eq he.ne']
    ring
  have hcomb : ∑ q ∈ t, ((l' q - (1 - e) * l q) / e) • ((1 - e) • y + e • q) =
      ∑ q ∈ t, l' q • q := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hly, ← Finset.sum_mul, hsum, one_mul]
    abel
  rw [← hcomb]
  refine (convex_convexHull ℝ _).sum_mem (fun q hq ↦ div_nonneg ?_ he.le) hsum
    fun q hq ↦ subset_convexHull ℝ _ (mem_image_of_mem _ hq)
  have := mem_iInter₂.1 hz q hq
  rw [mem_ofPred_eq, hAval l' hl'1 q hq] at this
  linarith

omit [FiniteDimensional ℝ E] in
/-- A boundary tetrahedron and the pentatope on it have a positive listing, apex first. -/
theorem exists_positive_listing (oW : W.Orientation 4) {t w : Finset E}
    (ht : t ∈ (W.boundary 4).faces) (htc : t.card = 4) (hw : w ∈ W.faces) (htw : t ⊆ w)
    (hwc : w.card = 5) :
    ∃ (a : E) (u : Fin 4 → E), (W.boundary 4).IsOrderedFace u ∧ range u = (t : Set E) ∧
      oW.toFun (Fin.cons a u : Fin 5 → E) = 1 ∧
      range (Fin.cons a u : Fin 5 → E) = (w : Set E) := by
  obtain ⟨a, haw, hat⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show t.card < w.card by omega)
  have he : insert a t = w := Finset.eq_of_subset_of_card_le (Finset.insert_subset haw htw)
    (by rw [Finset.card_insert_of_notMem hat]; omega)
  obtain ⟨u, hu, hut⟩ := exists_listing htc
  have hr : range u = (t : Set E) := by rw [← hut]; simp
  have hord : W.IsOrderedFace (Fin.cons a u : Fin 5 → E) := by
    refine ⟨Fin.cons_injective_iff.2 ⟨?_, hu⟩, ?_⟩
    · rw [hr]
      exact hat
    · rw [show Finset.univ.image (Fin.cons a u : Fin 5 → E) = w by
        rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, image_univ, Fin.range_cons, hr,
          ← he, Finset.coe_insert]]
      exact hw
  rcases oW.toFun_eq_one_or _ hord with h1 | h1
  · exact ⟨a, u, ⟨hu, hut.symm ▸ ht⟩, hr, h1,
      by rw [Fin.range_cons, hr, ← he, Finset.coe_insert]⟩
  · refine ⟨a, u ∘ Equiv.swap 0 1, ⟨hu.comp (Equiv.injective _), ?_⟩, ?_, ?_, ?_⟩
    · rw [← Finset.image_image, Finset.image_univ_equiv, hut]
      exact ht
    · rw [EquivLike.range_comp, hr]
    · rw [show (Fin.cons a (u ∘ Equiv.swap 0 1) : Fin 5 → E) =
        (Fin.cons a u : Fin 5 → E) ∘ Equiv.swap 1 2 by funext i; fin_cases i <;> rfl,
        oW.toFun_comp_perm, h1, Equiv.Perm.sign_swap (by decide)]
      norm_num
    · rw [Fin.range_cons, EquivLike.range_comp, hr, ← he, Finset.coe_insert]

omit [FiniteDimensional ℝ E] in
/-- An affinely independent simplex in a pentatope has a positive listing with the same apex. -/
theorem exists_positive_perm (oW : W.Orientation 4) {w : Finset E} (hw : w ∈ W.faces)
    (hwc : w.card = 5) {p : Fin 5 → E} (hp : AffineIndependent ℝ p)
    (hpw : ∀ i, p i ∈ convexHull ℝ (w : Set E)) :
    ∃ (τ : Equiv.Perm (Fin 5)) (c : ℝ), τ 0 = 0 ∧
      (range fun i : Fin 4 ↦ p (τ i.succ)) = (range fun i : Fin 4 ↦ p i.succ) ∧
      oW.HasSignedVolume (p ∘ τ) c ∧ 0 < c := by
  obtain ⟨c, hc⟩ := exists_hasSignedVolume oW hw hwc hpw
  rcases (hc.ne_zero_iff.2 hp).lt_or_gt with h | h
  · refine ⟨Equiv.swap 1 2, -c, by decide, ?_, ?_, neg_pos.2 h⟩
    · rw [show (fun i : Fin 4 ↦ p (Equiv.swap (1 : Fin 5) 2 i.succ)) =
        (fun i : Fin 4 ↦ p i.succ) ∘ Equiv.swap 0 1 by funext i; fin_cases i <;> rfl,
        EquivLike.range_comp]
    · simpa [Equiv.Perm.sign_swap (show (1 : Fin 5) ≠ 2 by decide)] using
        hasSignedVolume_comp_perm hc (Equiv.swap 1 2)
  · exact ⟨1, c, rfl, rfl, by simpa using hc, h⟩

/-- Near an inner point of a boundary facet of a subdivision in which a map is affine, a small
simplex with a facet on the boundary is positive, lies in one simplex of the manifold with that
facet in one boundary tetrahedron, and is mapped affinely. -/
theorem exists_affine_boundary_simplex (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (oW : W.Orientation 4) {G : E → E} (hG : IsPiecewiseAffineOn G W.space) {O : Set E}
    (hO : IsOpen O) (hne : ((W.boundary 4).space ∩ O).Nonempty) :
    ∃ (a : E) (u : Fin 4 → E) (p : Fin 5 → E) (c : ℝ) (U : Set E),
      (W.boundary 4).IsOrderedFace u ∧ oW.toFun (Fin.cons a u : Fin 5 → E) = 1 ∧
      (∀ i : Fin 4, p i.succ ∈ convexHull ℝ (range u)) ∧
      (∀ i, p i ∈ convexHull ℝ (range (Fin.cons a u : Fin 5 → E))) ∧
      p 0 ∉ (W.boundary 4).space ∧ 0 < c ∧ oW.HasSignedVolume p c ∧
      convexHull ℝ (range p) ⊆ O ∧
      (∀ w ∈ _root_.stdSimplex ℝ (Fin 5), G (∑ i, w i • p i) = ∑ i, w i • G (p i)) ∧
      IsOpen U ∧ ((W.boundary 4).space ∩ U).Nonempty ∧
      (W.boundary 4).space ∩ U ⊆ convexHull ℝ (range fun i : Fin 4 ↦ p i.succ) := by
  classical
  obtain ⟨x, hx, hxO⟩ := hne
  obtain ⟨s, ⟨-, t₀, ht₀, hst₀, ht₀c, hfree⟩, hxs⟩ := mem_space_iff.1 hx
  have ht₀b : t₀ ∈ (W.boundary 4).faces := ⟨ht₀, t₀, ht₀, subset_rfl, ht₀c, hfree⟩
  obtain ⟨y₀, hy₀, hy₀O⟩ :=
    exists_mem_openFace_inter (convexHull_mono (Finset.coe_subset.2 hst₀) hxs) hO hxO
  obtain ⟨w₀, ⟨hw₀, ht₀w₀, hw₀c⟩, huniq₀⟩ := hfree
  -- near `y₀` the manifold is one simplex and the boundary one tetrahedron
  obtain ⟨U₀, hU₀, hy₀U₀, hU₀w⟩ := exists_nhds_free (m := 3) hW ht₀ ht₀c hy₀ ht₀w₀
    fun r hr htr hrc ↦ huniq₀ r ⟨hr, htr, hrc⟩
  obtain ⟨U₁, hU₁, hy₀U₁, hU₁t⟩ :=
    exists_star_nhds (K := W.boundary 4) (hW.1.subset fun _ h ↦ h.1) ht₀b hy₀
  -- a subdivision on whose simplices the map is affine
  obtain ⟨S, hS, hsub, haff⟩ := exists_subdivision_affineOn hW.1 hG
  have hSm : S.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hS (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsub.space_eq ▸ bijOn_id _⟩
  have hSb := space_boundary_of_subdivision (m := 3) hW hSm hsub
  obtain ⟨s₁, ⟨-, t, ht, hs₁t, htc, hfree₁⟩, hys₁⟩ := mem_space_iff.1
    (hSb.symm ▸ (W.boundary 4).convexHull_subset_space ht₀b
      (openFace_subset_convexHull t₀ hy₀) : y₀ ∈ (S.boundary 4).space)
  have htb : t ∈ (S.boundary 4).faces := ⟨ht, t, ht, subset_rfl, htc, hfree₁⟩
  obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_inter
    (convexHull_mono (Finset.coe_subset.2 hs₁t) hys₁) ((hO.inter hU₀).inter hU₁)
    ⟨⟨hy₀O, hy₀U₀⟩, hy₀U₁⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hO.inter hU₀).inter hU₁) y hyU
  obtain ⟨U₂, hU₂, hyU₂, hU₂t⟩ :=
    exists_star_nhds (K := S.boundary 4) (hS.subset fun _ h ↦ h.1) htb hy
  obtain ⟨w, ⟨hw, htw, hwc⟩, -⟩ := hfree₁
  obtain ⟨b, hbw, hbt⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show t.card < w.card by omega)
  obtain ⟨k, hk, hkt⟩ := exists_listing htc
  have hrk : range k = (t : Set E) := by rw [← hkt]; simp
  have hv : Function.Injective (Fin.cons b k : Fin 5 → E) :=
    Fin.cons_injective_iff.2 ⟨by rw [hrk]; exact hbt, hk⟩
  have hvw : ∀ i, (Fin.cons b k : Fin 5 → E) i ∈ w := fun i ↦ by
    refine Fin.cases (by simpa using hbw) (fun i ↦ ?_) i
    simpa using htw (show k i ∈ t from hrk.subset (mem_range_self i))
  have hyt := openFace_subset_convexHull t hy
  -- the small simplex
  obtain ⟨R, hR⟩ := (w.finite_toSet.image fun z ↦ ‖z - y‖).bddAbove
  set e : ℝ := min (1 / 2) (δ / (|R| + 1))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcvx : ∀ {B : Set E}, y ∈ convexHull ℝ B → ∀ {z}, z ∈ B →
      (1 - e) • y + e • z ∈ convexHull ℝ B := fun hyB z hz ↦
    convex_convexHull ℝ _ hyB (subset_convexHull ℝ _ hz) (by linarith) he.le (by ring)
  set p₀ : Fin 5 → E := fun i ↦ (1 - e) • y + e • (Fin.cons b k : Fin 5 → E) i with hp₀
  have hp₀w : ∀ i, p₀ i ∈ convexHull ℝ (w : Set E) := fun i ↦
    hcvx (convexHull_mono (Finset.coe_subset.2 htw) hyt) (hvw i)
  have hp₀t : ∀ i : Fin 4, p₀ i.succ ∈ convexHull ℝ (t : Set E) := fun i ↦
    hcvx hyt (by rw [Fin.cons_succ, ← hrk]; exact mem_range_self i)
  have hp₀U : convexHull ℝ (range p₀) ⊆ O ∩ U₀ ∩ U₁ := by
    refine (convexHull_min (range_subset_iff.2 fun i ↦ ?_) (convex_ball y δ)).trans hball
    have hle := (hR (mem_image_of_mem _ (hvw i))).trans (le_abs_self R)
    rw [Metric.mem_ball, dist_eq_norm, hp₀,
      show (1 - e) • y + e • (Fin.cons b k : Fin 5 → E) i - y =
        e • ((Fin.cons b k : Fin 5 → E) i - y) by module,
      norm_smul, Real.norm_of_nonneg he.le]
    calc e * ‖(Fin.cons b k : Fin 5 → E) i - y‖ ≤ δ / (|R| + 1) * |R| :=
          mul_le_mul (min_le_right _ _) hle (norm_nonneg _) (by positivity)
      _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg R]
  have hp₀W : ∀ i, p₀ i ∈ convexHull ℝ (w₀ : Set E) := fun i ↦
    hU₀w ⟨hsub.space_eq ▸ S.convexHull_subset_space hw (hp₀w i),
      (hp₀U (subset_convexHull ℝ _ (mem_range_self i))).1.2⟩
  have hcard : ∀ {V : SimplicialComplex ℝ E} {r : Finset E}, r ∈ (V.boundary 4).faces →
      r.card ≤ 4 := fun hr ↦ by
    obtain ⟨-, u', -, hru', hu'c, -⟩ := hr
    exact (Finset.card_le_card hru').trans hu'c.le
  have hp₀T : ∀ i : Fin 4, p₀ i.succ ∈ convexHull ℝ (t₀ : Set E) := fun i ↦ by
    obtain ⟨r, hr, htr, hzr⟩ := hU₁t (p₀ i.succ)
      ⟨hSb ▸ (S.boundary 4).convexHull_subset_space htb (hp₀t i),
        (hp₀U (subset_convexHull ℝ _ (mem_range_self i.succ))).2⟩
    rw [Finset.eq_of_subset_of_card_le htr (ht₀c.symm ▸ hcard hr)]
    exact openFace_subset_convexHull r hzr
  have hins : insert b t = w := Finset.eq_of_subset_of_card_le (Finset.insert_subset hbw htw)
    (by rw [Finset.card_insert_of_notMem hbt]; omega)
  have hp₀0 : p₀ 0 ∉ (W.boundary 4).space := fun h ↦ by
    obtain ⟨r, hr, hpr⟩ := mem_space_iff.1 (hSb.symm ▸ h : p₀ 0 ∈ (S.boundary 4).space)
    have := Finset.card_le_card (face_subset_of_mem hw hr.1
      (show p₀ 0 ∈ openFace w from hins ▸ combo_mem_openFace_insert hy hbt he he1) hpr)
    have := hcard hr
    omega
  have hp₀i : AffineIndependent ℝ p₀ := by
    have h := ((S.indep hw).comp_embedding ⟨fun i ↦ ⟨_, hvw i⟩, fun i j h ↦
      hv (congrArg Subtype.val h)⟩).map' (AffineMap.homothety y e) fun z z' h ↦ by
        simpa [AffineMap.homothety_apply, he.ne'] using h
    rw [show p₀ = AffineMap.homothety y e ∘ (Fin.cons b k : Fin 5 → E) by
      funext i
      simp only [hp₀, Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module]
    exact h
  -- the listings
  obtain ⟨a, u, huo, hur, hu, hrcons⟩ := exists_positive_listing oW ht₀b ht₀c hw₀ ht₀w₀ hw₀c
  obtain ⟨τ, c, hτ0, hτr, hc, hc0⟩ := exists_positive_perm oW hw₀ hw₀c hp₀i hp₀W
  obtain ⟨U₃, hU₃, hyU₃, hU₃t⟩ := exists_nhds_shrunk ht hy he
  obtain ⟨f, hf⟩ := haff w hw
  refine ⟨a, u, p₀ ∘ τ, c, U₂ ∩ U₃, huo, hu, fun i ↦ ?_, fun i ↦ hrcons.symm ▸ hp₀W (τ i),
    by rw [Function.comp_apply, hτ0]; exact hp₀0, hc0, hc, ?_,
    affineOn_of_eqOn (convex_convexHull ℝ _) (fun i ↦ hp₀w (τ i)) hf, hU₂.inter hU₃,
    ⟨y, hSb ▸ (S.boundary 4).convexHull_subset_space htb hyt, hyU₂, hyU₃⟩, ?_⟩
  · obtain ⟨j, hj⟩ := hτr.subset (mem_range_self i)
    rw [Function.comp_apply, hur, ← hj]
    exact hp₀T j
  · rw [EquivLike.range_comp]
    exact hp₀U.trans (inter_subset_left.trans inter_subset_left)
  · rintro z ⟨hz, hz₂, hz₃⟩
    obtain ⟨r, hr, htr, hzr⟩ := hU₂t z ⟨hSb.symm ▸ hz, hz₂⟩
    rw [← Finset.eq_of_subset_of_card_le htr (htc.symm ▸ hcard hr)] at hzr
    refine convexHull_mono ?_ (hU₃t ⟨hzr, hz₃⟩)
    refine Subset.trans ?_ hτr.ge
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨j, rfl⟩ := hrk.superset hq
    exact ⟨j, by simp [hp₀]⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- An open set meeting the level set in a closed face meets it in the open face. -/
theorem exists_mem_openFace_levelSet {K : SimplicialComplex ℝ E} {X : Set E} {t : Finset E}
    (ht : t ∈ K.faces) {z : E} (hzt : z ∈ convexHull ℝ (t : Set E)) (hz : z ∈ levelSet K X)
    {O : Set E} (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ z', z' ∈ O ∧ z' ∈ openFace t ∧ z' ∈ levelSet K X := by
  classical
  obtain ⟨h0, -, h1, hrep⟩ := bary_spec ht hzt
  have hsum := (weightIn_eq_sum (X := X) ht hzt).symm.trans hz.2
  set A := t.filter (· ∈ X)
  set B := t.filter (· ∉ X)
  have hA : (0 : ℝ) < A.card := Nat.cast_pos.2
    (Finset.nonempty_of_sum_ne_zero (f := fun u ↦ bary K u z) (by rw [hsum]; norm_num)).card_pos
  have hB : (0 : ℝ) < B.card := by
    refine Nat.cast_pos.2 (Finset.card_pos.2 (Finset.nonempty_of_ne_empty fun h ↦ ?_))
    rw [Finset.filter_eq_empty_iff] at h
    rw [show A = t from Finset.filter_true_of_mem fun u hu ↦ not_not.1 (h hu), h1] at hsum
    norm_num at hsum
  set β : E → ℝ := fun u ↦ if u ∈ X then 1 / (2 * A.card) else 1 / (2 * B.card)
  have hβ0 : ∀ u, 0 < β u := fun u ↦ by simp only [β]; split_ifs <;> positivity
  have hβA : ∑ u ∈ A, β u = 1 / 2 := by
    rw [Finset.sum_congr rfl fun u hu ↦ if_pos (Finset.mem_filter.1 hu).2, Finset.sum_const,
      nsmul_eq_mul]
    field_simp
    rfl
  have hβ1 : ∑ u ∈ t, β u = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not t (· ∈ X), hβA,
      Finset.sum_congr rfl fun u hu ↦ if_neg (Finset.mem_filter.1 hu).2, Finset.sum_const,
      nsmul_eq_mul]
    field_simp
    ring
  have hb : ∑ u ∈ t, β u • u ∈ openFace t := ⟨β, fun u _ ↦ hβ0 u, hβ1, rfl⟩
  have hcont : Continuous fun l : ℝ ↦ (1 - l) • z + l • ∑ u ∈ t, β u • u := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hcont) 0 (by simpa using hzO)
  set l : ℝ := min (ε / 2) 1
  have hl : 0 < l := by positivity
  have hl1 : l ≤ 1 := min_le_right _ _
  set z' := (1 - l) • z + l • ∑ u ∈ t, β u • u
  have hz't : z' ∈ openFace t := combo_mem_openFace hzt hb hl hl1
  have hz'O : z' ∈ O := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hl]
    linarith [min_le_left (ε / 2) 1])
  have hz'e : z' = ∑ u ∈ t, ((1 - l) * bary K u z + l * β u) • u := by
    simp only [z', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hrep]
  have hz'X : z' ∈ levelSet K X := by
    have hmem := openFace_subset_convexHull t hz't
    refine ⟨K.convexHull_subset_space ht hmem, ?_⟩
    have hbz : ∀ u ∈ t, bary K u z' = (1 - l) * bary K u z + l * β u := fun u hu ↦ by
      rw [hz'e, bary_eq ht (fun v _ ↦ ?_) ?_, if_pos hu]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hβ1]
        ring
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 hl1) (h0 v)) (mul_nonneg hl.le (hβ0 v).le)
    rw [weightIn_eq_sum ht hmem,
      Finset.sum_congr rfl fun u hu ↦ hbz u (Finset.mem_filter.1 hu).1,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβA,
      ← weightIn_eq_sum ht hzt, hz.2]
    ring
  exact ⟨z', hz'O, hz't, hz'X⟩

/-- An open part of the level set has an open part inside one simplex of the
subdivision. -/
theorem exists_open_levelSet_subset_face {K : SimplicialComplex ℝ E} {X : Set E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hK : K.faces.Finite)
    (hsub : IsSubdivision K W) {O : Set E} (hO : IsOpen O) (hne : (O ∩ levelSet K X).Nonempty) :
    ∃ O', IsOpen O' ∧ O' ⊆ O ∧ (O' ∩ levelSet K X).Nonempty ∧
      ∃ σ ∈ K.faces, σ.card = 5 ∧ K.space ∩ O' ⊆ convexHull ℝ (σ : Set E) := by
  classical
  obtain ⟨z, hzO, hz⟩ := hne
  obtain ⟨s, hs, hzs, -, -⟩ := exists_carrier hz
  have hKm : K.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hK (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsub.space_eq ▸ bijOn_id _⟩
  obtain ⟨t, ht, hst, htc⟩ := exists_topFace (m := 3) hKm hs
  have hzt := convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hzs)
  obtain ⟨z', hz'O, hz't, hz'X⟩ := exists_mem_openFace_levelSet ht hzt hz hO hzO
  obtain ⟨U, hU, hz'U, hUt⟩ := exists_star_nhds hK ht hz't
  refine ⟨O ∩ U, hO.inter hU, inter_subset_left, ⟨z', ⟨hz'O, hz'U⟩, hz'X⟩, t, ht, htc,
    fun q hq ↦ ?_⟩
  obtain ⟨r, hr, htr, hqr⟩ := hUt q ⟨hq.1, hq.2.2⟩
  rw [← Finset.eq_of_subset_of_card_le htr
    (htc.symm ▸ card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hKm hr)] at hqr
  exact openFace_subset_convexHull t hqr

/-- An open part of the level set has an open part inside one simplex of the manifold. -/
theorem exists_open_levelSet_subset_simplex {K : SimplicialComplex ℝ E} {X : Set E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hK : K.faces.Finite)
    (hsub : IsSubdivision K W) {O : Set E} (hO : IsOpen O) (hne : (O ∩ levelSet K X).Nonempty) :
    ∃ O', IsOpen O' ∧ O' ⊆ O ∧ (O' ∩ levelSet K X).Nonempty ∧
      ∃ w ∈ W.faces, w.card = 5 ∧ W.space ∩ O' ⊆ convexHull ℝ (w : Set E) := by
  obtain ⟨O', hO', hO'O, hne', t, ht, -, htO⟩ :=
    exists_open_levelSet_subset_face hW hK hsub hO hne
  obtain ⟨w', hw', htw'⟩ := hsub.exists_face t ht
  obtain ⟨w, hw, hw'w, hwc⟩ := exists_topFace (m := 3) hW hw'
  exact ⟨O', hO', hO'O, hne', w, hw, hwc, fun q hq ↦ convexHull_mono (Finset.coe_subset.2 hw'w)
    (convexHull_min htw' (convex_convexHull ℝ _) (htO ⟨hsub.space_eq.symm ▸ hq.1, hq.2⟩))⟩

variable {K : SimplicialComplex ℝ E} {X : Set E}

/-- **Flat points.**  Every open part of the level set holds the flat image of a small tetrahedron
of a positive listing, whose image with an inner apex is a positive simplex; this image contains
a relatively open part of the level set. -/
theorem exists_flatPoint (hW : W.IsCombinatorialManifoldWithBoundary 4) (oW : W.Orientation 4)
    (hK : K.faces.Finite) (hsub : IsSubdivision K W) {G : E → E}
    (hG : IsPiecewiseAffineBijOn G W.space {y ∈ K.space | 1 / 2 ≤ weightIn K X y})
    (hsign : HasSign oW oW G W.space 1) (him : G '' (W.boundary 4).space = levelSet K X)
    {O : Set E} (hO : IsOpen O) (hne : (O ∩ levelSet K X).Nonempty) :
    ∃ (a : E) (u : Fin 4 → E) (p : Fin 5 → E) (c' : ℝ) (U : Set E),
      (W.boundary 4).IsOrderedFace u ∧ oW.toFun (Fin.cons a u : Fin 5 → E) = 1 ∧
      (∀ i : Fin 4, p i.succ ∈ convexHull ℝ (range u)) ∧
      (∀ i, p i ∈ convexHull ℝ (range (Fin.cons a u : Fin 5 → E))) ∧
      (∃ c, 0 < c ∧ oW.HasSignedVolume p c) ∧ 0 < c' ∧ oW.HasSignedVolume (G ∘ p) c' ∧
      (∀ w ∈ _root_.stdSimplex ℝ (Fin 5), G (∑ i, w i • p i) = ∑ i, w i • G (p i)) ∧
      (∀ i : Fin 4, G (p i.succ) ∈ levelSet K X) ∧ 1 / 2 < weightIn K X (G (p 0)) ∧
      convexHull ℝ (range (G ∘ p)) ⊆ O ∧ IsOpen U ∧ ((W.boundary 4).space ∩ U).Nonempty ∧
      (W.boundary 4).space ∩ U ⊆ convexHull ℝ (range fun i : Fin 4 ↦ p i.succ) := by
  classical
  have hbs : (W.boundary 4).space ⊆ W.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact W.convexHull_subset_space hs.1 hxs
  obtain ⟨O₁, hO₁, hO₁O, ⟨z, hzO, hz⟩, w, hw, hwc, hO₁w⟩ :=
    exists_open_levelSet_subset_simplex hW hK hsub hO hne
  obtain ⟨O', hO', hO'eq⟩ := continuousOn_iff'.1 hG.isPiecewiseAffineOn.1 O₁ hO₁
  obtain ⟨x, hx, rfl⟩ := him.superset hz
  obtain ⟨a, u, p, c, U, hu, hau, hpu, hpau, hp0, hc0, hc, hpO, haff, hU, hUne, hUp⟩ :=
    exists_affine_boundary_simplex hW oW hG.isPiecewiseAffineOn hO'
      ⟨x, hx, (hO'eq.subset ⟨hzO, hbs hx⟩).1⟩
  have hau' : W.IsOrderedFace (Fin.cons a u : Fin 5 → E) := by_contra fun h ↦ by
    rw [oW.toFun_eq_zero _ h] at hau
    exact zero_ne_one hau
  have hpW : convexHull ℝ (range p) ⊆ W.space :=
    (convexHull_min (range_subset_iff.2 hpau) (convex_convexHull ℝ _)).trans
      ((show range (Fin.cons a u : Fin 5 → E) =
        ((Finset.univ.image (Fin.cons a u : Fin 5 → E) : Finset E) : Set E) by simp) ▸
          W.convexHull_subset_space hau'.2)
  have hpm : ∀ i, p i ∈ W.space := fun i ↦ hpW (subset_convexHull ℝ _ (mem_range_self i))
  have hGp : convexHull ℝ (range (G ∘ p)) = G '' convexHull ℝ (range p) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := exists_stdSimplex_of_mem_convexHull hz
      exact ⟨_, combination_mem_convexHull hw p, haff w hw⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := exists_stdSimplex_of_mem_convexHull hq
      rw [haff w hw]
      exact combination_mem_convexHull hw (G ∘ p)
  have hlev : ∀ i : Fin 4, G (p i.succ) ∈ levelSet K X := fun i ↦ him ▸ mem_image_of_mem G
    ((W.boundary 4).convexHull_subset_space hu.2 (by simpa using hpu i))
  have hgt : 1 / 2 < weightIn K X (G (p 0)) := by
    refine lt_of_le_of_ne (hG.bijOn.mapsTo (hpm 0)).2 fun h ↦ hp0 ?_
    obtain ⟨q, hq, hqe⟩ := him.superset
      (show G (p 0) ∈ levelSet K X from ⟨(hG.bijOn.mapsTo (hpm 0)).1, h.symm⟩)
    exact hG.bijOn.injOn (hbs hq) (hpm 0) hqe ▸ hq
  -- the image lies in one simplex of the manifold
  have hGO : convexHull ℝ (range (G ∘ p)) ⊆ O₁ := by
    rw [hGp]
    rintro _ ⟨q, hq, rfl⟩
    exact (hO'eq.superset ⟨hpO hq, hpW hq⟩).1
  obtain ⟨c', hc'⟩ := exists_hasSignedVolume oW hw hwc (p := G ∘ p) fun i ↦
    hO₁w ⟨hsub.space_eq ▸ (hG.bijOn.mapsTo (hpm i)).1,
      hGO (subset_convexHull ℝ _ (mem_range_self i))⟩
  refine ⟨a, u, p, c', U, hu, hau, hpu, hpau, ⟨c, hc0, hc⟩, ?_, hc', haff, hlev, hgt, ?_, hU,
    hUne, hUp⟩
  · have h := hsign p c c' hpW haff hc hc'
    rw [one_mul] at h
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right h hc0) fun h0 ↦ ?_
    exact hc'.ne_zero_iff.2 (affineIndependent_map (hc.ne_zero_iff.1 hc0.ne')
      (hG.bijOn.injOn.mono hpW) haff) h0.symm
  · exact hGO.trans hO₁O

end Canon.ShadowRow

end
