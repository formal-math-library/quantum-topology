import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualData
import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeCone
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimOrder
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc

/-!
# The discs at the vertices of a dual graph

Around the chosen point of a polygon the dual graph is one vertex with straight legs to the sides,
counterclockwise from the first side.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The point of the square straight out from the centre in a given direction. -/
noncomputable def squarePoint (v : ℂ) : ℂ :=
  squareCentre + (2 * max |v.re| |v.im|)⁻¹ • v

/-- It lies on a side. -/
theorem squarePoint_mem {v : ℂ} (hv : v ≠ 0) : squarePoint v ∈ unitSquare \ openUnitSquare := by
  have hm : 0 < max |v.re| |v.im| := by
    by_contra h
    have := (max_le_iff.1 (not_lt.1 h))
    exact hv (Complex.ext (abs_nonpos_iff.1 this.1) (abs_nonpos_iff.1 this.2))
  set k := (2 * max |v.re| |v.im|)⁻¹ with hk
  have hk0 : 0 < k := by positivity
  have hkm : k * max |v.re| |v.im| = 1 / 2 := by rw [hk]; field_simp
  have hre : (squarePoint v).re = 1 / 2 + k * v.re := by simp [squarePoint, hk]
  have him : (squarePoint v).im = 1 / 2 + k * v.im := by simp [squarePoint, hk]
  have h1 : |k * v.re| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hk0, ← hkm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hk0.le
  have h2 : |k * v.im| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hk0, ← hkm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hk0.le
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩ <;>
    try simp only [hre, him] <;> linarith [abs_le.1 h1, abs_le.1 h2]
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h
  rw [hre] at a1 a2
  rw [him] at a3 a4
  have h3 : k * max |v.re| |v.im| < 1 / 2 := by
    rw [mul_max_of_nonneg _ _ hk0.le, max_lt_iff, ← abs_of_pos hk0, ← abs_mul, ← abs_mul,
      abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  linarith

variable (P : DualPlaces M)

/-- The crossing point of a side with a given place. -/
theorem DualPlaces.sidePoint_get {f : F} (j : Fin (_root_.StringNet.walk M (base.1 f)).length)
    {d : D} (hj : (_root_.StringNet.walk M (base.1 f)).get j = d) :
    P.sidePoint base d =
      rim (((j : ℝ) + P.time d) / (_root_.StringNet.walk M (base.1 f)).length) := by
  obtain rfl : f = M.face d := by rw [← face_side f j, hj]
  obtain rfl : j = sideIndex base d := side_injective _ (hj.trans (get_sideIndex d).symm)
  rfl

variable (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M) (X : E → C)
  (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)

/-- A point of a dual edge in an open polygon is on a segment of a side of that polygon. -/
theorem DualPlaces.exists_of_mem_cell {d : D} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f : F} {y : ℂ}
    (hy : y ∈ openUnitSquare) (h : Δ.cell f y = P.crossPath Δ d t) :
    ∃ x : D, M.face x = f ∧ ∃ s : ℝ, 0 ≤ s ∧
      y = P.apex f + s • (P.sidePoint base x - P.apex f) := by
  have hsk : P.crossPath Δ d t ∉ Δ.skeleton := by
    rw [← h]; exact Δ.cell_notMem f y hy
  have hne : t ≠ 1 / 2 := fun e => hsk ((P.crossPath_mem_skeleton_iff Δ d ht).2 e)
  obtain ⟨x, s, hs, hx⟩ : ∃ x s, s ∈ Ico (0 : ℝ) 1 ∧ P.crossPath Δ d t = P.halfPath Δ x s := by
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨d, 2 * t, ⟨by linarith [ht.1], by linarith⟩, by
        rw [DualPlaces.crossPath, if_pos h'.le]⟩
    · exact ⟨M.flip d, 2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩, by
        rw [DualPlaces.crossPath, if_neg h'.not_ge]⟩
  rw [hx] at h
  have hz := (P.segment_mem (base := base) x (Ico_subset_Icc_self hs)).2 hs.2
  have hf : f = M.face x := by
    by_contra hf
    exact Δ.cell_disjoint _ _ hf y hy _ hz h
  subst hf
  exact ⟨x, rfl, s, hs.1, by rw [Δ.cell_injOn _ hy hz h]; module⟩

/-- **The disc at a vertex of a dual graph.** -/
theorem DualPlaces.exists_star (i : Fin (P.dualData Δ o X ψ).numVertices) :
    ∃ h : ℂ → S, IsEmbeddedDisc σ (range Δ.point)ᶜ h ∧
      (P.dualData Δ o X ψ).IsStar h unitSquare i ⟨1 / 2, 1 / 2⟩
        ((List.range ((P.dualData Δ o X ψ).halfEdges i).length).map fun k =>
          ⟨(k + 1 : ℝ) / (((P.dualData Δ o X ψ).halfEdges i).length + 1), 0⟩) := by
  set f := (faceNumber M).symm i with hf
  set W := _root_.StringNet.walk M (base.1 f) with hW
  have hlen : ((P.dualData Δ o X ψ).halfEdges i).length = W.length := by
    simp [DualPlaces.dualData, hW, hf]
  set q := P.apex f with hq
  have hqi : q ∈ interior unitSquare := by rw [interior_unitSquare]; exact P.apex_mem f
  have hconv : Convex ℝ unitSquare := isPiece_unitSquare.convex
  -- a small square round the point
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_openUnitSquare q (P.apex_mem f)
  set A : ℂ →ᵃ[ℝ] ℂ := similarity ((r / 2 : ℝ) : ℂ) (q - ((r / 2 : ℝ) : ℂ) * squareCentre)
    with hA
  have hAapp : ∀ w : ℂ, A (squareCentre + w) = q + (r / 2) • w := fun w => by
    rw [hA, similarity_apply, Complex.real_smul]; ring
  have hAO : A '' unitSquare ⊆ openUnitSquare := by
    rintro _ ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    refine hball ?_
    rw [show w = squareCentre + (w - squareCentre) by ring, hAapp, Metric.mem_ball, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have h5 : ‖w - squareCentre‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have : |(w - squareCentre).re| ≤ 1 / 2 :=
        abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      have : |(w - squareCentre).im| ≤ 1 / 2 :=
        abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      linarith
    nlinarith
  have hd : IsEmbeddedDisc σ (range Δ.point)ᶜ (Δ.cell f ∘ A) :=
    ((isPlaneChart_cell Δ f).disc A (det_similarity_linear_pos
      (Complex.ofReal_ne_zero.2 (half_pos hr).ne') _) hAO).mono fun _ ⟨z, hz, hzx⟩ hp =>
        Δ.cell_notMem f z hz (.inl (hzx.symm ▸ hp))
  -- the directions of the sides
  set dir : D → ℂ := fun x => P.sidePoint base x - q with hdir
  have hdir0 : ∀ x, dir x ≠ 0 := fun x e =>
    (P.sidePoint_mem x).2 (by rw [sub_eq_zero.1 e]; exact P.apex_mem f)
  set l : List ℂ := W.map fun x => squarePoint (dir x) with hl
  have hfr : ∀ z ∈ l, z ∈ frontier unitSquare := by
    intro z hz
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h1, h2⟩ := squarePoint_mem (hdir0 x)
    exact ⟨subset_closure h1, fun h => h2 (interior_unitSquare ▸ h)⟩
  have hk : ∀ x, 0 < (2 * max |(dir x).re| |(dir x).im|)⁻¹ := fun x => by
    have : 0 < max |(dir x).re| |(dir x).im| := by
      by_contra h
      have := (max_le_iff.1 (not_lt.1 h))
      exact hdir0 x (Complex.ext (abs_nonpos_iff.1 this.1) (abs_nonpos_iff.1 this.2))
    positivity
  have hsub : ∀ x, squarePoint (dir x) - squareCentre =
      (2 * max |(dir x).re| |(dir x).im|)⁻¹ • dir x := fun x => by simp [squarePoint]
  have hn : (0 : ℝ) < W.length := by exact_mod_cast length_walk_pos (base := base) f
  have hside : ∀ (k : ℕ) (hk : k < W.length), P.sidePoint base W[k] =
      rim (((k : ℝ) + P.time W[k]) / W.length) := fun k hk =>
    P.sidePoint_get ⟨k, hk⟩ rfl
  have htime : ∀ (k : ℕ) (hk : k < W.length), 0 ≤ ((k : ℝ) + P.time W[k]) / W.length ∧
      ((k : ℝ) + P.time W[k]) / W.length < 1 := fun k hk => by
    have := P.time_mem W[k]
    refine ⟨div_nonneg (by linarith [this.1, Nat.cast_nonneg (α := ℝ) k]) hn.le,
      (div_lt_one hn).2 ?_⟩
    have : (k : ℝ) + 1 ≤ W.length := by exact_mod_cast hk
    linarith [(P.time_mem W[k]).2]
  have hlt : ∀ (j k : ℕ) (hj : j < W.length) (hk : k < W.length), j < k →
      ((j : ℝ) + P.time W[j]) / W.length < ((k : ℝ) + P.time W[k]) / W.length := by
    intro j k hj hk hjk
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    exact div_lt_div_of_pos_right (by linarith [(P.time_mem W[j]).2, (P.time_mem W[k]).1]) hn
  have hccw : IsCcwList squareCentre id l := by
    rw [IsCcwList, hl, List.triplewise_map]
    refine List.triplewise_iff_getElem.2 fun a b c hab hbc hc => ?_
    simp only [id, Ccw, hsub]
    rw [ccwVec_smul_iff (hk _) (hk _) (hk _)]
    simp only [hdir]
    rw [hside a (by omega), hside b (by omega), hside c hc]
    exact ccw_rim (P.apex_mem f) (htime a (by omega)).1 (hlt a b _ _ hab)
      (hlt b c _ _ hbc) (htime c hc).2
  have hnd : l.Nodup := by
    rw [hl, List.nodup_iff_injective_get]
    intro a b hab
    simp only [List.get_eq_getElem, List.getElem_map] at hab
    have ha : a.1 < W.length := by simpa using a.2
    have hb : b.1 < W.length := by simpa using b.2
    have h1 : (2 * max |(dir W[a.1]).re| |(dir W[a.1]).im|)⁻¹ • dir W[a.1] =
        (2 * max |(dir W[b.1]).re| |(dir W[b.1]).im|)⁻¹ • dir W[b.1] := by
      rw [← hsub, ← hsub, hab]
    have h2 := eq_of_sameRay hconv hqi
      (hside a.1 ha ▸ rim_mem_frontier ⟨(htime _ ha).1, (htime _ ha).2.le⟩)
      (hside b.1 hb ▸ rim_mem_frontier ⟨(htime _ hb).1, (htime _ hb).2.le⟩)
      (.inr (.inr ⟨_, _, hk _, hk _, h1⟩))
    rw [hside a.1 ha, hside b.1 hb] at h2
    have h3 := rim_injOn ⟨(htime _ ha).1, (htime _ ha).2⟩ ⟨(htime _ hb).1, (htime _ hb).2⟩ h2
    refine Fin.ext ?_
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact absurd h3 (hlt _ _ ha hb h).ne
    · exact h
    · exact absurd h3 (hlt _ _ hb ha h).ne'
  have hll : l.length = W.length := by simp [hl]
  obtain ⟨R, hdR, hR0, hRQ, hlegs⟩ := exists_starDisc hd hconv subset_rfl
    (show squareCentre ∈ interior unitSquare by
      rw [interior_unitSquare]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)
    hfr hnd hccw
  have hopen : ∀ w ∈ unitSquare, A (R w) ∈ openUnitSquare := fun w hw =>
    hAO (mem_image_of_mem A (hRQ hw))
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def]
  refine ⟨(Δ.cell f ∘ A) ∘ R, hdR, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · rw [interior_unitSquare]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · intro z hz
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hz
    rw [List.mem_range] at hk'
    refine ⟨subset_closure ⟨⟨by positivity, ?_⟩, le_rfl, zero_le_one⟩, fun h => ?_⟩
    · rw [div_le_one (by positivity)]
      have : (k : ℝ) ≤ ((P.dualData Δ o X ψ).halfEdges i).length := by exact_mod_cast hk'.le
      linarith
    · rw [interior_unitSquare] at h
      exact lt_irrefl (0 : ℝ) (by simpa using h.2.1)
  · show Δ.cell ((faceNumber M).symm i) _ = Δ.cell f (A (R squareCentre))
    rw [hR0, show squareCentre = squareCentre + 0 by simp, hAapp]
    simp [hf, hq]
  · intro k a z hka hkz
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hka
    have hkW : k < W.length := hlen ▸ hk'
    obtain ⟨hk'', rfl⟩ := List.getElem?_eq_some_iff.1 hkz
    obtain ⟨ρ, hρ, hρray, -⟩ := hlegs k (hll ▸ hkW)
    set x := W[k] with hx
    set μ := r / 2 * (2 * max |(dir x).re| |(dir x).im|)⁻¹ with hμ
    have hμ0 : 0 < μ := mul_pos (half_pos hr) (hk x)
    -- the end of the leg stays inside the open square
    have hμ1 : μ ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      have hy : q + μ • dir x ∈ openUnitSquare := by
        have := hAO (mem_image_of_mem A (squarePoint_mem (hdir0 x)).1)
        rwa [squarePoint, hAapp, smul_smul, ← hμ] at this
      refine (P.sidePoint_mem (base := base) x).2 (interior_unitSquare ▸
        hconv.interior.segment_subset hqi (interior_unitSquare.symm ▸ hy)
          ⟨1 - μ⁻¹, μ⁻¹, by simp [inv_le_one_of_one_le₀ hc.le], by positivity, by ring, ?_⟩)
      rw [smul_add, smul_smul, inv_mul_cancel₀ hμ0.ne']
      simp [hdir]
      ring
    have hρμ : 0 < ρ * μ / 2 ∧ ρ * μ / 2 ≤ 1 / 2 := ⟨by positivity [hρ.1], by
      have : ρ * μ ≤ 1 := mul_le_one₀ hρ.2 hμ0.le hμ1
      linarith⟩
    refine ⟨fun t => ρ * μ / 2 * t, by simp, fun _ _ _ _ h =>
      mul_lt_mul_of_pos_left h hρμ.1, by fun_prop, fun t ht => ⟨mul_nonneg hρμ.1.le ht.1, by
        nlinarith [ht.1, ht.2, hρμ.2]⟩, fun t ht => ?_⟩
    have ha : ((P.dualData Δ o X ψ).halfEdges i)[k] = dualHalfEdge o x := by
      simp [DualPlaces.dualData, hx, hW, hf]
    rw [ha, P.germ_dualHalfEdge, DualPlaces.crossPath,
      if_pos (by nlinarith [ht.1, ht.2, hρμ.1, hρμ.2])]
    have hfx : M.face x = f :=
      (_root_.StringNet.mem_walk_base_iff M base.2 f _).1 (List.getElem_mem hkW)
    have hray := hρray t ht.1
    simp only [hl, List.getElem_map, List.length_map, ← hx] at hray
    rw [hsub x] at hray
    show P.halfPath Δ x (2 * (ρ * μ / 2 * t)) = Δ.cell f (A (R _))
    have hz : ((1 - t : ℝ) : ℂ) * squareCentre + (t : ℂ) * (bottomPoint W.length k) =
        squareCentre + t • (bottomPoint W.length k - squareCentre) := by
      rw [Complex.real_smul]; push_cast; ring
    simp only [List.getElem_map, List.getElem_range, hlen]
    rw [hz, hray, hAapp, DualPlaces.halfPath, hfx]
    congr 1
    simp only [hdir, hμ, smul_smul, ← hq]
    match_scalars <;> ring
  · intro j ⟨w, hw, hj⟩
    refine (faceNumber M).symm.injective ?_
    by_contra hne
    exact Δ.cell_disjoint _ _ hne _ (P.apex_mem _) _ (hopen w hw) hj.symm
  · intro j t ht ⟨w, hw, hj⟩
    obtain ⟨x, hxf, s, hs, hy⟩ := P.exists_of_mem_cell Δ ht (hopen w hw) hj
    obtain ⟨k, hkW, rfl⟩ := List.getElem_of_mem
      ((_root_.StringNet.mem_walk_base_iff M base.2 f x).2 hxf)
    obtain ⟨ρ, hρ, -, hback⟩ := hlegs k (hll ▸ hkW)
    refine ⟨bottomPoint W.length k,
      List.mem_map.2 ⟨k, List.mem_range.2 (hlen.symm ▸ hkW), by simp [hlen]⟩, ?_⟩
    refine ⟨w, ?_, hj⟩
    have hback' := hback w hw (s / (r / 2 * (2 * max |(dir W[k]).re| |(dir W[k]).im|)⁻¹))
      (div_nonneg hs (mul_pos (half_pos hr) (hk _)).le)
    simp only [hl, List.getElem_map, List.length_map] at hback'
    refine hback' ?_
    rw [hsub]
    have hw' : A (R w) = A (squareCentre + (s / (r / 2)) • dir W[k]) := by
      rw [hAapp, smul_smul, mul_div_cancel₀ _ (half_pos hr).ne', hy]
    have hAinj : Function.Injective A := (AffineMap.linear_injective_iff A).1
      (LinearMap.equivOfDetNeZero A.linear (det_similarity_linear_pos
        (Complex.ofReal_ne_zero.2 (half_pos hr).ne') _).ne').injective
    rw [hAinj hw', smul_smul]
    congr 2
    have hM : max |(dir W[k]).re| |(dir W[k]).im| ≠ 0 := fun e => by
      simpa [e] using hk W[k]
    field_simp

end BordismPresentation.StringNets
