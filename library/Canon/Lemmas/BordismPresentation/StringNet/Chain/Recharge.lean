import Canon.Lemmas.BordismPresentation.StringNet.Chain.Layout
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Parts

/-!
# Other polygons under the same paths

Two layouts may differ in their polygons and still draw the same paths: any family of polygons on
the parts of the sides carries a layout with the paths of a given one.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {q k N : ℕ}

/-- The points of the sides at `N` equally spaced times. -/
noncomputable def gridPoint (M : CombinatorialMapB D V E F) (pos : D × Fin q → ℂ)
    (a : D × Fin N) : ℂ :=
  sideCurve M pos a.1 ((a.2.1 : ℝ) / N)

theorem grid_time {m : ℕ} (hk : 0 < k) (u : ℝ) : ((m : ℝ) + u) / (q * k : ℕ) =
    (((m / k : ℕ) : ℝ) + (((m % k : ℕ) : ℝ) + u) / k) / q := by
  conv_lhs => rw [← Nat.div_add_mod m k]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp
  ring

theorem sideCurve_grid (pos : D × Fin q → ℂ) (hN : N = q * k) (hk : 0 < k) (a : D × Fin N)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sideCurve M pos a.1 (((a.2.1 : ℝ) + u) / N) = sidePoint (nextPart (nextDart M)) pos
      (a.1, ⟨a.2.1 / k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact a.2.2)⟩)
      ((((a.2.1 % k : ℕ) : ℝ) + u) / k) := by
  subst hN
  rw [grid_time hk u, ← sideCurve_part pos]
  have h1 : ((a.2.1 % k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast Nat.mod_lt _ hk
  exact ⟨by have := hu.1; positivity,
    (div_le_one (by exact_mod_cast hk)).2 (by linarith [hu.2])⟩

/-- Refining the parts of the sides cuts the polygon. -/
theorem isCutting_grid {pos : D × Fin q → ℂ} (hN : N = q * k) (hk : 0 < k) (f : F) :
    IsCutting (faceParts M q f) (nextPart (nextDart M)) pos (faceParts M N f)
      (nextPart (nextDart M)) (gridPoint M pos)
      (fun a => (a.1, ⟨a.2.1 / k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact a.2.2)⟩))
      (fun a => ((a.2.1 % k : ℕ) : ℝ) / k) (fun a => (((a.2.1 % k : ℕ) : ℝ) + 1) / k) where
  finite := Set.toFinite _
  mapsTo := mapsTo_nextPart M N f
  injOn_next := (injective_nextPart M N).injOn
  parent_mem := fun a ha => mem_faceParts.2 (mem_faceParts.1 ha)
  parent_surj := fun ⟨d, r⟩ ha => by
    have h1 : r.1 * k < N := by rw [hN]; exact Nat.mul_lt_mul_of_pos_right r.2 hk
    exact ⟨(d, ⟨r.1 * k, h1⟩), mem_faceParts.2 (mem_faceParts.1 ha),
      Prod.ext rfl (Fin.ext (by simp [Nat.mul_div_cancel _ hk]))⟩
  lo_nonneg := fun a _ => by positivity
  lo_lt := fun a _ => by gcongr; linarith
  hi_le := fun a _ => (div_le_one (by exact_mod_cast hk)).2
    (by exact_mod_cast Nat.mod_lt _ hk)
  injOn := fun a _ b _ e => by
    simp only [Prod.mk.injEq, Fin.ext_iff] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    rw [div_left_inj' (by exact_mod_cast hk.ne'), Nat.cast_inj] at e3
    refine Prod.ext e1 (Fin.ext ?_)
    rw [← Nat.div_add_mod a.2.1 k, ← Nat.div_add_mod b.2.1 k, e2, e3]
  pos_eq := fun a _ => by
    have := sideCurve_grid (M := M) pos hN hk a (u := 0) ⟨le_rfl, zero_le_one⟩
    simpa [gridPoint] using this
  pos_next := fun a _ => by
    rw [← sideCurve_grid (M := M) pos hN hk a ⟨zero_le_one, le_rfl⟩]
    obtain ⟨d, r⟩ := a
    simp only [nextPart]
    split_ifs with hr
    · simp [gridPoint]
    · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
      have e1 : ((r.1 : ℝ) + 1) / N = 1 := by
        have h2 : r.1 + 1 = N := by have := r.2; omega
        rw [div_eq_one_iff_eq hN0]
        exact_mod_cast h2
      have hq : 0 < q := Nat.pos_of_mul_pos_right (hN ▸ r.pos)
      have h1 := sideCurve_part (M := M) pos d ⟨q - 1, Nat.sub_lt hq one_pos⟩
        (u := 1) ⟨zero_le_one, le_rfl⟩
      have e2 : (((q - 1 : ℕ) : ℝ) + 1) / q = 1 := by
        rw [div_eq_one_iff_eq (by exact_mod_cast hq.ne')]
        exact_mod_cast (show q - 1 + 1 = q by omega)
      rw [e2, sidePoint_one, nextPart, dif_neg (by simp; omega)] at h1
      rw [e1, h1]
      simp only [gridPoint, Nat.cast_zero, zero_div]
      have h0 := sideCurve_part (M := M) pos (nextDart M d) ⟨0, hq⟩ (u := 0) ⟨le_rfl, zero_le_one⟩
      simpa using h0

/-- A part of a grid is a piece of the side. -/
theorem sidePoint_gridPoint {pos : D × Fin q → ℂ} (hN : N = q * k) (hk : 0 < k) {f : F}
    {a : D × Fin N} (ha : a ∈ faceParts M N f) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sidePoint (nextPart (nextDart M)) (gridPoint M pos) a u =
      sideCurve M pos a.1 (((a.2.1 : ℝ) + u) / N) := by
  rw [(isCutting_grid hN hk f).sidePoint_eq_sidePoint ha, sideCurve_grid pos hN hk a hu]
  congr 1
  ring

/-- Any polygons on the parts of the sides carry the paths of a layout. -/
theorem Layout.exists_recharge (L : Layout σ M q) {q' : ℕ} (hq' : 0 < q') (pos' : D × Fin q' → ℂ)
    (hP : ∀ f, IsPolygon (faceParts M q' f) (nextPart (nextDart M)) pos') :
    ∃ L' : Layout σ M q', L'.pos = pos' ∧
      ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L'.path d t = L.path d t := by
  classical
  have hN : q * q' = q' * q := mul_comm _ _
  have hA : ∀ f, IsCutting _ _ _ (faceParts M (q * q') f) _ _ _ _ _ := fun f =>
    isCutting_grid (pos := L.pos) rfl hq' f
  have hB : ∀ f, IsCutting _ _ _ (faceParts M (q * q') f) _ _ _ _ _ := fun f =>
    isCutting_grid (pos := pos') hN L.parts_pos f
  have hPA := fun f => (hA f).isPolygon (L.isPolygon f)
  have hPB := fun f => (hB f).isPolygon (hP f)
  choose c hc using fun f => (hPA f).openPolygon_nonempty
  choose c' hc' using fun f => (hPB f).openPolygon_nonempty
  let K : F → ℂ → ℂ := fun f => coneMap (faceParts M (q * q') f) (nextPart (nextDart M))
    (gridPoint M pos') (c' f) (gridPoint M L.pos) (c f)
  let K' : F → ℂ → ℂ := fun f => coneMap (faceParts M (q * q') f) (nextPart (nextDart M))
    (gridPoint M L.pos) (c f) (gridPoint M pos') (c' f)
  have hmem : ∀ f z, (K f z ∈ facePolygon M L.pos f ↔ z ∈ facePolygon M pos' f) ∧
      (K f z ∈ openFacePolygon M L.pos f ↔ z ∈ openFacePolygon M pos' f) := fun f z => by
    have h := (hPB f).coneMap_mem_iff (hc' f) (hc f) (hPA f) z
    rwa [(hA f).polygon_eq, (hA f).openPolygon_eq, (hB f).polygon_eq, (hB f).openPolygon_eq] at h
  have hKK' : ∀ f z, K f (K' f z) = z := fun f z =>
    (hPA f).coneMap_coneMap (hc f) (hc' f) (hPB f) z
  have hinj : ∀ f, Function.Injective (K f) := fun f =>
    Function.LeftInverse.injective fun z => (hPB f).coneMap_coneMap (hc' f) (hc f) (hPA f) z
  have hcurve : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      K (M.face d) (sideCurve M pos' d t) = sideCurve M L.pos d t := by
    intro d t ht
    have hpos : 0 < q * q' := Nat.mul_pos L.parts_pos hq'
    obtain ⟨r, u, hu, rfl⟩ : ∃ (r : Fin (q * q')), ∃ u ∈ Icc (0 : ℝ) 1,
        t = ((r.1 : ℝ) + u) / (q * q' : ℕ) := by
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · refine ⟨⟨q * q' - 1, Nat.sub_lt hpos one_pos⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        have h2 : ((q * q' - 1 : ℕ) : ℝ) + 1 = (q * q' : ℕ) := by
          exact_mod_cast Nat.sub_add_cancel hpos
        rw [h2, div_self]; exact_mod_cast hpos.ne'
      · obtain ⟨r, u, hu, e⟩ := exists_part_time hpos ⟨ht.1, h1⟩
        exact ⟨r, u, Ico_subset_Icc_self hu, e⟩
    have hm : (d, r) ∈ faceParts M (q * q') (M.face d) := mem_faceParts.2 rfl
    rw [← sidePoint_gridPoint (a := (d, r)) hN L.parts_pos hm hu,
      ← sidePoint_gridPoint (a := (d, r)) rfl hq' hm hu]
    exact (hPB _).coneMap_sidePoint (hc' _) hm hu
  have hflip : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨fun f z => L.chart f (K f z), pos', hq', hP, fun f => ?_, fun f z hz => ?_,
    fun d t ht => ?_, fun d d' e => ?_, fun f f' z hz z' hz' e => ?_,
    fun d f' t ht z' hz' e => ?_, fun x => ?_⟩, rfl,
    fun d t ht => congrArg (L.chart (M.face d)) (hcurve d t ht)⟩
  · refine isPLMap_comp_selection (f := K f) (L.isPLMap f)
      ((hPB f).continuous_coneMap (hc' f)).continuousOn
      (fun z hz => (hmem f z).1.2 hz) ((hPB f).finite.toFinset.image (sectorMap
        (nextPart (nextDart M))
        (gridPoint M pos') (c' f) (gridPoint M L.pos) (c f))) fun z _ => ?_
    obtain ⟨i, hi, e⟩ := (hPB f).exists_coneMap_eq (hc' f) z
    exact ⟨_, Finset.mem_image.2 ⟨i, (hPB f).finite.mem_toFinset.2 hi, rfl⟩, e⟩
  · exact isPositiveAt_comp (L.positive f _ ((hmem f z).2.2 hz))
      ((hPB f).continuous_coneMap (hc' f)).continuousAt
      ((hPB f).isSignedAffineSelectionAt_coneMap (hc' f) (hc f) z)
  · rw [hcurve _ t ht, hcurve d _ (hflip t ht)]
    exact L.seam d t ht
  · rw [hcurve d 0 ⟨le_rfl, zero_le_one⟩, hcurve d' 0 ⟨le_rfl, zero_le_one⟩] at e
    exact L.vert_eq d d' e
  · obtain ⟨rfl, e2⟩ := L.eq_of_open f f' _ ((hmem f z).2.2 hz) _ ((hmem f' z').1.2 hz') e
    exact ⟨rfl, hinj _ e2⟩
  · rw [hcurve d t (Ioo_subset_Icc_self ht)] at e
    rcases L.eq_of_side d f' t ht _ ((hmem f' z').1.2 hz') e with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨rfl, hinj _ (h.trans (hcurve d t (Ioo_subset_Icc_self ht)).symm)⟩
    · exact .inr ⟨rfl, hinj _ (h.trans
        (hcurve _ _ (hflip t (Ioo_subset_Icc_self ht))).symm)⟩
  · obtain ⟨f, w, hw, rfl⟩ := L.cover x
    exact ⟨f, K' f w, (hmem f _).1.1 (by rwa [hKK' f w]), by rw [hKK' f w]⟩

end BordismPresentation.StringNets
