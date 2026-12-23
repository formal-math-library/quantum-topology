import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LegsCongr
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Trim
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Exists

/-!
# Heights at which an edge from a marked point crosses the bands

At a small height the edge from the marked point of a face crosses the line along the first side of
the face, before all other crossings, and no other line near the corners.  So the crossings of a
graph with marked points are those of a graph trimmed from the points with one more in front along
the first sides of the marked faces.

## Main definitions and results

* `BordismPresentation.StringNets.markCrossing`: the crossing of the edge from a marked point.
* `BordismPresentation.StringNets.eventually_isSideList_marked`: the crossings at small heights.
* `BordismPresentation.StringNets.flatMap_markCrossing`: their colours along a polygon.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {Φ : Set F}

/-- **The edge from a marked point on the lines** along the first side of its face. -/
theorem edgeKite_eq_slantArc (Δ : CellDecomposition σ M base) (f : Φ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) (1 / 8)) :
    edgeKite Δ (base.1 f) ⟨(1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * v, v⟩ =
      slantArc Δ f (8 * v) := by
  have hn : ((_root_.StringNet.walk M (base.1 f)).length : ℝ) ≠ 0 := by
    exact_mod_cast (length_walk_pos (base := base) (f : F)).ne'
  have hd : 0 < 1 - 2 * v := by linarith [hv.2]
  have ht : sideStart base (base.1 f) + sideDuration base (base.1 f) *
      (((1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * v - v) / (1 - 2 * v)) =
        3 / 2 * v / (1 - 2 * v) := by
    rw [sideStart_base, sideDuration, base.2]
    field_simp
    ring
  have h4 : 3 / 2 * v / (1 - 2 * v) ≤ 1 / 4 := (div_le_iff₀ hd).2 (by linarith [hv.2])
  rw [edgeKite_eq_faceDisc Δ _ hv.1, base.2, sideLinePoint, ht, rim, if_pos h4, slantArc, faceDisc,
    Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  congr 1
  have e : (1 - 2 * v) * (4 * (3 / 2 * v / (1 - 2 * v))) = 6 * v := by
    field_simp
    ring
  apply Complex.ext
  · simp [squareCentre, cornerPoint, mul_sub, e]
    ring
  · simp [squareCentre, cornerPoint]
    ring

/-- **Near the corners the edges from the marked points meet no other lines.** -/
theorem eq_of_edgeKite_eq_slantArc (Δ : CellDecomposition σ M base) {f : Φ} {d : D} {u v t : ℝ}
    (hv : 0 < v) (hv' : 8 * (_root_.StringNet.walk M (base.1 f)).length * v < 1)
    (hu : u ∈ Icc v (1 - v)) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : edgeKite Δ d ⟨u, v⟩ = slantArc Δ f t) :
    d = base.1 f ∧ u = (1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * v ∧
      t = 8 * v := by
  have hn : (1 : ℝ) ≤ (_root_.StringNet.walk M (base.1 f)).length := by
    exact_mod_cast length_walk_pos (base := base) (f : F)
  have hv8 : 8 * v < 1 := by nlinarith
  have hden : 0 < 1 - 2 * v := by linarith
  have hs : (u - v) / (1 - 2 * v) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.1]) hden.le, (div_le_one hden).2 (by linarith [hu.2])⟩
  have hT := side_range (base := base) d hs
  have hr := rim_mem hT
  rw [edgeKite_eq_faceDisc Δ d hv.le] at h
  have hm := homothety_mem_openUnitSquare (r := 1 - 2 * v) ⟨hden.le, by linarith⟩ hr.1
  -- the path is inside its polygon
  have ht0 : 0 < t := ht.1.lt_of_ne' <| by
    rintro rfl
    refine Δ.cell_notMem _ _ hm (.inl ⟨_, (slantArc_zero Δ f).symm.trans h.symm⟩)
  have hm' : t • cornerPoint ∈ openUnitSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [cornerPoint] <;> linarith [ht.2]
  obtain hf : M.face d = f := by
    by_contra hne
    exact Δ.cell_disjoint _ _ hne _ hm _ hm' h
  rw [slantArc, ← hf] at h
  have e := Δ.cell_injOn _ hm hm' h
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] at e
  obtain ⟨r, hrim⟩ : ∃ r, rim (sideStart base d + sideDuration base d *
    ((u - v) / (1 - 2 * v))) = r := ⟨_, rfl⟩
  rw [hrim] at e hr
  have e₁ := congrArg Complex.re e
  have e₂ := congrArg Complex.im e
  simp only [cornerPoint, squareCentre, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul] at e₁ e₂
  -- it meets the rim of the shrunk polygon on the bottom
  obtain ⟨⟨⟨r0, r1⟩, i0, i1⟩, hno⟩ := hr
  have hi : r.im = 0 := by
    by_contra hne
    have h0 : 0 < r.im := i0.lt_of_ne' hne
    have h1 := mul_pos hden h0
    refine hno ⟨⟨?_, ?_⟩, h0, ?_⟩ <;> by_contra hc
    · nlinarith [mul_nonneg hden.le (sub_nonneg.2 (not_lt.1 hc))]
    · nlinarith [mul_nonneg hden.le (sub_nonneg.2 (not_lt.1 hc)), ht.2]
    · nlinarith [mul_nonneg hden.le (sub_nonneg.2 (not_lt.1 hc)), ht.2]
  rw [hi] at e₂
  obtain rfl : t = 8 * v := by linarith
  have hre : r.re = 6 * v / (1 - 2 * v) := by
    rw [eq_div_iff hden.ne']
    linarith
  have h4 : 3 / 2 * v / (1 - 2 * v) ≤ 1 / 4 := (div_le_iff₀ hden).2 (by linarith)
  have h0 : 0 < 3 / 2 * v / (1 - 2 * v) := by positivity
  have hrim' : rim (3 / 2 * v / (1 - 2 * v)) = r := by
    rw [rim, if_pos h4]
    refine Complex.ext ?_ hi.symm
    rw [hre]
    ring
  have hT1 : sideStart base d + sideDuration base d * ((u - v) / (1 - 2 * v)) ≠ 1 := fun h1 => by
    have : r.re = 0 := by
      rw [← hrim, h1]
      norm_num [rim]
    exact (div_pos (by linarith) hden).ne' (hre.symm.trans this)
  have key := rim_injOn ⟨hT.1, hT.2.lt_of_ne hT1⟩ ⟨h0.le, by linarith⟩ (hrim.trans hrim'.symm)
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((_root_.StringNet.mem_walk_base_iff M base.2 f d).2 hf)
  obtain ⟨e₃, e₄⟩ := sideStart_get (base := base) j hj
  rw [e₃, e₄] at key
  generalize ((_root_.StringNet.walk M (base.1 f)).length : ℝ) = n at hv' hn key ⊢
  have key' : (j : ℝ) + (u - v) / (1 - 2 * v) = n * (3 / 2 * v / (1 - 2 * v)) := by
    rw [← key]
    field_simp
  have hj0 : (j : ℝ) < 1 := by
    have : n * (3 / 2 * v / (1 - 2 * v)) < 1 := by
      rw [← mul_div_assoc, div_lt_one hden]
      nlinarith
    linarith [hs.1]
  have hj0' : (j : ℕ) = 0 := by
    have : (j : ℕ) < 1 := by exact_mod_cast hj0
    omega
  refine ⟨?_, ?_, rfl⟩
  · rw [← hj, List.get_eq_getElem]
    simp [hj0', List.getElem_iterate]
  · rw [hj0', Nat.cast_zero, zero_add, ← mul_div_assoc, div_left_inj' hden.ne'] at key'
    linarith

open scoped Classical in
/-- The crossing of the edge from the marked point of a face with the line along its first side at a
height, if the dart is the first side of a marked face. -/
noncomputable def markCrossing (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : Φ → C) (η : ℝ)
    (d : D) : List (ℝ × (C × Bool)) :=
  if h : M.face d ∈ Φ ∧ base.1 (M.face d) = d then
    [((1 + 3 / 2 * (_root_.StringNet.walk M d).length) * η, (Y ⟨_, h.1⟩, false))]
  else []

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Along the first side of a face the crossing has the colour of the edge from its marked point. -/
theorem map_markCrossing_base (Y : Φ → C) (η : ℝ) (f : F) :
    (markCrossing base Y η (base.1 f)).map Prod.snd = markEnds Y f := by
  by_cases hf : f ∈ Φ
  · have hc : M.face (base.1 f) ∈ Φ ∧ base.1 (M.face (base.1 f)) = base.1 f := by
      rw [base.2]
      exact ⟨hf, rfl⟩
    rw [markCrossing, dif_pos hc, markEnds, dif_pos hf]
    simp [base.2]
  · have hc : ¬(M.face (base.1 f) ∈ Φ ∧ base.1 (M.face (base.1 f)) = base.1 f) := fun h =>
      hf (base.2 f ▸ h.1)
    rw [markCrossing, dif_neg hc, markEnds, dif_neg hf, List.map_nil]

/-- The sides of a polygon begin with the first one. -/
theorem walk_base_eq_cons (f : F) : _root_.StringNet.walk M (base.1 f) =
    base.1 f :: (_root_.StringNet.walk M (base.1 f)).tail :=
  CombinatorialMapB.iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (base.1 f)))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The edge from the marked point crosses no other side of the polygon. -/
theorem markCrossing_eq_nil (Y : Φ → C) (η : ℝ) {f : F} {d : D}
    (hd : d ∈ (_root_.StringNet.walk M (base.1 f)).tail) : markCrossing base Y η d = [] := by
  refine dif_neg fun h => ?_
  rw [(_root_.StringNet.mem_walk_base_iff M base.2 f d).1 (List.mem_of_mem_tail hd)] at h
  have hnd := _root_.StringNet.nodup_walk M (base.1 f)
  rw [walk_base_eq_cons] at hnd
  exact (List.nodup_cons.1 hnd).1 (h.2 ▸ hd)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The colours of the crossings along a polygon.** -/
theorem flatMap_markCrossing (Y : Φ → C) (η : ℝ) (f : F) (W : D → List (C × Bool)) :
    ((_root_.StringNet.walk M (base.1 f)).flatMap fun d =>
        (markCrossing base Y η d).map Prod.snd ++ W d) =
      markEnds Y f ++ (_root_.StringNet.walk M (base.1 f)).flatMap W := by
  rw [walk_base_eq_cons, List.flatMap_cons, List.flatMap_cons, map_markCrossing_base,
    List.append_assoc]
  congr 2
  refine List.flatMap_congr fun d hd => ?_
  rw [markCrossing_eq_nil Y η hd, List.map_nil, List.nil_append]

variable [Preadditive C] [T2Space S] {Y : Φ → C}

/-- **The crossings of a graph with marked points at small heights** are those of the trimmed graph
and, in front of them, those of the edges from the marked points. -/
theorem eventually_isSideList_marked {G : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData) {D₀ : Set S}
    (hD : IsClosed D₀) {H : ColouredGraph C σ (range Δ.point)ᶜ} (hH : IsTrimmed Δ Φ D₀ G H) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsFaceClearAt Δ G.toGraphData η ∧
      ∀ d W, IsSideList Δ H η d W → IsSideList Δ G η d (markCrossing base Y η d ++ W) := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨η₁, hη₁, hnear⟩ := exists_kite_gap Δ H
  choose p e hp hpe hcol c hc ε hε hcε hlin using hG.exists_linear
  have hsmall : ∀ᶠ (η : ℝ) in 𝓝[>] 0, ∀ f : Φ,
      8 * (_root_.StringNet.walk M (base.1 f)).length * η < 1 ∧
      (1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * η < 2 * η₁ ∧ 8 * η < ε f := by
    refine eventually_all.2 fun f => ?_
    have h : ∀ a b : ℝ, 0 < b → ∀ᶠ x in 𝓝[>] (0 : ℝ), a * x < b := fun a b hb =>
      ((Continuous.tendsto' (by fun_prop) (0 : ℝ) (0 : ℝ) (by simp)).eventually
        (Iio_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h _ 1 one_pos, h _ (2 * η₁) (by linarith [hη₁.1]), h 8 (ε f) (hε f).1]
      with η h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  filter_upwards [eventually_cross Δ G ⟨hη₁.1, by linarith [hη₁.2]⟩, hsmall, Ioo_mem_nhdsGT hη₁.1]
    with η hcross hs hη
  have hη4 : η ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hη.1, by linarith [hη.2, hη₁.2]⟩
  -- the points of the graph on the lines
  have hsplit : ∀ d, ∀ u ∈ Icc η (1 - η), edgeKite Δ d ⟨u, η⟩ ∈ G.support →
      (edgeKite Δ d ⟨u, η⟩ ∈ H.support ∧ u ∈ Ioo (2 * η₁) (1 - 2 * η₁)) ∨
        ∃ f : Φ, d = base.1 f ∧
          u = (1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * η := by
    intro d u hu hsupp
    by_cases hmem : edgeKite Δ d ⟨u, η⟩ ∈ D₀
    · obtain ⟨f, t, ht, htf⟩ := hH.left _ hmem hsupp
      obtain ⟨h₁, h₂, -⟩ := eq_of_edgeKite_eq_slantArc Δ hη.1 (hs f).1 hu
        (Ico_subset_Icc_self ht) htf.symm
      exact .inr ⟨f, h₁, h₂⟩
    · have hin := support_sdiff_subset hD hH.agree.1 ⟨hsupp, hmem⟩
      refine .inl ⟨hin, ?_, ?_⟩ <;> by_contra hc' <;> refine hnear d η ⟨hη.1.le, hη.2.le⟩ u ?_ hin
      · exact .inl ⟨hu.1, not_lt.1 hc'⟩
      · exact .inr ⟨not_lt.1 hc', hu.2⟩
  -- the edges from the marked points near the lines
  have hn : ∀ f : Φ, (1 : ℝ) ≤ (_root_.StringNet.walk M (base.1 f)).length := fun f => by
    exact_mod_cast length_walk_pos (base := base) (f : F)
  have hτ : ∀ f : Φ, c f * (8 * η) ∈ Ioo (0 : ℝ) 1 := fun f =>
    ⟨mul_pos (hc f) (by linarith [hη.1]),
      (mul_lt_mul_of_pos_left (hs f).2.2 (hc f)).trans_le (hcε f)⟩
  have hmark : ∀ f : Φ, ∃ q : ℂ, 0 < q.im ∧ ∀ᶠ x in 𝓝 (0 : ℝ),
      G.edge (e f) (c f * (8 * η) + x) = edgeKite Δ (base.1 f)
        (⟨(1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * η, η⟩ + x • q) := by
    intro f
    have hcf := hc f
    refine ⟨(1 / (8 * c f)) • ⟨1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length, 1⟩,
      by simpa using hcf, ?_⟩
    have hv : ∀ᶠ x in 𝓝 (0 : ℝ), η + x / (8 * c f) ∈ Ioo 0 (min (1 / 8) (ε f / 8)) :=
      (Continuous.tendsto' (by fun_prop) (0 : ℝ) η (by simp)).eventually (Ioo_mem_nhds hη.1
        (lt_min (by nlinarith [(hs f).1, hn f, hη.1]) (by linarith [(hs f).2.2])))
    filter_upwards [hv] with x hx
    have h := edgeKite_eq_slantArc Δ f ⟨hx.1.le, (hx.2.trans_le (min_le_left _ _)).le⟩
    rw [← hlin f _ ⟨by linarith [hx.1], by linarith [hx.2.trans_le (min_le_right _ _)]⟩] at h
    refine Eq.trans (congrArg _ ?_) (h.symm.trans (congrArg _ ?_))
    · field_simp
    · apply Complex.ext <;> simp
      · ring
      · ring
  have hpt : ∀ f : Φ, G.edge (e f) (c f * (8 * η)) = edgeKite Δ (base.1 f)
      ⟨(1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * η, η⟩ := fun f => by
    obtain ⟨q, -, hq⟩ := hmark f
    simpa using hq.self_of_nhds
  have hu₀ : ∀ f : Φ, (1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * η ∈
      Ioo (2 * η) (2 * η₁) := fun f => ⟨by nlinarith [hη.1, hn f], (hs f).2.1⟩
  have hclear : IsFaceClearAt Δ G.toGraphData η := by
    refine ⟨hη4, fun d u hu hsupp => ?_, fun d u hu v hv => ?_, fun d u hu e' τ' hτ' he => ?_⟩
    · have hu' : u ∈ Icc η (1 - η) := by
        rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2, hη.1, hη4.2]
      rcases hsplit d u hu' hsupp with ⟨-, h⟩ | ⟨f, -, rfl⟩
      · rcases hu with hu | hu <;> linarith [h.1, h.2, hu.1, hu.2, hη.2]
      · have := hu₀ f
        rcases hu with hu | hu <;> linarith [this.1, this.2, hu.1, hu.2, hη₁.2, hη4.2]
    · rcases hsplit d u hu (.inl ⟨v, hv⟩) with ⟨-, h⟩ | ⟨f, rfl, rfl⟩
      · exact (hcross d u h).1 v hv
      · exact (G.edge_mem (e f) _ (hτ f)).2 ⟨v, hv.trans (hpt f).symm⟩
    · rcases hsplit d u ⟨by linarith [hu.1, hη.1], by linarith [hu.2, hη.1]⟩
        (.inr (mem_iUnion.2 ⟨e', τ', Ioo_subset_Icc_self hτ', he⟩)) with ⟨-, h⟩ | ⟨f, rfl, rfl⟩
      · exact (hcross d u h).2 e' τ' hτ' he
      · obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G (hτ f) (Ioo_subset_Icc_self hτ')
          ((hpt f).trans he.symm)
        obtain ⟨q, hq, hev⟩ := hmark f
        exact ⟨q, hq.ne', hev⟩
  refine ⟨hclear, fun d W hW => ?_⟩
  -- the other crossings
  have hold : ∀ x ∈ W, 2 * η₁ < x.1 ∧ edgeKite Δ d ⟨x.1, η⟩ ∉ D₀ := fun x hx => by
    have hu := hW.mem x hx
    have hu' : x.1 ∈ Icc η (1 - η) := ⟨by linarith [hu.1, hη.1], by linarith [hu.2, hη.1]⟩
    have hsupp := mem_support_of_isLegAt (hW.face x hx)
    rw [faceDisc_sidePoint Δ hη4] at hsupp
    have h₁ : 2 * η₁ < x.1 := by
      by_contra hc'
      exact hnear d η ⟨hη.1.le, hη.2.le⟩ _ (.inl ⟨hu'.1, not_lt.1 hc'⟩) hsupp
    refine ⟨h₁, fun hmem => ?_⟩
    obtain ⟨f, t, ht, htf⟩ := hH.right _ hmem hsupp
    obtain ⟨-, h₂, -⟩ := eq_of_edgeKite_eq_slantArc Δ hη.1 (hs f).1 hu'
      (Ico_subset_Icc_self ht) htf.symm
    linarith [(hu₀ f).2]
  have hflip : ∀ u ∈ Icc (0 : ℝ) 1,
      bandDisc Δ η (M.flip d) (lowPoint η u) = edgeKite Δ d ⟨u, η⟩ := fun u hu => by
    rw [bandDisc_lowPoint Δ hη4 _ hu, M.flip_flip]
  -- the new one
  have hleg : ∀ (f : Φ) (d : D), base.1 f = d →
      ∀ u, u = (1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * η →
      IsLegAt G.toGraphData (faceDisc Δ η (M.face d)) unitSquare
        ⟨sideLinePoint base η d u, (Y f, false)⟩ ∧
      IsLegAt G.toGraphData (bandDisc Δ η d) unitSquare ⟨topPoint η u, opposite (Y f, false)⟩ ∧
      IsLegAt G.toGraphData (bandDisc Δ η (M.flip d)) unitSquare
        ⟨lowPoint η u, opposite (Y f, false)⟩ := by
    rintro f _ rfl _ rfl
    have hu := hu₀ f
    obtain ⟨a, h₁, h₂, h₃⟩ := hclear.exists_colour (base.1 f)
      ⟨hu.1, by linarith [hu.2, hη₁.2, hη4.2]⟩
      (.inr (mem_iUnion.2 ⟨e f, _, Ioo_subset_Icc_self (hτ f), hpt f⟩))
    suffices a = (Y f, false) by
      subst this
      exact ⟨h₁, h₂, h₃⟩
    obtain ⟨e', τ', hτ', he', hc', hev⟩ := id h₁
    rw [faceDisc_sidePoint Δ hη4] at he'
    obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G (hτ f) (Ioo_subset_Icc_self hτ') ((hpt f).trans he'.symm)
    refine Prod.ext (hc'.symm.trans (hcol f)) ?_
    obtain ⟨q, hq, hev'⟩ := hmark f
    set z : ℂ := ⟨(1 + 3 / 2 * (_root_.StringNet.walk M (base.1 f)).length) * η, η⟩ with hz
    have hzR : z ∈ edgeRhombus := by
      constructor <;> simp only [hz, abs_of_pos hη.1] <;> linarith [hu.1, hu.2, hη₁.2, hη.1, hη4.2]
    have h₄ : ∀ᶠ x in 𝓝 (0 : ℝ), z + x • q ∈ edgeRhombus :=
      (Continuous.tendsto' (by fun_prop) (0 : ℝ) z (by simp)).eventually
        (isOpen_edgeRhombus.mem_nhds hzR)
    have hto : Tendsto (fun x => c f * (8 * η) + x) (𝓝[≠] 0) (𝓝[≠] (c f * (8 * η))) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
        eventually_nhdsWithin_of_forall fun x hx h => hx (by simpa using h)⟩
    obtain ⟨x, ⟨h₆, h₇, h₈⟩, hx⟩ := ((((hto.eventually hev).filter_mono (nhdsGT_le_nhdsNE 0)).and
      ((hev'.and h₄).filter_mono nhdsWithin_le_nhds)).and eventually_mem_nhdsWithin).exists
    have hx0 : (0 : ℝ) < x := hx
    have hin := h₆.1 (h₇ ▸ image_mono openUnitSquare_subset
      (edgeKite_mem_faceDisc Δ hη.1.le _ h₈ (by simpa [hz] using mul_pos hx0 hq)))
    simpa [hx0.not_gt] using hin
  have hnew : ∀ x ∈ markCrossing base Y η d, x.1 ∈ Ioo (2 * η) (2 * η₁) ∧
      IsLegAt G.toGraphData (faceDisc Δ η (M.face d)) unitSquare ⟨sideLinePoint base η d x.1, x.2⟩ ∧
      IsLegAt G.toGraphData (bandDisc Δ η d) unitSquare ⟨topPoint η x.1, opposite x.2⟩ ∧
      IsLegAt G.toGraphData (bandDisc Δ η (M.flip d)) unitSquare
        ⟨lowPoint η x.1, opposite x.2⟩ := by
    intro x hx
    rw [markCrossing] at hx
    split_ifs at hx with h
    · obtain rfl := List.mem_singleton.1 hx
      have e₀ : (1 + 3 / 2 * ((_root_.StringNet.walk M d).length : ℝ)) * η =
        (1 + 3 / 2 * (_root_.StringNet.walk M (base.1 (M.face d))).length) * η := by rw [h.2]
      exact ⟨e₀ ▸ hu₀ ⟨M.face d, h.1⟩, hleg ⟨M.face d, h.1⟩ d h.2 _ e₀⟩
    · cases hx
  refine ⟨List.pairwise_append.2 ⟨?_, hW.sorted,
    fun x hx y hy => (hnew x hx).1.2.trans (hold y hy).1⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun u hu hsupp => ?_⟩
  · rw [markCrossing]
    split_ifs <;> simp
  · rcases List.mem_append.1 hx with h | h
    · exact ⟨(hnew x h).1.1, by linarith [(hnew x h).1.2, hη₁.2, hη4.2]⟩
    · exact hW.mem x h
  · rcases List.mem_append.1 hx with h | h
    · exact (hnew x h).2.1
    · exact (hW.face x h).of_occursOutside hD hH.agree.2 (by
        rw [faceDisc_sidePoint Δ hη4]
        exact (hold x h).2)
  · rcases List.mem_append.1 hx with h | h
    · exact (hnew x h).2.2.1
    · exact (hW.band x h).of_occursOutside hD hH.agree.2 (by
        rw [bandDisc_topPoint Δ hη4]
        exact (hold x h).2)
  · rcases List.mem_append.1 hx with h | h
    · exact (hnew x h).2.2.2
    · exact (hW.band_flip x h).of_occursOutside hD hH.agree.2 (by
        have := hW.mem x h
        rw [hflip x.1 ⟨by linarith [this.1, hη.1], by linarith [this.2, hη.1]⟩]
        exact (hold x h).2)
  · rcases hsplit d u hu hsupp with ⟨h, -⟩ | ⟨f, rfl, rfl⟩
    · obtain ⟨x, hx, hxu⟩ := hW.cover u hu h
      exact ⟨x, List.mem_append_right _ hx, hxu⟩
    · have hc' : M.face (base.1 f) ∈ Φ ∧ base.1 (M.face (base.1 f)) = base.1 f := by
        rw [base.2]
        exact ⟨f.2, rfl⟩
      rw [markCrossing, dif_pos hc']
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl⟩

end BordismPresentation.StringNets
