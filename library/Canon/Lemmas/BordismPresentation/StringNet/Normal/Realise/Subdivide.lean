import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SubdivideData
import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight

/-!
# Subdividing an edge

A point inside an edge, on a straight stretch of it in some disc, can be made a vertex, with any
colours.

## Main definitions and results

* `BordismPresentation.StringNets.IsStraightStretch`: the middle vertical of a disc is a stretch of
  an edge and all of the graph there.
* `BordismPresentation.StringNets.exists_star_subdivide`: the star discs of the subdivided data.
* `BordismPresentation.StringNets.subdivide`: the subdivided graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The middle vertical of the disc `h` is the stretch `[a, b]` of the edge `e`, run upwards, and
the graph has nothing else in the disc. -/
structure IsStraightStretch (G : GraphData C S) (h : ℂ → S) (e : Fin G.numEdges) (a b : ℝ) :
    Prop where
  zero_lt : 0 < a
  lt : a < b
  lt_one : b < 1
  line : ∀ s ∈ Icc (0 : ℝ) 1, G.edge e (a + (b - a) * s) = h ⟨1 / 2, s⟩
  vertex : ∀ v, G.vertex v ∉ h '' unitSquare
  only : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G.edge i t ∈ h '' unitSquare →
    ∃ s ∈ Icc (0 : ℝ) 1, G.edge i t = h ⟨1 / 2, s⟩

/-- The ends of the middle vertical. -/
noncomputable def verticalEnds : List ℂ :=
  [⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩]

theorem verticalEnds_mem_frontier {z : ℂ} (hz : z ∈ verticalEnds) : z ∈ frontier unitSquare := by
  simp only [verticalEnds, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;>
    refine ⟨subset_closure ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, fun h => ?_⟩ <;>
    rw [interior_unitSquare] at h
  · exact lt_irrefl (0 : ℝ) h.2.1
  · exact lt_irrefl (1 : ℝ) h.2.2

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The new vertex is a star in the disc of the stretch. -/
theorem IsStraightStretch.isStar_subdivData {G : GraphData C S} {e₀ : Fin G.numEdges} {a b τ : ℝ}
    (H : IsStraightStretch G h e₀ a b) (hτ : τ ∈ Ioo a b) (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2))) :
    (subdivData G e₀ τ col c).IsStar h unitSquare (Fin.last G.numVertices)
      ⟨1 / 2, (τ - a) / (b - a)⟩ verticalEnds := by
  have hab := sub_pos.2 H.lt
  have h0 : 0 < τ := H.zero_lt.trans hτ.1
  have h1 : τ < 1 := hτ.2.trans H.lt_one
  set r := (τ - a) / (b - a) with hr
  have hr0 : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hτ.1) hab, (div_lt_one hab).2 (by linarith [hτ.2])⟩
  have hτr : a + (b - a) * r = τ := by rw [hr]; field_simp; ring
  have hmid : G.edge e₀ τ = h ⟨1 / 2, r⟩ := hτr ▸ H.line r (Ioo_subset_Icc_self hr0)
  refine ⟨interior_unitSquare ▸ ⟨by constructor <;> norm_num, hr0⟩,
    fun z hz => verticalEnds_mem_frontier hz, by simp [verticalEnds, subdivData, subdivHalves],
    by simp [subdivData, hmid], fun i x z hx hz => ?_, fun w hw => ?_, fun j t ht hjt => ?_⟩
  · simp only [subdivData, subdivHalves, Fin.lastCases_last] at hx
    simp only [verticalEnds] at hz
    match i with
    | 0 =>
      cases hx
      cases hz
      refine ⟨fun t => t * ((τ - a) / τ), by simp,
        (strictMono_mul_right_of_pos (div_pos (sub_pos.2 hτ.1) h0)).strictMonoOn _, by fun_prop,
        fun t ht => ⟨mul_nonneg ht.1 (div_nonneg (sub_pos.2 hτ.1).le h0.le),
          mul_le_one₀ ht.2 (div_nonneg (sub_pos.2 hτ.1).le h0.le)
            ((div_le_one h0).2 (by linarith [H.zero_lt]))⟩, fun t ht => ?_⟩
      simp only [GraphData.germ, subdivData, subdivEdge_castSucc, subdivLo, subdivHi,
        Fin.lastCases_castSucc, cond_false, if_true]
      rw [show (0 : ℝ) + (τ - 0) * (1 - t * ((τ - a) / τ)) = a + (b - a) * (r * (1 - t)) by
        rw [hr]; field_simp; ring,
        H.line _ ⟨mul_nonneg hr0.1.le (sub_nonneg.2 ht.2),
          mul_le_one₀ hr0.2.le (sub_nonneg.2 ht.2) (sub_le_self _ ht.1)⟩]
      congr 1
      apply Complex.ext <;> simp <;> ring
    | 1 =>
      cases hx
      cases hz
      have hb1 : (0 : ℝ) ≤ (b - τ) / (1 - τ) := div_nonneg (sub_pos.2 hτ.2).le (sub_pos.2 h1).le
      refine ⟨fun t => t * ((b - τ) / (1 - τ)), by simp,
        (strictMono_mul_right_of_pos (div_pos (sub_pos.2 hτ.2) (sub_pos.2 h1))).strictMonoOn _,
        by fun_prop,
        fun t ht => ⟨mul_nonneg ht.1 hb1,
          mul_le_one₀ ht.2 hb1 ((div_le_one (sub_pos.2 h1)).2 (by linarith [H.lt_one]))⟩,
        fun t ht => ?_⟩
      simp only [GraphData.germ, subdivData, subdivEdge_last, subdivLo, subdivHi,
        Fin.lastCases_last, cond_true]
      rw [show τ + (1 - τ) * (t * ((b - τ) / (1 - τ))) = a + (b - a) * (r + t * (1 - r)) by
        rw [hr]; field_simp [(sub_pos.2 h1).ne']; ring,
        H.line _ ⟨by nlinarith [ht.1, hr0.1, hr0.2], by nlinarith [ht.2, hr0.1, hr0.2]⟩]
      congr 1
      apply Complex.ext <;> simp <;> ring
    | i + 2 => cases hx
  · induction w using Fin.lastCases with
    | last => rfl
    | cast w => exact absurd (by simpa [subdivData] using hw) (H.vertex w)
  · have hI : subdivLo τ j + (subdivHi e₀ τ j - subdivLo τ j) * t ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨p, q, r'⟩ := subdivInterval (e₀ := e₀) ⟨h0, h1⟩ j
      constructor <;> nlinarith [ht.1, ht.2]
    obtain ⟨s, hs, he⟩ := H.only _ _ hI hjt
    obtain ⟨e, he', u, hu, hus⟩ : ∃ e ∈ ([0, 1] : List ℝ), ∃ u ∈ Icc (0 : ℝ) 1,
        (1 - u) * r + u * e = s := by
      rcases le_total s r with hsr | hsr
      · exact ⟨0, by simp, (r - s) / r, ⟨div_nonneg (sub_nonneg.2 hsr) hr0.1.le,
          (div_le_one hr0.1).2 (by linarith [hs.1])⟩, by field_simp [hr0.1.ne']; ring⟩
      · have h1r := sub_pos.2 hr0.2
        exact ⟨1, by simp, (s - r) / (1 - r), ⟨div_nonneg (sub_nonneg.2 hsr) h1r.le,
          (div_le_one h1r).2 (by linarith [hs.2])⟩, by field_simp [h1r.ne']; ring⟩
    refine ⟨⟨1 / 2, e⟩, by simpa [verticalEnds, Complex.ext_iff] using he', ⟨1 / 2, s⟩,
      mem_segment_iff_exists.2 ⟨u, hu, ?_⟩, he.symm⟩
    subst hus
    apply Complex.ext <;> simp
    ring

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A point which is not that at time `τ` is not met on a part of the stretch. -/
theorem le_of_forall_ne {γ : ℝ → S} {φ : ℝ → ℝ} {τ : ℝ} {x : S} (hτ : 0 ≤ τ) (h0 : φ 0 = 0)
    (hc : ContinuousOn φ (Icc 0 1)) (hx : γ τ = x) (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ (φ t) ≠ x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t < τ := by
  by_contra hle
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
    (show τ ∈ Icc (φ 0) (φ t) from ⟨by rwa [h0], not_lt.1 hle⟩)
  exact hne u ⟨hu.1, hu.2.trans ht.2⟩ (e ▸ hx)

/-- **The star discs of the subdivided data.** -/
theorem exists_star_subdivide [T2Space S] (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    {e₀ : Fin G.numEdges} {a b τ : ℝ} (H : IsStraightStretch G.toGraphData h e₀ a b)
    (hτ : τ ∈ Ioo a b) (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2)))
    (v : Fin (G.numVertices + 1)) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧ (subdivData G.toGraphData e₀ τ col c).IsStar g unitSquare v
      squareCentre ((List.range (subdivHalves e₀ G.halfEdges v).length).map fun i =>
        bottomPoint (subdivHalves e₀ G.halfEdges v).length i) := by
  induction v using Fin.lastCases with
  | last =>
    exact exists_isStar_disc hd isPiece_unitSquare (H.isStar_subdivData hτ col c)
      (by simp [verticalEnds, Complex.ext_iff]) (.cons (List.pairwise_singleton _ _)
        (List.triplewise_singleton _ _))
  | cast v =>
    have h0 : 0 < τ := H.zero_lt.trans hτ.1
    have h1 : τ < 1 := hτ.2.trans H.lt_one
    have hlen : (subdivHalves e₀ G.halfEdges v.castSucc).length = (G.halfEdges v).length := by
      simp [subdivHalves]
    rw [hlen]
    obtain ⟨g, hg, hst⟩ := G.star v
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      comp_def] at hst
    obtain ⟨hm, hfr, -, hv, hlegs, huniq, hedge⟩ := hst
    have hx : G.edge e₀ τ ≠ g squareCentre := fun e =>
      (G.edge_mem e₀ τ ⟨h0, h1⟩).2 ⟨v, hv.trans e.symm⟩
    obtain ⟨ε, ⟨hε, hε1⟩, hgd, hgO⟩ := exists_isEmbeddedDisc_homothety hg
      (isOpen_compl_singleton.mem_nhds hx.symm : ({G.edge e₀ τ}ᶜ : Set S) ∈ 𝓝 (g squareCentre))
    refine ⟨_, hgd, squareCentre_mem_interior, fun x hx' => ?_, by simp [subdivData, hlen], ?_,
      fun i x z hi hz => ?_, fun w hw => ?_, fun j t ht hjt => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hx'
      obtain ⟨i, hi, rfl⟩ := hx'
      exact bottomPoint_mem_frontier hi
    · show Fin.lastCases _ G.vertex v.castSucc = g _
      rw [Fin.lastCases_castSucc, sub_self, smul_zero, add_zero]
      exact hv
    · rw [show (subdivData G.toGraphData e₀ τ col c).halfEdges v.castSucc =
        (G.halfEdges v).map (subdivHalf e₀) by simp [subdivData, subdivHalves]] at hi
      obtain ⟨x₀, hi₀, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hi)
      obtain ⟨hil, -⟩ := List.getElem?_eq_some_iff.1 hi₀
      obtain rfl : bottomPoint (G.halfEdges v).length i = z := by simpa [hil] using hz
      obtain ⟨ψ, p0, pmono, pc, pI, pg⟩ :=
        hlegs i x₀ (bottomPoint (G.halfEdges v).length i) hi₀ (by simp [hil])
      have hkI : MapsTo (fun t => ε * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
        ⟨mul_nonneg hε.le ht.1, mul_le_one₀ hε1 ht.1 ht.2⟩
      have hφ0 : (fun t => ψ (ε * t)) 0 = 0 := by simp [p0]
      have hφm : StrictMonoOn (fun t => ψ (ε * t)) (Icc 0 1) := fun s hs t ht hst =>
        pmono (hkI hs) (hkI ht) (mul_lt_mul_of_pos_left hst hε)
      have hφc : ContinuousOn (fun t => ψ (ε * t)) (Icc 0 1) := pc.comp (by fun_prop) hkI
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
          ((1 - t : ℝ) : ℂ) * squareCentre + (t : ℂ) * bottomPoint (G.halfEdges v).length i ∈
            unitSquare := fun t ht =>
        isPiece_unitSquare.segment_subset squareCentre_mem_interior (bottomPoint_mem_frontier hil)
          (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩)
      have heq : ∀ t : ℝ, squareCentre + ε • (((1 - t : ℝ) : ℂ) * squareCentre +
          (t : ℂ) * bottomPoint (G.halfEdges v).length i - squareCentre) =
          ((1 - ε * t : ℝ) : ℂ) * squareCentre +
            ((ε * t : ℝ) : ℂ) * bottomPoint (G.halfEdges v).length i := fun t => by
        simp [Complex.real_smul]; ring
      have hgerm : ∀ t ∈ Icc (0 : ℝ) 1, G.germ x₀ (ψ (ε * t)) ≠ G.edge e₀ τ := fun t ht => by
        rw [pg _ (hkI ht), ← heq]
        exact (hgO _ (hseg t ht)).2
      obtain ⟨e, _ | _⟩ := x₀
      · rcases eq_or_ne e e₀ with rfl | hne
        · have hlt : ∀ t ∈ Icc (0 : ℝ) 1, ψ (ε * t) < 1 - τ := fun t ht =>
            le_of_forall_ne (γ := fun u => G.edge e (1 - u)) (sub_pos.2 h1).le hφ0 hφc
              (by simp) hgerm ht
          refine ⟨fun t => ψ (ε * t) / (1 - τ), by simp [p0], fun s hs t ht hst =>
            div_lt_div_of_pos_right (hφm hs ht hst) (sub_pos.2 h1), hφc.div_const _,
            fun t ht => ⟨div_nonneg (pI (hkI ht)).1 (sub_pos.2 h1).le,
              (div_le_one (sub_pos.2 h1)).2 (hlt t ht).le⟩, fun t ht => ?_⟩
          beta_reduce
          rw [heq, ← pg _ (hkI ht)]
          simp only [GraphData.germ, subdivData, subdivHalf, if_true, subdivEdge_last, subdivLo,
            subdivHi, Fin.lastCases_last, cond_false]
          congr 1
          field_simp [(sub_pos.2 h1).ne']
          ring
        · refine ⟨fun t => ψ (ε * t), hφ0, hφm, hφc, fun t ht => pI (hkI ht), fun t ht => ?_⟩
          beta_reduce
          rw [heq, ← pg _ (hkI ht)]
          simp [GraphData.germ, subdivData, subdivHalf, hne, subdivLo, subdivHi]
      · rcases eq_or_ne e e₀ with rfl | hne
        · have hlt : ∀ t ∈ Icc (0 : ℝ) 1, ψ (ε * t) < τ := fun t ht =>
            le_of_forall_ne (γ := G.edge e) h0.le hφ0 hφc rfl hgerm ht
          refine ⟨fun t => ψ (ε * t) / τ, by simp [p0], fun s hs t ht hst =>
            div_lt_div_of_pos_right (hφm hs ht hst) h0, hφc.div_const _,
            fun t ht => ⟨div_nonneg (pI (hkI ht)).1 h0.le, (div_le_one h0).2 (hlt t ht).le⟩,
            fun t ht => ?_⟩
          beta_reduce
          rw [heq, ← pg _ (hkI ht)]
          simp only [GraphData.germ, subdivData, subdivHalf, subdivEdge_castSucc, subdivLo,
            subdivHi, Fin.lastCases_castSucc, Prod.mk.injEq, Bool.true_eq_false, and_false,
            if_false, cond_true, if_true]
          congr 1
          field_simp
          ring
        · refine ⟨fun t => ψ (ε * t), hφ0, hφm, hφc, fun t ht => pI (hkI ht), fun t ht => ?_⟩
          beta_reduce
          rw [heq, ← pg _ (hkI ht)]
          simp [GraphData.germ, subdivData, subdivHalf, hne, subdivLo, subdivHi]
    · obtain ⟨x, hx', hxw⟩ := hw
      simp only at hxw
      induction w using Fin.lastCases with
      | last =>
        refine absurd ?_ (hgO x hx').2
        simpa [subdivData] using hxw
      | cast w =>
        rw [huniq w ⟨_, (hgO x hx').1, by simpa [subdivData] using hxw⟩]
    · obtain ⟨x, hx', hxt⟩ := hjt
      simp only at hxt
      have hI : subdivLo τ j + (subdivHi e₀ τ j - subdivLo τ j) * t ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨p, q, r'⟩ := subdivInterval (e₀ := e₀) ⟨h0, h1⟩ j
        constructor <;> nlinarith [ht.1, ht.2]
      obtain ⟨q, hq, y, hy, hye⟩ := hedge _ _ hI ⟨_, (hgO x hx').1, hxt⟩
      refine ⟨q, hq, x, ?_, hxt⟩
      simp only [List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      have hyx := hg.injOn (hgO x hx').1 (isPiece_unitSquare.segment_subset
        squareCentre_mem_interior (bottomPoint_mem_frontier hi) hy) (hxt.trans hye.symm)
      rw [segment_eq_image'] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      refine mem_segment_bottom rfl hx' (k := s / ε) (div_nonneg hs.1 hε.le) ?_
      rw [← sub_eq_iff_eq_add']
      refine smul_right_injective ℂ hε.ne' ?_
      simp only [smul_smul, mul_div_cancel₀ _ hε.ne']
      exact add_right_injective _ hyx

/-- **The subdivided graph.** -/
def subdivide [T2Space S] (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    {e₀ : Fin G.numEdges} {a b τ : ℝ} (H : IsStraightStretch G.toGraphData h e₀ a b)
    (hτ : τ ∈ Ioo a b) (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2))) :
    ColouredGraph C σ U where
  toGraphData := subdivData G.toGraphData e₀ τ col c
  vertex_injective := by
    have hI : τ ∈ Ioo (0 : ℝ) 1 := ⟨H.zero_lt.trans hτ.1, hτ.2.trans H.lt_one⟩
    intro v w e
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => rfl
      | cast w => exact absurd ⟨w, by simpa [subdivData] using e.symm⟩ (G.edge_mem e₀ τ hI).2
    | cast v =>
      induction w using Fin.lastCases with
      | last => exact absurd ⟨v, by simpa [subdivData] using e⟩ (G.edge_mem e₀ τ hI).2
      | cast w => exact congrArg Fin.castSucc (G.vertex_injective (by simpa [subdivData] using e))
  vertex_mem v := by
    induction v using Fin.lastCases with
    | last =>
      simpa [subdivData] using (G.edge_mem e₀ τ ⟨H.zero_lt.trans hτ.1, hτ.2.trans H.lt_one⟩).1
    | cast v => simpa [subdivData] using G.vertex_mem v
  isPLPath j := by
    obtain ⟨p, q, r⟩ :=
      subdivInterval (e₀ := e₀) ⟨H.zero_lt.trans hτ.1, hτ.2.trans H.lt_one⟩ j
    refine isPLMap_congr (isPLMap_comp_affine (G.isPLPath (subdivEdge e₀ j))
      (AffineMap.const ℝ ℝ (subdivLo τ j) +
        (subdivHi e₀ τ j - subdivLo τ j) • AffineMap.id ℝ ℝ) fun x hx => ?_) fun x _ => by
        simp [subdivData]
    constructor <;> simp <;> nlinarith [hx.1, hx.2]
  edge_zero j := by
    induction j using Fin.lastCases with
    | last => simp [subdivData, subdivLo]
    | cast i => simp [subdivData, subdivLo, G.edge_zero]
  edge_one j := by
    induction j using Fin.lastCases with
    | last => simp [subdivData, subdivLo, subdivHi, G.edge_one]
    | cast i =>
      rcases eq_or_ne i e₀ with rfl | hne
      · simp [subdivData, subdivLo, subdivHi]
      · simp [subdivData, subdivLo, subdivHi, hne, G.edge_one]
  edge_injOn j := by
    have hI : τ ∈ Ioo (0 : ℝ) 1 := ⟨H.zero_lt.trans hτ.1, hτ.2.trans H.lt_one⟩
    obtain ⟨p, q, r⟩ := subdivInterval (e₀ := e₀) hI j
    intro t ht t' ht' e
    have := G.edge_injOn _ (Ioo_subset_Ioo p r (subdivTime_mem hI j ht))
      (Ioo_subset_Ioo p r (subdivTime_mem hI j ht')) e
    exact mul_left_cancel₀ (sub_pos.2 q).ne' (add_left_cancel this)
  edge_mem j t ht := by
    have hI : τ ∈ Ioo (0 : ℝ) 1 := ⟨H.zero_lt.trans hτ.1, hτ.2.trans H.lt_one⟩
    obtain ⟨p, -, r⟩ := subdivInterval (e₀ := e₀) hI j
    have hx := subdivTime_mem (e₀ := e₀) hI j ht
    obtain ⟨hU, hV⟩ := G.edge_mem (subdivEdge e₀ j) _ (Ioo_subset_Ioo p r hx)
    refine ⟨hU, ?_⟩
    rintro ⟨w, hw⟩
    induction w using Fin.lastCases with
    | last =>
      obtain ⟨h1, h2⟩ := eq_of_edge_eq G (Ioo_subset_Ioo p r hx) (Ioo_subset_Icc_self hI)
        (by simpa [subdivData] using hw.symm)
      exact subdivTime_ne hI h1.symm hx h2.symm
    | cast w => exact hV ⟨w, by simpa [subdivData] using hw⟩
  edge_disjoint j j' hne t ht t' ht' e := by
    have hI : τ ∈ Ioo (0 : ℝ) 1 := ⟨H.zero_lt.trans hτ.1, hτ.2.trans H.lt_one⟩
    obtain ⟨p, -, r⟩ := subdivInterval (e₀ := e₀) hI j
    obtain ⟨p', -, r'⟩ := subdivInterval (e₀ := e₀) hI j'
    have hx := subdivTime_mem (e₀ := e₀) hI j ht
    have hx' := subdivTime_mem (e₀ := e₀) hI j' ht'
    obtain ⟨h1, h2⟩ := eq_of_edge_eq G (Ioo_subset_Ioo p r hx)
      (Ioo_subset_Icc_self (Ioo_subset_Ioo p' r' hx')) e
    exact hne (subdivTime_inj h1.symm hx (h2 ▸ hx'))
  nodup_halfEdges v := by
    induction v using Fin.lastCases with
    | last =>
      simp [subdivData, subdivHalves]
    | cast v =>
      simpa [subdivData, subdivHalves] using (G.nodup_halfEdges v).map subdivHalf_injective
  mem_halfEdges v x := by
    suffices key : ∀ (v : Fin (G.numVertices + 1)) (j : Fin (G.numEdges + 1)) (β : Bool),
        ((j, β) ∈ subdivHalves e₀ G.halfEdges v ↔
          cond β
            ((Fin.lastCases (Fin.last G.numVertices) fun i => (G.source i).castSucc :
              Fin (G.numEdges + 1) → Fin (G.numVertices + 1)) j = v)
            ((Fin.lastCases (G.target e₀).castSucc fun i =>
              if i = e₀ then Fin.last G.numVertices else (G.target i).castSucc :
              Fin (G.numEdges + 1) → Fin (G.numVertices + 1)) j = v)) from key v x.1 x.2
    clear v x
    intro v j β
    have hcast : ∀ i, Fin.castSucc i ≠ Fin.last G.numEdges := fun i => (Fin.castSucc_lt_last i).ne
    have hcast' : ∀ i, Fin.castSucc i ≠ Fin.last G.numVertices :=
      fun i => (Fin.castSucc_lt_last i).ne
    induction v using Fin.lastCases with
    | last =>
      simp only [subdivHalves, Fin.lastCases_last]
      induction j using Fin.lastCases with
      | last => cases β <;> simp [hcast', (hcast e₀).symm]
      | cast i =>
        cases β
        · rcases eq_or_ne i e₀ with rfl | hne <;> simp [*]
        · simp [hcast, hcast']
    | cast v =>
      simp only [subdivHalves, Fin.lastCases_castSucc, List.mem_map]
      induction j using Fin.lastCases with
      | last =>
        cases β
        · simp only [Fin.lastCases_last, cond_false, Fin.castSucc_inj]
          refine ⟨?_, fun e => ⟨(e₀, false), (G.mem_halfEdges v _).2 e, by simp [subdivHalf]⟩⟩
          rintro ⟨x, hx, e⟩
          by_cases hx' : x = (e₀, false)
          · subst hx'; exact (G.mem_halfEdges v _).1 hx
          · simp [subdivHalf, hx', hcast] at e
        · refine iff_of_false ?_ (by simp [(hcast' v).symm])
          rintro ⟨x, -, e⟩
          by_cases hx' : x = (e₀, false)
          · simp [subdivHalf, hx'] at e
          · simp [subdivHalf, hx', hcast] at e
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        by_cases hib : (i, β) = (e₀, false)
        · obtain ⟨rfl, rfl⟩ : i = e₀ ∧ β = false := by simpa using hib
          refine iff_of_false ?_ (by simp [(hcast' v).symm])
          rintro ⟨x, -, e⟩
          by_cases hx' : x = (i, false)
          · simp [subdivHalf, hx', (hcast i).symm] at e
          · rw [subdivHalf, if_neg hx', Prod.mk.injEq, Fin.castSucc_inj] at e
            exact hx' (Prod.ext e.1 e.2)
        · have key : (∃ x ∈ G.halfEdges v, subdivHalf e₀ x = (i.castSucc, β)) ↔
              (i, β) ∈ G.halfEdges v := by
            refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ⟨_, h, by rw [subdivHalf, if_neg hib]⟩⟩
            by_cases hx' : x = (e₀, false)
            · simp [subdivHalf, hx', (hcast i).symm] at e
            · rw [subdivHalf, if_neg hx', Prod.mk.injEq, Fin.castSucc_inj] at e
              exact (Prod.ext e.1 e.2 : x = (i, β)) ▸ hx
          rw [key, G.mem_halfEdges]
          cases β
          · have : i ≠ e₀ := fun h => hib (h ▸ rfl)
            simp [this]
          · simp
  star v := by
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map, comp_def]
    exact exists_star_subdivide G hd H hτ col c v

end BordismPresentation.StringNets
