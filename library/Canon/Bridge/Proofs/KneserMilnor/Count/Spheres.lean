/-
Spheres of a system in normal position which cross edges, and spheres which do not.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Arcs
import Canon.Bridge.Proofs.KneserMilnor.Count.CircleCell
import Canon.Bridge.Proofs.KneserMilnor.Count.Position
import Canon.Bridge.Proofs.KneserMilnor.Count.Rim
import Canon.Bridge.Proofs.KneserMilnor.SphereCollar
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The spheres of a system in normal position

A sphere of a system in normal position either crosses an edge, or lies in a cell which meets no
edge.  On a sphere that crosses an edge every trace on a triangle reaches the sides, and the
crossings are linked by partners.  So a piece which holds neither a vertex nor a crossing is
planar: it lies in the ball of one of its spheres.

* `KneserMilnor.exists_ball_of_cell`, `KneserMilnor.IsLinked`.
* `KneserMilnor.IsPosition.exists_crossing_or_cell`.
* `KneserMilnor.IsPosition.exists_side_of_crossed`.
* `KneserMilnor.IsPosition.linked_of_mem_sphere`.
* `KneserMilnor.IsPosition.exists_crossing_of_not_isPlanar`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ}

/-- A sphere of a system in the injective image of an open convex set bounds a ball there, on one
side of a collar of the sphere. -/
theorem exists_ball_of_cell (hh : IsSphereSystem h) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {F : ℝ × ℝ × ℝ → N} (hF : ContinuousOn F U) (hFi : InjOn F U) {x : N}
    (hx : h x = 0) (hS : connectedComponentIn {u | h u = 0} x ⊆ F '' U) :
    ∃ (f : N → E3) (B : Set N) (c : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → N),
      IsOpen (F '' U) ∧ IsOpenEmbedding ((F '' U).domRestrict f) ∧ IsClosed B ∧ B ⊆ F '' U ∧
      IsOpenEmbedding c ∧ middle c = connectedComponentIn {u | h u = 0} x ∧
      (∀ v (s : Ioo (-1 : ℝ) 1),
        (0 ≤ h (c (v, s)) ↔ (s : ℝ) ≤ 0) ∧ (h (c (v, s)) = 0 ↔ (s : ℝ) = 0)) ∧
      middle c ⊆ B ∧ (∀ y ∈ B, y ∉ middle c → B ∈ 𝓝 y) ∧
      ((∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) < 0 → c (v, s) ∈ B) ∨
        ∀ v (s : Ioo (-1 : ℝ) 1), 0 < (s : ℝ) → c (v, s) ∈ B) := by
  classical
  have hopen : ∀ A ⊆ U, IsOpen A → IsOpen (F '' A) := fun A hAU hA =>
    isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) hA (hF.mono hAU) (hFi.mono hAU)
  have hemb := isOpenEmbedding_domRestrict hU hF hFi hopen
  have hW : IsOpen (F '' U) := hopen U subset_rfl hU
  let e : U ≃ₜ ↥(F '' U) := hemb.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict]))
  have he : ∀ u : U, (e u : N) = F u := fun _ => rfl
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let f : N → E3 := fun y => if hy : y ∈ F '' U then L (e.symm ⟨y, hy⟩ : U) else 0
  have hf : IsOpenEmbedding ((F '' U).domRestrict f) := by
    rw [show (F '' U).domRestrict f = fun y => L (e.symm y : U) from funext fun y => dif_pos y.2]
    exact L.toHomeomorph.isOpenEmbedding.comp
      (hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding)
  have hfF : ∀ u ∈ U, f (F u) = L u := fun u hu => by
    rw [show f (F u) = L (e.symm ⟨F u, mem_image_of_mem F hu⟩ : U) from
      dif_pos (mem_image_of_mem F hu)]
    rw [show (⟨F u, mem_image_of_mem F hu⟩ : ↥(F '' U)) = e ⟨u, hu⟩
      from Subtype.ext (he ⟨u, hu⟩).symm,
      e.symm_apply_apply]
  -- a collar inside the cell
  obtain ⟨c₀, hc₀, hmid₀, hs₀⟩ := hh.exists_collar hx
  obtain ⟨A, C, -, hC, hA, h0C, hAC⟩ := generalized_tube_lemma
    (s := univ (α := sphere (0 : E3) 1)) isCompact_univ
    (t := {(⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)}) isCompact_singleton (hW.preimage hc₀.continuous) (by
      rintro ⟨w, r⟩ ⟨-, hr⟩
      obtain rfl : r = ⟨0, by simp⟩ := hr
      exact hS (hmid₀.subset ⟨w, rfl⟩))
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hC _ (h0C rfl)
  have hm : 0 < min ε 1 := lt_min hε one_pos
  let σ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun r => ⟨min ε 1 * (r : ℝ), by
    have h1 : min ε 1 ≤ 1 := min_le_right _ _
    constructor <;> nlinarith [r.2.1, r.2.2]⟩
  have hσ : IsOpenEmbedding σ := isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp _
    ((Homeomorph.mulLeft₀ _ hm.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal :)
  let c : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → N := fun p => c₀ (p.1, σ p.2)
  have hc : IsOpenEmbedding c := hc₀.comp (IsOpenEmbedding.id.prodMap hσ)
  have hsgn : ∀ v (s : Ioo (-1 : ℝ) 1),
      (0 ≤ h (c (v, s)) ↔ (s : ℝ) ≤ 0) ∧ (h (c (v, s)) = 0 ↔ (s : ℝ) = 0) := fun v s => by
    refine ⟨(hs₀ v (σ s)).1.trans ⟨fun h1 => ?_, fun h1 => ?_⟩,
      (hs₀ v (σ s)).2.trans (by simp [σ, hm.ne'])⟩
    · exact le_of_not_gt fun h2 => (mul_pos hm h2).not_ge h1
    · exact mul_nonpos_iff.2 (.inl ⟨hm.le, h1⟩)
  have hmid : middle c = connectedComponentIn {u | h u = 0} x := by
    rw [← hmid₀, middle, middle]
    congr 1
    funext w
    simp [c, σ]
  have hcW : ∀ p, c p ∈ F '' U := fun p => hAC ⟨hA (mem_univ _), hεC (by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    calc |min ε 1 * (p.2 : ℝ) - 0| = min ε 1 * |(p.2 : ℝ)| := by
          rw [sub_zero, abs_mul, abs_of_pos hm]
      _ < min ε 1 * 1 := by
          exact mul_lt_mul_of_pos_left (abs_lt.2 p.2.2) hm
      _ ≤ ε := by rw [mul_one]; exact min_le_left _ _)⟩
  -- the ball of Brown
  have hd : IsOpenEmbedding (f ∘ c) := by
    have hc' : IsOpenEmbedding fun p => (⟨c p, hcW p⟩ : ↥(F '' U)) :=
      hW.isOpenEmbedding_subtypeVal.of_comp _ hc
    exact hf.comp hc'
  obtain ⟨B₀, hB₀, hB₀fr, hB₀i, hB₀o, hB₀cl, -⟩ :=
    Canon.exists_ball_of_collar one_lt_rank_space hd
  have hfr : frontier B₀ = f '' middle c := by rw [hB₀fr, middle, ← range_comp]; rfl
  have hLU : ∀ w, L w ∈ B₀ → w ∈ U := by
    intro w hw
    by_contra hwU
    obtain ⟨v₀, hv₀⟩ : Nonempty (sphere (0 : E3) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    obtain ⟨u₁, hu₁, -⟩ := hcW (⟨v₀, hv₀⟩, ⟨0, by simp⟩)
    obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point hUc hU hwU
    obtain ⟨d, hd0, hdl⟩ : ∃ d, d ≠ 0 ∧ 0 ≤ l d := ⟨w - u₁, fun e' => (hl u₁ hu₁).ne
      (by rw [sub_eq_zero.1 e']), by rw [map_sub]; linarith [hl u₁ hu₁]⟩
    -- a ray from the point misses the cell
    have hray : ∀ r : ℝ, 0 ≤ r → L (w + r • d) ∉ frontier B₀ := by
      intro r hr hfr'
      rw [hfr] at hfr'
      obtain ⟨_, ⟨v, rfl⟩, hy⟩ := hfr'
      obtain ⟨u, hu, hFu⟩ := hcW (v, ⟨0, by simp⟩)
      simp only at hy
      rw [← hFu, hfF u hu] at hy
      have h1 := hl u hu
      rw [L.injective hy, map_add, map_smul, smul_eq_mul] at h1
      nlinarith
    have hpre : IsPreconnected ((fun r : ℝ => L (w + r • d)) '' Ici 0) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have hin : (fun r : ℝ => L (w + r • d)) '' Ici 0 ⊆ interior B₀ := by
      refine hpre.subset_left_of_subset_union isOpen_interior hB₀.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) ?_
        ⟨L w, ⟨0, self_mem_Ici, by simp⟩, by_contra fun hn => hray 0 le_rfl (by
          rw [zero_smul, add_zero]; exact ⟨subset_closure hw, hn⟩)⟩
      rintro _ ⟨r, hr, rfl⟩
      by_cases hy : L (w + r • d) ∈ B₀
      · exact .inl (by_contra fun hn => hray r hr ⟨subset_closure hy, hn⟩)
      · exact .inr hy
    obtain ⟨M, hM⟩ := hB₀.isBounded.exists_norm_le
    have hLd : 0 < ‖L d‖ := norm_pos_iff.2 fun e' => hd0 (L.injective (e'.trans (map_zero L).symm))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hw)
    have hr0 : 0 ≤ (M + ‖L w‖ + 1) / ‖L d‖ := by positivity
    have h2 := hM _ (interior_subset (hin ⟨_, hr0, rfl⟩))
    simp only [map_add, map_smul] at h2
    have h3 := norm_le_add_norm_add (((M + ‖L w‖ + 1) / ‖L d‖) • L d) (L w)
    rw [norm_smul, Real.norm_of_nonneg hr0, div_mul_cancel₀ _ hLd.ne', add_comm (_ • L d)] at h3
    linarith
  set B := F '' (L ⁻¹' B₀)
  have hBU : L ⁻¹' B₀ ⊆ U := fun w hw => hLU w hw
  have hBc : IsClosed B := ((L.toHomeomorph.isCompact_preimage.2 hB₀).image_of_continuousOn
    (hF.mono hBU)).isClosed
  have hBiff : ∀ y ∈ F '' U, (f y ∈ B₀ ↔ y ∈ B) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hfF u hu]
    exact ⟨fun hm' => mem_image_of_mem F hm', fun ⟨u', hu', he'⟩ =>
      hFi (hBU hu') hu he' ▸ hu'⟩
  have hmidB : middle c ⊆ B := fun y hy => by
    have hyW : y ∈ F '' U := hS (hmid.subset hy)
    exact (hBiff y hyW).1 (hB₀.isClosed.frontier_subset (hfr.ge (mem_image_of_mem f hy)))
  have hint : ∀ y ∈ B, y ∉ middle c → B ∈ 𝓝 y := by
    rintro _ ⟨w, hw, rfl⟩ hym
    have hwi : L w ∈ interior B₀ := by
      by_contra hn
      obtain ⟨y, hy, hyw⟩ := hfr.subset (show L w ∈ frontier B₀ from ⟨subset_closure hw, hn⟩)
      obtain ⟨u, hu, rfl⟩ := hS (hmid.subset hy)
      rw [hfF u hu] at hyw
      exact hym (L.injective hyw ▸ hy)
    refine mem_of_superset ((hopen _ ((preimage_mono interior_subset).trans hBU)
      (isOpen_interior.preimage L.continuous)).mem_nhds (mem_image_of_mem F hwi))
      (image_mono (preimage_mono interior_subset))
  -- the sides of the collar
  have hhalf : ∀ T : Set ℝ, T.OrdConnected → (0 : ℝ) ∉ T →
      f '' (c '' (univ ×ˢ (Subtype.val ⁻¹' T))) ⊆ interior B₀ ∨
        f '' (c '' (univ ×ˢ (Subtype.val ⁻¹' T))) ⊆ B₀ᶜ := fun T hT hT0 => by
    have hpre := (isPreconnected_image_collar hc.continuous hT).image f
      ((continuousOn_iff_continuous_domRestrict.2 hf.continuous).mono (by
        rintro _ ⟨p, -, rfl⟩; exact hcW p))
    refine hpre.subset_or_subset isOpen_interior hB₀.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) ?_
    rintro _ ⟨_, ⟨⟨v, r⟩, ⟨-, hr⟩, rfl⟩, rfl⟩
    by_cases hy : f (c (v, r)) ∈ B₀
    · refine .inl (by_contra fun hn => ?_)
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hfr.subset
        (show f (c (v, r)) ∈ frontier B₀ from ⟨subset_closure hy, hn⟩)
      have h2 := congrArg (fun q : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 => (q.2 : ℝ))
        (hd.injective hu)
      simp only at h2
      exact hT0 (h2 ▸ hr)
    · exact .inr hy
  have hin : ∀ {T : Set ℝ}, f '' (c '' (univ ×ˢ (Subtype.val ⁻¹' T))) ⊆ interior B₀ →
      ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ∈ T → c (v, s) ∈ B := fun {T} hT v s hs =>
    (hBiff _ (hcW _)).1 (interior_subset (hT
      (mem_image_of_mem f (mem_image_of_mem c ⟨mem_univ _, hs⟩))))
  refine ⟨f, B, c, hW, hf, hBc, image_mono hBU, hc, hmid, hsgn, hmidB, hint, ?_⟩
  rcases hhalf (Iio 0) ordConnected_Iio (by simp) with hn | hn
  · exact .inl fun v s hs => hin hn v s hs
  rcases hhalf (Ioi 0) ordConnected_Ioi (by simp) with hp' | hp'
  · exact .inr fun v s hs => hin hp' v s hs
  -- both halves outside would leave the sphere off the closure of the inside
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : E3) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hmem : (f ∘ c) (v₀, ⟨0, by simp⟩) ∈ closure (interior B₀) :=
    hB₀cl.symm ▸ hB₀.isClosed.frontier_subset
      (hfr.ge (mem_image_of_mem f (mem_range_self v₀)))
  obtain ⟨_, ⟨⟨v, r⟩, rfl⟩, hri⟩ :=
    mem_closure_iff.1 hmem _ hd.isOpen_range (mem_range_self _)
  rcases lt_trichotomy (r : ℝ) 0 with hr | hr | hr
  · exact absurd (interior_subset hri) (hn ⟨_, ⟨(v, r), ⟨mem_univ _, hr⟩, rfl⟩, rfl⟩)
  · obtain rfl : r = ⟨0, by simp⟩ := Subtype.ext hr
    exact absurd hri (hfr.ge (mem_image_of_mem f (mem_range_self v))).2
  · exact absurd (interior_subset hri) (hp' ⟨_, ⟨(v, r), ⟨mem_univ _, hr⟩, rfl⟩, rfl⟩)

/-- The crossings `a` and `b` are linked by partners. -/
def IsLinked (K : SimplicialComplex ℝ E) (f : E → ℝ) : E → E → Prop :=
  Relation.ReflTransGen fun a b => ∃ s ∈ K.faces, s.card = 3 ∧ ArePartners (fun _ => f) 1 s a b

namespace IsPosition

omit [FiniteDimensional ℝ E] [DecidableEq E] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A component of the zeros in a face goes into one sphere. -/
theorem image_component_subset_sphere (hp : IsPosition K φ h) {s : Finset E} (hs : s ∈ K.faces)
    {x y : E}
    (hy : y ∈ connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x) :
    φ y ∈ connectedComponentIn {u | h u = 0} (φ x) := by
  have hsub := connectedComponentIn_subset ({z | h (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x
  refine (isPreconnected_connectedComponentIn.image φ (hp.continuousOn_map.mono
    ((hsub.trans inter_subset_right).trans (K.convexHull_subset_space hs)))
    ).subset_connectedComponentIn (mem_image_of_mem φ
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)))
    (by rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).1) (mem_image_of_mem φ hy)

/-- In a tetrahedron a component of the zeros holds a crossing, or its sphere is in a cell. -/
theorem exists_crossing_or_cell (hp : IsPosition K φ h) {T : Finset E} (hT : T ∈ K.faces)
    (h4 : T.card = 4) {x : E} (hx : x ∈ {z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) :
    (∃ a ∈ connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) x,
      IsCrossing K (h ∘ φ) a) ∨
    ∃ (V U : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → N), IsCompact V ∧ Convex ℝ V ∧ IsOpen U ∧
      Convex ℝ U ∧ U ⊆ V ∧ ContinuousOn F V ∧ InjOn F V ∧ MapsTo F V (φ '' K.space) ∧
      connectedComponentIn {u | h u = 0} (φ x) ⊆ F '' U ∧
      ∀ v ∈ U, ∀ t ∈ K.faces, t.card ≤ 2 → F v ∉ φ '' convexHull ℝ (t : Set E) := by
  set C := connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) x
  by_cases hb : ∃ y ∈ C, ∃ v ∈ T, y ∈ convexHull ℝ ((T : Set E) \ {v})
  swap
  · push Not at hb
    exact .inr (exists_cell_of_inner_component hp.isMesh hp.isSmoothNear hp.isTransverseTo
      hp.zeros_subset hT h4 hx hb)
  obtain ⟨y, hyC, v, hv, hyv⟩ := hb
  rw [← Finset.coe_erase] at hyv
  have h3 : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, h4]
  have hs : T.erase v ∈ K.faces :=
    K.down_closed hT (T.erase_subset v) (Finset.card_pos.1 (by omega))
  have hy : y ∈ {z | h (φ z) = 0} ∩ convexHull ℝ ((T.erase v : Finset E) : Set E) :=
    ⟨(connectedComponentIn_subset _ _ hyC).1, hyv⟩
  set D := connectedComponentIn ({z | h (φ z) = 0} ∩
    convexHull ℝ ((T.erase v : Finset E) : Set E)) y
  by_cases hside : ∃ a ∈ D, ∃ p ∈ T.erase v, a ∈ convexHull ℝ (((T.erase v).erase p : Finset E) :
      Set E)
  · -- the trace reaches a side
    obtain ⟨a, haD, hap⟩ := hside
    obtain ⟨p, hp', q, hq', hpq, hapq⟩ := (exists_side_iff h3 a).1 hap
    refine .inl ⟨a, ?_, (connectedComponentIn_subset _ _ haD).1, {p, q}, ?_, Finset.card_pair hpq,
      by rwa [Finset.coe_pair, convexHull_pair]⟩
    · exact (connectedComponentIn_eq hyC).ge (connectedComponentIn_mono y (inter_subset_inter_right
        _ (convexHull_mono (Finset.coe_subset.2 (T.erase_subset v)))) haD)
    · exact K.down_closed hs (Finset.insert_subset hp' (Finset.singleton_subset_iff.2 hq'))
        (Finset.insert_nonempty _ _)
  push Not at hside
  obtain ⟨V, U, F, hV⟩ := exists_cell_of_trace_circle hp.isMesh hp.isSmoothNear hp.isTransverseTo
    hp.zeros_subset hs h3 hy
    (fun z hz p hp' => by rw [← Finset.coe_erase]; exact hside z hz p hp')
    fun T' hT' h4' hsT' => by
      obtain ⟨w, hw, hws⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (T.erase v).card < T'.card by omega)
      exact hp.hasDiscRims T' hT' h4' y
        ⟨hy.1, convexHull_mono (Finset.coe_subset.2 hsT') hy.2⟩
        ⟨w, hw, convexHull_mono (show ((T.erase v : Finset E) : Set E) ⊆ (T' : Set E) \ {w} from
          fun u hu => ⟨hsT' hu, fun he => hws (mem_singleton_iff.1 he ▸ hu)⟩) hy.2⟩
  refine .inr ⟨V, U, F, ?_⟩
  rwa [connectedComponentIn_eq (hp.image_component_subset_sphere hT hyC)]

/-- On a sphere with a crossing the components in the tetrahedra hold crossings. -/
theorem exists_crossing_of_crossed (hp : IsPosition K φ h) {T : Finset E} (hT : T ∈ K.faces)
    (h4 : T.card = 4) {x : E} (hx : x ∈ {z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) {c : E}
    (hc : IsCrossing K (h ∘ φ) c) (hcS : φ c ∈ connectedComponentIn {u | h u = 0} (φ x)) :
    ∃ a ∈ connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) x,
      IsCrossing K (h ∘ φ) a := by
  refine (hp.exists_crossing_or_cell hT h4 hx).resolve_right ?_
  rintro ⟨V, U, F, -, -, -, -, -, -, -, -, hS, hno⟩
  obtain ⟨u, hu, hcu⟩ := hS hcS
  obtain ⟨-, t, ht, h2, hct⟩ := hc
  exact hno u hu t ht h2.le (hcu ▸ mem_image_of_mem φ hct)

/-- On a sphere with a crossing every trace on a triangle reaches a side. -/
theorem exists_side_of_crossed (hp : IsPosition K φ h) {s : Finset E} (hs : s ∈ K.faces)
    (h3 : s.card = 3) {x : E} (hx : x ∈ {z | h (φ z) = 0} ∩ convexHull ℝ (s : Set E)) {c : E}
    (hc : IsCrossing K (h ∘ φ) c) (hcS : φ c ∈ connectedComponentIn {u | h u = 0} (φ x)) :
    ∃ a ∈ connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x,
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := by
  rcases hp.isTransverseTo.component hp.isSmoothNear hs h3 hx with ⟨e, he⟩ | ⟨-, hoff⟩
  · exact ⟨_, (e ⟨0, left_mem_Icc.2 zero_le_one⟩).2, (exists_side_iff h3 _).1
      ((he _).2 (.inl rfl))⟩
  obtain ⟨V, U, F, -, -, -, -, -, -, -, -, hS, hno⟩ :=
    exists_cell_of_trace_circle hp.isMesh hp.isSmoothNear hp.isTransverseTo hp.zeros_subset hs h3
      hx (fun z hz p hp' => by rw [← Finset.coe_erase]; exact hoff z hz p hp') fun T hT h4 hsT => by
      obtain ⟨w, hw, hws⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show s.card < T.card by omega)
      exact hp.hasDiscRims T hT h4 x
        ⟨hx.1, convexHull_mono (Finset.coe_subset.2 hsT) hx.2⟩
        ⟨w, hw, convexHull_mono (show (s : Set E) ⊆ (T : Set E) \ {w} from
          fun u hu => ⟨hsT hu, fun he => hws (mem_singleton_iff.1 he ▸ hu)⟩) hx.2⟩
  obtain ⟨u, hu, hcu⟩ := hS hcS
  obtain ⟨-, t, ht, h2, hct⟩ := hc
  exact absurd (hcu ▸ mem_image_of_mem φ hct) (hno u hu t ht h2.le)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The crossings on one component of the zeros in a tetrahedron are linked along its rim. -/
theorem linked_of_mem_component (hp : IsPosition K φ h) {T : Finset E} (hT : T ∈ K.faces)
    (h4 : T.card = 4) {a b : E} (ha : IsCrossing K (h ∘ φ) a) (hb : IsCrossing K (h ∘ φ) b)
    (haT : a ∈ convexHull ℝ (T : Set E))
    (hab : b ∈ connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) a) :
    IsLinked K (h ∘ φ) a b := by
  obtain ⟨p, hp', q, hq', hpq, hapq⟩ := exists_side_of_mem hp.isTransverseTo hT ha haT
  obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p, q} : Finset E).card < T.card by rw [Finset.card_pair hpq, h4]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
  obtain ⟨e, he⟩ := hp.hasDiscRims T hT h4 a ⟨ha.1, haT⟩ ⟨v, hv, segment_subset_convexHull
    (show p ∈ (T : Set E) \ {v} from ⟨hp', Ne.symm hv'.1⟩)
    (show q ∈ (T : Set E) \ {v} from ⟨hq', Ne.symm hv'.2⟩) hapq⟩
  exact Relation.ReflTransGen.mono
    (r := fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ s ⊆ T ∧ ArePartners (fun _ => h ∘ φ) 1 s x y)
    (fun x y ⟨s, hs, h3, _, hxy⟩ => ⟨s, hs, h3, hxy⟩) a b
    (reflTransGen_of_rim hp.isTransverseTo hp.isSmoothNear hT h4 ha hb e he hab)

/-- The crossings on one sphere are linked. -/
theorem linked_of_mem_sphere (hp : IsPosition K φ h) {a b : E} (ha : IsCrossing K (h ∘ φ) a)
    (hb : IsCrossing K (h ∘ φ) b)
    (hab : φ b ∈ connectedComponentIn {u | h u = 0} (φ a)) : IsLinked K (h ∘ φ) a b := by
  set Z := {z | h (φ z) = 0}
  set S := connectedComponentIn {u | h u = 0} (φ a)
  let cp : E × Finset E → Set E := fun i =>
    connectedComponentIn (Z ∩ convexHull ℝ (i.2 : Set E)) i.1
  set A : Set (E × Finset E) := {i | IsCrossing K (h ∘ φ) i.1 ∧ i.2 ∈ K.faces ∧ i.2.card = 4 ∧
    i.1 ∈ convexHull ℝ (i.2 : Set E) ∧ φ i.1 ∈ S}
  have hA : A.Finite :=
    (hp.finite_crossings.prod hp.isMesh.finite).subset fun i hi => ⟨hi.1, hi.2.1⟩
  have htetra : ∀ y ∈ S, ∃ T ∈ K.faces, T.card = 4 ∧ ∃ x ∈ convexHull ℝ (T : Set E), φ x = y :=
    fun y hy => hp.isMesh.isSmoothComplex.exists_mem_tetrahedron
      (hp.zeros_subset (connectedComponentIn_subset _ _ hy))
  have hcrossT : ∀ c, IsCrossing K (h ∘ φ) c → φ c ∈ S → ∃ T, (c, T) ∈ A := by
    intro c hc hcS
    obtain ⟨T, hT, h4, x, hx, hxc⟩ := htetra _ hcS
    obtain ⟨-, t, ht, -, hct⟩ := id hc
    obtain rfl := hp.isMesh.injOn (K.convexHull_subset_space hT hx)
      (K.convexHull_subset_space ht hct) hxc
    exact ⟨T, hc, hT, h4, hx, hcS⟩
  have hclosed : ∀ i ∈ A, IsClosed (φ '' cp i) := fun i hi => by
    have hcl : IsClosed (cp i) := by
      refine isClosed_componentIn ?_ _
      rw [inter_comm]
      exact (hp.continuousOn.mono (K.convexHull_subset_space hi.2.1)
        ).preimage_isClosed_of_isClosed (i.2.finite_toSet.isCompact_convexHull
          (𝕜 := ℝ)).isClosed isClosed_singleton
    have hsub := (connectedComponentIn_subset (Z ∩ convexHull ℝ (i.2 : Set E)) i.1).trans
      inter_subset_right
    exact (((i.2.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset hcl
      hsub).image_of_continuousOn
        (hp.continuousOn_map.mono (hsub.trans (K.convexHull_subset_space hi.2.1)))).isClosed
  have hcov : S ⊆ ⋃ i ∈ A, φ '' cp i := by
    intro y hy
    obtain ⟨T, hT, h4, x, hx, rfl⟩ := htetra y hy
    have hx' : x ∈ Z ∩ convexHull ℝ (T : Set E) :=
      ⟨connectedComponentIn_subset {u | h u = 0} (φ a) hy, hx⟩
    obtain ⟨c, hc, hcc⟩ := hp.exists_crossing_of_crossed hT h4 hx' ha (by
      rw [← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn (show φ a ∈ {u | h u = 0} from ha.1))
    refine mem_biUnion (x := (c, T)) ⟨hcc, hT, h4, (connectedComponentIn_subset _ _ hc).2, ?_⟩
      (mem_image_of_mem φ ((connectedComponentIn_eq hc).le (mem_connectedComponentIn hx')))
    exact (connectedComponentIn_eq hy).ge (hp.image_component_subset_sphere hT hc)
  have hrel : ∀ i ∈ A, ∀ j ∈ A, (S ∩ (φ '' cp i ∩ φ '' cp j)).Nonempty →
      IsLinked K (h ∘ φ) i.1 j.1 := by
    rintro ⟨c, T⟩ ⟨hc, hT, h4, hcT, hcS⟩ ⟨d, T'⟩ ⟨hd, hT', h4', hdT, -⟩
      ⟨_, -, ⟨x, hxc, rfl⟩, x', hxd, he⟩
    simp only at h4 h4'
    obtain rfl := hp.isMesh.injOn (K.convexHull_subset_space hT'
      (connectedComponentIn_subset _ _ hxd).2) (K.convexHull_subset_space hT
      (connectedComponentIn_subset _ _ hxc).2) he
    rcases eq_or_ne T T' with rfl | hne
    · refine hp.linked_of_mem_component hT h4 hc hd hcT ?_
      exact ((connectedComponentIn_eq hxc).trans (connectedComponentIn_eq hxd).symm).ge
        (mem_connectedComponentIn ⟨hd.1, hdT⟩)
    have hxT := connectedComponentIn_subset _ _ hxc
    have hxT' := connectedComponentIn_subset _ _ hxd
    -- a crossing on both components
    obtain ⟨e, he, heT, heT'⟩ : ∃ e, IsCrossing K (h ∘ φ) e ∧ e ∈ cp (c, T) ∧ e ∈ cp (d, T') := by
      rcases (show (T ∩ T').card ≤ 2 ∨ (T ∩ T').card = 3 by
        have : (T ∩ T').card < T.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun e => hne
            (Finset.eq_of_subset_of_card_le (e ▸ Finset.inter_subset_right) (by omega))⟩)
        omega) with hle | h3
      · exact ⟨x', isCrossing_of_mem_two hp.isTransverseTo hT hT' hle hxT.1 hxT.2 hxT'.2, hxc, hxd⟩
      have hs : T ∩ T' ∈ K.faces := K.down_closed hT Finset.inter_subset_left
        (Finset.card_pos.1 (by omega))
      have hxs : x' ∈ convexHull ℝ ((T ∩ T' : Finset E) : Set E) := by
        rw [Finset.coe_inter]
        exact K.inter_subset_convexHull hT hT' ⟨hxT.2, hxT'.2⟩
      obtain ⟨e, he, p, hp', q, hq', hpq, hepq⟩ := hp.exists_side_of_crossed hs h3
        ⟨hxT.1, hxs⟩ hc
        ((connectedComponentIn_eq (hp.image_component_subset_sphere hT hxc)).le
          (mem_connectedComponentIn (show φ c ∈ {u | h u = 0} from hc.1)))
      refine ⟨e, ⟨(connectedComponentIn_subset _ _ he).1, {p, q}, K.down_closed hs
        (Finset.insert_subset hp' (Finset.singleton_subset_iff.2 hq')) (Finset.insert_nonempty _ _),
        Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩, ?_, ?_⟩
      · exact (connectedComponentIn_eq hxc).ge (connectedComponentIn_mono _
          (inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2
            Finset.inter_subset_left))) he)
      · exact (connectedComponentIn_eq hxd).ge (connectedComponentIn_mono _
          (inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2
            Finset.inter_subset_right))) he)
    refine (hp.linked_of_mem_component hT h4 hc he hcT heT).trans
      (hp.linked_of_mem_component hT' h4' he hd (connectedComponentIn_subset _ _ heT').2 ?_)
    exact (connectedComponentIn_eq heT').le (mem_connectedComponentIn ⟨hd.1, hdT⟩)
  obtain ⟨Ta, hTa⟩ := hcrossT a ha (mem_connectedComponentIn ha.1)
  obtain ⟨Tb, hTb⟩ := hcrossT b hb hab
  have hmeet : ∀ i ∈ A, (S ∩ φ '' cp i).Nonempty := fun i hi =>
    ⟨φ i.1, hi.2.2.2.2, mem_image_of_mem φ (mem_connectedComponentIn ⟨hi.1.1, hi.2.2.2.1⟩)⟩
  exact (reflTransGen_of_isPreconnected isPreconnected_connectedComponentIn hA hclosed hcov hrel
    hTa hTb (hmeet _ hTa) (hmeet _ hTb)).lift' Prod.fst fun _ _ h' => h'

/-- A piece meeting the inside of the mesh which is not planar and holds no vertex holds a
crossing. -/
theorem exists_crossing_of_not_isPlanar (hp : IsPosition K φ h) {x₀ : N} (hx₀ : 0 ≤ h x₀)
    (hint : x₀ ∈ interior (φ '' K.space)) (hplanar : ¬ IsPlanar (piece h x₀))
    (hv : ∀ v, {v} ∈ K.faces → φ v ∉ piece h x₀) :
    ∃ a, IsCrossing K (h ∘ φ) a ∧ φ a ∈ piece h x₀ := by
  classical
  by_contra! hnone
  set P := piece h x₀
  have hx₀P : x₀ ∈ P := mem_connectedComponentIn hx₀
  have hPc : IsClosed P := isClosed_piece hp.isSphereSystem.contMDiff.continuous x₀
  obtain ⟨T, hT, h4, z₀, hz₀, hzx⟩ := hp.isMesh.isSmoothComplex.exists_mem_tetrahedron hint
  obtain ⟨v, hvT⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  have hvK : {v} ∈ K.faces := K.down_closed hT (by simpa using hvT) (Finset.singleton_nonempty v)
  set γ : ℝ → E := fun t => AffineMap.lineMap z₀ v t
  have hγT : MapsTo γ (Icc 0 1) (convexHull ℝ (T : Set E)) := fun t ht =>
    (convex_convexHull ℝ _).segment_subset hz₀ (subset_convexHull ℝ _ hvT)
      (segment_eq_image_lineMap ℝ z₀ v ▸ mem_image_of_mem _ ht)
  set g : ℝ → N := φ ∘ γ
  have hg : ContinuousOn g (Icc 0 1) := hp.continuousOn_map.comp
    AffineMap.lineMap_continuous.continuousOn fun t ht => K.convexHull_subset_space hT (hγT ht)
  -- the last time in the piece
  set A := Icc (0 : ℝ) 1 ∩ g ⁻¹' P
  have hAc : IsClosed A := hg.preimage_isClosed_of_isClosed isClosed_Icc hPc
  have hA0 : (0 : ℝ) ∈ A := ⟨left_mem_Icc.2 zero_le_one, by simp [g, γ, hzx, hx₀P]⟩
  have hAb : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  set t₀ := sSup A
  obtain ⟨ht₀, ht₀P⟩ : t₀ ∈ A := hAc.csSup_mem ⟨0, hA0⟩ hAb
  have ht₀1 : t₀ < 1 := ht₀.2.lt_of_ne fun e => hv v hvK (by
    simpa [g, γ, e] using ht₀P)
  have hafter : ∀ t, t₀ < t → t ≤ 1 → g t ∉ P := fun t h1 h2 hmem =>
    h1.not_ge (le_csSup hAb ⟨⟨ht₀.1.trans h1.le, h2⟩, hmem⟩)
  have hright : ∀ t, 0 ≤ t → t < 1 → ∀ W, IsOpen W → g t ∈ W →
      ∃ s, t < s ∧ s ≤ 1 ∧ g s ∈ W := fun t h0 h1 W hW hmem => by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hg t ⟨h0, h1.le⟩).eventually (hW.mem_nhds hmem))
    refine ⟨min 1 (t + ε / 2), lt_min h1 (by linarith), min_le_left _ _, hball ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right (1 : ℝ) (t + ε / 2), lt_min h1
        (show t < t + ε / 2 by linarith)]
    · exact ⟨h0.trans (lt_min h1 (by linarith)).le, min_le_left _ _⟩
  have hzero : h (g t₀) = 0 := by
    by_contra hne
    have hpos : 0 < h (g t₀) :=
      lt_of_le_of_ne (connectedComponentIn_subset {u | 0 ≤ h u} x₀ ht₀P) (Ne.symm hne)
    obtain ⟨W, hW, hWo, htW⟩ := eventually_nhds_iff.1
      ((hp.isSphereSystem.eventually_mem_piece ht₀P).and
        (hp.isSphereSystem.contMDiff.continuous.continuousAt.eventually_const_lt hpos))
    obtain ⟨s, h1, h2, hsW⟩ := hright t₀ ht₀.1 ht₀1 W hWo htW
    exact hafter s h1 h2 ((hW _ hsW).1 (hW _ hsW).2.le)
  -- its sphere lies in a cell, as the piece has no crossing
  have hSP : connectedComponentIn {u | h u = 0} (g t₀) ⊆ P := by
    rw [show P = piece h (g t₀) from piece_eq_of_mem ht₀P]
    exact connectedComponentIn_mono _ fun u (hu : h u = 0) => hu.ge
  rcases hp.exists_crossing_or_cell hT h4 (x := γ t₀) ⟨hzero, hγT ht₀⟩ with
    ⟨a, ha, hac⟩ | ⟨V, U, F, -, -, hU, hUc, hUV, hF, hFi, -, hS, hno⟩
  · exact hnone a hac (hSP (hp.image_component_subset_sphere hT ha))
  obtain ⟨f, B, c, hW, hf, hBc, hBW, hc, hmid, hsgn, hmidB, hBint, hside⟩ :=
    exists_ball_of_cell hp.isSphereSystem hU hUc (hF.mono hUV) (hFi.mono hUV) hzero hS
  have hmidP : middle c ⊆ P := hmid.trans_subset hSP
  have hrange : ∀ y ∈ middle c, range c ∈ 𝓝 y := fun y ⟨u, hu⟩ =>
    hc.isOpen_range.mem_nhds ⟨_, hu⟩
  rcases hside with hin | hneg
  · -- the piece is in the ball
    refine hplanar ⟨F '' U, hW, ?_, f, hf⟩
    have hsub : P ⊆ B := by
      intro y hy
      by_contra hyB
      have hopen : ∀ z ∈ P ∩ B, ∀ᶠ u in 𝓝 z, u ∈ P → u ∈ B := by
        rintro z ⟨-, hzB⟩
        by_cases hzm : z ∈ middle c
        · filter_upwards [hrange z hzm] with u ⟨⟨w, r⟩, hwr⟩ hu
          subst hwr
          rcases (((hsgn w r).1.1 (connectedComponentIn_subset {q | 0 ≤ h q} x₀ hu)).lt_or_eq) with
            hr | hr
          · exact hin w r hr
          · exact hmidB ⟨w, by rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = r from
              Subtype.ext hr.symm]⟩
        · filter_upwards [hBint z hzB hzm] with u hu _ using hu
      obtain ⟨z, hzP, hz1, hz2⟩ := (isPreconnected_connectedComponentIn : IsPreconnected P)
        (interior {u | u ∈ P → u ∈ B}) Bᶜ isOpen_interior hBc.isOpen_compl
        (fun z hz => by
          by_cases hzB : z ∈ B
          · exact .inl (mem_interior_iff_mem_nhds.2 (hopen z ⟨hz, hzB⟩))
          · exact .inr hzB)
        (by
          have hgB : g t₀ ∈ B := hmidB (hmid.symm.subset (mem_connectedComponentIn hzero))
          exact ⟨g t₀, ht₀P, mem_interior_iff_mem_nhds.2 (hopen _ ⟨ht₀P, hgB⟩)⟩)
        ⟨y, hy, hyB⟩
      exact hz2 (interior_subset hz1 hzP)
    exact hsub.trans hBW
  · -- the segment leaves the ball on the positive side
    set A' := Icc t₀ 1 ∩ g ⁻¹' B
    have hA'c : IsClosed A' := (hg.mono (Icc_subset_Icc_left ht₀.1)).preimage_isClosed_of_isClosed
      isClosed_Icc hBc
    have hA'0 : t₀ ∈ A' :=
      ⟨left_mem_Icc.2 ht₀1.le, hmidB (hmid.symm.subset (mem_connectedComponentIn hzero))⟩
    have hA'b : BddAbove A' := ⟨1, fun t ht => ht.1.2⟩
    obtain ⟨ht₁, ht₁B⟩ : sSup A' ∈ A' := hA'c.csSup_mem ⟨t₀, hA'0⟩ hA'b
    set t₁ := sSup A'
    have ht₁1 : t₁ < 1 := ht₁.2.lt_of_ne fun e => by
      obtain ⟨u, hu, hFu⟩ := hBW ht₁B
      exact hno u hu {v} hvK (by simp) ⟨v, by simp, by simp [hFu, g, γ, e]⟩
    have hafter' : ∀ t, t₁ < t → t ≤ 1 → g t ∉ B := fun t h1 h2 hmem =>
      h1.not_ge (le_csSup hA'b ⟨⟨ht₁.1.trans h1.le, h2⟩, hmem⟩)
    have h0t₁ := ht₀.1.trans ht₁.1
    by_cases hzm : g t₁ ∈ middle c
    · obtain ⟨s, h1, h2, ⟨w, r⟩, hwr⟩ :=
        hright t₁ h0t₁ ht₁1 _ hc.isOpen_range (mem_of_mem_nhds (hrange _ hzm))
      have hr : (r : ℝ) < 0 := by
        rcases lt_trichotomy (r : ℝ) 0 with hr | hr | hr
        · exact hr
        · refine absurd (hmidB ⟨w, ?_⟩) (hafter' s h1 h2)
          rw [← hwr, show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = r from Subtype.ext hr.symm]
        · exact absurd (hwr ▸ hneg w r hr) (hafter' s h1 h2)
      obtain ⟨u, hu⟩ := hzm
      refine hafter s (ht₁.1.trans_lt h1) h2 (hwr ▸ ?_)
      exact collar_mem_piece hc.continuous (fun v s => (hsgn v s).1.2) (v₀ := u)
        (hmidP (mem_range_self u)) w hr.le
    · obtain ⟨O, hOB, hO, hmem⟩ := mem_nhds_iff.1 (hBint _ ht₁B hzm)
      obtain ⟨s, h1, h2, hsO⟩ := hright t₁ h0t₁ ht₁1 O hO hmem
      exact hafter' s h1 h2 (hOB hsO)

end IsPosition

end KneserMilnor
