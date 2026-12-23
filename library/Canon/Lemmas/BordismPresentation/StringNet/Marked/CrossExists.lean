import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueNodes
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueShift
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossData
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossGerm
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Trim

/-!
# Every graph has small loops round a marked point

A small loop along the rim of a disc round a marked point, in which the edge from the marked point
is a ray, crosses this edge once and misses the graph otherwise, so it can be added to the graph.

## Main results

* `BordismPresentation.StringNets.exists_isCrossLoop_of_ray`: the graph with the loop.
* `BordismPresentation.StringNets.exists_isCrossLoop`: every graph has such loops.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u a

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {h : ℂ → S} {τ : ℝ}
  {I : Type a} {P : Set S} {v : I → ℝ → S} {V : I → C} {i : I}

omit [PivotalCategoryB C] in
/-- **The edge from a marked point is a ray** in a disc in which the arc there is one, and near the
marked point there is nothing else of the graph. -/
theorem exists_leg_ray {G : MarkedGraph σ P v V} (hd : IsEmbeddedDisc σ univ h)
    (hi : h squareCentre = v i 0) {q : ℝ} (hq : 0 < q) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hleg : ∀ s ∈ Icc (0 : ℝ) 1, v i (q * s) = h (AffineMap.lineMap squareCentre (rim τ) s)) :
    ∃ p e, G.1.vertex p = v i 0 ∧ G.1.halfEdges p = [(e, true)] ∧ G.1.vertexColour p = 0 ∧
      G.1.colour e = V i ∧ ∃ κ > 0, ∃ ε ∈ Ioc (0 : ℝ) 1, κ * ε ≤ 1 ∧
        (∀ s ∈ Icc 0 ε, G.1.edge e (κ * s) = h (AffineMap.lineMap squareCentre (rim τ) s)) ∧
        ∃ K, IsClosed K ∧ v i 0 ∉ K ∧ ∀ x ∈ G.1.support, x ∉ K →
          ∃ s ∈ Icc 0 (ε / 2), x = h (AffineMap.lineMap squareCentre (rim τ) s) := by
  obtain ⟨p, e, hp, hpe, hpc, hec, ε, hε, ψ, ψ0, ψm, ψc, -, hψ⟩ := G.2.leg i
  have hseg : MapsTo (AffineMap.lineMap (k := ℝ) squareCentre (rim τ)) (Icc 0 1) unitSquare :=
    fun s hs => isPiece_unitSquare.convex.lineMap_mem (openUnitSquare_subset squareCentre_mem)
      (rim_mem hτ).1 hs
  obtain ⟨ε₁, hε₁, h1, hqε⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ q * ε₁ ≤ ε :=
    ⟨min 1 (ε / q), lt_min one_pos (div_pos hε.1 hq), min_le_left _ _,
      (le_div_iff₀' hq).1 (min_le_right _ _)⟩
  have hqI : MapsTo (fun s => q * s) (Icc 0 ε₁) (Icc 0 ε) := fun s hs =>
    ⟨mul_nonneg hq.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hq.le).trans hqε⟩
  obtain ⟨κ, hκ, ε', hε', hκε, hlin⟩ := exists_linear_start (G.1.isPLPath e)
    (isPLMap_comp_affine hd.isPLMap (AffineMap.lineMap squareCentre (rim τ)) hseg) hε₁
    (ψ := fun s => ψ (q * s)) (by simpa using ψ0)
    (fun s hs t ht hst => ψm (hqI hs) (hqI ht) (mul_lt_mul_of_pos_left hst hq))
    (ψc.comp (by fun_prop) hqI) fun s hs =>
      (hψ _ (hqI hs)).trans (hleg s ⟨hs.1, hs.2.trans h1⟩)
  obtain ⟨K, hK, hpK, hVK, hrest⟩ := (hasPaths G.1).exists_rest p
    (mul_pos hκ (half_pos hε'.1))
  refine ⟨p, e, hp, hpe, hpc, hec, κ, hκ, ε', ⟨hε'.1, hε'.2.trans h1⟩, hκε, hlin, K, hK,
    hp ▸ hpK, fun x hx hxK => ?_⟩
  rcases hx with ⟨w, rfl⟩ | hx
  · refine ⟨0, ⟨le_rfl, (half_pos hε'.1).le⟩, ?_⟩
    rw [hVK w hxK, hp, AffineMap.lineMap_apply_zero, hi]
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨a, ha, s, hs, he⟩ := hrest j t ht hxK
    obtain rfl : a = (e, true) := by simpa [hpe] using ha
    have hsκ : s / κ ∈ Icc 0 (ε' / 2) := ⟨div_nonneg hs.1 hκ.le, (div_le_iff₀' hκ).2 hs.2⟩
    refine ⟨s / κ, hsκ, he.trans ?_⟩
    rw [← Function.comp_apply (f := h), ← hlin _ ⟨hsκ.1, hsκ.2.trans (half_le_self hε'.1.le)⟩,
      mul_div_cancel₀ _ hκ.ne']
    rfl

omit [T2Space S] [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [PivotalCategoryB C] in
/-- A graph that leaves the marked points does so with a loop across one of its edges. -/
theorem IsMarkedGraph.crossData {G : GraphData C S} (hG : IsMarkedGraph P v V G)
    {e : Fin G.numEdges} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {γ : ℝ → S} (h0 : γ 0 = G.edge e t₀)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P → ∃ i, v i 0 = γ t) {X : C}
    {c : 𝟙_ C ⟶ lineObj ((crossEnds e).map fun a => (crossEdgeColour G e X a.1, a.2))} :
    IsMarkedGraph P v V (crossData G e t₀ γ X c) where
  leg i := by
    obtain ⟨p, e', hp, hpe, hpc, hec, ε, hε, ψ, ψ0, ψm, ψc, -, hψ⟩ := hG.leg i
    obtain ⟨-, hlt, -⟩ := subdivInterval (e₀ := e) ht₀ e'.castSucc
    rw [subdivLo, Fin.lastCases_castSucc] at hlt
    set b := subdivHi e t₀ e'.castSucc with hb
    have hl : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.1.le⟩
    obtain ⟨δ, hδ, hδb⟩ : ∃ δ ∈ Ioc 0 ε, ψ δ ≤ b := by
      rcases le_or_gt (ψ ε) b with h | h
      · exact ⟨ε, ⟨hε.1, le_rfl⟩, h⟩
      · obtain ⟨δ, hδ, hδb⟩ := intermediate_value_Icc hε.1.le ψc ⟨ψ0.trans_le hlt.le, h.le⟩
        exact ⟨δ, ⟨hδ.1.lt_of_ne' fun h0 => hlt.ne' (hδb.symm.trans (h0 ▸ ψ0)), hδ.2⟩, hδb.le⟩
    have hI : Icc 0 δ ⊆ Icc 0 ε := Icc_subset_Icc_right hδ.2
    refine ⟨p.castSucc, e'.castSucc.castSucc, by simp [hp], by simp [hpe, crossHalf, subdivHalf],
      by simp [hpc], by simp [crossEdgeColour, hec], δ, ⟨hδ.1, hδ.2.trans hε.2⟩,
      fun t => ψ t / b, by simp [ψ0], fun s hs t ht hst =>
        div_lt_div_of_pos_right (ψm (hI hs) (hI ht) hst) hlt, (ψc.mono hI).div_const _,
      fun t ht => ⟨div_nonneg (ψ0.symm.trans_le (ψm.monotoneOn hl (hI ht) ht.1)) hlt.le,
        (div_le_one hlt).2 ((ψm.monotoneOn (hI ht) (hI ⟨hδ.1.le, le_rfl⟩) ht.2).trans hδb)⟩,
      fun t ht => ?_⟩
    simp only [Fin.snoc_castSucc, subdivEdge_castSucc, subdivLo, Fin.lastCases_castSucc, ← hb,
      sub_zero, zero_add]
    rw [mul_div_cancel₀ _ hlt.ne', hψ t (hI ht)]
  mem_range x hx hL := by
    rcases mem_support_crossData ht₀ h0 hL with hL | ⟨t, ht, rfl⟩
    exacts [hG.mem_range x hx hL, hγ t ht hx]

omit [Preadditive C] [PivotalCategoryB C] [T2Space S] in
/-- The rim of a small disc as a path from any of its points on. -/
theorem isFreeLoop_shrunkDisc (hd : IsEmbeddedDisc σ univ h) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    IsFreeLoop univ (ColouredGraph.empty (C := C) σ univ).toGraphData
      (shiftPath (shrunkDisc h r ∘ rim) τ) := by
  have hdr : IsEmbeddedDisc σ univ (shrunkDisc h r) := isEmbeddedDisc_comp_affine hd
    (AffineMap.homothety squareCentre r) (det_homothety_pos hr.1)
    fun z hz => homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hz
  refine IsFreeLoop.shift ⟨isPLPath_comp hdr RimLoop.isPLPath_rim fun t => (rim_mem · |>.1),
    by simp [RimLoop.rim_one, RimLoop.rim_zero], hdr.injOn.comp rim_injOn fun t ht =>
      (rim_mem (Ico_subset_Icc_self ht)).1, fun t _ => ⟨mem_univ _, ?_⟩⟩ hτ
  rintro (⟨v, -⟩ | hx)
  · exact v.elim0
  · exact (mem_iUnion.1 hx).choose.elim0

/-- **A loop round a marked point** along the rim of a small copy of a disc in which the graph is
the edge from the marked point only. -/
theorem exists_isCrossLoop_of_ray (hd : IsEmbeddedDisc σ univ h) (hi : h squareCentre = v i 0)
    {m : Fin 4} (hτ : τ ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)) {y : Center C} (hy : V i = y.1)
    (A : C) {G : MarkedGraph σ P v V} {p : Fin G.1.numVertices} {e : Fin G.1.numEdges}
    (hp : G.1.vertex p = v i 0) (hpe : G.1.halfEdges p = [(e, true)]) (hec : G.1.colour e = V i)
    {κ ε : ℝ} (hκ : 0 < κ) (hε : ε ∈ Ioc (0 : ℝ) 1) (hκε : κ * ε ≤ 1)
    (hlin : ∀ s ∈ Icc 0 ε,
      G.1.edge e (κ * s) = h (AffineMap.lineMap squareCentre (rim τ) s)) {r : ℝ}
    (hr : r ∈ Ioo 0 (ε / 2)) (hP : ∀ x ∈ shrunkDisc h r '' unitSquare, x ∈ P → x = v i 0)
    (hrest : ∀ x ∈ shrunkDisc h r '' unitSquare, x ∈ G.1.support →
      ∃ s ∈ Icc 0 (ε / 2), x = h (AffineMap.lineMap squareCentre (rim τ) s)) :
    ∃ L : MarkedGraph σ P v V, IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData := by
  have hm4 : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
  have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (by positivity) hτ.1, by linarith [hτ.2]⟩
  have hr1 : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2, hε.2]⟩
  set B := shrunkDisc h r '' unitSquare
  set γ := shiftPath (shrunkDisc h r ∘ rim) τ
  have hloop := isFreeLoop_shrunkDisc (C := C) hd hr1 (Ioo_subset_Ico_self hτ1)
  have hγB : MapsTo γ (Icc (0 : ℝ) 1) B := fun t _ =>
    mem_image_of_mem _ (rim_mem ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap squareCentre (rim τ) s ∈ unitSquare :=
    fun s hs => isPiece_unitSquare.convex.lineMap_mem (openUnitSquare_subset squareCentre_mem)
      (rim_mem (Ioo_subset_Icc_self hτ1)).1 hs
  have hhom : ∀ z, AffineMap.homothety squareCentre r z = squareCentre + r • (z - squareCentre) :=
    fun z => by rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hline : ∀ s : ℝ, AffineMap.lineMap squareCentre (rim τ) s =
      squareCentre + s • (rim τ - squareCentre) :=
    fun s => by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  -- the loop meets the graph at its start only
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ G.1.support := fun t ht hx => by
    obtain ⟨s, hs, he⟩ := hrest _ (hγB (Ioo_subset_Icc_self ht)) hx
    have hf : Int.fract (t + τ) ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have e₁ := hd.injOn (homothety_mem_unitSquare (Ioc_subset_Icc_self hr1)
      (rim_mem (Ico_subset_Icc_self hf)).1) (hsq s ⟨hs.1, by linarith [hs.2, hε.2]⟩) he
    rw [hhom, hline, add_right_inj] at e₁
    have hs0 : 0 < s := hs.1.lt_of_ne' fun h0 => by
      rw [h0, zero_smul, smul_eq_zero] at e₁
      have := (norm_rim_sub_centre (Ico_subset_Icc_self hf)).1
      rw [e₁.resolve_left hr.1.ne', norm_zero] at this
      norm_num at this
    have e₂ := (rim_ray_inj hr.1 hs0 hf (Ioo_subset_Ico_self hτ1) e₁).1
    obtain ⟨z, hz⟩ := Int.fract_eq_iff.1 e₂ |>.2.2
    have hz0 : (0 : ℝ) < z := by linarith [ht.1]
    have hz1 : (z : ℝ) < 1 := by linarith [ht.2]
    norm_cast at hz0 hz1
    omega
  -- both are straight at the start
  obtain ⟨δ₀, hδ₀, hδlo, hδhi⟩ : ∃ δ > 0, (m.1 : ℝ) / 4 + δ ≤ τ ∧ τ + δ ≤ ((m.1 : ℝ) + 1) / 4 :=
    ⟨min (τ - m.1 / 4) ((m.1 + 1) / 4 - τ), lt_min (by linarith [hτ.1]) (by linarith [hτ.2]),
      by linarith [min_le_left (τ - m.1 / 4) ((m.1 + 1) / 4 - τ)],
      by linarith [min_le_right (τ - m.1 / 4) ((m.1 + 1) / 4 - τ)]⟩
  obtain ⟨δ, hδ, hδδ, hδr, hδε⟩ : ∃ δ > 0, δ ≤ δ₀ / 2 ∧ δ ≤ κ * r ∧ δ ≤ κ * (ε - r) :=
    ⟨min (δ₀ / 2) (min (κ * r) (κ * (ε - r))), lt_min (half_pos hδ₀) (lt_min (mul_pos hκ hr.1)
      (mul_pos hκ (by linarith [hr.2, hε.1]))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hrim : ∀ x, |x| ≤ δ₀ → rim (τ + x) = rim τ + x • rimVelocity m ∧
      0 < cross (rim τ - squareCentre) (rimVelocity m) := fun x hx =>
    rim_add (Ioo_subset_Icc_self hτ) ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  have hcr := (hrim 0 (by simpa using hδ₀.le)).2
  have hκr : κ * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hκ hr.1, lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (by linarith [hr.2, hε.1]) hκ) hκε⟩
  have hends : (crossEnds e).map (fun a => (crossEdgeColour G.1.toGraphData e A a.1, a.2)) =
      [(y.1, false), (A, false), (y.1, true), (A, true)] := by
    simp [crossEnds, crossEdgeColour, hec, hy]
  have hedge : ∀ t, |t| ≤ δ → G.1.edge e (κ * r + t) = h (squareCentre +
      r • (rim τ - squareCentre) + t • κ⁻¹ • (rim τ - squareCentre)) := fun t ht => by
    have ht' : κ * |κ⁻¹ * t| ≤ δ := by
      rwa [abs_mul, abs_of_pos (inv_pos.2 hκ), mul_inv_cancel_left₀ hκ.ne']
    have h1 := abs_le.1 (le_of_mul_le_mul_left (ht'.trans hδr) hκ)
    have h2 := abs_le.1 (le_of_mul_le_mul_left (ht'.trans hδε) hκ)
    rw [show κ * r + t = κ * (r + κ⁻¹ * t) by field_simp,
      hlin _ ⟨by linarith [h1.1], by linarith [h2.2]⟩, hline]
    congr 1
    module
  have hstart : ∀ t ∈ Icc 0 δ,
      γ t = h (squareCentre + r • (rim τ - squareCentre) + t • r • rimVelocity m) ∧
      γ (1 - t) = h (squareCentre + r • (rim τ - squareCentre) - t • r • rimVelocity m) := by
    have hrim' : ∀ x, |x| ≤ δ → shrunkDisc h r (rim (Int.fract (τ + x))) =
        h (squareCentre + r • (rim τ - squareCentre) + x • r • rimVelocity m) := fun x hx => by
      have hx' := abs_le.1 hx
      have hm0 : (0 : ℝ) ≤ m.1 / 4 := by positivity
      rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, (hrim x (by linarith)).1]
      refine congrArg h ((hhom _).trans ?_)
      module
    refine fun t ht => ⟨?_, ?_⟩
    · rw [← hrim' t (by rw [abs_of_nonneg ht.1]; exact ht.2), add_comm]
      rfl
    · refine Eq.trans ?_ ((hrim' (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)).trans
        (by rw [neg_smul, ← sub_eq_add_neg]))
      show shrunkDisc h r (rim (Int.fract (1 - t + τ))) = _
      rw [show 1 - t + τ = τ + -t + 1 by ring, Int.fract_add_one]
  obtain ⟨L, hL⟩ := exists_crossGraph G.1 hd hκr (hline r ▸ lineMap_rim_mem
      (Ioo_subset_Icc_self hτ1) ⟨hr.1.le, by linarith [hr.2, hε.2]⟩) (by
      rw [cross_smul_left, cross_smul_right]
      exact mul_pos (inv_pos.2 hκ) (mul_pos hr.1 hcr)) hδ hedge hloop.isPLPath hstart
    (hloop.injOn.mono Ioo_subset_Ico_self)
    (fun t ht => ⟨mem_univ _, hoff t ht⟩) A (letterCrossing y (A, false) ≫ castLine hends.symm)
  have h0 : γ 0 = G.1.edge e (κ * r) := by
    have := hedge 0 (by simpa using hδ.le)
    rw [add_zero, zero_smul] at this
    rw [(hstart 0 ⟨le_rfl, hδ.le⟩).1, this, zero_smul]
  have hray : ∀ {x}, x ∈ G.1.support → x ∈ B → ∃ s ∈ Icc (0 : ℝ) 1,
      x = shrunkDisc h r (AffineMap.lineMap squareCentre (rim τ) s) := fun hx hxB => by
    obtain ⟨s, hs, rfl⟩ := hrest _ hxB hx
    obtain ⟨z, hz, he⟩ := hxB
    have e₁ := hd.injOn (homothety_mem_unitSquare (Ioc_subset_Icc_self hr1) hz)
      (hsq s ⟨hs.1, by linarith [hs.2, hε.2]⟩) he
    rw [hhom, hline, add_right_inj] at e₁
    have hzs : AffineMap.lineMap squareCentre (rim τ) (s / r) = z := by
      rw [hline, div_eq_inv_mul, ← smul_smul, ← e₁, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul,
        add_sub_cancel]
    exact ⟨s / r, ⟨div_nonneg hs.1 hr.1.le, lineMap_mem_unitSquare (Ioo_subset_Icc_self hτ1)
      (hzs ▸ hz)⟩, by rw [hzs, he]⟩
  have hγ : ∀ t, γ t = shrunkDisc h r (rim (Int.fract (τ + t))) := fun t => by
    rw [add_comm]
    rfl
  refine ⟨⟨L, hL ▸ G.2.crossData hκr h0 fun t ht h => ⟨i, (hP _ (hγB ht) h).symm⟩⟩, ?_⟩
  show IsCrossLoop h τ r y A G.1.toGraphData L.toGraphData
  rw [hL]
  refine ⟨agreeOutside_crossData hκr h0 hγB, ?_, p.castSucc, Fin.last _, e.castSucc.castSucc,
    Fin.last _, (Fin.last _).castSucc, by simp [hp, hi], ?_, Fin.lastCases (fun _ => .inr rfl)
    fun w hw => .inl ?_, by simp [hpe, crossHalf, subdivHalf], by simp [crossEnds],
    fun t ht => ⟨?_, by simpa using hγ t⟩, by simpa [GraphData.ends] using hends, by simp⟩
  · rintro x ⟨hx, hxB⟩
    rcases mem_support_crossData hκr h0 hx with hx | ⟨t, -, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := hray hx hxB
      exact mem_image_of_mem _ (.inl (segment_eq_image_lineMap ℝ squareCentre (rim τ) ▸
        mem_image_of_mem _ hs))
    · exact mem_image_of_mem _ (.inr (mem_image_of_mem _
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
  · simp only [Fin.lastCases_last]
    rw [← h0, hγ, add_zero, Int.fract_eq_self.2 (Ioo_subset_Ico_self hτ1)]
  · simp only [Fin.snoc_castSucc, subdivEdge_castSucc, subdivLo, subdivHi, Fin.lastCases_castSucc,
      if_true, sub_zero, zero_add]
    rw [mul_assoc, hlin _ ⟨mul_nonneg hr.1.le ht.1, by nlinarith [hr.1, hr.2, ht.2, hε.1]⟩]
    refine congrArg h (.trans ?_ (hhom _).symm)
    rw [hline, hline, add_sub_cancel_left, smul_smul]
  · simp only [Fin.lastCases_castSucc] at hw
    obtain ⟨s, hs, he⟩ := hrest _ hw (.inl ⟨w, rfl⟩)
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [AffineMap.lineMap_apply_zero, hi, ← hp] at he
      rw [G.1.vertex_injective he]
    · have hs' : s < ε := by linarith [hs.2, hε.1]
      exact absurd ⟨w, he.trans (hlin s ⟨hs.1, hs'.le⟩).symm⟩ (G.1.edge_mem e (κ * s)
        ⟨mul_pos hκ hs0, (mul_lt_mul_of_pos_left hs' hκ).trans_le hκε⟩).2

/-- **Every graph has small loops round a marked point.** -/
theorem exists_isCrossLoop (hP : P.Finite) (hd : IsEmbeddedDisc σ univ h)
    (hi : h squareCentre = v i 0) {q : ℝ} (hq : 0 < q) {m : Fin 4}
    (hτ : τ ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4))
    (hleg : ∀ s ∈ Icc (0 : ℝ) 1, v i (q * s) = h (AffineMap.lineMap squareCentre (rim τ) s))
    {y : Center C} (hy : V i = y.1) (A : C) (G : MarkedGraph σ P v V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ L : MarkedGraph σ P v V,
      IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData := by
  have hm4 : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
  obtain ⟨p, e, hp, hpe, -, hec, κ, hκ, ε, hε, hκε, hlin, K, hK, hiK, hrest⟩ := exists_leg_ray
    (G := G) hd hi hq ⟨(lt_of_le_of_lt (by positivity) hτ.1).le, by linarith [hτ.2]⟩ hleg
  have hO : Kᶜ ∩ (P \ {v i 0})ᶜ ∈ 𝓝 (h squareCentre) := by
    rw [hi]
    exact inter_mem (hK.isOpen_compl.mem_nhds hiK)
      ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [eventually_shrunkDisc_subset hd hO, Ioo_mem_nhdsGT (half_pos hε.1)] with r hB hr
  exact exists_isCrossLoop_of_ray hd hi hτ hy A hp hpe hec hκ hε hκε hlin hr
    (fun x hx hP => by_contra fun h => (hB hx).2 ⟨hP, h⟩) fun x hx hxG => hrest x hxG (hB hx).1

end BordismPresentation.StringNets
