import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossExists
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopAgreement
import Canon.Lemmas.BordismPresentation.StringNet.Marked.PullStar

/-!
# A small loop round a marked point, pulled across it

A small loop round a marked point that crosses the edge from it is one side of Figure 18. The other
side is a loop in a disc that misses the marked point and the graph.

## Main results

* `BordismPresentation.StringNets.IsCrossLoop.exists_leg_time`: the edge beyond the loop.
* `BordismPresentation.StringNets.IsCrossLoop.agreeOutside_notch`: the two loops are the same strand
  off a disc round the marked point.
* `BordismPresentation.StringNets.eventually_ray`: the graph near the marked point.
* `BordismPresentation.StringNets.eventually_isPullAcross`: the two sides of Figure 18.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u a

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}
  {τ r : ℝ} {y : Center C} {A : C}

omit [Preadditive C] in
/-- **Beyond a small loop the edge from the marked point goes on along its ray.** -/
theorem IsCrossLoop.exists_leg_time {G : ColouredGraph C σ U} {L : ColouredGraph C σ U'}
    (H : IsCrossLoop h τ r y A G.toGraphData L.toGraphData) (hd : IsEmbeddedDisc σ univ h)
    (hr : 0 < r) (hτ : τ ∈ Icc (0 : ℝ) 1) {q : Fin L.numVertices} {e l e' : Fin L.numEdges}
    (hq : L.vertex q = shrunkDisc h r (rim τ))
    (hh : L.halfEdges q = [(e, false), (l, false), (e', true), (l, true)])
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, L.edge l t = shrunkDisc h r (rim (Int.fract (τ + t))))
    {e₀ : Fin G.numEdges} {κ s₁ : ℝ} (hκ : 0 < κ) (hs₁ : r < s₁) (hs₁' : s₁ ≤ 1) (hκs : κ * s₁ ≤ 1)
    (he₀ : ∀ s ∈ Icc r s₁, G.edge e₀ (κ * s) = h (AffineMap.lineMap squareCentre (rim τ) s)) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, L.edge e' (ψ t) =
        h (AffineMap.lineMap squareCentre (rim τ) (r + (s₁ - r) * t)) := by
  set B := shrunkDisc h r '' unitSquare
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap squareCentre (rim τ) s ∈ unitSquare :=
    fun s hs => isPiece_unitSquare.convex.lineMap_mem (openUnitSquare_subset squareCentre_mem)
      (rim_mem hτ).1 hs
  have hB : ∀ s ∈ Ioc r s₁, h (AffineMap.lineMap squareCentre (rim τ) s) ∉ B := by
    rintro s hs ⟨z, hz, he⟩
    have e₁ := hd.injOn (homothety_mem_unitSquare ⟨hr.le, hs₁.le.trans hs₁'⟩ hz)
      (hsq s ⟨hr.le.trans hs.1.le, hs.2.trans hs₁'⟩) he
    have hz' : AffineMap.lineMap squareCentre (rim τ) (s / r) = z := by
      rw [AffineMap.homothety_apply, AffineMap.lineMap_apply] at e₁
      rw [AffineMap.lineMap_apply, div_eq_inv_mul, ← smul_smul, ← vadd_right_cancel _ e₁, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul, vsub_vadd]
    exact hs.1.not_ge ((div_le_one hr).1 (lineMap_mem_unitSquare hτ (hz' ▸ hz)))
  have hI : ∀ t ∈ Icc (κ * r) (κ * s₁), t / κ ∈ Icc r s₁ ∧ κ * (t / κ) = t := fun t ht =>
    ⟨⟨(le_div_iff₀' hκ).2 ht.1, (div_le_iff₀' hκ).2 ht.2⟩, mul_div_cancel₀ _ hκ.ne'⟩
  have hout : ∀ t ∈ Ioc (κ * r) (κ * s₁), G.edge e₀ t ∉ B := fun t ht => by
    obtain ⟨h1, h2⟩ := hI t (Ioc_subset_Icc_self ht)
    rw [← h2, he₀ _ h1]
    exact hB _ ⟨(lt_div_iff₀' hκ).2 ht.1, h1.2⟩
  have hκr : 0 < κ * r := mul_pos hκ hr
  have hlt : κ * r < κ * s₁ := mul_lt_mul_of_pos_left hs₁ hκ
  obtain ⟨j, ψ, -, hm, hc, hψI, hψ⟩ := isTraced_of_interior G L hκr.le hκs hlt
    (fun t ht ⟨w, hw⟩ => by
      obtain ⟨w', hw', -⟩ := H.agree.2.2 w (hw ▸ hout t (Ioo_subset_Ioc_self ht))
      exact (G.edge_mem e₀ t ⟨hκr.trans ht.1, ht.2.trans_le hκs⟩).2 ⟨w', hw'.trans hw⟩)
    fun s u has hsu hub => H.agree.1.1 e₀ s ⟨(hκr.trans has).le, (hsu.trans hub).le.trans hκs⟩ u
      ⟨(hκr.trans (has.trans hsu)).le, hub.le.trans hκs⟩ hsu fun t ht =>
        hout t ⟨has.trans_le ht.1, ht.2.trans hub.le⟩
  have hlI : κ * r ∈ Icc (κ * r) (κ * s₁) := ⟨le_rfl, hlt.le⟩
  have hrI : κ * s₁ ∈ Icc (κ * r) (κ * s₁) := ⟨hlt.le, le_rfl⟩
  have hhom : AffineMap.lineMap squareCentre (rim τ) r =
      AffineMap.homothety squareCentre r (rim τ) := by
    rw [AffineMap.homothety_apply, AffineMap.lineMap_apply]
  have hq' : L.edge j (ψ (κ * r)) = L.vertex q := by
    rw [hψ _ hlI, he₀ r ⟨le_rfl, hs₁.le⟩, hq, hhom]
    rfl
  have h0 : ψ (κ * r) = 0 := by
    by_contra h0
    exact (L.edge_mem j _ ⟨(hψI hlI).1.lt_of_ne' h0, (hm hlI hrI hlt).trans_le (hψI hrI).2⟩).2
      ⟨q, hq'.symm⟩
  have hj : (j, true) ∈ L.halfEdges q := (L.mem_halfEdges q (j, true)).2
    (L.vertex_injective (by rw [← hq', h0, L.edge_zero]))
  have hjl : j ≠ l := by
    rintro rfl
    refine hout _ ⟨hlt, le_rfl⟩ ?_
    rw [← hψ _ hrI, hl _ (hψI hrI)]
    exact mem_image_of_mem _ (rim_mem ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1
  obtain rfl : j = e' := by simpa [hh, hjl] using hj
  have hT : MapsTo (fun t => κ * (r + (s₁ - r) * t)) (Icc 0 1) (Icc (κ * r) (κ * s₁)) := fun t ht =>
    ⟨mul_le_mul_of_nonneg_left (by nlinarith [ht.1]) hκ.le,
      mul_le_mul_of_nonneg_left (by nlinarith [ht.2]) hκ.le⟩
  refine ⟨fun t => ψ (κ * (r + (s₁ - r) * t)), by simpa using h0, fun a ha b hb hab =>
    hm (hT ha) (hT hb) (mul_lt_mul_of_pos_left (by nlinarith) hκ), hc.comp (by fun_prop) hT,
    fun t ht => hψI (hT ht), fun t ht => ?_⟩
  rw [hψ _ (hT ht), he₀]
  constructor <;> nlinarith [ht.1, ht.2]

omit [Preadditive C] [T2Space S] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [PivotalCategoryB C] in
/-- An interval is traced by an affine change of the time. -/
theorem isTraced_of_affine {G G' : GraphData C S} {e : Fin G.numEdges} {a b : ℝ}
    (e' : Fin G'.numEdges) (p : ℝ) {r : ℝ} (hr : 0 < r) (h0 : 0 ≤ p + r * a) (h1 : p + r * b ≤ 1)
    (hc : G'.colour e' = G.colour e) (he : ∀ t ∈ Icc a b, G'.edge e' (p + r * t) = G.edge e t) :
    IsTraced G G' e a b :=
  ⟨e', fun t => p + r * t, hc, fun x _ y _ hxy => by nlinarith, by fun_prop,
    fun t ht => ⟨h0.trans (by nlinarith [ht.1]), le_trans (by nlinarith [ht.2]) h1⟩, he⟩

omit [T2Space S] in
/-- **A small loop round a marked point and a free loop below it** are the same strand off a disc
round the marked point. -/
theorem IsCrossLoop.agreeOutside_notch {G L L' H : ColouredGraph C σ U}
    (HL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData) {l : Fin L.numEdges}
    (hL' : L'.toGraphData = strandData L.toGraphData l (1 / 2))
    (hH : H.toGraphData = loopData G.toGraphData
      (shiftPath ((shrunkDisc h r ∘ notchMap) ∘ rim) (1 / 8)) A)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, L.edge l t = shrunkDisc h r (rim (Int.fract (5 / 8 + t))))
    (hlA : L.colour l = A) {K : Set S} (hKd : (shrunkDisc h r ∘ pullMap) '' unitSquare ⊆ K)
    (hGK : G.support ∩ shrunkDisc h r '' unitSquare ⊆ K)
    (hLK : ∀ i ≠ l, ∀ t ∈ Icc (0 : ℝ) 1, L.edge i t ∈ shrunkDisc h r '' unitSquare →
      L.edge i t ∈ K)
    (hVK : ∀ w, L.vertex w ∈ shrunkDisc h r '' unitSquare → L.vertex w ∈ K) :
    H.AgreeOutside L'.toGraphData K := by
  subst hlA
  set k := shrunkDisc h r
  set B := k '' unitSquare
  set γ := shiftPath ((k ∘ notchMap) ∘ rim) (1 / 8)
  have hf : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hγ : ∀ t, γ t = k (notchMap (rim (Int.fract (t + 1 / 8)))) := fun t => rfl
  have hγB : MapsTo γ (Icc (0 : ℝ) 1) B := fun t _ =>
    mem_image_of_mem k (mapsTo_notchMap (rim_mem (hf _)).1)
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, notchMap (rim s) = rim s ∨
      k (rim s) ∈ K ∧ k (notchMap (rim s)) ∈ K := fun s hs => by
    refine (notchMap_eq_or (rim_mem hs)).imp_right fun ⟨h1, h2⟩ => ?_
    obtain ⟨x, hx2, hs⟩ := exists_roof h1 h2
    obtain ⟨hx3, hx4⟩ := abs_le.1 hx2
    rw [hs, ← pullMap_strand hx2, ← pullMap_roof hx2]
    refine ⟨hKd ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩, hKd ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩⟩ <;>
      simp only <;> linarith [abs_nonneg x]
  have hag : L'.AgreeOutside H.toGraphData B := by
    refine AgreeOutside.trans (hL' ▸ (agreeOutside_strandData (by norm_num) ?_).symm)
      (AgreeOutside.trans HL.agree.symm (hH ▸ StringNets.agreeOutside_loopData _ _ _ hγB))
    rw [hl _ ⟨by norm_num, by norm_num⟩]
    exact mem_image_of_mem k (rim_mem (hf _)).1
  rw [GraphData.AgreeOutside, hL', hH] at hag ⊢
  -- the loops off the set
  have h₁ : ∀ t, γ t ∉ K → γ t = k (rim (Int.fract (t + 1 / 8))) := fun t ht => by
    rcases hK _ (hf (t + 1 / 8)) with h | h
    · rw [hγ, h]
    · exact absurd h.2 ht
  have h₂ : ∀ t, k (rim (Int.fract (t + 1 / 8))) ∉ K → γ t = k (rim (Int.fract (t + 1 / 8))) :=
    fun t ht => by
      rcases hK _ (hf (t + 1 / 8)) with h | h
      · rw [hγ, h]
      · exact absurd h.1 ht
  have hlo : ∀ t ∈ Icc (0 : ℝ) (1 / 2), L.edge l (1 / 2 + t) = k (rim (Int.fract (t + 1 / 8))) :=
    fun t ht => by
      rw [hl _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        show 5 / 8 + (1 / 2 + t) = t + 1 / 8 + 1 by ring, Int.fract_add_one]
  have hhi : ∀ t ∈ Icc (1 / 2 : ℝ) 1, L.edge l (t - 1 / 2) = k (rim (Int.fract (t + 1 / 8))) :=
    fun t ht => by
      rw [hl _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        show 5 / 8 + (t - 1 / 2) = t + 1 / 8 by ring]
  have hmid : γ (1 / 2) ∈ K := by
    rw [hγ, show (1 / 2 + 1 / 8 : ℝ) = 5 / 8 by norm_num, Int.fract_eq_self.2 (by norm_num)]
    refine ((hK (5 / 8) (by norm_num)).resolve_left fun h => ?_).2
    rw [(rim_quarters _).2.2.1 (by norm_num) (by norm_num)] at h
    have := congrArg Complex.im h
    norm_num [notchMap] at this
  -- near the start of the loop
  have hfix : ∀ s ∈ Icc (0 : ℝ) (1 / 2), notchMap (rim s) = rim s := fun s hs => by
    rcases le_total s (1 / 4) with h | h
    · rw [(rim_quarters _).1 h]
      exact Complex.ext rfl (min_eq_left (by positivity))
    · rw [(rim_quarters _).2.1 h hs.2]
      exact Complex.ext rfl (min_eq_left (by norm_num; linarith [hs.2]))
  have hgerm : ∀ t ∈ Icc (0 : ℝ) (1 / 8), L.edge l (1 / 2 + t) = γ t ∧
      L.edge l (1 / 2 - t) = γ (1 - t) := fun t ht => by
    rw [hlo t ⟨ht.1, by linarith [ht.2]⟩, show 1 / 2 - t = 1 - t - 1 / 2 by ring,
      hhi (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, hγ, hγ,
      show 1 - t + 1 / 8 = 1 / 8 - t + 1 by ring, Int.fract_add_one,
      Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Int.fract_eq_self.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      hfix _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      hfix _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    exact ⟨rfl, rfl⟩
  have h0 : L.edge l (1 / 2) = γ 0 := by simpa using (hgerm 0 (by norm_num)).1
  constructor
  · constructor
    · refine Fin.lastCases (fun a ha b hb hab hn => ?_) fun j a ha b hb hab hn => ?_
      · simp only [Fin.snoc_last] at hn
        rcases lt_or_ge b (1 / 2) with h | h
        · refine isTraced_of_affine (Fin.last _) 0 two_pos (by linarith [ha.1]) (by linarith)
            (by simp) fun t ht => ?_
          simp only [Fin.snoc_last, subdivEdge_last, subdivLo, subdivHi, Fin.lastCases_last]
          rw [h₁ t (hn t ht), ← hlo t ⟨ha.1.trans ht.1, ht.2.trans h.le⟩]
          congr 1
          ring
        · have h' : 1 / 2 < a := not_le.1 fun h' => hn _ ⟨h', h⟩ hmid
          refine isTraced_of_affine l.castSucc (-1) two_pos (by linarith) (by linarith [hb.2])
            (by simp) fun t ht => ?_
          simp only [Fin.snoc_last, subdivEdge_castSucc, subdivLo, subdivHi,
            Fin.lastCases_castSucc, if_true]
          rw [h₁ t (hn t ht), ← hhi t ⟨h'.le.trans ht.1, ht.2.trans hb.2⟩]
          congr 1
          ring
      · refine hag.2.1 j.castSucc a ha b hb hab fun t ht hB => hn t ht ?_
        simp only [Fin.snoc_castSucc] at hB ⊢
        exact hGK ⟨edge_mem_support _ j ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, hB⟩
    · refine Fin.lastCases (fun _ => ?_) fun v hv => ?_
      · refine ⟨Fin.last _, by simpa using h0, by simp [GraphData.ends], by simp, fun i a hi => ?_⟩
        simp only [Fin.snoc_last] at hi
        match i with
        | 0 =>
          obtain rfl := Option.some.inj hi
          refine ⟨(Fin.last _, true), by simp, 1 / 8, by norm_num, fun t => 2 * t, by simp,
            (strictMono_mul_left_of_pos two_pos).strictMonoOn _, by fun_prop,
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
          simp only [GraphData.germ, cond_true, Fin.snoc_last, subdivEdge_last, subdivLo, subdivHi,
            Fin.lastCases_last]
          rw [← (hgerm t ht).1]
          congr 1
          ring
        | 1 =>
          obtain rfl := Option.some.inj hi
          refine ⟨(l.castSucc, false), by simp, 1 / 8, by norm_num, fun t => 2 * t, by simp,
            (strictMono_mul_left_of_pos two_pos).strictMonoOn _, by fun_prop,
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
          simp only [GraphData.germ, cond_false, Fin.snoc_last, subdivEdge_castSucc, subdivLo,
            subdivHi, Fin.lastCases_castSucc, if_true]
          rw [← (hgerm t ht).2]
          congr 1
          ring
        | n + 2 => simp at hi
      · refine hag.2.2 v.castSucc fun hB => hv ?_
        simp only [Fin.snoc_castSucc] at hB ⊢
        exact hGK ⟨.inl ⟨v, rfl⟩, hB⟩
  · constructor
    · refine Fin.lastCases (fun a ha b hb hab hn => ?_) fun j a ha b hb hab hn => ?_
      · refine isTraced_of_affine (Fin.last _) 0 (half_pos one_pos) (by linarith [ha.1])
          (by linarith [hb.2]) (by simp) fun t ht => ?_
        have hn := hn t ht
        simp only [subdivEdge_last, subdivLo, subdivHi, Fin.lastCases_last] at hn ⊢
        have hI : 1 / 2 * t ∈ Icc (0 : ℝ) (1 / 2) :=
          ⟨by linarith [ha.1, ht.1], by linarith [ht.2, hb.2]⟩
        rw [show 1 / 2 + (1 - 1 / 2) * t = 1 / 2 + 1 / 2 * t by ring, hlo _ hI] at hn ⊢
        rw [Fin.snoc_last, zero_add, h₂ _ hn]
      · by_cases hj : j = l
        · subst hj
          refine isTraced_of_affine (Fin.last _) (1 / 2) (half_pos one_pos) (by linarith [ha.1])
            (by linarith [hb.2]) (by simp) fun t ht => ?_
          have hn := hn t ht
          simp only [subdivEdge_castSucc, subdivLo, subdivHi, Fin.lastCases_castSucc,
            if_true] at hn ⊢
          have hI : 1 / 2 + 1 / 2 * t ∈ Icc (1 / 2 : ℝ) 1 :=
            ⟨by linarith [ha.1, ht.1], by linarith [ht.2, hb.2]⟩
          rw [show 0 + (1 / 2 - 0) * t = 1 / 2 + 1 / 2 * t - 1 / 2 by ring, hhi _ hI] at hn ⊢
          rw [Fin.snoc_last, h₂ _ hn]
        · refine hag.1.1 j.castSucc a ha b hb hab fun t ht hB => hn t ht ?_
          simp only [subdivEdge_castSucc, subdivLo, subdivHi, Fin.lastCases_castSucc, hj,
            if_false, sub_zero, one_mul, zero_add] at hB ⊢
          exact hLK j hj t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hB
    · refine Fin.lastCases (fun _ => ?_) fun v hv => ?_
      · refine ⟨Fin.last _, by simpa using h0.symm, by simp [GraphData.ends], by simp,
        fun i a hi => ?_⟩
        simp only [Fin.lastCases_last] at hi
        match i with
        | 0 =>
          obtain rfl := Option.some.inj hi
          refine ⟨(Fin.last _, true), by simp, 1 / 4, by norm_num, fun t => 1 / 2 * t, by simp,
            (strictMono_mul_left_of_pos (half_pos one_pos)).strictMonoOn _, by fun_prop,
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
          simp only [GraphData.germ, cond_true, Fin.snoc_last, subdivEdge_last, subdivLo, subdivHi,
            Fin.lastCases_last]
          rw [← (hgerm (1 / 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
          congr 1
          ring
        | 1 =>
          obtain rfl := Option.some.inj hi
          refine ⟨(Fin.last _, false), by simp, 1 / 4, by norm_num, fun t => 1 / 2 * t, by simp,
            (strictMono_mul_left_of_pos (half_pos one_pos)).strictMonoOn _, by fun_prop,
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
          simp only [GraphData.germ, cond_false, Fin.snoc_last, subdivEdge_castSucc, subdivLo,
            subdivHi, Fin.lastCases_castSucc, if_true]
          rw [← (hgerm (1 / 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2]
          congr 1
          ring
        | n + 2 => simp at hi
      · refine hag.1.2 v.castSucc fun hB => hv ?_
        simp only [Fin.lastCases_castSucc] at hB ⊢
        exact hVK v hB

omit [PivotalCategoryB C] in
/-- **Near a marked point there is the edge from it only**: in the small discs round it the graph is
a ray, and its end the only marked point. -/
theorem eventually_ray {I : Type a} {P : Set S} {v : I → ℝ → S} {V : I → C} {i : I} (hP : P.Finite)
    (hd : IsEmbeddedDisc σ univ h) (hi : h squareCentre = v i 0) {q : ℝ} (hq : 0 < q)
    (hleg : ∀ s ∈ Icc (0 : ℝ) 1, v i (q * s) = h (AffineMap.lineMap squareCentre (rim (5 / 8)) s))
    (G : MarkedGraph σ P v V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) (1 / 4) ∧ InjOn (shrunkDisc h r) pullBox ∧
      (∀ z ∈ pullBox, shrunkDisc h r z ∈ P → z = squareCentre) ∧
      (∀ z ∈ pullBox, shrunkDisc h r z ∈ G.1.support → ∃ y ≥ 0, z = ⟨1 / 2, 1 / 2 + y⟩) ∧
      (∀ z ∈ pullBox, ∀ w, G.1.vertex w = shrunkDisc h r z → z = squareCentre) ∧
      ∃ e, ∃ κ > 0, κ * (2 * r) ≤ 1 ∧ ∀ s ∈ Icc r (2 * r),
        G.1.edge e (κ * s) = h (AffineMap.lineMap squareCentre (rim (5 / 8)) s) := by
  obtain ⟨-, e₀, -, -, -, -, κ, hκ, ε, hε, hκε, hlin, K₀, hK₀, hiK, hrest⟩ :=
    exists_leg_ray (G := G) hd hi hq (by norm_num) hleg
  have hO : K₀ᶜ ∩ (P \ {v i 0})ᶜ ∈ 𝓝 (h squareCentre) := by
    rw [hi]
    exact inter_mem (hK₀.isOpen_compl.mem_nhds hiK)
      ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have h4 : Tendsto (fun r : ℝ => 4 * r) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul 4).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun r hr => mem_Ioi.2 (mul_pos four_pos (mem_Ioi.1 hr))⟩
  filter_upwards [h4.eventually (eventually_shrunkDisc_subset hd hO),
    Ioo_mem_nhdsGT (show 0 < ε / 8 by linarith [hε.1])] with r hB hr
  have hr4 : r ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hr.1, by linarith [hr.2, hε.2]⟩
  have hWs := mapsTo_homothety_pullBox hr4
  have hk : InjOn (shrunkDisc h r) pullBox := hd.injOn.comp (fun z _ z' _ h => by
    rw [homothety_squareCentre, homothety_squareCentre] at h
    exact sub_left_injective (smul_right_injective ℂ hr4.1.ne' (add_left_cancel h))) hWs
  have hkO : ∀ z ∈ pullBox, shrunkDisc h r z ∈ K₀ᶜ ∩ (P \ {v i 0})ᶜ := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine hB ⟨squareCentre + (1 / 4 : ℝ) • (z - squareCentre), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    iterate 4 simp; linarith
    show h (AffineMap.homothety squareCentre (4 * r) _) = h (AffineMap.homothety squareCentre r z)
    rw [homothety_squareCentre, homothety_squareCentre, add_sub_cancel_left, smul_smul,
      show 4 * r * (1 / 4) = r by ring]
  have hkc : shrunkDisc h r squareCentre = v i 0 := (congrArg h (by simp)).trans hi
  have hcW := unitSquare_subset_pullBox (openUnitSquare_subset squareCentre_mem)
  refine ⟨hr4, hk, fun z hz hP => ?_, fun z hz hG => ?_, fun z hz w hw => ?_, e₀, κ, hκ,
    (mul_le_mul_of_nonneg_left (by linarith [hr.2, hε.1]) hκ.le).trans hκε, fun s hs =>
    hlin s ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2, hε.1]⟩⟩
  · by_contra hne
    exact (hkO z hz).2 ⟨hP, fun h => hne (hk hz hcW (h.trans hkc.symm))⟩
  · obtain ⟨s, hs, he⟩ := hrest _ hG (hkO z hz).1
    rw [lineMap_squareCentre_rim] at he
    have := hd.injOn (hWs hz) (⟨⟨by norm_num, by norm_num⟩, by simp only; linarith [hs.1],
      by simp only; linarith [hs.2, hε.2]⟩ : (⟨1 / 2, 1 / 2 + s / 2⟩ : ℂ) ∈ unitSquare) he
    rw [homothety_squareCentre] at this
    refine ⟨s / (2 * r), div_nonneg hs.1 (by linarith [hr.1]), Complex.ext ?_ ?_⟩
    · have := congrArg Complex.re this
      simp [hr.1.ne'] at this
      simp only
      linarith
    · have := congrArg Complex.im this
      simp at this
      have hr0 := hr.1.ne'
      simp only
      field_simp
      linarith
  · obtain ⟨s, hs, he⟩ := hrest _ (.inl ⟨w, hw⟩) (hkO z hz).1
    rcases hs.1.eq_or_lt with rfl | h0
    · exact hk hz hcW (he.trans (by rw [AffineMap.lineMap_apply_zero, hi, hkc]))
    · have hs' : s < ε := by linarith [hs.2, hε.1]
      refine absurd ⟨w, ?_⟩ (G.1.edge_mem e₀ (κ * s) ⟨mul_pos hκ h0,
        (mul_lt_mul_of_pos_left hs' hκ).trans_le hκε⟩).2
      rw [hw, he, hlin s ⟨hs.1, hs'.le⟩]

/-- **A small loop round a marked point and a loop next to it are the two sides of Figure 18**, once
the small loop has got a vertex on its bottom side. The second loop bounds a disc that misses the
marked points and the graph. -/
theorem eventually_isPullAcross {I : Type a} {P : Set S} {v : I → ℝ → S} {V : I → C} {i : I}
    (hP : P.Finite) (hd : IsEmbeddedDisc σ univ h) (hi : h squareCentre = v i 0) (hiP : v i 0 ∈ P)
    {q : ℝ} (hq : 0 < q) (hleg : ∀ s ∈ Icc (0 : ℝ) 1,
      v i (q * s) = h (AffineMap.lineMap squareCentre (rim (5 / 8)) s)) {y : Center C} (A : C)
    (G : MarkedGraph σ P v V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ D : ℂ → S, IsEmbeddedDisc σ univ D ∧ Disjoint (D '' unitSquare) P ∧
      Disjoint G.1.support (D '' unitSquare) ∧ ∀ L : MarkedGraph σ P v V,
        IsCrossLoop h (5 / 8) r y A G.1.toGraphData L.1.toGraphData →
        ∃ (l : Fin L.1.numEdges) (g : ℂ → S) (p w : ℂ) (δ : ℝ), IsEmbeddedDisc σ Pᶜ g ∧ w ≠ 0 ∧
          0 < δ ∧ (∀ t, |t - 1 / 2| ≤ δ → L.1.edge l t = g (p + t • w)) ∧
          p + (1 / 2 : ℝ) • w ∈ openUnitSquare ∧ ∀ L' H : ColouredGraph C σ univ,
            L'.toGraphData = strandData L.1.toGraphData l (1 / 2) →
            H.toGraphData = loopData G.1.toGraphData (shiftPath (D ∘ rim) (1 / 8)) A →
            IsPullAcross σ P y (v i 0) H.toGraphData L'.toGraphData := by
  filter_upwards [eventually_ray hP hd hi hq hleg G]
    with r ⟨hr4, hk, hkP, hray, hGv, e₀, κ, hκ, hκr, hlin⟩
  set k := shrunkDisc h r with hkdef
  have hWs := mapsTo_homothety_pullBox hr4
  have h1W := unitSquare_subset_pullBox
  have hkc : k squareCentre = v i 0 := (congrArg h (by simp)).trans hi
  refine ⟨k ∘ notchMap, isEmbeddedDisc_notch (isEmbeddedDisc_comp_affine hd _
    (det_homothety_pos hr4.1) fun z hz => hWs (h1W hz)), ?_, ?_, fun L HL => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hP
    refine notchMap_ne hz le_rfl ?_
    rw [add_zero]
    exact hkP _ (h1W (mapsTo_notchMap hz)) hP
  · refine disjoint_right.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hG
    obtain ⟨y, hy, h⟩ := hray _ (h1W (mapsTo_notchMap hz)) hG
    exact notchMap_ne hz hy h
  obtain ⟨p₁, q₁, e, l, e', hp₁, hq₁, huniq, -, heq, hel, hends, hcol⟩ := HL.exists_loop
  have he : ∀ t ∈ Icc (0 : ℝ) 1, L.1.edge e t = k ⟨1 / 2, 1 / 2 + t / 2⟩ := fun t ht => by
    rw [(hel t ht).1, lineMap_squareCentre_rim]
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, L.1.edge l t = k (rim (Int.fract (5 / 8 + t))) := fun t ht =>
    (hel t ht).2
  have hlA : L.1.colour l = A := by
    simp only [GraphData.ends, heq, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hends
    exact hends.2.1.1
  have hbox : MapsTo (boxMap (1 / 4) (3 / 4) (-(1 / 4)) (1 / 4)) unitSquare pullBox := by
    intro z hz
    rw [boxMap_apply]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  have hdbox : IsEmbeddedDisc σ univ (k ∘ boxMap (1 / 4) (3 / 4) (-(1 / 4)) (1 / 4)) :=
    isEmbeddedDisc_comp_affine hd ((AffineMap.homothety squareCentre r).comp _) (by
      rw [AffineMap.comp_linear, LinearMap.det_comp]
      exact mul_pos (det_homothety_pos hr4.1) (by rw [det_boxMap]; norm_num)) fun z hz =>
        hWs (hbox hz)
  refine ⟨l, k ∘ boxMap (1 / 4) (3 / 4) (-(1 / 4)) (1 / 4), ⟨-(7 / 2), 1 / 2⟩, ⟨8, 0⟩, 1 / 16,
    ⟨hdbox.isPLMap, hdbox.injOn, fun z hz hP => ?_, hdbox.positive⟩, fun h => ?_, by norm_num,
    fun t ht => ?_, ?_, fun L' H hL' hH => ?_⟩
  · have := congrArg Complex.im (hkP _ (hbox hz) hP)
    rw [boxMap_apply] at this
    have h4 : z.im ≤ 1 := hz.2.2
    simp at this
    linarith
  · simpa using congrArg Complex.re h
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    rw [hl t ⟨by linarith, by linarith⟩, show 5 / 8 + t = t - 3 / 8 + 1 by ring, Int.fract_add_one,
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, (rim_quarters _).1 (by linarith),
      Function.comp_apply, boxMap_apply]
    congr 1
    apply Complex.ext
    · simp
      ring
    · simp
      ring
  · constructor <;> constructor <;> norm_num
  -- the disc round the marked point
  set B := k '' unitSquare with hBdef
  have hBc : IsClosed B := (isCompact_unitSquare.image_of_continuousOn ((continuousOn_disc hd).comp
    (AffineMap.homothety_continuous _ _).continuousOn fun z hz => hWs (h1W hz))).isClosed
  have hlegK : ∀ y ∈ Icc (0 : ℝ) (1 / 2), k ⟨1 / 2, 1 / 2 + y⟩ ∈ (k ∘ pullMap) '' unitSquare :=
    fun y hy => ⟨⟨1 / 2, 1 / 2 + y / 2⟩, ⟨⟨by norm_num, by norm_num⟩, by simp only; linarith [hy.1],
      by simp only; linarith [hy.2]⟩, congrArg k (by
        rw [pullMap_leg (by linarith [hy.1]), mul_div_cancel₀ _ two_ne_zero])⟩
  have hqk : L.1.vertex q₁ = k ⟨1 / 2, 1⟩ := by
    rw [hq₁, (rim_quarters _).2.2.1 (by norm_num) (by norm_num)]
    exact congrArg k (Complex.ext (by norm_num) rfl)
  have hpk : (k ∘ pullMap) squareCentre = v i 0 := (congrArg k pullMap_squareCentre).trans hkc
  have hcB := openUnitSquare_subset squareCentre_mem
  have hVK : ∀ w, L.1.vertex w ∈ B → L.1.vertex w ∈ (k ∘ pullMap) '' unitSquare := fun w hw => by
    rcases huniq w hw with rfl | rfl
    · exact ⟨_, hcB, hpk.trans (hi.symm.trans hp₁.symm)⟩
    · rw [hqk]
      have := hlegK (1 / 2) (by norm_num)
      norm_num at this ⊢
      exact this
  have hGK : G.1.support ∩ B ⊆ (k ∘ pullMap) '' unitSquare := by
    rintro _ ⟨hx, z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hray z (h1W hz) hx
    exact hlegK y ⟨hy, by linarith [show 1 / 2 + y ≤ 1 from hz.2.2]⟩
  have hLK : ∀ i ≠ l, ∀ t ∈ Icc (0 : ℝ) 1, L.1.edge i t ∈ B →
      L.1.edge i t ∈ (k ∘ pullMap) '' unitSquare := by
    intro i hil t ht hB
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [L.1.edge_zero] at hB ⊢
      exact hVK _ hB
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [L.1.edge_one] at hB ⊢
      exact hVK _ hB
    obtain rfl := (HL.eq_or_eq hel ⟨h0, h1⟩ hB).resolve_right hil
    rw [he t ht]
    exact hlegK _ ⟨by linarith, by linarith⟩
  have hag : H.AgreeOutside L'.toGraphData ((k ∘ pullMap) '' unitSquare) :=
    HL.agreeOutside_notch hL' hH hl hlA Subset.rfl hGK hLK hVK
  rw [hL', hH] at hag ⊢
  have hnd := L.1.nodup_halfEdges q₁
  simp only [heq, List.nodup_cons, List.mem_cons, Prod.mk.injEq, and_true, not_or] at hnd
  refine ⟨k ∘ pullMap, A, isEmbeddedDisc_pull hd hr4, hpk, ?_, hag,
    fun w hw => (vertex_loopData_pullMap hk hGv w hw).trans hkc, support_loopData_pullMap hk hray,
    ⟨Fin.last _, fun t => 7 / 16 + t / 8, by simp, fun a _ b _ hab => by simp only; linarith,
      by fun_prop, fun t ht => ⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩,
      fun t ht => ?_⟩,
    q₁.castSucc, isStar_pullMap hk heq hnd.1.1 hnd.2.2.1.1 hqk he hl ?_ (fun z hz w hw => ?_)
      fun z hz hx => ?_, Eq.trans ?_ hends, ?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨squareCentre, hcB, hpk⟩, hiP⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, hP⟩
    exact (congrArg k (hkP _ (mapsTo_pullMap hz) hP)).trans hkc
  · simp only [Fin.snoc_last]
    exact edge_loopData_pullMap ht
  · obtain ⟨ψ, ψ0, ψm, ψc, ψI, hψ⟩ := HL.exists_leg_time hd hr4.1 (by norm_num) hq₁ heq hl hκ
      (show r < 2 * r by linarith [hr4.1]) (by linarith [hr4.2]) hκr hlin
    refine ⟨ψ, ψ0, ψm, ψc, ψI, fun t ht => ?_⟩
    rw [hψ t ht, lineMap_squareCentre_rim]
    refine congrArg h ?_
    rw [homothety_squareCentre]
    apply Complex.ext
    · simp
    · simp
      ring
  · refine or_iff_not_imp_left.2 fun hne =>
      pullMap_injective (Eq.trans ?_ pullMap_squareCentre.symm)
    by_cases hB : L.1.vertex w ∈ B
    · refine hk (mapsTo_pullMap hz) (h1W hcB) (hw.symm.trans ?_)
      rw [(huniq w hB).resolve_right hne, hp₁, hi, hkc]
    · obtain ⟨w', hw', -⟩ := HL.agree.2.2 w hB
      exact hGv _ (mapsTo_pullMap hz) w' (hw'.trans hw)
  · have hleg : ∀ {y : ℝ}, 0 ≤ y → pullMap z = ⟨1 / 2, 1 / 2 + y⟩ → z.re = 1 / 2 ∧ 1 / 2 ≤ z.im :=
      fun hy h => by
        rw [eq_of_pullMap_leg hy h]
        exact ⟨rfl, by simp only; linarith⟩
    by_cases hB : k (pullMap z) ∈ B
    · obtain ⟨z', hz' | ⟨s, hs, rfl⟩, he⟩ := HL.support_subset ⟨hx, hB⟩
      · rw [segment_eq_image_lineMap] at hz'
        obtain ⟨s, hs, rfl⟩ := hz'
        rw [lineMap_squareCentre_rim] at he
        exact .inl (hleg (div_nonneg hs.1 two_pos.le) (hk (mapsTo_pullMap hz)
          (h1W ⟨⟨by norm_num, by norm_num⟩, by simp only; linarith [hs.1],
            by simp only; linarith [hs.2]⟩) he.symm))
      · have h0 := hk (mapsTo_pullMap hz) (h1W (rim_mem hs).1) he.symm
        obtain ⟨h2, h3⟩ := im_eq_one_of_pullMap (rim_mem hs) hz (.inl h0)
        obtain ⟨x, hx, hr⟩ := exists_roof h2 h3
        rw [hr, ← pullMap_roof hx] at h0
        rw [pullMap_injective h0]
        exact .inr (by simp)
    · obtain ⟨y, hy, h⟩ := hray _ (mapsTo_pullMap hz)
        (support_sdiff_subset hBc HL.agree.2 ⟨hx, hB⟩)
      exact .inl (hleg hy h)
  · simp [GraphData.ends, Function.comp_def, colour_subdivHalf]
  · simpa using hcol

end BordismPresentation.StringNets
