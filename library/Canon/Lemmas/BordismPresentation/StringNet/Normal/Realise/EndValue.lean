import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndStars
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndWords

/-!
# A vertex put on an edge near one of its ends

When the new vertex of a subdivided edge is near the end of the edge at `v`, the colours of the two
vertices may be traded: a local function has the same value at the graph as at the old one with the
colour at `v` followed by the colour of the new vertex, bent, on the leg of that edge.

## Main results

* `BordismPresentation.StringNets.IsEndLeg.agreeOutside`: outside the disc nothing changes.
* `BordismPresentation.StringNets.IsEndLeg.eq_of_start`, `IsEndLeg.eq_of_finish`: the values of a
  local function at the two ends.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe w z s v u

theorem lowerSide_I : lowerSide Complex.I (1 / 2) = {z : ℂ | z.im ≤ 1 / 2} := by
  ext z
  simp [lowerSide]

theorem upperSide_I : upperSide Complex.I (1 / 2) = {z : ℂ | 1 / 2 ≤ z.im} := by
  ext z
  simp [upperSide]

namespace IsEndLeg

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {G : ColouredGraph C σ U} {T : ℂ → S}
  {v : Fin G.numVertices} {i : ℕ} {e : Fin G.numEdges} {b : Bool} {q : ℕ → ℂ} {φ : ℝ → ℝ}
  (H : IsEndLeg G T v i e b q φ) {col : Fin (G.numEdges + 1) → C}
  {c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2))}
include H

/-- **Outside the disc the subdivided graph is the old one.** -/
theorem agreeOutside (hfar : col (subdivHalf e (e, !b)).1 = G.colour e)
    (hoth : ∀ f, f ≠ e → col f.castSucc = G.colour f)
    (hkeep : ∀ w, w ≠ v →
      ∃ he : G.ends w = (subdivData G.toGraphData e H.time col c).ends w.castSucc,
      G.vertexColour w ≫ castLine he = c w.castSucc) :
    G.AgreeOutside (subdivData G.toGraphData e H.time col c) (T '' unitSquare) := by
  have hτ := H.time_mem
  have hK : ∀ u ∈ Icc (0 : ℝ) 1, (subdivData G.toGraphData e H.time col c).edge
      (subdivHalf e (e, b)).1 u ∈ T '' unitSquare := fun u hu => H.half_mem col c hu
  have hcolE : ∀ j : Fin (G.numEdges + 1), j ≠ (subdivHalf e (e, b)).1 →
      col j = G.colour (subdivEdge e j) := by
    intro j hj
    induction j using Fin.lastCases with
    | last =>
      cases b
      · simp [subdivHalf] at hj
      · simpa [subdivHalf] using hfar
    | cast f =>
      rcases eq_or_ne f e with rfl | hne
      · cases b
        · simpa [subdivHalf] using hfar
        · simp [subdivHalf] at hj
      · simp [hoth f hne]
  have hI : ∀ j : Fin (G.numEdges + 1), ∀ u ∈ Icc (0 : ℝ) 1,
      subdivLo H.time j + (subdivHi e H.time j - subdivLo H.time j) * u ∈
        Icc (subdivLo H.time j) (subdivHi e H.time j) := fun j u hu => by
    obtain ⟨-, h1, -⟩ := subdivInterval (e₀ := e) hτ j
    constructor <;> nlinarith [hu.1, hu.2]
  have hedge : ∀ (j : Fin (G.numEdges + 1)) (x : ℝ),
      x ∈ Icc (subdivLo H.time j) (subdivHi e H.time j) →
      (subdivData G.toGraphData e H.time col c).edge j
        ((x - subdivLo H.time j) / (subdivHi e H.time j - subdivLo H.time j)) =
          G.edge (subdivEdge e j) x := fun j x _ => by
    have hd := sub_pos.2 (subdivInterval (e₀ := e) hτ j).2.1
    show G.edge (subdivEdge e j) _ = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  refine ⟨⟨fun f α hα β hβ hαβ hn => ?_, fun w hw => ?_⟩,
    ⟨fun j α hα β hβ hαβ hn => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨j, hj, hjI⟩ : ∃ j, subdivEdge e j = f ∧
        Icc α β ⊆ Icc (subdivLo H.time j) (subdivHi e H.time j) := by
      rcases eq_or_ne f e with rfl | hne
      · have hmid : H.time ∉ Icc α β := fun ht => hn _ ht ⟨upperCentre,
          mid_mem_unitSquare (by constructor <;> norm_num), H.edge_time.symm⟩
        rcases le_or_gt H.time α with h1 | h1
        · exact ⟨Fin.last _, subdivEdge_last _,
            fun t ht => ⟨by simpa [subdivLo] using h1.trans ht.1,
            by simpa [subdivHi] using ht.2.trans hβ.2⟩⟩
        · have h2 : β ≤ H.time := not_lt.1 fun h2 => hmid ⟨h1.le, h2.le⟩
          exact ⟨f.castSucc, subdivEdge_castSucc _ _, fun t ht =>
            ⟨by simpa [subdivLo] using hα.1.trans ht.1,
              by simpa [subdivHi] using ht.2.trans h2⟩⟩
      · exact ⟨f.castSucc, subdivEdge_castSucc _ _, fun t ht =>
          ⟨by simpa [subdivLo] using hα.1.trans ht.1,
            by simpa [subdivHi, hne] using ht.2.trans hβ.2⟩⟩
    subst hj
    have hd := sub_pos.2 (subdivInterval (e₀ := e) hτ j).2.1
    have hψ : MapsTo (fun x => (x - subdivLo H.time j) /
        (subdivHi e H.time j - subdivLo H.time j)) (Icc α β) (Icc 0 1) := fun x hx =>
      ⟨div_nonneg (sub_nonneg.2 (hjI hx).1) hd.le,
        (div_le_one hd).2 (by linarith [(hjI hx).2])⟩
    have hne : j ≠ (subdivHalf e (e, b)).1 := fun hh => by
      refine hn α (left_mem_Icc.2 hαβ.le) ?_
      rw [← hedge j α (hjI (left_mem_Icc.2 hαβ.le))]
      have := hK _ (hψ (left_mem_Icc.2 hαβ.le))
      rwa [← hh] at this
    exact ⟨j, _, hcolE j hne, fun x _ y _ hxy => div_lt_div_of_pos_right (by linarith) hd,
      by fun_prop, hψ, fun x hx => hedge j x (hjI hx)⟩
  · have hwv : w ≠ v := fun hh => hw (hh ▸ H.star.2.2.2.1 ▸
      ⟨lowerCentre, interior_subset H.star.1, rfl⟩)
    obtain ⟨he, hc⟩ := hkeep w hwv
    refine ⟨w.castSucc, subdivData_vertex_castSucc .., he, hc, fun n a ha => ?_⟩
    refine ⟨subdivHalf e a, ?_, ?_⟩
    · rw [subdivData_halfEdges_castSucc]
      exact (List.getElem?_map ..).trans (by rw [ha]; rfl)
    · have hd := sub_pos.2 (subdivInterval (e₀ := e) hτ (subdivHalf e a).1).2.1
      set len := subdivHi e H.time (subdivHalf e a).1 - subdivLo H.time (subdivHalf e a).1
      refine ⟨len, ⟨hd, by linarith [(subdivInterval (e₀ := e) hτ (subdivHalf e a).1).1,
          (subdivInterval (e₀ := e) hτ (subdivHalf e a).1).2.2]⟩, fun t => t / len, by simp,
        fun x _ y _ hxy => div_lt_div_of_pos_right hxy hd, by fun_prop,
        fun x hx => ⟨div_nonneg hx.1 hd.le, (div_le_one hd).2 hx.2⟩, fun t ht => ?_⟩
      refine (germ_subdivHalf ..).trans ?_
      rw [mul_div_cancel₀ _ hd.ne']
  · have hne : j ≠ (subdivHalf e (e, b)).1 := fun hh => hn α (left_mem_Icc.2 hαβ.le) (hh ▸ hK α hα)
    obtain ⟨h0, h1, h2⟩ := subdivInterval (e₀ := e) hτ j
    exact ⟨subdivEdge e j, _, (hcolE j hne).symm,
      fun x _ y _ hxy => by
        show subdivLo H.time j + _ * x < subdivLo H.time j + _ * y
        gcongr,
      by fun_prop, fun x hx => ⟨h0.trans (hI j x ⟨hα.1.trans hx.1, hx.2.trans hβ.2⟩).1,
        (hI j x ⟨hα.1.trans hx.1, hx.2.trans hβ.2⟩).2.trans h2⟩, fun x _ => rfl⟩
  · induction w using Fin.lastCases with
    | last =>
      exact absurd ⟨upperCentre, mid_mem_unitSquare (by constructor <;> norm_num),
        H.edge_time.symm.trans (subdivData_vertex_last ..).symm⟩ hw
    | cast w =>
      rw [subdivData_vertex_castSucc] at hw
      have hwv : w ≠ v := fun hh => hw (hh ▸ H.star.2.2.2.1 ▸
        ⟨lowerCentre, interior_subset H.star.1, rfl⟩)
      obtain ⟨he, hc⟩ := hkeep w hwv
      refine ⟨w, (subdivData_vertex_castSucc ..).symm, he.symm, ?_, fun n x hx => ?_⟩
      · show c w.castSucc ≫ _ = _
        rw [← hc]
        exact (Category.assoc _ _ _).trans (by erw [eqToHom_trans]; exact Category.comp_id _)
      rw [subdivData_halfEdges_castSucc] at hx
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hx)
      obtain ⟨h0, h1, h2⟩ := subdivInterval (e₀ := e) hτ (subdivHalf e a).1
      refine ⟨a, ha, 1, ⟨one_pos, le_rfl⟩, fun t =>
        (subdivHi e H.time (subdivHalf e a).1 - subdivLo H.time (subdivHalf e a).1) * t,
        mul_zero _, fun x _ y _ hxy => mul_lt_mul_of_pos_left hxy (sub_pos.2 h1), by fun_prop,
        fun x hx => ⟨mul_nonneg (sub_pos.2 h1).le hx.1,
          mul_le_one₀ (by linarith) hx.1 hx.2⟩, fun t ht => (germ_subdivHalf ..).symm⟩

end Data

variable {k : Type z} [Ring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U W : Set S}
  {M : Type w} [AddCommGroup M] [Module k M] {F : ColouredGraph C σ U → M}
  {G G₁ : ColouredGraph C σ U} {T : ℂ → S} {v : Fin G.numVertices} {i : ℕ} {e : Fin G.numEdges}
  {b : Bool} {q : ℕ → ℂ} {φ : ℝ → ℝ}
  (H : IsEndLeg G T v i e b q φ) {col : Fin (G.numEdges + 1) → C}
  {c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2))}
include H

/-- The value of a local function at the subdivided graph from a value at its new vertex. -/
theorem eq_of_upper (hF : IsLocalIn k W F) (hT : IsEmbeddedDisc σ W T)
    (h₁ : G₁.toGraphData = subdivData G.toGraphData e H.time col c)
    (hfar : col (subdivHalf e (e, !b)).1 = G.colour e)
    (hoth : ∀ f, f ≠ e → col f.castSucc = G.colour f)
    (hkeep : ∀ w, w ≠ v →
      ∃ he : G.ends w = (subdivData G.toGraphData e H.time col c).ends w.castSucc,
      G.vertexColour w ≫ castLine he = c w.castSucc)
    {X : C} (hX : col (subdivHalf e (e, b)).1 = X) {P Q : List (C × Bool)} (hP : P.length = i)
    (hv : G.ends v = P ++ ([(G.colour e, b)] ++ Q))
    (hv' : (subdivData G.toGraphData e H.time col c).ends v.castSucc =
      P ++ ([(X, b)] ++ Q))
    (a₂ : 𝟙_ C ⟶ lineObj [(X, !b), (G.colour e, b)])
    (hup : HasValue (subdivData G.toGraphData e H.time col c) T
      (unitSquare ∩ upperSide Complex.I (1 / 2))
      [⟨squareCentre, (X, !b)⟩, ⟨⟨1 / 2, 1⟩, (G.colour e, b)⟩] a₂)
    (hcol : G.vertexColour v = (c v.castSucc ≫ castLine hv') ≫
      inWord (o := lineLetter) (X := [(X, b)]) P Q rfl hv
        (linePairing.bend [(X, b)] (by simp [revFlip, opposite]) a₂)) : F G = F G₁ := by
  subst hX
  let Lp : List (Leg C) := P.zipIdx.map fun a => ⟨q a.2, a.1⟩
  let Lq : List (Leg C) := (Q.zipIdx (i + 1)).map fun a => ⟨q a.2, a.1⟩
  let x : Leg C := ⟨squareCentre, (col (subdivHalf e (e, b)).1, b)⟩
  let t : Leg C := ⟨⟨1 / 2, 1⟩, (G.colour e, b)⟩
  have hLp : Lp.map Leg.colour = P := by simp [Lp, Function.comp_def]
  have hLq : Lq.map Leg.colour = Q := by simp [Lq, Function.comp_def]
  have hlen : (G.halfEdges v).length = i + (Q.length + 1) := by
    have := congrArg List.length hv
    simpa [GraphData.ends, hP] using this
  have hrange : List.range (G.halfEdges v).length =
      List.range' 0 i ++ i :: List.range' (i + 1) Q.length := by
    rw [hlen, List.range_eq_range', ← List.range'_succ, ← List.range'_append_1, Nat.zero_add]
  have hpP : Lp.map Leg.point = (List.range' 0 i).map q := by
    rw [← hP, ← List.zipIdx_map_snd 0 P]
    simp only [Lp, List.map_map]
    rfl
  have hpQ : Lq.map Leg.point = (List.range' (i + 1) Q.length).map q := by
    rw [← List.zipIdx_map_snd (i + 1) Q]
    simp only [Lq, List.map_map]
    rfl
  have hne : ∀ j ∈ List.range' 0 i ++ List.range' (i + 1) Q.length,
      j < (G.halfEdges v).length ∧ j ≠ i := by
    intro j hj
    simp only [List.mem_append, List.mem_range'_1] at hj
    omega
  have hp₁ : (Lp ++ x :: Lq).map Leg.point =
      (List.range (G.halfEdges v).length).map (Function.update q i squareCentre) := by
    rw [hrange]
    simp only [List.map_append, List.map_cons, Function.update_self, hpP, hpQ, x]
    congr 1
    · exact List.map_congr_left fun j hj =>
        (Function.update_of_ne (hne j (List.mem_append_left _ hj)).2 _ _).symm
    · exact congrArg _ (List.map_congr_left fun j hj =>
        (Function.update_of_ne (hne j (List.mem_append_right _ hj)).2 _ _).symm)
  have hp₀ : (Lp ++ t :: Lq).map Leg.point = (List.range (G.halfEdges v).length).map q := by
    rw [hrange]
    simp only [List.map_append, List.map_cons, hpP, hpQ, t, H.top]
  have hc₁ : (subdivData G.toGraphData e H.time col c).ends v.castSucc =
      (Lp ++ x :: Lq).map Leg.colour := by simp [hv', hLp, hLq, x]
  have hc₀ : G.ends v = (Lp ++ t :: Lq).map Leg.colour := by simp [hv, hLp, hLq, t]
  -- the values
  have v₀ : HasValue G.toGraphData T unitSquare (Lp ++ t :: Lq)
      (G.vertexColour v ≫ castLine hc₀) := .vertex v lowerCentre hc₀ (hp₀ ▸ H.star)
  have v₁ : HasValue (subdivData G.toGraphData e H.time col c) T
      (unitSquare ∩ lowerSide Complex.I (1 / 2)) (Lp ++ x :: Lq) (c v.castSucc ≫ castLine hc₁) :=
    lowerSide_I ▸ .vertex (G := subdivData G.toGraphData e H.time col c) v.castSucc lowerCentre hc₁
      (hp₁ ▸ H.isStar_lower col c)
  have w₀ := hasValue_cast (List.append_assoc Lq Lp [t]).symm
    (hasValue_rot (Lp ++ [t]) Lq (hasValue_cast (by simp) v₀))
  have w₁ := hasValue_cast (List.append_assoc Lq Lp [x]).symm
    (hasValue_rot (Lp ++ [x]) Lq (hasValue_cast (by simp) v₁))
  -- the cut
  have hQI := isPiece_unitSquare
  have hl : ∃ m ∈ interior unitSquare, (conj Complex.I * m).re = (1 / 2 : ℝ) :=
    ⟨squareCentre, squareCentre_mem_interior, by simp⟩
  have hG₁ := h₁ ▸ w₁
  have hup₁ := h₁ ▸ hup
  have hfrQ : ∀ z ∈ frontier unitSquare, T z ∈ G₁.support → (conj Complex.I * z).re ≠ 1 / 2 := by
    rw [h₁]
    intro z hz hs hzb
    have hzb' : z.im = 1 / 2 := by simpa using hzb
    have hzQ := isPiece_unitSquare.frontier_subset hz
    rcases hs with ⟨w, hw⟩ | hs
    · induction w using Fin.lastCases with
      | last =>
        rw [subdivData_vertex_last, H.edge_time] at hw
        rw [← H.disc.injOn (mid_mem_unitSquare (by constructor <;> norm_num)) hzQ hw] at hzb'
        norm_num [upperCentre] at hzb'
      | cast w =>
        rw [subdivData_vertex_castSucc] at hw
        obtain rfl := H.star.2.2.2.2.2.1 w ⟨z, hzQ, hw.symm⟩
        rw [← H.disc.injOn (interior_subset H.star.1) hzQ (H.star.2.2.2.1.symm.trans hw)] at hzb'
        norm_num [lowerCentre] at hzb'
    · obtain ⟨f, u, hu, hfu⟩ := mem_iUnion.1 hs
      rcases H.mem_lines col c f hu hzQ hfu.symm with ⟨j, hj, hji, hjw⟩ | ⟨s, -, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hjw
        exact (H.im_lt hj hji hr).ne hzb'
      · obtain rfl : s = 1 / 2 := hzb'
        exact hz.2 (by simpa [squareCentre] using squareCentre_mem_interior)
  have hA : ∀ y ∈ Lq ++ Lp, (conj Complex.I * y.point).re ≠ 1 / 2 := by
    intro y hy
    have hy' : y.point ∈ (List.range' 0 i ++ List.range' (i + 1) Q.length).map q := by
      rw [List.map_append, ← hpP, ← hpQ, ← List.map_append]
      exact List.mem_map_of_mem (List.mem_append.2 (List.mem_append.1 hy).symm)
    obtain ⟨j, hj, hjy⟩ := List.mem_map.1 hy'
    have := H.low j (hne j hj).1 (hne j hj).2
    rw [hjy] at this
    simpa using this.ne
  have hfl : flipLeg x = ⟨squareCentre, (col (subdivHalf e (e, b)).1, !b)⟩ := by
    simp [flipLeg, x, opposite]
  have hc := isCutLegs_singleton G₁ H.disc hQI Complex.I_ne_zero hl
    (A := Lq ++ Lp) (x := x) (t := t)
    (hasLegs_of_hasValue G₁ H.disc hG₁ (hQI.inter_lowerSide _ _))
    (hfl.symm ▸ hasLegs_of_hasValue G₁ H.disc hup₁ (hQI.inter_upperSide _ _)) hfrQ hA
    (by simp [x])
  have hr : revFlip flipLeg [x] ++ [t] =
      [(⟨squareCentre, (col (subdivHalf e (e, b)).1, !b)⟩ : Leg C),
          ⟨⟨1 / 2, 1⟩, (G.colour e, b)⟩] := by
    simp [revFlip, hfl, t]
  have g₁ := hc.hasValue_glue w₁ (hasValue_cast hr.symm hup)
  refine hF.eq_of_hasValue hT w₀ ?_ (h₁ ▸ H.agreeOutside hfar hoth hkeep)
  rw [h₁]
  refine Eq.mp (congrArg (HasValue _ _ _ _) ?_) g₁
  rw [legCalculus_cast (L := [_, _]), hcol]
  rw [show c v.castSucc ≫ castLine hc₁ =
    (c v.castSucc ≫ castLine hv') ≫ castLine (hv'.symm.trans hc₁) by simp [castLine]]
  exact glue_rot_eq hLp hLq _ a₂ _ _ _ _ _ _ _ _ _ _

omit H

variable {P Q : List (C × Bool)}

/-- **A new vertex near the start of an edge**: it may be absorbed in the vertex there, whose
colour is followed by the bent one on the leg of the edge. -/
theorem eq_of_start (H : IsEndLeg G T v i e true q φ) (hF : IsLocalIn k W F)
    (hT : IsEmbeddedDisc σ W T)
    (h₁ : G₁.toGraphData = subdivData G.toGraphData e H.time col c)
    {X : C} (hX : col e.castSucc = X) (hfar : col (Fin.last G.numEdges) = G.colour e)
    (hoth : ∀ f, f ≠ e → col f.castSucc = G.colour f)
    (hkeep : ∀ w, w ≠ v →
      ∃ he : G.ends w = (subdivData G.toGraphData e H.time col c).ends w.castSucc,
      G.vertexColour w ≫ castLine he = c w.castSucc)
    (hP : P.length = i) (hv : G.ends v = P ++ ([(G.colour e, true)] ++ Q))
    (hv' : (subdivData G.toGraphData e H.time col c).ends v.castSucc =
      P ++ ([(X, true)] ++ Q))
    (hw : (subdivData G.toGraphData e H.time col c).ends (Fin.last G.numVertices) =
      [(X, false), (G.colour e, true)])
    (hcol : G.vertexColour v = (c v.castSucc ≫ castLine hv') ≫
      inWord (o := lineLetter) (X := [(X, true)]) P Q rfl hv
        (linePairing.bend [(X, true)] (by simp [revFlip, opposite])
          (c (Fin.last G.numVertices) ≫ castLine hw))) : F G = F G₁ := by
  subst hX
  have hX : col (subdivHalf e (e, true)).1 = col e.castSucc := by simp [subdivHalf]
  refine H.eq_of_upper hF hT h₁ (by simpa [subdivHalf] using hfar) hoth hkeep hX hP hv
    hv' (c (Fin.last G.numVertices) ≫ castLine hw) ?_ hcol
  exact upperSide_I ▸ .vertex (G := subdivData G.toGraphData e H.time col c)
    (L := [⟨squareCentre, (col e.castSucc, false)⟩, ⟨⟨1 / 2, 1⟩, (G.colour e, true)⟩])
    (Fin.last G.numVertices) upperCentre hw (H.isStar_upper col c)

/-- **A new vertex near the finish of an edge**: as at the start, with the colour of the new
vertex read from its other leg. -/
theorem eq_of_finish (H : IsEndLeg G T v i e false q φ) (hF : IsLocalIn k W F)
    (hT : IsEmbeddedDisc σ W T)
    (h₁ : G₁.toGraphData = subdivData G.toGraphData e H.time col c)
    {X : C} (hX : col (Fin.last G.numEdges) = X) (hfar : col e.castSucc = G.colour e)
    (hoth : ∀ f, f ≠ e → col f.castSucc = G.colour f)
    (hkeep : ∀ w, w ≠ v →
      ∃ he : G.ends w = (subdivData G.toGraphData e H.time col c).ends w.castSucc,
      G.vertexColour w ≫ castLine he = c w.castSucc)
    (hP : P.length = i) (hv : G.ends v = P ++ ([(G.colour e, false)] ++ Q))
    (hv' : (subdivData G.toGraphData e H.time col c).ends v.castSucc =
      P ++ ([(X, false)] ++ Q))
    (hw : (subdivData G.toGraphData e H.time col c).ends (Fin.last G.numVertices) =
      [(G.colour e, false), (X, true)])
    (hcol : G.vertexColour v = (c v.castSucc ≫ castLine hv') ≫
      inWord (o := lineLetter) (X := [(X, false)]) P Q rfl hv
        (linePairing.bend [(X, false)] (by simp [revFlip, opposite])
          (linePairing.turn [(G.colour e, false)] [(X, true)]
            (L := [(G.colour e, false), (X, true)])
            (L' := [(X, true), (G.colour e, false)]) rfl rfl
            (c (Fin.last G.numVertices) ≫ castLine hw)))) : F G = F G₁ := by
  subst hX
  have hup : HasValue (subdivData G.toGraphData e H.time col c) T
      (unitSquare ∩ upperSide Complex.I (1 / 2))
      ([(⟨⟨1 / 2, 1⟩, (G.colour e, false)⟩ : Leg C)] ++
        [(⟨squareCentre, (col (Fin.last G.numEdges), true)⟩ : Leg C)])
      (c (Fin.last G.numVertices) ≫ castLine hw) :=
    upperSide_I ▸ .vertex (G := subdivData G.toGraphData e H.time col c)
      (L := [⟨⟨1 / 2, 1⟩, (G.colour e, false)⟩, ⟨squareCentre, (col (Fin.last G.numEdges), true)⟩])
      (Fin.last G.numVertices) upperCentre hw (H.isStar_upper col c)
  have hrot := hasValue_rot _ _ hup
  rw [legCalculus_rot_eq] at hrot
  exact H.eq_of_upper hF hT h₁ (by simpa [subdivHalf] using hfar) hoth hkeep
    (X := col (Fin.last G.numEdges)) (by simp [subdivHalf]) hP hv hv' _ hrot hcol

end IsEndLeg

end BordismPresentation.StringNets
