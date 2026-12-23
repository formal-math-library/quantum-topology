import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopGraph
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Marked.PullDisc
import Canon.Lemmas.BordismPresentation.StringNet.Marked.StrandVertex

/-!
# A folded square round a marked point

In the folded square round a marked point a loop on the rim of the straight square crosses the edge
from the marked point above it, and a loop round the notch is a strand below it.

## Main results

* `BordismPresentation.StringNets.isStar_pullMap`: the crossing.
* `BordismPresentation.StringNets.vertex_loopData_pullMap`,
  `BordismPresentation.StringNets.support_loopData_pullMap`,
  `BordismPresentation.StringNets.edge_loopData_pullMap`: the strand below.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {k : ℂ → S} {G : GraphData C S} {A : C}

section Loop

variable (hk : InjOn k pullBox)
include hk

/-- Below the marked point the loop round the notch has no vertex. -/
theorem vertex_loopData_pullMap (hG : ∀ z ∈ pullBox, ∀ w, G.vertex w = k z → z = squareCentre) :
    ∀ w, (loopData G (shiftPath ((k ∘ notchMap) ∘ rim) (1 / 8)) A).vertex w ∈
        (k ∘ pullMap) '' unitSquare →
      (loopData G (shiftPath ((k ∘ notchMap) ∘ rim) (1 / 8)) A).vertex w = k squareCentre := by
  refine Fin.lastCases (fun ⟨z, hz, hw⟩ => ?_) fun w ⟨z, hz, hw⟩ => ?_
  · simp only [Fin.snoc_last] at hw
    have hr := rim_mem (t := Int.fract (0 + 1 / 8)) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have := (im_eq_one_of_pullMap hr hz (.inr (hk (mapsTo_pullMap hz)
      (unitSquare_subset_pullBox (mapsTo_notchMap hr.1)) hw))).1
    rw [zero_add, Int.fract_eq_self.2 (by norm_num), (rim_quarters _).1 (by norm_num)] at this
    norm_num at this
  · simp only [Fin.snoc_castSucc] at hw ⊢
    rw [← hw]
    exact congrArg k (hG _ (mapsTo_pullMap hz) w hw.symm)

/-- There are the edge from the marked point and the strand below it. -/
theorem support_loopData_pullMap
    (hG : ∀ z ∈ pullBox, k z ∈ G.support → ∃ y ≥ 0, z = ⟨1 / 2, 1 / 2 + y⟩) :
    (loopData G (shiftPath ((k ∘ notchMap) ∘ rim) (1 / 8)) A).support ∩
        (k ∘ pullMap) '' unitSquare ⊆ (k ∘ pullMap) ''
      (segment ℝ ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, 1⟩ ∪ segment ℝ ⟨0, 1 / 4⟩ ⟨1, 1 / 4⟩) := by
  rintro _ ⟨hx, z, hz, rfl⟩
  refine mem_image_of_mem _ ?_
  rw [support_loopData] at hx
  rcases hx with hx | ⟨t, ht, hx⟩
  · obtain ⟨y, hy, hy'⟩ := hG _ (mapsTo_pullMap hz) hx
    obtain rfl := eq_of_pullMap_leg hy hy'
    have : 1 / 2 + y / 2 ≤ 1 := hz.2.2
    exact .inl (mem_segment_iff_exists.2 ⟨y, ⟨hy, by linarith⟩, Complex.ext (by simp; ring)
      (by simp; ring)⟩)
  · have hr := rim_mem (t := Int.fract (t + 1 / 8)) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have h1 := hk (mapsTo_pullMap hz) (unitSquare_subset_pullBox (mapsTo_notchMap hr.1)) hx.symm
    obtain ⟨h2, h3⟩ := im_eq_one_of_pullMap hr hz (.inr h1)
    obtain ⟨x, hx, hx'⟩ := exists_roof h2 h3
    rw [hx', ← pullMap_strand hx] at h1
    rw [pullMap_injective h1]
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    exact .inr (mem_segment_iff_exists.2 ⟨1 / 2 + x, ⟨by linarith, by linarith⟩,
      Complex.ext (by simp) (by simp; ring)⟩)

end Loop

/-- The loop round the notch passes below the marked point from the right to the left. -/
theorem edge_loopData_pullMap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shiftPath ((k ∘ notchMap) ∘ rim) (1 / 8) (7 / 16 + t / 8) = (k ∘ pullMap) ⟨1 - t, 1 / 4⟩ := by
  show k (notchMap (rim (Int.fract (7 / 16 + t / 8 + 1 / 8)))) = k (pullMap ⟨1 - t, 1 / 4⟩)
  rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    (rim_quarters _).2.2.1 (by linarith [ht.1]) (by linarith [ht.2]),
    show 1 - t = 1 / 2 + (1 / 2 - t) by ring,
    pullMap_strand (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
  congr 3
  ring

/-- **A loop on the rim crosses the edge from the marked point above it.** The loop `l` gets a
vertex on the bottom side. -/
theorem isStar_pullMap [Preadditive C] (hk : InjOn k pullBox) {q : Fin G.numVertices}
    {e l e' : Fin G.numEdges}
    (hh : G.halfEdges q = [(e, false), (l, false), (e', true), (l, true)]) (hne : e ≠ l)
    (hne' : e' ≠ l) (hq : G.vertex q = k ⟨1 / 2, 1⟩)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t = k ⟨1 / 2, 1 / 2 + t / 2⟩)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, G.edge l t = k (rim (Int.fract (5 / 8 + t))))
    (he' : ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, G.edge e' (ψ t) = k ⟨1 / 2, 1 + t / 2⟩)
    (hv : ∀ z ∈ unitSquare, ∀ w, G.vertex w = k (pullMap z) → w = q ∨ z = squareCentre)
    (hs : ∀ z ∈ unitSquare, k (pullMap z) ∈ G.support →
      (z.re = 1 / 2 ∧ 1 / 2 ≤ z.im) ∨ z.im = 3 / 4 - |z.re - 1 / 2|) :
    (strandData G l (1 / 2)).IsStar (k ∘ pullMap) (unitSquare \ {⟨1 / 2, 1 / 2⟩}) q.castSucc
      ⟨1 / 2, 3 / 4⟩ [⟨1 / 2, 1 / 2⟩, ⟨1, 1 / 4⟩, ⟨1 / 2, 1⟩, ⟨0, 1 / 4⟩] := by
  have hgt : ∀ t a b : ℝ, (k ∘ pullMap) (((1 - t : ℝ) : ℂ) * ⟨1 / 2, 3 / 4⟩ + (t : ℂ) * ⟨a, b⟩) =
      k (pullMap ⟨(1 - t) * (1 / 2) + t * a, (1 - t) * (3 / 4) + t * b⟩) := fun t a b =>
    congrArg (k ∘ pullMap) (Complex.ext (by simp) (by simp))
  refine ⟨mem_interior.2 ⟨openUnitSquare \ {squareCentre}, sdiff_subset_sdiff_left
    openUnitSquare_subset, isOpen_openUnitSquare.sdiff isClosed_singleton, ⟨?_, ?_⟩⟩, ?_, ?_, ?_,
    fun j a z ha hz => ?_, ?_, fun j t ht => ?_⟩
  · constructor <;> constructor <;> norm_num
  · intro h
    have := congrArg Complex.im (mem_singleton_iff.1 h)
    norm_num [squareCentre] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨mem_frontier_punctured (.inr rfl), ?_, ?_, ?_⟩
    all_goals
      refine mem_frontier_punctured (.inl ⟨?_, fun h => ?_⟩)
      · constructor <;> constructor <;> norm_num
      · simp [openUnitSquare, Complex.mem_reProdIm] at h
  · simp [hh]
  · simp only [Fin.lastCases_castSucc]
    rw [hq]
    exact congrArg k (by simpa using (pullMap_roof (x := 0) (by norm_num)).symm)
  · simp only [Fin.lastCases_castSucc, hh, List.map_cons, List.map_nil, subdivHalf,
      Prod.mk.injEq, hne, hne', and_true, and_false, if_true, if_false, reduceCtorEq] at ha
    match j with
    | 0 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _, fun t ht => ?_⟩
      simp only [GraphData.germ, cond_false, subdivEdge_castSucc, subdivLo, subdivHi,
        Fin.lastCases_castSucc, if_neg hne, id]
      rw [show 0 + (1 - 0) * (1 - t) = 1 - t by ring,
        he _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, hgt,
        show (1 - t) * (1 / 2) + t * (1 / 2) = 1 / 2 by ring,
        show (1 - t) * (3 / 4) + t * (1 / 2) = 1 / 2 + (1 - t) / 4 by ring,
        pullMap_leg (by linarith [ht.2])]
      congr 3
      ring
    | 1 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨fun t => t / 8, by simp, fun a _ b _ hab => by simp only; linarith, by fun_prop,
        fun t ht => ⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩,
        fun t ht => ?_⟩
      simp only [GraphData.germ, cond_false, subdivEdge_last, subdivLo, subdivHi,
        Fin.lastCases_last]
      rw [hl _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        show 5 / 8 + (1 / 2 + (1 - 1 / 2) * (1 - t / 8)) = 5 / 8 - t / 16 + 1 by ring,
        Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        (rim_quarters _).2.2.1 (by linarith [ht.2]) (by linarith [ht.1]), hgt,
        show (1 - t) * (1 / 2) + t * 1 = 1 / 2 + t / 2 by ring,
        show (1 - t) * (3 / 4) + t * (1 / 4) = 3 / 4 - |t / 2| by
          rw [abs_of_nonneg (by linarith [ht.1])]; ring,
        pullMap_roof (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      congr 2
      ring
    | 2 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      obtain ⟨ψ, ψ0, ψm, ψc, ψI, hψ⟩ := he'
      refine ⟨ψ, ψ0, ψm, ψc, ψI, fun t ht => ?_⟩
      simp only [GraphData.germ, cond_true, subdivEdge_castSucc, subdivLo, subdivHi,
        Fin.lastCases_castSucc, if_neg hne']
      rw [show 0 + (1 - 0) * ψ t = ψ t by ring, hψ t ht, hgt,
        show (1 - t) * (1 / 2) + t * (1 / 2) = 1 / 2 by ring,
        show (1 - t) * (3 / 4) + t * 1 = 1 / 2 + (1 + t) / 4 by ring,
        pullMap_leg (by linarith [ht.1])]
      congr 2
      ring
    | 3 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨fun t => t / 8, by simp, fun a _ b _ hab => by simp only; linarith, by fun_prop,
        fun t ht => ⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩,
        fun t ht => ?_⟩
      simp only [GraphData.germ, cond_true, subdivEdge_castSucc, subdivLo, subdivHi,
        Fin.lastCases_castSucc, if_true]
      rw [hl _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        show 5 / 8 + (0 + (1 / 2 - 0) * (t / 8)) = 5 / 8 + t / 16 by ring,
        Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        (rim_quarters _).2.2.1 (by linarith [ht.1]) (by linarith [ht.2]), hgt,
        show (1 - t) * (1 / 2) + t * 0 = 1 / 2 + -(t / 2) by ring,
        show (1 - t) * (3 / 4) + t * (1 / 4) = 3 / 4 - |-(t / 2)| by
          rw [abs_neg, abs_of_nonneg (by linarith [ht.1])]; ring,
        pullMap_roof (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
      congr 2
      ring
    | n + 4 => simp at ha
  · refine Fin.lastCases (fun ⟨z, hz, hw⟩ => ?_) fun w ⟨z, hz, hw⟩ => ?_
    · simp only [Fin.lastCases_last] at hw
      rw [hl _ ⟨by norm_num, by norm_num⟩, show (5 / 8 + 1 / 2 : ℝ) = 1 / 8 + 1 by norm_num,
        Int.fract_add_one, Int.fract_eq_self.2 (by norm_num)] at hw
      have hr := rim_mem (t := 1 / 8) (by norm_num)
      have := (im_eq_one_of_pullMap hr hz.1 (.inl (hk (mapsTo_pullMap hz.1)
        (unitSquare_subset_pullBox hr.1) hw))).1
      rw [(rim_quarters _).1 (by norm_num)] at this
      norm_num at this
    · simp only [Fin.lastCases_castSucc] at hw
      rw [(hv z hz.1 w hw.symm).resolve_right hz.2]
  · rintro ⟨z, hz, he⟩
    obtain ⟨h1, h2, h3⟩ := subdivInterval (e₀ := l) (τ := 1 / 2) (by norm_num) j
    have hz' : (k ∘ pullMap) z ∈ G.support :=
      he ▸ edge_mem_support _ _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    obtain ⟨x, hx, hzx⟩ := roof_cases hz.1 (hs z hz.1 hz')
    exact ⟨x, hx, he ▸ mem_image_of_mem _ hzx⟩

end BordismPresentation.StringNets
