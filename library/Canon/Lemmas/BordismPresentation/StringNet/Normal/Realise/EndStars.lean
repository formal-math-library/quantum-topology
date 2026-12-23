import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SubdivideData

/-!
# A subdivided edge near one of its ends

When the new vertex is put on an edge close to one of its ends, a disc holds the vertex at that end
in its lower and the new vertex in its upper half, both with straight legs, joined through the
centre, and the half between them lies in it.

## Main definitions and results

* `BordismPresentation.StringNets.IsEndLeg`: a disc at an end of an edge, with the edge upwards.
* `BordismPresentation.StringNets.exists_isEndLeg`: there is one.
* `BordismPresentation.StringNets.IsEndLeg.isStar_lower`, `isStar_upper`: the two stars.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- The middle of the upper half. -/
noncomputable def upperCentre : ℂ :=
  ⟨1 / 2, 3 / 4⟩

theorem mid_mem_unitSquare {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (⟨1 / 2, s⟩ : ℂ) ∈ unitSquare :=
  ⟨⟨by norm_num, by norm_num⟩, hs⟩

theorem mem_interior_lower {z : ℂ} (h1 : z ∈ interior unitSquare) (h2 : z.im < 1 / 2) :
    z ∈ interior (unitSquare ∩ {z : ℂ | z.im ≤ 1 / 2}) := by
  rw [interior_inter]
  exact ⟨h1, mem_interior.2 ⟨{z : ℂ | z.im < 1 / 2}, fun w hw => le_of_lt (α := ℝ) hw,
    isOpen_lt Complex.continuous_im continuous_const, h2⟩⟩

theorem mem_interior_upper {z : ℂ} (h1 : z ∈ interior unitSquare) (h2 : 1 / 2 < z.im) :
    z ∈ interior (unitSquare ∩ {z : ℂ | 1 / 2 ≤ z.im}) := by
  rw [interior_inter]
  exact ⟨h1, mem_interior.2 ⟨{z : ℂ | 1 / 2 < z.im}, fun w hw => le_of_lt (α := ℝ) hw,
    isOpen_lt continuous_const Complex.continuous_im, h2⟩⟩

theorem squareCentre_mem_frontier_halves :
    squareCentre ∈ frontier (unitSquare ∩ {z : ℂ | z.im ≤ 1 / 2}) ∧
      squareCentre ∈ frontier (unitSquare ∩ {z : ℂ | 1 / 2 ≤ z.im}) := by
  have hc : squareCentre ∈ unitSquare := interior_subset squareCentre_mem_interior
  have h : squareCentre.im = 1 / 2 := by simp
  refine ⟨⟨subset_closure ⟨hc, h.le⟩, fun hi => ?_⟩, ⟨subset_closure ⟨hc, h.ge⟩, fun hi => ?_⟩⟩ <;>
    rw [interior_inter] at hi
  · rw [Complex.interior_setOfPred_im_le] at hi
    exact h.not_lt hi.2
  · rw [Complex.interior_setOfPred_le_im] at hi
    exact h.not_gt hi.2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- A disc in which the vertex `v` sits at the middle of the lower half, its leg number `i`, the
end `(e, b)`, runs straight up to the top, in the time `φ`, and the other legs end below the middle
line. -/
structure IsEndLeg (G : ColouredGraph C σ U) (T : ℂ → S) (v : Fin G.numVertices) (i : ℕ)
    (e : Fin G.numEdges) (b : Bool) (q : ℕ → ℂ) (φ : ℝ → ℝ) : Prop where
  disc : IsEmbeddedDisc σ U T
  get : (G.halfEdges v)[i]? = some (e, b)
  top : q i = ⟨1 / 2, 1⟩
  low : ∀ j < (G.halfEdges v).length, j ≠ i → (q j).im < 1 / 2
  star : G.IsStar T unitSquare v lowerCentre ((List.range (G.halfEdges v).length).map q)
  zero : φ 0 = 0
  mono : StrictMonoOn φ (Icc 0 1)
  continuousOn : ContinuousOn φ (Icc 0 1)
  mapsTo : MapsTo φ (Icc 0 1) (Icc 0 1)
  line : ∀ t ∈ Icc (0 : ℝ) 1, G.germ (e, b) (φ t) = T ⟨1 / 2, 1 / 4 + 3 / 4 * t⟩

/-- There is a disc at every end of every edge with the edge upwards, in any given neighbourhood. -/
theorem exists_isEndLeg (G : ColouredGraph C σ U) {v : Fin G.numVertices} {i : ℕ}
    {e : Fin G.numEdges} {b : Bool} (hi : (G.halfEdges v)[i]? = some (e, b)) {W : Set S}
    (hW : W ∈ 𝓝[U] G.vertex v) :
    ∃ T q φ, IsEndLeg G T v i e b q φ ∧ IsEmbeddedDisc σ W T := by
  obtain ⟨hin, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨T, q, hT, hqi, hlow, hst⟩ := exists_endDisc G v hin hW
  obtain ⟨φ, p0, pm, pc, pI, pg⟩ := hst.2.2.2.2.1 i (e, b) (q i) hi
    (by rw [List.getElem?_map, List.getElem?_range hin]; rfl)
  refine ⟨T, q, φ, ⟨hT.mono inter_subset_left, hi, hqi, hlow, hst, p0, pm, pc, pI, fun t ht => ?_⟩,
    hT.mono inter_subset_right⟩
  rw [pg t ht, hqi]
  congr 1
  apply Complex.ext <;> simp [lowerCentre] <;> ring

namespace IsEndLeg

variable {G : ColouredGraph C σ U} {T : ℂ → S} {v : Fin G.numVertices} {i : ℕ}
  {e : Fin G.numEdges} {b : Bool} {q : ℕ → ℂ} {φ : ℝ → ℝ}

/-- The time of the new vertex. -/
noncomputable def time (_ : IsEndLeg G T v i e b q φ) : ℝ :=
  cond b (φ (2 / 3)) (1 - φ (2 / 3))

variable (H : IsEndLeg G T v i e b q φ)
include H

theorem lt_length : i < (G.halfEdges v).length :=
  (List.getElem?_eq_some_iff.1 H.get).1

theorem getElem_eq : (G.halfEdges v)[i]'H.lt_length = (e, b) :=
  (List.getElem?_eq_some_iff.1 H.get).2

theorem turn_mem : φ (2 / 3) ∈ Ioo (0 : ℝ) 1 := by
  have h23 : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, (H.mono h23 (right_mem_Icc.2 zero_le_one) (by norm_num)).trans_le
    (H.mapsTo (right_mem_Icc.2 zero_le_one)).2⟩
  have := H.mono (left_mem_Icc.2 zero_le_one) h23 (by norm_num)
  rwa [H.zero] at this

theorem time_mem : H.time ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := H.turn_mem
  cases b <;> constructor <;> simp [time] <;> linarith

theorem edge_time : G.edge e H.time = T upperCentre := by
  have h := H.line (2 / 3) (by constructor <;> norm_num)
  have e' : G.germ (e, b) (φ (2 / 3)) = G.edge e H.time := by cases b <;> rfl
  rw [← e', h]
  congr 1
  apply Complex.ext <;> norm_num [upperCentre]

theorem q_mem {j : ℕ} (hj : j < (G.halfEdges v).length) : q j ∈ frontier unitSquare :=
  H.star.2.1 _ (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)

theorem segment_mem {j : ℕ} (hj : j < (G.halfEdges v).length) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * lowerCentre + (t : ℂ) * q j ∈ unitSquare :=
  isPiece_unitSquare.segment_subset H.star.1 (H.q_mem hj)
    (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩)

theorem im_lt {j : ℕ} (hj : j < (G.halfEdges v).length) (hji : j ≠ i) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (((1 - t : ℝ) : ℂ) * lowerCentre + (t : ℂ) * q j).im < 1 / 2 := by
  have h1 := H.low j hj hji
  simp [lowerCentre]
  rcases ht.1.eq_or_lt with rfl | h0
  · norm_num
  · nlinarith [ht.2]

variable (col : Fin (G.numEdges + 1) → C)
  (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2)))

/-- The disc holds of the subdivided graph only the segments of the lower legs and the middle
vertical above the lower centre. -/
theorem mem_lines (f : Fin (G.numEdges + 1)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : w ∈ unitSquare) (hwu : T w = (subdivData G.toGraphData e H.time col c).edge f u) :
    (∃ j < (G.halfEdges v).length, j ≠ i ∧ w ∈ segment ℝ lowerCentre (q j)) ∨
      ∃ s ∈ Icc (1 / 4 : ℝ) 1, w = ⟨1 / 2, s⟩ := by
  have hold : subdivLo H.time f + (subdivHi e H.time f - subdivLo H.time f) * u ∈
      Icc (0 : ℝ) 1 := by
    obtain ⟨h0, h1, h2⟩ := subdivInterval (e₀ := e) H.time_mem f
    constructor <;> nlinarith [hu.1, hu.2]
  obtain ⟨z, hz, y, hy, hye⟩ := H.star.2.2.2.2.2.2 _ _ hold ⟨w, hw, hwu⟩
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨j, hj, rfl⟩ := hz
  obtain rfl : y = w := H.disc.injOn
    (isPiece_unitSquare.segment_subset H.star.1 (H.q_mem hj) hy) hw (hye.trans hwu.symm)
  rcases eq_or_ne j i with rfl | hji
  · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
    refine .inr ⟨1 / 4 + 3 / 4 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [H.top]
    apply Complex.ext <;> simp [lowerCentre] <;> ring
  · exact .inl ⟨j, hj, hji, hy⟩

/-- On a lower leg the old half-edge stays short of the new vertex. -/
theorem le_length {j : ℕ} (hj : j < (G.halfEdges v).length) (hji : j ≠ i) {ψ : ℝ → ℝ}
    (p0 : ψ 0 = 0) (pc : ContinuousOn ψ (Icc 0 1)) (pI : MapsTo ψ (Icc 0 1) (Icc 0 1))
    (pg : ∀ t ∈ Icc (0 : ℝ) 1,
      G.germ (G.halfEdges v)[j] (ψ t) = T (((1 - t : ℝ) : ℂ) * lowerCentre + (t : ℂ) * q j))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ψ t ≤ subdivHi e H.time (subdivHalf e (G.halfEdges v)[j]).1 -
      subdivLo H.time (subdivHalf e (G.halfEdges v)[j]).1 := by
  rcases eq_or_ne ((G.halfEdges v)[j]).1 e with he | hne
  · have hjb : (G.halfEdges v)[j] = (e, !b) := by
      refine Prod.ext he ?_
      by_contra hb
      refine hji ((G.nodup_halfEdges v).getElem_inj_iff.1
        (show (G.halfEdges v)[j] = (G.halfEdges v)[i]'H.lt_length from ?_))
      rw [H.getElem_eq]
      refine Prod.ext he ?_
      cases b <;> cases h : ((G.halfEdges v)[j]).2 <;> simp_all
    have hlen : subdivHi e H.time (subdivHalf e (G.halfEdges v)[j]).1 -
        subdivLo H.time (subdivHalf e (G.halfEdges v)[j]).1 = 1 - φ (2 / 3) := by
      rw [hjb]
      cases b <;> simp [subdivHalf, subdivHi, subdivLo, time]
    rw [hlen]
    by_contra hlt
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc ht.1 (pc.mono (Icc_subset_Icc_right ht.2))
      (show 1 - φ (2 / 3) ∈ Icc (ψ 0) (ψ t) from
        ⟨by rw [p0]; linarith [H.turn_mem.2], (not_le.1 hlt).le⟩)
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht.2⟩
    have h1 := pg x hx1
    rw [hxe, hjb, show G.germ (e, !b) (1 - φ (2 / 3)) = G.edge e H.time by
      cases b <;> simp [GraphData.germ, time], H.edge_time] at h1
    have h2 := congrArg Complex.im (H.disc.injOn
      (mid_mem_unitSquare (by constructor <;> norm_num)) (H.segment_mem hj hx1) h1)
    have := H.im_lt hj hji hx1
    rw [← h2] at this
    norm_num at this
  · refine (pI ht).2.trans_eq ?_
    rw [subdivHalf, if_neg fun h => hne (congrArg Prod.fst h)]
    simp [subdivHi, subdivLo, hne]

/-- The old vertex is a star in the lower half. -/
theorem isStar_lower : (subdivData G.toGraphData e H.time col c).IsStar T
    (unitSquare ∩ {z | z.im ≤ 1 / 2}) v.castSucc lowerCentre
    ((List.range (G.halfEdges v).length).map (Function.update q i squareCentre)) := by
  have hi := H.lt_length
  refine ⟨mem_interior_lower H.star.1 (by norm_num [lowerCentre]), fun x hx => ?_,
    by
      rw [subdivData_halfEdges_castSucc, List.length_map, List.length_range]
      exact (List.length_map _).symm,
    (subdivData_vertex_castSucc ..).trans H.star.2.2.2.1,
    fun j x z hx hz => ?_, fun w hw' => ?_, fun f u hu hfu => ?_⟩
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      exact squareCentre_mem_frontier_halves.1
    · rw [Function.update_of_ne hji]
      exact ⟨subset_closure
          ⟨isPiece_unitSquare.frontier_subset (H.q_mem hj), (H.low j hj hji).le⟩,
        fun h => (H.q_mem hj).2 (interior_mono inter_subset_left h)⟩
  · rw [subdivData_halfEdges_castSucc] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hx)
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some_inj] at hz
    subst hz
    obtain ⟨ψ₀, p0, pm, pc, pI, pg⟩ := H.star.2.2.2.2.1 j _ (q j) (List.getElem?_eq_getElem hj)
      (by rw [List.getElem?_map, List.getElem?_range hj]; rfl)
    set len := subdivHi e H.time (subdivHalf e (G.halfEdges v)[j]).1 -
      subdivLo H.time (subdivHalf e (G.halfEdges v)[j]).1 with hlen
    have hlen0 : 0 < len := sub_pos.2 (subdivInterval (e₀ := e) H.time_mem _).2.1
    have main : ∀ (ψ : ℝ → ℝ) (θ : ℝ), ψ 0 = 0 → StrictMonoOn ψ (Icc 0 1) →
        ContinuousOn ψ (Icc 0 1) → MapsTo ψ (Icc 0 1) (Icc 0 1) → 0 < θ → θ ≤ 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, ψ (θ * t) ≤ len) →
        (∀ t ∈ Icc (0 : ℝ) 1, G.germ (G.halfEdges v)[j] (ψ (θ * t)) =
          T (((1 - t : ℝ) : ℂ) * lowerCentre + (t : ℂ) * Function.update q i squareCentre j)) →
        ∃ χ : ℝ → ℝ, χ 0 = 0 ∧ StrictMonoOn χ (Icc 0 1) ∧ ContinuousOn χ (Icc 0 1) ∧
          MapsTo χ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            (subdivData G.toGraphData e H.time col c).germ (subdivHalf e (G.halfEdges v)[j])
              (χ t) = T (((1 - t : ℝ) : ℂ) * lowerCentre +
                (t : ℂ) * Function.update q i squareCentre j) := by
      intro ψ θ s0 sm sc sI hθ hθ1 hle hline
      have hI : MapsTo (fun t => θ * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
        ⟨mul_nonneg hθ.le ht.1, mul_le_one₀ hθ1 ht.1 ht.2⟩
      refine ⟨fun t => ψ (θ * t) / len, by simp [s0],
        fun s hs t ht hst => div_lt_div_of_pos_right
          (sm (hI hs) (hI ht) (mul_lt_mul_of_pos_left hst hθ)) hlen0,
        (sc.comp (by fun_prop) hI).div_const _,
        fun t ht => ⟨div_nonneg (sI (hI ht)).1 hlen0.le,
          (div_le_one hlen0).2 (hle t ht)⟩, fun t ht => ?_⟩
      refine (germ_subdivHalf ..).trans ?_
      rw [← hlen, mul_div_cancel₀ _ hlen0.ne', hline t ht]
    rcases eq_or_ne j i with rfl | hji
    · refine main φ (1 / 3) H.zero H.mono H.continuousOn H.mapsTo (by norm_num) (by norm_num)
        (fun t ht => ?_) fun t ht => ?_
      · refine (H.mono.monotoneOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (by constructor <;> norm_num : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1)
          (by linarith [ht.2])).trans_eq ?_
        rw [hlen, H.getElem_eq]
        cases b <;> simp [subdivHalf, subdivHi, subdivLo, time]
      · rw [H.getElem_eq, H.line _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, Function.update_self]
        congr 1
        apply Complex.ext <;> simp [lowerCentre, squareCentre] <;> ring
    · refine main ψ₀ 1 p0 pm pc pI one_pos le_rfl (fun t ht => ?_) fun t ht => ?_
      · rw [one_mul]
        exact H.le_length hj hji p0 pc pI pg ht
      · rw [one_mul, Function.update_of_ne hji, pg t ht]
  · obtain ⟨z, ⟨hz, hzle⟩, hzw⟩ := hw'
    induction w using Fin.lastCases with
    | last =>
      rw [subdivData_vertex_last, H.edge_time] at hzw
      have := H.disc.injOn hz (mid_mem_unitSquare (by constructor <;> norm_num)) hzw
      rw [this] at hzle
      norm_num at hzle
    | cast w =>
      rw [H.star.2.2.2.2.2.1 w ⟨z, hz, hzw.trans (subdivData_vertex_castSucc ..)⟩]
  · obtain ⟨w, ⟨hw', hwle⟩, hwu⟩ := hfu
    rcases H.mem_lines col c f hu hw' hwu with ⟨j, hj, hji, hjw⟩ | ⟨s, hs, rfl⟩
    · exact ⟨q j, List.mem_map.2 ⟨j, List.mem_range.2 hj, Function.update_of_ne hji _ _⟩,
        w, hjw, hwu⟩
    · refine ⟨squareCentre, List.mem_map.2 ⟨i, List.mem_range.2 hi, Function.update_self ..⟩,
        _, mem_segment_iff_exists.2 ⟨4 * s - 1, ⟨by linarith [hs.1], ?_⟩, ?_⟩, hwu⟩
      · have : s ≤ 1 / 2 := hwle
        linarith
      · apply Complex.ext <;> simp [lowerCentre, squareCentre] <;> ring

/-- The part of the old end below the new vertex, run downwards. -/
theorem exists_near : ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧
    ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      G.germ (e, b) (φ (2 / 3) * (1 - ψ t)) = T ⟨1 / 2, 3 / 4 - t / 4⟩ := by
  obtain ⟨hτ0, -⟩ := H.turn_mem
  have hI : MapsTo (fun t : ℝ => 2 / 3 - t / 3) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, φ (2 / 3 - t / 3) ≤ φ (2 / 3) := fun t ht =>
    H.mono.monotoneOn (hI ht) (by constructor <;> norm_num) (by linarith [ht.1])
  refine ⟨fun t => 1 - φ (2 / 3 - t / 3) / φ (2 / 3), by simp [hτ0.ne'],
    fun s hs t ht hst => sub_lt_sub_left (div_lt_div_of_pos_right
      (H.mono (hI ht) (hI hs) (by linarith)) hτ0) _,
    continuousOn_const.sub ((H.continuousOn.comp (by fun_prop) hI).div_const _),
    fun t ht => ⟨by linarith [(div_le_one hτ0).2 (hle t ht)],
      by linarith [div_nonneg (H.mapsTo (hI ht)).1 hτ0.le]⟩, fun t ht => ?_⟩
  rw [sub_sub_cancel, mul_div_cancel₀ _ hτ0.ne', H.line _ (hI ht)]
  congr 1
  apply Complex.ext <;> simp
  ring

/-- The part of the old end above the new vertex, run upwards. -/
theorem exists_far : ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧
    ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      G.germ (e, b) (φ (2 / 3) + (1 - φ (2 / 3)) * ψ t) = T ⟨1 / 2, 3 / 4 + t / 4⟩ := by
  have hd := sub_pos.2 H.turn_mem.2
  have hI : MapsTo (fun t : ℝ => 2 / 3 + t / 3) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, φ (2 / 3) ≤ φ (2 / 3 + t / 3) := fun t ht =>
    H.mono.monotoneOn (by constructor <;> norm_num) (hI ht) (by linarith [ht.1])
  refine ⟨fun t => (φ (2 / 3 + t / 3) - φ (2 / 3)) / (1 - φ (2 / 3)), by simp,
    fun s hs t ht hst => div_lt_div_of_pos_right
      (sub_lt_sub_right (H.mono (hI hs) (hI ht) (by linarith)) _) hd,
    ((H.continuousOn.comp (by fun_prop) hI).sub continuousOn_const).div_const _,
    fun t ht => ⟨div_nonneg (sub_nonneg.2 (hle t ht)) hd.le,
      (div_le_one hd).2 (by linarith [(H.mapsTo (hI ht)).2])⟩, fun t ht => ?_⟩
  rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, H.line _ (hI ht)]
  congr 1
  apply Complex.ext <;> simp
  ring

/-- The new vertex is a star in the upper half. -/
theorem isStar_upper : (subdivData G.toGraphData e H.time col c).IsStar T
    (unitSquare ∩ {z | 1 / 2 ≤ z.im}) (Fin.last G.numVertices) upperCentre
    (cond b [squareCentre, ⟨1 / 2, 1⟩] [⟨1 / 2, 1⟩, squareCentre]) := by
  have hup : upperCentre ∈ interior unitSquare := interior_unitSquare ▸
    ⟨⟨by norm_num [upperCentre], by norm_num [upperCentre]⟩, by norm_num [upperCentre],
      by norm_num [upperCentre]⟩
  have htop : (⟨1 / 2, 1⟩ : ℂ) ∈ frontier (unitSquare ∩ {z : ℂ | 1 / 2 ≤ z.im}) :=
    ⟨subset_closure ⟨mid_mem_unitSquare (right_mem_Icc.2 zero_le_one),
      show (1 / 2 : ℝ) ≤ 1 by norm_num⟩,
      fun h => (H.top ▸ H.q_mem H.lt_length).2 (interior_mono inter_subset_left h)⟩
  refine ⟨mem_interior_upper hup (by norm_num [upperCentre]), fun x hx => ?_,
    by cases b <;> simp only [subdivData_halfEdges_last, cond_true, cond_false] <;> rfl,
    (subdivData_vertex_last ..).trans H.edge_time,
    fun j x z hx hz => ?_, fun w hw' => ?_, fun f u hu hfu => ?_⟩
  · cases b <;>
      simp only [cond_true, cond_false, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl
    exacts [htop, squareCentre_mem_frontier_halves.2, squareCentre_mem_frontier_halves.2, htop]
  · have hc' : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) * upperCentre + (t : ℂ) * squareCentre =
        ⟨1 / 2, 3 / 4 - t / 4⟩ := fun t => by
      apply Complex.ext <;> simp [upperCentre, squareCentre] <;> ring
    have ht' : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) * upperCentre + (t : ℂ) * (⟨1 / 2, 1⟩ : ℂ) =
        ⟨1 / 2, 3 / 4 + t / 4⟩ := fun t => by
      apply Complex.ext <;> simp [upperCentre] <;> ring
    rw [subdivData_halfEdges_last] at hx
    match j with
    | 0 =>
      cases hx
      cases b <;> cases hz
      · obtain ⟨ψ, h0, h1, h2, h3, h4⟩ := H.exists_far
        refine ⟨ψ, h0, h1, h2, h3, fun t ht => ?_⟩
        rw [ht', ← h4 t ht]
        simp only [GraphData.germ, subdivData, subdivEdge_castSucc, subdivLo, subdivHi,
          Fin.lastCases_castSucc, if_true, cond_false, time]
        congr 1
        ring
      · obtain ⟨ψ, h0, h1, h2, h3, h4⟩ := H.exists_near
        refine ⟨ψ, h0, h1, h2, h3, fun t ht => ?_⟩
        rw [hc', ← h4 t ht]
        simp [GraphData.germ, subdivData, subdivLo, subdivHi, time]
    | 1 =>
      cases hx
      cases b <;> cases hz
      · obtain ⟨ψ, h0, h1, h2, h3, h4⟩ := H.exists_near
        refine ⟨ψ, h0, h1, h2, h3, fun t ht => ?_⟩
        rw [hc', ← h4 t ht]
        simp only [GraphData.germ, subdivData, subdivEdge_last, subdivLo, subdivHi,
          Fin.lastCases_last, cond_true, cond_false, time]
        congr 1
        ring
      · obtain ⟨ψ, h0, h1, h2, h3, h4⟩ := H.exists_far
        refine ⟨ψ, h0, h1, h2, h3, fun t ht => ?_⟩
        rw [ht', ← h4 t ht]
        simp [GraphData.germ, subdivData, subdivLo, subdivHi, time]
    | j + 2 => cases hx
  · obtain ⟨z, ⟨hz, hzle⟩, hzw⟩ := hw'
    induction w using Fin.lastCases with
    | last => rfl
    | cast w =>
      obtain rfl := H.star.2.2.2.2.2.1 w ⟨z, hz, hzw.trans (subdivData_vertex_castSucc ..)⟩
      rw [subdivData_vertex_castSucc, H.star.2.2.2.1] at hzw
      rw [H.disc.injOn hz (interior_subset H.star.1) hzw] at hzle
      exact absurd hzle (by norm_num [lowerCentre])
  · obtain ⟨w, ⟨hw', hwle⟩, hwu⟩ := hfu
    rcases H.mem_lines col c f hu hw' hwu with ⟨j, hj, hji, hjw⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hjw
      exact absurd hwle (not_le.2 (H.im_lt hj hji ht))
    · have hs2 : (1 / 2 : ℝ) ≤ s := hwle
      rcases le_total s (3 / 4) with h | h
      · refine ⟨squareCentre, by cases b <;> simp, _, mem_segment_iff_exists.2
          ⟨3 - 4 * s, ⟨by linarith, by linarith⟩, ?_⟩, hwu⟩
        apply Complex.ext <;> simp [upperCentre, squareCentre] <;> ring
      · refine ⟨⟨1 / 2, 1⟩, by cases b <;> simp, _, mem_segment_iff_exists.2
          ⟨4 * s - 3, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩, hwu⟩
        apply Complex.ext <;> simp [upperCentre] <;> ring

/-- The half between the two vertices lies in the disc. -/
theorem half_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (subdivData G.toGraphData e H.time col c).edge (subdivHalf e (e, b)).1 u ∈
      T '' unitSquare := by
  obtain ⟨hτ0, -⟩ := H.turn_mem
  have key : ∀ u ∈ Icc (0 : ℝ) 1, G.germ (e, b) (φ (2 / 3) * u) ∈ T '' unitSquare := by
    intro u hu
    have hu' : φ (2 / 3) * u ∈ Icc (φ 0) (φ (2 / 3)) := by
      rw [H.zero]
      exact ⟨mul_nonneg hτ0.le hu.1, mul_le_of_le_one_right hτ0.le hu.2⟩
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (H.continuousOn.mono (Icc_subset_Icc_right (by norm_num))) hu'
    exact ⟨⟨1 / 2, 1 / 4 + 3 / 4 * r⟩,
      mid_mem_unitSquare ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      hre ▸ (H.line r ⟨hr.1, hr.2.trans (by norm_num)⟩).symm⟩
  cases b
  · have := key (1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
    convert this using 1
    simp only [GraphData.germ, subdivData, subdivHalf, if_true, subdivEdge_last, subdivLo,
      subdivHi, Fin.lastCases_last, cond_false, time]
    congr 1
    ring
  · have := key u hu
    convert this using 1
    simp [GraphData.germ, subdivData, subdivHalf, subdivLo, subdivHi, time]

end IsEndLeg

end BordismPresentation.StringNets
