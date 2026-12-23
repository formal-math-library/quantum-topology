import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Inscribed
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Value.Cut
import Canon.Lemmas.BordismPresentation.StringNet.Value.Split
import Canon.Lemmas.BordismPresentation.StringNet.Value.Crossing
import Mathlib.Analysis.Convex.Join

/-!
# Values on convex pieces are values of discs

A value of a graph on a convex piece of a disc is its value in a smaller disc, whose coordinates
are those of a polygon inscribed in the piece.

## Main definitions

* `BordismPresentation.StringNets.IsDiscValue`: a value in the coordinates of a polygon.

## Main results

* `BordismPresentation.StringNets.exists_isDiscValue`: values on pieces are values of discs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate Manifold

universe s v u

section Plane

variable {Q F R : Set ℂ} {n m x y z : ℂ} {b : ℝ}

/-- The points of a piece on a line through it lie between the ends. -/
theorem IsMarkedLine.mem_segment (hQ : IsPiece Q) (H : IsMarkedLine Q n b m x y) (hz : z ∈ Q)
    (hzb : (conj n * z).re = b) : z ∈ segment ℝ y x := by
  have h : (conj n * y).im ≤ (conj n * z).im ∧ (conj n * z).im ≤ (conj n * x).im := by
    by_cases hi : z ∈ interior Q
    · exact (H.between hQ hi hzb).imp le_of_lt le_of_lt
    · have := H.lower_lt.trans H.lt_upper
      rcases H.eq_or_eq hQ ⟨subset_closure hz, hi⟩ hzb with rfl | rfl
      exacts [⟨this.le, le_rfl⟩, ⟨le_rfl, this.le⟩]
  have hlt := sub_pos.2 (H.lower_lt.trans H.lt_upper)
  rw [segment_eq_image_lineMap]
  refine ⟨((conj n * z).im - (conj n * y).im) / ((conj n * x).im - (conj n * y).im),
    ⟨div_nonneg (sub_nonneg.2 h.1) hlt.le, (div_le_one hlt).2 (by linarith)⟩, ?_⟩
  refine mul_left_cancel₀ (by simpa using H.ne_zero : conj n ≠ 0) ?_
  rw [AffineMap.lineMap_apply_module', mul_add, mul_smul_comm, mul_sub]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, H.upper_line, H.lower_line, hzb]
    simp
  · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
    rw [div_mul_cancel₀ _ hlt.ne']
    ring

/-- The part of an inscribed polygon on the lower side of a line through two of its corners. -/
theorem convexHull_inter_lowerSide (hQ : IsPiece Q) (H : IsMarkedLine Q n b m x y)
    (hF : F ⊆ frontier Q) (hx : x ∈ F) (hy : y ∈ F) (hR : R ⊆ frontier (Q ∩ lowerSide n b))
    (hRF : R ∩ frontier Q ⊆ F) :
    convexHull ℝ (F ∩ lowerSide n b ∪ R) = convexHull ℝ F ∩ lowerSide n b := by
  have hFQ : convexHull ℝ F ⊆ Q := convexHull_min (hF.trans hQ.frontier_subset) hQ.convex
  have hxl : x ∈ F ∩ lowerSide n b := ⟨hx, H.upper_line.le⟩
  have hyl : y ∈ F ∩ lowerSide n b := ⟨hy, H.lower_line.le⟩
  refine subset_antisymm (convexHull_min (union_subset
    (inter_subset_inter_left _ (subset_convexHull ℝ F)) fun z hz => ?_)
    ((convex_convexHull ℝ F).inter (convex_lowerSide n b))) fun z hz => ?_
  · rcases mem_frontier_of_frontier_inter_lowerSide H.ne_zero (hR hz) with h | h
    · exact ⟨subset_convexHull ℝ F (hRF ⟨hz, h.1⟩), h.2⟩
    · refine ⟨?_, h.le⟩
      exact (convex_convexHull ℝ F).segment_subset (subset_convexHull ℝ F hy)
        (subset_convexHull ℝ F hx) (H.mem_segment hQ ((hQ.inter_lowerSide n b).frontier_subset
          (hR hz)).1 h)
  · have hline : ∀ w ∈ convexHull ℝ F, (conj n * w).re = b →
        w ∈ convexHull ℝ (F ∩ lowerSide n b ∪ R) := fun w hw hwb =>
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (.inl hyl))
        (subset_convexHull ℝ _ (.inl hxl)) (H.mem_segment hQ (hFQ hw) hwb)
    have hunion : F = (F ∩ lowerSide n b) ∪ (F ∩ upperSide n b) := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      exact fun w _ => le_total (conj n * w).re b
    obtain ⟨hzF, hzb⟩ := hz
    have hne : (F ∩ upperSide n b).Nonempty := ⟨x, hx, H.upper_line.ge⟩
    rw [hunion, convexHull_union ⟨x, hxl⟩ hne, mem_convexJoin] at hzF
    obtain ⟨a, ha, c, hc, hzac⟩ := hzF
    have hup : Convex ℝ (upperSide n b) := by
      rw [upperSide_eq_lowerSide]
      exact convex_lowerSide _ _
    have hcb : c ∈ upperSide n b := convexHull_min inter_subset_right hup hc
    obtain ⟨w, hw, hwb⟩ := (convex_segment z c).isPreconnected.intermediate_value
      (left_mem_segment ℝ z c) (right_mem_segment ℝ z c)
      (f := fun w => (conj n * w).re) (Continuous.continuousOn (by fun_prop)) ⟨hzb, hcb⟩
    rw [mem_segment_iff_wbtw] at hzac hw
    have haF : a ∈ convexHull ℝ F := convexHull_mono inter_subset_left ha
    have hcF : c ∈ convexHull ℝ F := convexHull_mono inter_subset_left hc
    have hzF := (convex_convexHull ℝ F).segment_subset haF hcF hzac.mem_segment
    exact (convex_convexHull ℝ _).segment_subset (convexHull_mono subset_union_left ha)
      (hline w ((convex_convexHull ℝ F).segment_subset hzF hcF hw.mem_segment) hwb)
      (hzac.trans_right_left hw).mem_segment

/-- The same on the upper side. -/
theorem convexHull_inter_upperSide (hQ : IsPiece Q) (H : IsMarkedLine Q n b m x y)
    (hF : F ⊆ frontier Q) (hx : x ∈ F) (hy : y ∈ F) (hR : R ⊆ frontier (Q ∩ upperSide n b))
    (hRF : R ∩ frontier Q ⊆ F) :
    convexHull ℝ (F ∩ upperSide n b ∪ R) = convexHull ℝ F ∩ upperSide n b := by
  simpa only [lowerSide_neg] using convexHull_inter_lowerSide hQ H.neg hF hy hx
    (by rwa [lowerSide_neg]) hRF

/-- A line through the interior of a piece leaves interior points on its lower side. -/
theorem nonempty_interior_inter_lowerSide (hn : n ≠ 0) (hm : m ∈ interior Q)
    (hmb : (conj n * m).re = b) : (interior (Q ∩ lowerSide n b)).Nonempty := by
  have hc : ContinuousAt (fun t : ℝ => m - t • n) 0 := Continuous.continuousAt (by fun_prop)
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, m - t • n ∈ interior Q :=
    nhdsWithin_le_nhds (hc.eventually_mem (isOpen_interior.mem_nhds (by simpa using hm)))
  obtain ⟨t, ht, ht0⟩ := (h0.and eventually_mem_nhdsWithin).exists
  rw [interior_inter, interior_lowerSide hn]
  refine ⟨m - t • n, ht, ?_⟩
  rw [mem_ofPred_eq, mul_sub, mul_smul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.sub_re, hmb]
  have := mul_pos (mem_Ioi.1 ht0) (Complex.normSq_pos.2 hn)
  simpa using this

/-- The same on the upper side. -/
theorem nonempty_interior_inter_upperSide (hn : n ≠ 0) (hm : m ∈ interior Q)
    (hmb : (conj n * m).re = b) : (interior (Q ∩ upperSide n b)).Nonempty := by
  rw [← lowerSide_neg]
  exact nonempty_interior_inter_lowerSide (neg_ne_zero.2 hn) hm (by simp [← hmb])

end Plane

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- The part of the graph in the polygon `P` has a value in the disc of some coordinates of the
polygon. -/
def IsDiscValue (G : GraphData C S) (g : ℂ → S) (P : Set ℂ) (L : List (Leg C))
    (y : 𝟙_ C ⟶ legsObj L) : Prop :=
  ∃ B : ℂ ≃ₜ ℂ, IsPositivePL B ∧ B '' unitSquare = P ∧
    HasValue G (g ∘ B) unitSquare (L.map (moveLeg B.symm))
      (y ≫ castLine (map_colour_moveLeg B.symm L).symm)

/-- The part of the graph in the piece `Q` lies in all inscribed polygons with certain corners and
has a value there. -/
def HasDiscValues (G : GraphData C S) (g : ℂ → S) (Q : Set ℂ) (L : List (Leg C))
    (y : 𝟙_ C ⟶ legsObj L) : Prop :=
  ∃ R ⊆ frontier Q, R.Finite ∧ ∀ F ⊆ frontier Q, F.Finite → R ⊆ F →
    G.support ∩ g '' Q ⊆ g '' convexHull ℝ F ∧ IsDiscValue G g (convexHull ℝ F) L y

/-- A value on an equal list of legs. -/
theorem hasValue_of_eq {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {L L' : List (Leg C)}
    (e : L = L') {c : 𝟙_ C ⟶ legsObj L} {c' : 𝟙_ C ⟶ legsObj L'} (hv : HasValue G h Q L c)
    (hc : c' = c ≫ castLine (congrArg (List.map Leg.colour) e)) : HasValue G h Q L' c' := by
  subst e
  simpa [hc, castLine] using hv

/-- The homeomorphism carries the centre to `m` and is linear on the rays from there. -/
def IsConical (B : ℂ ≃ₜ ℂ) (m : ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ z, B (squareCentre + r • (z - squareCentre)) = m + r • (B z - m)

section Conical

variable {B : ℂ ≃ₜ ℂ} {m : ℂ} {Q : Set ℂ}

theorem IsConical.map_centre (h : IsConical B m) : B squareCentre = m := by
  simpa using h 0 le_rfl squareCentre

theorem IsConical.combination (h : IsConical B m) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    B (((1 - t : ℝ) : ℂ) * squareCentre + (t : ℂ) * B.symm z) =
      ((1 - t : ℝ) : ℂ) * m + (t : ℂ) * z := by
  have := h t ht (B.symm z)
  rw [B.apply_symm_apply] at this
  convert this using 1
  · congr 1; push_cast; rw [Complex.real_smul]; ring
  · push_cast; rw [Complex.real_smul]; ring

theorem IsConical.image_segment (h : IsConical B m) (z : ℂ) :
    B '' segment ℝ squareCentre (B.symm z) = segment ℝ m z := by
  ext w
  simp only [mem_image, mem_segment_iff_exists]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (h.combination ht.1 z).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, h.combination ht.1 z⟩

/-- Such a positive piecewise-linear homeomorphism keeps the cyclic order of the rays. -/
theorem IsConical.ccw_symm (h : IsConical B m) (hB : IsPositivePL B) {x y z : ℂ}
    (hxyz : Ccw m x y z) : Ccw squareCentre (B.symm x) (B.symm y) (B.symm z) := by
  obtain ⟨ε, F, hε, -, hF, hBF, -, hccw⟩ := exists_rayMap_ccwVec (hB.symm.selection m)
    Filter.univ_mem B.symm.continuous.continuousOn B.symm.injective.injOn
  have hval : ∀ w, F (w - m) = B.symm w - squareCentre := fun w => by
    have hpos : 0 < ‖w - m‖ + 1 := by positivity
    set r := ε / (‖w - m‖ + 1) with hr
    have hr0 : 0 < r := div_pos hε hpos
    have h1 := hBF (r • (w - m)) (by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hr, div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith)
    have h2 := h r hr0.le (B.symm w)
    rw [B.apply_symm_apply] at h2
    rw [← h2, B.symm_apply_apply, ← h.map_centre, B.symm_apply_apply, h.map_centre, hF _ _ hr0,
      add_right_inj] at h1
    exact (smul_right_injective ℂ hr0.ne' h1).symm
  have := hccw _ _ _ hxyz
  rwa [hval, hval, hval] at this

/-- A frontier point of the piece in an inscribed polygon comes from the rim. -/
theorem symm_mem_frontier (hB : B '' unitSquare ⊆ Q) {z : ℂ} (hz : z ∈ frontier Q)
    (hzB : z ∈ B '' unitSquare) : B.symm z ∈ frontier unitSquare := by
  obtain ⟨w, hw, rfl⟩ := hzB
  rw [B.symm_apply_apply]
  refine ⟨subset_closure hw, fun hi => hz.2 (interior_mono hB ?_)⟩
  rw [← B.image_interior]
  exact mem_image_of_mem B hi

omit [PivotalCategoryB C] in
/-- **A star in the coordinates of an inscribed polygon** with the vertex in the centre. -/
theorem isStar_comp {G : GraphData C S} {g : ℂ → S} {v : Fin G.numVertices} {q : List ℂ}
    (hs : G.IsStar g Q v m q) (hr : IsConical B m) (hB : B '' unitSquare ⊆ Q)
    (hq : ∀ z ∈ q, z ∈ B '' unitSquare) :
    G.IsStar (g ∘ B) unitSquare v squareCentre (q.map B.symm) := by
  obtain ⟨-, hfr, hlen, hv, hleg, hone, hedge⟩ := hs
  have hsub : (g ∘ B) '' unitSquare ⊆ g '' Q := by
    rw [image_comp]; exact image_mono hB
  refine ⟨squareCentre_mem_interior, fun z hz => ?_, by rwa [List.length_map], ?_,
    fun i a z ha hz => ?_, fun w hw => hone w (hsub hw), fun e t ht he => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact symm_mem_frontier hB (hfr w hw) (hq w hw)
  · rw [hv, Function.comp_apply, hr.map_centre]
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨ψ, h0, hψ, hψc, hψI, h⟩ := hleg i a w ha hw
    exact ⟨ψ, h0, hψ, hψc, hψI, fun t ht => by
      rw [h t ht, Function.comp_apply, hr.combination ht.1]⟩
  · obtain ⟨z, hz, he⟩ := hedge e t ht (hsub he)
    exact ⟨_, List.mem_map_of_mem hz, by rwa [image_comp, hr.image_segment]⟩

/-- The homeomorphism carries the two sides of the vertical line through the centre to those of the
given line, the lower half of it downwards. -/
structure IsLined (B : ℂ ≃ₜ ℂ) (n m : ℂ) : Prop where
  le_iff : ∀ z, z.re ≤ 1 / 2 ↔ (conj n * B z).re ≤ (conj n * m).re
  ge_iff : ∀ z, 1 / 2 ≤ z.re ↔ (conj n * m).re ≤ (conj n * B z).re
  lower_lt : (conj n * B ⟨1 / 2, 0⟩).im < (conj n * m).im
  lt_upper : (conj n * m).im < (conj n * B ⟨1 / 2, 1⟩).im

theorem IsLined.eq_iff {n : ℂ} (h : IsLined B n m) (z : ℂ) :
    z.re = 1 / 2 ↔ (conj n * B z).re = (conj n * m).re := by
  rw [le_antisymm_iff, le_antisymm_iff, h.le_iff, h.ge_iff]

/-- On the vertical line through the centre the homeomorphism goes upwards. -/
theorem IsLined.im_le {n : ℂ} (h : IsLined B n m) (hr : IsConical B m) {x y : ℝ} (hxy : x ≤ y) :
    (conj n * B ⟨1 / 2, x⟩).im ≤ (conj n * B ⟨1 / 2, y⟩).im := by
  have key : ∀ y : ℝ, (conj n * B ⟨1 / 2, y⟩).im = (conj n * m).im +
      max (2 * y - 1) 0 * ((conj n * B ⟨1 / 2, 1⟩).im - (conj n * m).im) +
      max (1 - 2 * y) 0 * ((conj n * B ⟨1 / 2, 0⟩).im - (conj n * m).im) := fun y => by
    have main : ∀ r : ℝ, 0 ≤ r → ∀ w, (conj n * B (squareCentre + r • (w - squareCentre))).im =
        (conj n * m).im + r * ((conj n * B w).im - (conj n * m).im) := fun r hr0 w => by
      rw [hr r hr0, mul_add, mul_smul_comm, mul_sub, Complex.add_im, Complex.smul_im,
        Complex.sub_im, smul_eq_mul]
    rcases le_total (1 / 2) y with hy | hy
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_mul, add_zero,
        ← main _ (by linarith)]
      congr 3
      apply Complex.ext <;> simp
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_mul, add_zero,
        ← main _ (by linarith)]
      congr 3
      apply Complex.ext <;> simp
      ring
  have h1 := h.lower_lt
  have h2 := h.lt_upper
  have h3 : max (2 * x - 1) 0 ≤ max (2 * y - 1) 0 := max_le_max (by linarith) le_rfl
  have h4 : max (1 - 2 * y) 0 ≤ max (1 - 2 * x) 0 := max_le_max (by linarith) le_rfl
  rw [key x, key y]
  nlinarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- **The legs at a cut in the coordinates of an inscribed polygon**, where the cut is the vertical
line through the centre. -/
theorem IsCutLegs.comp (hQ : IsPiece Q) {n x y : ℂ} {b : ℝ} (H : IsMarkedLine Q n b m x y)
    {V X W : List (Leg C)} (hc : IsCutLegs Q n b V X W)
    (hfr : ∀ a ∈ V ++ W, a.point ∈ frontier Q) (hnd : ((V ++ W).map Leg.point).Nodup)
    (hB : IsPositivePL B) (hr : IsConical B m) (hl : IsLined B n m)
    (hconv : Convex ℝ (B '' unitSquare)) (hBQ : B '' unitSquare ⊆ Q) (hx : x ∈ B '' unitSquare)
    (hy : y ∈ B '' unitSquare) (hVW : ∀ a ∈ V ++ W, a.point ∈ B '' unitSquare) :
    IsCutLegs unitSquare 1 (1 / 2) (V.map (moveLeg B.symm)) (X.map (moveLeg B.symm))
      (W.map (moveLeg B.symm)) := by
  have hP : IsPiece (B '' unitSquare) :=
    ⟨B.isClosedMap _ isPiece_unitSquare.isClosed, hconv, hBQ.trans hQ.subset⟩
  have hmi : m ∈ interior (B '' unitSquare) := by
    rw [← B.image_interior, ← hr.map_centre]
    exact mem_image_of_mem B squareCentre_mem_interior
  have hfrP : ∀ z ∈ frontier Q, z ∈ B '' unitSquare → z ∈ frontier (B '' unitSquare) :=
    fun z hz hzB => ⟨subset_closure hzB, fun hi => hz.2 (interior_mono hBQ hi)⟩
  have HP : IsMarkedLine (B '' unitSquare) n b m x y :=
    { H with
      mem_interior := hmi
      upper_mem := hfrP x H.upper_mem hx
      lower_mem := hfrP y H.lower_mem hy }
  have hfrB : ∀ z ∈ frontier unitSquare, B z ∈ frontier (B '' unitSquare) := fun z hz => by
    rw [← B.image_frontier]; exact mem_image_of_mem B hz
  have hends : ∀ z ∈ frontier unitSquare, z.re = 1 / 2 → B z = x ∨ B z = y := fun z hz hzr =>
    HP.eq_or_eq hP (hfrB z hz) (((hl.eq_iff z).1 hzr).trans H.mem_line)
  have hbot : (⟨1 / 2, 0⟩ : ℂ) ∈ frontier unitSquare :=
    mem_frontier_of_notMem (by constructor <;> norm_num) (by rintro ⟨-, h, -⟩; norm_num at h)
  have htop : (⟨1 / 2, 1⟩ : ℂ) ∈ frontier unitSquare :=
    mem_frontier_of_notMem (by constructor <;> norm_num) (by rintro ⟨-, -, h⟩; norm_num at h)
  have hBy : B ⟨1 / 2, 0⟩ = y := (hends _ hbot rfl).resolve_left fun e => by
    have := hl.lower_lt
    rw [e] at this
    exact this.not_gt H.lt_upper
  have hBx : B ⟨1 / 2, 1⟩ = x := (hends _ htop rfl).resolve_right fun e => by
    have := hl.lt_upper
    rw [e] at this
    exact this.not_gt H.lower_lt
  refine IsCutLegs.of_isCcwList isPiece_unitSquare one_ne_zero squareCentre_mem_interior htop hbot
    (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_
  · refine List.forall_mem_map.2 fun c hcX => ?_
    obtain ⟨hi, hcb⟩ := hc.interior_line c hcX
    have hre := (hl.eq_iff (B.symm c.point)).2 (by rw [B.apply_symm_apply, hcb, H.mem_line])
    refine ⟨by_contra fun hn => ?_, by simpa using hre⟩
    obtain ⟨w, hw, e⟩ := hconv.segment_subset hy hx (H.mem_segment hQ (interior_subset hi) hcb)
    change B.symm c.point ∉ _ at hn
    rw [← e, B.symm_apply_apply] at hn hre
    rcases hends w ⟨subset_closure hw, hn⟩ hre with h | h <;> rw [← e, h] at hi
    exacts [H.upper_mem.2 hi, H.lower_mem.2 hi]
  · rw [← List.map_append]
    refine List.forall_mem_map.2 fun c hcV => ⟨symm_mem_frontier hBQ (hfr c hcV) (hVW c hcV),
      fun e => hc.off_line c hcV ?_⟩
    have := (hl.eq_iff (B.symm c.point)).1 (by simpa using e)
    rwa [B.apply_symm_apply, H.mem_line] at this
  · refine List.pairwise_map.2 (hc.ascending.imp_of_mem fun {c d} hcX hdX hlt => ?_)
    by_contra! hle
    have hmk : ∀ c ∈ X, B ⟨1 / 2, (B.symm c.point).im⟩ = c.point := fun c hcX => by
      have := (hl.eq_iff (B.symm c.point)).2
        (by rw [B.apply_symm_apply, (hc.interior_line c hcX).2, H.mem_line])
      rw [← this, Complex.eta, B.apply_symm_apply]
    have := hl.im_le hr (x := (B.symm d.point).im) (y := (B.symm c.point).im) (by simpa using hle)
    rw [hmk c hcX, hmk d hdX] at this
    exact this.not_gt hlt
  · have e : (⟨1 / 2, 1⟩ : ℂ) :: ((V.map (moveLeg B.symm)).map Leg.point ++
        ⟨1 / 2, 0⟩ :: (W.map (moveLeg B.symm)).map Leg.point) =
        (x :: (V.map Leg.point ++ y :: W.map Leg.point)).map B.symm := by
      simp only [List.map_cons, List.map_append, List.map_map, ← hBx, ← hBy, B.symm_apply_apply]
      rfl
    rw [e]
    exact List.triplewise_map.2 ((hc.isCcwList hQ hfr hnd H H.mem_interior).imp fun h =>
      hr.ccw_symm hB h)

end Conical

/-- **A vertex with straight legs** has its colour as value in the inscribed polygons with the ends
of the legs among their corners. -/
theorem hasDiscValues_vertex {G : GraphData C S} {g : ℂ → S} {Q : Set ℂ} (hQ : IsPiece Q)
    {L : List (Leg C)} {v : Fin G.numVertices} {m : ℂ} (he : G.ends v = L.map Leg.colour)
    (hs : G.IsStar g Q v m (L.map Leg.point)) :
    HasDiscValues G g Q L (G.vertexColour v ≫ castLine he) := by
  obtain ⟨R, hR, hRfin, h⟩ := exists_inscribed hQ hs.1 one_ne_zero
  refine ⟨R ∪ {z | z ∈ L.map Leg.point}, union_subset hR hs.2.1,
    hRfin.union (List.finite_toSet _), fun F hF hFfin hRF => ?_⟩
  obtain ⟨B, hB, hBF, hr, -⟩ := h F hF hFfin (subset_union_left.trans hRF)
  have hmF : m ∈ convexHull ℝ F := by
    rw [← hBF, ← IsConical.map_centre hr]
    exact mem_image_of_mem B (interior_subset squareCentre_mem_interior)
  refine ⟨?_, B, hB, hBF, ?_⟩
  · obtain ⟨-, -, -, hv, -, hone, hedge⟩ := hs
    rintro x ⟨⟨w, rfl⟩ | hx, hxQ⟩
    · rw [hone w hxQ, hv]
      exact mem_image_of_mem g hmF
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, hez⟩ := hedge e t ht hxQ
      exact image_mono ((convex_convexHull ℝ F).segment_subset hmF
        (subset_convexHull ℝ F (hRF (.inr hz)))) hez
  have hst := isStar_comp (B := B) hs hr
    (hBF.subset.trans (convexHull_min (hF.trans hQ.frontier_subset) hQ.convex))
    fun z hz => hBF.symm ▸ subset_convexHull ℝ F (hRF (.inr hz))
  rw [show (L.map Leg.point).map B.symm = (L.map (moveLeg B.symm)).map Leg.point by simp] at hst
  exact hasValue_of_eq rfl (HasValue.vertex v squareCentre
    (he.trans (map_colour_moveLeg B.symm L).symm) hst) (by simp [castLine])

/-- **A strand** has the coevaluation as value in the inscribed polygons with its ends among their
corners. -/
theorem hasDiscValues_strand {G : GraphData C S} {g : ℂ → S} {Q : Set ℂ} (hQ : IsPiece Q)
    {e : Fin G.numEdges} {p m q : ℂ} {φ χ : ℝ → ℝ} (hm : m ∈ interior Q) (hp : p ∈ frontier Q)
    (hq : q ∈ frontier Q) (hj : φ 1 = χ 0) (hφ : StrictMonoOn φ (Icc 0 1))
    (hφc : ContinuousOn φ (Icc 0 1)) (hφI : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hχ : StrictMonoOn χ (Icc 0 1)) (hχc : ContinuousOn χ (Icc 0 1))
    (hχI : MapsTo χ (Icc 0 1) (Icc 0 1))
    (hon : ∀ t ∈ Icc (0 : ℝ) 1, G.edge e (φ t) = g ((1 - t : ℝ) * p + (t : ℝ) * m) ∧
      G.edge e (χ t) = g ((1 - t : ℝ) * m + (t : ℝ) * q))
    (hsub : G.support ∩ g '' Q ⊆ g '' (segment ℝ p m ∪ segment ℝ m q))
    (hdis : Disjoint (range G.vertex) (g '' Q)) :
    HasDiscValues G g Q [⟨q, (G.colour e, true)⟩, ⟨p, (G.colour e, false)⟩]
      (turnOn (G.colour e, true)) := by
  obtain ⟨R, hR, hRfin, h⟩ := exists_inscribed hQ hm one_ne_zero
  refine ⟨R ∪ {p, q}, union_subset hR (by simp [insert_subset_iff, hp, hq]),
    hRfin.union (Set.toFinite _), fun F hF hFfin hRF => ?_⟩
  obtain ⟨B, hB, hBF, hr, -⟩ := h F hF hFfin (subset_union_left.trans hRF)
  have hr : IsConical B m := hr
  have hBQ := hBF.subset.trans (convexHull_min (hF.trans hQ.frontier_subset) hQ.convex)
  have hgQ : (g ∘ B) '' unitSquare ⊆ g '' Q := by rw [image_comp]; exact image_mono hBQ
  have hpB : p ∈ B '' unitSquare := hBF.symm ▸ subset_convexHull ℝ F (hRF (by simp))
  have hqB : q ∈ B '' unitSquare := hBF.symm ▸ subset_convexHull ℝ F (hRF (by simp))
  have hmB : m ∈ B '' unitSquare := by
    rw [← hr.map_centre]
    exact mem_image_of_mem B (interior_subset squareCentre_mem_interior)
  have hconv : Convex ℝ (B '' unitSquare) := hBF ▸ convex_convexHull ℝ F
  refine ⟨hBF ▸ hsub.trans (image_mono (union_subset (hconv.segment_subset hpB hmB)
    (hconv.segment_subset hmB hqB))), B, hB, hBF, hasValue_of_eq rfl (HasValue.strand e (B.symm p)
    squareCentre (B.symm q) φ χ squareCentre_mem_interior (symm_mem_frontier hBQ hp hpB)
    (symm_mem_frontier hBQ hq hqB) hj hφ hφc hφI hχ hχc hχI (fun t ht => ?_) ?_
    (hdis.mono_right hgQ)) (by simp [castLine])⟩
  · have := hr.combination (sub_nonneg.2 ht.2) p
    rw [sub_sub_cancel, add_comm, add_comm _ (_ * p)] at this
    exact ⟨(hon t ht).1.trans (congrArg g this.symm),
      (hon t ht).2.trans (congrArg g (hr.combination ht.1 q).symm)⟩
  · rw [image_comp g B (_ ∪ _), image_union, segment_symm ℝ (B.symm p), hr.image_segment,
      hr.image_segment, segment_symm ℝ m p]
    exact (inter_subset_inter_right _ hgQ).trans hsub

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {g : ℂ → S} {P : Set ℂ} {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}

omit [PivotalCategoryB C] [T2Space S] in
/-- The coordinates of a polygon in the square give a disc. -/
theorem IsPositivePL.isEmbeddedDisc {B : ℂ ≃ₜ ℂ} (hB : IsPositivePL B) (hd : IsEmbeddedDisc σ U g)
    (hsub : B '' unitSquare ⊆ unitSquare) : IsEmbeddedDisc σ U (g ∘ B) := by
  refine isEmbeddedDisc_comp hd B.continuous B.injective (mapsTo_iff_image_subset.2 hsub)
    (mapsTo_iff_image_subset.2 ?_) hB.selection
  rw [← interior_unitSquare, B.image_interior]
  exact interior_mono hsub

/-- The value in a polygon does not depend on the coordinates. -/
theorem IsDiscValue.hasValue (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U g) (hv : IsDiscValue G.toGraphData g P L y) (hP : P ⊆ unitSquare)
    {B : ℂ ≃ₜ ℂ} (hB : IsPositivePL B) (hBP : B '' unitSquare = P) :
    HasValue G.toGraphData (g ∘ B) unitSquare (L.map (moveLeg B.symm))
      (y ≫ castLine (map_colour_moveLeg B.symm L).symm) := by
  obtain ⟨B₀, hB₀, hB₀P, hv⟩ := hv
  have hκ : IsSquareChange (B₀.trans B.symm) := by
    have himage : B₀.trans B.symm '' unitSquare = unitSquare := by
      change (fun z => B.symm (B₀ z)) '' _ = _
      rw [← image_image, hB₀P, ← hBP, image_image]
      simp
    refine ⟨(B₀.trans B.symm).continuous, (B₀.trans B.symm).injective,
      (hB₀.trans hB.symm).selection, himage, ?_⟩
    rw [← interior_unitSquare, Homeomorph.image_interior, himage]
  have e : (g ∘ B) ∘ B₀.trans B.symm = g ∘ B₀ := by funext z; simp
  refine hasValue_of_eq (by simp [Function.comp_def]) (hasValue_comp_reparam hC G
    (hB.isEmbeddedDisc hd (hBP.subset.trans hP)) hκ (e ▸ hv)) ?_
  simp [castLine]

/-- The value on one side of a cut, in the coordinates of the whole polygon. -/
theorem IsDiscValue.hasValue_half (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U g) (hv : IsDiscValue G.toGraphData g P L y) (hP : P ⊆ unitSquare)
    {B : ℂ ≃ₜ ℂ} (hB : IsPositivePL B) {A : ℂ →ᵃ[ℝ] ℂ} (hA : 0 < LinearMap.det A.linear)
    (hBP : B '' (A '' unitSquare) = P) :
    HasValue G.toGraphData (g ∘ B) (A '' unitSquare) (L.map (moveLeg B.symm))
      (y ≫ castLine (map_colour_moveLeg B.symm L).symm) := by
  obtain ⟨A, rfl, hA⟩ := exists_affineEquiv A hA
  have h := hv.hasValue hC G hd hP ((IsPositivePL.of_affine A hA).trans hB) (by
    rw [← hBP, ← image_comp]; rfl)
  refine hasValue_of_eq ?_ (hasValue_image_affine (h := g ∘ B) A hA h) (by simp [castLine])
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  have : A (A.symm (B.symm x.point)) = B.symm x.point := A.apply_symm_apply _
  exact congrArg (Leg.mk · x.colour) this

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The composite of values depends on the colours of the legs alone. -/
theorem glue_heq_of_colour {V X W V' X' W' : List (Leg C)}
    (hV : V.map Leg.colour = V'.map Leg.colour) (hX : X.map Leg.colour = X'.map Leg.colour)
    (hW : W.map Leg.colour = W'.map Leg.colour) {a : legCalculus.Val (V ++ X)}
    {a' : legCalculus.Val (V' ++ X')} (ha : HEq a a') {b : legCalculus.Val (revFlip flipLeg X ++ W)}
    {b' : legCalculus.Val (revFlip flipLeg X' ++ W')} (hb : HEq b b') :
    HEq (legCalculus.glue V X W a b) (legCalculus.glue V' X' W' a' b') := by
  refine (GlueOps.cast_heq _ _ _).trans ((GlueOps.glue_heq _ hV hX hW ?_ ?_).trans
    (GlueOps.cast_heq _ _ _).symm)
  · refine HEq.trans ?_ (GlueOps.cast_heq lineCalculus.toGlueOps _ _).symm
    exact (GlueOps.cast_heq lineCalculus.toGlueOps _ _).trans ha
  · refine HEq.trans ?_ (GlueOps.cast_heq lineCalculus.toGlueOps _ _).symm
    exact (GlueOps.cast_heq lineCalculus.toGlueOps _ _).trans hb

/-- **A cut**: if the two sides have their values in inscribed polygons, so has the piece. -/
theorem hasDiscValues_cut (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U g) {Q : Set ℂ} (hQ : IsPiece Q) {n : ℂ} {b : ℝ}
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b) {V X W : List (Leg C)}
    (hc : IsCutLegs Q n b V X W) {a₁ : legCalculus.Val (V ++ X)}
    {a₂ : legCalculus.Val (revFlip flipLeg X ++ W)}
    (h₁ : HasValue G.toGraphData g (Q ∩ lowerSide n b) (V ++ X) a₁)
    (h₂ : HasValue G.toGraphData g (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂)
    (hd₁ : HasDiscValues G.toGraphData g (Q ∩ lowerSide n b) (V ++ X) a₁)
    (hd₂ : HasDiscValues G.toGraphData g (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂) :
    HasDiscValues G.toGraphData g Q (V ++ W) (legCalculus.glue V X W a₁ a₂) := by
  obtain ⟨m, x, y, H⟩ := exists_markedLine hQ hc.ne_zero hl
  have HL := hasLegs_of_hasValue G hd (hc.hasValue_glue h₁ h₂) hQ
  obtain ⟨R₀, hR₀, hR₀f, hins⟩ := exists_inscribed hQ H.mem_interior H.ne_zero
  obtain ⟨R₁, hR₁, hR₁f, hd₁⟩ := hd₁
  obtain ⟨R₂, hR₂, hR₂f, hd₂⟩ := hd₂
  refine ⟨R₀ ∪ {x, y} ∪ (R₁ ∩ frontier Q) ∪ (R₂ ∩ frontier Q) ∪ {z | z ∈ (V ++ W).map Leg.point},
    ?_, ?_, fun F hF hFf hRF => ?_⟩
  · exact union_subset (union_subset (union_subset (union_subset hR₀
      (by simp [insert_subset_iff, H.upper_mem, H.lower_mem])) inter_subset_right)
      inter_subset_right) (List.forall_mem_map.2 HL.mem_frontier)
  · exact (((hR₀f.union (Set.toFinite _)).union (hR₁f.inter_of_left _)).union
      (hR₂f.inter_of_left _)).union (List.finite_toSet _)
  simp only [union_subset_iff, insert_subset_iff, singleton_subset_iff] at hRF
  obtain ⟨⟨⟨⟨hR₀F, hx, hy⟩, hR₁F⟩, hR₂F⟩, hVW⟩ := hRF
  obtain ⟨B, hB, hBF, hr, hle, hlow, hup⟩ := hins F hF hFf hR₀F
  have hr : IsConical B m := hr
  have hlined : IsLined B n m := ⟨fun z => (hle z).1, fun z => (hle z).2, hlow, hup⟩
  have hFB : F ⊆ B '' unitSquare := hBF ▸ subset_convexHull ℝ F
  have hBQ := hBF.subset.trans (convexHull_min (hF.trans hQ.frontier_subset) hQ.convex)
  have hc' := hc.comp hQ H HL.mem_frontier HL.nodup hB hr hlined (hBF ▸ convex_convexHull ℝ F) hBQ
    (hFB hx) (hFB hy) fun a ha => hFB (hVW (List.mem_map_of_mem ha))
  have hFl : F ∩ lowerSide n b ∪ R₁ ⊆ frontier (Q ∩ lowerSide n b) :=
    union_subset (fun z hz => mem_frontier_inter (hF hz.1) hQ.isClosed hz.2) hR₁
  have hFu : F ∩ upperSide n b ∪ R₂ ⊆ frontier (Q ∩ upperSide n b) :=
    union_subset (fun z hz => mem_frontier_inter (hF hz.1) hQ.isClosed hz.2) hR₂
  obtain ⟨hs₁, hd₁⟩ := hd₁ _ hFl ((hFf.inter_of_left _).union hR₁f) subset_union_right
  obtain ⟨hs₂, hd₂⟩ := hd₂ _ hFu ((hFf.inter_of_left _).union hR₂f) subset_union_right
  refine ⟨?_, B, hB, hBF, ?_⟩
  · rintro z ⟨hz, w, hw, rfl⟩
    rcases le_total (conj n * w).re b with h | h
    · have := hs₁ ⟨hz, mem_image_of_mem g ⟨hw, h⟩⟩
      rw [convexHull_inter_lowerSide hQ H hF hx hy hR₁ hR₁F] at this
      exact image_mono inter_subset_left this
    · have := hs₂ ⟨hz, mem_image_of_mem g ⟨hw, h⟩⟩
      rw [convexHull_inter_upperSide hQ H hF hx hy hR₂ hR₂F] at this
      exact image_mono inter_subset_left this
  have hlower : B '' (stretchRe (1 / 2) 0 '' unitSquare) =
      convexHull ℝ (F ∩ lowerSide n b ∪ R₁) := by
    rw [(image_stretchRe one_half_pos one_half_lt_one).1,
      convexHull_inter_lowerSide hQ H hF hx hy hR₁ hR₁F, ← hBF]
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
      exact ⟨mem_image_of_mem B hz, H.mem_line ▸ (hlined.le_iff z).1 (by simpa using hzb)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hzb⟩
      exact ⟨z, ⟨hz, by simpa using (hlined.le_iff z).2 (H.mem_line.symm ▸ hzb)⟩, rfl⟩
  have hupper : B '' (stretchRe (1 - 1 / 2) (1 / 2) '' unitSquare) =
      convexHull ℝ (F ∩ upperSide n b ∪ R₂) := by
    rw [(image_stretchRe one_half_pos one_half_lt_one).2,
      convexHull_inter_upperSide hQ H hF hx hy hR₂ hR₂F, ← hBF]
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
      exact ⟨mem_image_of_mem B hz, H.mem_line ▸ (hlined.ge_iff z).1 (by simpa using hzb)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hzb⟩
      exact ⟨z, ⟨hz, by simpa using (hlined.ge_iff z).2 (H.mem_line.symm ▸ hzb)⟩, rfl⟩
  have hv₁ := hd₁.hasValue_half hC G hd
    (by rw [convexHull_inter_lowerSide hQ H hF hx hy hR₁ hR₁F, ← hBF]
        exact inter_subset_left.trans (hBQ.trans hQ.subset)) hB
    (by rw [det_stretchRe]; norm_num) hlower
  have hv₂ := hd₂.hasValue_half hC G hd
    (by rw [convexHull_inter_upperSide hQ H hF hx hy hR₂ hR₂F, ← hBF]
        exact inter_subset_left.trans (hBQ.trans hQ.subset)) hB
    (by rw [det_stretchRe]; norm_num) hupper
  rw [(image_stretchRe one_half_pos one_half_lt_one).1] at hv₁
  rw [(image_stretchRe one_half_pos one_half_lt_one).2] at hv₂
  have w₁ := hasValue_of_eq List.map_append hv₁ rfl
  have w₂ := hasValue_of_eq (L' := revFlip flipLeg (X.map (moveLeg B.symm)) ++
    W.map (moveLeg B.symm)) (by simp [revFlip, Function.comp_def]) hv₂ rfl
  refine hasValue_of_eq List.map_append.symm (hc'.hasValue_glue w₁ w₂) (eq_of_heq ?_)
  refine ((comp_eqToHom_heq _ _).trans ?_).trans (comp_eqToHom_heq _ _).symm
  exact glue_heq_of_colour (map_colour_moveLeg _ V).symm (map_colour_moveLeg _ X).symm
    (map_colour_moveLeg _ W).symm ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).symm

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A value turned is a value in the same coordinates. -/
theorem IsDiscValue.turned {G : GraphData C S} {x z : Σ L : List (Leg C), legCalculus.Val L}
    (h : Turned x z) (hx : IsDiscValue G g P x.1 x.2) : IsDiscValue G g P z.1 z.2 := by
  obtain ⟨U, V, a, rfl, rfl⟩ := h
  obtain ⟨B, hB, hBP, hv⟩ := hx
  refine ⟨B, hB, hBP, hasValue_of_eq List.map_append.symm (hasValue_rot (U.map (moveLeg B.symm))
    (V.map (moveLeg B.symm)) (hasValue_of_eq List.map_append hv rfl)) (eq_of_heq ?_)⟩
  refine ((comp_eqToHom_heq _ _).trans ?_).trans (comp_eqToHom_heq _ _).symm
  refine (GlueOps.cast_heq _ _ _).trans ((GlueOps.rot_heq _ (map_colour_moveLeg _ U).symm
    (map_colour_moveLeg _ V).symm ?_).trans (GlueOps.cast_heq _ _ _).symm)
  refine HEq.trans ?_ (GlueOps.cast_heq lineCalculus.toGlueOps _ _).symm
  refine (GlueOps.cast_heq lineCalculus.toGlueOps _ _).trans ?_
  exact ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-- **Values on convex pieces are values of discs**: a value in a piece with interior is the value
in all inscribed polygons with certain corners. -/
theorem hasDiscValues_of_hasValue (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U g) {Q : Set ℂ} {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData g Q L y) (hQ : IsPiece Q) (hi : (interior Q).Nonempty) :
    HasDiscValues G.toGraphData g Q L y := by
  induction hv with
  | @empty Q hdis =>
    obtain ⟨c, hc⟩ := hi
    obtain ⟨R, hR, hRf, h⟩ := exists_inscribed hQ hc one_ne_zero
    refine ⟨R, hR, hRf, fun F hF hFf hRF => ?_⟩
    obtain ⟨B, hB, hBF, -⟩ := h F hF hFf hRF
    refine ⟨fun x hx => (disjoint_left.1 hdis hx.1 hx.2).elim, B, hB, hBF,
      hasValue_of_eq rfl (HasValue.empty (hdis.mono_right ?_)) (by simp [castLine])⟩
    rw [image_comp, hBF]
    exact image_mono (convexHull_min (hF.trans hQ.frontier_subset) hQ.convex)
  | vertex v m he hs => exact hasDiscValues_vertex hQ he hs
  | strand e p m q φ χ hm hp hq hj hφ hφc hφI hχ hχc hχI hon hsub hdis =>
    exact hasDiscValues_strand hQ hm hp hq hj hφ hφc hφI hχ hχc hχI hon hsub hdis
  | @rotate Q a L c hv ih =>
    obtain ⟨R, hR, hRf, h⟩ := ih hQ hi
    refine ⟨R, hR, hRf, fun F hF hFf hRF => (h F hF hFf hRF).imp id fun h =>
      h.turned (x := ⟨a :: L, c⟩) (z := ⟨L ++ [a], _⟩) ⟨[a], L, c, rfl, ?_⟩⟩
    rw [legCalculus_rot_singleton]
  | @cut Q n b V X W L₁ L₂ c₁ c₂ e₁ e₂ hn hX hVW hord hex hv₁ hv₂ ih₁ ih₂ =>
    subst e₁ e₂
    have hc : IsCutLegs Q n b V X W := ⟨hn, hX, hVW, hord, hex⟩
    have hval : legCalculus.glue V X W c₁ c₂ = glueLines (V.map Leg.colour) (X.map Leg.colour)
        (W.map Leg.colour) (c₁ ≫ castLine (by simp))
          (c₂ ≫ castLine (by simp [Function.comp_def])) ≫ castLine (by simp) := by
      show lineCalculus.cast _ (glueLines (V.map Leg.colour) (X.map Leg.colour)
        (W.map Leg.colour) (lineCalculus.cast _ c₁) (lineCalculus.cast _ c₂)) = _
      simp only [lineCalculus_cast]
      erw [lineCalculus_cast]
    rw [← hval]
    by_cases hl : ∃ p ∈ interior Q, (conj n * p).re = b
    · obtain ⟨p, hp, hpb⟩ := id hl
      exact hasDiscValues_cut hC G hd hQ hl hc hv₁ hv₂
        (ih₁ (hQ.inter_lowerSide n b) (nonempty_interior_inter_lowerSide hn hp hpb))
        (ih₂ (hQ.inter_upperSide n b) (nonempty_interior_inter_upperSide hn hp hpb))
    -- the line misses the interior
    obtain rfl : X = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => hl ⟨_, hX x hx⟩
    have hcont : ContinuousOn (fun z : ℂ => (conj n * z).re) (interior Q) :=
      Continuous.continuousOn (by fun_prop)
    have side : (∀ z ∈ interior Q, (conj n * z).re < b) ∨
        ∀ z ∈ interior Q, b < (conj n * z).re := by
      by_contra! hcon
      obtain ⟨⟨x, hx, hxb⟩, y, hy, hyb⟩ := hcon
      exact hl (hQ.convex.interior.isPreconnected.intermediate_value hy hx hcont ⟨hyb, hxb⟩)
    rcases side with hlt | hgt
    · have hsame : Q ∩ lowerSide n b = Q :=
        inter_eq_left.2 (subset_lowerSide_of_interior hQ hi hlt)
      obtain ⟨rfl, hc₂⟩ := Sigma.mk.inj_iff.1 (eq_of_interior_eq_empty (eq_empty_of_forall_notMem
        fun z hz => by
          rw [interior_inter] at hz
          exact (hlt z hz.1).not_ge
            (show b ≤ (conj n * z).re from interior_subset (s := upperSide n b) hz.2))
        hv₂)
      obtain rfl := eq_of_heq hc₂
      have := ih₁ (hQ.inter_lowerSide n b) (by rwa [hsame])
      change HasDiscValues G.toGraphData g (Q ∩ lowerSide n b) (V ++ []) c₁ at this
      rw [hsame] at this
      rwa [glue_nil_unit c₁]
    · have hsame : Q ∩ upperSide n b = Q := by
        rw [← lowerSide_neg]
        exact inter_eq_left.2 (subset_lowerSide_of_interior hQ hi fun z hz => by
          rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg (hgt z hz))
      obtain ⟨hV, hc₁⟩ := Sigma.mk.inj_iff.1 (eq_of_interior_eq_empty (eq_empty_of_forall_notMem
        fun z hz => by
          rw [interior_inter] at hz
          exact (hgt z hz.1).not_ge
            (show (conj n * z).re ≤ b from interior_subset (s := lowerSide n b) hz.2))
        hv₁)
      rw [List.append_nil] at hV
      subst hV
      obtain rfl := eq_of_heq hc₁
      have := ih₂ (hQ.inter_upperSide n b) (by rwa [hsame])
      change HasDiscValues G.toGraphData g (Q ∩ upperSide n b) W c₂ at this
      rw [hsame] at this
      obtain ⟨R, hR, hRf, h⟩ := this
      exact ⟨R, hR, hRf, fun F hF hFf hRF => (h F hF hFf hRF).imp id fun h =>
        h.turned (turned_glue_unit c₂)⟩

end BordismPresentation.StringNets
