import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeSystem
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareFirstSquare
import Canon.Lemmas.Manifold3.AttachingCirclesEndSlide

/-!
# Other crosscuts of the same squares

Whether the changes of a system by crosscuts of its kept squares are Heegaard diagrams does not
depend on the crosscuts: one crosscut is exchanged for another inside the closed square, the
ends sliding along the two alpha sides, and no other circle of the changed system comes near
the square.

## Main results

* `FloerAnalysis.BDC.CutSquares.isDiagram_of_cuts`.
-/

noncomputable section

open Set Filter Function Topology Metric Manifold3
open scoped Manifold ContDiff

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Nice
open Jordan (IsArc)

/-! ### A periodic path -/

section Periodic

variable {Z : Type*} [TopologicalSpace Z] {φ : ℝ → Z}
  (hper : ∀ u u', φ u = φ u' ↔ ∃ n : ℤ, u' = u + n)

include hper

omit [TopologicalSpace Z] in
/-- Times less than a period apart give the same point only if they are equal. -/
private theorem eq_of_eq_of_lt {u u' : ℝ} (h : φ u = φ u') (h₁ : u' - u < 1) (h₂ : u - u' < 1) :
    u = u' := by
  obtain ⟨n, rfl⟩ := (hper u u').1 h
  have h₃ : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
  have h₄ : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at h₃ h₄
  obtain rfl : n = 0 := by omega
  simp

omit [TopologicalSpace Z] in
/-- A time near an interval gives a point of its image only if it is in the interval. -/
private theorem mem_image_Icc_iff {lo hi u : ℝ} (h₁ : hi - 1 < u) (h₂ : u < lo + 1) :
    φ u ∈ φ '' Icc lo hi ↔ u ∈ Icc lo hi := by
  refine ⟨fun ⟨u', hu', h⟩ => ?_, mem_image_of_mem φ⟩
  rwa [← eq_of_eq_of_lt hper h (by linarith [hu'.1]) (by linarith [hu'.2])]

omit [TopologicalSpace Z] in
/-- A period back gives the same point. -/
private theorem apply_sub_one (u : ℝ) : φ (u - 1) = φ u :=
  (hper _ _).2 ⟨1, by push_cast; ring⟩

variable [T2Space Z] (hφ : Continuous φ)

include hφ

/-- Two points cut the circle into the images of two intervals. -/
private theorem connectedComponentIn_diff {p q u₀ : ℝ} (hp : p < u₀) (hq : u₀ < q)
    (hpq : q < p + 1) :
    connectedComponentIn (range φ \ {φ p, φ q}) (φ u₀) = φ '' Ioo p q := by
  have hends : ∀ u ∈ Ioo p q, φ u ∈ range φ \ {φ p, φ q} := fun u hu => ⟨mem_range_self u, by
    rintro (h | h)
    · exact hu.1.ne' (eq_of_eq_of_lt hper h (by linarith [hu.1]) (by linarith [hu.2]))
    · exact hu.2.ne (eq_of_eq_of_lt hper h (by linarith [hu.1]) (by linarith [hu.2]))⟩
  refine Subset.antisymm ?_
    ((isPreconnected_Ioo.image φ hφ.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem φ (mem_Ioo.2 ⟨hp, hq⟩)) (image_subset_iff.2 hends))
  set C := connectedComponentIn (range φ \ {φ p, φ q}) (φ u₀)
  have hC : C ⊆ range φ \ {φ p, φ q} := connectedComponentIn_subset _ _
  have hcov : C ⊆ φ '' Icc p q ∪ φ '' Icc q (p + 1) := fun z hz => by
    obtain ⟨u, rfl⟩ := (hC hz).1
    have e : φ u = φ (p + Int.fract (u - p)) := by
      refine (hper _ _).2 ⟨-⌊u - p⌋, ?_⟩
      push_cast
      linarith [Int.fract_add_floor (u - p)]
    rw [e]
    rcases le_total (p + Int.fract (u - p)) q with h | h
    · exact Or.inl (mem_image_of_mem φ ⟨by linarith [Int.fract_nonneg (u - p)], h⟩)
    · exact Or.inr (mem_image_of_mem φ ⟨h, by linarith [Int.fract_lt_one (u - p)]⟩)
  have hmeet : C ∩ (φ '' Icc p q ∩ φ '' Icc q (p + 1)) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, ⟨u, hu, e⟩, u', hu', e'⟩ => (hC hz).2 ?_
    by_cases h : u' - u < 1
    · obtain rfl := eq_of_eq_of_lt hper (e.trans e'.symm) h (by linarith [hu.2, hu'.1])
      exact Or.inr (by rw [← e, le_antisymm hu.2 hu'.1]; rfl)
    · exact Or.inl (by rw [← e, le_antisymm (show u ≤ p by linarith [hu'.2]) hu.1])
  have hu₀ : φ u₀ ∈ φ '' Icc p q := mem_image_of_mem φ ⟨hp.le, hq.le⟩
  have hu₀C : φ u₀ ∈ C := mem_connectedComponentIn (hends u₀ ⟨hp, hq⟩)
  intro z hz
  have hzA : z ∈ φ '' Icc p q :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (isCompact_Icc.image hφ).isClosed (isCompact_Icc.image hφ).isClosed hcov hmeet).resolve_right
        (fun h => eq_empty_iff_forall_notMem.1 hmeet (φ u₀) ⟨hu₀C, hu₀, h hu₀C⟩) hz
  obtain ⟨u, hu, rfl⟩ := hzA
  refine mem_image_of_mem φ ⟨lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩
  · exact (hC hz).2 (Or.inl (by rw [← h]))
  · exact (hC hz).2 (Or.inr (by rw [h]; rfl))

end Periodic

/-- The first time of the interval that stays, when the ends of a crosscut are at the times `P`. -/
private def keptLo (b : Bool) (P : Bool → ℝ) : ℝ :=
  bif b then P false else P true - 1

/-- The last time of the interval that stays. -/
private def keptHi (b : Bool) (P : Bool → ℝ) : ℝ :=
  bif b then P true else P false

/-- An increasing map of the line onto an open interval, zero going to the middle. -/
private theorem exists_param {L R : ℝ} (h : L < R) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ IsOpenEmbedding g ∧ range g = Ioo L R ∧ g 0 = (L + R) / 2 := by
  let g : ℝ → ℝ := fun x => (L + R) / 2 + (R - L) / 2 * (orderIsoIooNegOneOne ℝ x : ℝ)
  have hm : StrictMono g := fun x y hxy => by
    have : (orderIsoIooNegOneOne ℝ x : ℝ) < orderIsoIooNegOneOne ℝ y :=
      (orderIsoIooNegOneOne ℝ).strictMono hxy
    exact add_lt_add_right (mul_lt_mul_of_pos_left this (by linarith)) _
  have hr : range g = Ioo L R := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨h₁, h₂⟩ := (orderIsoIooNegOneOne ℝ x).2
      simp only [g, mem_Ioo]
      constructor <;> nlinarith
    · obtain ⟨x, hx⟩ := (orderIsoIooNegOneOne ℝ).surjective
        ⟨(y - (L + R) / 2) / ((R - L) / 2), by
          constructor
          · rw [lt_div_iff₀ (by linarith)]; linarith [hy.1]
          · rw [div_lt_one (by linarith)]; linarith [hy.2]⟩
      refine ⟨x, ?_⟩
      simp only [g, hx]
      rw [mul_div_cancel₀ _ (by linarith : (R - L) / 2 ≠ 0)]
      ring
  refine ⟨g, hm, ⟨hm.isEmbedding_of_ordConnected (hr ▸ ordConnected_Ioo), hr ▸ isOpen_Ioo⟩, hr,
    ?_⟩
  simp [g, orderIsoIooNegOneOne, Set.codRestrict]

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

namespace CutSquares

variable {H : PointedHeegaardDiagram} {X : Type} (K : CutSquares H X)

/-! ### The sides and corners of a square -/

/-- The open square at a crossing. -/
private abbrev openSquare (c : X) : Set H.surface :=
  (ownSystem H H.curves).regionSet (dartRegion K.frame.isTransverse (K.corner c))

/-- The first corner of one of the alpha sides of a square. -/
private def side (c : X) (j : Bool) : (ownSystem H H.curves).Dart :=
  bif j then K.frame.edgeStep false (K.corner c) else K.corner c

private theorem dartRegion_side (c : X) (j : Bool) :
    dartRegion K.frame.isTransverse (K.side c j) =
      dartRegion K.frame.isTransverse (K.corner c) := by
  cases j
  · rfl
  · exact CurveFrame.dartRegion_edgeStep false _

/-- Opposite corners are reached around the square both ways. -/
private theorem step_comm (c : X) :
    K.frame.edgeStep false (K.frame.edgeStep true (K.corner c)) =
      K.frame.edgeStep true (K.frame.edgeStep false (K.corner c)) := by
  have h : K.frame.toSquareMap.rot (K.frame.toSquareMap.rot (K.corner c)) = K.corner c := by
    have h' := iterate_minimalPeriod (f := K.frame.toSquareMap.rot) (x := K.corner c)
    rwa [show minimalPeriod K.frame.toSquareMap.rot (K.corner c) = 2 from (K.square c).2] at h'
  have h₁ := congrArg (K.frame.edgeStep false) (show K.frame.edgeStep false (K.frame.edgeStep true
    (K.frame.edgeStep false (K.frame.edgeStep true (K.corner c)))) = K.corner c from h)
  rw [K.frame.involutive_edgeStep false] at h₁
  have h₂ := congrArg (K.frame.edgeStep true) h₁
  rwa [K.frame.involutive_edgeStep true] at h₂

private theorem isDisc_openSquare (c : X) :
    Nonempty (K.openSquare c ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let e := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      e.symm y ∈ Metric.closedBall (0 : ℂ) 1 := fun y => by
    rw [mem_closedBall_zero_iff, e.symm.norm_map]
    exact (mem_ball_zero_iff.1 y.2).le
  let g : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → H.surface :=
    fun y => K.disc c ⟨e.symm y, hmem y⟩
  have hg : IsEmbedding g := (K.disc_isEmbedding c).comp
    ((e.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem)
  have hr : range g = K.openSquare c := by
    rw [openSquare, ← K.disc_open c]
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show ‖e.symm y‖ < 1
      rw [e.symm.norm_map]
      exact mem_ball_zero_iff.1 y.2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨e z, mem_ball_zero_iff.2 (by rw [e.norm_map]; exact hz)⟩, ?_⟩
      exact congrArg (K.disc c) (Subtype.ext (e.symm_apply_apply z))
  exact ⟨((hg.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

/-- The darts of a square are the four corners. -/
private theorem exists_side_of_dartRegion {c : X} {z : (ownSystem H H.curves).Dart}
    (h : dartRegion K.frame.isTransverse z = dartRegion K.frame.isTransverse (K.corner c)) :
    ∃ j, z = K.side c j ∨ z = K.frame.edgeStep true (K.side c j) := by
  refine ((K.frame.sameFace_of_isDisc (K.isDisc_openSquare c) h).mem_iff
    (T := {z | ∃ j, z = K.side c j ∨ z = K.frame.edgeStep true (K.side c j)}) ?_).1
    ⟨false, Or.inl rfl⟩
  rintro a d ⟨j, rfl | rfl⟩
  · cases a
    · exact ⟨!j, Or.inl (by cases j <;> simp [side, K.frame.involutive_edgeStep false _])⟩
    · exact ⟨j, Or.inr rfl⟩
  · cases a
    · refine ⟨!j, Or.inr ?_⟩
      cases j
      · exact K.step_comm c
      · simp only [side, cond_true, Bool.not_true, cond_false]
        rw [← K.step_comm, K.frame.involutive_edgeStep false]
    · exact ⟨j, Or.inl (K.frame.involutive_edgeStep true _)⟩

private theorem range_disc (c : X) : range (K.disc c) = closure (K.openSquare c) := by
  rw [openSquare, ← K.disc_open c]
  refine Subset.antisymm ?_ (closure_minimal (image_subset_range _ _)
    (isCompact_range (K.disc_isEmbedding c).continuous).isClosed)
  have hd : closure {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} = univ := by
    refine eq_univ_of_forall fun z => mem_closure_of_tendsto
      (f := fun n : ℕ => (⟨(1 - 1 / ((n : ℝ) + 1)) • (z : ℂ), ?_⟩ : Metric.closedBall (0 : ℂ) 1))
      (tendsto_subtype_rng.2 ?_) (Eventually.of_forall fun n => ?_) (b := atTop)
    rotate_left
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      simpa using this.smul_const (z : ℂ)
    · show ‖(1 - 1 / ((n : ℝ) + 1)) • (z : ℂ)‖ < 1
      have h₁ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h₂ : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [mem_closedBall_zero_iff.1 z.2, norm_nonneg (z : ℂ)]
    · have h₂ : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      have h₁ : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_one₀ (by linarith) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  rw [← image_univ, ← hd]
  exact image_closure_subset_closure_image (K.disc_isEmbedding c).continuous

/-- The two alpha sides of a square as times of its circle, run in one direction. -/
private theorem exists_times (c : X) : ∃ (t : ℝ) (τ : Bool) (σ : Bool → Bool) (l r : Bool → ℝ),
    l false = 0 ∧ l false < r false ∧ r false < l true ∧ l true < r true ∧ r true < 1 ∧ ∀ j,
      ((K.side c j).1 : H.surface) = K.frame.core true (K.circle c) (t + sgn τ * l j) ∧
      ((K.frame.edgeStep true (K.side c j)).1 : H.surface) =
        K.frame.core true (K.circle c) (t + sgn τ * r j) ∧
      K.frame.edgeArc true (K.side c j) =
        (fun u => K.frame.core true (K.circle c) (t + sgn τ * u)) '' Icc (l j) (r j) ∧
      ∀ u ∈ Ioo (l j) (r j),
        K.frame.OnEdge true (K.circle c) (t + sgn τ * u) (σ j) (K.side c j) := by
  set F := K.frame
  obtain ⟨i, t₀, t₀', τ, v, hd₀, hd₁⟩ := K.parallel c
  have hi : i = K.circle c := by
    by_contra hne
    have h : ((K.corner c).1 : H.surface) ∈ (ownSystem H H.curves).circle true i := by
      rw [show ((K.corner c).1 : H.surface) = F.core true i t₀ from hd₀.1]
      exact F.core_mem_circle true i t₀
    exact Set.disjoint_left.1 (F.disjoint true hne) h (K.corner_mem_circle c)
  subst hi
  have hdx : F.DartAt true (K.circle c) t₀ τ (!v) (K.corner c) := by
    have h := hd₀.flip_side
    rwa [show (ownSystem H H.curves).flipDart true ((ownSystem H H.curves).flipDart true
      (K.corner c)) = K.corner c from Prod.ext rfl (flipSide_flipSide true _)] at h
  -- the edge at a dart in the direction `τ`
  have hedge : ∀ {t : ℝ} {w : Bool} {d}, F.DartAt true (K.circle c) t τ w d → ∃ a, 0 < a ∧
      (∀ u ∈ Ioo 0 a, t + sgn τ * u ∉ F.times true (K.circle c)) ∧
      F.DartAt true (K.circle c) (t + sgn τ * a) (!τ) w (F.edgeStep true d) ∧
      F.edgeArc true d = (fun u => F.core true (K.circle c) (t + sgn τ * u)) '' Icc 0 a ∧
      ∀ u ∈ Ioo 0 a, F.OnEdge true (K.circle c) (t + sgn τ * u) w d := by
    intro t w d hd
    obtain ⟨j, s, s', ρ, w', hlt, hfree, hs, hs'⟩ := CurveFrame.joined_edgeStep (F := F) true d
    obtain ⟨rfl, rfl, rfl, n, rfl⟩ := hd.rep_eq hs
    set a := sgn ρ * (s' - (t + n)) with ha
    have e : t + sgn ρ * a + n = s' := by
      rw [ha, ← mul_assoc, sgn_mul_self]; ring
    have hfree' : ∀ u ∈ Ioo 0 a, t + sgn ρ * u ∉ F.times true (K.circle c) := fun u hu hmem => by
      have e₁ : sgn ρ * (t + sgn ρ * u + n - (t + n)) = u := by
        rw [show t + sgn ρ * u + n - (t + n) = sgn ρ * u by ring, ← mul_assoc, sgn_mul_self,
          one_mul]
      refine hfree (t + sgn ρ * u + n) (by rw [e₁]; exact hu.1) ?_ ((F.times_add_int n).2 hmem)
      rw [← e, show t + sgn ρ * a + n - (t + sgn ρ * u + n) = sgn ρ * (a - u) by ring,
        ← mul_assoc, sgn_mul_self, one_mul]
      linarith [hu.2]
    have hd' : F.DartAt true (K.circle c) (t + sgn ρ * a) (!ρ) w' (F.edgeStep true d) := by
      have h := hs'.add_int (-n)
      rwa [show s' + ((-n : ℤ) : ℝ) = t + sgn ρ * a by push_cast; linarith] at h
    have hfr : ∀ b ≤ a,
        F.FreeBetween true (K.circle c) ρ t (t + sgn ρ * b) := fun b hb x h₁ h₂ => by
      have e₂ : x = t + sgn ρ * (sgn ρ * (x - t)) := by rw [← mul_assoc, sgn_mul_self]; ring
      rw [show t + sgn ρ * b - x = sgn ρ * b - (x - t) by ring, mul_sub, ← mul_assoc,
        sgn_mul_self, one_mul] at h₂
      rw [e₂]
      exact hfree' _ ⟨h₁, by linarith⟩
    refine ⟨a, hlt, hfree', hd', ?_, fun u hu => ⟨hfree' u hu, t, ρ, ?_, hfr u hu.2.le, hd⟩⟩
    · have hpos : 0 < sgn ρ * (t + sgn ρ * a - t) := by
        rw [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
        exact hlt
      have himg : (fun u => t + sgn ρ * u) '' Icc 0 a = uIcc t (t + sgn ρ * a) := by
        rw [← uIcc_of_le hlt.le, ← image_image (fun u => t + u) (fun u => sgn ρ * u),
          image_const_mul_uIcc, image_const_add_uIcc, mul_zero, add_zero]
      rw [CurveFrame.edgeArc_eq hpos (hfr a le_rfl) hd hd'.mem_times, ← himg, image_image]
    · rw [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
      exact hu.1
  obtain ⟨a, ha, hfa, hda, hea, hona⟩ := hedge hdx
  obtain ⟨a', ha', hfa', hda', hea', hona'⟩ := hedge hd₁
  obtain ⟨b, hb⟩ : ∃ b, b = Int.fract (sgn τ * (t₀' - t₀)) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t₀' = t₀ + sgn τ * b + n := by
    refine ⟨(if τ then 1 else -1) * ⌊sgn τ * (t₀' - t₀)⌋, ?_⟩
    have h := Int.fract_add_floor (sgn τ * (t₀' - t₀))
    rw [← hb] at h
    cases τ <;> simp at h ⊢ <;> linarith
  have hbt : t₀ + sgn τ * b ∈ F.times true (K.circle c) :=
    (F.times_add_int n).1 (hn ▸ hd₁.mem_times)
  have hcore : ∀ u : ℝ, F.core true (K.circle c) (t₀ + sgn τ * (b + u)) =
      F.core true (K.circle c) (t₀' + sgn τ * u) := fun u => by
    rw [hn, show t₀ + sgn τ * b + n + sgn τ * u = t₀ + sgn τ * (b + u) + n by ring]
    exact (F.band_add_int _ _ _ _ _).symm
  have hbpt : ((F.edgeStep false (K.corner c)).1 : H.surface) =
      F.core true (K.circle c) (t₀ + sgn τ * b) := by
    have h := hcore 0
    rw [add_zero b, mul_zero (sgn τ), add_zero t₀'] at h
    rw [hd₁.1, h]
  have hab : a < b := by
    rcases lt_trichotomy b a with h | h | h
    · rcases (hb ▸ Int.fract_nonneg _ : (0 : ℝ) ≤ b).eq_or_lt with h' | h'
      · refine absurd (Subtype.ext ?_) (K.rung_ends c _ (Or.inl rfl)).1
        rw [hbpt, ← h', mul_zero (sgn τ), add_zero t₀]
        exact hdx.1
      · exact absurd hbt (hfa b ⟨h', h⟩)
    · refine absurd (Subtype.ext ?_) (K.corners_ne c).1
      rw [hbpt, h]
      exact hda.1.symm
    · exact h
  have hone : t₀' + sgn τ * (1 - b) ∈ F.times true (K.circle c) := by
    have h : F.core true (K.circle c) (t₀ + sgn τ * (b + (1 - b))) =
        F.core true (K.circle c) t₀ := by
      rw [show t₀ + sgn τ * (b + (1 - b)) = t₀ + ((if τ then 1 else -1 : ℤ) : ℝ) by
        cases τ <;> simp]
      exact F.band_add_int _ _ _ _ _
    show F.core true (K.circle c) (t₀' + sgn τ * (1 - b)) ∈ (ownSystem H H.curves).crossings
    rw [← hcore, h]
    exact hdx.mem_times
  have hba : b + a' < 1 := by
    rcases lt_trichotomy (b + a') 1 with h | h | h
    · exact h
    · refine absurd (Subtype.ext ?_) (K.corners_ne c).2
      rw [K.step_comm, hdx.1, hda'.1, ← hcore, h, mul_one,
        show t₀ + sgn τ = t₀ + ((if τ then 1 else -1 : ℤ) : ℝ) by cases τ <;> simp]
      exact (F.band_add_int _ _ _ _ _).symm
    · exact absurd hone (hfa' _ ⟨by linarith [Int.fract_lt_one (sgn τ * (t₀' - t₀))],
        by linarith⟩)
  refine ⟨t₀, τ, fun j => bif j then v else !v, fun j => bif j then b else 0,
    fun j => bif j then b + a' else a, rfl, ha, hab, (lt_add_iff_pos_right b).2 ha', hba,
    Bool.rec ?_ ?_⟩
  · simp only [side, cond_false]
    exact ⟨by rw [mul_zero (sgn τ), add_zero t₀]; exact hdx.1, hda.1, hea, hona⟩
  · simp only [side, cond_true]
    refine ⟨hbpt, by rw [hda'.1, hcore], ?_, fun u hu => ?_⟩
    · have himg : (fun u => b + u) '' Icc 0 a' = Icc b (b + a') := by
        rw [image_const_add_Icc, add_zero]
      rw [hea', ← himg, image_image]
      simp only [hcore]
    · have h := (hona' (u - b) ⟨by linarith [hu.1], by linarith [hu.2]⟩).add_int (-n)
      rwa [show t₀' + sgn τ * (u - b) + ((-n : ℤ) : ℝ) = t₀ + sgn τ * u by
        rw [hn]; push_cast; ring] at h

/-- A square has all its corners on its circle. -/
private theorem mem_alpha_of_dartRegion {c : X} {z : (ownSystem H H.curves).Dart}
    (h : dartRegion K.frame.isTransverse z = dartRegion K.frame.isTransverse (K.corner c)) :
    (z.1 : H.surface) ∈ H.curves.alpha (K.circle c) := by
  obtain ⟨t, τ, σ, l, r, -, -, -, -, -, hj⟩ := K.exists_times c
  obtain ⟨j, rfl | rfl⟩ := K.exists_side_of_dartRegion h
  · exact (hj j).1 ▸ K.frame.core_mem_circle true _ _
  · exact (hj j).2.1 ▸ K.frame.core_mem_circle true _ _

include K in
private theorem eq_of_mem_alpha {i i' : Fin (H.genus + H.numBasepoints - 1)} {p : H.surface}
    (h : p ∈ H.curves.alpha i) (h' : p ∈ H.curves.alpha i') : i = i' := by
  by_contra hne
  exact Set.disjoint_left.1 (K.frame.disjoint true hne) h h'

private theorem dartRegion_corner_ne {c d : X} (h : d ≠ c) :
    dartRegion K.frame.isTransverse (K.corner d) ≠ dartRegion K.frame.isTransverse (K.corner c) :=
  fun e => h (K.circle_injective
    (K.eq_of_mem_alpha (K.corner_mem_circle d) (K.mem_alpha_of_dartRegion e)))

/-- The closed square has no point of the alpha circles but on its two alpha sides. -/
private theorem exists_side_of_mem_closure {c : X} {p : H.surface}
    (hp : p ∈ closure (K.openSquare c)) (ha : p ∈ (ownSystem H H.curves).circleUnion true) :
    ∃ j, p ∈ K.frame.edgeArc true (K.side c j) := by
  obtain ⟨t, τ, σ, l, r, -, h₁, -, h₂, -, hj⟩ := K.exists_times c
  have hends : ∀ j, ((K.side c j).1 : H.surface) ∈ K.frame.edgeArc true (K.side c j) ∧
      ((K.frame.edgeStep true (K.side c j)).1 : H.surface) ∈
        K.frame.edgeArc true (K.side c j) := fun j => by
    have hle : l j ≤ r j := by cases j; exacts [h₁.le, h₂.le]
    rw [(hj j).1, (hj j).2.1, (hj j).2.2.1]
    exact ⟨mem_image_of_mem _ (left_mem_Icc.2 hle), mem_image_of_mem _ (right_mem_Icc.2 hle)⟩
  by_cases hc : p ∈ (ownSystem H H.curves).crossings
  · have hy : p ∉ (ownSystem H H.curves).complement := fun h => ((mem_complement_iff true).1 h).1 ha
    obtain ⟨M, hM, hpM, -, hbox⟩ := K.frame.exists_germ_nhd hy isOpen_univ (mem_univ _)
    obtain ⟨z, hzM, hzR⟩ := mem_closure_iff.1 hp M hM hpM
    obtain ⟨f, L, hg, T, hTsub, hT, hzT, hfT⟩ := hbox z ⟨hzM, regionSet_subset_complement _ hzR⟩
    have hTR : T ⊆ K.openSquare c :=
      subset_regionSet_of_isPreconnected hT (hTsub.trans inter_subset_right) hzT hzR
    cases hg with
    | side b i s w hs hsp =>
      exact absurd (show K.frame.core b i s ∈ _ by rw [hsp]; exact hc) hs
    | corner d hd =>
      obtain ⟨w, hw, hw'⟩ := (hfT.and (K.frame.eventually_corner_mem d)).exists
      obtain ⟨j, hd' | hd'⟩ := K.exists_side_of_dartRegion (eq_of_mem_regionSet hw' (hTR hw))
      · exact ⟨j, hd ▸ hd' ▸ (hends j).1⟩
      · exact ⟨j, hd ▸ hd' ▸ (hends j).2⟩
  · obtain ⟨d, hd, hpd, hpd'⟩ := K.frame.exists_edgeArc_of_mem_closure
      (fun a i => K.times_nonempty a i)
      (fun d hd => K.frame.sameFace_of_isDisc (K.isDisc_openSquare c) hd) hp ha hc
    obtain ⟨j, rfl | rfl⟩ := K.exists_side_of_dartRegion hd.dartRegion_eq.symm
    · exact ⟨j, hpd⟩
    · exact ⟨j, by rwa [K.frame.involutive_edgeStep true] at hpd'⟩

/-! ### One crosscut changed -/

/-- A crosscut of a square between its alpha sides. -/
private structure IsCrosscut (c : X) (γ : ℝ → H.surface) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  ends : ∀ j : Bool, (bif j then γ 1 else γ 0) ∈
    K.frame.edgeArc true (K.side c j) \ (ownSystem H H.curves).crossings
  inner : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K.openSquare c

private theorem openSquare_notMem_alpha {c : X} {p : H.surface} (hp : p ∈ K.openSquare c)
    (i : Fin (H.genus + H.numBasepoints - 1)) : p ∉ H.curves.alpha i := fun h =>
  ((mem_complement_iff true).1 (regionSet_subset_complement _ hp)).1 (mem_iUnion.2 ⟨i, h⟩)

/-- A circle of the changed system lies on one alpha circle and in squares of other circles. -/
private theorem resolved_subset {γ : X → ℝ → H.surface} (hγ : ∀ d, K.IsCrosscut d (γ d))
    (S : Finset X) (s : X → Bool) (i : Fin (H.genus + H.numBasepoints - 1)) :
    K.resolved γ S s i ⊆
      H.curves.alpha i ∪ ⋃ d ∈ {d | K.circle d = i}, K.openSquare d := by
  rintro p (⟨-, hp⟩ | ⟨d, -, rfl, hp | hp⟩)
  · exact Or.inl hp
  · obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨t₀, τ, σ, l, r, -, -, -, -, -, hj⟩ := K.exists_times d
    have hend : ∀ j : Bool, (bif j then γ d 1 else γ d 0) ∈ H.curves.alpha (K.circle d) :=
      fun j => by
        obtain ⟨u, -, hu⟩ := (hj j).2.2.1 ▸ ((hγ d).ends j).1
        exact hu ▸ K.frame.core_mem_circle true _ _
    rcases ht.1.eq_or_lt with rfl | h₀
    · exact Or.inl (hend false)
    rcases ht.2.eq_or_lt with rfl | h₁
    · exact Or.inl (hend true)
    · exact Or.inr (mem_biUnion (show K.circle d = K.circle d from rfl)
        ((hγ d).inner t ⟨h₀, h₁⟩))
  · exact Or.inl (connectedComponentIn_subset _ _ hp).1

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  {β : Fin (H.genus + H.numBasepoints - 1) → Set H.surface} {S : Finset X} {s : X → Bool}
  {ι : H.surface → Y} {H₁ H₂ : Set Y}

private theorem isDiagram_update [DecidableEq X] {γ : X → ℝ → H.surface}
    (hγ : ∀ d, K.IsCrosscut d (γ d)) {c : X} {δ : ℝ → H.surface} (hδ : K.IsCrosscut c δ)
    (h : K.IsDiagram γ β S s ι H₁ H₂) : K.IsDiagram (update γ c δ) β S s ι H₁ H₂ := by
  classical
  obtain ⟨hι, hιr, a, bb, hdia, ha, hb⟩ := h
  by_cases hcS : c ∈ S
  swap
  · refine ⟨hι, hιr, a, bb, hdia, fun i => ?_, hb⟩
    rw [ha]
    refine congrArg _ (Set.ext fun p => ?_)
    refine or_congr_right (exists_congr fun d => and_congr_right fun hd => ?_)
    rw [update_of_ne (fun e : d = c => hcS (e ▸ hd))]
  obtain ⟨t, τ, σ, l, r, hl₀, hlr₀, hrl, hlr₁, hr₁, hside⟩ := K.exists_times c
  set i₀ := K.circle c with hi₀
  set F := K.frame
  let φ : ℝ → H.surface := fun u => F.core true i₀ (t + sgn τ * u)
  have hφ : Continuous φ := (F.continuous_band true i₀).comp (by fun_prop)
  have hper : ∀ u u', φ u = φ u' ↔ ∃ n : ℤ, u' = u + n := fun u u' => by
    refine ⟨fun e => ?_, fun ⟨n, hn⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := (F.eq_of_core_eq e).2
      refine ⟨(if τ then 1 else -1) * n, ?_⟩
      cases τ <;> simp at hn ⊢ <;> linarith
    · subst hn
      show F.band true i₀ (_, 0) = F.band true i₀ (_, 0)
      rw [← F.band_add_int true i₀ _ 0 ((if τ then 1 else -1) * n)]
      cases τ <;> simp <;> ring_nf
  have hrange : range φ = H.curves.alpha i₀ := by
    rw [show H.curves.alpha i₀ = range fun x => F.band true i₀ (x, (0 : ℝ)) from
      (F.range_core true i₀).symm]
    refine Surjective.range_comp (g := fun x => F.band true i₀ (x, (0 : ℝ))) fun x =>
      ⟨sgn τ * (x - t), ?_⟩
    show t + sgn τ * (sgn τ * (x - t)) = x
    rw [← mul_assoc, sgn_mul_self]
    ring
  have hmem : ∀ j, ∀ u ∈ Ioo (l j) (r j), t + sgn τ * u ∉ F.times true i₀ :=
    fun j u hu => ((hside j).2.2.2 u hu).1
  -- the ends of the crosscuts as times
  have hP : ∀ {η : ℝ → H.surface}, K.IsCrosscut c η → ∀ j : Bool,
      ∃ u ∈ Ioo (l j) (r j), φ u = bif j then η 1 else η 0 := fun hη j => by
    obtain ⟨hu, hc⟩ := hη.ends j
    obtain ⟨u, hu, e⟩ := (hside j).2.2.1 ▸ hu
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun e' => hc ?_, lt_of_le_of_ne hu.2 fun e' => hc ?_⟩, e⟩
    · rw [← e, ← e']
      show F.core true i₀ (t + sgn τ * l j) ∈ _
      rw [← (hside j).1]
      exact (K.side c j).1.2
    · rw [← e, e']
      show F.core true i₀ (t + sgn τ * r j) ∈ _
      rw [← (hside j).2.1]
      exact (F.edgeStep true (K.side c j)).1.2
  choose P hPm hPe using hP (hγ c)
  choose P' hP'm hP'e using hP hδ
  -- compact pieces of the sides around the ends
  let L : Bool → ℝ := fun j => (l j + min (P j) (P' j)) / 2
  let R : Bool → ℝ := fun j => (r j + max (P j) (P' j)) / 2
  have hLR : ∀ j, l j < L j ∧ R j < r j ∧ P j ∈ Ioo (L j) (R j) ∧ P' j ∈ Ioo (L j) (R j) :=
    fun j => by
      have := lt_min (hPm j).1 (hP'm j).1
      have := max_lt (hPm j).2 (hP'm j).2
      have := min_le_left (P j) (P' j)
      have := min_le_right (P j) (P' j)
      have := le_max_left (P j) (P' j)
      have := le_max_right (P j) (P' j)
      simp only [L, R, mem_Ioo]
      refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hIcc : ∀ j, Icc (L j) (R j) ⊆ Ioo (l j) (r j) := fun j u hu =>
    ⟨(hLR j).1.trans_le hu.1, hu.2.trans_lt (hLR j).2.1⟩
  have hbox : ∀ j, ∃ ε > (0 : ℝ), ∀ u ∈ Icc (L j) (R j), ∀ w : ℝ, |w| < ε →
      F.band true i₀ (t + sgn τ * u, w) ∈ F.avoid true i₀ := fun j => by
    obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma
      (isCompact_Icc (a := L j) (b := R j)) (isCompact_singleton (x := (0 : ℝ)))
      ((F.isOpen_avoid true i₀).preimage ((F.continuous_band true i₀).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ => (t + sgn τ * z.1, z.2))))
      (by
        rintro ⟨u, w⟩ ⟨hu, rfl⟩
        exact F.core_mem_avoid (hmem j u (hIcc j hu)))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
    exact ⟨ε, hε, fun u hu w hw => hUV (mk_mem_prod (hU hu) (hball (by
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])))⟩
  choose ε hε hav using hbox
  -- each side of the pieces is in one region
  let R' : Bool → (ownSystem H H.curves).Region := fun j =>
    dartRegion F.isTransverse ((ownSystem H H.curves).flipDart true (K.side c j))
  have hone : ∀ j (v : Bool) (R₀ : (ownSystem H H.curves).Region) u, u ∈ Icc (L j) (R j) →
      F.SideMem true i₀ (t + sgn τ * u) v R₀ → ∀ w ∈ Ioo 0 (ε j),
        F.band true i₀ (t + sgn τ * u, sgn v * w) ∈ (ownSystem H H.curves).regionSet R₀ := by
    intro j v R₀ u hu hR₀ w hw
    set T := (fun w => F.band true i₀ (t + sgn τ * u, sgn v * w)) '' Ioo 0 (ε j)
    have hT : IsPreconnected T := isPreconnected_Ioo.image _
      ((F.continuous_band true i₀).comp (by fun_prop)).continuousOn
    have hTc : T ⊆ (ownSystem H H.curves).complement := by
      rintro _ ⟨w', hw', rfl⟩
      refine F.band_mem_complement (mul_ne_zero (by cases v <;> simp) hw'.1.ne')
        (hav j u hu _ ?_)
      rw [abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul, abs_of_pos hw'.1]
      exact hw'.2
    obtain ⟨w', hw'R, hw'⟩ := (hR₀.and (Ioo_mem_nhdsGT (hε j))).exists
    exact subset_regionSet_of_isPreconnected hT hTc (mem_image_of_mem _ hw') hw'R
      (mem_image_of_mem _ hw)
  have hup : ∀ j u, u ∈ Icc (L j) (R j) → ∀ w ∈ Ioo 0 (ε j),
      F.band true i₀ (t + sgn τ * u, sgn (σ j) * w) ∈ K.openSquare c := fun j u hu =>
    hone j _ _ u hu (K.dartRegion_side c j ▸ ((hside j).2.2.2 u (hIcc j hu)).dartRegion)
  have hdown : ∀ j u, u ∈ Icc (L j) (R j) → ∀ w ∈ Ioo (-ε j) 0,
      F.band true i₀ (t + sgn τ * u, sgn (σ j) * w) ∈
        (ownSystem H H.curves).regionSet (R' j) := fun j u hu w hw => by
    have := hone j _ _ u hu ((hside j).2.2.2 u (hIcc j hu)).flip_side.dartRegion (-w)
      ⟨neg_pos.2 hw.2, by linarith [hw.1]⟩
    rwa [show sgn (!σ j) * -w = sgn (σ j) * w by cases σ j <;> simp] at this
  have hR' : ∀ j d, R' j ≠ dartRegion F.isTransverse (K.corner d) := fun j d e => by
    by_cases hdc : d = c
    · subst hdc
      obtain ⟨j', hz | hz⟩ := K.exists_side_of_dartRegion e
      · have hpt : φ (l j) = φ (l j') :=
          ((hside j).1.symm.trans (congrArg (fun z => (z.1 : H.surface)) hz)).trans (hside j').1
        have := eq_of_eq_of_lt hper hpt (by cases j <;> cases j' <;> linarith)
          (by cases j <;> cases j' <;> linarith)
        obtain rfl : j = j' := by cases j <;> cases j' <;> first | rfl | linarith
        exact (show ∀ q, flipSide true q ≠ q by decide) _ (congrArg Prod.snd hz)
      · have hpt : φ (l j) = φ (r j') :=
          ((hside j).1.symm.trans (congrArg (fun z => (z.1 : H.surface)) hz)).trans (hside j').2.1
        have := eq_of_eq_of_lt hper hpt (by cases j <;> cases j' <;> linarith)
          (by cases j <;> cases j' <;> linarith)
        cases j <;> cases j' <;> linarith
    · exact hdc (K.circle_injective (K.eq_of_mem_alpha (K.mem_alpha_of_dartRegion e)
        ((hside j).1 ▸ F.core_mem_circle true i₀ _)))
  -- the boxes
  choose ψ hψm hψo hψr _ using fun j => exists_param ((hLR j).2.2.1.1.trans (hLR j).2.2.1.2)
  choose χ hχm hχo hχr hχ0 using fun j => exists_param (show -ε j < ε j by linarith [hε j])
  have hχ0' : ∀ j, χ j 0 = 0 := fun j => by rw [hχ0]; ring
  have hψI : ∀ j x, ψ j x ∈ Ioo (L j) (R j) := fun j x => hψr j ▸ mem_range_self x
  have hχI : ∀ j x, χ j x ∈ Ioo (-ε j) (ε j) := fun j x => hχr j ▸ mem_range_self x
  let Q : Bool → ℝ × ℝ → H.surface := fun j z =>
    F.band true i₀ (t + sgn τ * ψ j z.1, sgn (σ j) * χ j z.2)
  have hQ : ∀ j, IsEmbedding (Q j) := fun j => by
    let m : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (sgn τ) (by cases τ <;> simp)).trans
      (Homeomorph.addLeft t)
    let m' : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (sgn (σ j)) (by cases σ j <;> simp)
    have hm : IsOpenEmbedding fun z : ℝ × ℝ => (m (ψ j z.1), m' (χ j z.2)) :=
      (m.isOpenEmbedding.comp (hψo j)).prodMap (m'.isOpenEmbedding.comp (hχo j))
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((F.continuous_band true i₀).comp hm.continuous) (fun z z' e => ?_)
      ((F.isOrientedBand true i₀).1.isLocalDiffeomorph.isOpenMap.comp hm.isOpenMap)).isEmbedding
    obtain ⟨hw, n, hn⟩ := F.eq_of_band_eq e
    simp only [m, m', Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀,
      Homeomorph.coe_addLeft] at hw hn
    refine Prod.ext ((hψm j).injective (eq_of_eq_of_lt hper ?_ ?_ ?_))
      ((hχm j).injective (mul_left_cancel₀ (by cases σ j <;> simp) hw))
    · show F.band true i₀ (_, 0) = F.band true i₀ (_, 0)
      rw [hn, F.band_add_int]
    · have := hψI j z.1; have := hψI j z'.1
      have := hIcc j ⟨(hψI j z.1).1.le, (hψI j z.1).2.le⟩
      have := hIcc j ⟨(hψI j z'.1).1.le, (hψI j z'.1).2.le⟩
      cases j <;> simp only [mem_Ioo] at * <;> linarith
    · have := hIcc j ⟨(hψI j z.1).1.le, (hψI j z.1).2.le⟩
      have := hIcc j ⟨(hψI j z'.1).1.le, (hψI j z'.1).2.le⟩
      cases j <;> simp only [mem_Ioo] at * <;> linarith
  have hQ0 : ∀ j x, Q j (x, 0) = φ (ψ j x) := fun j x => by
    show F.band true i₀ _ = F.band true i₀ (_, 0)
    rw [hχ0', mul_zero]
  have hQhigh : ∀ j x w, 0 < w → Q j (x, w) ∈ K.openSquare c := fun j x w hw =>
    hup j _ ⟨(hψI j x).1.le, (hψI j x).2.le⟩ _ ⟨hχ0' j ▸ hχm j hw, (hχI j w).2⟩
  have hQlow : ∀ j x w, w < 0 → Q j (x, w) ∈ (ownSystem H H.curves).regionSet (R' j) :=
    fun j x w hw =>
      hdown j _ ⟨(hψI j x).1.le, (hψI j x).2.le⟩ _ ⟨(hχI j w).1, hχ0' j ▸ hχm j hw⟩
  have hQalpha : ∀ j x w i, Q j (x, w) ∈ H.curves.alpha i → w = 0 ∧ i = i₀ := by
    intro j x w i hi
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · exact absurd (mem_iUnion.2 ⟨i, hi⟩)
        ((mem_complement_iff true).1 (regionSet_subset_complement _ (hQlow j x w hw))).1
    · exact ⟨rfl, K.eq_of_mem_alpha hi (hQ0 j x ▸ F.core_mem_circle true i₀ _)⟩
    · exact absurd hi (K.openSquare_notMem_alpha (hQhigh j x w hw) i)
  have hQsquare : ∀ j x w d, d ≠ c → Q j (x, w) ∉ K.openSquare d := by
    intro j x w d hd hm
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · exact hR' j d (eq_of_mem_regionSet (hQlow j x w hw) hm)
    · exact K.openSquare_notMem_alpha hm i₀ (hQ0 j x ▸ F.core_mem_circle true i₀ _)
    · exact K.dartRegion_corner_ne hd (eq_of_mem_regionSet hm (hQhigh j x w hw))
  have hclosed : ∀ p, p ∈ range (K.disc c) → p ∈ (ownSystem H H.curves).complement →
      p ∈ K.openSquare c := fun p hp hc => F.mem_regionSet_of_mem_closure hc (K.range_disc c ▸ hp)
  have hQoff : ∀ j x w, w < 0 → Q j (x, w) ∉ range (K.disc c) := fun j x w hw hm =>
    hR' j c (eq_of_mem_regionSet (hQlow j x w hw)
      (hclosed _ hm (regionSet_subset_complement _ (hQlow j x w hw))))
  have hQaxis : ∀ j x, Q j (x, 0) ∈ K.disc c '' {z | ‖(z : ℂ)‖ = 1} := fun j x => by
    have hon := (hside j).2.2.2 _ (hIcc j ⟨(hψI j x).1.le, (hψI j x).2.le⟩)
    have hm : φ (ψ j x) ∈ range (K.disc c) := by
      rw [K.range_disc, openSquare, ← K.dartRegion_side c j]
      exact hon.core_mem_closure
    obtain ⟨z, hz⟩ := hm
    refine ⟨z, le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt => ?_),
      hz.trans (hQ0 j x).symm⟩
    exact K.openSquare_notMem_alpha (c := c) (p := φ (ψ j x))
      (hz ▸ (K.disc_open c).subset (mem_image_of_mem _ hlt)) i₀ (F.core_mem_circle true i₀ _)
  -- the kept part of the circle
  obtain ⟨b, hbdef⟩ : ∃ b, b = s c := ⟨_, rfl⟩
  let I : (Bool → ℝ) → Set H.surface := fun T => φ '' Icc (keptLo b T) (keptHi b T)
  have hres : ∀ (η : X → ℝ → H.surface) (T : Bool → ℝ), (∀ j, T j ∈ Ioo (l j) (r j)) →
      (∀ j : Bool, φ (T j) = bif j then η c 1 else η c 0) →
      K.resolved η S s i₀ = η c '' Icc 0 1 ∪ I T := by
    intro η T hT hTe
    have h₀ := hTe false
    have h₁ := hTe true
    simp only [cond_false, cond_true] at h₀ h₁
    have := hT false; have := hT true
    simp only [mem_Ioo] at *
    have hkept : K.keptArc (η c) c b = φ '' Ioo (keptLo b T) (keptHi b T) := by
      unfold keptArc
      rw [← hrange, ← h₀, ← h₁]
      cases b
      · simp only [keptLo, keptHi, cond_false]
        rw [show ((K.corner c).1 : H.surface) = φ 0 from hl₀ ▸ (hside false).1, pair_comm,
          ← apply_sub_one hper (T true)]
        exact connectedComponentIn_diff hper hφ (by linarith) (by linarith) (by linarith)
      · simp only [keptLo, keptHi, cond_true]
        rw [show ((F.edgeStep false (K.corner c)).1 : H.surface) = φ (l true) from (hside true).1]
        exact connectedComponentIn_diff hper hφ (by linarith) (by linarith) (by linarith)
    rw [K.resolved_circle hcS, ← hbdef, hkept]
    refine Subset.antisymm (union_subset_union_right _ (image_mono Ioo_subset_Icc_self))
      (union_subset subset_union_left ?_)
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_ne u (keptLo b T) with rfl | hlo
    · refine Or.inl ?_
      cases b <;> simp only [keptLo, cond_false, cond_true, apply_sub_one hper]
      exacts [h₁ ▸ mem_image_of_mem _ (right_mem_Icc.2 zero_le_one),
        h₀ ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)]
    rcases eq_or_ne u (keptHi b T) with rfl | hhi
    · refine Or.inl ?_
      cases b <;> simp only [keptHi, cond_false, cond_true]
      exacts [h₀ ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one),
        h₁ ▸ mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)]
    exact Or.inr (mem_image_of_mem φ ⟨lt_of_le_of_ne hu.1 hlo.symm, lt_of_le_of_ne hu.2 hhi⟩)
  have hray : ∀ T : Bool → ℝ, (∀ j, T j ∈ Ioo (l j) (r j)) → ∀ j, ∀ u ∈ Ioo (l j) (r j),
      (φ u ∈ I T ↔ cond (bif j then !b else b) (T j ≤ u) (u ≤ T j)) := by
    intro T hT j u hu
    have := hT false; have := hT true
    simp only [mem_Ioo] at *
    cases b <;> cases j <;> simp only [I, keptLo, keptHi, cond_false, cond_true, Bool.not_false,
      Bool.not_true] at *
    · rw [mem_image_Icc_iff hper (by linarith) (by linarith), mem_Icc]
      exact and_iff_right (by linarith)
    · rw [← apply_sub_one hper u, mem_image_Icc_iff hper (by linarith) (by linarith), mem_Icc]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
    · rw [mem_image_Icc_iff hper (by linarith) (by linarith), mem_Icc]
      exact and_iff_left (by linarith)
    · rw [mem_image_Icc_iff hper (by linarith) (by linarith), mem_Icc]
      exact and_iff_right (by linarith)
  have hIdiff : ∀ T T' : Bool → ℝ, (∀ j, T j ∈ Ioo (L j) (R j)) →
      (∀ j, T' j ∈ Ioo (L j) (R j)) →
      I T \ (φ '' Ioo (L false) (R false) ∪ φ '' Ioo (L true) (R true)) ⊆ I T' := by
    rintro T T' hT hT' _ ⟨⟨u, hu, rfl⟩, hoff⟩
    have h₁ : u ∉ Ioo (L false) (R false) := fun h => hoff (Or.inl (mem_image_of_mem φ h))
    have h₂ : u + 1 ∉ Ioo (L true) (R true) := fun h => hoff (Or.inr ⟨u + 1, h, by
      rw [← apply_sub_one hper (u + 1), add_sub_cancel_right]⟩)
    have h₃ : u ∉ Ioo (L true) (R true) := fun h => hoff (Or.inr (mem_image_of_mem φ h))
    have := hT false; have := hT true; have := hT' false; have := hT' true
    refine mem_image_of_mem φ ?_
    cases b <;> simp only [keptLo, keptHi, cond_false, cond_true, mem_Icc, mem_Ioo,
      not_and_or, not_lt] at *
    · constructor
      · rcases h₂ with h | h <;> linarith
      · rcases h₁ with h | h <;> linarith
    · constructor
      · rcases h₁ with h | h <;> linarith
      · rcases h₃ with h | h <;> linarith
  have hIalpha : ∀ T, I T ⊆ H.curves.alpha i₀ := fun T => by
    rw [← hrange]
    exact image_subset_range _ _
  have hcutI : ∀ {η : ℝ → H.surface} (T : Bool → ℝ), K.IsCrosscut c η →
      (∀ j, T j ∈ Ioo (l j) (r j)) → (∀ j : Bool, φ (T j) = bif j then η 1 else η 0) →
      η '' Icc 0 1 ∩ I T = {η 0, η 1} := by
    intro η T hη hT hTe
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, hu, rfl⟩, hI⟩
      rcases hu.1.eq_or_lt with rfl | h₀
      · exact Or.inl rfl
      rcases hu.2.eq_or_lt with rfl | h₁
      · exact Or.inr rfl
      · exact absurd (hIalpha T hI) (K.openSquare_notMem_alpha (hη.inner u ⟨h₀, h₁⟩) i₀)
    · have h₀ := (hray T hT false (T false) (hT false)).2 (by cases b <;> simp)
      have h₁ := (hray T hT true (T true) (hT true)).2 (by cases b <;> simp)
      rw [hTe] at h₀ h₁
      rintro _ (rfl | rfl)
      exacts [⟨mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), h₀⟩,
        ⟨mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), h₁⟩]
  -- the new circle
  have hIarc : IsArc (I P') (φ (keptLo b P')) (φ (keptHi b P')) := by
    have := hP'm false; have := hP'm true
    simp only [mem_Ioo] at *
    refine IsArc.of_Icc (by cases b <;> simp [keptLo, keptHi] <;> linarith) hφ.continuousOn
      fun u hu u' hu' e => eq_of_eq_of_lt hper e ?_ ?_ <;>
    cases b <;> simp only [keptLo, keptHi, cond_false, cond_true, mem_Icc] at hu hu' <;> linarith
  have hδarc : IsArc (δ '' Icc 0 1) (δ 0) (δ 1) := ⟨δ, hδ.continuousOn, hδ.injOn, rfl, rfl, rfl⟩
  obtain ⟨g, hgc, hgi, hgr⟩ : Jordan.IsJordanCurve (δ '' Icc 0 1 ∪ I P') := by
    refine hδarc.isJordanCurve_union ?_ (hcutI P' hδ hP'm hP'e)
    have e₀ : φ (P' false) = δ 0 := hP'e false
    have e₁ : φ (P' true) = δ 1 := hP'e true
    cases b <;> simp only [keptLo, keptHi, cond_false, cond_true, apply_sub_one hper, e₀, e₁]
      at hIarc
    exacts [hIarc, hIarc.symm]
  have hupd : ∀ i, i ≠ i₀ → K.resolved (update γ c δ) S s i = K.resolved γ S s i := fun i hi => by
    refine Set.ext fun p => or_congr_right (exists_congr fun d => and_congr_right fun _ =>
      and_congr_right fun hd => ?_)
    rw [update_of_ne (fun e : d = c => hi (by rw [← hd, e]))]
  refine ⟨hι, hιr, update a i₀ (ι ∘ g), bb, ?_, fun i => ?_, hb⟩
  swap
  · by_cases hi : i = i₀
    · subst hi
      rw [update_self, range_comp, hgr,
        hres (update γ c δ) P' hP'm (by rw [update_self]; exact hP'e), update_self]
    · rw [update_of_ne hi, hupd i hi, ha]
  -- the move
  have hsub : ∀ z, ι z ∈ H₁ ∩ H₂ := fun z => hιr ▸ mem_range_self z
  choose p hp using fun j => (hψr j).symm ▸ (hLR j).2.2.1
  choose q hq using fun j => (hψr j).symm ▸ (hLR j).2.2.2
  have hBp : ∀ j, Q j (p j, 0) = bif j then γ c 1 else γ c 0 := fun j => by rw [hQ0, hp, hPe]
  have hBq : ∀ j, Q j (q j, 0) = bif j then δ 1 else δ 0 := fun j => by rw [hQ0, hq, hP'e]
  have hopen : (ι ∘ K.disc c) '' {z | ‖(z : ℂ)‖ < 1} = ι '' K.openSquare c := by
    rw [image_comp, K.disc_open]
  have harc : ∀ {η : ℝ → H.surface}, K.IsCrosscut c η →
      IsArc (ι '' (η '' Icc 0 1)) (ι (η 0)) (ι (η 1)) ∧
      ι '' (η '' Icc 0 1) \ {ι (η 0), ι (η 1)} ⊆ ι '' K.openSquare c := fun {η} hη => by
    refine ⟨⟨ι ∘ η, hι.continuous.comp_continuousOn hη.continuousOn,
      hι.injective.comp_injOn hη.injOn, image_comp ι η _, rfl, rfl⟩, ?_⟩
    rintro _ ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, hne⟩
    exact mem_image_of_mem ι (hη.inner u ⟨lt_of_le_of_ne hu.1 fun e => hne (Or.inl (by rw [← e])),
      lt_of_le_of_ne hu.2 fun e => hne (Or.inr (by rw [e]; rfl))⟩)
  have hKdisj : ∀ T, Disjoint (ι '' I T) ((ι ∘ K.disc c) '' {z | ‖(z : ℂ)‖ < 1}) := fun T => by
    rw [hopen, disjoint_image_iff hι.injective]
    exact Set.disjoint_left.2 fun z hz hz' => K.openSquare_notMem_alpha hz' i₀ (hIalpha T hz)
  have hKray : ∀ (T : Bool → ℝ) (o : Bool → ℝ), (∀ j, ψ j (o j) = T j) → ∀ j x w,
      ι (Q j (x, w)) ∈ ι '' I T ↔ w = 0 ∧ cond (bif j then !b else b) (o j ≤ x) (x ≤ o j) := by
    intro T o ho j x w
    rw [hι.injective.mem_set_image]
    have hT : ∀ j, T j ∈ Ioo (l j) (r j) := fun j =>
      ho j ▸ hIcc j ⟨(hψI j _).1.le, (hψI j _).2.le⟩
    have key := hray T hT j (ψ j x) (hIcc j ⟨(hψI j x).1.le, (hψI j x).2.le⟩)
    rw [← ho j, cond_le_iff (hψm j)] at key
    refine ⟨fun hm => ?_, fun ⟨hw, hc⟩ => ?_⟩
    · obtain rfl := (hQalpha j x w i₀ (hIalpha T hm)).1
      exact ⟨rfl, key.1 (hQ0 j x ▸ hm)⟩
    · subst hw
      exact (hQ0 j x).symm ▸ key.2 hc
  have hφbox : ∀ j, ι '' (φ '' Ioo (L j) (R j)) ⊆ range (ι ∘ Q j) := by
    rintro j _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (hψr j).symm ▸ hu
    exact ⟨(x, 0), congrArg ι (hQ0 j x)⟩
  have hKK : ∀ T T', (∀ j, T j ∈ Ioo (L j) (R j)) → (∀ j, T' j ∈ Ioo (L j) (R j)) →
      ι '' I T \ (range (ι ∘ Q false) ∪ range (ι ∘ Q true)) ⊆ ι '' I T' := by
    rintro T T' hT hT' _ ⟨⟨z, hz, rfl⟩, hoff⟩
    refine mem_image_of_mem ι (hIdiff T T' hT hT' ⟨hz, fun hm => hoff ?_⟩)
    exact hm.imp (fun hm => hφbox false (mem_image_of_mem ι hm))
      fun hm => hφbox true (mem_image_of_mem ι hm)
  refine hdia.move_crosscut (a' := update a i₀ (ι ∘ g)) (fun i => ?_)
    (hι.comp (K.disc_isEmbedding c)) (by rintro _ ⟨z, rfl⟩; exact hsub _)
    (B := fun j => ι ∘ Q j) (fun j => hι.comp (hQ j)) (fun j => by rintro _ ⟨z, rfl⟩; exact hsub _)
    ?_ (fun j x w hw => hopen ▸ mem_image_of_mem ι (hQhigh j x w hw))
    (fun j x => image_comp ι (K.disc c) _ ▸ mem_image_of_mem ι (hQaxis j x))
    (fun j x w hw ⟨z, hz⟩ => hQoff j x w hw ⟨z, hι.injective hz⟩)
    i₀ (v := ι '' (γ c '' Icc 0 1)) (v' := ι '' (δ '' Icc 0 1)) (K := ι '' I P) (K' := ι '' I P')
    p q (fun j => bif j then !b else b) ?_ ?_ ?_ ?_ ?_ ?_ (hKdisj P) (hKdisj P')
    (hKray P p hp) (hKray P' q hq) ?_ fun i hi => ?_
  · by_cases hi : i = i₀
    · subst hi
      rw [update_self]
      exact hι.comp (hgc.isClosedEmbedding hgi).isEmbedding
    · rw [update_of_ne hi]
      exact hdia.lower_isEmbedding i
  · simp only [range_comp]
    rw [disjoint_image_iff hι.injective, Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', e⟩
    obtain ⟨-, n, hn⟩ := F.eq_of_band_eq e
    have e' : φ (ψ true z'.1) = φ (ψ false z.1) := by
      show F.band true i₀ (_, 0) = F.band true i₀ (_, 0)
      rw [hn, F.band_add_int]
    have := hIcc false ⟨(hψI false z.1).1.le, (hψI false z.1).2.le⟩
    have := hIcc true ⟨(hψI true z'.1).1.le, (hψI true z'.1).2.le⟩
    simp only [mem_Ioo] at *
    have := eq_of_eq_of_lt hper e' (by linarith) (by linarith)
    linarith
  · simp only [comp_apply, hBp, cond_false, cond_true]
    exact (harc (hγ c)).1
  · simp only [comp_apply, hBq, cond_false, cond_true]
    exact (harc hδ).1
  · rw [hopen]
    simp only [comp_apply, hBp, cond_false, cond_true]
    exact (harc (hγ c)).2
  · rw [hopen]
    simp only [comp_apply, hBq, cond_false, cond_true]
    exact (harc hδ).2
  · rw [ha, hres γ P hPm hPe, image_union, union_comm]
  · rw [update_self, range_comp, hgr, image_union, union_comm]
  · exact Subset.antisymm
      (fun z hz => ⟨hKK P' P (fun j => (hLR j).2.2.2) (fun j => (hLR j).2.2.1) hz, hz.2⟩)
      fun z hz => ⟨hKK P P' (fun j => (hLR j).2.2.1) (fun j => (hLR j).2.2.2) hz, hz.2⟩
  · refine ⟨by rw [update_of_ne hi], ?_⟩
    rw [ha, range_comp ι (Q false), range_comp ι (Q true), range_comp ι (K.disc c), ← image_union,
      ← image_union, disjoint_image_iff hι.injective]
    refine Disjoint.mono_left (K.resolved_subset hγ S s i) (Set.disjoint_left.2 ?_)
    rintro z (hz | hz)
    · rintro (hm | hm | hm)
      · obtain ⟨j, hj⟩ := K.exists_side_of_mem_closure (K.range_disc c ▸ hm)
          (mem_iUnion.2 ⟨i, hz⟩)
        obtain ⟨u, -, rfl⟩ := (hside j).2.2.1 ▸ hj
        exact hi (K.eq_of_mem_alpha hz (F.core_mem_circle true i₀ _))
      all_goals
        obtain ⟨⟨x, w⟩, rfl⟩ := hm
        exact hi (hQalpha _ x w i hz).2
    · obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz
      have hdc : d ≠ c := fun e => hi (hd ▸ e ▸ rfl)
      rintro (hm | hm | hm)
      · exact K.dartRegion_corner_ne hdc (eq_of_mem_regionSet hzd
          (hclosed _ hm (regionSet_subset_complement _ hzd)))
      all_goals
        obtain ⟨⟨x, w⟩, rfl⟩ := hm
        exact hQsquare _ x w d hdc hzd

/-- The changes by other crosscuts of the same squares are Heegaard diagrams too. -/
theorem isDiagram_of_cuts {ξ : X → ℝ → H.surface} (hξc : ∀ c, ContinuousOn (ξ c) (Icc 0 1))
    (hξi : ∀ c, InjOn (ξ c) (Icc 0 1))
    (h0 : ∀ c, ξ c 0 ∈ K.frame.edgeArc true (K.corner c) \ (ownSystem H H.curves).crossings)
    (h1 : ∀ c, ξ c 1 ∈ K.frame.edgeArc true (K.frame.edgeStep false (K.corner c)) \
      (ownSystem H H.curves).crossings)
    (hin : ∀ c, ∀ t ∈ Ioo (0 : ℝ) 1, ξ c t ∈
      (ownSystem H H.curves).regionSet (dartRegion K.frame.isTransverse (K.corner c)))
    (h : K.IsDiagram K.cut β S s ι H₁ H₂) : K.IsDiagram ξ β S s ι H₁ H₂ := by
  classical
  have hξ : ∀ c, K.IsCrosscut c (ξ c) := fun c =>
    ⟨hξc c, hξi c, Bool.rec (h0 c) (h1 c), hin c⟩
  have hcut : ∀ c, K.IsCrosscut c (K.cut c) := fun c =>
    ⟨K.cut_continuousOn c, K.cut_injOn c, Bool.rec (K.cut_zero c) (K.cut_one c), K.cut_inner c⟩
  have key : ∀ T : Finset X,
      K.IsDiagram (fun d => if d ∈ T then ξ d else K.cut d) β S s ι H₁ H₂ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using h
    | @insert c T hc ih =>
      have := K.isDiagram_update
        (fun d => by by_cases hd : d ∈ T <;> simp [hd, hξ d, hcut d]) (hξ c) ih
      convert this using 2
      rename_i d
      by_cases hd : d = c
      · subst hd; simp
      · simp [hd]
  obtain ⟨hι, hιr, a, b, hdia, ha, hb⟩ := key S
  refine ⟨hι, hιr, a, b, hdia, fun i => ?_, hb⟩
  rw [ha]
  refine congrArg _ (Set.ext fun p => or_congr_right (exists_congr fun d =>
    and_congr_right fun hd => ?_))
  simp only [if_pos hd]

end CutSquares

end FloerAnalysis.BDC

end
