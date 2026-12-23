/-
The rim of a section in thin position.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Position
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Cells
import Canon.Lemmas.SkeinStructure.Guts.ChordSections

/-!
# The sections on the rim

In thin position the straightened components of a section are cells of chords, so they are convex
and two of them do not alternate on the rim.  A chord has at most one end on an edge and changes
its side there, so a component meets an edge in an interval of positive length, inside the
submanifold between the ends.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.mem_component_of_straight_mem_segment`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.component_eq_of_alternate`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.ordConnected_component_edge`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_lt_mem_component`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.slab_mem_interior_of_between`
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}
  (T : D.ThinPosition C)
include T

/-- The side of a straightened point with respect to a chord of the frontier. -/
private def chordSide (i : Fin m) (k : T.chords.frontierChords i) (z : ℂ) : ℝ :=
  chordMap (T.chords.endA i k.1) (T.chords.endB i k.1) z

private theorem finite_frontierChords (i : Fin m) : Finite (T.chords.frontierChords i) :=
  Finite.of_injective (fun k => k.1.1) fun _ _ h => Subtype.ext (Subtype.ext h)

private theorem norm_end_frontier (i : Fin m) (k : T.chords.frontierChords i) :
    ‖T.chords.endA i k.1‖ = 1 ∧ ‖T.chords.endB i k.1‖ = 1 ∧
      T.chords.endA i k.1 ≠ T.chords.endB i k.1 :=
  T.chords.norm_end k.1

private theorem disjoint_segment (i : Fin m) : Pairwise fun k l : T.chords.frontierChords i =>
    Disjoint (segment ℝ (T.chords.endA i k.1) (T.chords.endB i k.1))
      (segment ℝ (T.chords.endA i l.1) (T.chords.endB i l.1)) := by
  intro k l hkl
  refine disjoint_left.2 fun z hz hz' => ?_
  have key : ∀ k : T.chords.frontierChords i,
      z ∈ segment ℝ (T.chords.endA i k.1) (T.chords.endB i k.1) →
      ∃ hzb : z ∈ closedBall (0 : ℂ) 1,
        (T.chords.straight i).symm ⟨z, hzb⟩ ∈ range (T.chords.chord k.1.1) := fun k hk => by
    obtain ⟨hA, hB, hne⟩ := T.norm_end_frontier i k
    obtain ⟨hzb, h0⟩ := (setOf_chordMap_eq_zero hA hB hne).symm.subset hk
    exact ⟨hzb, (T.chords.mem_chord_iff k.1 _).2 (by rw [Homeomorph.apply_symm_apply]; exact h0)⟩
  obtain ⟨_, h⟩ := key k hz
  obtain ⟨_, h'⟩ := key l hz'
  exact disjoint_left.1 (T.chords.disjoint_chord (fun e => hkl (Subtype.ext (Subtype.ext e)))
    (k.1.2.trans l.1.2.symm)) h h'

/-- A point of the section is in the interior of the submanifold or over a chord. -/
private theorem slab_mem_interior_iff (i : Fin m) (v : closedBall (0 : ℂ) 1) :
    D.slab i (v, 0) ∈ interior C ↔ v ∈ interior (D.middleTrace C i) := by
  refine ⟨fun h => interior_maximal (s := D.middleTrace C i)
    (t := (fun w => D.slab i (w, 0)) ⁻¹' interior C)
    (fun w hw => (interior_subset hw :)) (isOpen_interior.preimage
      ((D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))) h,
    fun h => Chords.slab_mem_interior T.slab_mem_iff h (by norm_num)⟩

private theorem isClosed_section (i : Fin m) : IsClosed (D.middleTrace C i) :=
  Chords.isClosed_middleTrace T.isNormal.isFibred.2.1 i

/-- The frontier of the straightened section is made of the segments. -/
private theorem frontier_straight_section (i : Fin m) :
    frontier (T.chords.straight i '' D.middleTrace C i) =
      {z : closedBall (0 : ℂ) 1 | ∃ k : T.chords.frontierChords i,
        chordMap (T.chords.endA i k.1) (T.chords.endB i k.1) z = 0} := by
  rw [← Homeomorph.image_frontier]
  ext z
  obtain ⟨v, rfl⟩ := (T.chords.straight i).surjective z
  rw [(T.chords.straight i).injective.mem_set_image, mem_ofPred_eq]
  have hiff : v ∈ frontier (D.middleTrace C i) ↔ D.slab i (v, 0) ∈ frontier C := by
    rw [frontier, frontier, Set.mem_sdiff, Set.mem_sdiff, (T.isClosed_section i).closure_eq,
      T.isNormal.isFibred.1.closure_eq, T.slab_mem_interior_iff]
    rfl
  rw [hiff, T.chords.slab_mem_frontier_iff isClosed_empty (disjoint_empty _) (by norm_num)]
  simp only [Subtype.exists, exists_prop]

private theorem straight_section_subset_closure (i : Fin m) :
    T.chords.straight i '' D.middleTrace C i ⊆
      closure (interior (T.chords.straight i '' D.middleTrace C i)) := by
  rw [← Homeomorph.image_interior, ← Homeomorph.image_closure]
  exact image_mono
    (Chords.subset_closure_interior_middleTrace T.isNormal.isFibred.2.1 T.slab_mem_iff i)

private theorem mem_component_straight_iff {i : Fin m} {x v : closedBall (0 : ℂ) 1}
    (hx : x ∈ D.middleTrace C i) :
    T.chords.straight i v ∈ connectedComponentIn (T.chords.straight i '' D.middleTrace C i)
        (T.chords.straight i x) ↔ v ∈ connectedComponentIn (D.middleTrace C i) x := by
  rw [← Homeomorph.image_connectedComponentIn _ hx,
    (T.chords.straight i).injective.mem_set_image]

/-- A component of the straightened section is the cell of one point. -/
private theorem exists_cell {i : Fin m} {z x : closedBall (0 : ℂ) 1}
    (hx : x ∈ connectedComponentIn (D.middleTrace C i) z) :
    ∃ a : ℂ, (∀ k, T.chordSide i k a ≠ 0) ∧
      (∀ v, v ∈ connectedComponentIn (D.middleTrace C i) z ↔
        ∀ k, 0 ≤ T.chordSide i k a * T.chordSide i k (T.chords.straight i v)) ∧
      ∀ v, (∀ k, 0 < T.chordSide i k a * T.chordSide i k (T.chords.straight i v)) →
        D.slab i (v, 0) ∈ interior C := by
  have := T.finite_frontierChords i
  have hxT := connectedComponentIn_subset _ _ hx
  have hTc : IsClosed (T.chords.straight i '' D.middleTrace C i) :=
    (T.chords.straight i).isClosed_image.2 (T.isClosed_section i)
  have hfr := T.frontier_straight_section i
  obtain ⟨a, ha, hxa⟩ := exists_mem_chordCell (T.straight_section_subset_closure i) hfr
    (mem_image_of_mem (T.chords.straight i) hxT)
  refine ⟨a, fun k => chordMap_ne_zero_of_mem_interior hfr ha k, fun v => ⟨fun hv k => ?_,
    fun hv => ?_⟩, fun v hv => ?_⟩
  · rw [connectedComponentIn_eq hx, ← T.mem_component_straight_iff hxT] at hv
    exact (connectedComponentIn_subset_chordCell (T.norm_end_frontier i) (T.disjoint_segment i)
      hTc (T.straight_section_subset_closure i) hfr (mem_image_of_mem _ hxT) ha hxa hv).2 k
  · rw [connectedComponentIn_eq hx, ← T.mem_component_straight_iff hxT]
    refine IsPreconnected.subset_connectedComponentIn
      (s := Subtype.val ⁻¹' chordCell (fun k : T.chords.frontierChords i => T.chords.endA i k.1)
        (fun k => T.chords.endB i k.1) a) ?_ hxa (fun w hw => mem_of_mem_chordCell hTc hfr ha hw)
      ⟨(T.chords.straight i v).2, hv⟩
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe]
    exact ((convex_closedBall 0 1).inter (convex_chordCell _ _ _)).isPreconnected
  · have h := mem_interior_of_sameSide hTc hfr ha hv
    rw [← Homeomorph.image_interior, (T.chords.straight i).injective.mem_set_image] at h
    exact (T.slab_mem_interior_iff i v).2 h

/-- A chord of the frontier changes its side at most once on an edge, inside it. -/
private theorem chordSide_edge (i : Fin m) (j : Fin (D.sides i))
    (k : T.chords.frontierChords i) :
    (∀ ψ ∈ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i),
        T.chordSide i k (Circle.exp ψ) ≠ 0) ∨
      ∃ α ∈ Ioo (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i),
        T.chordSide i k (Circle.exp α) = 0 ∧ ∃ sg : ℝ,
        ∀ ψ ∈ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i), ψ ≠ α →
          0 < sg * (ψ - α) * T.chordSide i k (Circle.exp ψ) := by
  refine or_iff_not_imp_left.2 fun h => ?_
  simp only [not_forall, not_not] at h
  obtain ⟨α, hα, h0⟩ := h
  obtain ⟨⟨l, rfl⟩, hl⟩ := k
  have hk : D.sides (T.chords.disc l) ≠ 0 := j.pos.ne'
  have hn : (0 : ℝ) < D.sides (T.chords.disc l) := Nat.cast_pos.2 j.pos
  -- the point is one end
  obtain ⟨u, hu⟩ : rimPoint α ∈ range (T.chords.chord l) := by
    refine (T.chords.mem_chord_iff ⟨l, rfl⟩ _).2 ?_
    rw [T.chords.straight_rim _ _ (Circle.norm_coe _)]
    exact h0
  have huend : u = 0 ∨ u = 1 := (T.chords.norm_chord l u).1 (by rw [hu]; exact Circle.norm_coe _)
  have hedge : ∀ v, v = 0 ∨ v = 1 → T.chords.chord l v ∈ D.edges (T.chords.disc l) := fun v hv =>
    ⟨(T.chords.norm_chord l v).2 hv, (T.chords.im_pos l v hv).le⟩
  have hαo : α ∈ Ioo (π * (2 * ((j : ℕ) : ℝ)) / D.sides (T.chords.disc l))
      (π * (2 * ((j : ℕ) : ℝ) + 1) / D.sides (T.chords.disc l)) := by
    have him := T.chords.im_pos l u huend
    rw [hu] at him
    have hne : ∀ q : ℕ, α ≠ π * q / D.sides (T.chords.disc l) := fun q hq => by
      refine him.ne' ?_
      simp only [rimPoint]
      rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, hq, mul_div_cancel₀ _ hn.ne', mul_comm]
      exact Real.sin_nat_mul_pi q
    refine ⟨hα.1.lt_of_ne' ?_, hα.2.lt_of_ne ?_⟩
    · simpa using hne (2 * j)
    · simpa using hne (2 * j + 1)
  -- the other end, counted from the edge
  have hαj : T.chords.chord l u ∈ D.edgeArc (T.chords.disc l) j := ⟨α, hα, hu.symm⟩
  have hoff : T.chords.chord l (unitInterval.symm u) ∉ D.edgeArc (T.chords.disc l) j := fun h => by
    obtain ⟨j₀, h₀, hcomp, -⟩ := exists_face_side_eq_edgeFace (hedge 0 (Or.inl rfl)) hk
    have hj : j₀ = j := by
      rcases huend with rfl | rfl
      · exact eq_of_mem_edgeArc h₀ hαj
      · rw [unitInterval.symm_one] at h
        exact eq_of_mem_edgeArc h₀ h
    refine T.chords.notMem_component l (hcomp.symm ▸ hj.symm ▸ ?_)
    rcases huend with rfl | rfl
    · rwa [unitInterval.symm_zero] at h
    · exact hαj
  have hsymm : unitInterval.symm u = 0 ∨ unitInterval.symm u = 1 := by
    rcases huend with rfl | rfl <;> simp
  obtain ⟨θ, -, hθ⟩ := exists_mem_edgeArc (hedge _ hsymm) hk |>.choose_spec
  set A := π * (2 * ((j : ℕ) : ℝ)) / D.sides (T.chords.disc l) with hA
  set B := π * (2 * ((j : ℕ) : ℝ) + 1) / D.sides (T.chords.disc l) with hB
  set β := toIcoMod Real.two_pi_pos A θ with hβdef
  have hβI : β ∈ Ico A (A + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos A θ
  have hβe : rimPoint β = T.chords.chord l (unitInterval.symm u) := by
    rw [← hθ, hβdef, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    refine Subtype.ext ?_
    show (Circle.exp (θ - _) : ℂ) = Circle.exp θ
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  have hBβ : B < β := by
    by_contra! hle
    exact hoff ⟨β, ⟨hβI.1, hle⟩, hβe⟩
  have hsign : ∀ ψ ∈ Icc A B, ψ ≠ α →
      0 < -(ψ - α) * chordMap (Circle.exp α) (Circle.exp β) (Circle.exp ψ) := fun ψ hψ hne => by
    rw [chordMap_exp]
    have h1 : 0 < Real.sin ((β - α) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hαo.2]) (by linarith [hαo.1, hβI.2])
    have h3 : Real.sin ((ψ - β) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hψ.2]) (by linarith [hψ.1, hβI.2])
    have h2 : 0 < (ψ - α) * Real.sin ((ψ - α) / 2) := by
      rcases hne.lt_or_gt with hlt | hgt
      · exact mul_pos_of_neg_of_neg (by linarith) (Real.sin_neg_of_neg_of_neg_pi_lt
          (by linarith) (by linarith [hψ.1, hαo.2, hBβ, hβI.2]))
      · exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [hψ.2, hαo.1, hBβ, hβI.2]))
    nlinarith [mul_pos (mul_pos h1 h2) (neg_pos.2 h3)]
  refine ⟨α, hαo, h0, ?_⟩
  have hu' : (T.chords.chord l u : ℂ) = Circle.exp α := congrArg Subtype.val hu
  have hv' : (T.chords.chord l (unitInterval.symm u) : ℂ) = Circle.exp β :=
    congrArg Subtype.val hβe.symm
  rcases huend with rfl | rfl
  · rw [unitInterval.symm_zero] at hv'
    refine ⟨-1, fun ψ hψ hne => ?_⟩
    rw [neg_one_mul, chordSide, Chords.endA, Chords.endB, hu', hv']
    exact hsign ψ hψ hne
  · rw [unitInterval.symm_one] at hv'
    refine ⟨1, fun ψ hψ hne => ?_⟩
    rw [one_mul, chordSide, Chords.endA, Chords.endB, hu', hv', chordMap_swap]
    have := hsign ψ hψ hne
    linarith

private theorem continuous_chordSide_exp (i : Fin m) (k : T.chords.frontierChords i) :
    Continuous fun ψ : ℝ => T.chordSide i k (Circle.exp ψ) :=
  (continuous_chordMap _ _).comp (continuous_subtype_val.comp Circle.exp.continuous)

/-- Strictly between two points of a cell on an edge the side is that of the cell. -/
private theorem chordSide_pos_of_between {i : Fin m} {j : Fin (D.sides i)}
    (k : T.chords.frontierChords i) {c θ φ θ' : ℝ} (hc : c ≠ 0)
    (h : {θ, θ'} ⊆ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i))
    (hlt : θ < φ) (hlt' : φ < θ') (h1 : 0 ≤ c * T.chordSide i k (Circle.exp θ))
    (h2 : 0 ≤ c * T.chordSide i k (Circle.exp θ')) :
    0 < c * T.chordSide i k (Circle.exp φ) := by
  obtain ⟨hθ, hθ'⟩ := insert_subset_iff.1 h
  rw [singleton_subset_iff] at hθ'
  have hφ : φ ∈ Icc θ θ' := ⟨hlt.le, hlt'.le⟩
  rcases T.chordSide_edge i j k with hne | ⟨α, -, -, sg, hsg⟩
  · by_contra! hle
    obtain ⟨ψ, hψ, h0⟩ := intermediate_value_Icc' hlt.le
      (continuous_const.mul (T.continuous_chordSide_exp i k)).continuousOn
      (show (0 : ℝ) ∈ Icc (c * T.chordSide i k (Circle.exp φ)) _ from ⟨hle, h1⟩)
    exact hne ψ ⟨hθ.1.trans hψ.1, hψ.2.trans (hlt'.le.trans hθ'.2)⟩
      ((mul_eq_zero.1 h0).resolve_left hc)
  · set f := fun ψ : ℝ => T.chordSide i k (Circle.exp ψ)
    have key : ∀ ψ ∈ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i),
        0 ≤ c * f ψ → ψ ≠ α → 0 < c * sg * (ψ - α) := fun ψ hψ hnn hne => by
      have hp := hsg ψ hψ hne
      have hf : f ψ ≠ 0 := fun e => by
        simp only [f] at e
        rw [e, mul_zero] at hp
        exact lt_irrefl 0 hp
      have hcf := hnn.lt_of_ne (mul_ne_zero hc hf).symm
      have := mul_pos hcf hp
      have h2 := mul_self_pos.2 hf
      by_contra! hle
      have e : c * f ψ * (sg * (ψ - α) * f ψ) = c * sg * (ψ - α) * (f ψ * f ψ) := by ring
      exact this.not_ge (e ▸ mul_nonpos_of_nonpos_of_nonneg hle h2.le)
    have hφα : φ ≠ α := fun e => by
      have k1 := key θ hθ h1 (e ▸ hlt.ne)
      have k2 := key θ' hθ' h2 (e ▸ hlt'.ne')
      nlinarith
    have hp := hsg φ ⟨hθ.1.trans hlt.le, hlt'.le.trans hθ'.2⟩ hφα
    have hcs : 0 < c * sg * (φ - α) := by
      rcases hφα.lt_or_gt with hg | hg
      · have k1 := key θ hθ h1 (hlt.trans hg).ne
        nlinarith
      · have k2 := key θ' hθ' h2 (hg.trans hlt').ne'
        nlinarith
    have h2' : 0 < sg * (φ - α) * (sg * (φ - α)) := mul_self_pos.2 fun e => by
      rw [e, zero_mul] at hp
      exact lt_irrefl 0 hp
    by_contra! hle
    have := mul_pos hcs hp
    have e : c * sg * (φ - α) * (sg * (φ - α) * f φ) = c * f φ * (sg * (φ - α) * (sg * (φ - α))) := by
      ring
    exact this.not_ge (e ▸ mul_nonpos_of_nonpos_of_nonneg hle h2'.le)

/-- A straightened point of the rim stays put. -/
private theorem straight_rimPoint (i : Fin m) (ψ : ℝ) :
    (T.chords.straight i (rimPoint ψ) : ℂ) = Circle.exp ψ :=
  congrArg Subtype.val (T.chords.straight_rim i (rimPoint ψ) (Circle.norm_coe _))

/-- **A straightened component is convex**, and inside between inner points. -/
theorem mem_component_of_straight_mem_segment 
    {i : Fin m} {z x y v : closedBall (0 : ℂ) 1}
    (hx : x ∈ connectedComponentIn (D.middleTrace C i) z)
    (hy : y ∈ connectedComponentIn (D.middleTrace C i) z)
    (hv : (T.chords.straight i v : ℂ) ∈
      segment ℝ (T.chords.straight i x : ℂ) (T.chords.straight i y)) :
    v ∈ connectedComponentIn (D.middleTrace C i) z ∧
      (x ∉ D.middleTrace (frontier C) i → y ∉ D.middleTrace (frontier C) i →
        D.slab i (v, 0) ∈ interior C) := by
  have := T.finite_frontierChords i
  have hxT := connectedComponentIn_subset _ _ hx
  rw [connectedComponentIn_eq hx] at hy ⊢
  have hfr := T.frontier_straight_section i
  obtain ⟨hcomp, hint⟩ := segment_subset_of_mem_component (T.norm_end_frontier i)
    (T.disjoint_segment i) ((T.chords.straight i).isClosed_image.2 (T.isClosed_section i))
    (T.straight_section_subset_closure i) hfr (mem_image_of_mem (T.chords.straight i) hxT)
    ((T.mem_component_straight_iff hxT).2 hy) hv
  refine ⟨(T.mem_component_straight_iff hxT).1 hcomp, fun hxf hyf => ?_⟩
  have hoff : ∀ w, w ∉ D.middleTrace (frontier C) i →
      T.chords.straight i w ∉ frontier (T.chords.straight i '' D.middleTrace C i) := fun w hw h => by
    rw [hfr] at h
    obtain ⟨k, hk⟩ := h
    exact hw ((T.chords.slab_mem_frontier_iff isClosed_empty (disjoint_empty _) (by norm_num)).2
      ⟨k.1, k.2, hk⟩)
  have h := hint (hoff x hxf) (hoff y hyf)
  rw [← Homeomorph.image_interior, (T.chords.straight i).injective.mem_set_image] at h
  exact (T.slab_mem_interior_iff i v).2 h

/-- **Two components do not alternate on the rim.** -/
theorem component_eq_of_alternate {i : Fin m}
    {z z' : closedBall (0 : ℂ) 1} {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < a + 2 * π) (ha : rimPoint a ∈ connectedComponentIn (D.middleTrace C i) z)
    (hc : rimPoint c ∈ connectedComponentIn (D.middleTrace C i) z)
    (hb : rimPoint b ∈ connectedComponentIn (D.middleTrace C i) z')
    (hd' : rimPoint d ∈ connectedComponentIn (D.middleTrace C i) z') :
    connectedComponentIn (D.middleTrace C i) z = connectedComponentIn (D.middleTrace C i) z' := by
  obtain ⟨q, hq1, hq2⟩ := segment_inter_nonempty hab hbc hcd hd
  have hqb : q ∈ closedBall (0 : ℂ) 1 := (convex_closedBall 0 1).segment_subset
    (rimPoint a).2 (rimPoint c).2 hq1
  set v := (T.chords.straight i).symm ⟨q, hqb⟩
  have hvq : (T.chords.straight i v : ℂ) = q := by simp [v]
  have h1 := (T.mem_component_of_straight_mem_segment ha hc (v := v)
    (by rwa [hvq, T.straight_rimPoint, T.straight_rimPoint])).1
  have h2 := (T.mem_component_of_straight_mem_segment hb hd' (v := v)
    (by rwa [hvq, T.straight_rimPoint, T.straight_rimPoint])).1
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

/-- **A component meets an edge in an interval.** -/
theorem ordConnected_component_edge (i : Fin m) (j : Fin (D.sides i))
    (z : closedBall (0 : ℂ) 1) :
    {θ ∈ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i) |
      rimPoint θ ∈ connectedComponentIn (D.middleTrace C i) z}.OrdConnected := by
  refine ⟨fun θ hθ θ' hθ' φ hφ => ⟨⟨hθ.1.1.trans hφ.1, hφ.2.trans hθ'.1.2⟩, ?_⟩⟩
  rcases hφ.1.eq_or_lt with rfl | hlt
  · exact hθ.2
  rcases hφ.2.eq_or_lt with rfl | hlt'
  · exact hθ'.2
  obtain ⟨a, ha, hmem, -⟩ := T.exists_cell hθ.2
  refine (hmem _).2 fun k => ?_
  rw [T.straight_rimPoint]
  have h1 := (hmem _).1 hθ.2 k
  have h2 := (hmem _).1 hθ'.2 k
  rw [T.straight_rimPoint] at h1 h2
  exact (T.chordSide_pos_of_between k (ha k)
    (insert_subset hθ.1 (singleton_subset_iff.2 hθ'.1)) hlt hlt' h1 h2).le

/-- **A component meeting an edge holds two of its points.** -/
theorem exists_lt_mem_component {i : Fin m} {j : Fin (D.sides i)}
    {z : closedBall (0 : ℂ) 1} (hj : j ∈ D.meetingEdges C i z) :
    ∃ θ θ', π * (2 * (j : ℕ)) / D.sides i ≤ θ ∧ θ < θ' ∧
      θ' ≤ π * (2 * (j : ℕ) + 1) / D.sides i ∧
      rimPoint θ ∈ connectedComponentIn (D.middleTrace C i) z ∧
      rimPoint θ' ∈ connectedComponentIn (D.middleTrace C i) z := by
  classical
  have := T.finite_frontierChords i
  obtain ⟨_, hx, θ, hθ, rfl⟩ := hj
  obtain ⟨a, ha, hmem, -⟩ := T.exists_cell hx
  set A := π * (2 * ((j : ℕ) : ℝ)) / D.sides i
  set B := π * (2 * ((j : ℕ) : ℝ) + 1) / D.sides i
  have hAB : A < B := by
    have hn : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
    exact (div_lt_div_iff_of_pos_right hn).2 (by linarith [Real.pi_pos])
  let g : T.chords.frontierChords i → ℝ → ℝ := fun k ψ =>
    T.chordSide i k a * T.chordSide i k (Circle.exp ψ)
  have hg : ∀ k, 0 ≤ g k θ := fun k => by
    have h := (hmem _).1 hx k
    rwa [T.straight_rimPoint] at h
  -- near the point only the chord through it matters
  have hev : ∀ᶠ ψ in 𝓝 θ, ∀ k, g k θ ≠ 0 → 0 < g k ψ := eventually_all.2 fun k => by
    by_cases h0 : g k θ = 0
    · exact Eventually.of_forall fun ψ h => absurd h0 h
    · exact ((continuous_const.mul (T.continuous_chordSide_exp i k)).continuousAt.eventually_const_lt
        ((hg k).lt_of_ne (Ne.symm h0))).mono fun ψ h _ => h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have huniq : ∀ k l, g k θ = 0 → g l θ = 0 → k = l := fun k l hk hl => by
    by_contra hne
    have hin : ∀ k, g k θ = 0 →
        (Circle.exp θ : ℂ) ∈ segment ℝ (T.chords.endA i k.1) (T.chords.endB i k.1) := fun k hk => by
      obtain ⟨hA, hB, hne⟩ := T.norm_end_frontier i k
      exact (setOf_chordMap_eq_zero hA hB hne).subset
        ⟨(rimPoint θ).2, (mul_eq_zero.1 hk).resolve_left (ha k)⟩
    exact disjoint_left.1 (T.disjoint_segment i hne) (hin k hk) (hin l hl)
  suffices h : ∃ ψ ∈ Icc A B, ψ ≠ θ ∧ ∀ k, 0 ≤ g k ψ by
    obtain ⟨ψ, hψ, hne, hpos⟩ := h
    have hψc : rimPoint ψ ∈ connectedComponentIn (D.middleTrace C i) z :=
      (hmem _).2 fun k => by rw [T.straight_rimPoint]; exact hpos k
    rcases hne.lt_or_gt with h | h
    · exact ⟨ψ, θ, hψ.1, h, hθ.2, hψc, hx⟩
    · exact ⟨θ, ψ, hθ.1, h, hψ.2, hx, hψc⟩
  by_cases hzero : ∃ k, g k θ = 0
  · obtain ⟨k, hk⟩ := hzero
    have hk0 : T.chordSide i k (Circle.exp θ) = 0 := (mul_eq_zero.1 hk).resolve_left (ha k)
    rcases T.chordSide_edge i j k with hne | ⟨α, hα, -, sg, hsg⟩
    · exact absurd hk0 (hne θ hθ)
    have hθα : θ = α := by
      by_contra hne
      have := hsg θ hθ hne
      rw [hk0, mul_zero] at this
      exact lt_irrefl 0 this
    subst hθα
    set δ := min (ε / 2) (min (θ - A) (B - θ))
    have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (sub_pos.2 hα.1) (sub_pos.2 hα.2))
    have hδA : δ ≤ θ - A := (min_le_right _ _).trans (min_le_left _ _)
    have hδB : δ ≤ B - θ := (min_le_right _ _).trans (min_le_right _ _)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨e, he, hes⟩ : ∃ e : ℝ, (e = δ ∨ e = -δ) ∧ 0 ≤ T.chordSide i k a * (sg * e) := by
      rcases le_or_gt 0 (T.chordSide i k a * sg) with h | h
      · exact ⟨δ, Or.inl rfl, by nlinarith⟩
      · exact ⟨-δ, Or.inr rfl, by nlinarith⟩
    have hψ : θ + e ∈ Icc A B := by rcases he with rfl | rfl <;> constructor <;> linarith
    have hne : θ + e ≠ θ := by rcases he with rfl | rfl <;> intro h <;> linarith
    refine ⟨θ + e, hψ, hne, fun l => ?_⟩
    rcases eq_or_ne l k with rfl | hl
    · have hp := hsg _ hψ hne
      rw [add_sub_cancel_left] at hp
      by_contra! hlt
      have := mul_neg_of_neg_of_pos hlt (mul_self_pos.2 (show sg * e ≠ 0 from fun h => by
        rw [h, zero_mul] at hp
        exact lt_irrefl 0 hp))
      have h' := mul_nonneg hes hp.le
      simp only [g] at this
      nlinarith
    · refine (hball ?_ l fun h => hl (huniq l k h hk)).le
      rcases he with rfl | rfl <;> simp [abs_of_pos hδ, hδε]
  · simp only [not_exists] at hzero
    set δ := min (ε / 2) ((B - A) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hδB : δ ≤ (B - A) / 2 := min_le_right _ _
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨e, he, hψ⟩ : ∃ e : ℝ, (e = δ ∨ e = -δ) ∧ θ + e ∈ Icc A B := by
      rcases le_or_gt (θ + δ) B with h | h
      · exact ⟨δ, Or.inl rfl, by linarith [hθ.1], h⟩
      · exact ⟨-δ, Or.inr rfl, by linarith, by linarith [hθ.2]⟩
    refine ⟨θ + e, hψ, by rcases he with rfl | rfl <;> intro h <;> linarith,
      fun k => (hball ?_ k (hzero k)).le⟩
    rcases he with rfl | rfl <;> simp [abs_of_pos hδ, hδε]

/-- **Between two points of a component on an edge the submanifold is reached inside.** -/
theorem slab_mem_interior_of_between
    {i : Fin m} {j : Fin (D.sides i)} {z : closedBall (0 : ℂ) 1} {θ φ θ' : ℝ}
    (h : {θ, θ'} ⊆ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i))
    (hlt : θ < φ) (hlt' : φ < θ')
    (hθ : rimPoint θ ∈ connectedComponentIn (D.middleTrace C i) z)
    (hθ' : rimPoint θ' ∈ connectedComponentIn (D.middleTrace C i) z) :
    D.slab i (rimPoint φ, 0) ∈ interior C := by
  obtain ⟨a, ha, hmem, hint⟩ := T.exists_cell hθ
  refine hint _ fun k => ?_
  rw [T.straight_rimPoint]
  have h1 := (hmem _).1 hθ k
  have h2 := (hmem _).1 hθ' k
  rw [T.straight_rimPoint] at h1 h2
  exact T.chordSide_pos_of_between k (ha k) h hlt hlt' h1 h2

end SkeinStructure.Guts.DiscSystem.ThinPosition

end
