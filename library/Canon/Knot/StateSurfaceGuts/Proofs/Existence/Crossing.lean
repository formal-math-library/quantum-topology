/-
Crossing chords have one partner side.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.CrossingSpans
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Planarity of the balls of a disc system

The sides of the discs and the faces of a ball lie on its sphere, by invariance of domain.  So two
chords of one disc that cross cannot continue on one side to two different sides, nor to two
chords that do not cross: the connections would cross outside the disc on the sphere.

## Main results

* `SkeinStructure.Guts.DiscSystem.norm_eq_one_of_slab`,
  `SkeinStructure.Guts.DiscSystem.norm_eq_one_of_mem_boundary`: what lies on the sphere of a ball.
* `SkeinStructure.Guts.DiscSystem.exists_boundarySphere_of_side`,
  `SkeinStructure.Guts.DiscSystem.exists_sphere_of_side`: the sphere of the ball at a side.
* `SkeinStructure.Guts.DiscSystem.partners_eq_of_crosses`,
  `SkeinStructure.Guts.DiscSystem.crosses_of_partner`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- An open set of the space that maps one-to-one into the cut does not reach a side. -/
theorem slab_notMem_image {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 3) → X} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hcut : MapsTo f U D.cut) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U) (i : Fin m)
    (z : closedBall (0 : ℂ) 1) (b : Bool) : f y ≠ D.slab i (z, height b) := by
  intro e
  have : Nonempty (closedBall (0 : ℂ) 1 × ℝ) := ⟨(z, 0)⟩
  let Ψ := (D.isOpenEmbedding_slab i).toOpenPartialHomeomorph (D.slab i)
  have hWo : IsOpen (U ∩ f ⁻¹' range (D.slab i)) :=
    hf.isOpen_inter_preimage hU (D.isOpenEmbedding_slab i).isOpen_range
  have hsymm : ∀ p, Ψ.symm (D.slab i p) = p := fun p =>
    (D.isOpenEmbedding_slab i).toOpenPartialHomeomorph_left_inv
  let h : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun x =>
    (((Ψ.symm (f x)).1 : ℂ), (Ψ.symm (f x)).2)
  have hs : ContinuousOn (fun x => Ψ.symm (f x)) (U ∩ f ⁻¹' range (D.slab i)) :=
    Ψ.symm.continuousOn.comp (hf.mono inter_subset_left) fun x hx => by
      rw [Ψ.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hx.2
  have hopen : IsOpen (h '' (U ∩ f ⁻¹' range (D.slab i))) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (by simp [Complex.finrank_real_complex]) hWo ?_ ?_
    · exact (continuous_subtype_val.comp_continuousOn hs.fst).prodMk hs.snd
    · rintro x ⟨hx, p, hp⟩ x' ⟨hx', p', hp'⟩ hxx'
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx'
      rw [← hp, ← hp', hsymm, hsymm] at h1 h2
      exact hinj hx hx' (hp ▸ hp' ▸ congrArg (D.slab i) (Prod.ext (Subtype.ext h1) h2))
  have hmem : ((z : ℂ), height b) ∈ h '' (U ∩ f ⁻¹' range (D.slab i)) :=
    ⟨y, ⟨hy, (z, height b), e.symm⟩, by simp [h, e, hsymm]⟩
  have hout : ∀ q ∈ h '' (U ∩ f ⁻¹' range (D.slab i)), q.2 ∉ Ioo (-1 : ℝ) 1 := by
    rintro _ ⟨x, ⟨hx, p, hp⟩, rfl⟩
    have := (slab_mem_cut_iff i p).1 (hp ▸ hcut hx)
    simpa [h, ← hp, hsymm] using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  set δ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  refine hout ((z : ℂ), height b * (1 - δ)) (hball ?_) ?_
  · have := min_le_left (ε / 2) 1
    cases b <;>
      simp [Prod.dist_eq, height, abs_of_pos hδ0, hε] <;> linarith
  · have := min_le_right (ε / 2) 1
    cases b <;> simp [height] <;> constructor <;> linarith

/-- An open set of the space that maps one-to-one into a space does not reach its boundary. -/
theorem notMem_boundary_image {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 3) → X} (hf : ContinuousOn f U) (hinj : InjOn f U)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U) : f y ∉ TopManifold.boundary 3 X := by
  rintro ⟨Φ, hΦy, hΦ0⟩
  have hWo : IsOpen (U ∩ f ⁻¹' Φ.source) := hf.isOpen_inter_preimage hU Φ.open_source
  have hopen : IsOpen ((fun x => (Φ (f x)).1) '' (U ∩ f ⁻¹' Φ.source)) := by
    refine Brouwer.isOpen_image_of_injOn hWo ?_ ?_
    · exact continuous_subtype_val.comp_continuousOn
        (Φ.continuousOn.comp (hf.mono inter_subset_left) fun x hx => hx.2)
    · exact fun x hx x' hx' h => hinj hx.1 hx'.1 (Φ.injOn hx.2 hx'.2 (Subtype.ext h))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ ⟨y, ⟨hy, hΦy⟩, rfl⟩
  have hmem : (Φ (f y)).1 - EuclideanSpace.single (0 : Fin 3) (ε / 2) ∈
      ball ((Φ (f y)).1) ε := by
    simp [mem_ball, abs_of_pos hε]
    linarith
  obtain ⟨x, -, hx⟩ := hball hmem
  have h0 := (Φ (f x)).2
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hx
  simp [hΦ0] at hx0
  linarith

section Ball

variable {x₀ : X} (a : ↥(connectedComponentIn D.cut x₀) ≃ₜ
  closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- An inner point of a ball has a one-to-one open piece of the space round it in the cut. -/
private theorem exists_inner (y : ↥(connectedComponentIn D.cut x₀))
    (hn : ‖(a y : EuclideanSpace ℝ (Fin 3))‖ ≠ 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → X) (v : EuclideanSpace ℝ (Fin 3)),
      ContinuousOn f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ MapsTo f (ball 0 1) D.cut ∧
      v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ f v = y := by
  classical
  let f : EuclideanSpace ℝ (Fin 3) → X := fun v =>
    if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then (a.symm ⟨v, h⟩ : X) else y
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp a.symm.continuous).congr fun v => ?_
    exact Eq.symm (dif_pos v.2 : (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).domRestrict f v = _)
  refine ⟨f, a y, hfc.mono hsub, fun v hv w hw h => ?_, fun v hv => ?_, ?_, ?_⟩
  · simp only [f, dif_pos (hsub hv), dif_pos (hsub hw)] at h
    exact congrArg Subtype.val (a.symm.injective (Subtype.ext h))
  · simp only [f, dif_pos (hsub hv)]
    exact connectedComponentIn_subset _ _ (a.symm _).2
  · exact mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (a y).2) hn)
  · simp [f]

/-- The sides of the discs in a ball lie on its sphere. -/
theorem norm_eq_one_of_slab (y : ↥(connectedComponentIn D.cut x₀)) {i : Fin m}
    {z : closedBall (0 : ℂ) 1} {b : Bool} (hy : (y : X) = D.side i b z) :
    ‖(a y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  by_contra hn
  obtain ⟨f, v, hc, hi, hm, hv, hfv⟩ := exists_inner a y hn
  exact slab_notMem_image isOpen_ball hc hi hm hv i z b (hfv.trans hy)

/-- The boundary of the space in a ball lies on its sphere. -/
theorem norm_eq_one_of_mem_boundary (y : ↥(connectedComponentIn D.cut x₀))
    (hy : (y : X) ∈ TopManifold.boundary 3 X) : ‖(a y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  by_contra hn
  obtain ⟨f, v, hc, hi, -, hv, hfv⟩ := exists_inner a y hn
  exact notMem_boundary_image isOpen_ball hc hi hv (hfv ▸ hy)

end Ball

/-- Sides of two discs, or two sides of one, do not meet, and a side is one-to-one. -/
theorem side_inj {i j : Fin m} {b b' : Bool} {z z' : closedBall (0 : ℂ) 1}
    (h : D.side i b z = D.side j b' z') : (i, b) = (j, b') ∧ z = z' := by
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (D.disjoint_range hij) ⟨_, h⟩ ⟨_, rfl⟩
  obtain ⟨hz, hh⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h)
  refine ⟨Prod.ext rfl ?_, hz⟩
  cases b <;> cases b' <;> simp [height] at hh ⊢ <;> linarith

variable (D) in
/-- The angle of the middle point of an edge. -/
def edgeAngle (i : Fin m) (j : Fin (D.sides i)) : ℝ :=
  Real.pi * (2 * (j : ℕ) + 1 / 2) / D.sides i

/-- The middle point of an edge by its angle. -/
theorem edgePoint_eq_rimPoint (i : Fin m) (j : Fin (D.sides i)) :
    D.edgePoint i j = rimPoint (D.edgeAngle i j) :=
  rfl

/-- Later edges have larger angles, all within one turn. -/
theorem edgeAngle_lt {i : Fin m} {j k : Fin (D.sides i)} (h : (j : ℕ) < k) :
    D.edgeAngle i j < D.edgeAngle i k ∧ D.edgeAngle i k < D.edgeAngle i j + 2 * Real.pi := by
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
  have h2 : ((k : ℕ) : ℝ) + 1 ≤ D.sides i := by exact_mod_cast k.isLt
  have hp := Real.pi_pos
  have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  simp only [edgeAngle]
  constructor
  · rw [div_lt_div_iff_of_pos_right hk]
    nlinarith
  · rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hk]
    nlinarith

/-- An edge's middle point lies on its face. -/
theorem side_mem_edgeFace (i : Fin m) (b : Bool) (j : Fin (D.sides i)) :
    D.side i b (D.edgePoint i j) ∈ D.edgeFace i b j :=
  mem_connectedComponentIn (side_mem b (edgePoint_mem_edges D i j))

/-- A face is one through each of its points. -/
theorem edgeFace_eq_of_mem {i i' : Fin m} {b b' : Bool} {j : Fin (D.sides i)}
    {j' : Fin (D.sides i')} {x : X} (h : x ∈ D.edgeFace i b j) (h' : x ∈ D.edgeFace i' b' j') :
    D.edgeFace i b j = D.edgeFace i' b' j' :=
  (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm

/-- Faces are closed. -/
theorem isClosed_edgeFace (hP : IsClosed P) (i : Fin m) (b : Bool) (j : Fin (D.sides i)) :
    IsClosed (D.edgeFace i b j) :=
  isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
    |>.subset_connectedComponentIn (subset_closure (side_mem_edgeFace i b j))
      (closure_minimal (connectedComponentIn_subset _ _) (hP.inter isClosed_cut)))

/-- The straight chord between two points of a disc. -/
def chordSet (u v : closedBall (0 : ℂ) 1) : Set (closedBall (0 : ℂ) 1) :=
  Subtype.val ⁻¹' segment ℝ (u : ℂ) v

/-- A chord holds its first end. -/
theorem left_mem_chordSet (u v : closedBall (0 : ℂ) 1) : u ∈ chordSet u v :=
  left_mem_segment ℝ _ _

/-- A chord holds its second end. -/
theorem right_mem_chordSet (u v : closedBall (0 : ℂ) 1) : v ∈ chordSet u v :=
  right_mem_segment ℝ _ _

/-- A chord is closed. -/
theorem isClosed_chordSet (u v : closedBall (0 : ℂ) 1) : IsClosed (chordSet u v) := by
  refine IsClosed.preimage continuous_subtype_val ?_
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- A chord is connected. -/
theorem isPreconnected_chordSet (u v : closedBall (0 : ℂ) 1) : IsPreconnected (chordSet u v) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rw [chordSet, image_preimage_eq_of_subset
    (by rw [Subtype.range_coe]; exact (convex_closedBall (0 : ℂ) 1).segment_subset u.2 v.2)]
  exact (convex_segment (u : ℂ) v).isPreconnected

/-- A chord meets the rim at its ends only. -/
theorem eq_or_eq_of_mem_chordSet {u v z : closedBall (0 : ℂ) 1} (hz : z ∈ chordSet u v)
    (hn : ‖(z : ℂ)‖ = 1) : z = u ∨ z = v := by
  rcases eq_or_ne z u with h | hu
  · exact Or.inl h
  rcases eq_or_ne z v with h | hv
  · exact Or.inr h
  exfalso
  rcases eq_or_ne u v with rfl | huv
  · exact hu (Subtype.ext (by simpa [chordSet, segment_same] using hz))
  have := openSegment_subset_ball_of_ne u.2 v.2 (fun h => huv (Subtype.ext h))
    (mem_openSegment_of_ne_left_right (fun h => hu (Subtype.ext h).symm)
      (fun h => hv (Subtype.ext h).symm) hz)
  exact (mem_ball_zero_iff.1 this).ne hn

variable (D) in
/-- The connection through the side `w` between two of its edges: their faces and the chord. -/
def connect (w : Fin m × Bool) (p q : Fin (D.sides w.1)) : Set X :=
  (D.edgeFace w.1 w.2 p ∪ D.side w.1 w.2 '' chordSet (D.edgePoint w.1 p) (D.edgePoint w.1 q)) ∪
    D.edgeFace w.1 w.2 q

/-- A connection through a side is connected. -/
theorem isPreconnected_connect (w : Fin m × Bool) (p q : Fin (D.sides w.1)) :
    IsPreconnected (D.connect w p q) :=
  IsPreconnected.union _ (Or.inr (mem_image_of_mem _ (right_mem_chordSet _ _)))
    (side_mem_edgeFace w.1 w.2 q)
    (IsPreconnected.union _ (side_mem_edgeFace w.1 w.2 p)
      (mem_image_of_mem _ (left_mem_chordSet _ _)) isPreconnected_connectedComponentIn
      ((isPreconnected_chordSet _ _).image _ (continuous_side _ _).continuousOn))
    isPreconnected_connectedComponentIn

/-- A connection through a side is closed. -/
theorem isClosed_connect [T2Space X] (hP : IsClosed P) (w : Fin m × Bool)
    (p q : Fin (D.sides w.1)) : IsClosed (D.connect w p q) :=
  ((isClosed_edgeFace hP _ _ _).union
    ((isClosed_chordSet _ _).isCompact.image (continuous_side _ _)).isClosed).union
    (isClosed_edgeFace hP _ _ _)

/-- A connection lies in the part of the boundary in the balls and in its side. -/
theorem connect_subset (w : Fin m × Bool) (p q : Fin (D.sides w.1)) :
    D.connect w p q ⊆ P ∩ D.cut ∪ range (D.side w.1 w.2) :=
  union_subset (union_subset (subset_union_of_subset_left (connectedComponentIn_subset _ _) _)
      (subset_union_of_subset_right (image_subset_range _ _) _))
    (subset_union_of_subset_left (connectedComponentIn_subset _ _) _)

/-- A connection holds the points of its two faces. -/
theorem mem_connect {i : Fin m} {b : Bool} {j : Fin (D.sides i)} {w : Fin m × Bool}
    {p q : Fin (D.sides w.1)}
    (h : D.edgeFace w.1 w.2 p = D.edgeFace i b j ∨ D.edgeFace w.1 w.2 q = D.edgeFace i b j) :
    D.side i b (D.edgePoint i j) ∈ D.connect w p q :=
  h.elim (fun h => Or.inl (Or.inl (h ▸ side_mem_edgeFace i b j)))
    fun h => Or.inr (h ▸ side_mem_edgeFace i b j)

/-- A chord of a side meets a face only at an end beside that face. -/
private theorem edgeFace_eq_of_chord_mem {i : Fin m} {b : Bool} {j : Fin (D.sides i)}
    {w : Fin m × Bool} {p q : Fin (D.sides w.1)} {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ chordSet (D.edgePoint w.1 p) (D.edgePoint w.1 q))
    (h : D.side w.1 w.2 z ∈ D.edgeFace i b j) :
    D.edgeFace w.1 w.2 p = D.edgeFace i b j ∨ D.edgeFace w.1 w.2 q = D.edgeFace i b j := by
  have hn := ((D.slab_mem_iff _ _).1 (connectedComponentIn_subset _ _ h).1).1
  rcases eq_or_eq_of_mem_chordSet hz hn with rfl | rfl
  · exact Or.inl (edgeFace_eq_of_mem (side_mem_edgeFace _ _ _) h)
  · exact Or.inr (edgeFace_eq_of_mem (side_mem_edgeFace _ _ _) h)

/-- Connections with four different faces are disjoint when their chords are. -/
theorem disjoint_connect {w w' : Fin m × Bool} {p q : Fin (D.sides w.1)}
    {p' q' : Fin (D.sides w'.1)} (h₁ : D.edgeFace w.1 w.2 p ≠ D.edgeFace w'.1 w'.2 p')
    (h₂ : D.edgeFace w.1 w.2 p ≠ D.edgeFace w'.1 w'.2 q')
    (h₃ : D.edgeFace w.1 w.2 q ≠ D.edgeFace w'.1 w'.2 p')
    (h₄ : D.edgeFace w.1 w.2 q ≠ D.edgeFace w'.1 w'.2 q')
    (hch : Disjoint (D.side w.1 w.2 '' chordSet (D.edgePoint w.1 p) (D.edgePoint w.1 q))
      (D.side w'.1 w'.2 '' chordSet (D.edgePoint w'.1 p') (D.edgePoint w'.1 q'))) :
    Disjoint (D.connect w p q) (D.connect w' p' q') := by
  rw [disjoint_left]
  rintro x ((hx | hx) | hx) ((hx' | hx') | hx')
  · exact h₁ (edgeFace_eq_of_mem hx hx')
  · obtain ⟨z, hz, rfl⟩ := hx'
    exact (edgeFace_eq_of_chord_mem hz hx).elim (fun e => h₁ e.symm) fun e => h₂ e.symm
  · exact h₂ (edgeFace_eq_of_mem hx hx')
  · obtain ⟨z, hz, rfl⟩ := hx
    exact (edgeFace_eq_of_chord_mem hz hx').elim h₁ h₃
  · exact disjoint_left.1 hch hx hx'
  · obtain ⟨z, hz, rfl⟩ := hx
    exact (edgeFace_eq_of_chord_mem hz hx').elim h₂ h₄
  · exact h₃ (edgeFace_eq_of_mem hx hx')
  · obtain ⟨z, hz, rfl⟩ := hx'
    exact (edgeFace_eq_of_chord_mem hz hx).elim (fun e => h₃ e.symm) fun e => h₄ e.symm
  · exact h₄ (edgeFace_eq_of_mem hx hx')

/-- **The boundary sphere of the ball at a side.**  It carries the side and every connected set of
boundary points in the balls and other sides that meets it, and off the open side. -/
theorem exists_boundarySphere_of_side (i : Fin m) (b : Bool) :
    ∃ (ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X)
      (e : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsEmbedding ι ∧ Continuous e ∧ Function.Injective e ∧ (∀ z, ι (e z) = D.side i b z) ∧
      ∀ S : Set X, IsPreconnected S →
        (∀ x ∈ S, x ∈ TopManifold.boundary 3 X ∩ D.cut ∨
          ∃ w, w ≠ (i, b) ∧ x ∈ range (D.side w.1 w.2)) →
        (∃ z, D.side i b z ∈ S) →
        S ⊆ range ι ∧ ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → D.side i b z ∉ S := by
  let O : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨a⟩ : Nonempty (connectedComponentIn D.cut (D.side i b O) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    D.nonempty_homeomorph_ball _ (side_mem_cut i b O)
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := fun v =>
    (a.symm ⟨v, sphere_subset_closedBall v.2⟩ : X)
  have hι : IsEmbedding ι :=
    IsEmbedding.subtypeVal.comp (a.symm.isEmbedding.comp
      (IsEmbedding.inclusion sphere_subset_closedBall))
  have hrange : ∀ (y : X) (hy : y ∈ connectedComponentIn D.cut (D.side i b O)),
      ‖(a ⟨y, hy⟩ : EuclideanSpace ℝ (Fin 3))‖ = 1 → y ∈ range ι := fun y hy h =>
    ⟨⟨a ⟨y, hy⟩, mem_sphere_zero_iff_norm.2 h⟩, by simp [ι]⟩
  have hside : ∀ z, D.side i b z ∈ connectedComponentIn D.cut (D.side i b O) := fun z => by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
      (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact (isPreconnected_range (continuous_side i b)).subset_connectedComponentIn
      (mem_range_self O) (range_subset_iff.2 fun _ => side_mem_cut i b _) (mem_range_self z)
  choose e he using fun z =>
    hrange _ (hside z) (norm_eq_one_of_slab a ⟨_, hside z⟩ (rfl : D.side i b z = _))
  refine ⟨ι, e, hι, hι.isInducing.continuous_iff.2 ?_, fun z z' h => ?_, he,
    fun S hS hmem hmeet => ⟨fun y hy => ?_, fun z hz h => ?_⟩⟩
  · rw [show ι ∘ e = D.side i b from funext he]
    exact continuous_side i b
  · exact (side_inj ((he z).symm.trans ((congrArg ι h).trans (he z')))).2
  · obtain ⟨z, hz⟩ := hmeet
    have hcut : S ⊆ D.cut := fun x hx => by
      rcases hmem x hx with h | ⟨w, -, v, rfl⟩
      exacts [h.2, side_mem_cut _ _ _]
    have hyK : y ∈ connectedComponentIn D.cut (D.side i b O) := by
      rw [connectedComponentIn_eq (hside z)]
      exact hS.subset_connectedComponentIn hz hcut hy
    refine hrange y hyK ?_
    rcases hmem y hy with h | ⟨w, -, v, rfl⟩
    · exact norm_eq_one_of_mem_boundary a _ h.1
    · exact norm_eq_one_of_slab a _ (rfl : D.side w.1 w.2 v = _)
  · rcases hmem _ h with h' | ⟨w, hw, v, hv⟩
    · exact hz.ne ((D.slab_mem_boundary_iff i _).1 h'.1)
    · exact hw (side_inj hv).1

/-- **The sphere of the ball at a side.**  It carries the side and every connected set of faces
and other sides that meets it, and off the open side. -/
theorem exists_sphere_of_side (hX : IsPared P) (i : Fin m) (b : Bool) :
    ∃ (ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X)
      (e : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsEmbedding ι ∧ Continuous e ∧ Function.Injective e ∧ (∀ z, ι (e z) = D.side i b z) ∧
      ∀ S : Set X, IsPreconnected S →
        (∀ x ∈ S, x ∈ P ∩ D.cut ∨ ∃ w, w ≠ (i, b) ∧ x ∈ range (D.side w.1 w.2)) →
        (∃ z, D.side i b z ∈ S) →
        S ⊆ range ι ∧ ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → D.side i b z ∉ S :=
  (exists_boundarySphere_of_side (D := D) i b).imp fun _ => Exists.imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun S hS hmem =>
      h.2.2.2.2 S hS fun x hx => (hmem x hx).imp_left fun h' => ⟨hX.subset_boundary h'.1, h'.2⟩⟩

/-- Four edges of one side in this order round the rim are not joined crosswise by two disjoint
connections through other sides. -/
theorem false_of_alternate (hX : IsPared P) {i : Fin m} {b : Bool}
    {j₀ j₁ j₂ j₃ : Fin (D.sides i)} (h₀₁ : (j₀ : ℕ) < j₁) (h₁₂ : (j₁ : ℕ) < j₂)
    (h₂₃ : (j₂ : ℕ) < j₃) {w w' : Fin m × Bool} (hw : w ≠ (i, b)) (hw' : w' ≠ (i, b))
    {p q : Fin (D.sides w.1)} {p' q' : Fin (D.sides w'.1)}
    (hd : Disjoint (D.connect w p q) (D.connect w' p' q'))
    (h₀ : D.side i b (D.edgePoint i j₀) ∈ D.connect w p q)
    (h₂ : D.side i b (D.edgePoint i j₂) ∈ D.connect w p q)
    (h₁ : D.side i b (D.edgePoint i j₁) ∈ D.connect w' p' q')
    (h₃ : D.side i b (D.edgePoint i j₃) ∈ D.connect w' p' q') : False := by
  have := hX.t2Space
  obtain ⟨ι, e, hι, hec, hei, he, hS⟩ := exists_sphere_of_side (D := D) hX i b
  have hmem : ∀ {w : Fin m × Bool} {p q : Fin (D.sides w.1)}, w ≠ (i, b) →
      ∀ x ∈ D.connect w p q,
        x ∈ P ∩ D.cut ∨ ∃ w, w ≠ (i, b) ∧ x ∈ range (D.side w.1 w.2) := fun hw x hx =>
    (connect_subset _ _ _ hx).imp_right fun h => ⟨_, hw, h⟩
  obtain ⟨hK, hK'⟩ := hS _ (isPreconnected_connect w p q) (hmem hw) ⟨_, h₀⟩
  obtain ⟨hL, hL'⟩ := hS _ (isPreconnected_connect w' p' q') (hmem hw') ⟨_, h₁⟩
  have hpre : ∀ {S : Set X}, IsPreconnected S → S ⊆ range ι → IsPreconnected (ι ⁻¹' S) :=
    fun {S} h h' => hι.isInducing.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset h'])
  refine false_of_crossing_spans hec hei (edgeAngle_lt h₀₁).1 (edgeAngle_lt h₁₂).1
    (edgeAngle_lt h₂₃).1 (edgeAngle_lt ((h₀₁.trans h₁₂).trans h₂₃)).2
    (hpre (isPreconnected_connect w p q) hK)
    ((isClosed_connect hX.isClosed w p q).preimage hι.continuous)
    (hpre (isPreconnected_connect w' p' q') hL)
    ((isClosed_connect hX.isClosed w' p' q').preimage hι.continuous) (hd.preimage ι)
    (fun z hz => by simp only [mem_preimage, he]; exact ⟨hK' z hz, hL' z hz⟩) ?_ ?_ ?_ ?_
  all_goals rw [mem_preimage, he, ← edgePoint_eq_rimPoint]
  exacts [h₀, h₂, h₁, h₃]

/-- The indices of a chord lie on both sides of those of a chord crossing it. -/
theorem Crosses.exists_alternate {i : Fin m} {f g f' g' : Fin (D.sides i)} {hn : f ≠ g}
    {hn' : f' ≠ g'} (h : Crosses (⟨i, f, g, hn⟩ : D.Chord) ⟨i, f', g', hn'⟩) :
    ∃ j₀ j₁ j₂ j₃ : Fin (D.sides i), (j₀ : ℕ) < j₁ ∧ (j₁ : ℕ) < j₂ ∧ (j₂ : ℕ) < j₃ ∧
      ((({j₀, j₂} : Set (Fin (D.sides i))) = {f, g} ∧
          ({j₁, j₃} : Set (Fin (D.sides i))) = {f', g'}) ∨
        (({j₁, j₃} : Set (Fin (D.sides i))) = {f, g} ∧
          ({j₀, j₂} : Set (Fin (D.sides i))) = {f', g'})) := by
  obtain ⟨-, n₁, n₂, n₃, n₄, halt⟩ := h
  simp only at n₁ n₂ n₃ n₄ halt
  obtain ⟨l, u, hlu, hmin, hmax, hc⟩ : ∃ l u : Fin (D.sides i), (l : ℕ) < u ∧
      min (f : ℕ) g = l ∧ max (f : ℕ) g = u ∧ ({l, u} : Set (Fin (D.sides i))) = {f, g} := by
    rcases lt_or_gt_of_ne (fun e => hn (Fin.ext e) : (f : ℕ) ≠ g) with h | h
    · exact ⟨f, g, h, min_eq_left h.le, max_eq_right h.le, rfl⟩
    · exact ⟨g, f, h, min_eq_right h.le, max_eq_left h.le, Set.pair_comm g f⟩
  rw [hmin, hmax] at halt
  obtain ⟨v, o, hlv, hvu, hout, ho, hd⟩ : ∃ v o : Fin (D.sides i), (l : ℕ) < v ∧ (v : ℕ) < u ∧
      ¬((l : ℕ) < o ∧ (o : ℕ) < u) ∧ ((o : ℕ) ≠ f ∧ (o : ℕ) ≠ g) ∧
      ({v, o} : Set (Fin (D.sides i))) = {f', g'} := by
    by_cases h : (l : ℕ) < f' ∧ (f' : ℕ) < u
    · exact ⟨f', g', h.1, h.2, halt.1 h, ⟨n₂.symm, n₄.symm⟩, rfl⟩
    · have hg2 : (l : ℕ) < g' ∧ (g' : ℕ) < u := by
        by_contra hn
        exact h (halt.2 hn)
      exact ⟨g', f', hg2.1, hg2.2, h, ⟨n₁.symm, n₃.symm⟩, Set.pair_comm g' f'⟩
  rcases lt_or_ge (o : ℕ) l with hol | hol
  · exact ⟨o, l, v, u, hol, hlv, hvu, Or.inr ⟨hc, (Set.pair_comm o v).trans hd⟩⟩
  · exact ⟨l, v, u, o, hlv, hvu, by omega, Or.inl ⟨hc, hd⟩⟩

/-- Crossing chords on a side are not continued by connections with disjoint chords. -/
theorem not_disjoint_of_crosses (hX : IsPared P) (hD : D.IsPrime) {c d c' d' : D.Chord}
    {b v v' : Bool} (h : Crosses c d) (hc : Partner c b c' v) (hd : Partner d b d' v') :
    ¬ Disjoint (D.side c'.disc v '' chordSet (D.edgePoint _ c'.fst) (D.edgePoint _ c'.snd))
      (D.side d'.disc v' '' chordSet (D.edgePoint _ d'.fst) (D.edgePoint _ d'.snd)) := by
  obtain ⟨i, f, g, hn⟩ := c
  obtain ⟨i', f', g', hn'⟩ := d
  obtain rfl : i = i' := h.1
  intro hch
  obtain ⟨hne, hf, hg⟩ := hc
  obtain ⟨hne', hf', hg'⟩ := hd
  obtain ⟨-, n₁, n₂, n₃, n₄, -⟩ := id h
  simp only at n₁ n₂ n₃ n₄ hne hne' hf hg hf' hg'
  have hinj : ∀ {x y : Fin (D.sides i)}, (x : ℕ) ≠ y → D.edgeFace i b x ≠ D.edgeFace i b y :=
    fun h e => h (congrArg _ (hD.edgeFace_injective i b e))
  have hdis : Disjoint (D.connect (c'.disc, v) c'.fst c'.snd)
      (D.connect (d'.disc, v') d'.fst d'.snd) :=
    disjoint_connect (fun e => hinj n₁ (hf.trans (e.trans hf'.symm)))
      (fun e => hinj n₂ (hf.trans (e.trans hg'.symm)))
      (fun e => hinj n₃ (hg.trans (e.trans hf'.symm)))
      (fun e => hinj n₄ (hg.trans (e.trans hg'.symm))) hch
  obtain ⟨j₀, j₁, j₂, j₃, h₀₁, h₁₂, h₂₃, ⟨hcs, hds⟩ | ⟨hcs, hds⟩⟩ :=
    Crosses.exists_alternate (hn := hn) (hn' := hn') h
  all_goals
    have hC : ∀ x ∈ ({f, g} : Set (Fin (D.sides i))),
        D.side i b (D.edgePoint i x) ∈ D.connect (c'.disc, v) c'.fst c'.snd := by
      rintro x (rfl | rfl)
      exacts [mem_connect (Or.inl hf.symm), mem_connect (Or.inr hg.symm)]
    have hD' : ∀ x ∈ ({f', g'} : Set (Fin (D.sides i))),
        D.side i b (D.edgePoint i x) ∈ D.connect (d'.disc, v') d'.fst d'.snd := by
      rintro x (rfl | rfl)
      exacts [mem_connect (Or.inl hf'.symm), mem_connect (Or.inr hg'.symm)]
  · exact false_of_alternate hX h₀₁ h₁₂ h₂₃ (Ne.symm hne) (Ne.symm hne') hdis
      (hC _ (hcs ▸ Or.inl rfl)) (hC _ (hcs ▸ Or.inr rfl)) (hD' _ (hds ▸ Or.inl rfl))
      (hD' _ (hds ▸ Or.inr rfl))
  · exact false_of_alternate hX h₀₁ h₁₂ h₂₃ (Ne.symm hne') (Ne.symm hne) hdis.symm
      (hD' _ (hds ▸ Or.inl rfl)) (hD' _ (hds ▸ Or.inr rfl)) (hC _ (hcs ▸ Or.inl rfl))
      (hC _ (hcs ▸ Or.inr rfl))

/-- **Crossing chords have one partner side.** -/
theorem partners_eq_of_crosses (hX : IsPared P) (hD : D.IsPrime) {c d : D.Chord}
    (h : Crosses c d) (b : Bool) {w w' : Fin m × Bool} (hw : w ∈ partners c b)
    (hw' : w' ∈ partners d b) : w = w' := by
  obtain ⟨c', -, hc, hc'⟩ := hw
  obtain ⟨d', -, hd, hd'⟩ := hw'
  by_contra hne
  refine not_disjoint_of_crosses hX hD h hc hd (disjoint_left.2 ?_)
  rintro _ ⟨z, -, rfl⟩ ⟨z', -, hz'⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (side_inj hz'.symm).1
  exact hne (Prod.ext (hc'.symm.trans (e₁.trans hd')) e₂)

/-- Whether an angle lies between the ends of a chord is read off a linear height. -/
theorem cos_sub_mid_iff {α β θ : ℝ} (h : α < β) (h' : β < α + 2 * Real.pi) (hθ₁ : θ < α + 2 * Real.pi)
    (hθ₂ : β < θ + 2 * Real.pi) (hα : θ ≠ α) (hβ : θ ≠ β) :
    (Real.cos ((β - α) / 2) < Real.cos (θ - (α + β) / 2) ↔ α < θ ∧ θ < β) ∧
      Real.cos (θ - (α + β) / 2) ≠ Real.cos ((β - α) / 2) := by
  have hπ := Real.pi_pos
  rcases lt_or_ge α θ with h1 | h1
  · rcases lt_or_ge θ β with h2 | h2
    · have hlt : |θ - (α + β) / 2| < (β - α) / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hlt
      rw [Real.cos_abs] at this
      exact ⟨iff_of_true this ⟨h1, h2⟩, this.ne'⟩
    · have h2' := lt_of_le_of_ne h2 (Ne.symm hβ)
      have hcos : Real.cos (θ - (α + β) / 2) < Real.cos ((β - α) / 2) := by
        rcases le_or_gt (θ - (α + β) / 2) Real.pi with hp | hp
        · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hp (by linarith)
        · rw [← Real.cos_two_pi_sub (θ - (α + β) / 2)]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      exact ⟨iff_of_false hcos.not_gt fun hh => (hh.2.trans h2').false, hcos.ne⟩
  · have h1' := lt_of_le_of_ne h1 hα
    have hcos : Real.cos (θ - (α + β) / 2) < Real.cos ((β - α) / 2) := by
      rw [← Real.cos_neg (θ - (α + β) / 2)]
      rcases le_or_gt (-(θ - (α + β) / 2)) Real.pi with hp | hp
      · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hp (by linarith)
      · rw [← Real.cos_two_pi_sub (-(θ - (α + β) / 2))]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    exact ⟨iff_of_false hcos.not_gt fun hh => (hh.1.trans h1').false, hcos.ne⟩

/-- Chords of edges that do not alternate are disjoint. -/
theorem disjoint_chordSet_of_not_crosses {i : Fin m} {f g f' g' : Fin (D.sides i)} (hn : f ≠ g)
    (n₁ : f ≠ f') (n₂ : f ≠ g') (n₃ : g ≠ f') (n₄ : g ≠ g')
    (h : (min (f : ℕ) g < f' ∧ (f' : ℕ) < max (f : ℕ) g) ↔
      (min (f : ℕ) g < g' ∧ (g' : ℕ) < max (f : ℕ) g)) :
    Disjoint (chordSet (D.edgePoint i f) (D.edgePoint i g))
      (chordSet (D.edgePoint i f') (D.edgePoint i g')) := by
  wlog hfg : (f : ℕ) < g generalizing f g with H
  · have hgf : (g : ℕ) < f := lt_of_le_of_ne (not_lt.1 hfg) fun e => hn (Fin.ext e.symm)
    have := H hn.symm n₃ n₄ n₁ n₂ (by rwa [min_comm, max_comm]) hgf
    simpa [chordSet, segment_symm] using this
  rw [min_eq_left hfg.le, max_eq_right hfg.le] at h
  set α := D.edgeAngle i f
  set β := D.edgeAngle i g
  let L : ℂ →ₗ[ℝ] ℝ :=
    Complex.reLm ∘ₗ LinearMap.mulRight ℝ (Circle.exp (-((α + β) / 2)) : ℂ)
  set c := Real.cos ((β - α) / 2)
  have hval : ∀ x, L (D.edgePoint i x : ℂ) = Real.cos (D.edgeAngle i x - (α + β) / 2) := by
    intro x
    show ((D.edgePoint i x : ℂ) * (Circle.exp (-((α + β) / 2)) : ℂ)).re = _
    rw [edgePoint_eq_rimPoint]
    show ((Circle.exp (D.edgeAngle i x) : ℂ) * (Circle.exp (-((α + β) / 2)) : ℂ)).re = _
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rfl
  have hab := edgeAngle_lt (D := D) hfg
  have hmid : ∀ x : Fin (D.sides i), x ≠ f → x ≠ g →
      (c < L (D.edgePoint i x : ℂ) ↔ (f : ℕ) < x ∧ (x : ℕ) < g) ∧
        L (D.edgePoint i x : ℂ) ≠ c := by
    intro x hxf hxg
    have hxf' : (x : ℕ) ≠ f := fun e => hxf (Fin.ext e)
    have hxg' : (x : ℕ) ≠ g := fun e => hxg (Fin.ext e)
    have a₁ : D.edgeAngle i x < α + 2 * Real.pi ∧ (α < D.edgeAngle i x ↔ (f : ℕ) < x) ∧
        D.edgeAngle i x ≠ α := by
      rcases lt_or_gt_of_ne hxf' with hlt | hlt
      · exact ⟨by linarith [(edgeAngle_lt (D := D) hlt).1, Real.pi_pos],
          iff_of_false (edgeAngle_lt (D := D) hlt).1.not_gt hlt.not_gt, (edgeAngle_lt hlt).1.ne⟩
      · exact ⟨(edgeAngle_lt (D := D) hlt).2, iff_of_true (edgeAngle_lt hlt).1 hlt,
          (edgeAngle_lt hlt).1.ne'⟩
    have a₂ : β < D.edgeAngle i x + 2 * Real.pi ∧ (D.edgeAngle i x < β ↔ (x : ℕ) < g) ∧
        D.edgeAngle i x ≠ β := by
      rcases lt_or_gt_of_ne hxg' with hlt | hlt
      · exact ⟨(edgeAngle_lt (D := D) hlt).2, iff_of_true (edgeAngle_lt hlt).1 hlt,
          (edgeAngle_lt hlt).1.ne⟩
      · exact ⟨by linarith [(edgeAngle_lt (D := D) hlt).1, Real.pi_pos],
          iff_of_false (edgeAngle_lt (D := D) hlt).1.not_gt hlt.not_gt, (edgeAngle_lt hlt).1.ne'⟩
    have := cos_sub_mid_iff hab.1 hab.2 a₁.1 a₂.1 a₁.2.2 a₂.2.2
    rw [hval, this.1, a₁.2.1, a₂.2.1]
    exact ⟨Iff.rfl, this.2⟩
  have hline : ∀ z ∈ chordSet (D.edgePoint i f) (D.edgePoint i g), L (z : ℂ) = c := by
    intro z hz
    refine (convex_hyperplane L.isLinear c).segment_subset ?_ ?_ hz
    · show L _ = c
      rw [hval, ← Real.cos_neg]
      congr 1
      ring
    · show L _ = c
      rw [hval]
      congr 1
      ring
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨hf1, hf2⟩ := hmid f' n₁.symm n₃.symm
  obtain ⟨hg1, hg2⟩ := hmid g' n₂.symm n₄.symm
  by_cases hin : c < L (D.edgePoint i f' : ℂ)
  · exact (show c < L (z : ℂ) from (convex_halfSpace_gt L.isLinear c).segment_subset hin
      (hg1.2 (h.1 (hf1.1 hin))) hz').ne' (hline z hz)
  · have hin' : ¬ c < L (D.edgePoint i g' : ℂ) := fun hh => hin (hf1.2 (h.2 (hg1.1 hh)))
    exact (show L (z : ℂ) < c from (convex_halfSpace_lt L.isLinear c).segment_subset
      (lt_of_le_of_ne (not_lt.1 hin) hf2) (lt_of_le_of_ne (not_lt.1 hin') hg2) hz').ne
      (hline z hz)

/-- **Partners of crossing chords cross.** -/
theorem crosses_of_partner (hX : IsPared P) (hD : D.IsPrime) {c d c' d' : D.Chord} {b v : Bool}
    (h : Crosses c d) (hc : Partner c b c' v) (hd : Partner d b d' v)
    (hdisc : d'.disc = c'.disc) : Crosses c' d' := by
  obtain ⟨i', f', g', hn'⟩ := c'
  obtain ⟨i'', f'', g'', hn''⟩ := d'
  obtain rfl : i' = i'' := hdisc.symm
  obtain ⟨i, f, g, hn⟩ := c
  obtain ⟨i₂, f₂, g₂, hn₂⟩ := d
  obtain rfl : i = i₂ := h.1
  have hne : ∀ {x y : Fin (D.sides i)} {x' y' : Fin (D.sides i')}, (x : ℕ) ≠ y →
      D.edgeFace i b x = D.edgeFace i' v x' → D.edgeFace i b y = D.edgeFace i' v y' → x' ≠ y' :=
    fun hxy ex ey e => hxy (congrArg _ (hD.edgeFace_injective i b (ex.trans (e ▸ ey.symm))))
  obtain ⟨-, n₁, n₂, n₃, n₄, halt⟩ := id h
  have m₁ := hne n₁ hc.2.1 hd.2.1
  have m₂ := hne n₂ hc.2.1 hd.2.2
  have m₃ := hne n₃ hc.2.2 hd.2.1
  have m₄ := hne n₄ hc.2.2 hd.2.2
  refine ⟨rfl, fun e => m₁ (Fin.ext e), fun e => m₂ (Fin.ext e), fun e => m₃ (Fin.ext e),
    fun e => m₄ (Fin.ext e), ?_⟩
  by_contra hcon
  refine not_disjoint_of_crosses hX hD h hc hd (disjoint_image_of_injective
    (fun _ _ e => (side_inj e).2) (disjoint_chordSet_of_not_crosses hn' m₁ m₂ m₃ m₄ ?_))
  simp only at hcon ⊢
  tauto

end SkeinStructure.Guts.DiscSystem

end
