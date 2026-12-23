/-
The straight and radial segments along the stubs of a diagram.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StubGeometry
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Pieces

/-!
# Straightened stubs

A homeomorphism of the plane straightens the stubs of a diagram over a set if it takes a round
disc onto the set, fixes a body round the disc of the diagram, and takes the radial segments from
the points where the stubs leave the body onto the rest of the stubs in the set.  In the round disc
the stubs are then pairs of segments, which make a piece of a diagram without crossings.

## Main definitions

* `FloerLinks.RoundMoves.Straightened`: such a homeomorphism.
* `FloerLinks.RoundMoves.Straightened.piece`: the piece of the segments along the stubs.

## Main results

* `FloerLinks.RoundMoves.Straightened.image_segment_subset`: the segments are placed on the
  stubs, in their direction.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat

noncomputable section

namespace FloerLinks.RoundMoves

/-- The coordinate along the line through two points, zero at the first and one at the second. -/
def segParam (a b z : ℝ × ℝ) : ℝ :=
  ((z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2)) /
    ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)

theorem continuous_segParam (a b : ℝ × ℝ) : Continuous (segParam a b) := by
  unfold segParam
  fun_prop

theorem segParam_lineMap {a b : ℝ × ℝ} (h : a ≠ b) (s : ℝ) :
    segParam a b (lineMap a b s) = s := by
  have hne : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := fun h0 => h <| Prod.ext
    (by nlinarith [sq_nonneg (b.2 - a.2), sq_nonneg (b.1 - a.1)])
    (by nlinarith [sq_nonneg (b.2 - a.2), sq_nonneg (b.1 - a.1)])
  simp only [segParam, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  rw [div_eq_iff hne]
  ring

theorem lineMap_segParam {a b z : ℝ × ℝ} (h : a ≠ b) (hz : z ∈ segment ℝ a b) :
    lineMap a b (segParam a b z) = z ∧ segParam a b z ∈ Icc (0 : ℝ) 1 := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rw [segParam_lineMap h]
  exact ⟨rfl, hs⟩

/-- Moving on towards an end moves the coordinate towards it. -/
theorem segParam_lt {a b u v : ℝ × ℝ} (h : a ≠ b) (hu : u ∈ segment ℝ a b) (hne : v ≠ u) :
    (v ∈ segment ℝ u b → segParam a b u < segParam a b v) ∧
      (v ∈ segment ℝ u a → segParam a b v < segParam a b u) := by
  rw [segment_eq_image_lineMap] at hu
  obtain ⟨s, hs, rfl⟩ := hu
  refine ⟨fun hv => ?_, fun hv => ?_⟩ <;> rw [segment_eq_image_lineMap] at hv <;>
    obtain ⟨t, ht, rfl⟩ := hv
  · rw [show lineMap (lineMap a b s) b t = lineMap a b (s + t * (1 - s)) by
      simp only [AffineMap.lineMap_apply_module]; module] at hne ⊢
    rw [segParam_lineMap h, segParam_lineMap h]
    refine lt_of_le_of_ne ?_ fun e => hne (congrArg _ e.symm)
    nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hs.2)]
  · rw [show lineMap (lineMap a b s) a t = lineMap a b (s - t * s) by
      simp only [AffineMap.lineMap_apply_module]; module] at hne ⊢
    rw [segParam_lineMap h, segParam_lineMap h]
    refine lt_of_le_of_ne ?_ fun e => hne (congrArg _ e)
    nlinarith [mul_nonneg ht.1 hs.1]

/-- A point on a segment cuts it in two. -/
theorem segment_subset_union_of_mem {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) :
    segment ℝ a b ⊆ segment ℝ a z ∪ segment ℝ z b := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have h1 : segment ℝ a (lineMap a b t) = lineMap a b '' Icc 0 t := by
    rw [← segment_eq_Icc ht.1, image_segment, AffineMap.lineMap_apply_zero]
  have h2 : segment ℝ (lineMap a b t) b = lineMap a b '' Icc t 1 := by
    rw [← segment_eq_Icc ht.2, image_segment, AffineMap.lineMap_apply_one]
  rw [h1, h2, ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2, ← segment_eq_image_lineMap]

variable (D : DrawnDiagram) (m : ℕ) (U Q V : Set (ℝ × ℝ)) (o : ℝ × ℝ) (ρ : ℝ)
  (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))

/-- The homeomorphism takes the round disc onto `V`, fixes the body and takes radial segments
onto the stubs beyond it. -/
structure Straightened : Prop where
  strictConvex : StrictConvex ℝ U
  fit : FitsDisc D U m
  center_mem : o ∈ interior U
  body : IsBody D U Q
  radius_pos : 0 < ρ
  body_subset : Q ⊆ interior (roundDisc o ρ)
  avoids : Avoids D U V
  stub : ∀ e, (segment ℝ (D.tail e) (D.head e) ∩ V).Nonempty →
    (segment ℝ (D.tail e) (D.head e) ∩ U).Nonempty
  image_disc : k '' roundDisc o ρ = V
  fixed : EqOn k id Q
  radial : ∀ x : Stub D U, k '' segment ℝ (body.exit x) (radialEnd o ρ (body.exit x)) =
    segment ℝ (body.exit x) x.far ∩ V

variable {D m U Q V o ρ k}

namespace Straightened

variable (hs : Straightened D m U Q V o ρ k)
include hs

theorem interior_nonempty : (interior U).Nonempty := ⟨o, hs.center_mem⟩

theorem disc_subset : U ⊆ interior (roundDisc o ρ) :=
  fun _ hx => hs.body_subset (interior_subset (hs.body.subset hx))

theorem center_mem_body : o ∈ interior Q := hs.body.subset (interior_subset hs.center_mem)

theorem exit_ne_center (x : Stub D U) : hs.body.exit x ≠ o := fun h =>
  hs.body.exit_notMem_disc x (h.symm ▸ (interior_subset hs.center_mem : o ∈ U))

theorem exit_mem_frontier (x : Stub D U) : hs.body.exit x ∈ frontier Q :=
  let ⟨_, _, _, h, _⟩ := hs.body.exit_spec x
  h

theorem exit_mem_interior (x : Stub D U) : hs.body.exit x ∈ interior (roundDisc o ρ) :=
  hs.body_subset (hs.body.exit_mem_body x)

/-- Where the radial segment of a stub ends. -/
def rimPoint (x : Stub D U) : ℝ × ℝ := radialEnd o ρ (hs.body.exit x)

theorem rimPoint_rim (x : Stub D U) : discFun o ρ (hs.rimPoint x) = 0 :=
  radialEnd_mem (hs.exit_ne_center x)

theorem rimPoint_mem (x : Stub D U) : hs.rimPoint x ∈ roundDisc o ρ :=
  mem_roundDisc_iff_discFun.2 (hs.rimPoint_rim x).le

theorem rimPoint_notMem_interior (x : Stub D U) :
    hs.rimPoint x ∉ interior (roundDisc o ρ) := fun h =>
  ((mem_interior_iff_discFun hs.radius_pos.ne').1 h).ne (hs.rimPoint_rim x)

theorem rimPoint_notMem_body (x : Stub D U) : hs.rimPoint x ∉ Q :=
  fun h => hs.rimPoint_notMem_interior x (hs.body_subset h)

theorem exit_ne_rimPoint (x : Stub D U) : hs.body.exit x ≠ hs.rimPoint x :=
  fun h => hs.rimPoint_notMem_body x (h ▸ hs.body.exit_mem_body x)

theorem near_ne_exit (x : Stub D U) : x.near ≠ hs.body.exit x :=
  fun h => hs.body.exit_notMem_disc x (h ▸ x.near_mem)

/-- The radial segment is part of a ray from the centre, from the body on. -/
theorem exists_ray_of_mem {x : Stub D U} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (hs.body.exit x) (hs.rimPoint x)) :
    ∃ τ : ℝ, 1 ≤ τ ∧ z = o + τ • (hs.body.exit x - o) := by
  obtain ⟨τ, hτ, e⟩ := exists_radialEnd_eq
    ((mem_interior_iff_discFun hs.radius_pos.ne').1 (hs.exit_mem_interior x)) hs.radius_pos
    (hs.exit_ne_center x)
  rw [rimPoint, e, segment_eq_image_lineMap] at hz
  obtain ⟨s, hs', rfl⟩ := hz
  refine ⟨1 + s * (τ - 1), by nlinarith [hs'.1, mul_nonneg hs'.1 (sub_nonneg.2 (le_of_lt hτ))], ?_⟩
  rw [AffineMap.lineMap_apply_module]
  module

/-- Of the radial segment only its start is in the body. -/
theorem eq_exit_of_mem {x : Stub D U} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (hs.body.exit x) (hs.rimPoint x)) (hzQ : z ∈ Q) :
    z = hs.body.exit x := by
  obtain ⟨τ, hτ, rfl⟩ := hs.exists_ray_of_mem hz
  rw [ray_eq_of_mem hs.body.convex hs.center_mem_body (hs.exit_mem_frontier x) hτ hzQ, one_smul,
    add_sub_cancel]

/-- The radial segments are apart. -/
theorem radial_inj {x y : Stub D U} {z : ℝ × ℝ}
    (hx : z ∈ segment ℝ (hs.body.exit x) (hs.rimPoint x))
    (hy : z ∈ segment ℝ (hs.body.exit y) (hs.rimPoint y)) : x = y := by
  obtain ⟨τ, hτ, rfl⟩ := hs.exists_ray_of_mem hx
  obtain ⟨τ', hτ', e⟩ := hs.exists_ray_of_mem hy
  exact hs.body.exit_injective hs.strictConvex hs.fit (ray_inj hs.body.convex hs.center_mem_body
    hs.body.compact.isClosed (hs.exit_mem_frontier x) (hs.exit_mem_frontier y) hτ hτ' e)

theorem rimPoint_injective : Function.Injective hs.rimPoint := fun _ _ h =>
  hs.radial_inj (right_mem_segment ℝ _ _) (h ▸ right_mem_segment ℝ _ _)

/-- Of the radial segment only its end is on the rim. -/
theorem mem_interior_of_ne {x : Stub D U} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (hs.body.exit x) (hs.rimPoint x)) (hne : z ≠ hs.rimPoint x) :
    z ∈ interior (roundDisc o ρ) := by
  rcases (insert_endpoints_openSegment ℝ _ _).symm.subset hz with rfl | rfl | h
  · exact hs.exit_mem_interior x
  · exact absurd rfl hne
  · exact (strictConvex_roundDisc o ρ).openSegment_subset (interior_subset (hs.exit_mem_interior x))
      (hs.rimPoint_mem x) (hs.exit_ne_rimPoint x) h

/-- The two segments along a stub, the radial one for `true`, each from its inner end. -/
def pts (p : Stub D U × Bool) : (ℝ × ℝ) × (ℝ × ℝ) :=
  bif p.2 then (hs.body.exit p.1, hs.rimPoint p.1) else (p.1.near, hs.body.exit p.1)

/-- The segment along a stub in the direction of the stub. -/
def ends (p : Stub D U × Bool) : (ℝ × ℝ) × (ℝ × ℝ) :=
  bif p.1.forwards then hs.pts p else (hs.pts p).swap

theorem segment_ends (p : Stub D U × Bool) :
    segment ℝ (hs.ends p).1 (hs.ends p).2 = segment ℝ (hs.pts p).1 (hs.pts p).2 := by
  cases h : p.1.forwards <;> simp [ends, h, segment_symm]

theorem pair_ends (p : Stub D U × Bool) :
    ({(hs.ends p).1, (hs.ends p).2} : Set (ℝ × ℝ)) = {(hs.pts p).1, (hs.pts p).2} := by
  cases h : p.1.forwards <;> simp [ends, h, pair_comm]

theorem inner_subset_body (x : Stub D U) : segment ℝ x.near (hs.body.exit x) ⊆ Q :=
  hs.body.convex.segment_subset (interior_subset (hs.body.subset x.near_mem))
    (hs.body.exit_mem_body x)

theorem inner_subset_stub (x : Stub D U) :
    segment ℝ x.near (hs.body.exit x) ⊆ segment ℝ x.near x.far :=
  (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hs.body.exit_mem_segment x)

/-- The segments lie in the round disc. -/
theorem segment_subset_disc (p : Stub D U × Bool) :
    segment ℝ (hs.ends p).1 (hs.ends p).2 ⊆ roundDisc o ρ := by
  rw [hs.segment_ends]
  obtain ⟨x, b⟩ := p
  cases b
  · exact (hs.inner_subset_body x).trans fun z hz => interior_subset (hs.body_subset hz)
  · exact (strictConvex_roundDisc o ρ).convex.segment_subset
      (interior_subset (hs.exit_mem_interior x)) (hs.rimPoint_mem x)

/-- A segment along a stub has only the start of the stub in the disc of the diagram. -/
theorem eq_near_of_mem {p : Stub D U × Bool} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (hs.ends p).1 (hs.ends p).2) (hzU : z ∈ U) :
    p.2 = false ∧ z = p.1.near := by
  rw [hs.segment_ends] at hz
  obtain ⟨x, b⟩ := p
  cases b
  · exact ⟨rfl, Stub.eq_near hs.strictConvex hs.fit
      (x.segment_subset (hs.inner_subset_stub x hz)) hzU⟩
  · exact absurd (hs.eq_exit_of_mem hz (interior_subset (hs.body.subset hzU)) ▸ hzU)
      (hs.body.exit_notMem_disc x)

theorem notMem_interior {p : Stub D U × Bool} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (hs.ends p).1 (hs.ends p).2) : z ∉ interior U := fun h =>
  Stub.near_notMem_interior hs.fit p.1 ((hs.eq_near_of_mem hz (interior_subset h)).2 ▸ h)

/-- An end of a segment along a stub in the disc is the start of the stub. -/
theorem mem_ends_of_mem {p : Stub D U × Bool} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (hs.ends p).1 (hs.ends p).2) (hzU : z ∈ U) :
    z ∈ ({(hs.ends p).1, (hs.ends p).2} : Set (ℝ × ℝ)) := by
  obtain ⟨hb, rfl⟩ := hs.eq_near_of_mem hz hzU
  simp [hs.pair_ends, pts, hb]

/-- The segments along stubs meet at common ends only. -/
theorem ends_inter {p p' : Stub D U × Bool} (hne : p ≠ p') :
    segment ℝ (hs.ends p).1 (hs.ends p).2 ∩ segment ℝ (hs.ends p').1 (hs.ends p').2 ⊆
      ({(hs.ends p).1, (hs.ends p).2} : Set (ℝ × ℝ)) ∩ {(hs.ends p').1, (hs.ends p').2} := by
  obtain ⟨x, b⟩ := p
  obtain ⟨y, b'⟩ := p'
  simp only [hs.segment_ends, hs.pair_ends, pts]
  have key : ∀ x y : Stub D U, ∀ z ∈ segment ℝ x.near (hs.body.exit x),
      z ∈ segment ℝ (hs.body.exit y) (hs.rimPoint y) →
      z = hs.body.exit x ∧ z = hs.body.exit y := fun x y z hz hz' => by
    have e := hs.eq_exit_of_mem hz' (hs.inner_subset_body x hz)
    refine ⟨?_, e⟩
    rw [e]
    refine congrArg hs.body.exit (by_contra fun hxy => hs.body.exit_notMem_disc y ?_)
    exact hs.body.toAvoids.mem_of_mem_stubs (Ne.symm hxy)
      (e ▸ hs.inner_subset_stub x hz) (hs.body.exit_mem_segment y)
      (hs.body.exit_mem_body y) hs.strictConvex hs.fit
  rintro z ⟨hz, hz'⟩
  cases b <;> cases b' <;> simp only [cond_true, cond_false] at hz hz' ⊢
  · have hxy : x ≠ y := fun h => hne (h ▸ rfl)
    have hzU := hs.body.toAvoids.mem_of_mem_stubs hxy (hs.inner_subset_stub x hz)
      (hs.inner_subset_stub y hz') (hs.inner_subset_body x hz) hs.strictConvex hs.fit
    exact ⟨.inl (Stub.eq_near hs.strictConvex hs.fit
        (x.segment_subset (hs.inner_subset_stub x hz)) hzU),
      .inl (Stub.eq_near hs.strictConvex hs.fit
        (y.segment_subset (hs.inner_subset_stub y hz')) hzU)⟩
  · exact ⟨.inr (key x y z hz hz').1, .inl (key x y z hz hz').2⟩
  · exact ⟨.inl (key y x z hz' hz).2, .inr (key y x z hz' hz).1⟩
  · exact absurd (hs.radial_inj hz hz') fun h => hne (h ▸ rfl)

/-- Where the segments start, or end for `false`, is told by the point. -/
theorem side_injective (σ : Bool) : Function.Injective fun p : Stub D U × Bool =>
    bif p.1.forwards == σ then (hs.pts p).1 else (hs.pts p).2 := by
  have hne : ∀ x y : Stub D U, x.near ≠ hs.body.exit y ∧ x.near ≠ hs.rimPoint y ∧
      hs.body.exit x ≠ hs.rimPoint y := fun x y =>
    ⟨fun h => hs.body.exit_notMem_disc y (h ▸ x.near_mem),
      fun h => hs.rimPoint_notMem_body y (h ▸ interior_subset (hs.body.subset x.near_mem)),
      fun h => hs.rimPoint_notMem_body y (h ▸ hs.body.exit_mem_body x)⟩
  have hexit := hs.body.exit_injective hs.strictConvex hs.fit
  rintro ⟨x, b⟩ ⟨y, b'⟩ h
  cases b <;> cases b' <;> cases hx : x.forwards <;> cases hy : y.forwards <;> cases σ <;>
    simp [pts, hx, hy, hne, fun x y => (hne x y).1.symm, fun x y => (hne x y).2.1.symm,
      fun x y => (hne x y).2.2.symm, hs.rimPoint_injective.eq_iff, hexit.eq_iff] at h ⊢
  all_goals first
    | exact h
    | exact Stub.eq_of_near_eq hs.strictConvex hs.fit hs.interior_nonempty h (hx.trans hy.symm)
    | simp [h, hy] at hx

/-- The piece of the segments along the stubs, without crossings. -/
def piece : MovePlacement.Piece (Stub D U × Bool) Empty where
  tail p := (hs.ends p).1
  head p := (hs.ends p).2
  overEdge := Empty.elim
  underEdge := Empty.elim
  tail_ne_head := by
    rintro ⟨x, b⟩
    cases b <;> cases h : x.forwards <;>
      simp [ends, pts, h, hs.near_ne_exit, hs.exit_ne_rimPoint, (hs.near_ne_exit x).symm,
        (hs.exit_ne_rimPoint x).symm]
  tail_injective p p' h := hs.side_injective true (by
    cases hp : p.1.forwards <;> cases hp' : p'.1.forwards <;> simpa [ends, hp, hp'] using h)
  head_injective p p' h := hs.side_injective false (by
    cases hp : p.1.forwards <;> cases hp' : p'.1.forwards <;> simpa [ends, hp, hp'] using h)
  crossing_injective := by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  crosses := by rintro ⟨⟩
  meet p p' hne _ := hs.ends_inter hne
  quad_edge := by rintro ⟨⟩
  quad_quad := by rintro ⟨⟩

/-- A segment along a stub is placed on the stub over `V`. -/
theorem image_segment_subset (p : Stub D U × Bool) :
    k '' segment ℝ (hs.ends p).1 (hs.ends p).2 ⊆ segment ℝ p.1.near p.1.far ∩ V := by
  rw [hs.segment_ends]
  obtain ⟨x, b⟩ := p
  cases b
  · rw [pts, cond_false, (hs.fixed.mono (hs.inner_subset_body x)).image_eq, image_id]
    refine fun z hz => ⟨hs.inner_subset_stub x hz, hs.image_disc ▸ ?_⟩
    exact ⟨z, interior_subset (hs.body_subset (hs.inner_subset_body x hz)),
      hs.fixed (hs.inner_subset_body x hz)⟩
  · rw [pts, cond_true, rimPoint, hs.radial x]
    exact inter_subset_inter_left _ ((convex_segment _ _).segment_subset
      (hs.body.exit_mem_segment x) (right_mem_segment ℝ _ _))

/-- The segments along a stub are placed onto all of it over `V`. -/
theorem exists_mem_image {x : Stub D U} {z : ℝ × ℝ} (hz : z ∈ segment ℝ x.near x.far)
    (hzV : z ∈ V) : ∃ b, z ∈ k '' segment ℝ (hs.ends (x, b)).1 (hs.ends (x, b)).2 := by
  simp only [hs.segment_ends]
  rcases segment_subset_union_of_mem (hs.body.exit_mem_segment x) hz with h | h
  · refine ⟨false, z, h, hs.fixed (hs.inner_subset_body x h)⟩
  · exact ⟨true, (hs.radial x).symm.subset ⟨h, hzV⟩⟩

/-- A segment along a stub runs forwards along the segment of the stub. -/
theorem exists_param (p : Stub D U × Bool) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        k (lineMap (hs.ends p).1 (hs.ends p).2 t) =
          lineMap (D.tail p.1.edge) (D.head p.1.edge) (φ t) := by
  have he := D.tail_ne_head p.1.edge
  have hmem : ∀ z ∈ segment ℝ (hs.ends p).1 (hs.ends p).2,
      k z ∈ segment ℝ (D.tail p.1.edge) (D.head p.1.edge) := fun z hz =>
    p.1.segment_subset (hs.image_segment_subset p (mem_image_of_mem k hz)).1
  set φ : ℝ → ℝ := fun t =>
    segParam (D.tail p.1.edge) (D.head p.1.edge) (k (lineMap (hs.ends p).1 (hs.ends p).2 t))
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, lineMap (D.tail p.1.edge) (D.head p.1.edge) (φ t) =
      k (lineMap (hs.ends p).1 (hs.ends p).2 t) ∧ φ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    lineMap_segParam he (hmem _ (segment_eq_image_lineMap ℝ (hs.ends p).1 (hs.ends p).2 ▸
      mem_image_of_mem _ ht))
  have hcont : Continuous φ := (continuous_segParam _ _).comp
    (k.continuous.comp AffineMap.lineMap_continuous)
  refine ⟨φ, hcont.continuousOn,
    hcont.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ ?_,
    fun t ht => (hφ t ht).2, fun t ht => (hφ t ht).1.symm⟩
  · -- the start is before the end
    suffices h : φ 0 < φ 1 from h.le
    simp only [φ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    have hfar : k (hs.pts p).2 ∈ segment ℝ (k (hs.pts p).1) p.1.far := by
      obtain ⟨x, b⟩ := p
      cases b
      · simp only [pts, cond_false]
        rw [hs.fixed (hs.inner_subset_body x (left_mem_segment ℝ _ _)),
          hs.fixed (hs.inner_subset_body x (right_mem_segment ℝ _ _))]
        exact hs.body.exit_mem_segment x
      · simp only [pts, cond_true]
        rw [hs.fixed (hs.body.exit_mem_body x)]
        exact ((hs.radial x).subset (mem_image_of_mem k (right_mem_segment ℝ _ _))).1
    have hpt : (hs.pts p).2 ≠ (hs.pts p).1 := by
      obtain ⟨x, b⟩ := p
      cases b
      exacts [(hs.near_ne_exit x).symm, (hs.exit_ne_rimPoint x).symm]
    have hu := hmem (hs.pts p).1 ((hs.segment_ends p).symm.subset (left_mem_segment ℝ _ _))
    unfold Stub.far at hfar
    cases hx : p.1.forwards <;> simp only [hx, cond_true, cond_false] at hfar <;>
      simp only [ends, hx, cond_true, cond_false, Prod.fst_swap, Prod.snd_swap]
    · exact (segParam_lt he hu (k.injective.ne hpt)).2 hfar
    · exact (segParam_lt he hu (k.injective.ne hpt)).1 hfar
  · intro s hs' t ht hst
    refine AffineMap.lineMap_injective ℝ (hs.piece.tail_ne_head p) (k.injective ?_)
    exact (hφ s hs').1.symm.trans ((congrArg _ hst).trans (hφ t ht).1)

end Straightened

end FloerLinks.RoundMoves

end
