/-
The stubs of a diagram that lead out of a disc.
-/
import Canon.Lemmas.FloerLinks.EventValues.Proofs.MoveArcs
import Canon.Lemmas.FloerLinks.Adapted.RimSides

/-!
# Stubs

A segment outside a strictly convex disc that meets it touches it in one point, and a stub runs
from this point to an end of the segment off the disc.  About a convex body round the disc that
holds no vertex and no crossing outside the disc, the stubs leave the body once each, at different
points, and the rays through these points from a centre inside do not meet outside the body.

## Main definitions

* `FloerLinks.RoundMoves.Stub`: the stubs.
* `FloerLinks.RoundMoves.radialEnd`: the point of a circle on the ray through a point.
* `FloerLinks.RoundMoves.Avoids`, `FloerLinks.RoundMoves.IsBody`: sets and bodies that hold
  no vertex or crossing off the disc.

## Main results

* `FloerLinks.RoundMoves.exists_exit`: a segment leaves a convex body once.
* `FloerLinks.RoundMoves.Avoids.mem_of_mem_stubs`: stubs meet only in the disc.
* `FloerLinks.RoundMoves.IsBody.exit_injective`: they leave the body at different points.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat (discFun)

noncomputable section

namespace FloerLinks.RoundMoves

/-- A segment from an interior point of a compact convex body to a point off it leaves it once. -/
theorem exists_exit {Q : Set (ℝ × ℝ)} (hc : IsCompact Q) (hQ : Convex ℝ Q) {p v : ℝ × ℝ}
    (hp : p ∈ interior Q) (hv : v ∉ Q) :
    ∃ t ∈ Ioo (0 : ℝ) 1, lineMap p v t ∈ frontier Q ∧
      (∀ s ∈ Ico (0 : ℝ) t, lineMap p v s ∈ interior Q) ∧
      ∀ s ∈ Ioc t 1, lineMap p v s ∉ Q := by
  set T : Set ℝ := Icc 0 1 ∩ lineMap p v ⁻¹' Q
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (hc.isClosed.preimage AffineMap.lineMap_continuous)
  have hT0 : T.Nonempty := ⟨0, left_mem_Icc.2 zero_le_one, by
    simpa using interior_subset hp⟩
  obtain ⟨t, ⟨htI, htQ⟩, htmax⟩ := hTc.exists_isMaxOn hT0 continuous_id.continuousOn
  have ht1 : t < 1 := htI.2.lt_of_ne fun h => hv (by simpa [h] using htQ)
  have hmax : ∀ s ∈ Ioc t 1, lineMap p v s ∉ Q := fun s hs hmem =>
    hs.1.not_ge (htmax ⟨⟨htI.1.trans hs.1.le, hs.2⟩, hmem⟩)
  have hnot : lineMap p v t ∉ interior Q := fun hin => by
    have hev := AffineMap.lineMap_continuous.continuousAt (x := t) |>.preimage_mem_nhds
      (isOpen_interior.mem_nhds hin)
    obtain ⟨s, hs, hsI⟩ :=
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hev).and (Ioc_mem_nhdsGT ht1)).exists
    exact hmax s hsI (interior_subset hs)
  have ht0 : 0 < t := htI.1.lt_of_ne fun h => hnot (by simpa [← h] using hp)
  refine ⟨t, ⟨ht0, ht1⟩, hc.isClosed.frontier_eq ▸ ⟨htQ, hnot⟩, fun s hs => ?_, hmax⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · simpa using hp
  refine hQ.openSegment_interior_closure_subset_interior hp (subset_closure htQ) ?_
  refine ⟨1 - s / t, s / t, sub_pos.2 ((div_lt_one ht0).2 hs.2), div_pos hs0 ht0, by ring, ?_⟩
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  match_scalars <;> field [ht0.ne']

/-- The point of the circle about `o` of radius `ρ` on the ray through `q`. -/
def radialEnd (o : ℝ × ℝ) (ρ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  o + (ρ / √((q.1 - o.1) ^ 2 + (q.2 - o.2) ^ 2)) • (q - o)

section Radial

variable {Q : Set (ℝ × ℝ)} {o q q' : ℝ × ℝ} {ρ : ℝ}

/-- The radial end is on the circle. -/
theorem radialEnd_mem (hne : q ≠ o) :
    discFun o ρ (radialEnd o ρ q) = 0 := by
  have hpos : 0 < (q.1 - o.1) ^ 2 + (q.2 - o.2) ^ 2 := by
    by_contra h
    have h1 : q.1 - o.1 = 0 := by nlinarith [sq_nonneg (q.2 - o.2), sq_nonneg (q.1 - o.1)]
    have h2 : q.2 - o.2 = 0 := by nlinarith [sq_nonneg (q.1 - o.1), sq_nonneg (q.2 - o.2)]
    exact hne (Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2))
  have hs := Real.sq_sqrt hpos.le
  have hs0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [discFun, radialEnd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  field_simp
  linear_combination (-ρ ^ 2) * hs

/-- A point inside the circle other than the centre is between it and its radial end. -/
theorem exists_radialEnd_eq (hq : discFun o ρ q < 0) (hρ : 0 < ρ) (hne : q ≠ o) :
    ∃ τ > (1 : ℝ), radialEnd o ρ q = o + τ • (q - o) := by
  refine ⟨ρ / √((q.1 - o.1) ^ 2 + (q.2 - o.2) ^ 2), ?_, rfl⟩
  have hpos : 0 < √((q.1 - o.1) ^ 2 + (q.2 - o.2) ^ 2) := by
    refine Real.sqrt_pos.2 (not_le.1 fun h => hne ?_)
    have h1 : q.1 - o.1 = 0 := by nlinarith [sq_nonneg (q.2 - o.2), sq_nonneg (q.1 - o.1)]
    have h2 : q.2 - o.2 = 0 := by nlinarith [sq_nonneg (q.1 - o.1), sq_nonneg (q.2 - o.2)]
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  rw [gt_iff_lt, lt_div_iff₀ hpos, one_mul, Real.sqrt_lt' hρ]
  simp only [discFun] at hq
  linarith

variable (hQ : Convex ℝ Q) (ho : o ∈ interior Q)
include hQ ho

/-- Of a ray from an interior point only the part before a frontier point is in the body. -/
theorem ray_eq_of_mem (hq : q ∈ frontier Q) {τ : ℝ} (hτ : 1 ≤ τ) (hmem : o + τ • (q - o) ∈ Q) :
    τ = 1 := by
  by_contra hne
  have hlt : 1 < τ := hτ.lt_of_ne' hne
  refine hq.2 (hQ.openSegment_interior_closure_subset_interior ho (subset_closure hmem)
    ⟨1 - τ⁻¹, τ⁻¹, sub_pos.2 (inv_lt_one_of_one_lt₀ hlt), inv_pos.2 (one_pos.trans hlt),
      by ring, ?_⟩)
  match_scalars <;> field [(one_pos.trans hlt).ne']

/-- Rays through different frontier points do not meet beyond them. -/
theorem ray_inj (hQc : IsClosed Q) (hq : q ∈ frontier Q) (hq' : q' ∈ frontier Q) {τ τ' : ℝ}
    (hτ : 1 ≤ τ) (hτ' : 1 ≤ τ') (h : o + τ • (q - o) = o + τ' • (q' - o)) : q = q' := by
  wlog hle : τ ≤ τ' generalizing q q' τ τ'
  · exact (this hq' hq hτ' hτ h.symm (le_of_not_ge hle)).symm
  have hpos : 0 < τ := one_pos.trans_le hτ
  have hq'' : q = o + (τ' / τ) • (q' - o) := by
    have h' : τ • (q - o) = τ' • (q' - o) := add_left_cancel h
    rw [div_eq_mul_inv, mul_comm τ', mul_smul, ← h', smul_smul, inv_mul_cancel₀ hpos.ne',
      one_smul, add_sub_cancel]
  have h1 : τ' / τ = 1 := ray_eq_of_mem hQ ho hq' ((one_le_div hpos).2 hle)
    (hq'' ▸ hQc.frontier_subset hq)
  rw [hq'', h1, one_smul, add_sub_cancel]

end Radial

variable (D : DrawnDiagram) (U : Set (ℝ × ℝ))

/-- A stub: a segment outside the disc that meets it, with one of its ends off the disc, the head
for `true`. -/
def Stub : Type :=
  {x : Fin D.numEdges × Bool // ¬InDisc D U x.1 ∧
    (segment ℝ (D.tail x.1) (D.head x.1) ∩ U).Nonempty ∧
    (bif x.2 then D.head x.1 else D.tail x.1) ∉ U}

instance : Finite (Stub D U) := Subtype.finite

variable {D U}

namespace Stub

/-- The segment of a stub. -/
def edge (x : Stub D U) : Fin D.numEdges := x.1.1

/-- Whether the stub leads forwards. -/
def forwards (x : Stub D U) : Bool := x.1.2

/-- The end of the stub off the disc. -/
def far (x : Stub D U) : ℝ × ℝ := bif x.forwards then D.head x.edge else D.tail x.edge

/-- The point at which the stub starts. -/
def near (x : Stub D U) : ℝ × ℝ := x.2.2.1.some

theorem near_mem (x : Stub D U) : x.near ∈ U := x.2.2.1.some_mem.2

theorem near_mem_segment (x : Stub D U) :
    x.near ∈ segment ℝ (D.tail x.edge) (D.head x.edge) :=
  x.2.2.1.some_mem.1

theorem far_notMem (x : Stub D U) : x.far ∉ U := x.2.2.2

theorem not_inDisc (x : Stub D U) : ¬InDisc D U x.edge := x.2.1

theorem far_mem (x : Stub D U) : x.far ∈ ({D.tail x.edge, D.head x.edge} : Set (ℝ × ℝ)) := by
  unfold far
  cases x.forwards <;> simp

theorem near_ne_far (x : Stub D U) : x.near ≠ x.far := fun h => x.far_notMem (h ▸ x.near_mem)

/-- The stub lies on its segment. -/
theorem segment_subset (x : Stub D U) :
    segment ℝ x.near x.far ⊆ segment ℝ (D.tail x.edge) (D.head x.edge) :=
  (convex_segment _ _).segment_subset x.near_mem_segment (segment_pair_subset x.far_mem)

variable {m : ℕ} (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
include hU hfit

/-- The segment of a stub meets the disc in its start only. -/
theorem eq_near {x : Stub D U} {z : ℝ × ℝ} (hz : z ∈ segment ℝ (D.tail x.edge) (D.head x.edge))
    (hzU : z ∈ U) : z = x.near := by
  by_contra hne
  obtain ⟨y, hy⟩ : (openSegment ℝ z x.near).Nonempty :=
    ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  exact eq_empty_iff_forall_notMem.1 ((hfit.2.1 x.edge).resolve_left x.not_inDisc) y
    ⟨(convex_segment _ _).segment_subset hz x.near_mem_segment
      (openSegment_subset_segment ℝ _ _ hy), hU.openSegment_subset hzU x.near_mem hne hy⟩

omit hU in
theorem near_notMem_interior (x : Stub D U) : x.near ∉ interior U :=
  notMem_interior_of_not_inDisc hfit x.not_inDisc x.near_mem_segment

/-- A stub starts on another segment only at a common end. -/
theorem near_mem_ends {x : Stub D U} {e : Fin D.numEdges} (hne : (interior U).Nonempty)
    (he : e ≠ x.edge) (hmem : x.near ∈ segment ℝ (D.tail e) (D.head e)) :
    x.near ∈ ({D.tail x.edge, D.head x.edge} : Set (ℝ × ℝ)) ∩ {D.tail e, D.head e} := by
  by_cases hc : ∀ i, ¬(D.overEdge i = x.edge ∧ D.underEdge i = e) ∧
      ¬(D.overEdge i = e ∧ D.underEdge i = x.edge)
  · exact D.meet _ _ he.symm hc ⟨x.near_mem_segment, hmem⟩
  obtain ⟨i, hi⟩ : ∃ i, (D.overEdge i = x.edge ∧ D.underEdge i = e) ∨
      (D.overEdge i = e ∧ D.underEdge i = x.edge) := by
    by_contra h
    exact hc fun i => not_or.1 fun h' => h ⟨i, h'⟩
  have hp : Placement.IsCrossPoint D i x.near := by
    rcases hi with ⟨h', h''⟩ | ⟨h', h''⟩
    · exact ⟨h' ▸ x.near_mem_segment, h'' ▸ hmem⟩
    · exact ⟨h' ▸ hmem, h'' ▸ x.near_mem_segment⟩
  obtain ⟨hover, hunder⟩ :=
    hfit.2.2.2 i (EventValues.le_of_crossPoint_mem hU hne hfit hp x.near_mem)
  rcases hi with ⟨h', -⟩ | ⟨-, h'⟩
  exacts [absurd (h' ▸ hover) x.not_inDisc, absurd (h' ▸ hunder) x.not_inDisc]

omit hU hfit in
/-- A stub that starts at an end of its segment starts at the end other than the far one. -/
theorem near_eq_end {x : Stub D U}
    (h : x.near ∈ ({D.tail x.edge, D.head x.edge} : Set (ℝ × ℝ))) :
    x.near = bif x.forwards then D.tail x.edge else D.head x.edge := by
  have := x.near_ne_far
  cases hx : x.forwards <;> simp only [far, hx, cond_true, cond_false] at this ⊢
  exacts [h.resolve_left this, h.resolve_right this]

/-- Stubs that lead the same way from the same point are the same. -/
theorem eq_of_near_eq {x y : Stub D U} (hne : (interior U).Nonempty) (h : x.near = y.near)
    (hf : x.forwards = y.forwards) : x = y := by
  by_cases he : x.edge = y.edge
  · exact Subtype.ext (Prod.ext he hf)
  obtain ⟨h₁, h₂⟩ := near_mem_ends hU hfit hne (Ne.symm he) (h ▸ y.near_mem_segment)
  rw [h] at h₂
  have e := (near_eq_end h₁).symm.trans (h.trans (near_eq_end h₂))
  rw [← hf] at e
  cases hx : x.forwards <;> simp only [hx, cond_true, cond_false] at e
  exacts [absurd (D.head_injective e) he, absurd (D.tail_injective e) he]

end Stub

/-- A set that holds no vertex and no crossing off the disc. -/
structure Avoids (D : DrawnDiagram) (U V : Set (ℝ × ℝ)) : Prop where
  vertex_notMem : ∀ e, D.tail e ∉ U → D.tail e ∉ V
  crossing_notMem : ∀ i p, Placement.IsCrossPoint D i p → p ∉ U → p ∉ V

namespace Avoids

variable {V : Set (ℝ × ℝ)} (hV : Avoids D U V)
include hV

theorem head_notMem {e : Fin D.numEdges} (he : D.head e ∉ U) : D.head e ∉ V := by
  obtain ⟨e', he'⟩ := (D.existsUnique_next e).exists
  rw [← he'] at he ⊢
  exact hV.vertex_notMem e' he

theorem far_notMem (x : Stub D U) : x.far ∉ V := by
  have h := x.far_notMem
  cases hx : x.forwards <;> simp only [Stub.far, hx, cond_true, cond_false] at h ⊢
  exacts [hV.vertex_notMem _ h, hV.head_notMem h]

/-- Different stubs meet inside the body in the disc only. -/
theorem mem_of_mem_stubs {x y : Stub D U} (hne : x ≠ y) {z : ℝ × ℝ}
    (hx : z ∈ segment ℝ x.near x.far) (hy : z ∈ segment ℝ y.near y.far) (hz : z ∈ V)
    {m : ℕ} (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) : z ∈ U := by
  by_cases he : x.edge = y.edge
  · -- the two stubs of one segment run opposite ways
    have hp : y.near = x.near := Stub.eq_near hU hfit (he ▸ y.near_mem_segment) y.near_mem
    have hfar : x.forwards ≠ y.forwards := fun h => hne (Subtype.ext (Prod.ext he h))
    have hsplit : ∀ {p v v' : ℝ × ℝ}, p ∈ segment ℝ v v' → v ≠ v' →
        z ∈ segment ℝ p v → z ∈ segment ℝ p v' → z = p := by
      intro p v v' hp hvv h₁ h₂
      rw [segment_eq_image_lineMap] at hp h₁ h₂
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨b, hb, rfl⟩ := h₁
      obtain ⟨b', hb', e⟩ := h₂
      have h' : (a - b * a) = a + b' * (1 - a) := by
        refine AffineMap.lineMap_injective ℝ hvv ?_
        calc lineMap v v' (a - b * a) = lineMap (lineMap v v' a) v b := by
              simp only [AffineMap.lineMap_apply_module]; module
          _ = lineMap (lineMap v v' a) v' b' := e.symm
          _ = lineMap v v' (a + b' * (1 - a)) := by
              simp only [AffineMap.lineMap_apply_module]; module
      have h0 : b * a = 0 := by
        nlinarith [mul_nonneg hb.1 ha.1, mul_nonneg hb'.1 (sub_nonneg.2 ha.2)]
      rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
    rw [hp] at hy
    suffices h : z = x.near from h ▸ x.near_mem
    have hend := D.tail_ne_head x.edge
    have hmem := x.near_mem_segment
    simp only [Stub.far, ← he] at hx hy
    cases hxf : x.forwards <;> cases hyf : y.forwards <;> rw [hxf] at hx hfar <;>
      rw [hyf] at hy hfar
    exacts [(hfar rfl).elim, hsplit hmem hend hx hy,
      hsplit (segment_symm ℝ (D.tail x.edge) _ ▸ hmem) hend.symm hx hy, (hfar rfl).elim]
  by_contra hzU
  have hxe := x.segment_subset hx
  have hye := y.segment_subset hy
  by_cases hc : ∀ i, ¬(D.overEdge i = x.edge ∧ D.underEdge i = y.edge) ∧
      ¬(D.overEdge i = y.edge ∧ D.underEdge i = x.edge)
  · rcases (D.meet _ _ he hc ⟨hxe, hye⟩).1 with h | h
    exacts [hV.vertex_notMem _ (h ▸ hzU) (h ▸ hz), hV.head_notMem (h ▸ hzU) (h ▸ hz)]
  obtain ⟨i, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ : ∃ i, (D.overEdge i = x.edge ∧ D.underEdge i = y.edge) ∨
      (D.overEdge i = y.edge ∧ D.underEdge i = x.edge) := by
    by_contra h
    exact hc fun i => not_or.1 fun h' => h ⟨i, h'⟩
  · exact hV.crossing_notMem i z ⟨h₁ ▸ hxe, h₂ ▸ hye⟩ hzU hz
  · exact hV.crossing_notMem i z ⟨h₁ ▸ hye, h₂ ▸ hxe⟩ hzU hz

end Avoids

/-- A compact convex body round the disc that holds no vertex and no crossing off the disc. -/
structure IsBody (D : DrawnDiagram) (U Q : Set (ℝ × ℝ)) : Prop extends Avoids D U Q where
  compact : IsCompact Q
  convex : Convex ℝ Q
  subset : U ⊆ interior Q

namespace IsBody

variable {Q : Set (ℝ × ℝ)} (hb : IsBody D U Q)
include hb

/-- Where the stub leaves the body. -/
def exit (x : Stub D U) : ℝ × ℝ :=
  lineMap x.near x.far
    (exists_exit hb.compact hb.convex (hb.subset x.near_mem) (hb.toAvoids.far_notMem x)).choose

theorem exit_spec (x : Stub D U) : ∃ t ∈ Ioo (0 : ℝ) 1, hb.exit x = lineMap x.near x.far t ∧
    hb.exit x ∈ frontier Q ∧ (∀ s ∈ Ico (0 : ℝ) t, lineMap x.near x.far s ∈ interior Q) ∧
    ∀ s ∈ Ioc t 1, lineMap x.near x.far s ∉ Q :=
  have h := (exists_exit hb.compact hb.convex (hb.subset x.near_mem)
    (hb.toAvoids.far_notMem x)).choose_spec
  ⟨_, h.1, rfl, h.2⟩

theorem exit_mem_segment (x : Stub D U) : hb.exit x ∈ segment ℝ x.near x.far := by
  obtain ⟨t, ht, h, -⟩ := hb.exit_spec x
  rw [h, segment_eq_image_lineMap]
  exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)

theorem exit_notMem_disc (x : Stub D U) : hb.exit x ∉ U := fun h => by
  obtain ⟨t, -, -, hfr, -⟩ := hb.exit_spec x
  exact hfr.2 (hb.subset h)

theorem exit_mem_body (x : Stub D U) : hb.exit x ∈ Q := by
  obtain ⟨t, -, -, hfr, -⟩ := hb.exit_spec x
  exact hb.compact.isClosed.frontier_subset hfr

/-- The stubs leave the body at different points. -/
theorem exit_injective {m : ℕ} (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) :
    Function.Injective hb.exit := fun x y h => by
  by_contra hne
  exact hb.exit_notMem_disc x (hb.toAvoids.mem_of_mem_stubs hne (hb.exit_mem_segment x)
    (h ▸ hb.exit_mem_segment y) (hb.exit_mem_body x) hU hfit)

end IsBody

end FloerLinks.RoundMoves

end
