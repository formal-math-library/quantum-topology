/-
Moving framed curves and the framed tangles that they are at each time.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Ends
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Moving framed curves

Curves that move in the cube and carry bases of their normal spaces along, constant outside the
cube, are a framed tangle at each time, and these framed tangles are isotopic.

## Main definitions

* `FieldTheoryResults.FramedCurves.IsFramedMotion p X V`: the curves `X` carry the bases `V` along.
* `FieldTheoryResults.FramedCurves.HasEndFrames e V`: outside the cube the bases are the standard ones.
* `FieldTheoryResults.FramedCurves.toFramedCurves`: the framed tangle at one time.
* `FieldTheoryResults.FramedCurves.IsTracedBy M A V`: the tangle `M` consists of these curves.

## Main results

* `FieldTheoryResults.FramedCurves.isIsotopic_of_isFramedMotion`
-/

open Set Filter Topology Function Module
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {ι α β : Type*}

/-- The curves `X i` carry bases `V i` of their normal spaces along. -/
structure IsFramedMotion (p : ι → ℝ) (X : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2)))
    (V : ι → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop extends
    IsMovingSystem p X where
  continuous_frame i : Continuous (V i)
  frame_periodic i s t : V i (s, t + p i) = V i (s, t)
  linearIndependent_frame i x : LinearIndependent ℝ (V i x)
  inner_frame i s t j : ⟪deriv (fun t => X i (s, t)) t, V i (s, t) j⟫ = 0

namespace IsFramedMotion

variable {p : ι → ℝ} {X : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {V : ι → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

open Classical in
/-- The bases as a function on the track. -/
def frameAt (V : ι → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (X : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))) (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  if h : y ∈ track X then V h.choose (y.2, h.choose_spec.choose) else 0

variable (h : IsFramedMotion p X V)
include h

/-- The framed curves at one time, which do not move. -/
theorem freeze (s₀ : ℝ) :
    IsFramedMotion p (fun i x => X i (s₀, x.2)) fun i x => V i (s₀, x.2) where
  toIsMovingSystem := h.toIsMovingSystem.freeze s₀
  continuous_frame i := (h.continuous_frame i).comp (by fun_prop)
  frame_periodic i _ t := h.frame_periodic i s₀ t
  linearIndependent_frame i _ := h.linearIndependent_frame i _
  inner_frame i _ t := h.inner_frame i s₀ t

/-- The basis at a point of a curve. -/
theorem frameAt_apply (i : ι) (s t : ℝ) : frameAt V X (X i (s, t), s) = V i (s, t) := by
  have hy : (X i (s, t), s) ∈ track X := ⟨i, t, rfl⟩
  obtain ⟨hi, n, hn⟩ := h.eq_of_eq _ _ _ _ _ hy.choose_spec.choose_spec.symm
  rw [frameAt, dif_pos hy, hn]
  have := (show Periodic (fun t => V i (s, t)) (p i) from h.frame_periodic i s).int_mul n t
  rw [← hi]
  exact this

variable [Finite ι]

/-- The curves at one time are framed. -/
def framing (s : ℝ) : NormalFraming (k + 1) {x | (x, s) ∈ track X} where
  isSubmanifold x hx := by
    obtain ⟨i, t, ht⟩ := hx
    obtain rfl : X i (s, t) = x := ht
    obtain ⟨c, F, hc, hF⟩ := (h.exists_isLocalEquation i s t).1
    obtain rfl : c = k + 1 := by simpa using hc
    exact ⟨F, hF⟩
  frame x := frameAt V X (x, s)
  continuous_frame := (h.continuousOn_track h.continuous_frame fun i x =>
    h.frameAt_apply i x.1 x.2).comp_continuous (by fun_prop) fun x => x.2
  linearIndependent_frame := by
    rintro ⟨x, hx⟩
    obtain ⟨i, t, ht⟩ := id hx
    obtain rfl : X i (s, t) = x := ht
    exact (h.frameAt_apply i s t).symm ▸ h.linearIndependent_frame i _
  span_frame := by
    rintro ⟨x, hx⟩
    obtain ⟨i, t, ht⟩ := id hx
    obtain rfl : X i (s, t) = x := ht
    have hV : (fun j => frameAt V X (X i (s, t), s) j) = V i (s, t) := h.frameAt_apply i s t
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      rw [(h.exists_isLocalEquation i s t).2]
      refine (Submodule.mem_orthogonal_singleton_iff_inner_right).2 ?_
      exact (congrFun hV j).symm ▸ h.inner_frame i s t j
    · rw [(h.exists_isLocalEquation i s t).2]
      have h1 := finrank_span_eq_card (h.linearIndependent_frame i (s, t))
      have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ deriv (fun t => X i (s, t)) t)
      rw [finrank_span_singleton (h.deriv_ne i s t), finrank_euclideanSpace_fin] at h2
      rw [Fintype.card_fin] at h1
      exact (congrArg (fun v => finrank ℝ (Submodule.span ℝ (range v))) hV).trans (by omega)

end IsFramedMotion

/-- Two framed tangles with the same points and the same bases are equal. -/
theorem eq_of_eqOn {M N : FramedCurves k a b} (h : M.framing.EqOn N.framing univ) : M = N := by
  obtain ⟨S, hS, hS', F, h1, h2, h3, h4⟩ := M
  obtain ⟨T, hT, hT', G, h1', h2', h3', h4'⟩ := N
  obtain rfl : S = T := Set.ext fun x => (h x trivial).1
  obtain rfl : F = G := NormalFraming.ext (funext fun x => (h x trivial).2 x.2 x.2)
  rfl

/-- The basis at an end. -/
def endFrame (z : Fin a.length ⊕ Fin b.length) : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  signFrame (z.elim a.get b.get)

/-- Outside the cube the bases are the standard ones of the ends. -/
def HasEndFrames (e : α × Bool ≃ Fin a.length ⊕ Fin b.length)
    (V : α ⊕ β → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop :=
  ∀ i ε u, 0 ≤ u → V (.inl i) (beyond ε u) = endFrame (e (i, ε))

namespace HasEnds

variable {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {P : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
  {A : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {V : α ⊕ β → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Every point of the vertical half-line beyond an end is on an arc, with the basis of the end. -/
theorem exists_eq_mapCoord (h : HasEnds e P A) (hV : HasEndFrames e V)
    (z : Fin a.length ⊕ Fin b.length) {t : ℝ}
    (ht : z.elim (fun _ => t ≤ P z height) fun _ => P z height ≤ t) :
    ∃ u, A (.inl (e.symm z).1) u = mapCoord height (fun _ => t) (P z) ∧
      V (.inl (e.symm z).1) u = endFrame z := by
  obtain ⟨c, hc, hcu⟩ := h.beyond_eq (e.symm z).1 (e.symm z).2
  have hVu := hV (e.symm z).1 (e.symm z).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at hcu hVu
  have key : ∀ v : ℝ, 0 ≤ v → P z + v • outward z = mapCoord height (fun _ => t) (P z) →
      ∃ u, A (.inl (e.symm z).1) u = mapCoord height (fun _ => t) (P z) ∧
        V (.inl (e.symm z).1) u = endFrame z := fun v hv hvt => by
    have h0 := div_nonneg hv hc.le
    exact ⟨_, by rw [hcu _ h0, mul_div_cancel₀ _ hc.ne', hvt], hVu _ h0⟩
  rcases z with r | r
  · refine key (P (.inl r) height - t) (sub_nonneg.2 ht) ?_
    ext l
    rcases eq_or_ne l height with rfl | hl
    · simp [outward, up]
    · rw [mapCoord_of_ne hl]
      simp [outward, up, hl]
  · refine key (t - P (.inr r) height) (sub_nonneg.2 ht) ?_
    ext l
    rcases eq_or_ne l height with rfl | hl
    · simp [outward, up]
    · rw [mapCoord_of_ne hl]
      simp [outward, up, hl]

/-- A point of the curves below the cube lies below an end at the bottom, and a point above the cube
lies above an end at the top. -/
theorem exists_end (h : HasEnds e P A) (hV : HasEndFrames e V) {i : α ⊕ β} {t : ℝ}
    (ht : A i t height ∉ Ioo (0 : ℝ) 1) :
    ∃ z, A i t = mapCoord height (fun _ => A i t height) (P z) ∧ V i t = endFrame z ∧
      z.elim (fun _ => A i t height ≤ 0) fun _ => 1 ≤ A i t height := by
  rcases i with i | j
  swap
  · exact absurd (h.circle_inside j t) ht
  obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq fun ht' => ht (h.arc_inside i t ht')
  obtain ⟨c, hc, hcu⟩ := h.beyond_eq i ε
  have h1 := hcu u hu
  refine ⟨e (i, ε), ?_, hV i ε u hu, ?_⟩
  · ext l
    rcases eq_or_ne l height with rfl | hl
    · simp
    · rw [mapCoord_of_ne hl, h1]
      simp [outward_apply_of_ne _ hl]
  · have h3 : 0 ≤ c * u := mul_nonneg hc.le hu
    have h4 := congrArg (fun x => x height) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, outward_apply_height] at h4
    rcases hz : e (i, ε) with r | r
    · rw [hz] at h4
      simp only [Sum.elim_inl] at h4
      have := (h.bottom r).2
      exact not_lt.1 fun h5 => ht ⟨h5, by linarith⟩
    · rw [hz] at h4
      simp only [Sum.elim_inr] at h4
      have := (h.top r).1
      exact not_lt.1 fun h5 => ht ⟨by linarith, h5⟩

end HasEnds

/-- The signs at one height, from the points there. -/
theorem hasSigns_of_forall {c : List Bool} {M : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {F : NormalFraming (k + 1) M} {t : ℝ} {Q : Fin c.length → EuclideanSpace ℝ (Fin (k + 2))}
    (hQ : ∀ r, ∃ hx : mapCoord height (fun _ => t) (Q r) ∈ M, ∀ j, F.frame ⟨_, hx⟩ j =
      (bif c.get r then id else coordReflection row) (EuclideanSpace.single j.castSucc 1))
    (hrow : StrictMono fun r => Q r row) (hd : ∀ r j, Q r (depth j) = 1 / 2)
    (hM : ∀ x : M, x.1 height = t → ∃ r, x.1 = mapCoord height (fun _ => t) (Q r)) :
    F.HasSigns t c := by
  refine ⟨fun r => ⟨_, (hQ r).1⟩, fun r r' hr => ?_, Set.ext fun x => ⟨?_, fun hx => ?_⟩,
    fun r => ⟨fun j => ?_, (hQ r).2⟩⟩
  · simpa [mapCoord_of_ne, Fin.ext_iff] using hrow hr
  · rintro ⟨r, rfl⟩
    simp
  · obtain ⟨r, hr⟩ := hM x hx
    exact ⟨r, Subtype.ext hr.symm⟩
  · exact (mapCoord_of_ne (φ := fun _ => t) (Fin.castSucc_lt_last j.castSucc).ne (Q r)).trans
      (hd r j)

section Slice

variable [Finite α] [Finite β] {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {p : α ⊕ β → ℝ} {X : α ⊕ β → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {V : α ⊕ β → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
  {P : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))} {s : ℝ}

/-- Above or below the cube the curves are those of one end. -/
theorem exists_end_of_mem_track (h : IsFramedMotion p X V)
    (hE : HasEnds e P fun i t => X i (s, t)) (hV : HasEndFrames e fun i t => V i (s, t))
    (x : {x | (x, s) ∈ track X}) (hx : x.1 height ∉ Ioo (0 : ℝ) 1) :
    ∃ z : Fin a.length ⊕ Fin b.length, x.1 = mapCoord height (fun _ => x.1 height) (P z) ∧
      (h.framing s).frame x = endFrame z ∧
      z.elim (fun _ => x.1 height ≤ 0) fun _ => 1 ≤ x.1 height := by
  obtain ⟨x, hxT⟩ := x
  obtain ⟨i, t, ht⟩ := id hxT
  obtain rfl : X i (s, t) = x := ht
  obtain ⟨z, h1, h2, h3⟩ := hE.exists_end hV hx
  exact ⟨z, h1, (h.frameAt_apply _ s t).trans h2, h3⟩

/-- Every point of the vertical half-line beyond an end is on the curves. -/
theorem exists_mem_track (h : IsFramedMotion p X V) (hE : HasEnds e P fun i t => X i (s, t))
    (hV : HasEndFrames e fun i t => V i (s, t)) (z : Fin a.length ⊕ Fin b.length) {t : ℝ}
    (ht : z.elim (fun _ => t ≤ P z height) fun _ => P z height ≤ t) :
    ∃ hx : mapCoord height (fun _ => t) (P z) ∈ {x | (x, s) ∈ track X},
      (h.framing s).frame ⟨_, hx⟩ = endFrame z := by
  obtain ⟨u, h1, h2⟩ := hE.exists_eq_mapCoord hV z ht
  refine ⟨⟨_, u, h1⟩, ?_⟩
  show IsFramedMotion.frameAt V X (mapCoord height (fun _ => t) (P z), s) = _
  rw [← h1]
  exact (h.frameAt_apply _ s u).trans h2

/-- The framed tangle of the curves at one time. -/
def toFramedCurves (h : IsFramedMotion p X V)
    (hE : HasEnds e P fun i t => X i (s, t)) (hV : HasEndFrames e fun i t => V i (s, t)) :
    FramedCurves k a b where
  carrier := {x | (x, s) ∈ track X}
  isClosed_carrier := h.isClosed_track.preimage (by fun_prop)
  mem_Ioo := by
    rintro x ⟨i, t, ht⟩ l
    obtain rfl : X i (s, t) = x := ht
    exact hE.mem_Ioo i t l
  framing := h.framing s
  isUpright_bottom x hx t ht := by
    obtain ⟨z, h1, h2, h3⟩ := exists_end_of_mem_track h hE hV x fun h => h.1.not_ge hx
    rcases z with r | r
    · obtain ⟨h4, h5⟩ := exists_mem_track h hE hV (.inl r) (t := t) (le_trans ht (hE.bottom r).1)
      have h6 : mapCoord height (fun _ => t) x.1 = mapCoord height (fun _ => t) (P (.inl r)) := by
        rw [h1, mapCoord_mapCoord]
        rfl
      exact ⟨h6 ▸ h4, Eq.trans (by congr 2) (h5.trans h2.symm)⟩
    · exact absurd (h3.trans hx) (by norm_num)
  isUpright_top x hx t ht := by
    obtain ⟨z, h1, h2, h3⟩ := exists_end_of_mem_track h hE hV x fun h => h.2.not_ge hx
    rcases z with r | r
    · exact absurd (le_trans hx h3) (by norm_num)
    · obtain ⟨h4, h5⟩ := exists_mem_track h hE hV (.inr r) (t := t) (le_trans (hE.top r).2 ht)
      have h6 : mapCoord height (fun _ => t) x.1 = mapCoord height (fun _ => t) (P (.inr r)) := by
        rw [h1, mapCoord_mapCoord]
        rfl
      exact ⟨h6 ▸ h4, Eq.trans (by congr 2) (h5.trans h2.symm)⟩
  hasSigns_bottom := by
    refine hasSigns_of_forall (fun r => ?_) hE.strictMono_bottom (fun r => hE.depth_eq _)
      fun x hx => ?_
    · obtain ⟨h1, h2⟩ := exists_mem_track h hE hV (.inl r) (t := 0) (hE.bottom r).1
      exact ⟨h1, congrFun h2⟩
    · obtain ⟨r | r, h1, -, h3⟩ := exists_end_of_mem_track h hE hV x fun h => h.1.ne' hx
      · exact ⟨r, h1.trans (by rw [hx])⟩
      · exact absurd (h3.trans_eq hx) (by norm_num)
  hasSigns_top := by
    refine hasSigns_of_forall (fun r => ?_) hE.strictMono_top (fun r => hE.depth_eq _)
      fun x hx => ?_
    · obtain ⟨h1, h2⟩ := exists_mem_track h hE hV (.inr r) (t := 1) (hE.top r).2
      exact ⟨h1, congrFun h2⟩
    · obtain ⟨r | r, h1, -, h3⟩ := exists_end_of_mem_track h hE hV x fun h => h.2.ne hx
      · exact absurd (hx.symm.trans_le h3) (by norm_num)
      · exact ⟨r, h1.trans (by rw [hx])⟩

end Slice

/-- The tangle `M` consists of the curves `A` with the bases `V`. -/
structure IsTracedBy (M : FramedCurves k a b) (A : ι → ℝ → EuclideanSpace ℝ (Fin (k + 2)))
    (V : ι → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  mem_carrier_iff x : x ∈ M.carrier ↔ ∃ i t, A i t = x
  frame_apply i t (h : A i t ∈ M.carrier) : M.framing.frame ⟨A i t, h⟩ = V i t

/-- Two framed tangles that consist of the same curves with the same bases are equal. -/
theorem IsTracedBy.eq {M N : FramedCurves k a b} {A : ι → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {V : ι → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} (hM : IsTracedBy M A V)
    (hN : IsTracedBy N A V) : M = N :=
  eq_of_eqOn fun x _ => ⟨(hM.mem_carrier_iff x).trans (hN.mem_carrier_iff x).symm, fun h h' => by
    obtain ⟨i, t, rfl⟩ := (hM.mem_carrier_iff x).1 h
    rw [hM.frame_apply, hN.frame_apply]⟩

/-- **The framed tangles of moving framed curves are isotopic.** -/
theorem isIsotopic_of_isFramedMotion [Finite α] [Finite β]
    {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
    {p : α ⊕ β → ℝ} {X : α ⊕ β → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {V : α ⊕ β → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {P : ℝ → Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
    (h : IsFramedMotion p X V) (hE : ∀ s, HasEnds e (P s) fun i t => X i (s, t))
    (hV : ∀ s, HasEndFrames e fun i t => V i (s, t)) {M N : FramedCurves k a b}
    (hM : IsTracedBy M (fun i t => X i (0, t)) fun i t => V i (0, t))
    (hN : IsTracedBy N (fun i t => X i (1, t)) fun i t => V i (1, t)) : M.IsIsotopic N := by
  let F : ℝ → FramedCurves k a b := fun s => toFramedCurves h (hE s) (hV s)
  have hF : ∀ s, IsTracedBy (F s) (fun i t => X i (s, t)) fun i t => V i (s, t) := fun s =>
    ⟨fun x => Iff.rfl, fun i t _ => h.frameAt_apply i s t⟩
  refine ⟨F, (hF 0).eq hM, (hF 1).eq hN, h.isClosed_track, fun y => h.isSubmersiveOnAt_track, ?_⟩
  exact continuousOn_iff_continuous_restrict.1
    (h.continuousOn_track (F := IsFramedMotion.frameAt V X) h.continuous_frame
      fun i x => h.frameAt_apply i x.1 x.2)

end FieldTheoryResults.FramedCurves
