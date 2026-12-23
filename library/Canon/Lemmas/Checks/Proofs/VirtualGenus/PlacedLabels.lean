/-
The faces of paired points as labels beside the projection of a link.
-/
import Canon.Lemmas.Checks.Proofs.VirtualGenus.Labels
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CirclePlacing
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Complexity

/-!
# The faces of placed points beside the projection

Paired points that are placed on the projection of a link divide it into edges.  Each side of an
edge belongs to a face, that is, to a cycle of the face permutation.  These faces are labels on the
sides of the projection, so they spread over a neighbourhood of it.

## Main results

* `Canon.FollowsCircles.exists_edge`: the edge of a parameter.
* `Canon.SurfaceLink.IsPlacing.exists_face`: the face near a point beside the projection.
-/

noncomputable section

open Set Filter Function Equiv.Perm
open scoped Topology

namespace Canon

variable {n : ℕ} {P : Type} {τ : Equiv.Perm P} {v : P → Fin n × ℝ}

/-- Every parameter lies on one edge, behind the point at which it begins. -/
theorem FollowsCircles.exists_edge [Finite P] (h : FollowsCircles τ v) :
    ∃ e : Fin n → ℝ → P, ∀ i t q, e i t = q ↔
      (v q).1 = i ∧ circleGap (v q).2 t ≤ circleGap (v q).2 (v (τ q)).2 := by
  have key : ∀ i t, ∃! q, (v q).1 = i ∧ circleGap (v q).2 t ≤ circleGap (v q).2 (v (τ q)).2 := by
    intro i t
    obtain ⟨q₀, hq₀⟩ := h.exists_mem i
    obtain ⟨q, hq, hmin⟩ := Set.exists_min_image {q | (v q).1 = i} (fun q => circleGap (v q).2 t)
      (toFinite _) ⟨q₀, hq₀⟩
    rw [mem_ofPred_eq] at hq
    have hle : circleGap (v q).2 t ≤ circleGap (v q).2 (v (τ q)).2 := by
      by_contra! hlt
      have h1 := hmin (τ q) ((h.component_next q).trans hq)
      rw [circleGap_sub hlt] at h1
      linarith [circleGap_pos (v q).2 (v (τ q)).2]
    refine ⟨q, ⟨hq, hle⟩, fun q' ⟨hq', hle'⟩ => ?_⟩
    by_contra hne
    have hno : ¬∃ k : ℤ, (v q).2 = (v q').2 + k := fun hk =>
      hne (h.eq_of_sameParam q' q ⟨hq'.trans hq.symm, hk⟩)
    have h1 := hle.trans (h.next_le q q' (hq'.trans hq.symm))
    have h2 := hle'.trans (h.next_le q' q (hq.trans hq'.symm))
    rw [circleGap_swap hno] at h2
    obtain ⟨k, hk⟩ := exists_add_circleGap (v q).2 t
    obtain ⟨l, hl⟩ := exists_add_circleGap (v q').2 t
    obtain ⟨m, hm⟩ := exists_add_circleGap (v q).2 (v q').2
    have h3 : ((k - l - m : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by
      push_cast
      linarith [circleGap_pos (v q').2 t]
    have h4 : ((-1 : ℤ) : ℝ) < ((k - l - m : ℤ) : ℝ) := by
      push_cast
      linarith [circleGap_pos (v q).2 t]
    rw [Int.cast_lt] at h3 h4
    omega
  choose e he he' using key
  exact ⟨e, fun i t q => ⟨fun h => h ▸ he i t, fun h => (he' i t q h).symm⟩⟩

namespace PairedPoints

variable {Q : Type*} (A : PairedPoints Q) (τ : Equiv.Perm Q)

/-- The face on a side of the edge that leaves a point or of the one that enters it: the face of the
end on the right, or of the next end anticlockwise round the crossing. -/
private def sideFace (q : Q) (after left : Bool) : Quotient (SameCycle.setoid (A.face τ)) :=
  if after = left then ⟦A.turn (q, after)⟧ else ⟦(q, after)⟧

/-- The faces on the two sides of an edge are the same from either of its ends. -/
private theorem sideFace_next (q : Q) (left : Bool) :
    A.sideFace τ (τ q) false left = A.sideFace τ q true left := by
  cases left
  · exact Quotient.sound (s := SameCycle.setoid (A.face τ)) (SameCycle.symm ⟨1, rfl⟩)
  · refine Quotient.sound (s := SameCycle.setoid (A.face τ)) ⟨1, ?_⟩
    rw [zpow_one, face_apply, edgeEnd_false, τ.symm_apply_apply]

/-- At a point on no crossing the faces before and after it are the same. -/
private theorem sideFace_of_mate_eq {q : Q} (h : A.mate q = q) (after left : Bool) :
    A.sideFace τ q after left = A.sideFace τ q true left := by
  cases after <;> cases left <;> simp [sideFace, turn, h]

/-- At a crossing each of the four faces has its two names. -/
private theorem sideFace_mate {q : Q} (h : A.mate q ≠ q) (hf : A.flips q = false) (s s' : Bool) :
    A.sideFace τ (A.mate q) s' (!s) = A.sideFace τ q s s' := by
  have h' : A.mate (A.mate q) ≠ A.mate q := A.mate_ne_iff.2 h
  have hf' := A.flips_mate h
  cases s <;> cases s' <;> simp [sideFace, turn, h, hf, hf', A.mate_mate, h.symm]

end PairedPoints

namespace SurfaceLink.IsPlacing

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S} {A : PairedPoints P}
  {v : P → Fin L.numComponents × ℝ} {e : Fin L.numComponents → ℝ → P}

/-- The face beside a parameter close to a placed point. -/
private theorem eventually_sideFace
    (he : ∀ i t q, e i t = q ↔ (v q).1 = i ∧
      circleGap (v q).2 t ≤ circleGap (v q).2 (v (τ q)).2)
    (hc : ∀ q, (v (τ q)).1 = (v q).1) {q : P} {a : Fin L.numComponents × ℝ}
    (ha : SameParam (v q) a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ s left,
      A.sideFace τ (e a.1 (a.2 + sideSign s * x)) true left = A.sideFace τ q s left := by
  obtain ⟨h1, k, hk⟩ := ha
  have hs := circleGap_pos (v (τ.symm q)).2 (v q).2
  filter_upwards [Ioo_mem_nhdsGT (circleGap_pos (v q).2 (v (τ q)).2), Ioo_mem_nhdsGT hs]
    with x hx hx' s left
  cases s
  · have h2 : e a.1 (a.2 + sideSign false * x) = τ.symm q := by
      refine (he _ _ _).2 ⟨?_, ?_⟩
      · rw [← hc, τ.apply_symm_apply, h1]
      · obtain ⟨l, hl⟩ := exists_add_circleGap (v (τ.symm q)).2 (v q).2
        rw [τ.apply_symm_apply, circleGap_eq (d := circleGap (v (τ.symm q)).2 (v q).2 - x)
          (by linarith [hx'.2]) (by linarith [hx'.1, circleGap_le_one (v (τ.symm q)).2 (v q).2])
          ⟨l - k, by simp only [sideSign]; push_cast; simp; linarith⟩]
        linarith [hx'.1]
    rw [h2, ← A.sideFace_next, τ.apply_symm_apply]
  · have h2 : e a.1 (a.2 + sideSign true * x) = q := by
      refine (he _ _ _).2 ⟨h1, ?_⟩
      rw [circleGap_eq (d := x) hx.1 (by linarith [hx.2, circleGap_le_one (v q).2 (v (τ q)).2])
        ⟨-k, by simp only [sideSign]; push_cast; simp; linarith⟩]
      exact hx.2.le
    rw [h2]

/-- A parameter is inside its edge or at the end of it. -/
private theorem mem_or_sameParam (hp : L.IsPlacing A τ v)
    (he : ∀ i t q, e i t = q ↔ (v q).1 = i ∧
      circleGap (v q).2 t ≤ circleGap (v q).2 (v (τ q)).2) (i : Fin L.numComponents) (t : ℝ) :
    (∃ u ∈ Ioo (v (e i t)).2 ((v (e i t)).2 + circleGap (v (e i t)).2 (v (τ (e i t))).2),
      SameParam ((v (e i t)).1, u) (i, t)) ∨ SameParam (v (τ (e i t))) (i, t) := by
  obtain ⟨h1, hle⟩ := (he i t _).1 rfl
  obtain ⟨k, hk⟩ := exists_add_circleGap (v (e i t)).2 t
  rcases hle.lt_or_eq with hlt | heq
  · exact .inl ⟨(v (e i t)).2 + circleGap (v (e i t)).2 t,
      ⟨by linarith [circleGap_pos (v (e i t)).2 t], by linarith⟩, h1, -k, by push_cast; linarith⟩
  · obtain ⟨l, hl⟩ := exists_eq_add_of_circleGap_eq heq
    exact .inr ⟨(hp.next _).1.trans h1, l, hl⟩

/-- Inside an edge there is no double point. -/
private theorem not_isDoublePoint_of_mem (hp : L.IsPlacing A τ v) (q : P) :
    ∀ u ∈ Ioo (v q).2 ((v q).2 + circleGap (v q).2 (v (τ q)).2), ¬L.IsDoublePoint ((v q).1, u) := by
  obtain ⟨-, δ, h0, hδ, hno⟩ := hp.next q
  have hδ' : circleGap (v q).2 (v (τ q)).2 ≤ δ := by
    rcases le_total δ 1 with h1 | h1
    · exact (circleGap_eq h0 h1 hδ).le
    · exact (circleGap_le_one _ _).trans h1
  exact fun u hu => hno u ⟨hu.1, by linarith [hu.2]⟩

/-- The faces are labels on the sides of the projection. -/
private theorem isSideLabelling (hL : L.IsGeneric) (hv : FollowsCircles τ v)
    (hp : L.IsPlacing A τ v)
    (he : ∀ i t q, e i t = q ↔ (v q).1 = i ∧
      circleGap (v q).2 t ≤ circleGap (v q).2 (v (τ q)).2) :
    L.IsSideLabelling fun i t left => A.sideFace τ (e i t) true left := by
  have hdouble : ∀ q, A.mate q ≠ q → L.IsDoublePoint (v q) := fun q hq =>
    L.isDoublePoint_of_shadow_eq (hp.shadow_mate q hq) fun h => hq (hv.eq_of_sameParam _ _ h)
  refine ⟨fun i t k => ?_, fun i t hnd => ?_, fun a b hab hpos => ?_⟩
  · have h : e i (t + k) = e i t := by
      refine (he _ _ _).2 ?_
      rw [circleGap_add_int_right]
      exact (he i t _).1 rfl
    rw [h]
  · rcases hp.mem_or_sameParam he i t with ⟨u, hu, h1, k, hk⟩ | h
    · have htu : t - k = u := by simp only at hk; linarith
      filter_upwards [(isOpen_Ioo.preimage (continuous_sub_right (k : ℝ))).mem_nhds
        (show t - k ∈ Ioo _ _ from htu ▸ hu)] with t' ht'
      rw [mem_preimage, mem_Ioo] at ht'
      have h2 : e i t' = e i t := by
        refine (he _ _ _).2 ⟨h1, ?_⟩
        rw [circleGap_eq (d := t' - k - (v (e i t)).2) (by linarith [ht'.1])
          (by linarith [ht'.2, circleGap_le_one (v (e i t)).2 (v (τ (e i t))).2])
          ⟨-k, by push_cast; ring⟩]
        linarith [ht'.2]
      rw [h2]
    · have hm : A.mate (τ (e i t)) = τ (e i t) := by
        by_contra hm
        exact hnd (L.isDoublePoint_congr h (hdouble _ hm))
      have h1 := eventually_ne_of_sideSign (t := t) (R := fun u => ∀ left,
        A.sideFace τ (e i u) true left = A.sideFace τ (τ (e i t)) true left)
        ((eventually_sideFace (A := A) he hv.component_next h).mono fun x hx s left =>
          (hx s left).trans (A.sideFace_of_mate_eq τ hm s left))
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with u hu
      funext left
      by_cases hut : u = t
      · rw [hut]
      · exact (hu hut left).trans ((A.sideFace_of_mate_eq τ hm false left).symm.trans
          (A.sideFace_next τ _ left))
  · have hne : ¬SameParam a b := fun h => by
      rw [L.shadowVelocity_eq_of_sameParam h] at hpos
      exact (linearIndependent_of_isPositiveFrame hpos).injective.ne
        (show (0 : Fin 2) ≠ 1 by decide) rfl
    obtain ⟨q, hq, hqa⟩ : ∃ q, A.mate q ≠ q ∧ SameParam (v q) a := by
      have hd : L.IsDoublePoint a := L.isDoublePoint_of_shadow_eq hab.symm fun h => hne h.symm
      rcases hp.mem_or_sameParam he a.1 a.2 with ⟨u, hu, h⟩ | h
      · exact absurd (L.isDoublePoint_congr h.symm hd) (hp.not_isDoublePoint_of_mem _ u hu)
      · exact ⟨_, fun hm => hp.not_isDoublePoint _ hm (L.isDoublePoint_congr h.symm hd), h⟩
    have hsh : L.shadow (v (A.mate q)).1 (v (A.mate q)).2 = L.shadow a.1 a.2 :=
      (hp.shadow_mate q hq).trans (L.shadow_eq_of_sameParam hqa)
    have hqb : SameParam (v (A.mate q)) b := (hL.sameParam_or_of_shadow_eq hab hne hsh).resolve_left
      fun h => hq (hv.eq_of_sameParam _ _ (h.trans hqa.symm))
    have hf : A.flips q = false := by
      refine (hp.positive_iff q hq).1 ?_
      rwa [L.shadow_eq_of_sameParam hqa, L.shadowVelocity_eq_of_sameParam hqa,
        L.shadowVelocity_eq_of_sameParam hqb]
    refine ⟨A.sideFace τ q, ?_⟩
    filter_upwards [eventually_sideFace (A := A) he hv.component_next hqa,
      eventually_sideFace (A := A) he hv.component_next hqb] with x hx hx' s s'
    exact ⟨hx s s', (hx' s' (!s)).trans (A.sideFace_mate τ hq hf s s')⟩

/-- The region on a side of an edge is that of an end whose face is the face on this side. -/
private theorem exists_end (hL : L.IsGeneric) (hp : L.IsPlacing A τ v)
    (he : ∀ i t q, e i t = q ↔ (v q).1 = i ∧
      circleGap (v q).2 t ≤ circleGap (v q).2 (v (τ q)).2) {i : Fin L.numComponents} {t : ℝ}
    (hnd : ¬L.IsDoublePoint (i, t)) (left : Bool) :
    ∃ X : P × Bool, ⟦X⟧ = A.sideFace τ (e i t) true left ∧
      L.endRegion v X = L.sideRegion i t left ∧ (X.1 = e i t ∨ X.1 = A.mate (e i t)) := by
  have h : L.edgeRegion (v (e i t)).1 (v (e i t)).2 true left = L.sideRegion i t left := by
    rcases hp.mem_or_sameParam he i t with ⟨u, hu, h1, k, hk⟩ | h
    · rw [edgeRegion_eq_right hL (hp.not_isDoublePoint_of_mem _) left hu]
      simp only at h1 hk
      rw [h1, hk, L.sideRegion_add_int]
    · rw [← edgeRegion_next hL hp, L.edgeRegion_eq_of_sameParam h, edgeRegion_eq_sideRegion hL hnd]
  cases left
  · exact ⟨(e i t, true), rfl, h, .inl rfl⟩
  · refine ⟨A.turn (e i t, true), rfl, (endRegion_turn hL hp _).trans h, ?_⟩
    by_cases hm : A.mate (e i t) = e i t
    · exact .inl (by simp [PairedPoints.turn, hm])
    · exact .inr (by simp [PairedPoints.turn, hm])

/-- **The faces near the projection.**  For paired points placed on the projection of a link there
is a function from the surface to the faces that is locally constant near the projection and off it.
Its value at a point there is the face of an end whose region is that of the point, and every face
is taken arbitrarily close to the projection in the region of its ends. -/
theorem exists_face [Finite P] [Nonempty P] (hL : L.IsGeneric) (hv : FollowsCircles τ v)
    (hp : L.IsPlacing A τ v) :
    ∃ m : S.carrier → Quotient (SameCycle.setoid (A.face τ)),
      (∀ y ∈ L.shadowImage, ∀ᶠ w in 𝓝 y, w ∉ L.shadowImage → (∀ᶠ w' in 𝓝 w, m w' = m w) ∧
        ∃ (X : P × Bool) (q : P) (t : ℝ), ⟦X⟧ = m w ∧
          L.endRegion v X = connectedComponentIn L.shadowImageᶜ w ∧
          (X.1 = q ∨ X.1 = A.mate q) ∧ L.shadow (v q).1 t = y) ∧
      ∀ X : P × Bool, ∃ x ∉ L.shadowImage, L.endRegion v X = connectedComponentIn L.shadowImageᶜ x ∧
        ∃ y ∈ L.shadowImage, ∃ᶠ w in 𝓝 y, w ∈ L.endRegion v X ∧ m w = ⟦X⟧ := by
  obtain ⟨e, he⟩ := hv.exists_edge
  have : Nonempty (Quotient (SameCycle.setoid (A.face τ))) := ⟨⟦(Classical.arbitrary P, true)⟧⟩
  obtain ⟨m, hm, hm'⟩ := (isSideLabelling hL hv hp he).exists_label hL
  refine ⟨m, fun y hy => (hm y hy).mono fun w hw hwΓ => ?_, fun X => ?_⟩
  · obtain ⟨h1, i, t, t', left, h2, h3, h4, h5⟩ := hw hwΓ
    obtain ⟨X, hX, hr, hX'⟩ := exists_end hL hp he h3 left
    obtain ⟨δ, hδ, z, -, -, hz⟩ := exists_sideRegion_near hL h3 left
    have hz' := hz 0 (by simpa using hδ)
    rw [add_zero] at hz'
    refine ⟨h1, X, e i t, t', hX.trans h5, ?_, hX', by rwa [((he i t _).1 rfl).1]⟩
    rw [hr, hz', connectedComponentIn_eq (hz' ▸ h4)]
  · obtain ⟨q, left, hq⟩ : ∃ q left, A.sideFace τ q true left = ⟦X⟧ := by
      obtain ⟨q, _ | _⟩ := X
      · exact ⟨τ.symm q, true, by rw [← A.sideFace_next, τ.apply_symm_apply]; rfl⟩
      · exact ⟨q, false, rfl⟩
    have hpos := circleGap_pos (v q).2 (v (τ q)).2
    have hle := circleGap_le_one (v q).2 (v (τ q)).2
    have hnd := hp.not_isDoublePoint_of_mem q ((v q).2 + circleGap (v q).2 (v (τ q)).2 / 2)
      ⟨by linarith, by linarith⟩
    have heq : e (v q).1 ((v q).2 + circleGap (v q).2 (v (τ q)).2 / 2) = q := by
      refine (he _ _ _).2 ⟨rfl, ?_⟩
      rw [circleGap_eq (half_pos hpos) (by linarith) ⟨0, by simp⟩]
      linarith
    obtain ⟨X', hX', hr, -⟩ := exists_end (A := A) hL hp he hnd left
    rw [heq, hq] at hX'
    rw [← endRegion_eq_of_sameCycle hL hp (Quotient.exact hX'), hr]
    obtain ⟨δ, hδ, x, hx, -, hz⟩ := exists_sideRegion_near hL hnd left
    have hz' := hz 0 (by simpa using hδ)
    rw [add_zero] at hz'
    exact ⟨x, hx, hz', _, mem_iUnion.2 ⟨_, _, rfl⟩,
      (hm' _ _ hnd left).mono fun w hw => ⟨hw.1, by rw [hw.2, heq, hq]⟩⟩

/-- Curves that meet belong to points of one piece. -/
theorem pieceSetoid_of_shadow_eq [Finite P] (hL : L.IsGeneric) (hv : FollowsCircles τ v)
    (hp : L.IsPlacing A τ v) {q q' : P} {t t' : ℝ}
    (h : L.shadow (v q).1 t = L.shadow (v q').1 t') : A.pieceSetoid τ q q' := by
  have hτ : ∀ q, A.pieceSetoid τ q (τ q) := fun q => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hm : ∀ q, A.pieceSetoid τ q (A.mate q) := fun q => Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hcirc : ∀ {q q' : P}, (v q').1 = (v q).1 → A.pieceSetoid τ q q' := fun {q q'} h => by
    obtain ⟨k, -, rfl, -⟩ := hv.exists_iterate h
    clear h
    induction k with
    | zero => exact (A.pieceSetoid τ).refl' _
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (A.pieceSetoid τ).trans' ih (hτ _)
  by_cases hs : SameParam ((v q).1, t) ((v q').1, t')
  · exact hcirc hs.1.symm
  obtain ⟨e, he⟩ := hv.exists_edge
  have hd : L.IsDoublePoint ((v q).1, t) :=
    L.isDoublePoint_of_shadow_eq h.symm fun h => hs h.symm
  obtain ⟨r, hr, hrq⟩ : ∃ r, A.mate r ≠ r ∧ SameParam (v r) ((v q).1, t) := by
    rcases hp.mem_or_sameParam he (v q).1 t with ⟨u, hu, h⟩ | h
    · exact absurd (L.isDoublePoint_congr h.symm hd) (hp.not_isDoublePoint_of_mem _ u hu)
    · exact ⟨_, fun hm => hp.not_isDoublePoint _ hm (L.isDoublePoint_congr h.symm hd), h⟩
  have hrm : SameParam (v (A.mate r)) ((v q').1, t') :=
    (hL.sameParam_or_of_shadow_eq (p := ((v q).1, t)) (q := ((v q').1, t')) h hs
      ((hp.shadow_mate r hr).trans (L.shadow_eq_of_sameParam hrq))).resolve_left
        fun h => hr (hv.eq_of_sameParam _ _ (h.trans hrq.symm))
  exact (A.pieceSetoid τ).trans' (hcirc hrq.1) ((A.pieceSetoid τ).trans' (hm r) (hcirc hrm.1.symm))

end SurfaceLink.IsPlacing

end Canon

end
