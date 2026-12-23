import Canon.HigherFusion.Ribbon.Proofs.Bead.HeadTurn
import Canon.HigherFusion.Ribbon.Proofs.BeadConfined

/-!
# The beads of a family

A member of a family with beads has finitely many beads, all between the outer intervals, and
near a parameter they are the values of finitely many continuous sections.  So what holds near
each bead for small radii holds for small radii at all beads over compact parameters.

## Main definitions

* `HigherFusion.Bead.IsBead c μ e`: the points that are beads.

## Main results

* `HigherFusion.Bead.exists_beadSections`: the sections.
* `HigherFusion.Bead.eventually_forall_beads`: uniformity over compact parameters.
-/

open Set Filter Function Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

/-- The point is a bead of the member. -/
def IsBead (c : ℕ) (μ : TangMember (beadPlane S) K) (e : Canon.Bordism.Ambient (2 + 1)) : Prop :=
  ∃ z, μ.label e = some z ∧ IsMiddle c z.1.1.2

/-- The beads of a family lie between the outer intervals. -/
theorem IsBead.between (hb : IsBeadFamily c v) {s : P} {e : Canon.Bordism.Ambient (2 + 1)}
    (he : IsBead c (v s) e) (i : Fin (2 + 1)) :
    (v s).base.hi i 0 < e.2 i ∧ e.2 i < (v s).base.lo i (Fin.last (K i)) := by
  obtain ⟨z, hz, hm⟩ := he
  obtain ⟨G, hG⟩ := hb.isTangFamily.isMemberFamily
  have hbox := (isParamFamilyIn_part G hG hb.isTangFamily).mem_box (e, s)
    ((Set.ext_iff.1 (fibre_part_eq_union G hG s) e).2 (hb.isTangFamily.mem_union hz)) i
  have h₀ := hb.avoidsIntervals s e z hz hm i 0
  have h₁ := hb.avoidsIntervals s e z hz hm i (Fin.last (K i))
  have hlo : ∀ j, G.grid.lo i j s = (v s).base.lo i j := fun j ↦
    congrFun (congrFun (congrArg (·.lo) (congrFun hG s)) i) j
  have hhi : ∀ j, G.grid.hi i j s = (v s).base.hi i j := fun j ↦
    congrFun (congrFun (congrArg (·.hi) (congrFun hG s)) i) j
  obtain ⟨hl, hr⟩ : e.2 i ∈ Ioo (G.grid.lo i 0 s) (G.grid.hi i (Fin.last (K i)) s) := hbox
  rw [hlo] at hl
  rw [hhi] at hr
  exact ⟨not_le.1 fun h ↦ h₀ ⟨hl.le, h⟩, not_le.1 fun h ↦ h₁ ⟨h, hr.le⟩⟩

/-- A member of a family with beads has finitely many. -/
theorem finite_setOf_isBead [T2Space P] (hb : IsBeadFamily c v) (s : P) :
    {e | IsBead c (v s) e}.Finite := by
  have hv := hb.isTangFamily
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  let C : Set ((Fin (2 + 1) → ℝ) × P) :=
    Icc (fun i ↦ G.grid.hi i 0 s) (fun i ↦ G.grid.lo i (Fin.last (K i)) s) ×ˢ {s}
  have hCI : C ⊆ G.grid.box := by
    rintro ⟨t, s'⟩ ⟨⟨hl, hr⟩, rfl⟩ i
    exact ⟨(G.grid.lo_lt_hi i 0 _).trans_le (hl i),
      (hr i).trans_lt (G.grid.lo_lt_hi i _ _)⟩
  have hT := (hM.proper (isCompact_Icc.prod isCompact_singleton) hCI).image continuous_fst
  refine (finite_beads hv hb.passingUp s hT ?_).subset fun e he ↦ ⟨?_, he⟩
  · rintro _ ⟨⟨e, s'⟩, ⟨he, -, rfl⟩, rfl⟩
    exact (Set.ext_iff.1 (fibre_part_eq_union G hG s') e).1 he
  · obtain ⟨z, hz, -⟩ := id he
    refine ⟨(e, s), ⟨(Set.ext_iff.1 (fibre_part_eq_union G hG s) e).2 (hv.mem_union hz),
      ⟨fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩, rfl⟩
    · have h : G.grid.hi i 0 s = (v s).base.hi i 0 :=
        congrFun (congrFun (congrArg (·.hi) (congrFun hG s)) i) 0
      exact h.trans_le (he.between hb i).1.le
    · have h : G.grid.lo i (Fin.last (K i)) s = (v s).base.lo i (Fin.last (K i)) :=
        congrFun (congrFun (congrArg (·.lo) (congrFun hG s)) i) _
      exact (he.between hb i).2.le.trans_eq h.symm

/-- **The sections of beads.** Near a parameter the beads are the values of continuous sections,
one for each bead at the parameter. -/
theorem exists_beadSections [T2Space P] (hb : IsBeadFamily c v) (s₀ : P) :
    ∃ (U : Set P) (B : {e // IsBead c (v s₀) e} → P → Canon.Bordism.Ambient (2 + 1)),
      IsOpen U ∧ s₀ ∈ U ∧ (∀ k, ContinuousOn (B k) U) ∧ (∀ k, B k s₀ = k.1) ∧
      ∀ s ∈ U, Injective (fun k ↦ B k s) ∧ {e | IsBead c (v s) e} = range fun k ↦ B k s := by
  have hv := hb.isTangFamily
  have : Finite {e // IsBead c (v s₀) e} := (finite_setOf_isBead hb s₀).to_subtype
  have hloc : ∀ k : {e // IsBead c (v s₀) e},
      ∃ (U : Set P) (W : Set (Canon.Bordism.Ambient (2 + 1)))
        (b : P → Canon.Bordism.Ambient (2 + 1)), IsOpen U ∧ s₀ ∈ U ∧ IsOpen W ∧ k.1 ∈ W ∧
        b s₀ = k.1 ∧ ContinuousOn b U ∧ ∀ s ∈ U, IsBead c (v s) (b s) ∧
          ∀ e ∈ W, IsBead c (v s) e → e = b s := by
    rintro ⟨e, z, hz, hm⟩
    obtain ⟨U, W, b, hU, hsU, hW, heW, hbe, hbc, hmem, huniq⟩ := exists_beadSection hv
      hb.passingUp hz hm (isUpwardVector_upwardUnit z) (innerSL ℝ (upwardUnit z)) (by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_upwardUnit]
        norm_num)
    refine ⟨U, W, b, hU, hsU, hW, heW, hbe, hbc, fun s hs ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨-, z', hz', he'⟩ := hmem s hs
      exact ⟨z', hz', he' ▸ hm⟩
    · rintro e' he' ⟨z', hz', hm'⟩
      exact (huniq s hs e' he' z' hz').1 hm'
  choose U W B hU hsU hW hkW hB₀ hBc hBU using hloc
  have hclosed := isClosed_setOf_exists_bead hv hb.avoidsIntervals
    (D := {x : totalSet fun s ↦ (v s).base | x.1.1 ∈ (⋃ k, W k)ᶜ})
    ((isOpen_iUnion hW).isClosed_compl.preimage
      (continuous_fst.comp continuous_subtype_val))
  have hev : ∀ᶠ s in 𝓝 s₀, (∀ k, s ∈ U k) ∧ Injective (fun k ↦ B k s) ∧
      ∀ e, IsBead c (v s) e → ∃ k, e ∈ W k := by
    refine (eventually_all.2 fun k ↦ (hU k).mem_nhds (hsU k)).and (Filter.Eventually.and ?_ ?_)
    · have hne : ∀ k k', k ≠ k' → ∀ᶠ s in 𝓝 s₀, B k s ≠ B k' s := fun k k' h ↦
        (((hBc k).continuousAt ((hU k).mem_nhds (hsU k))).prodMk
          ((hBc k').continuousAt ((hU k').mem_nhds (hsU k')))).preimage_mem_nhds
          (isClosed_diagonal.isOpen_compl.mem_nhds (by
            simpa [hB₀] using fun e ↦ h (Subtype.ext e)))
      filter_upwards [eventually_all.2 fun k ↦ eventually_all.2 fun k' ↦
        eventually_imp_distrib_left.2 (hne k k')] with s hs k k' he
      exact by_contra fun h ↦ hs k k' h he
    · have hs₀ : s₀ ∉ {s | ∃ x ∈ {x : totalSet fun s ↦ (v s).base | x.1.1 ∈ (⋃ k, W k)ᶜ},
          x.1.2 = s ∧ ∃ z, (v s).label x.1.1 = some z ∧ IsMiddle c z.1.1.2} := by
        rintro ⟨⟨⟨e, s⟩, he⟩, hx, rfl, z, hz, hm⟩
        exact hx (mem_iUnion.2 ⟨⟨e, z, hz, hm⟩, hkW ⟨e, z, hz, hm⟩⟩)
      filter_upwards [hclosed.isOpen_compl.mem_nhds hs₀] with s hs e he
      obtain ⟨z, hz, hm⟩ := he
      by_contra h
      exact hs ⟨⟨(e, s), hv.mem_union hz⟩, fun h' ↦ h (mem_iUnion.1 h'), rfl, z, hz, hm⟩
  obtain ⟨U', hU's, hU', hsU'⟩ := _root_.mem_nhds_iff.1 hev
  refine ⟨U', B, hU', hsU', fun k ↦ (hBc k).mono fun s hs ↦ (hU's hs).1 k, hB₀,
    fun s hs ↦ ⟨(hU's hs).2.1, Set.ext fun e ↦ ⟨fun he ↦ ?_, ?_⟩⟩⟩
  · obtain ⟨k, hk⟩ := (hU's hs).2.2 e he
    exact ⟨k, ((hBU k s ((hU's hs).1 k)).2 e hk he).symm⟩
  · rintro ⟨k, rfl⟩
    exact (hBU k s ((hU's hs).1 k)).1

/-- **Uniformity at the beads.** What holds near each bead for small values of a filter holds for
small values at all beads over compact parameters. -/
theorem eventually_forall_beads [CompactSpace P] [T2Space P] (hb : IsBeadFamily c v) {ι : Type*}
    {l : Filter ι} {R : ι → P → Canon.Bordism.Ambient (2 + 1) → Prop}
    (h : ∀ s₀ e₀, IsBead c (v s₀) e₀ →
      ∀ᶠ q in l ×ˢ 𝓝 (s₀, e₀), IsBead c (v q.2.1) q.2.2 → R q.1 q.2.1 q.2.2) :
    ∀ᶠ r in l, ∀ s e, IsBead c (v s) e → R r s e := by
  suffices h' : ∀ᶠ r in l, ∀ s ∈ (univ : Set P), ∀ e, IsBead c (v s) e → R r s e from
    h'.mono fun r hr s ↦ hr s (mem_univ s)
  refine isCompact_univ.induction_on (p := fun A ↦ ∀ᶠ r in l, ∀ s ∈ A, ∀ e,
    IsBead c (v s) e → R r s e) (by simp) (fun A A' hAA' hA ↦ hA.mono fun r hr s hs ↦
      hr s (hAA' hs)) (fun A A' hA hA' ↦ ?_) fun s₀ _ ↦ ?_
  · filter_upwards [hA, hA'] with r hr hr' s hs
    exact hs.elim (hr s) (hr' s)
  have : Finite {e // IsBead c (v s₀) e} := (finite_setOf_isBead hb s₀).to_subtype
  obtain ⟨U, B, hU, hsU, hBc, -, hBU⟩ := exists_beadSections hb s₀
  have hbead : ∀ k, IsBead c (v s₀) (B k s₀) := fun k ↦
    (Set.ext_iff.1 (hBU s₀ hsU).2 _).2 ⟨k, rfl⟩
  have hk : ∀ k, ∀ᶠ q in l ×ˢ 𝓝 s₀, IsBead c (v q.2) (B k q.2) → R q.1 q.2 (B k q.2) :=
    fun k ↦ (tendsto_fst.prodMk ((continuousAt_id.prodMk
      ((hBc k).continuousAt (hU.mem_nhds hsU))).tendsto.comp tendsto_snd)).eventually
        (h s₀ _ (hbead k))
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1
    ((eventually_all.2 hk).and (tendsto_snd.eventually (hU.mem_nhds hsU)))
  refine ⟨{s | pb s}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun r hr s hs e he ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (Set.ext_iff.1 (hBU s (hp hr hs).2).2 e).1 he
  exact (hp hr hs).1 k he

end HigherFusion.Bead

end
