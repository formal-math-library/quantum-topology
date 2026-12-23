import Canon.CobordismLow.DimensionOne.Proofs.Open.MemberWindow
import Canon.CobordismLow.DimensionOne.Proofs.Open.ToLists

/-!
# A list of crossings on its arc

A family restricted to a smaller box about the same centres has the same crossings.  When the
centres are distinct, the crossings of one list are the points at the centres on one arc of the
larger family, met at increasing flow times.

## Main definitions

* `CobordismLow.DimensionOne.IsShrinking`: a family restricted to a smaller box about the same
  centres.

## Main results

* `CobordismLow.DimensionOne.IsShrinking.exists_listArc`: the arc of a list.
* `CobordismLow.DimensionOne.IsShrinking.exists_crossing_mem_component`: every component in the
  window has a crossing.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ σ' : BordismFamily 1 m k a.len}

/-- A framed family is another one restricted to a smaller box about the same centres. -/
structure IsShrinking (φ : Framing σ.total) (φ' : Framing σ'.total) : Prop where
  part_eq : ∀ β, σ'.part β = σ.part β ∩ timeParam ⁻¹' σ'.intervals.box
  mid_eq : ∀ j s, (σ'.intervals 0).midTime j s = (σ.intervals 0).midTime j s
  strictMono_mid : ∀ s, StrictMono fun j ↦ (σ.intervals 0).midTime j s
  vec_eq : ∀ p (hp : p ∈ σ.total) (hp' : p ∈ σ'.total), φ'.vec ⟨p, hp'⟩ = φ.vec ⟨p, hp⟩

namespace IsShrinking

variable {φ : Framing σ.total} {φ' : Framing σ'.total} (h : IsShrinking φ φ')
  {s : Canon.TopologicalSimplex a.len}

include h

/-- The points of the restricted family. -/
theorem mem_total_iff {p : Point 1 a.len} :
    p ∈ σ'.total ↔ p ∈ σ.total ∧ timeParam p ∈ σ'.intervals.box := by
  simp only [BordismFamily.total, mem_iUnion, h.part_eq, mem_inter_iff, mem_preimage,
    exists_and_right]

/-- A time between the outer centres is in the smaller box. -/
theorem timeParam_mem_box {e : Canon.Bordism.Ambient 1}
    (he : e.2 0 ∈ Icc ((σ.intervals 0).midTime 0 s) ((σ.intervals 0).midTime (Fin.last _) s)) :
    timeParam ((e, s) : Point 1 a.len) ∈ σ'.intervals.box := fun i ↦ by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [← h.mid_eq, ← h.mid_eq] at he
  exact ⟨((σ'.intervals 0).midTime_mem_Ioo 0 s).1.trans_le he.1,
    he.2.trans_lt ((σ'.intervals 0).midTime_mem_Ioo _ s).2⟩

/-- A path of the restricted family is one of the family. -/
theorem flows {e e' : Canon.Bordism.Ambient 1} (hf : Flows φ' s e e') : Flows φ s e e' := by
  obtain ⟨γ, c, d, hcd, hγ, rfl, rfl⟩ := hf
  refine ⟨γ, c, d, hcd, fun x hx ↦ ⟨(h.mem_total_iff.1 (hγ.mem hx)).1, fun L ↦ ?_⟩, rfl, rfl⟩
  have := (hγ x hx).2 L
  rwa [framingVec_of_mem φ' (hγ.mem hx), h.vec_eq _ (h.mem_total_iff.1 (hγ.mem hx)).1,
    ← framingVec_of_mem φ] at this

/-- A path whose times lie between the outer centres is one of the restricted family. -/
theorem isFramingPath {γ : ℝ → Canon.Bordism.Ambient 1} {X : Set ℝ} (hγ : IsFramingPath φ s γ X)
    (hX : ∀ x ∈ X, (γ x).2 0 ∈
      Icc ((σ.intervals 0).midTime 0 s) ((σ.intervals 0).midTime (Fin.last _) s)) :
    IsFramingPath φ' s γ X := fun x hx ↦ by
  have hm : (γ x, s) ∈ σ'.total :=
    h.mem_total_iff.2 ⟨hγ.mem hx, h.timeParam_mem_box (hX x hx)⟩
  refine ⟨hm, fun L ↦ ?_⟩
  have := (hγ x hx).2 L
  rwa [framingVec_of_mem φ (hγ.mem hx), ← h.vec_eq _ (hγ.mem hx) hm, ← framingVec_of_mem φ'] at this

omit h in
/-- The time of the point of a crossing. -/
theorem time_crossingPos (p : Lists.Pt (k 0)) :
    (crossingPos σ' s p).1.2 0 = (σ'.intervals 0).midTime p.1.1 s :=
  rfl

/-- In a window every component has a crossing. -/
theorem exists_crossing_mem_component (hσ : HasNoCompactPiece σ) {e : Canon.Bordism.Ambient 1}
    (he : e ∈ memberAt σ s) {α β : ℝ} (hα₀ : (σ.intervals 0).lo 0 s < α)
    (hα : α < (σ.intervals 0).midTime 0 s) (hβ : (σ.intervals 0).midTime (Fin.last _) s < β)
    (hβ₀ : β < (σ.intervals 0).hi (Fin.last _) s) :
    ∃ q, IsCrossing σ' φ' s q ∧
      (crossingPos σ' s q).1 ∈ connectedComponentIn (memberAt σ s) e := by
  obtain ⟨γ, x₀, x₁, hlt, hγ, -, himg, h₀, -, -⟩ := exists_windowArc φ hσ he hα₀ hα hβ hβ₀
  have hm := (σ.intervals 0).monotone_midTime s (Fin.zero_le (Fin.last (k 0)))
  -- the arc meets the window of the centres and comes from outside
  obtain ⟨z, hz, j, hzj⟩ : ∃ z ∈ Icc x₀ x₁, ∃ j, (γ z).2 0 = (σ.intervals 0).midTime j s := by
    obtain ⟨I, δ, hI, hIc, h0, hδ0, hδ, hδimg, -, -, hprop⟩ := exists_arc φ hσ he
    obtain ⟨y, hy, hyt⟩ := exists_time_mem_Icc φ hI hIc ⟨0, h0⟩ hδ hprop (hα₀.trans hα)
      ((σ.intervals 0).midTime_mem_Ioo 0 s).2.le hm ((σ.intervals 0).midTime_mem_Ioo _ s).1.le
      (hβ.trans hβ₀)
    obtain ⟨x, hx, hxy⟩ := himg.symm.subset
      ⟨hδimg.subset (mem_image_of_mem δ hy),
        show (δ y).2 0 ∈ Icc α β from ⟨hα.le.trans hyt.1, hyt.2.trans hβ.le⟩⟩
    have hcont : ContinuousOn (fun z ↦ (γ z).2 0) (Icc x₀ x) := fun z hz ↦
      (hγ.hasDerivWithinAt_time ⟨hz.1, hz.2.trans hx.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc le_rfl hx.2)
    rcases h₀ with h₀ | h₀
    · obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc hx.1 hcont
        (show (σ.intervals 0).midTime 0 s ∈ Icc ((γ x₀).2 0) ((γ x).2 0) from
          ⟨h₀ ▸ hα.le, hxy ▸ hyt.1⟩)
      exact ⟨z, ⟨hz.1, hz.2.trans hx.2⟩, 0, hzt⟩
    · obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc' hx.1 hcont
        (show (σ.intervals 0).midTime (Fin.last _) s ∈ Icc ((γ x).2 0) ((γ x₀).2 0) from
          ⟨hxy ▸ hyt.2, h₀ ▸ hβ.le⟩)
      exact ⟨z, ⟨hz.1, hz.2.trans hx.2⟩, _, hzt⟩
  have hmid : (γ z).2 0 = (σ'.intervals 0).midTime j s := hzj.trans (h.mid_eq j s).symm
  have hmem : (γ z, s) ∈ σ'.total := h.mem_total_iff.2 ⟨hγ.mem hz, h.timeParam_mem_box
    (hzj ▸ ⟨(σ.intervals 0).monotone_midTime s (Fin.zero_le j),
      (σ.intervals 0).monotone_midTime s (Fin.le_last j)⟩)⟩
  have hpos : crossingPos σ' s (crossingPt σ' φ' ⟨(γ z, s), hmem, hmid⟩) = (γ z, s) :=
    crossingPos_crossingPt σ' φ' ⟨(γ z, s), hmem, hmid⟩
  refine ⟨_, isCrossing_crossingPt ⟨(γ z, s), hmem, hmid⟩, ?_⟩
  rw [hpos]
  exact (himg.subset (mem_image_of_mem γ hz)).1

/-- The crossings of a list are the points at the centres of one arc, in increasing order. -/
theorem exists_listArc (hσ : HasNoCompactPiece σ) (hσ' : HasNoCompactPiece σ')
    {c : List (Lists.Pt (k 0))} (hc : Lists.IsClass (crossingPts σ' φ' s) (Before σ' φ' s) c)
    {α β : ℝ} (hα₀ : (σ.intervals 0).lo 0 s < α) (hα : α < (σ.intervals 0).midTime 0 s)
    (hβ : (σ.intervals 0).midTime (Fin.last _) s < β)
    (hβ₀ : β < (σ.intervals 0).hi (Fin.last _) s) :
    ∃ (γ : ℝ → Canon.Bordism.Ambient 1) (x₀ x₁ : ℝ) (x : Fin c.length → ℝ), x₀ < x₁ ∧
      IsFramingPath φ s γ (Icc x₀ x₁) ∧ InjOn γ (Icc x₀ x₁) ∧
      (∀ e : Fin c.length, γ '' Icc x₀ x₁ =
        connectedComponentIn (memberAt σ s) (crossingPos σ' s c[e]).1 ∩
          (fun e ↦ e.2 0) ⁻¹' Icc α β) ∧
      ((γ x₀).2 0 = α ∨ (γ x₀).2 0 = β) ∧ ((γ x₁).2 0 = α ∨ (γ x₁).2 0 = β) ∧
      (∀ z ∈ Ioo x₀ x₁, (γ z).2 0 ∈ Ioo α β) ∧ StrictMono x ∧
      (∀ j, x j ∈ Ioo x₀ x₁ ∧ γ (x j) = (crossingPos σ' s c[j]).1) ∧
      ∀ z ∈ Icc x₀ x₁, ∀ j', (γ z).2 0 = (σ.intervals 0).midTime j' s →
        ∃ j, z = x j ∧ c[j].1.1 = j' := by
  obtain ⟨hne, hP, hpw, hclosed⟩ := hc
  have hP' : ∀ {p}, p ∈ c → IsCrossing σ' φ' s p := fun hp ↦ (mem_crossingPts σ' φ' s).1 (hP _ hp)
  have hprec := hσ'.isPrecedence (φ := φ') (s := s)
  -- distinct crossings are distinct points
  have hpt : ∀ {p q}, IsCrossing σ' φ' s p → IsCrossing σ' φ' s q →
      (crossingPos σ' s p).1 = (crossingPos σ' s q).1 → p = q := fun {p q} hp hq e ↦ by
    refine hp.eq_of_site hq (Prod.ext ((h.strictMono_mid s).injective ?_) (congrArg Prod.fst e))
    change (σ.intervals 0).midTime p.1.1 s = (σ.intervals 0).midTime q.1.1 s
    rw [← h.mid_eq, ← h.mid_eq]
    exact congrArg (fun e ↦ e.2 0) e
  have hflow : ∀ {p q}, Before σ' φ' s p q →
      Flows φ' s (crossingPos σ' s p).1 (crossingPos σ' s q).1 := fun {p q} hpq ↦ by
    refine hpq.2.2.resolve_right fun he ↦ ?_
    obtain rfl := hpt hpq.1 hpq.2.1 (congrArg Prod.fst he.1)
    exact hprec.irrefl p hpq
  obtain ⟨p₀, c', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hp₀m : (crossingPos σ' s p₀).1 ∈ memberAt σ s :=
    (h.mem_total_iff.1 (hP' List.mem_cons_self).1).1
  obtain ⟨γ, x₀, x₁, hlt, hγ, hinj, himg, h₀, h₁, hint⟩ :=
    exists_windowArc φ hσ hp₀m hα₀ hα hβ hβ₀
  -- the crossings of the list are on the arc
  have hcomp : ∀ p ∈ p₀ :: c', (crossingPos σ' s p).1 ∈
      connectedComponentIn (memberAt σ s) (crossingPos σ' s p₀).1 := fun p hp ↦ by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact mem_connectedComponentIn hp₀m
    obtain ⟨δ, u, v, huv, hδ, hδu, hδv⟩ := h.flows (hflow ((List.pairwise_cons.1 hpw).1 p hp))
    exact (isPreconnected_Icc.image δ hδ.continuousOn).subset_connectedComponentIn
      ⟨u, left_mem_Icc.2 huv.le, hδu⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hδ.mem hz)
      ⟨v, right_mem_Icc.2 huv.le, hδv⟩
  have hwin : ∀ j, (σ.intervals 0).midTime j s ∈ Ioo α β := fun j ↦
    ⟨hα.trans_le ((σ.intervals 0).monotone_midTime s (Fin.zero_le j)),
      ((σ.intervals 0).monotone_midTime s (Fin.le_last j)).trans_lt hβ⟩
  have hx : ∀ j : Fin (p₀ :: c').length, ∃ z ∈ Ioo x₀ x₁,
      γ z = (crossingPos σ' s (p₀ :: c')[j]).1 := fun j ↦ by
    have ht : (crossingPos σ' s (p₀ :: c')[j]).1.2 0 ∈ Ioo α β := by
      rw [time_crossingPos, h.mid_eq]
      exact hwin _
    obtain ⟨z, hz, hzj⟩ := himg.symm.subset
      ⟨hcomp _ (List.getElem_mem _), Ioo_subset_Icc_self ht⟩
    have hne : ∀ y, ((γ y).2 0 = α ∨ (γ y).2 0 = β) → z ≠ y := by
      rintro y hy rfl
      rw [hzj] at hy
      exact hy.elim ht.1.ne' ht.2.ne
    exact ⟨z, ⟨hz.1.lt_of_ne' (hne x₀ h₀), hz.2.lt_of_ne (hne x₁ h₁)⟩, hzj⟩
  choose x hx hxγ using hx
  -- two crossings on the arc flow in the order of their parameters
  have hord : ∀ {y z p q}, y ∈ Icc x₀ x₁ → z ∈ Icc x₀ x₁ → y < z → IsCrossing σ' φ' s p →
      IsCrossing σ' φ' s q → γ y = (crossingPos σ' s p).1 → γ z = (crossingPos σ' s q).1 →
      Before σ' φ' s p q := fun {y z p q} hy hz hyz hp hq hyp hzq ↦ by
    refine ⟨hp, hq, Or.inl ⟨γ, y, z, hyz, h.isFramingPath (hγ.mono (Icc_subset_Icc hy.1 hz.2))
      fun w hw ↦ ?_, hyp, hzq⟩⟩
    have hmem : ∀ {v r}, v ∈ Icc x₀ x₁ → γ v = (crossingPos σ' s r).1 →
        v ∈ Icc x₀ x₁ ∩ (fun v ↦ (γ v).2 0) ⁻¹' Icc ((σ.intervals 0).midTime 0 s)
          ((σ.intervals 0).midTime (Fin.last _) s) := fun {v r} hv hvr ↦ by
      refine ⟨hv, ?_⟩
      rw [mem_preimage, hvr, time_crossingPos, h.mid_eq]
      exact ⟨(σ.intervals 0).monotone_midTime s (Fin.zero_le _),
        (σ.intervals 0).monotone_midTime s (Fin.le_last _)⟩
    exact ((ordConnected_time_preimage φ isPreconnected_Icc hγ
      ((σ.intervals 0).midTime_mem_Ioo 0 s).2.le ((σ.intervals 0).midTime_mem_Ioo _ s).1.le).out
        (hmem hy hyp) (hmem hz hzq) hw).2
  refine ⟨γ, x₀, x₁, x, hlt, hγ, hinj, fun e ↦ ?_, h₀, h₁, hint, fun i j hij ↦ ?_,
    fun j ↦ ⟨hx j, hxγ j⟩, fun z hz j' hzt ↦ ?_⟩
  · rw [himg, connectedComponentIn_eq (hcomp _ (List.getElem_mem e.2))]
    rfl
  · have hb : Before σ' φ' s (p₀ :: c')[i] (p₀ :: c')[j] :=
      List.pairwise_iff_getElem.1 hpw i j i.2 j.2 hij
    refine lt_of_not_ge fun hle ↦ ?_
    rcases hle.eq_or_lt with he | hlt'
    · exact hprec.irrefl _ (hpt hb.1 hb.2.1 (by rw [← hxγ i, ← hxγ j, he]) ▸ hb)
    · exact hprec.irrefl _ (hprec.trans hb (hord (Ioo_subset_Icc_self (hx j))
        (Ioo_subset_Icc_self (hx i)) hlt' hb.2.1 hb.1 (hxγ j) (hxγ i)))
  · have hmid : (γ z).2 0 = (σ'.intervals 0).midTime j' s := hzt.trans (h.mid_eq j' s).symm
    have hmem : (γ z, s) ∈ σ'.total := h.mem_total_iff.2 ⟨hγ.mem hz, h.timeParam_mem_box
      (hzt ▸ ⟨(σ.intervals 0).monotone_midTime s (Fin.zero_le j'),
        (σ.intervals 0).monotone_midTime s (Fin.le_last j')⟩)⟩
    set q := crossingPt σ' φ' ⟨(γ z, s), hmem, hmid⟩
    have hq : IsCrossing σ' φ' s q := isCrossing_crossingPt ⟨(γ z, s), hmem, hmid⟩
    have hqz : γ z = (crossingPos σ' s q).1 :=
      (congrArg Prod.fst (crossingPos_crossingPt σ' φ' ⟨(γ z, s), hmem, hmid⟩)).symm
    have hlen : 0 < (p₀ :: c').length := List.length_pos_of_ne_nil hne
    have hqc : q ∈ p₀ :: c' := by
      have hp₀ := hP' (List.mem_cons_self (a := p₀) (l := c'))
      rcases lt_trichotomy z (x ⟨0, hlen⟩) with hlt' | he | hlt'
      · exact hclosed p₀ List.mem_cons_self q (Or.inr (hord hz (Ioo_subset_Icc_self (hx _)) hlt'
          hq hp₀ hqz (hxγ _)))
      · exact hpt hq hp₀ (hqz.symm.trans ((congrArg γ he).trans (hxγ _))) ▸ List.mem_cons_self
      · exact hclosed p₀ List.mem_cons_self q (Or.inl (hord (Ioo_subset_Icc_self (hx _)) hz hlt'
          hp₀ hq (hxγ _) hqz))
    obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqc
    refine ⟨⟨j, hj⟩, hinj hz (Ioo_subset_Icc_self (hx _)) ?_, ?_⟩
    · rw [hxγ, hqz]
      exact congrArg (fun r ↦ (crossingPos σ' s r).1) hjq.symm
    · exact congrArg (fun r : Lists.Pt (k 0) ↦ r.1.1) hjq

end IsShrinking

end CobordismLow.DimensionOne
