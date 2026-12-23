/-
The value does not depend on the common point chosen on a pair of circles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Corner

/-!
# Changing the common point

For two crossings consecutive on the second circle, an arc of the first and the free arc of the
second close, after a square move, to a loop which does not separate.  A system with this loop
shares an arc with both systems, so slides exchange the crossings.  All crossings follow, and a
small shear makes any pair transverse.

## Main results

* `FloerAnalysis.MinusParity.ParityLaws.value_update`
* `FloerAnalysis.MinusParity.ParityLaws.value_tuple_eq`
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MinusParity

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {θ θ' : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F}
  {o : ManifoldOrientation (𝓡 2) F}
  {c : (Fin n → SimpleClosedCurve (𝓡 2) F) → (Fin n → SimpleClosedCurve (𝓡 2) F) →
    (Fin n → F) → ZMod 2}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A tuple with one entry replaced by a common point stays common. -/
theorem isCommonTuple_update {μ ν : Fin n → SimpleClosedCurve (𝓡 2) F} {i : Fin n} {x : F}
    (h : ∀ j, j ≠ i → Z j ∈ (μ j).range ∧ Z j ∈ (ν j).range) (hμ : x ∈ (μ i).range)
    (hν : x ∈ (ν i).range) : IsCommonTuple μ ν (update Z i x) := fun j => by
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self]; exact ⟨hμ, hν⟩
  · rw [update_of_ne hj]; exact h j hj

variable [PreconnectedSpace F]

/-- Slides along a loop of two arcs exchange their ends. -/
theorem ParityLaws.value_arcs (hc : ParityLaws o c) (hθ : IsCutSystem θ) (hθ' : IsCutSystem θ')
    (hZ : IsCommonTuple θ θ' Z) (i : Fin n) {a b d : SimpleClosedCurve (𝓡 2) F}
    (haθ : a.range = (θ i).range) (hbθ : b.range = (θ' i).range) (hab : a.IsTransverse b)
    (had : a.IsTransverse d) (hbd : b.IsTransverse d) {la Δ : ℝ} (hla : la ∈ Ioo (0 : ℝ) 1)
    (hΔ : Δ ∈ Ioo (0 : ℝ) 1) (h0 : a la = b 0) (h1 : a 0 = b Δ)
    (hfree : ∀ v ∈ Ioo 0 Δ, b v ∉ a.range) (hP : a la ∉ d.range) (hQ : a 0 ∉ d.range)
    (hodd : Odd ((a.toFun '' Ioo 0 la ∪ b.toFun '' Ioo 0 Δ) ∩ d.range).ncard) :
    value c θ θ' (update Z i (a la)) = value c θ θ' (update Z i (a 0)) := by
  classical
  set N : Set F := (d.range ∪ ⋃ j ∈ {j | j ≠ i}, (θ j).range ∪ (θ' j).range)ᶜ
  have hNmem : ∀ x, x ∉ d.range → x ∈ (θ i).range → x ∈ (θ' i).range → x ∈ N :=
    fun x hxd hxθ hxθ' => by
      simp only [N, mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists]
      exact ⟨hxd, fun j hj => ⟨fun h => disjoint_left.1 (hθ.1 hj) h hxθ,
        fun h => disjoint_left.1 (hθ'.1 hj) h hxθ'⟩⟩
  have hPθ : a la ∈ (θ i).range ∧ a la ∈ (θ' i).range :=
    ⟨haθ ▸ mem_range_self la, hbθ ▸ h0 ▸ mem_range_self 0⟩
  have hQθ : a 0 ∈ (θ i).range ∧ a 0 ∈ (θ' i).range :=
    ⟨haθ ▸ mem_range_self 0, hbθ ▸ h1 ▸ mem_range_self Δ⟩
  obtain ⟨k, hk, hkP, hkQ, hdis, η, hη, hηla, hηΔ, hηla', hηΔ', hgerm⟩ :=
    exists_corner_map o hab hla hΔ h0 h1 hfree
      (d.isCompact_range.isClosed.union ((toFinite _).isClosed_biUnion fun j _ =>
        (θ j).isCompact_range.isClosed.union (θ' j).isCompact_range.isClosed)).isOpen_compl
      (hNmem _ hP hPθ.1 hPθ.2) (hNmem _ hQ hQθ.1 hQθ.2)
  have hkT : IsTwistGenerated (𝓡 2) k := .of_isotopy hk.isCompactlyIsotopicToId
  have hhT : IsTwistGenerated (𝓡 2) (k ∘ k) := hkT.comp hkT
  have hkd : ∀ x ∈ d.range, k x = x := fun x hx => hk.apply_of_notMem fun h => h (.inl hx)
  have hkj : ∀ j, j ≠ i → ∀ x ∈ (θ j).range ∪ (θ' j).range, k x = x := fun j hj x hx =>
    hk.apply_of_notMem fun h => h (.inr (mem_biUnion (x := j) hj hx))
  obtain ⟨g, hg, -⟩ := b.exists_map hhT
  have hgv : ∀ v, g v = k (k (b v)) := fun v => congrFun hg v
  have hgd : g.IsTransverse d := by
    obtain ⟨d', hd', -⟩ := d.exists_map hhT
    refine (hbd.map hhT hg hd').of_range_eq rfl ?_
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hd', range_comp]
    exact ((image_congr fun x hx => show k (k x) = x by rw [hkd x hx, hkd x hx]).trans
      (image_id _)).symm
  obtain ⟨ν, hν⟩ := exists_range_eq_image hhT θ'
  have hνs := isCutSystem_image hhT hθ' hν
  have hνi : (ν i).range = g.range := by
    rw [hν i, ← hbθ, SimpleClosedCurve.range, SimpleClosedCurve.range, hg, range_comp]
  obtain ⟨L, hLa, hLg⟩ := exists_loop (a := a) (g := g) hla hΔ hη hηla hηΔ
    (fun v hv => by rw [hgv, hgv]; exact hgerm v hv)
    fun v hv s hs => by rw [hgv]; exact hdis v hv s hs
  set ℓ := la + Δ with hℓdef
  have hℓ : 0 < ℓ := by linarith [hla.1, hΔ.1]
  -- the points of the loop
  have hLcase : ∀ x ∈ L.range, (∃ s ∈ Icc 0 la, x = a s ∧ L (s / ℓ) = x) ∨
      ∃ v ∈ Ioo 0 Δ, x = g v ∧ L ((la + v) / ℓ) = x := by
    rintro - ⟨u, rfl⟩
    obtain ⟨t, ht, htu⟩ := L.periodic.exists_mem_Ico₀ one_pos u
    have htℓ : 0 ≤ ℓ * t ∧ ℓ * t < ℓ := ⟨mul_nonneg hℓ.le ht.1, by nlinarith [ht.2]⟩
    rcases le_or_gt (ℓ * t) la with h | h
    · refine .inl ⟨ℓ * t, ⟨htℓ.1, h⟩, ?_, by rw [mul_div_cancel_left₀ _ hℓ.ne', htu]⟩
      rw [htu, ← (hLa (ℓ * t) ⟨by linarith, by linarith⟩).1, mul_div_cancel_left₀ _ hℓ.ne']
    · refine .inr ⟨ℓ * t - la, ⟨by linarith, by linarith⟩, ?_,
        by rw [add_sub_cancel, mul_div_cancel_left₀ _ hℓ.ne', htu]⟩
      rw [htu, ← (hLg (ℓ * t - la) ⟨by linarith, by linarith⟩).1, add_sub_cancel,
        mul_div_cancel_left₀ _ hℓ.ne']
  have haL : ∀ s ∈ Ioo (-η) (la + η), a s ∈ L.range := fun s hs => ⟨_, (hLa s hs).1⟩
  have hgL : ∀ v ∈ Ioo (-η) (Δ + η), g v ∈ L.range := fun v hv => ⟨_, (hLg v hv).1⟩
  have hgd' : ∀ v, g v ∈ d.range ↔ b v ∈ d.range := fun v => by
    rw [hgv]
    constructor
    · intro h
      have : k (k (b v)) = k (k (k (k (b v)))) := by rw [hkd _ h, hkd _ h]
      rwa [← hhT.bijective.1 this] at h
    · intro h
      rwa [hkd _ h, hkd _ h]
  have hLd : L.range ∩ d.range = (a.toFun '' Ioo 0 la ∪ b.toFun '' Ioo 0 Δ) ∩ d.range := by
    ext x
    constructor
    · rintro ⟨hxL, hxd⟩
      refine ⟨?_, hxd⟩
      rcases hLcase x hxL with ⟨s, hs, rfl, -⟩ | ⟨v, hv, rfl, -⟩
      · rcases hs.1.eq_or_lt with rfl | hs0
        · exact absurd hxd hQ
        rcases hs.2.eq_or_lt with rfl | hs1
        · exact absurd hxd hP
        · exact .inl ⟨s, ⟨hs0, hs1⟩, rfl⟩
      · have hbv := (hgd' v).1 hxd
        exact .inr ⟨v, hv, by rw [hgv, hkd _ hbv, hkd _ hbv]⟩
    · rintro ⟨⟨s, hs, rfl⟩ | ⟨v, hv, rfl⟩, hxd⟩
      · exact ⟨haL s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hxd⟩
      · refine ⟨?_, hxd⟩
        have h := hgL v ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rwa [hgv, hkd _ hxd, hkd _ hxd] at h
  have hLt : L.IsTransverse d := fun u t hut => by
    rcases hLcase (L u) ⟨u, rfl⟩ with ⟨s, hs, hxs, hLs⟩ | ⟨v, hv, hxv, hLv⟩
    · rw [velocity_eq_of_apply_eq L hLs,
        (hLa s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2, SimpleClosedCurve.span_smul_pair hℓ.ne']
      exact had s t (hxs.symm.trans hut)
    · rw [velocity_eq_of_apply_eq L hLv,
        (hLg v ⟨by linarith [hv.1], by linarith [hv.2]⟩).2, SimpleClosedCurve.span_smul_pair hℓ.ne']
      exact hgd v t (hxv.symm.trans hut)
  have hLsep : IsPreconnected L.rangeᶜ := by
    have h := isPreconnected_diff_of_odd o isOpen_univ isPreconnected_univ (subset_univ L.range)
      (subset_univ d.range) hLt (hLd ▸ hodd)
    rwa [← compl_eq_univ_sdiff] at h
  -- a system with the loop
  obtain ⟨σ, hσ, hσi⟩ := exists_isCutSystem_range_eq o hθ i hLsep
  have hZL : ∀ j, j ≠ i → Z j ∉ L.range := fun j hj h => by
    rcases hLcase _ h with ⟨s, -, hs, -⟩ | ⟨v, -, hv, -⟩
    · exact disjoint_left.1 (hθ.1 hj) (hZ j).1 (haθ ▸ ⟨s, hs.symm⟩)
    · rw [hgv, ← hkj j hj _ (.inl (hZ j).1), ← hkj j hj _ (.inl (hZ j).1)] at hv
      exact disjoint_left.1 (hθ'.1 hj) (hZ j).2
        (hbθ ▸ ⟨v, (hhT.bijective.1 hv).symm⟩)
  obtain ⟨τ, T, hτ, -, hT, hτr, hτP⟩ := exists_isCutSystem_subset hσ
    L.isCompact_range.isClosed hLsep
    (P := fun j => if j = i then ∅ else {Z j})
    (fun j => by split_ifs <;> simp)
    (fun j j' hjj => by
      show Disjoint (ite _ _ _) (ite _ _ _)
      split_ifs with h h'
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
      · exact disjoint_singleton.2 fun e => disjoint_left.1 (hθ.1 hjj) (hZ j).1 (e ▸ (hZ j').1))
    (fun j => by
      show Disjoint (ite _ _ _) _
      split_ifs with h
      · exact empty_disjoint _
      · exact disjoint_singleton_left.2 (hZL j h))
    (fun j hj => by
      split_ifs at hj with h
      · exact absurd hj not_nonempty_empty
      · exact hσi ▸ hσ.1 h)
  have hτi : L.range = (τ i).range := by
    rw [hτr i, hσi]
    exact ((image_congr fun x hx => hT hx).trans (image_id _)).symm
  have hτZ : ∀ j, j ≠ i → Z j ∈ (τ j).range := fun j hj => hτP j (by simp [hj])
  have hνZ : ∀ j, j ≠ i → Z j ∈ (ν j).range := fun j hj => (hν j).symm ▸
    ⟨Z j, (hZ j).2, by rw [comp_apply, hkj j hj _ (.inr (hZ j).2), hkj j hj _ (.inr (hZ j).2)]⟩
  have hzero : ∀ x, k x = x → x ∈ (θ' i).range →
      value c θ' ν (update Z i x) = 0 := fun x hx hxθ => by
    refine hc.value_map_map hkT (fun j => ?_) hθ' (fun j => ?_) fun j => by rw [hν j, image_comp]
    · rcases eq_or_ne j i with rfl | hj
      · rw [update_self, hx]
      · rw [update_of_ne hj, hkj j hj _ (.inl (hZ j).1)]
    · rcases eq_or_ne j i with rfl | hj
      · rwa [update_self]
      · rw [update_of_ne hj]; exact (hZ j).2
  -- the two slides
  have hsplit : ∀ x, k x = x → x ∈ (θ i).range → x ∈ (θ' i).range → x ∈ L.range →
      value c θ θ' (update Z i x) =
        value c θ τ (update Z i x) + value c ν τ (update Z i x) := fun x hx hxθ hxθ' hxL => by
    have hxν : x ∈ (ν i).range := (hν i).symm ▸ ⟨x, hxθ', by rw [comp_apply, hx, hx]⟩
    have c1 : IsCommonTuple θ θ' (update Z i x) :=
      isCommonTuple_update (fun j _ => hZ j) hxθ hxθ'
    have c2 : IsCommonTuple θ' ν (update Z i x) :=
      isCommonTuple_update (fun j hj => ⟨(hZ j).2, hνZ j hj⟩) hxθ' hxν
    have c3 : IsCommonTuple θ τ (update Z i x) :=
      isCommonTuple_update (fun j hj => ⟨(hZ j).1, hτZ j hj⟩) hxθ (hτi ▸ hxL)
    have c4 : IsCommonTuple τ ν (update Z i x) :=
      isCommonTuple_update (fun j hj => ⟨hτZ j hj, hνZ j hj⟩) (hτi ▸ hxL) hxν
    have c5 : IsCommonTuple ν τ (update Z i x) := fun j => ⟨(c4 j).2, (c4 j).1⟩
    rw [hc.value_comm hνs hτ c5, hc.value_add hθ hτ hνs c3 c4,
      ← hc.value_add hθ hθ' hνs c1 c2, hzero x hx hxθ', add_zero]
  have hseg1 : ∀ u ∈ Icc (0 - η / (2 * ℓ)) (la / ℓ + η / (2 * ℓ)),
      ℓ * u ∈ Icc (-(η / 2)) (la + η / 2) ∧ L u = a (ℓ * u) := fun u hu => by
    have e1 : ℓ * (η / (2 * ℓ)) = η / 2 := by field_simp
    have e2 : ℓ * (la / ℓ) = la := mul_div_cancel₀ _ hℓ.ne'
    have h1 : ℓ * u ∈ Icc (-(η / 2)) (la + η / 2) :=
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ⟨h1, ?_⟩
    rw [← (hLa (ℓ * u) ⟨by linarith [h1.1], by linarith [h1.2]⟩).1,
      mul_div_cancel_left₀ _ hℓ.ne']
  have hseg2 : ∀ u ∈ Icc (la / ℓ - η / (2 * ℓ)) (1 + η / (2 * ℓ)),
      ℓ * u - la ∈ Icc (-(η / 2)) (Δ + η / 2) ∧ L u = g (ℓ * u - la) := fun u hu => by
    have e1 : ℓ * (η / (2 * ℓ)) = η / 2 := by field_simp
    have e2 : ℓ * (la / ℓ) = la := mul_div_cancel₀ _ hℓ.ne'
    have h1 : ℓ * u - la ∈ Icc (-(η / 2)) (Δ + η / 2) :=
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ⟨h1, ?_⟩
    rw [← (hLg (ℓ * u - la) ⟨by linarith [h1.1], by linarith [h1.2]⟩).1, add_sub_cancel,
      mul_div_cancel_left₀ _ hℓ.ne']
  have hη2 : 0 < η / (2 * ℓ) := by positivity
  have hLP : L (la / ℓ) = a la := (hLa la ⟨by linarith [hla.1], by linarith⟩).1
  have hLQ : L 0 = a 0 := by simpa using (hLa 0 ⟨by linarith, by linarith [hla.1]⟩).1
  have slide : ∀ {g' : SimpleClosedCurve (𝓡 2) F} {w : ℝ}, 0 < w → w + η < 1 →
      (∀ v ∈ Ioo (-η) (w + η), g' v ∈ L.range) →
      g'.range ⊆ L.range ∪ g'.toFun '' Icc (w + η) (1 - η) ∧
        ∀ v ∈ Icc (-(η / 2)) (w + η / 2), g' v ∉ g'.toFun '' Icc (w + η) (1 - η) := by
    intro g' w hw hw1 hin
    refine ⟨?_, ?_⟩
    · rintro - ⟨v, rfl⟩
      obtain ⟨s, hs, hsv⟩ := g'.periodic.exists_mem_Ioc one_pos v (-η)
      rcases lt_or_ge s (w + η) with h | h
      · exact .inl (hsv ▸ hin s ⟨hs.1, h⟩)
      · exact .inr ⟨s, ⟨h, by linarith [hs.2]⟩, hsv.symm⟩
    · rintro v hv ⟨s, hs, hsv⟩
      have := g'.injOn_Ico (-(η / 2)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨hv.1, by linarith [hv.2]⟩ hsv
      linarith [hs.1, hv.2]
  obtain ⟨hK1, hK1'⟩ := slide hla.1 (by linarith) haL
  obtain ⟨hK2, hK2'⟩ := slide hΔ.1 (by linarith) hgL
  have hQP : update (update Z i (a la)) i (a 0) = update Z i (a 0) := update_idem _ _ _
  have hPQ : update (update Z i (a 0)) i (a la) = update Z i (a la) := update_idem _ _ _
  have hs1 := hc.value_slide hθ hτ (Z := update Z i (a la))
    (isCommonTuple_update (fun j hj => ⟨(hZ j).1, hτZ j hj⟩) hPθ.1 (hτi ▸ hLP ▸ mem_range_self _))
    i hτi (u₀ := 0) (u₁ := la / ℓ) (η := η / (2 * ℓ)) (div_nonneg hla.1.le hℓ.le) hη2
    (by
      rw [sub_zero, show la / ℓ + 2 * (η / (2 * ℓ)) = (la + η) / ℓ by field_simp, div_lt_one hℓ]
      linarith)
    (fun u hu => by rw [(hseg1 u hu).2, ← haθ]; exact mem_range_self _)
    (K := a.toFun '' Icc (la + η) (1 - η))
    (isCompact_Icc.image a.contMDiff_toFun.continuous).isClosed (haθ ▸ hK1)
    (fun u hu => by rw [(hseg1 u hu).2]; exact hK1' _ (hseg1 u hu).1)
    (by rw [update_self, hLP])
  rw [hLQ, hQP] at hs1
  have hL1 : L 1 = a 0 := by
    rw [← hLQ, ← L.periodic 0, zero_add]
  have hνP : a la ∈ (ν i).range := (hν i).symm ▸ ⟨_, hPθ.2, by rw [comp_apply, hkP, hkP]⟩
  have hνQ : a 0 ∈ (ν i).range := (hν i).symm ▸ ⟨_, hQθ.2, by rw [comp_apply, hkQ, hkQ]⟩
  have hs2 := hc.value_slide hνs hτ (Z := update Z i (a 0))
    (isCommonTuple_update (fun j hj => ⟨hνZ j hj, hτZ j hj⟩) hνQ (hτi ▸ hLQ ▸ mem_range_self _))
    i hτi (u₀ := la / ℓ) (u₁ := 1) (η := η / (2 * ℓ))
    ((div_le_one hℓ).2 (by linarith [hΔ.1])) hη2
    (by
      rw [show 1 - la / ℓ = Δ / ℓ by rw [one_sub_div hℓ.ne', hℓdef, add_sub_cancel_left],
        show 2 * (η / (2 * ℓ)) = η / ℓ by field_simp, ← add_div, div_lt_one hℓ]
      linarith)
    (fun u hu => by rw [(hseg2 u hu).2, hνi]; exact mem_range_self _)
    (K := g.toFun '' Icc (Δ + η) (1 - η))
    (isCompact_Icc.image g.contMDiff_toFun.continuous).isClosed (hνi ▸ hK2)
    (fun u hu => by rw [(hseg2 u hu).2]; exact hK2' _ (hseg2 u hu).1)
    (by rw [update_self, hL1])
  rw [hLP, hPQ] at hs2
  rw [hsplit _ hkP hPθ.1 hPθ.2 (hLP ▸ mem_range_self _),
    hsplit _ hkQ hQθ.1 hQθ.2 (hLQ ▸ mem_range_self _), hs1, hs2]

/-- Two crossings consecutive on the second circle give one value. -/
theorem ParityLaws.value_update_of_free (hc : ParityLaws o c) (hθ : IsCutSystem θ)
    (hθ' : IsCutSystem θ') (hZ : IsCommonTuple θ θ' Z) (i : Fin n)
    (ht : (θ i).IsTransverse (θ' i)) {φ₀ φ₁ : ℝ} (hlt : φ₀ < φ₁) (hlt' : φ₁ < φ₀ + 1)
    (hx : Z i = θ' i φ₀) (hz : θ' i φ₁ ∈ (θ i).range)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, θ' i t ∉ (θ i).range) :
    value c θ θ' Z = value c θ θ' (update Z i (θ' i φ₁)) := by
  have hne : θ' i φ₀ ≠ θ' i φ₁ := fun h =>
    hlt.ne ((θ' i).injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hlt'⟩ h)
  obtain ⟨d, had, hbd, h1, hxd, hzd⟩ := exists_dual_avoiding o
    (by simpa using hθ.isPreconnected_compl {i}) (θ' i) (θ' i φ₀) (θ' i φ₁)
  obtain ⟨w, hw⟩ := ncard_eq_one.1 h1
  have hwd : w ∈ d.range := (hw ▸ mem_singleton w : w ∈ (θ i).range ∩ d.range).2
  obtain ⟨x₀, x₁, hx₀₁, hx₁, hends, hodd⟩ := exists_arc_odd hw (hx ▸ (hZ i).1) hz hne
    (fun h => hxd (h ▸ hwd)) (fun h => hzd (h ▸ hwd)) (S := (θ' i).toFun '' Ioo φ₀ φ₁)
    ((finite_inter_range o hbd).subset (inter_subset_inter_left _ (image_subset_range _ _)))
    (disjoint_left.2 fun z ⟨t, htI, hzt⟩ hza => hfree t htI (hzt ▸ hza))
  have hshift : SimpleClosedCurve.IsParameterChange fun t : ℝ => t + x₀ :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, ⟨1, .inl rfl, fun t => by push_cast; ring⟩⟩
  set a := (θ i).reparam _ hshift
  have har : a.range = (θ i).range := (θ i).range_reparam hshift
  have haA : a.toFun '' Ioo 0 (x₁ - x₀) = (θ i).toFun '' Ioo x₀ x₁ := by
    rw [show a.toFun = (θ i).toFun ∘ fun t => t + x₀ from rfl, image_comp,
      image_add_const_Ioo, zero_add, sub_add_cancel]
  rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · have hrev : SimpleClosedCurve.IsParameterChange fun t : ℝ => φ₁ - t :=
      ⟨contDiff_const.sub contDiff_id, fun t => by simp,
        ⟨-1, .inr rfl, fun t => by push_cast; ring⟩⟩
    set b := (θ' i).reparam _ hrev
    have hbr : b.range = (θ' i).range := (θ' i).range_reparam hrev
    have key := hc.value_arcs hθ hθ' hZ i har hbr (ht.of_range_eq har hbr)
      (had.of_range_eq har rfl) (hbd.of_range_eq hbr rfl)
      (la := x₁ - x₀) (Δ := φ₁ - φ₀) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (show θ i (x₁ - x₀ + x₀) = θ' i (φ₁ - 0) by rw [sub_add_cancel, sub_zero, e₁])
      (show θ i (0 + x₀) = θ' i (φ₁ - (φ₁ - φ₀)) by rw [zero_add, sub_sub_cancel, e₀])
      (fun v hv h => hfree (φ₁ - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (har ▸ h))
      (show θ i (x₁ - x₀ + x₀) ∉ d.range by rw [sub_add_cancel, e₁]; exact hzd)
      (show θ i (0 + x₀) ∉ d.range by rw [zero_add, e₀]; exact hxd)
      (by rw [haA, show b.toFun = (θ' i).toFun ∘ fun t => φ₁ - t from rfl, image_comp,
          image_const_sub_Ioo, sub_sub_cancel, sub_zero]
          exact hodd)
    rw [show a (x₁ - x₀) = θ' i φ₁ from (congrArg (θ i).toFun (sub_add_cancel _ _)).trans e₁,
      show a 0 = θ' i φ₀ from (congrArg (θ i).toFun (zero_add _)).trans e₀, ← hx,
      update_eq_self] at key
    exact key.symm
  · have hfwd : SimpleClosedCurve.IsParameterChange fun t : ℝ => t + φ₀ :=
      ⟨contDiff_id.add contDiff_const, fun t => by simp,
        ⟨1, .inl rfl, fun t => by push_cast; ring⟩⟩
    set b := (θ' i).reparam _ hfwd
    have hbr : b.range = (θ' i).range := (θ' i).range_reparam hfwd
    have key := hc.value_arcs hθ hθ' hZ i har hbr (ht.of_range_eq har hbr)
      (had.of_range_eq har rfl) (hbd.of_range_eq hbr rfl)
      (la := x₁ - x₀) (Δ := φ₁ - φ₀) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (show θ i (x₁ - x₀ + x₀) = θ' i (0 + φ₀) by rw [sub_add_cancel, zero_add, e₁])
      (show θ i (0 + x₀) = θ' i (φ₁ - φ₀ + φ₀) by rw [zero_add, sub_add_cancel, e₀])
      (fun v hv h => hfree (v + φ₀) ⟨by linarith [hv.1], by linarith [hv.2]⟩ (har ▸ h))
      (show θ i (x₁ - x₀ + x₀) ∉ d.range by rw [sub_add_cancel, e₁]; exact hxd)
      (show θ i (0 + x₀) ∉ d.range by rw [zero_add, e₀]; exact hzd)
      (by rw [haA, show b.toFun = (θ' i).toFun ∘ fun t => t + φ₀ from rfl, image_comp,
          image_add_const_Ioo, zero_add, sub_add_cancel]
          exact hodd)
    rw [show a (x₁ - x₀) = θ' i φ₀ from (congrArg (θ i).toFun (sub_add_cancel _ _)).trans e₁,
      show a 0 = θ' i φ₁ from (congrArg (θ i).toFun (zero_add _)).trans e₀, ← hx,
      update_eq_self] at key
    exact key

/-- Any two crossings of transverse circles give one value. -/
theorem ParityLaws.value_update_of_isTransverse (hc : ParityLaws o c) (hθ : IsCutSystem θ)
    (hθ' : IsCutSystem θ') (i : Fin n) (ht : (θ i).IsTransverse (θ' i)) :
    ∀ (Z : Fin n → F) (φ₀ φ₁ : ℝ), φ₀ < φ₁ → φ₁ < φ₀ + 1 → IsCommonTuple θ θ' Z →
      Z i = θ' i φ₀ → θ' i φ₁ ∈ (θ i).range →
      value c θ θ' Z = value c θ θ' (update Z i (θ' i φ₁)) := by
  have hfin : ∀ p q, (Ioo p q ∩ (θ' i).toFun ⁻¹' (θ i).range).Finite := fun p q =>
    (finite_crossings o ht p q).subset (inter_subset_inter_left _ Ioo_subset_Icc_self)
  suffices h : ∀ m (Z : Fin n → F) (φ₀ φ₁ : ℝ), φ₀ < φ₁ → φ₁ < φ₀ + 1 → IsCommonTuple θ θ' Z →
      Z i = θ' i φ₀ → θ' i φ₁ ∈ (θ i).range →
      (Ioo φ₀ φ₁ ∩ (θ' i).toFun ⁻¹' (θ i).range).ncard = m →
      value c θ θ' Z = value c θ θ' (update Z i (θ' i φ₁)) from
    fun Z φ₀ φ₁ h1 h2 h3 h4 h5 => h _ Z φ₀ φ₁ h1 h2 h3 h4 h5 rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Z φ₀ φ₁ hlt hlt' hZ hx hz hm
    rcases eq_empty_or_nonempty (Ioo φ₀ φ₁ ∩ (θ' i).toFun ⁻¹' (θ i).range) with he | ⟨t, htI, htθ⟩
    · exact hc.value_update_of_free hθ hθ' hZ i ht hlt hlt' hx hz
        fun t htI h => eq_empty_iff_forall_notMem.1 he t ⟨htI, h⟩
    · have hlow : (Ioo φ₀ t ∩ (θ' i).toFun ⁻¹' (θ i).range).ncard < m := hm ▸
        ncard_lt_ncard ⟨inter_subset_inter_left _ (Ioo_subset_Ioo_right htI.2.le),
          fun h => lt_irrefl t (h ⟨htI, htθ⟩).1.2⟩ (hfin _ _)
      have hhigh : (Ioo t φ₁ ∩ (θ' i).toFun ⁻¹' (θ i).range).ncard < m := hm ▸
        ncard_lt_ncard ⟨inter_subset_inter_left _ (Ioo_subset_Ioo_left htI.1.le),
          fun h => lt_irrefl t (h ⟨htI, htθ⟩).1.1⟩ (hfin _ _)
      rw [ih _ hlow Z φ₀ t htI.1 (by linarith [htI.2]) hZ hx htθ rfl,
        ih _ hhigh (update Z i (θ' i t)) t φ₁ htI.2 (by linarith [htI.1])
          (isCommonTuple_update (fun j _ => hZ j) htθ (mem_range_self t)) (update_self ..) hz rfl,
        update_idem]

/-- The value does not depend on the common point of one pair of circles. -/
theorem ParityLaws.value_update (hc : ParityLaws o c) (hθ : IsCutSystem θ)
    (hθ' : IsCutSystem θ') (hZ : IsCommonTuple θ θ' Z) (i : Fin n) {z : F}
    (hz : z ∈ (θ i).range) (hz' : z ∈ (θ' i).range) :
    value c θ θ' Z = value c θ θ' (update Z i z) := by
  rcases eq_or_ne z (Z i) with rfl | hne
  · rw [update_eq_self]
  obtain ⟨e, hb, -⟩ := exists_isBandSystem o hθ'.1 (fun j => (hZ j).2)
    (fun _ => isOpen_univ) fun _ => subset_univ _
  obtain ⟨s, hs⟩ : ∃ s, e i (s, 0) = z := (hb.core i).symm.subset hz'
  rw [← (hb.band i).apply_fract s 0] at hs
  have hp0 : Int.fract s ≠ 0 := fun h => hne (by rw [← hs, h, hb.start])
  have hp : Int.fract s ∈ Ioo (0 : ℝ) 1 :=
    ⟨(Int.fract_nonneg s).lt_of_ne' hp0, Int.fract_lt_one s⟩
  set p : ℝ := Int.fract s
  obtain ⟨δ, hδ, hk⟩ := exists_shear_square (hb.band i) (contDiff_wave p) (periodic_wave p)
    fun t => by
      rw [wave, abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  obtain ⟨r, hr, -, hrt⟩ := hb.exists_multiple (p := fun _ => p) (fun _ => hp) θ i isOpen_Ioo
    (nonempty_Ioo.2 hδ) finite_empty
  obtain ⟨k, hk, hkk, hk0⟩ := hk r (by rw [abs_of_pos hr.1]; exact hr.2)
  have hkT : IsTwistGenerated (𝓡 2) k := .of_isotopy hk.isCompactlyIsotopicToId
  have hkZ : k (Z i) = Z i := by rw [← hb.start i, hk0 0 (wave_zero p)]
  have hkz : k z = z := by rw [← hs, hk0 p (wave_self p)]
  have hkj : ∀ j, j ≠ i → k (Z j) = Z j := fun j hj =>
    hk.apply_of_notMem (disjoint_left.1 (hb.disjoint hj) (hb.range_subset j (hZ j).2))
  obtain ⟨ν, hν⟩ := exists_range_eq_image (hkT.comp hkT) θ'
  have hνs := isCutSystem_image (hkT.comp hkT) hθ' hν
  have hνi : (ν i).range = (hb.waves (fun _ => p) (fun _ => r) i).range := by
    rw [hν i, ← hb.core i, ← range_comp, SimpleClosedCurve.range]
    exact congrArg range (funext fun t =>
      (hkk t).trans (hb.waves_apply (fun _ => p) (fun _ => r) i t).symm)
  have htν : (θ i).IsTransverse (ν i) :=
    (hrt (fun _ => r) i rfl).symm.of_range_eq rfl hνi
  have hzero : ∀ Z' : Fin n → F, (∀ j, k (Z' j) = Z' j ∧ Z' j ∈ (θ' j).range) →
      IsCommonTuple θ θ' Z' → value c θ θ' Z' = value c θ ν Z' := fun Z' hZ' hc' => by
    have h := hc.value_map_map hkT (fun j => (hZ' j).1) hθ' (fun j => (hZ' j).2) (β := ν)
      fun j => by rw [hν j, image_comp]
    rw [← hc.value_add hθ hθ' hνs hc' (fun j => ⟨(hZ' j).2, (hν j).symm ▸
      ⟨Z' j, (hZ' j).2, by rw [comp_apply, (hZ' j).1, (hZ' j).1]⟩⟩), h, add_zero]
  have hfixZ : ∀ j, k (Z j) = Z j := fun j => by
    rcases eq_or_ne j i with rfl | hj
    exacts [hkZ, hkj j hj]
  rw [hzero Z (fun j => ⟨hfixZ j, (hZ j).2⟩) hZ, hzero (update Z i z) (fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self]; exact ⟨hkz, hz'⟩
      · rw [update_of_ne hj]; exact ⟨hfixZ j, (hZ j).2⟩)
    (isCommonTuple_update (fun j _ => hZ j) hz hz')]
  have hZν : IsCommonTuple θ ν Z := fun j =>
    ⟨(hZ j).1, (hν j).symm ▸ ⟨Z j, (hZ j).2, by rw [comp_apply, hfixZ j, hfixZ j]⟩⟩
  have hzν : z ∈ (ν i).range := (hν i).symm ▸ ⟨z, hz', by rw [comp_apply, hkz, hkz]⟩
  obtain ⟨φ₀, hφ₀⟩ := (hZν i).2
  obtain ⟨φ, hφ⟩ := hzν
  obtain ⟨φ₁, hφI, hφe⟩ := (ν i).periodic.exists_mem_Ico one_pos φ φ₀
  have hφ₁ : ν i φ₁ = z := hφe.symm.trans hφ
  have hlt : φ₀ < φ₁ := hφI.1.lt_of_ne fun h => hne (by rw [← hφ₁, ← h, hφ₀])
  rw [hc.value_update_of_isTransverse hθ hνs i htν Z φ₀ φ₁ hlt hφI.2 hZν hφ₀.symm
    (hφ₁.symm ▸ hz), hφ₁]

/-- Two tuples common to a pair give one value. -/
theorem ParityLaws.value_tuple_eq (hc : ParityLaws o c) (hθ : IsCutSystem θ)
    (hθ' : IsCutSystem θ') {x : Fin n → F} (hZ : IsCommonTuple θ θ' Z)
    (hx : IsCommonTuple θ θ' x) : value c θ θ' Z = value c θ θ' x := by
  classical
  have h : ∀ s : Finset (Fin n), value c θ θ' Z = value c θ θ' (s.piecewise x Z) := by
    intro s
    induction s using Finset.induction with
    | empty => rw [Finset.piecewise_empty]
    | insert a s _ ih =>
      rw [ih, Finset.piecewise_insert]
      refine hc.value_update hθ hθ' (fun j => ?_) a (hx a).1 (hx a).2
      by_cases hj : j ∈ s
      · rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact hx j
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]; exact hZ j
  simpa using h Finset.univ

end FloerAnalysis.MinusParity
