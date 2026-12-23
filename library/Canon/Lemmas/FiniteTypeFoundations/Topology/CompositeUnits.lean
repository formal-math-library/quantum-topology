/-
The product is a unit for the composition of cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.Topology.AbsorbProduct
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnique

/-!
# Units

Stacking the product on a cobordism, or a cobordism on the product, attaches a product along an
end; it is absorbed, the whole side serving as outer collar, so nothing changes up to equivalence.

## Main results

* `FiniteTypeFoundations.Cobordism.IsComposite.equivalent_of_identity_left`,
  `equivalent_of_identity_right`.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g f : ℕ}

/-- A point of the faces is the lift of a rim point at a parameter. -/
theorem exists_rimLift_eq (g : ℕ) {t : C(I, Icc (-1 : ℝ) 1)} (p : sideFaces) {b : I}
    (hb : (t b : ℝ) = (p : Space) 2) :
    ∃ y : boundary 2 (standardSurface g), rimLift g t (y, b) = p := by
  refine ⟨⟨⟨_, rim_mem_standardSurface p.2.1⟩, (boundary_standardSurface g).superset ?_⟩,
    Subtype.ext (eq_iff_coord.2 ⟨?_, ?_, ?_⟩)⟩
  · simpa using p.2.1
  · simp [rimLift]
  · simp [rimLift]
  · simp [rimLift, hb]

/-- The coordinates of a lift. -/
theorem coe_rimLift (g : ℕ) (t : C(I, Icc (-1 : ℝ) 1)) (q : boundary 2 (standardSurface g) × I) :
    (rimLift g t q : Space) 0 = (q.1.1 : Space) 0 ∧ (rimLift g t q : Space) 1 = (q.1.1 : Space) 1 ∧
      (rimLift g t q : Space) 2 = (t q.2 : ℝ) := by
  simp [rimLift]

/-- The side of the identity is rim point and height. -/
theorem identity_side (g : ℕ) (p : sideFaces) :
    (((identity g).side p).1 : Space) = !₂[(p : Space) 0, (p : Space) 1, 0] ∧
      (((identity g).side p).2 : ℝ) = (p : Space) 2 := by
  refine ⟨?_, productHeight_side p.2⟩
  show (p : Space) - productHeight (p : Space) • vertical = _
  rw [productHeight_side p.2]
  ext i
  fin_cases i <;> simp [vertical]

/-- A product on top is absorbed by a homeomorphism fixing a given closed set which misses the
boundary. -/
theorem exists_homeomorph_of_identity_left {M : Cobordism g f} {P : Cobordism g f}
    {i : C((identity g).carrier, P.carrier)} {j : C(M.carrier, P.carrier)} (hi : IsEmbedding i)
    (hj : IsEmbedding j) (hc : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = (identity g).bottom x ∧ b = M.top x)
    (ht : ∀ x, P.top x = i ((identity g).top x)) (hb : ∀ x, P.bottom x = j (M.bottom x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → P.side p = i ((identity g).side q))
    (hd : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → P.side p = j (M.side q))
    {S : Set M.carrier} (hS : IsClosed S) (hSM : Disjoint S (boundary 3 M.carrier)) :
    ∃ F : P.carrier ≃ₜ M.carrier,
      (∀ p, F (P.param p) = M.param p) ∧ ∀ a ∈ S, F (j a) = a := by
  have := M.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.t2Space
  let t : C(I, Icc (-1 : ℝ) 1) :=
    ⟨fun b => ⟨1 - 2 * (b : ℝ), by linarith [b.2.2], by linarith [b.2.1]⟩,
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩
  have htv : ∀ b, (t b : ℝ) = 1 - 2 * (b : ℝ) := fun _ => rfl
  have htinj : Function.Injective t := fun a b e => Subtype.ext (by
    linarith [(htv a).symm.trans ((congrArg Subtype.val e).trans (htv b))])
  let r : C(boundary 2 (standardSurface g) × I, M.carrier) := M.side.comp (rimLift g t)
  have hr0 : ∀ y, r (y, 0) = M.top y := fun y => by
    obtain ⟨a0, a1, a2⟩ := coe_rimLift g t (y, 0)
    exact congrArg M.param (modelTop_eq_modelSide_iff.2
      ⟨a0.symm, a1.symm, by rw [a2, htv]; simp⟩).symm
  let E : C(standardSurface g × I, P.carrier) :=
    i.comp ⟨fun p => (p.1, ⟨2 * (p.2 : ℝ) - 1, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩),
      continuous_fst.prodMk (((continuous_const.mul (continuous_subtype_val.comp
        continuous_snd)).sub continuous_const).subtype_mk _)⟩
  have hEinj : Function.Injective E := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hi.injective e)
    exact Prod.ext e1 (Subtype.ext (by linarith [congrArg Subtype.val e2]))
  have hbot : ∀ x, (identity g).bottom x = (x, ⟨-1, by norm_num⟩) := productParam_bottom
  have htop : ∀ x, (identity g).top x = (x, ⟨1, by norm_num⟩) := productParam_top
  have hEs : ∀ (x : standardSurface g) (w : Icc (-1 : ℝ) 1),
      i (x, w) = E (x, ⟨((w : ℝ) + 1) / 2, by linarith [w.2.1], by linarith [w.2.2]⟩) := fun x w =>
    congrArg i (Prod.ext rfl (Subtype.ext (by
      show (w : ℝ) = 2 * (((w : ℝ) + 1) / 2) - 1
      ring)))
  obtain ⟨H, hHt, hH₁, hH₂, hHb, hHK⟩ := exists_homeomorph_absorb
    (α := M.top) (isTopologicalManifold_standardSurface g) M.isTopologicalManifold
    (M.isEmbedding_param.injective.comp modelTop_injective) (fun x => M.param_mem_boundary _)
    r (M.isEmbedding_param.injective.comp (modelSide_injective.comp (rimLift_injective g htinj)))
    (fun p => M.param_mem_boundary _) hr0
    (fun p x e => by
      have h := (modelTop_eq_modelSide_iff.1 (M.isEmbedding_param.injective e.symm)).2.2
      rw [(coe_rimLift g t p).2.2, htv] at h
      exact Subtype.ext (show (p.2 : ℝ) = 0 by linarith))
    (Z := range M.bottom) (isCompact_range M.bottom.continuous).isClosed
    (range_subset_iff.2 fun x => M.param_mem_boundary _)
    (fun w hw => by
      obtain ⟨p, rfl⟩ := M.range_param.symm.subset hw
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl (Or.inl ⟨x, rfl⟩)
      · obtain ⟨q, hq⟩ := exists_rimLift_eq g (t := t) y
          (b := ⟨(1 - (y : Space) 2) / 2, by linarith [(abs_le.1 y.2.2).2],
            by linarith [(abs_le.1 y.2.2).1]⟩)
          (by rw [htv]; show 1 - 2 * ((1 - (y : Space) 2) / 2) = _; ring)
        exact Or.inl (Or.inr ⟨_, congrArg M.side hq⟩)
      · exact Or.inr ⟨x, rfl⟩)
    (fun p ⟨x, e⟩ => by
      have h := (modelBottom_eq_modelSide_iff.1 (M.isEmbedding_param.injective e)).2.2
      rw [(coe_rimLift g t p).2.2, htv] at h
      exact Subtype.ext (show (p.2 : ℝ) = 1 by linarith))
    (fun x ⟨y, e⟩ => modelTop_ne_modelBottom x y (M.isEmbedding_param.injective e).symm)
    hS hSM
    E j hEinj hj.injective
    (by
      refine eq_univ_of_forall fun z => ?_
      rcases hc.symm.subset (mem_univ z) with ⟨⟨x, w⟩, rfl⟩ | hz
      · exact Or.inl ⟨_, (hEs x w).symm⟩
      · exact Or.inr hz)
    (fun x => (hm _ _).2 ⟨x, Prod.ext (congrArg Prod.fst (hbot x)).symm (Subtype.ext (by
      rw [hbot]
      show 2 * ((0 : I) : ℝ) - 1 = -1
      simp)), rfl⟩)
    (fun p a e => by
      obtain ⟨x, e1, e2⟩ := (hm _ _).1 e
      rw [hbot] at e1
      obtain ⟨e3, e4⟩ := Prod.mk_inj.1 e1
      have h4 : 2 * (p.2 : ℝ) - 1 = -1 := congrArg Subtype.val e4
      exact ⟨Subtype.ext (show (p.2 : ℝ) = 0 by linarith), e2.trans (congrArg M.top e3).symm⟩)
  refine ⟨H.symm, fun p => H.symm_apply_eq.2 ?_, fun a ha => H.symm_apply_eq.2 (hHK a ha).symm⟩
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · refine (ht x).trans ((congrArg i ?_).trans (hHt x).symm)
    rw [htop]
    exact Prod.ext rfl (Subtype.ext (show (1 : ℝ) = 2 * ((1 : I) : ℝ) - 1 by norm_num))
  · show P.side y = H (M.side y)
    have hy := abs_le.1 y.2.2
    obtain ⟨q, hq⟩ := exists_rimLift_eq g (t := t) y
      (b := ⟨(1 - (y : Space) 2) / 2, by linarith [hy.2], by linarith [hy.1]⟩)
      (by rw [htv]; show 1 - 2 * ((1 - (y : Space) 2) / 2) = _; ring)
    obtain ⟨c0, c1, -⟩ := coe_rimLift g t (q, ⟨(1 - (y : Space) 2) / 2, by linarith [hy.2],
      by linarith [hy.1]⟩)
    rw [hq] at c0 c1
    rw [show M.side y = r (q, ⟨(1 - (y : Space) 2) / 2, by linarith [hy.2], by linarith [hy.1]⟩)
      from (congrArg M.side hq).symm]
    rcases le_total 0 ((y : Space) 2) with h | h
    · rw [(IsComposite.side_eq hu hd y).1 h,
      hH₁ _ _ (show (1 - (y : Space) 2) / 2 ≤ 1 / 2 by linarith)]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt y (c := 2 * (y : Space) 2 - 1)
        ⟨by linarith, by linarith [hy.2]⟩
      obtain ⟨s0, s1⟩ := identity_side g (sideAt y (2 * (y : Space) 2 - 1))
      refine congrArg i (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · rw [s0, a0, a1]
        show _ = ((q.1 : standardSurface _) : Space)
        exact eq_iff_coord.2 ⟨by simp [c0], by simp [c1],
          by simp [apply_two_of_mem_boundary q.2]⟩
      · rw [s1, a2]
        show _ = 2 * (projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((1 - (y : Space) 2) / 2)) : ℝ) - 1
        rw [projIcc_of_mem _ ⟨by linarith, by linarith [hy.2]⟩]
        ring
    · rw [(IsComposite.side_eq hu hd y).2 h,
      hH₂ _ _ (show 1 / 2 ≤ (1 - (y : Space) 2) / 2 by linarith)]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt y (c := 2 * (y : Space) 2 + 1)
        ⟨by linarith [hy.1], by linarith⟩
      refine congrArg j (congrArg M.side (Subtype.ext (eq_iff_coord.2 ?_)))
      obtain ⟨b0, b1, b2⟩ := coe_rimLift g t
        (q, projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 - (y : Space) 2) / 2) - 1))
      refine ⟨a0.trans (c0.trans b0.symm), a1.trans (c1.trans b1.symm), ?_⟩
      rw [a2, b2, htv, projIcc_of_mem _ ⟨by linarith, by linarith [hy.1]⟩]
      ring
  · exact (hb x).trans (hHb _ ⟨x, rfl⟩).symm

/-- **The product is a unit on top.** -/
theorem IsComposite.equivalent_of_identity_left {M : Cobordism g f} {P : Cobordism g f}
    (hP : IsComposite (identity g) M P) : P.Equivalent M := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, hu, hd⟩ := hP
  obtain ⟨F, hF, -⟩ := exists_homeomorph_of_identity_left hi hj hc hm ht hb hu hd
    (S := ∅) isClosed_empty (empty_disjoint _)
  exact equivalent_of_homeomorph F hF

/-- **The product is a unit at the bottom.** -/
theorem IsComposite.equivalent_of_identity_right {M : Cobordism g f} {P : Cobordism g f}
    (hP : IsComposite M (identity f) P) : P.Equivalent M := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, hu, hd⟩ := hP
  have := M.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.t2Space
  let t : C(I, Icc (-1 : ℝ) 1) :=
    ⟨fun b => ⟨2 * (b : ℝ) - 1, by linarith [b.2.1], by linarith [b.2.2]⟩,
      ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _⟩
  have htv : ∀ b, (t b : ℝ) = 2 * (b : ℝ) - 1 := fun _ => rfl
  have htinj : Function.Injective t := fun a b e => Subtype.ext (by
    linarith [(htv a).symm.trans ((congrArg Subtype.val e).trans (htv b))])
  let r : C(boundary 2 (standardSurface f) × I, M.carrier) := M.side.comp (rimLift f t)
  have hr0 : ∀ y, r (y, 0) = M.bottom y := fun y => by
    obtain ⟨a0, a1, a2⟩ := coe_rimLift f t (y, 0)
    exact congrArg M.param (modelBottom_eq_modelSide_iff.2
      ⟨a0.symm, a1.symm, by rw [a2, htv]; simp⟩).symm
  let E : C(standardSurface f × I, P.carrier) :=
    j.comp ⟨fun p => (p.1, ⟨1 - 2 * (p.2 : ℝ), by linarith [p.2.2.2], by linarith [p.2.2.1]⟩),
      continuous_fst.prodMk ((continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩
  have hEinj : Function.Injective E := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hj.injective e)
    exact Prod.ext e1 (Subtype.ext (by linarith [congrArg Subtype.val e2]))
  have htop : ∀ x, (identity f).top x = (x, ⟨1, by norm_num⟩) := productParam_top
  have hbot : ∀ x, (identity f).bottom x = (x, ⟨-1, by norm_num⟩) := productParam_bottom
  have hEs : ∀ (x : standardSurface f) (w : Icc (-1 : ℝ) 1),
      j (x, w) = E (x, ⟨(1 - (w : ℝ)) / 2, by linarith [w.2.2], by linarith [w.2.1]⟩) := fun x w =>
    congrArg j (Prod.ext rfl (Subtype.ext (by
      show (w : ℝ) = 1 - 2 * ((1 - (w : ℝ)) / 2)
      ring)))
  obtain ⟨H, hHb, hH₁, hH₂, hHt, -⟩ := exists_homeomorph_absorb
    (α := M.bottom) (isTopologicalManifold_standardSurface f) M.isTopologicalManifold
    (M.isEmbedding_param.injective.comp modelBottom_injective) (fun x => M.param_mem_boundary _)
    r (M.isEmbedding_param.injective.comp (modelSide_injective.comp (rimLift_injective f htinj)))
    (fun p => M.param_mem_boundary _) hr0
    (fun p x e => by
      have h := (modelBottom_eq_modelSide_iff.1 (M.isEmbedding_param.injective e.symm)).2.2
      rw [(coe_rimLift f t p).2.2, htv] at h
      exact Subtype.ext (show (p.2 : ℝ) = 0 by linarith))
    (Z := range M.top) (isCompact_range M.top.continuous).isClosed
    (range_subset_iff.2 fun x => M.param_mem_boundary _)
    (fun w hw => by
      obtain ⟨p, rfl⟩ := M.range_param.symm.subset hw
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
      · obtain ⟨q, hq⟩ := exists_rimLift_eq f (t := t) y
          (b := ⟨((y : Space) 2 + 1) / 2, by linarith [(abs_le.1 y.2.2).1],
            by linarith [(abs_le.1 y.2.2).2]⟩)
          (by rw [htv]; show 2 * (((y : Space) 2 + 1) / 2) - 1 = _; ring)
        exact Or.inl (Or.inr ⟨_, congrArg M.side hq⟩)
      · exact Or.inl (Or.inl ⟨x, rfl⟩))
    (fun p ⟨x, e⟩ => by
      have h := (modelTop_eq_modelSide_iff.1 (M.isEmbedding_param.injective e)).2.2
      rw [(coe_rimLift f t p).2.2, htv] at h
      exact Subtype.ext (show (p.2 : ℝ) = 1 by linarith))
    (fun x ⟨y, e⟩ => modelTop_ne_modelBottom y x (M.isEmbedding_param.injective e))
    (K := ∅) isClosed_empty (empty_disjoint _)
    E i hEinj hi.injective
    (by
      refine eq_univ_of_forall fun z => ?_
      rcases hc.symm.subset (mem_univ z) with hz | ⟨⟨x, w⟩, rfl⟩
      · exact Or.inr hz
      · exact Or.inl ⟨_, (hEs x w).symm⟩)
    (fun x => by
      refine Eq.trans (congrArg j ?_) ((hm (M.bottom x) _).2 ⟨x, rfl, rfl⟩).symm
      rw [htop]
      exact Prod.ext rfl (Subtype.ext (show 1 - 2 * ((0 : I) : ℝ) = 1 by simp)))
    (fun p a e => by
      obtain ⟨x, e1, e2⟩ := (hm _ _).1 e.symm
      rw [htop] at e2
      obtain ⟨e3, e4⟩ := Prod.mk_inj.1 e2
      have h4 : 1 - 2 * (p.2 : ℝ) = 1 := congrArg Subtype.val e4
      exact ⟨Subtype.ext (show (p.2 : ℝ) = 0 by linarith), e1.trans (congrArg M.bottom e3).symm⟩)
  refine (equivalent_of_homeomorph H.symm fun p => H.symm_apply_eq.2 ?_)
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · exact (ht x).trans (hHt _ ⟨x, rfl⟩).symm
  · show P.side y = H (M.side y)
    have hy := abs_le.1 y.2.2
    obtain ⟨q, hq⟩ := exists_rimLift_eq f (t := t) y
      (b := ⟨((y : Space) 2 + 1) / 2, by linarith [hy.1], by linarith [hy.2]⟩)
      (by rw [htv]; show 2 * (((y : Space) 2 + 1) / 2) - 1 = _; ring)
    obtain ⟨c0, c1, -⟩ := coe_rimLift f t (q, ⟨((y : Space) 2 + 1) / 2, by linarith [hy.1],
      by linarith [hy.2]⟩)
    rw [hq] at c0 c1
    rw [show M.side y = r (q, ⟨((y : Space) 2 + 1) / 2, by linarith [hy.1], by linarith [hy.2]⟩)
      from (congrArg M.side hq).symm]
    rcases le_total 0 ((y : Space) 2) with h | h
    · rw [(IsComposite.side_eq hu hd y).1 h,
      hH₂ _ _ (show 1 / 2 ≤ ((y : Space) 2 + 1) / 2 by linarith)]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt y (c := 2 * (y : Space) 2 - 1)
        ⟨by linarith, by linarith [hy.2]⟩
      refine congrArg i (congrArg M.side (Subtype.ext (eq_iff_coord.2 ?_)))
      obtain ⟨b0, b1, b2⟩ := coe_rimLift f t
        (q, projIcc (0 : ℝ) 1 zero_le_one (2 * (((y : Space) 2 + 1) / 2) - 1))
      refine ⟨a0.trans (c0.trans b0.symm), a1.trans (c1.trans b1.symm), ?_⟩
      rw [a2, b2, htv, projIcc_of_mem _ ⟨by linarith, by linarith [hy.2]⟩]
      ring
    · rw [(IsComposite.side_eq hu hd y).2 h,
      hH₁ _ _ (show ((y : Space) 2 + 1) / 2 ≤ 1 / 2 by linarith)]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt y (c := 2 * (y : Space) 2 + 1)
        ⟨by linarith [hy.1], by linarith⟩
      obtain ⟨s0, s1⟩ := identity_side f (sideAt y (2 * (y : Space) 2 + 1))
      refine congrArg j (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · rw [s0, a0, a1]
        show _ = ((q.1 : standardSurface _) : Space)
        exact eq_iff_coord.2 ⟨by simp [c0], by simp [c1],
          by simp [apply_two_of_mem_boundary q.2]⟩
      · rw [s1, a2]
        show _ = 1 - 2 * (projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (((y : Space) 2 + 1) / 2)) : ℝ)
        rw [projIcc_of_mem _ ⟨by linarith, by linarith [hy.1]⟩]
        ring
  · refine (hb x).trans ((congrArg j ?_).trans (hHb x).symm)
    rw [hbot]
    exact Prod.ext rfl (Subtype.ext (show (-1 : ℝ) = 1 - 2 * ((1 : I) : ℝ) by norm_num))

end FiniteTypeFoundations.Cobordism

end
