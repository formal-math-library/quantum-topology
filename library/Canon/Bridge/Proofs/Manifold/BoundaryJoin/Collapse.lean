/-
Two cylinders without two half balls, mapped onto their join.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Bordism

/-!
# The join as a collapse of two cylinders

The join of `X` and `X'` is the disjoint union of the cylinders on `X` and `X'` without the two
open half balls of radius one half on the tops, with corresponding points of the two hemispheres
identified.  `collapse` is this map; it is the identity near the bottom and, on the tops, the map
to the connected sum.

## Main definitions

* `Canon.BoundaryJoin.unjoined`, `twin`, `outside`, `collapse`, `toSum`.

## Main results

* `collapse_eq_iff`, `exists_outside_collapse_eq`, `isLocalDiffeomorphAt_collapse`.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

/-- The cylinders on two surfaces, side by side. -/
abbrev unjoined (X X' : ClosedOrientedManifold 2) :
    Bordism (X.disjointUnion X') (X.disjointUnion X') :=
  (Bordism.cylinder (Diffeomorph.refl (𝓡 2) X.carrier ∞)
      (show IsOrientationPreserving X.orientation X.orientation
        (Diffeomorph.refl (𝓡 2) X.carrier ∞) from isOrientationPreserving_id _)).sum
    (Bordism.cylinder (Diffeomorph.refl (𝓡 2) X'.carrier ∞)
      (show IsOrientationPreserving X'.orientation X'.orientation
        (Diffeomorph.refl (𝓡 2) X'.carrier ∞) from isOrientationPreserving_id _))

variable {X X' F : ClosedOrientedManifold 2} {iL : Plane → X.carrier} {iR : Plane → X'.carrier}
  {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy X.orientation X'.orientation F.orientation iL iR ψ₁ ψ₂)

/-- The two discs in the disjoint union, `true` for the first. -/
def foot (iL : Plane → X.carrier) (iR : Plane → X'.carrier) :
    Bool → Plane → X.carrier ⊕ X'.carrier
  | true => fun v => Sum.inl (iL v)
  | false => fun v => Sum.inr (iR v)

/-- The two half-ball charts on the tops. -/
def twin (iL : Plane → X.carrier) (iR : Plane → X'.carrier) :
    Bool → Half → Cyl X ⊕ Cyl X'
  | true => fun p => Sum.inl (topChart iL p)
  | false => fun p => Sum.inr (topChart iR p)

/-- The twin half balls lie in the outer collar, over the foot of their horizontal coordinate. -/
theorem twin_eq_outCollar (b : Bool) (p : Half) :
    twin iL iR b p = (unjoined X X').outCollar (foot iL iR b p.1, p.2) := by
  cases b <;> rfl

/-- The two cylinders without the open half balls of radius one half. -/
def outside (iL : Plane → X.carrier) (iR : Plane → X'.carrier) : Set (Cyl X ⊕ Cyl X') :=
  {c | ∀ b p, gauge (toSpace p) < 1 / 2 → c ≠ twin iL iR b p}

include h in
/-- Each of the two feet is an open embedding of the plane. -/
theorem isOpenEmbedding_foot (b : Bool) : IsOpenEmbedding (foot iL iR b) := by
  cases b
  · exact IsOpenEmbedding.inr.comp h.disc₂.isOpenEmbedding
  · exact IsOpenEmbedding.inl.comp h.disc₁.isOpenEmbedding

/-- The two feet have disjoint images. -/
theorem foot_ne {b : Bool} {v w : Plane} : foot iL iR b v ≠ foot iL iR (!b) w := by
  cases b
  · exact Sum.inr_ne_inl
  · exact Sum.inl_ne_inr

/-- The centre of each half ball is not outside the half balls. -/
theorem twin_zero_notMem_outside (b : Bool) : twin iL iR b 0 ∉ outside iL iR := fun hc =>
  hc b 0 (by rw [toSpace_eq_zero.2 rfl, gauge_zero]; norm_num) rfl

/-- A point of the first cylinder is outside exactly when it avoids the half ball of gauge below
one half. -/
theorem inl_mem_outside_iff {c : Cyl X} :
    (Sum.inl c : Cyl X ⊕ Cyl X') ∈ outside iL iR ↔
      c ∉ topChart iL '' {p | gauge (toSpace p) < 1 / 2} := by
  refine ⟨fun hc ⟨p, hp, e⟩ => hc true p hp (congrArg Sum.inl e.symm), fun hc b p hp e => ?_⟩
  cases b
  · exact Sum.inl_ne_inr e
  · exact hc ⟨p, hp, (Sum.inl_injective e).symm⟩

/-- A point of the second cylinder is outside exactly when it avoids the half ball of gauge below
one half. -/
theorem inr_mem_outside_iff {c : Cyl X'} :
    (Sum.inr c : Cyl X ⊕ Cyl X') ∈ outside iL iR ↔
      c ∉ topChart iR '' {p | gauge (toSpace p) < 1 / 2} := by
  refine ⟨fun hc ⟨p, hp, e⟩ => hc false p hp (congrArg Sum.inr e.symm), fun hc b p hp e => ?_⟩
  cases b
  · exact hc ⟨p, hp, (Sum.inr_injective e).symm⟩
  · exact Sum.inr_ne_inl e

/-- A point of the first cylinder outside the half balls lies in its side. -/
theorem mem_side_of_inl_mem_outside {c : Cyl X}
    (hc : (Sum.inl c : Cyl X ⊕ Cyl X') ∈ outside iL iR) : c ∈ side iL := fun e =>
  twin_zero_notMem_outside true ((mem_singleton_iff.1 e) ▸ hc)

/-- A point of the second cylinder outside the half balls lies in its side. -/
theorem mem_side_of_inr_mem_outside {c : Cyl X'}
    (hc : (Sum.inr c : Cyl X ⊕ Cyl X') ∈ outside iL iR) : c ∈ side iR := fun e =>
  twin_zero_notMem_outside false ((mem_singleton_iff.1 e) ▸ hc)

include h in
/-- The complement of the two open half balls is closed. -/
theorem isClosed_outside : IsClosed (outside iL iR) := by
  rw [← isOpen_compl_iff]
  have ho : ∀ b, IsOpenEmbedding (twin iL iR b) := fun
    | true => IsOpenEmbedding.inl.comp (isOpenEmbedding_topChart h.disc₁)
    | false => IsOpenEmbedding.inr.comp (isOpenEmbedding_topChart h.disc₂)
  have e : (outside iL iR)ᶜ = ⋃ b, twin iL iR b '' {p | gauge (toSpace p) < 1 / 2} := by
    ext c
    simp only [outside, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, mem_iUnion, mem_image]
    exact exists₂_congr fun b p => ⟨fun ⟨hp, e⟩ => ⟨hp, e.symm⟩, fun ⟨hp, e⟩ => ⟨hp, e.symm⟩⟩
  rw [e]
  exact isOpen_iUnion fun b => (ho b).isOpenMap _
    (isOpen_lt (continuous_gauge.comp continuous_toSpace) continuous_const)

/-- The inner collar is outside the half balls. -/
theorem inCollar_mem_outside (p : (X.disjointUnion X').Collar) :
    (unjoined X X').inCollar p ∈ outside iL iR := fun b q _ e =>
  disjoint_left.1 (unjoined X X').disjoint_collars (mem_range_self p)
    ⟨_, (twin_eq_outCollar b q).symm.trans e.symm⟩

/-- A point of the connected sum used for the two centres. -/
def basePoint : F.carrier :=
  ψ₁ ⟨iL (EuclideanSpace.single 0 1), fun e => by
    simpa using congrArg norm (h.disc₁.isOpenEmbedding.injective (mem_singleton_iff.1 e))⟩

open Classical in
/-- The map of the two surfaces to the connected sum, the centres sent to the base point. -/
def toSum : X.carrier ⊕ X'.carrier → F.carrier :=
  Sum.elim (fun a => if ha : a ∈ puncturedAt (𝓡 2) (iL 0) then ψ₁ ⟨a, ha⟩ else basePoint h)
    fun a => if ha : a ∈ puncturedAt (𝓡 2) (iR 0) then ψ₂ ⟨a, ha⟩ else basePoint h

open Classical in
/-- The collapse of the two cylinders onto the join. -/
def collapse : Cyl X ⊕ Cyl X' → Space h :=
  Sum.elim
    (fun c => if hc : c ∈ side iL then OpenGluing.left (transition h) ⟨c, hc⟩
      else top h (basePoint h, 0))
    fun c => if hc : c ∈ side iR then OpenGluing.right (transition h) ⟨c, hc⟩
      else top h (basePoint h, 0)

/-- On the side of the first cylinder the collapse is the left map into the glued space. -/
theorem collapse_inl {c : Cyl X} (hc : c ∈ side iL) :
    collapse h (Sum.inl c) = OpenGluing.left (transition h) ⟨c, hc⟩ :=
  dif_pos hc

/-- On the side of the second cylinder the collapse is the right map into the glued space. -/
theorem collapse_inr {c : Cyl X'} (hc : c ∈ side iR) :
    collapse h (Sum.inr c) = OpenGluing.right (transition h) ⟨c, hc⟩ :=
  dif_pos hc

/-- The collapse takes the inner collar to the bottom collar of the join. -/
theorem collapse_inCollar (p : (X.disjointUnion X').Collar) :
    collapse h ((unjoined X X').inCollar p) = bottom h p := by
  rcases p with ⟨a | a, z⟩
  · exact collapse_inl h (bottomSide iL (a, z)).2
  · exact collapse_inr h (bottomSide iR (a, z)).2

/-- On the tops the collapse is the map to the connected sum. -/
theorem collapse_outCollar_zero (a : (X.disjointUnion X').carrier) :
    collapse h ((unjoined X X').outCollar (a, 0)) = top h (toSum h a, 0) := by
  rcases a with a | a
  · show collapse h (Sum.inl (cylinderCollarTop X.carrier (a, 0))) = top h (toSum h (Sum.inl a), 0)
    by_cases ha : a ∈ puncturedAt (𝓡 2) (iL 0)
    · have hc : cylinderCollarTop X.carrier (a, 0) ∈ side iL := fun e =>
        ha (congrArg Prod.fst (mem_singleton_iff.1 e) : a = iL 0)
      rw [collapse_inl h hc, left_top_eq h ⟨a, ha⟩ rfl]
      simp [toSum, ha]
    · have hc : cylinderCollarTop X.carrier (a, 0) ∉ side iL := fun hc =>
        hc (by rw [mem_singleton_iff, mem_singleton_iff.1 (not_not.1 ha)]; rfl)
      simp [collapse, toSum, ha, hc]
  · show collapse h (Sum.inr (cylinderCollarTop X'.carrier (a, 0))) = top h (toSum h (Sum.inr a), 0)
    by_cases ha : a ∈ puncturedAt (𝓡 2) (iR 0)
    · have hc : cylinderCollarTop X'.carrier (a, 0) ∈ side iR := fun e =>
        ha (congrArg Prod.fst (mem_singleton_iff.1 e) : a = iR 0)
      rw [collapse_inr h hc, right_top_eq h ⟨a, ha⟩ rfl]
      simp [toSum, ha]
    · have hc : cylinderCollarTop X'.carrier (a, 0) ∉ side iR := fun hc =>
        hc (by rw [mem_singleton_iff, mem_singleton_iff.1 (not_not.1 ha)]; rfl)
      simp [collapse, toSum, ha, hc]

/-- Outside the half balls the collapse is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collapse {c : Cyl X ⊕ Cyl X'} (hc : c ∈ outside iL iR) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (collapse h) c := by
  rcases c with c | c
  · exact IsLocalDiffeomorphAt.of_comp_right
      (f := fun a : side iL => (Sum.inl a.1 : Cyl X ⊕ Cyl X'))
      (x := ⟨c, mem_side_of_inl_mem_outside hc⟩)
      (((side iL).isLocalDiffeomorph_val _).comp _ _ (isLocalDiffeomorph_inl _))
      ((OpenGluing.isLocalDiffeomorph_left (Φ := transition h) _).congr_of_eventuallyEq
        (.of_forall fun a => collapse_inl h a.2))
  · exact IsLocalDiffeomorphAt.of_comp_right
      (f := fun a : side iR => (Sum.inr a.1 : Cyl X ⊕ Cyl X'))
      (x := ⟨c, mem_side_of_inr_mem_outside hc⟩)
      (((side iR).isLocalDiffeomorph_val _).comp _ _ (isLocalDiffeomorph_inr _))
      ((OpenGluing.isLocalDiffeomorph_right (Φ := transition h) _).congr_of_eventuallyEq
        (.of_forall fun a => collapse_inr h a.2))

/-- Outside the half balls the collapse preserves orientation. -/
theorem preservesOrientationAt_collapse {c : Cyl X ⊕ Cyl X'} (hc : c ∈ outside iL iR) :
    PreservesOrientationAt (X.cylinderOrientation.sum X'.cylinderOrientation) (orientation h)
      (collapse h) c := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd := (isLocalDiffeomorphAt_collapse h hc).mdifferentiableAt hn
  rcases c with c | c
  · have hv := ((side iL).isLocalDiffeomorph_val (I := collarModel 2) (n := ∞)
      ⟨c, mem_side_of_inl_mem_outside hc⟩).mdifferentiableAt hn
    exact PreservesOrientationAt.of_comp_right
      (f := fun a : side iL => (Sum.inl a.1 : Cyl X ⊕ Cyl X'))
      (x := ⟨c, mem_side_of_inl_mem_outside hc⟩)
      (PreservesOrientationAt.comp (f := Subtype.val)
        ((X.cylinderOrientation.isOrientationPreserving_inl X'.cylinderOrientation) c)
        (X.cylinderOrientation.isOrientationPreserving_restrict (side iL) _)
        (mdifferentiableAt_inl c) hv)
      (PreservesOrientationAt.congr (OpenGluing.isOrientationPreserving_left
        (fun _ hb => preservesOrientationAt_transition h hb) _)
        (.of_forall fun a => collapse_inl h a.2))
      hd ((mdifferentiableAt_inl c).comp _ hv)
  · have hv := ((side iR).isLocalDiffeomorph_val (I := collarModel 2) (n := ∞)
      ⟨c, mem_side_of_inr_mem_outside hc⟩).mdifferentiableAt hn
    exact PreservesOrientationAt.of_comp_right
      (f := fun a : side iR => (Sum.inr a.1 : Cyl X ⊕ Cyl X'))
      (x := ⟨c, mem_side_of_inr_mem_outside hc⟩)
      (PreservesOrientationAt.comp (f := Subtype.val)
        ((X.cylinderOrientation.isOrientationPreserving_inr X'.cylinderOrientation) c)
        (X'.cylinderOrientation.isOrientationPreserving_restrict (side iR) _)
        (mdifferentiableAt_inr c) hv)
      (PreservesOrientationAt.congr (OpenGluing.isOrientationPreserving_right
        (fun _ hb => preservesOrientationAt_transition h hb) _)
        (.of_forall fun a => collapse_inr h a.2))
      hd ((mdifferentiableAt_inr c).comp _ hv)

/-- The collapse is continuous outside the half balls. -/
theorem continuousOn_collapse : ContinuousOn (collapse h) (outside iL iR) := fun _ hc =>
  (isLocalDiffeomorphAt_collapse h hc).contMDiffAt.continuousAt.continuousWithinAt

/-- Each point of the join is the collapse of a point outside the half balls. -/
theorem exists_outside_collapse_eq (x : Space h) :
    ∃ c ∈ outside iL iR, collapse h c = x := by
  obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := eq_left_or_right h x
  · exact ⟨Sum.inl a.1, inl_mem_outside_iff.2 ha, collapse_inl h a.2⟩
  · exact ⟨Sum.inr b.1, inr_mem_outside_iff.2 hb, collapse_inr h b.2⟩

/-- Every point of the connected sum comes from a point of the tops outside the half balls. -/
theorem exists_toSum_eq (f : F.carrier) :
    ∃ a, (unjoined X X').outCollar (a, 0) ∈ outside iL iR ∧ toSum h a = f := by
  have key : ∀ (b : Bool) (v : Plane) (p : Half), gauge (toSpace p) < 1 / 2 →
      (unjoined X X').outCollar (foot iL iR b v, 0) = twin iL iR b p → ‖v‖ < 1 / 2 := by
    intro b v p hp e
    rw [twin_eq_outCollar] at e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((unjoined X X').isOpenEmbedding_outCollar.injective e)
    rw [show toSpace p = (p.1, halfLineCoord p.2) from rfl, ← e₂, halfLineCoord_zero,
      gauge_of_flat (by rw [show ((p.1, (0 : ℝ))).2 = 0 from rfl, abs_zero]; positivity)] at hp
    rwa [← (isOpenEmbedding_foot h b).injective e₁] at hp
  rcases h.exists_eq f with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · by_cases ha : (a : X.carrier) ∈ iL '' ball 0 (1 / 2)
    · obtain ⟨v, hv, ea⟩ := ha
      rw [mem_ball_zero_iff] at hv
      obtain ⟨q, hq⟩ := (h.mem_range_iff a).2 ⟨v, mem_ball_zero_iff.2 (by linarith), ea⟩
      refine ⟨Sum.inr q.1, fun b p hp e => ?_, ?_⟩
      · obtain ⟨u, hu, t, ht, et, eq'⟩ := (h.eq_iff a q).1 hq.symm
        have hvt : ‖v‖ = t := by
          rw [h.disc₁.isOpenEmbedding.injective (ea.trans et), norm_smul_of_mem_sphere hu ht.1.le]
        cases b
        · have := key false ((1 - t) • u) p hp (by rw [← e, eq']; rfl)
          rw [norm_smul_of_mem_sphere hu (by linarith [ht.2])] at this
          linarith
        · exact Sum.inr_ne_inl e
      · simp [toSum, q.2, hq]
    · refine ⟨Sum.inl a.1, fun b p hp e => ?_, by simp [toSum, a.2]⟩
      cases b
      · exact Sum.inl_ne_inr e
      · have ea : a.1 = iL p.1 := congrArg Prod.fst (Sum.inl_injective e)
        exact ha ⟨p.1, mem_ball_zero_iff.2 (key true p.1 p hp (by rw [← e, ea]; rfl)), ea.symm⟩
  · by_cases ha : (a : X'.carrier) ∈ iR '' ball 0 (1 / 2)
    · obtain ⟨v, hv, ea⟩ := ha
      rw [mem_ball_zero_iff] at hv
      have hv0 : v ≠ 0 := fun e => a.2 (mem_singleton_iff.2 (by rw [← ea, e]))
      have hr := norm_pos_iff.2 hv0
      set w : Plane := (1 - ‖v‖) • (‖v‖⁻¹ • v) with hwdef
      have hw : ‖w‖ = 1 - ‖v‖ := by
        rw [hwdef, norm_smul_of_mem_sphere _ (by linarith)]
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
      have hw0 : iL w ≠ iL 0 := fun e => by
        have := h.disc₁.isOpenEmbedding.injective e
        rw [this, norm_zero] at hw
        linarith
      have hq : ψ₁ ⟨iL w, fun e => hw0 (mem_singleton_iff.1 e)⟩ = ψ₂ a :=
        (h.eq_iff _ a).2 ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'],
          1 - ‖v‖, ⟨by linarith, by linarith⟩, rfl,
          by rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ea]⟩
      refine ⟨Sum.inl (iL w), fun b p hp e => ?_, ?_⟩
      · cases b
        · exact Sum.inl_ne_inr e
        · have := key true w p hp (by rw [← e]; rfl)
          linarith
      · have : iL w ∈ puncturedAt (𝓡 2) (iL 0) := fun e => hw0 (mem_singleton_iff.1 e)
        simp [toSum, this, hq]
    · refine ⟨Sum.inr a.1, fun b p hp e => ?_, by simp [toSum, a.2]⟩
      cases b
      · have ea : a.1 = iR p.1 := congrArg Prod.fst (Sum.inr_injective e)
        exact ha ⟨p.1, mem_ball_zero_iff.2 (key false p.1 p hp (by rw [← e, ea]; rfl)), ea.symm⟩
      · exact Sum.inr_ne_inl e

/-- Corresponding points of the two hemispheres have one image. -/
theorem collapse_twin {p : Half} (hp : gauge (toSpace p) = 1 / 2) (b : Bool) :
    collapse h (twin iL iR b p) = collapse h (twin iL iR (!b) p) := by
  have hp' : p ∈ puncturedHalfBall :=
    ⟨fun e => by rw [e, gauge_zero] at hp; norm_num at hp,
      show gauge (toSpace p) < 1 by rw [hp]; norm_num⟩
  have hfix : flipHalf p = p := toSpace_injective (by
    rw [toSpace_flipHalf hp', flip, hp]
    norm_num)
  have hp0 : p ≠ 0 := fun e => hp'.1 (toSpace_eq_zero.2 e)
  have key : collapse h (twin iL iR true p) = collapse h (twin iL iR false p) := by
    show collapse h (Sum.inl _) = collapse h (Sum.inr _)
    rw [collapse_inl h (topChart_mem_side h.disc₁ hp0),
      collapse_inr h (topChart_mem_side h.disc₂ hp0)]
    exact (left_eq_right_iff h).2 ⟨p, hp', rfl, by rw [hfix]⟩
  cases b
  exacts [key.symm, key]

/-- Two points outside the half balls go to one point just if they are equal or corresponding
points of the two hemispheres. -/
theorem collapse_eq_iff {c c' : Cyl X ⊕ Cyl X'} (hc : c ∈ outside iL iR)
    (hc' : c' ∈ outside iL iR) :
    collapse h c = collapse h c' ↔
      c = c' ∨ ∃ b p, gauge (toSpace p) = 1 / 2 ∧ c = twin iL iR b p ∧
        c' = twin iL iR (!b) p := by
  refine ⟨fun e => ?_, ?_⟩
  swap
  · rintro (rfl | ⟨b, p, hp, rfl, rfl⟩)
    exacts [rfl, collapse_twin h hp b]
  have key : ∀ {a : side iL} {b : side iR},
      (Sum.inl a.1 : Cyl X ⊕ Cyl X') ∈ outside iL iR →
      (Sum.inr b.1 : Cyl X ⊕ Cyl X') ∈ outside iL iR →
      OpenGluing.left (transition h) a = OpenGluing.right (transition h) b →
      ∃ p, gauge (toSpace p) = 1 / 2 ∧ (Sum.inl a.1 : Cyl X ⊕ Cyl X') = twin iL iR true p ∧
        (Sum.inr b.1 : Cyl X ⊕ Cyl X') = twin iL iR false p := by
    intro a b ha hb e
    obtain ⟨p, hp, e₁, e₂⟩ := (left_eq_right_iff h).1 e
    have h₁ : ¬gauge (toSpace p) < 1 / 2 := fun hlt => hb false p hlt (congrArg Sum.inr e₁.symm)
    have h₂ : ¬gauge (toSpace (flipHalf p)) < 1 / 2 := fun hlt =>
      ha true _ hlt (congrArg Sum.inl e₂.symm)
    rw [toSpace_flipHalf hp, gauge_flip hp] at h₂
    have hq : gauge (toSpace p) = 1 / 2 := by linarith [not_lt.1 h₁, not_lt.1 h₂]
    have hfix : flipHalf p = p := toSpace_injective (by
      rw [toSpace_flipHalf hp, flip, hq]
      norm_num)
    exact ⟨p, hq, congrArg Sum.inl (e₂.symm.trans (congrArg _ hfix)), congrArg Sum.inr e₁.symm⟩
  rcases c with c | c <;> rcases c' with c' | c'
  · rw [collapse_inl h (mem_side_of_inl_mem_outside hc),
      collapse_inl h (mem_side_of_inl_mem_outside hc')] at e
    exact .inl (congrArg Sum.inl (congrArg Subtype.val (OpenGluing.left_injective e)))
  · rw [collapse_inl h (mem_side_of_inl_mem_outside hc),
      collapse_inr h (mem_side_of_inr_mem_outside hc')] at e
    obtain ⟨p, hp, e₁, e₂⟩ := key hc hc' e
    exact .inr ⟨true, p, hp, e₁, e₂⟩
  · rw [collapse_inr h (mem_side_of_inr_mem_outside hc),
      collapse_inl h (mem_side_of_inl_mem_outside hc')] at e
    obtain ⟨p, hp, e₁, e₂⟩ := key hc' hc e.symm
    exact .inr ⟨false, p, hp, e₂, e₁⟩
  · rw [collapse_inr h (mem_side_of_inr_mem_outside hc),
      collapse_inr h (mem_side_of_inr_mem_outside hc')] at e
    exact .inl (congrArg Sum.inr (congrArg Subtype.val (OpenGluing.right_injective e)))

/-- Only the point of the inner collar collapses to a given point of the bottom collar. -/
theorem eq_inCollar_of_collapse_eq {c : Cyl X ⊕ Cyl X'} (hc : c ∈ outside iL iR)
    {q : (X.disjointUnion X').Collar} (e : collapse h c = bottom h q) :
    c = (unjoined X X').inCollar q := by
  rw [← collapse_inCollar h q] at e
  rcases (collapse_eq_iff h hc (inCollar_mem_outside q)).1 e with e | ⟨b, p, -, -, e⟩
  · exact e
  · exact (disjoint_left.1 (unjoined X X').disjoint_collars (mem_range_self q)
      ⟨_, (twin_eq_outCollar _ _).symm.trans e.symm⟩).elim

/-- A point outside that collapses into the top lies on a top, over the same point of the
connected sum. -/
theorem exists_eq_outCollar_of_collapse_eq {c : (unjoined X X').carrier}
    (hc : c ∈ outside iL iR) {f : F.carrier} (e : collapse h c = top h (f, 0)) :
    ∃ a, toSum h a = f ∧ c = (unjoined X X').outCollar (a, 0) := by
  obtain ⟨a, ha, rfl⟩ := exists_toSum_eq h f
  rw [← collapse_outCollar_zero h] at e
  rcases (collapse_eq_iff h hc ha).1 e with e' | ⟨b, p, hp, rfl, e'⟩
  · exact ⟨a, rfl, e'⟩
  · rw [twin_eq_outCollar] at e'
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((unjoined X X').isOpenEmbedding_outCollar.injective e')
    refine ⟨foot iL iR b p.1, ?_, by rw [twin_eq_outCollar, ← e₂]⟩
    have hb : collapse h ((unjoined X X').outCollar (foot iL iR b p.1, 0)) =
        collapse h ((unjoined X X').outCollar (a, 0)) := by
      have h₁ := collapse_twin h hp b
      rw [twin_eq_outCollar, twin_eq_outCollar, ← e₂] at h₁
      rw [e₁]
      exact h₁
    rw [collapse_outCollar_zero, collapse_outCollar_zero] at hb
    exact congrArg Prod.fst (top_injective h hb)

end Canon.BoundaryJoin

end
