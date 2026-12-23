/-
Two cylinders joined along their tops: the bordism to a connected sum.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Chart
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing

/-!
# The join of two surfaces into their connected sum

From an oriented connected sum `F` of surfaces `X`, `X'` we glue the cylinders on `X` and `X'`,
without the centres of the discs on their tops, by reversing the radius of half balls at these
centres.  The result is a bordism from `X ⊔ X'` to `F`, the boundary connected sum of the
cylinders along their tops.

## Main definitions

* `Canon.BoundaryJoin.transition`: the gluing map;
* `Canon.BoundaryJoin.join`: the bordism.

## Main results

* `left_eq_right_iff`, `left_top_eq`, `right_top_eq`, `eq_left_or_right`: how the two pieces lie in the bordism.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

variable {X X' F : ClosedOrientedManifold 2} {o : ManifoldOrientation (𝓡 2) X.carrier}
  {i : Plane → X.carrier}

/-- The cylinder without the centre of the disc on its top. -/
abbrev side (i : Plane → X.carrier) : TopologicalSpace.Opens (Cyl X) :=
  puncturedAt (collarModel 2) (topChart i 0)

/-- The bottom collar in the punctured cylinder. -/
def bottomSide (i : Plane → X.carrier) (p : X.Collar) : side i :=
  ⟨cylinderCollarBot X.carrier p, cylinderCollarBot_ne_topChart i p 0⟩

instance (i : Plane → X.carrier) : Nonempty (side i) := ⟨bottomSide i (i 0, 0)⟩

theorem isLocalDiffeomorph_bottomSide (i : Plane → X.carrier) :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (bottomSide i) := fun p =>
  ((side i).isLocalDiffeomorph_val _).of_comp
    (isOpenEmbedding_cylinderCollarBot.continuous.subtype_mk _).continuousAt
    (isLocalDiffeomorph_cylinderCollarBot p)

theorem isOrientationPreserving_bottomSide (i : Plane → X.carrier) :
    IsOrientationPreserving X.collarOrientation (X.cylinderOrientation.restrict (side i))
      (bottomSide i) := fun p =>
  PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := X.cylinderOrientation)
    (X.cylinderOrientation.isOrientationPreserving_restrict (side i) _)
    ((isOrientationPreserving_id X.orientation).prodMap isOrientationPreserving_intervalCollar
      mdifferentiable_id (contMDiff_intervalCollar.mdifferentiable (by simp)) p)
    (((side i).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_bottomSide i p).mdifferentiableAt (by simp))

theorem bottomSide_injective (i : Plane → X.carrier) : Injective (bottomSide i) :=
  fun _ _ e => isOpenEmbedding_cylinderCollarBot.injective (congrArg Subtype.val e)

/-- The squeezed collar of the top in the punctured cylinder. -/
def topSide (i : Plane → X.carrier)
    (p : puncturedAt (𝓡 2) (i 0) × EuclideanHalfSpace 1) : side i :=
  ⟨squeezedCollar i (p.1, p.2), fun e => p.1.2 (congrArg Prod.fst (mem_singleton_iff.1 e))⟩

theorem isLocalDiffeomorph_topSide (hi : IsOrientedDisc o i) :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (topSide i) := fun p => by
  have h : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
      (Subtype.val ∘ topSide i) p :=
    (((puncturedAt (𝓡 2) (i 0)).isLocalDiffeomorph_val p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
      (isLocalDiffeomorphAt_squeezedCollar hi (p := ((p.1 : X.carrier), p.2)) p.1.2)
  exact ((side i).isLocalDiffeomorph_val _).of_comp
    (IsInducing.subtypeVal.continuousAt_iff.2 h.contMDiffAt.continuousAt) h

theorem topSide_injective (hi : IsOrientedDisc o i) : Injective (topSide i) := fun p q e => by
  have h := injOn_squeezedCollar hi (x₁ := ((p.1 : X.carrier), p.2)) (x₂ := ((q.1 : X.carrier),
    q.2)) p.1.2 q.1.2 (congrArg Subtype.val e)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)

theorem preservesOrientationAt_topSide (hi : IsOrientedDisc o i)
    (p : puncturedAt (𝓡 2) (i 0) × EuclideanHalfSpace 1) :
    PreservesOrientationAt
      ((X.orientation.restrict (puncturedAt (𝓡 2) (i 0))).prod (ManifoldOrientation.halfSpace 1))
      (-(X.cylinderOrientation.restrict (side i))) (topSide i) p := by
  have hv : MDifferentiableAt (collarModel 2) (collarModel 2)
      (Prod.map Subtype.val id : puncturedAt (𝓡 2) (i 0) × EuclideanHalfSpace 1 → X.Collar) p :=
    (((puncturedAt (𝓡 2) (i 0)).isLocalDiffeomorph_val (n := ∞) p.1).mdifferentiableAt
      (by simp)).prodMap mdifferentiableAt_id
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := -X.cylinderOrientation)
    (preservesOrientationAt_neg_neg_iff.2
      (X.cylinderOrientation.isOrientationPreserving_restrict (side i) _)) ?_
    (((side i).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_topSide hi p).mdifferentiableAt (by simp))
  exact PreservesOrientationAt.comp (f := Prod.map Subtype.val id) (x := p)
    (preservesOrientationAt_squeezedCollar hi (p := ((p.1 : X.carrier), p.2)) p.1.2)
    ((PreservesOrientationAt.prodMap (X.orientation.isOrientationPreserving_restrict _ p.1)
      (preservesOrientationAt_id p.2)
      (((puncturedAt (𝓡 2) (i 0)).isLocalDiffeomorph_val (n := ∞) p.1).mdifferentiableAt (by simp))
      mdifferentiableAt_id))
    ((isLocalDiffeomorphAt_squeezedCollar hi
      (p := ((p.1 : X.carrier), p.2)) p.1.2).mdifferentiableAt (by simp)) hv

variable {iL : Plane → X.carrier} {iR : Plane → X'.carrier}
  {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy X.orientation X'.orientation F.orientation iL iR ψ₁ ψ₂)

/-- Reversal of the radius between the half balls at the two centres. -/
def transition : PartialDiffeomorph (collarModel 2) (collarModel 2) (side iR) (side iL) ∞ :=
  ((side iR).isLocalDiffeomorph_val.toPartialDiffeomorphOfInjective
      Subtype.val_injective).trans
    ((((isLocalDiffeomorph_topChart h.disc₂).toPartialDiffeomorphOfInjective
      (isOpenEmbedding_topChart h.disc₂).injective).symm).trans
    (flipHalfDiffeo.trans
    (((isLocalDiffeomorph_topChart h.disc₁).toPartialDiffeomorphOfInjective
      (isOpenEmbedding_topChart h.disc₁).injective).trans
    ((side iL).isLocalDiffeomorph_val.toPartialDiffeomorphOfInjective
      Subtype.val_injective).symm)))

theorem flipHalf_ne_zero {p : Half} (hp : p ∈ puncturedHalfBall) : flipHalf p ≠ 0 := fun e =>
  (flipHalf_mem hp).1 (toSpace_eq_zero.2 e)

theorem topChart_mem_side (hi : IsOrientedDisc o i) {p : Half} (hp : p ≠ 0) :
    topChart i p ∈ side i :=
  fun e => hp ((isOpenEmbedding_topChart hi).injective (mem_singleton_iff.1 e))

theorem mem_transition_source {b : side iR} :
    b ∈ (transition h).source ↔ ∃ p ∈ puncturedHalfBall, topChart iR p = b.1 := by
  constructor
  · rintro ⟨-, hb, hp, -⟩
    exact ⟨invFun (topChart iR) b.1, hp, invFun_eq hb⟩
  · rintro ⟨p, hp, e⟩
    have hinv : invFun (topChart iR) b.1 = p := by
      rw [← e]
      exact leftInverse_invFun (isOpenEmbedding_topChart h.disc₂).injective p
    refine ⟨mem_univ _, ⟨p, e⟩, ?_, mem_univ _, ?_⟩
    · show invFun (topChart iR) b.1 ∈ puncturedHalfBall
      rwa [hinv]
    · show topChart iL (flipHalf (invFun (topChart iR) b.1)) ∈ range Subtype.val
      rw [hinv]
      exact ⟨⟨_, topChart_mem_side h.disc₁ (flipHalf_ne_zero hp)⟩, rfl⟩

theorem val_transition {b : side iR} {p : Half} (hp : p ∈ puncturedHalfBall)
    (e : topChart iR p = b.1) : (transition h b : Cyl X) = topChart iL (flipHalf p) := by
  have hinv : invFun (topChart iR) b.1 = p := by
    rw [← e]
    exact leftInverse_invFun (isOpenEmbedding_topChart h.disc₂).injective p
  show ((invFun (Subtype.val : side iL → Cyl X)
    (topChart iL (flipHalf (invFun (topChart iR) b.1))) : side iL) : Cyl X) = _
  rw [hinv]
  exact invFun_eq (f := (Subtype.val : side iL → Cyl X))
    ⟨⟨_, topChart_mem_side h.disc₁ (flipHalf_ne_zero hp)⟩, rfl⟩

theorem mem_transition_target {a : side iL} :
    a ∈ (transition h).target ↔ ∃ p ∈ puncturedHalfBall, topChart iL p = a.1 := by
  constructor
  · intro ha
    obtain ⟨q, hq, e⟩ := (mem_transition_source h).1 ((transition h).map_target' ha)
    refine ⟨flipHalf q, flipHalf_mem hq, (val_transition h hq e).symm.trans ?_⟩
    exact congrArg Subtype.val ((transition h).right_inv' ha)
  · rintro ⟨p, hp, e⟩
    set b : side iR := ⟨_, topChart_mem_side h.disc₂ (flipHalf_ne_zero hp)⟩ with hb
    have hs : b ∈ (transition h).source :=
      (mem_transition_source h).2 ⟨_, flipHalf_mem hp, rfl⟩
    have ea : transition h b = a := Subtype.ext
      ((val_transition h (flipHalf_mem hp) (b := b) rfl).trans
        (by rw [flipHalf_flipHalf hp, e]))
    exact ea ▸ (transition h).map_source' hs

theorem preservesOrientationAt_transition {b : side iR} (hb : b ∈ (transition h).source) :
    PreservesOrientationAt (X'.cylinderOrientation.restrict (side iR))
      (X.cylinderOrientation.restrict (side iL)) (transition h) b := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨p, hp, e⟩ := (mem_transition_source h).1 hb
  have hR := h.disc₂
  have hinj := (isOpenEmbedding_topChart hR).injective
  have hloc := isLocalDiffeomorph_topChart hR p
  have hinvd : MDifferentiableAt (collarModel 2) (collarModel 2)
      (invFun (topChart iR)) (topChart iR p) :=
    (hloc.of_comp_right (h := invFun (topChart iR))
      (((Diffeomorph.refl (collarModel 2) Half ∞).isLocalDiffeomorph p).congr_of_eventuallyEq
        (.of_forall fun q => leftInverse_invFun hinj q))).mdifferentiableAt hn
  have hneg : -((-X'.orientation).prod (ManifoldOrientation.Icc 0 1)) = X'.cylinderOrientation := by
    rw [(ManifoldOrientation.ext (funext fun q => prodOrientation_neg_left _ _) :
      (-X'.orientation).prod (ManifoldOrientation.Icc 0 1) = -X'.cylinderOrientation), neg_neg]
  have h₁ : PreservesOrientationAt X'.cylinderOrientation halfOrientation
      (invFun (topChart iR)) (topChart iR p) :=
    (hneg ▸ preservesOrientationAt_topChart hR p :
      PreservesOrientationAt halfOrientation X'.cylinderOrientation (topChart iR) p).of_comp_right
      ((preservesOrientationAt_id p).congr (.of_forall fun q => leftInverse_invFun hinj q))
      hinvd (hloc.mdifferentiableAt hn)
  have hflip : MDifferentiableAt (collarModel 2) (collarModel 2) flipHalf p :=
    (isLocalDiffeomorphAt_flipHalf hp).mdifferentiableAt hn
  have h₂ : PreservesOrientationAt halfOrientation X.cylinderOrientation
      (topChart iL ∘ flipHalf) p :=
    (preservesOrientationAt_neg_left_iff.2
      (preservesOrientationAt_topChart h.disc₁ (flipHalf p))).comp
      (preservesOrientationAt_flipHalf hp)
      ((isLocalDiffeomorph_topChart h.disc₁ _).mdifferentiableAt hn) hflip
  have hp' : invFun (topChart iR) (topChart iR p) = p := leftInverse_invFun hinj p
  have hd₂ : MDifferentiableAt (collarModel 2) (collarModel 2)
      (topChart iL ∘ flipHalf) (invFun (topChart iR) (topChart iR p)) := by
    rw [hp']
    exact ((isLocalDiffeomorph_topChart h.disc₁ _).mdifferentiableAt hn).comp p hflip
  have h₃ : PreservesOrientationAt X'.cylinderOrientation X.cylinderOrientation
      ((topChart iL ∘ flipHalf) ∘ invFun (topChart iR)) (topChart iR p) :=
    PreservesOrientationAt.comp (hp'.symm ▸ h₂) h₁ hd₂ hinvd
  have hval : MDifferentiableAt (collarModel 2) (collarModel 2)
      (Subtype.val : side iR → Cyl X') b :=
    ((side iR).isLocalDiffeomorph_val (n := ∞) b).mdifferentiableAt hn
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := X.cylinderOrientation)
    (X.cylinderOrientation.isOrientationPreserving_restrict (side iL) _) ?_
    (((side iL).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt hn)
    ((transition h).mdifferentiableAt hn hb)
  refine (PreservesOrientationAt.comp (g := (topChart iL ∘ flipHalf) ∘ invFun (topChart iR))
    (f := Subtype.val) (e ▸ h₃)
    (X'.cylinderOrientation.isOrientationPreserving_restrict (side iR) b)
    (e ▸ hd₂.comp _ hinvd) hval).congr ?_
  filter_upwards [(transition h).open_source.mem_nhds hb] with c hc
  obtain ⟨q, hq, e'⟩ := (mem_transition_source h).1 hc
  show (transition h c : Cyl X) = topChart iL (flipHalf (invFun (topChart iR) c.1))
  rw [val_transition h hq e', ← e', leftInverse_invFun hinj q]

/-- The glued space. -/
abbrev Space : Type := OpenGluing (transition h)

/-- Points of the two pieces agree just on the half balls, with radii reversed. -/
theorem left_eq_right_iff {a : side iL} {b : side iR} :
    OpenGluing.left (transition h) a = OpenGluing.right (transition h) b ↔
      ∃ p ∈ puncturedHalfBall, topChart iR p = b.1 ∧ topChart iL (flipHalf p) = a.1 := by
  rw [OpenGluing.left_eq_right_iff]
  constructor
  · rintro ⟨hb, rfl⟩
    obtain ⟨p, hp, e⟩ := (mem_transition_source h).1 hb
    exact ⟨p, hp, e, (val_transition h hp e).symm⟩
  · rintro ⟨p, hp, e, e'⟩
    exact ⟨(mem_transition_source h).2 ⟨p, hp, e⟩,
      Subtype.ext ((val_transition h hp e).trans e')⟩

theorem t2Space : T2Space (Space h) := by
  have hL := h.disc₁
  have hR := h.disc₂
  refine OpenGluing.t2Space fun a ha b hb => ⟨_,
    ((isClosed_topChart_image hL (1 / 2)).isOpen_compl.preimage continuous_subtype_val).mem_nhds
      ?_, _,
    ((isClosed_topChart_image hR (1 / 2)).isOpen_compl.preimage continuous_subtype_val).mem_nhds
      ?_, ?_⟩
  · rintro ⟨p, hp, e⟩
    exact ha ((mem_transition_target h).2 ⟨p, ⟨fun h0 => a.2
      (mem_singleton_iff.2 (by rw [← e, toSpace_eq_zero.1 h0])),
      lt_of_le_of_lt (mem_ofPred_eq ▸ hp) (by norm_num)⟩, e⟩)
  · rintro ⟨p, hp, e⟩
    exact hb ((mem_transition_source h).2 ⟨p, ⟨fun h0 => b.2
      (mem_singleton_iff.2 (by rw [← e, toSpace_eq_zero.1 h0])),
      lt_of_le_of_lt (mem_ofPred_eq ▸ hp) (by norm_num)⟩, e⟩)
  · intro x hx hxs hu
    obtain ⟨p, hp, e⟩ := (mem_transition_source h).1 hxs
    have h1 : ¬gauge (toSpace p) ≤ 1 / 2 := fun hle => hx ⟨p, hle, e⟩
    refine hu ⟨flipHalf p, ?_, (val_transition h hp e).symm⟩
    show gauge (toSpace (flipHalf p)) ≤ 1 / 2
    rw [toSpace_flipHalf hp, gauge_flip hp]
    linarith

/-- The points of a punctured cylinder outside the open half ball of radius one half. -/
def kept (i : Plane → X.carrier) : Set (side i) :=
  Subtype.val ⁻¹' (topChart i '' {p | gauge (toSpace p) < 1 / 2})ᶜ

theorem isCompact_kept (hi : IsOrientedDisc o i) : IsCompact (kept i) := by
  refine IsInducing.subtypeVal.isCompact_preimage'
    (isClosed_compl_iff.2 ((isOpenEmbedding_topChart hi).isOpenMap _
      (isOpen_lt (continuous_gauge.comp continuous_toSpace) continuous_const))).isCompact ?_
  intro x hx
  refine ⟨⟨x, fun e => hx ⟨0, ?_, (mem_singleton_iff.1 e).symm⟩⟩, rfl⟩
  show gauge (toSpace 0) < 1 / 2
  rw [toSpace_eq_zero.2 rfl, gauge_zero]
  norm_num

/-- Every point comes from the kept part of one of the two cylinders. -/
theorem eq_left_or_right (x : Space h) :
    (∃ a ∈ kept iL, OpenGluing.left (transition h) a = x) ∨
      ∃ b ∈ kept iR, OpenGluing.right (transition h) b = x := by
  have hmem : ∀ {Y : ClosedOrientedManifold 2} {j : Plane → Y.carrier} {c : side j} {p : Half},
      topChart j p = c.1 → gauge (toSpace p) < 1 → p ∈ puncturedHalfBall :=
    fun {_ _ c _} e hp => ⟨fun h0 => c.2 (mem_singleton_iff.2
      (by rw [← e, toSpace_eq_zero.1 h0])), hp⟩
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases ha : a ∈ kept iL
    · exact .inl ⟨a, ha, rfl⟩
    obtain ⟨p, hp, e⟩ := not_not.1 ha
    have hp₁ : p ∈ puncturedHalfBall := hmem e (hp.out.trans (by norm_num))
    refine .inr ⟨⟨_, topChart_mem_side h.disc₂ (flipHalf_ne_zero hp₁)⟩, ?_,
      ((left_eq_right_iff h).2 ⟨_, flipHalf_mem hp₁, rfl, by rw [flipHalf_flipHalf hp₁, e]⟩).symm⟩
    rintro ⟨q, hq, e'⟩
    rw [(isOpenEmbedding_topChart h.disc₂).injective
        (show topChart iR q = topChart iR (flipHalf p) from e'),
      mem_ofPred_eq, toSpace_flipHalf hp₁, gauge_flip hp₁] at hq
    linarith [hp.out]
  · refine .inr ⟨b, ?_, rfl⟩
    rintro ⟨p, hp, e⟩
    exact hb ((mem_transition_source h).2 ⟨p, hmem e (hp.out.trans (by norm_num)), e⟩)

theorem compactSpace : CompactSpace (Space h) :=
  OpenGluing.compactSpace (isCompact_kept h.disc₁) (isCompact_kept h.disc₂) fun x =>
    (eq_left_or_right h x).imp (fun ⟨a, ha, e⟩ => ⟨a, ha, e⟩) fun ⟨b, hb, e⟩ => ⟨b, hb, e⟩

/-- The orientation of the glued space. -/
def orientation : ManifoldOrientation (collarModel 2) (Space h) :=
  OpenGluing.orientation (oA := X.cylinderOrientation.restrict (side iL))
    (oB := X'.cylinderOrientation.restrict (side iR))
    fun _ hb => preservesOrientationAt_transition h hb

/-- The collar of the bottom. -/
def bottom (p : (X.disjointUnion X').Collar) : Space h :=
  Sum.elim (OpenGluing.left (transition h)) (OpenGluing.right (transition h))
    (sumProdMap (bottomSide iL) (bottomSide iR) p)

theorem bottom_injective : Injective (bottom h) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ e
  have key : ∀ p q, OpenGluing.left (transition h) (bottomSide iL p) ≠
      OpenGluing.right (transition h) (bottomSide iR q) := fun p q e => by
    obtain ⟨r, -, hr, -⟩ := (left_eq_right_iff h).1 e
    exact cylinderCollarBot_ne_topChart iR q r hr.symm
  rcases x with a | a <;> rcases x' with b | b <;>
    simp only [bottom, sumProdMap_inl, sumProdMap_inr, Sum.elim_inl, Sum.elim_inr] at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (bottomSide_injective iL (OpenGluing.left_injective e))
    rfl
  · exact absurd e (key _ _)
  · exact absurd e.symm (key _ _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (bottomSide_injective iR (OpenGluing.right_injective e))
    rfl

theorem isLocalDiffeomorph_bottom :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (bottom h) := by
  show IsLocalDiffeomorph _ _ _ (Sum.elim _ _ ∘ sumProdMap (bottomSide iL) (bottomSide iR))
  rw [OpenGluing.sumElim_left_right]
  exact OpenGluing.isLocalDiffeomorph_proj.comp (isLocalDiffeomorph_sumProdMap
    (isLocalDiffeomorph_bottomSide iL) (isLocalDiffeomorph_bottomSide iR))

theorem isOrientationPreserving_bottom :
    IsOrientationPreserving (X.disjointUnion X').collarOrientation (orientation h) (bottom h) :=
  have hd : ∀ {Y : ClosedOrientedManifold 2} (j : Plane → Y.carrier),
      IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (bottomSide j) :=
    isLocalDiffeomorph_bottomSide
  have hl := (OpenGluing.isLocalDiffeomorph_left (Φ := transition h)).mdifferentiable
    (n := ∞) (by simp)
  have hr := (OpenGluing.isLocalDiffeomorph_right (Φ := transition h)).mdifferentiable
    (n := ∞) (by simp)
  (IsOrientationPreserving.sumElim (OpenGluing.isOrientationPreserving_left _)
    (OpenGluing.isOrientationPreserving_right _) hl hr).comp
    (isOrientationPreserving_sumProdMap (isOrientationPreserving_bottomSide iL)
      (isOrientationPreserving_bottomSide iR) (hd iL) (hd iR))
    (mdifferentiable_sumElim hl hr)
    ((isLocalDiffeomorph_sumProdMap (hd iL) (hd iR)).mdifferentiable (by simp))

/-- Squeezed collars over identified points of the connected sum agree. -/
theorem left_topSide_eq {a : puncturedAt (𝓡 2) (iL 0)} {b : puncturedAt (𝓡 2) (iR 0)}
    (hab : ψ₁ a = ψ₂ b) (z : EuclideanHalfSpace 1) :
    OpenGluing.left (transition h) (topSide iL (a, z)) =
      OpenGluing.right (transition h) (topSide iR (b, z)) := by
  obtain ⟨u, hu, t, ht, ea, eb⟩ := (h.eq_iff a b).1 hab
  set v : Plane := (1 - t) • u with hvdef
  have hv : ‖v‖ = 1 - t := by rw [hvdef, norm_smul_of_mem_sphere hu (by linarith [ht.2])]
  have hv0 : v ≠ 0 := fun e => by rw [e, norm_zero] at hv; linarith [ht.2]
  have hw : ((1 - ‖v‖) / ‖v‖) • v = t • u := by
    rw [hv, hvdef, smul_smul, sub_sub_cancel, div_mul_cancel₀ _ (by linarith [ht.2] : 1 - t ≠ 0)]
  set p : Half :=
    (v, halfLineMk (weight ‖v‖ * halfLineCoord (shrinkCoord (1 / 4) z))) with hpdef
  have hp : p ∈ puncturedHalfBall := by
    refine ⟨fun e => hv0 (congrArg Prod.fst e), ?_⟩
    rw [hpdef, gauge_squeezed, hv]
    linarith [ht.1]
  refine (left_eq_right_iff h).2 ⟨p, hp, ?_, ?_⟩
  · exact ((congrArg (fun x => squeezedCollar iR (x, z)) eb).trans
      (squeezedCollar_apply_disc h.disc₂ v z)).symm
  · rw [hpdef, flipHalf_squeezed hv0 (by linarith [ht.1]) z, hw]
    exact ((congrArg (fun x => squeezedCollar iL (x, z)) ea).trans
      (squeezedCollar_apply_disc h.disc₁ (t • u) z)).symm

/-- Squeezed collars meet only over identified points. -/
theorem eq_of_left_topSide_eq {a : puncturedAt (𝓡 2) (iL 0)} {b : puncturedAt (𝓡 2) (iR 0)}
    {z z' : EuclideanHalfSpace 1}
    (he : OpenGluing.left (transition h) (topSide iL (a, z)) =
      OpenGluing.right (transition h) (topSide iR (b, z'))) : ψ₁ a = ψ₂ b ∧ z = z' := by
  obtain ⟨p, hp, e, e'⟩ := (left_eq_right_iff h).1 he
  have hb : (b : X'.carrier) = iR p.1 := (congrArg Prod.fst e).symm
  have hv0 : p.1 ≠ 0 := fun h0 => b.2 (mem_singleton_iff.2 (by rw [hb, h0]))
  have ep : p = (p.1, halfLineMk (weight ‖p.1‖ * halfLineCoord (shrinkCoord (1 / 4) z'))) := by
    refine (isOpenEmbedding_topChart h.disc₂).injective (e.trans ?_)
    rw [← squeezedCollar_apply_disc h.disc₂, ← hb]
    rfl
  have hv1 : ‖p.1‖ < 1 := by
    have := hp.2
    rw [ep] at this
    rwa [gauge_squeezed] at this
  rw [ep, flipHalf_squeezed hv0 hv1, ← squeezedCollar_apply_disc h.disc₁] at e'
  set w : Plane := ((1 - ‖p.1‖) / ‖p.1‖) • p.1
  have hr := norm_pos_iff.2 hv0
  have hw0 : w ≠ 0 := smul_ne_zero (div_pos (sub_pos.2 hv1) hr).ne' hv0
  obtain ⟨ea, ez⟩ := Prod.mk.inj (injOn_squeezedCollar h.disc₁ (x₁ := (iL w, z'))
    (x₂ := ((a : X.carrier), z)) (fun e => hw0 (h.disc₁.isOpenEmbedding.injective e)) a.2 e')
  refine ⟨(h.eq_iff a b).2 ⟨‖p.1‖⁻¹ • p.1, ?_, 1 - ‖p.1‖, ⟨by linarith, by linarith⟩, ?_, ?_⟩,
    ez.symm⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · rw [← ea, smul_smul, ← div_eq_mul_inv]
  · rw [hb, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

open Classical in
/-- The collar of the top. -/
def top (p : F.Collar) : Space h :=
  if hp : p.1 ∈ range ψ₁ then OpenGluing.left (transition h) (topSide iL (hp.choose, p.2))
  else OpenGluing.right (transition h)
    (topSide iR (((h.exists_eq p.1).resolve_left hp).choose, p.2))

theorem top_apply₁ (a : puncturedAt (𝓡 2) (iL 0)) (z : EuclideanHalfSpace 1) :
    top h (ψ₁ a, z) = OpenGluing.left (transition h) (topSide iL (a, z)) := by
  rw [top, dif_pos (mem_range_self a), h.injective₁ (mem_range_self (f := ψ₁) a).choose_spec]

theorem top_apply₂ (b : puncturedAt (𝓡 2) (iR 0)) (z : EuclideanHalfSpace 1) :
    top h (ψ₂ b, z) = OpenGluing.right (transition h) (topSide iR (b, z)) := by
  by_cases hb : ψ₂ b ∈ range ψ₁
  · obtain ⟨a, ha⟩ := hb
    rw [← ha, top_apply₁, left_topSide_eq h ha]
  · rw [top, dif_neg hb,
      h.injective₂ ((h.exists_eq (ψ₂ b)).resolve_left hb).choose_spec]

theorem top_injective : Injective (top h) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ e
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_eq x <;> obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := h.exists_eq x' <;>
    simp only [top_apply₁, top_apply₂] at e
  · obtain ⟨rfl, rfl⟩ :=
      Prod.mk.inj (topSide_injective h.disc₁ (OpenGluing.left_injective e))
    rfl
  · obtain ⟨h₁, h₂⟩ := eq_of_left_topSide_eq h e
    rw [h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := eq_of_left_topSide_eq h e.symm
    rw [h₁, h₂]
  · obtain ⟨rfl, rfl⟩ :=
      Prod.mk.inj (topSide_injective h.disc₂ (OpenGluing.right_injective e))
    rfl

theorem isLocalDiffeomorph_top :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (top h) := by
  rintro ⟨x, z⟩
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_eq x
  · refine IsLocalDiffeomorphAt.of_comp_right (f := Prod.map ψ₁ id) (x := (a, z))
      ((h.isLocalDiffeomorph₁ a).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph z))
      (((isLocalDiffeomorph_topSide h.disc₁ (a, z)).comp _ _
        (OpenGluing.isLocalDiffeomorph_left _)).congr_of_eventuallyEq
          (.of_forall fun p => top_apply₁ h p.1 p.2))
  · refine IsLocalDiffeomorphAt.of_comp_right (f := Prod.map ψ₂ id) (x := (a, z))
      ((h.isLocalDiffeomorph₂ a).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph z))
      (((isLocalDiffeomorph_topSide h.disc₂ (a, z)).comp _ _
        (OpenGluing.isLocalDiffeomorph_right _)).congr_of_eventuallyEq
          (.of_forall fun p => top_apply₂ h p.1 p.2))

theorem isOrientationReversing_top :
    IsOrientationReversing F.collarOrientation (orientation h) (top h) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rintro ⟨x, z⟩
  have hd := (isLocalDiffeomorph_top h).mdifferentiable hn (x, z)
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_eq x
  · have hm := (h.isLocalDiffeomorph₁ a).mdifferentiableAt hn
    refine PreservesOrientationAt.of_comp_right (f := Prod.map ψ₁ id) (x := (a, z))
      (PreservesOrientationAt.prodMap (h.orientation₁ a) (preservesOrientationAt_id z) hm
        mdifferentiableAt_id) ?_ hd
      (hm.prodMap mdifferentiableAt_id)
    exact ((preservesOrientationAt_neg_neg_iff.2
      (OpenGluing.isOrientationPreserving_left _ _)).comp
      (preservesOrientationAt_topSide h.disc₁ (a, z))
      (OpenGluing.isLocalDiffeomorph_left.mdifferentiable hn _)
      ((isLocalDiffeomorph_topSide h.disc₁).mdifferentiable hn _)).congr
        (.of_forall fun p => top_apply₁ h p.1 p.2)
  · have hm := (h.isLocalDiffeomorph₂ a).mdifferentiableAt hn
    refine PreservesOrientationAt.of_comp_right (f := Prod.map ψ₂ id) (x := (a, z))
      (PreservesOrientationAt.prodMap (h.orientation₂ a) (preservesOrientationAt_id z) hm
        mdifferentiableAt_id) ?_ hd
      (hm.prodMap mdifferentiableAt_id)
    exact ((preservesOrientationAt_neg_neg_iff.2
      (OpenGluing.isOrientationPreserving_right _ _)).comp
      (preservesOrientationAt_topSide h.disc₂ (a, z))
      (OpenGluing.isLocalDiffeomorph_right.mdifferentiable hn _)
      ((isLocalDiffeomorph_topSide h.disc₂).mdifferentiable hn _)).congr
        (.of_forall fun p => top_apply₂ h p.1 p.2)

theorem disjoint_bottom_top : Disjoint (range (bottom h)) (range (top h)) := by
  rw [disjoint_left]
  rintro _ ⟨⟨x, z⟩, rfl⟩ ⟨⟨y, z'⟩, e⟩
  obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := h.exists_eq y <;> rcases x with a | a <;>
    simp only [top_apply₁, top_apply₂, bottom, sumProdMap_inl, sumProdMap_inr, Sum.elim_inl,
      Sum.elim_inr] at e
  · have := congrArg (fun c : side iL => c.1) (OpenGluing.left_injective e)
    simp only [topSide, squeezedCollar] at this
    exact disjoint_left.1 disjoint_range_cylinderCollar (mem_range_self (a, z))
      ⟨_, this⟩
  · obtain ⟨p, -, hp, -⟩ := (left_eq_right_iff h).1 e
    exact cylinderCollarBot_ne_topChart iR (a, z) p hp.symm
  · obtain ⟨p, -, -, hp⟩ := (left_eq_right_iff h).1 e.symm
    exact cylinderCollarBot_ne_topChart iL (a, z) _ hp.symm
  · have := congrArg (fun c : side iR => c.1) (OpenGluing.right_injective e)
    simp only [topSide, squeezedCollar] at this
    exact disjoint_left.1 disjoint_range_cylinderCollar (mem_range_self (a, z))
      ⟨_, this⟩

/-- The top of the left cylinder lies on the top. -/
theorem left_top_eq (a : puncturedAt (𝓡 2) (iL 0)) {c : side iL}
    (hc : c.1 = cylinderCollarTop X.carrier ((a : X.carrier), 0)) :
    OpenGluing.left (transition h) c = top h (ψ₁ a, 0) := by
  rw [top_apply₁]
  exact congrArg _ (Subtype.ext (hc.trans (squeezedCollar_zero iL _).symm))

/-- The top of the right cylinder lies on the top. -/
theorem right_top_eq (b : puncturedAt (𝓡 2) (iR 0)) {c : side iR}
    (hc : c.1 = cylinderCollarTop X'.carrier ((b : X'.carrier), 0)) :
    OpenGluing.right (transition h) c = top h (ψ₂ b, 0) := by
  rw [top_apply₂]
  exact congrArg _ (Subtype.ext (hc.trans (squeezedCollar_zero iR _).symm))

theorem isBoundaryPoint_collar {Y : ClosedOrientedManifold 2} {q : Y.Collar} :
    (collarModel 2).IsBoundaryPoint q ↔ q.2 = 0 := by
  have h := Set.ext_iff.1 (boundary_prod_halfLine (I := 𝓡 2) (M := Y.carrier)) q
  exact h.trans halfLineCoord_eq_zero

theorem boundary_eq :
    (collarModel 2).boundary (Space h) =
      (bottom h '' {p | p.2 = 0}) ∪ (top h '' {p | p.2 = 0}) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  ext x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
    · have h₁ := ((OpenGluing.isLocalDiffeomorph_left (Φ := transition h) a).isBoundaryPoint_iff
        hn).2 hx
      have h₂ : a.1 ∈ (collarModel 2).boundary (Cyl X) :=
        (((side iL).isLocalDiffeomorph_val (n := ∞) a).isBoundaryPoint_iff hn).1 h₁
      rw [boundary_cylinder] at h₂
      rcases h₂ with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact .inl ⟨(Sum.inl y, 0), rfl,
          congrArg (OpenGluing.left (transition h)) (Subtype.ext hy : bottomSide iL (y, 0) = a)⟩
      · have hne : y ∈ puncturedAt (𝓡 2) (iL 0) := fun e => a.2 (mem_singleton_iff.2 (by
          rw [← hy, mem_singleton_iff.1 e]; rfl))
        exact .inr ⟨(ψ₁ ⟨y, hne⟩, 0), rfl, (left_top_eq h ⟨y, hne⟩ hy.symm).symm⟩
    · have h₁ := ((OpenGluing.isLocalDiffeomorph_right (Φ := transition h) b).isBoundaryPoint_iff
        hn).2 hx
      have h₂ : b.1 ∈ (collarModel 2).boundary (Cyl X') :=
        (((side iR).isLocalDiffeomorph_val (n := ∞) b).isBoundaryPoint_iff hn).1 h₁
      rw [boundary_cylinder] at h₂
      rcases h₂ with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact .inl ⟨(Sum.inr y, 0), rfl,
          congrArg (OpenGluing.right (transition h)) (Subtype.ext hy : bottomSide iR (y, 0) = b)⟩
      · have hne : y ∈ puncturedAt (𝓡 2) (iR 0) := fun e => b.2 (mem_singleton_iff.2 (by
          rw [← hy, mem_singleton_iff.1 e]; rfl))
        exact .inr ⟨(ψ₂ ⟨y, hne⟩, 0), rfl, (right_top_eq h ⟨y, hne⟩ hy.symm).symm⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ((isLocalDiffeomorph_bottom h p).isBoundaryPoint_iff hn).1
        (isBoundaryPoint_collar.2 hp)
    · exact ((isLocalDiffeomorph_top h p).isBoundaryPoint_iff hn).1
        (isBoundaryPoint_collar.2 hp)

/-- **The join**: the bordism from two surfaces to their connected sum made of the two
cylinders, joined at their tops. -/
def join : Bordism (X.disjointUnion X') F :=
  have := t2Space h
  have := compactSpace h
  { carrier := Space h
    orientation := orientation h
    inCollar := bottom h
    outCollar := top h
    isOpenEmbedding_inCollar :=
      (isLocalDiffeomorph_bottom h).isOpenEmbedding (bottom_injective h)
    isOpenEmbedding_outCollar := (isLocalDiffeomorph_top h).isOpenEmbedding (top_injective h)
    isLocalDiffeomorph_inCollar := isLocalDiffeomorph_bottom h
    isLocalDiffeomorph_outCollar := isLocalDiffeomorph_top h
    isOrientationPreserving_inCollar := isOrientationPreserving_bottom h
    isOrientationReversing_outCollar := isOrientationReversing_top h
    disjoint_collars := disjoint_bottom_top h
    boundary_eq := boundary_eq h }

end Canon.BoundaryJoin

end
