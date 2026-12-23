/-
Composition of spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Basic
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Seam
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Rigid.CompositeCover
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Rigid.SeamOpens

/-!
# Composition of spin linked bordisms

The spin structures of two spin linked bordisms with one middle surface glue on the complement of
the two links in the composite, and in one way only up to a change of marks that fixes the frames
of the ends.

## Main definitions

* `Canon.SpinLinkedBordism.IsSpinComp M N q`: `q` restricts to the two structures.
* `Canon.SpinLinkedBordism.comp`: the composite.

## Main results

* `Canon.SpinLinkedBordism.exists_isSpinComp`, `IsSpinComp.isPullback_id`: existence and
  uniqueness.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon

/-- A seam cover of an open subset, with the parts of the pieces named. -/
theorem exists_restrict_seamCover {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X M₁ M₂ : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
    {F G N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J 1 N] [CompactSpace N] {o : _root_.Manifold.Orientation I X}
    {o₁ : _root_.Manifold.Orientation I M₁} {o₂ : _root_.Manifold.Orientation I M₂}
    {oT : _root_.Manifold.Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)} {e₁ : M₁ → X} {e₂ : M₂ → X}
    {β : ℝ × N → X} (h : _root_.Manifold.IsSeamCover o o₁ o₂ oT e₁ e₂ β) (U : Opens X)
    (hU : ∀ y, β (0, y) ∈ U) (U₁ : Opens M₁) (U₂ : Opens M₂) (h₁ : ∀ x, x ∈ U₁ ↔ e₁ x ∈ U)
    (h₂ : ∀ x, x ∈ U₂ ↔ e₂ x ∈ U) :
    ∃ (oT' : _root_.Manifold.Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)) (β' : ℝ × N → U),
      _root_.Manifold.IsSeamCover (o.restrictOpens U) (o₁.restrictOpens U₁) (o₂.restrictOpens U₂)
        oT' (_root_.Manifold.opensMap e₁ fun x hx => (h₁ x).1 hx)
        (_root_.Manifold.opensMap e₂ fun x hx => (h₂ x).1 hx) β' ∧
      ∀ y, (β' (0, y) : X) = β (0, y) := by
  obtain rfl : U₁ = ⟨e₁ ⁻¹' U, U.isOpen.preimage h.contMDiff₁.continuous⟩ :=
    Opens.ext (Set.ext h₁)
  obtain rfl : U₂ = ⟨e₂ ⁻¹' U, U.isOpen.preimage h.contMDiff₂.continuous⟩ :=
    Opens.ext (Set.ext h₂)
  exact h.exists_restrict U hU

namespace LinkedBordism

section Free

variable {X Y Z : ExtendedSurface} (M : LinkedBordism X Y) (N : LinkedBordism Y Z)

/-- The points of the link of a composite are those of the two links. -/
theorem image_comp : (M.comp N).link.image =
    (M.bordism.gluing N.bordism).inl '' M.link.image ∪
      (M.bordism.gluing N.bordism).inr '' N.link.image :=
  (FramedLink.image_union (M.linkLeft N) (M.linkRight N) (M.disjoint_linkLeft_linkRight N)).trans
    (congrArg₂ _ (by unfold linkLeft mapLink; exact FramedLink.image_mapAt _ _ _)
      (by unfold linkRight mapLink; exact FramedLink.image_mapAt _ _ _))

/-- The first inclusion meets the link of the composite in the first link. -/
theorem inl_mem_linkFree_iff (x : M.bordism.carrier) :
    (M.bordism.gluing N.bordism).inl x ∈ (M.comp N).linkFree ↔ x ∈ M.linkFree := by
  refine not_congr ((Set.ext_iff.1 (M.image_comp N) _).trans ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩)
  rintro (⟨a, ha, h⟩ | ⟨b, hb, h⟩)
  · rwa [(M.bordism.gluing N.bordism).inl_injective h] at ha
  · exact absurd h ((M.bordism.gluing N.bordism).inr_ne_inl
      (notMem_zeroSections N.bordism (N.link_subset_interior hb)).1)

/-- The second inclusion meets the link of the composite in the second link. -/
theorem inr_mem_linkFree_iff (x : N.bordism.carrier) :
    (M.bordism.gluing N.bordism).inr x ∈ (M.comp N).linkFree ↔ x ∈ N.linkFree := by
  refine not_congr ((Set.ext_iff.1 (M.image_comp N) _).trans ⟨?_, fun h => Or.inr ⟨x, h, rfl⟩⟩)
  rintro (⟨a, ha, h⟩ | ⟨b, hb, h⟩)
  · exact absurd h ((M.bordism.gluing N.bordism).inl_ne_inr
      (notMem_zeroSections M.bordism (M.link_subset_interior ha)).2)
  · rwa [(M.bordism.gluing N.bordism).inr_injective h] at hb

/-- The first inclusion on the complements of the links. -/
def inlFree : M.linkFree → (M.comp N).linkFree :=
  _root_.Manifold.opensMap (M.bordism.gluing N.bordism).inl fun x hx =>
    (M.inl_mem_linkFree_iff N x).2 hx

/-- The second inclusion on the complements of the links. -/
def inrFree : N.linkFree → (M.comp N).linkFree :=
  _root_.Manifold.opensMap (M.bordism.gluing N.bordism).inr fun x hx =>
    (M.inr_mem_linkFree_iff N x).2 hx

theorem preserves_inlFree :
    M.freeOrientation.Preserves (M.comp N).freeOrientation (M.inlFree N) :=
  _root_.Manifold.Orientation.Preserves.opensMap (M.bordism.contMDiff_one_gluing_inl N.bordism)
    (fun x hx => (M.inl_mem_linkFree_iff N x).2 hx)
    fun x _ => M.bordism.preserves_gluing_inl N.bordism x

theorem preserves_inrFree :
    N.freeOrientation.Preserves (M.comp N).freeOrientation (M.inrFree N) :=
  _root_.Manifold.Orientation.Preserves.opensMap (M.bordism.contMDiff_one_gluing_inr N.bordism)
    (fun x hx => (M.inr_mem_linkFree_iff N x).2 hx)
    fun x _ => M.bordism.preserves_gluing_inr N.bordism x

theorem contMDiff_inlFree : ContMDiff (collarModel 2) (collarModel 2) 1 (M.inlFree N) :=
  _root_.Manifold.contMDiff_opensMap (M.bordism.contMDiff_one_gluing_inl N.bordism) _

theorem contMDiff_inrFree : ContMDiff (collarModel 2) (collarModel 2) 1 (M.inrFree N) :=
  _root_.Manifold.contMDiff_opensMap (M.bordism.contMDiff_one_gluing_inr N.bordism) _

/-- The frames carried by the first inclusion of complements. -/
abbrev pushInl : C(_root_.Manifold.OrientedFrameBundle M.freeOrientation,
    _root_.Manifold.OrientedFrameBundle (M.comp N).freeOrientation) :=
  push (M.preserves_inlFree N) (M.contMDiff_inlFree N)

/-- The frames carried by the second inclusion of complements. -/
abbrev pushInr : C(_root_.Manifold.OrientedFrameBundle N.freeOrientation,
    _root_.Manifold.OrientedFrameBundle (M.comp N).freeOrientation) :=
  push (M.preserves_inrFree N) (M.contMDiff_inrFree N)

/-- The complement of the two links is covered by those of the pieces, meeting in the seam. -/
theorem exists_freeSeamCover :
    ∃ (oT : _root_.Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Y.surface.carrier))
      (β : ℝ × Y.surface.carrier → (M.comp N).linkFree),
      _root_.Manifold.IsSeamCover (M.comp N).freeOrientation M.freeOrientation N.freeOrientation
        oT (M.inlFree N) (M.inrFree N) β ∧
      ∀ y, (β (0, y) : (M.comp N).bordism.carrier) =
        (M.bordism.gluing N.bordism).inl (M.bordism.outCollar (y, 0)) := by
  obtain ⟨oT, h⟩ := M.bordism.exists_isSeamCover N.bordism
  have hs : ∀ y, (M.bordism.gluing N.bordism).seam (y, 0) =
      (M.bordism.gluing N.bordism).inl (M.bordism.outCollar (y, 0)) := fun y => by
    rw [(M.bordism.gluing N.bordism).seam_of_nonpos le_rfl, neg_zero,
      Canon.Manifold.halfLineMk_of_nonpos le_rfl]
    rfl
  have hmem : ∀ y, (M.bordism.gluing N.bordism).seam (y, 0) ∈ (M.comp N).linkFree := fun y => by
    rw [hs]
    exact (M.inl_mem_linkFree_iff N _).2 fun hx =>
      (notMem_zeroSections M.bordism (M.link_subset_interior hx)).2 ⟨y, rfl⟩
  obtain ⟨oT', β', h', h0⟩ := exists_restrict_seamCover h (M.comp N).linkFree hmem M.linkFree
    N.linkFree (fun x => (M.inl_mem_linkFree_iff N x).symm)
    fun x => (M.inr_mem_linkFree_iff N x).symm
  exact ⟨oT', β', h', fun y => (h0 y).trans (hs y)⟩

end Free

variable {S T U : BordismB.ExtendedSurface}
  (M : LinkedBordism S.toOther T.toOther) (N : LinkedBordism T.toOther U.toOther)

theorem pushInl_inFreeFrame (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    M.pushInl N (M.inFreeFrame p) = (M.comp N).inFreeFrame p :=
  SpinLinkedBordism.push_inFreeFrame (M.bordism.preserves_gluing_inl N.bordism)
    (M.bordism.contMDiff_one_gluing_inl N.bordism)
    (fun x hx => (M.inl_mem_linkFree_iff N x).2 hx) (fun _ => .rfl) p

theorem pushInr_outFreeFrame (p : _root_.Manifold.OrientedFrameBundle U.surface.orientation) :
    M.pushInr N (N.outFreeFrame p) = (M.comp N).outFreeFrame p :=
  SpinLinkedBordism.push_outFreeFrame (M.bordism.preserves_gluing_inr N.bordism)
    (M.bordism.contMDiff_one_gluing_inr N.bordism)
    (fun x hx => (M.inr_mem_linkFree_iff N x).2 hx) (fun _ => .rfl) p

/-- The two end frames of the middle surface have one image. -/
theorem pushInl_outFreeFrame (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    M.pushInl N (M.outFreeFrame p) = M.pushInr N (N.inFreeFrame p) := by
  refine (isEmbedding_push_val _ (M.comp N).linkFree).injective ?_
  refine (push_val_push_opensMap (M.bordism.contMDiff_one_gluing_inl N.bordism)
    (fun x hx => (M.inl_mem_linkFree_iff N x).2 hx) (M.bordism.preserves_gluing_inl N.bordism)
    _).trans (((congrArg (push (M.bordism.preserves_gluing_inl N.bordism)
      (M.bordism.contMDiff_one_gluing_inl N.bordism))
      (push_toPart M.bordism.outFrame _ p)).trans ?_).trans
      (push_val_push_opensMap (M.bordism.contMDiff_one_gluing_inr N.bordism)
        (fun x hx => (M.inr_mem_linkFree_iff N x).2 hx) (M.bordism.preserves_gluing_inr N.bordism)
        _).symm)
  exact (M.bordism.push_gluing_outFrame N.bordism p).trans
    (congrArg _ (push_toPart N.bordism.inFrame _ p).symm)

/-- The base point of a frame of the incoming end lies on it. -/
theorem proj_inFreeFrame (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    ((proj (o := M.freeOrientation) (M.inFreeFrame p) : M.linkFree) : M.bordism.carrier) =
      M.bordism.inCollar (p.1.1, 0) :=
  coe_proj_toPart M.bordism.inFrame _ p

/-- The base point of a frame of the outgoing end lies on it. -/
theorem proj_outFreeFrame (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    ((proj (o := M.freeOrientation) (M.outFreeFrame p) : M.linkFree) : M.bordism.carrier) =
      M.bordism.outCollar (p.1.1, 0) :=
  coe_proj_toPart M.bordism.outFrame _ p

end LinkedBordism

namespace SpinLinkedBordism

variable {S T U : BordismB.ExtendedSpinSurface}

/-- The structure `q` on the complement of the two links in the composite pulls back to the two
structures relative to the frames of their ends. -/
def IsSpinComp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    (q : _root_.Manifold.RigidSpinStructure
      (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation) : Prop :=
  M.spin.IsPullback (M.inlFree N.toLinkedBordism) q M.freeEndFrames ∧
    N.spin.IsPullback (M.inrFree N.toLinkedBordism) q N.freeEndFrames

/-- **The structures glue.** -/
theorem exists_isSpinComp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) :
    ∃ q, IsSpinComp M N q := by
  obtain ⟨oT, β, hS, hβ⟩ := M.exists_freeSeamCover N.toLinkedBordism
  obtain ⟨q, hq₁, hq₂⟩ := hS.exists_glue M.spin N.spin M.outFreeFrame N.inFreeFrame
    (M.toLinkedBordism.pushInl_outFreeFrame N.toLinkedBordism)
    (fun p => Subtype.ext ((congrArg (M.bordism.gluing N.bordism).inl
      (M.proj_outFreeFrame p)).trans (hβ p.1.1).symm))
    (fun y => exists_proj_eq T.toExtendedSurface.surface.orientation
      (by rw [finrank_euclideanSpace_fin]; norm_num) y)
    (M.restricts_out.trans N.restricts_in.symm) N.freeEndFrames (by
      rintro p (⟨p₀, rfl⟩ | ⟨p₀, rfl⟩) hmem
      · exact ⟨p₀, rfl⟩
      · exfalso
        obtain ⟨a, ha⟩ := hmem
        have h : (M.bordism.gluing N.bordism).inl a.1 =
            (M.bordism.gluing N.bordism).inr (N.bordism.outCollar (p₀.1.1, 0)) :=
          (congrArg Subtype.val ha).trans
            (congrArg (M.bordism.gluing N.bordism).inr (N.proj_outFreeFrame p₀))
        obtain ⟨y, -, hy⟩ := (M.bordism.gluing N.bordism).inl_eq_inr_iff.1 h
        exact disjoint_left.1 N.bordism.disjoint_collars ⟨(y, 0), rfl⟩ ⟨_, hy⟩)
  exact ⟨q, hq₁ ▸ (_root_.Manifold.RigidSpinStructure.isPullback_comap _ _ q).mono (subset_univ _),
    hq₂⟩

/-- The frames of the ends of a composite are carried from frames of the ends of the pieces. -/
theorem mem_freeEndFrames_comp {M : SpinLinkedBordism S T} {N : SpinLinkedBordism T U}
    {p : _root_.Manifold.OrientedFrameBundle
      (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation}
    (hp : p ∈ (M.toLinkedBordism.comp N.toLinkedBordism).freeEndFrames) :
    (∃ a ∈ M.freeEndFrames, M.pushInl N.toLinkedBordism a = p) ∨
      ∃ b ∈ N.freeEndFrames, M.pushInr N.toLinkedBordism b = p := by
  rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨_, Or.inl ⟨q, rfl⟩,
      M.toLinkedBordism.pushInl_inFreeFrame N.toLinkedBordism q⟩
  · exact Or.inr ⟨_, Or.inr ⟨q, rfl⟩,
      M.toLinkedBordism.pushInr_outFreeFrame N.toLinkedBordism q⟩

/-- **The glued structure is unique** up to a change of marks fixing the frames of the ends. -/
theorem IsSpinComp.isPullback_id {M : SpinLinkedBordism S T} {N : SpinLinkedBordism T U}
    {q q' : _root_.Manifold.RigidSpinStructure
      (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation}
    (h : IsSpinComp M N q) (h' : IsSpinComp M N q') :
    q'.IsPullback id q (M.toLinkedBordism.comp N.toLinkedBordism).freeEndFrames := by
  obtain ⟨oT, β, hS, hβ⟩ := M.exists_freeSeamCover N.toLinkedBordism
  obtain ⟨k, hk₁, hk₂, rfl⟩ := hS.exists_gauge_of_glue
    (fun y => by
      obtain ⟨p, rfl⟩ := exists_proj_eq T.toExtendedSurface.surface.orientation
        (by rw [finrank_euclideanSpace_fin]; norm_num) y
      exact ⟨_, Or.inr ⟨p, rfl⟩, _, Or.inl ⟨p, rfl⟩,
        Subtype.ext ((congrArg (M.bordism.gluing N.bordism).inl
          (M.proj_outFreeFrame p)).trans (hβ p.1.1).symm),
        M.toLinkedBordism.pushInl_outFreeFrame N.toLinkedBordism p⟩)
    h.1 h.2 h'.1 h'.2
  refine _root_.Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨k, fun p hp => ?_, rfl⟩
  rcases mem_freeEndFrames_comp hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact hk₁ a ha
  · exact hk₂ b hb

/-- The composite: the composite of the linked bordisms with a glued spin structure. -/
def comp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) : SpinLinkedBordism S U where
  toLinkedBordism := M.toLinkedBordism.comp N.toLinkedBordism
  spin := (exists_isSpinComp M N).choose
  restricts_in := by
    refine Eq.trans ?_ M.restricts_in
    rw [← (exists_isSpinComp M N).choose_spec.1.comap_transport_eq (M.preserves_inlFree _)
      (M.contMDiff_inlFree _) M.inFreeFrame fun p => Or.inl ⟨p, rfl⟩]
    exact congrArg _ (ContinuousMap.ext fun p =>
      (M.toLinkedBordism.pushInl_inFreeFrame N.toLinkedBordism p).symm)
  restricts_out := by
    refine Eq.trans ?_ N.restricts_out
    rw [← (exists_isSpinComp M N).choose_spec.2.comap_transport_eq (M.preserves_inrFree _)
      (M.contMDiff_inrFree _) N.outFreeFrame fun p => Or.inr ⟨p, rfl⟩]
    exact congrArg _ (ContinuousMap.ext fun p =>
      (M.toLinkedBordism.pushInr_outFreeFrame N.toLinkedBordism p).symm)
  twisted := by
    intro x hx
    rw [LinkedBordism.image_comp] at hx
    obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := hx
    · exact _root_.Manifold.RigidSpinStructure.IsTwistedAt.map
        (M.bordism.preserves_gluing_inl N.bordism) (M.bordism.contMDiff_one_gluing_inl N.bordism)
        (fun x hx => (M.inl_mem_linkFree_iff N.toLinkedBordism x).2 hx)
        (exists_isSpinComp M N).choose_spec.1 (M.twisted a ha)
    · exact _root_.Manifold.RigidSpinStructure.IsTwistedAt.map
        (M.bordism.preserves_gluing_inr N.bordism) (M.bordism.contMDiff_one_gluing_inr N.bordism)
        (fun x hx => (M.inr_mem_linkFree_iff N.toLinkedBordism x).2 hx)
        (exists_isSpinComp M N).choose_spec.2 (N.twisted b hb)

/-- The structure of a composite is glued from the two. -/
theorem isSpinComp_comp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) :
    IsSpinComp M N (M.comp N).spin :=
  (exists_isSpinComp M N).choose_spec

end SpinLinkedBordism

end Canon

end
