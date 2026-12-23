/-
The spin variants of a linked bordism glued to a spin linked bordism.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Comp
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Pullback
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.LinkFree
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.TwistedComap

/-!
# Spin variants and classes on a gluing

Let `x` be a linked bordism from the empty surface to a spin surface `S`.  Its spin variants are
the structures off its link that restrict to that of `S` and are twisted on the link, up to marks
fixed on the frames of the end.  Let `y` be a spin linked bordism from `S` to the empty surface.
A class on the composite is a structure off both links, twisted on them, that restricts to that
of `y` up to isomorphism, up to isomorphism.  Every class with a sign for each component of `y`
gives a variant glued to it; every variant is given in this way, and two sign functions give one
variant for a class exactly when their quotient extends over the components of `x`.

## Main definitions

* `Canon.LinkedBordism.SpinVariant`, `Canon.LinkedBordism.GluedClass`, `Canon.LinkedBordism.glue`.
* `Canon.LinkedBordism.variantOfSigns`: the variant of a class and signs.
* `Canon.LinkedBordism.seamSigns`: the signs that extend over `x`.

## Main results

* `Canon.LinkedBordism.surjective_variantOfSigns`, `glue_variantOfSigns`.
* `Canon.LinkedBordism.card_fiber_variantOfSigns_eq_seamSigns`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.LinkedBordism

open _root_.Manifold.RigidSpinStructure (isPullback_id_iff)

variable {S : BordismB.ExtendedSpinSurface}
  (x : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    S.toExtendedSurface.toOther)

/-- The structure `q` restricts to that of `S` and is twisted on the link. -/
def IsSpinVariant (q : _root_.Manifold.RigidSpinStructure x.freeOrientation) : Prop :=
  q.transport.comap x.outFreeFrame = S.spin.transport ∧ ∀ a ∈ x.link.image, q.IsTwistedAt a

/-- The spin linked bordism of a variant. -/
def withSpin {q : _root_.Manifold.RigidSpinStructure x.freeOrientation} (h : x.IsSpinVariant q) :
    SpinLinkedBordism BordismB.ExtendedSpinSurface.empty S where
  toLinkedBordism := x
  spin := q
  restricts_in := PathTransport.ext' fun {a _} _ =>
    (BordismB.ExtendedSurface.isEmpty_surface_empty).false a.1.1 |>.elim
  restricts_out := h.1
  twisted := h.2

/-- Variants are one when marks fixed on the frames of the end relate them. -/
instance spinVariantSetoid : Setoid {q // x.IsSpinVariant q} where
  r q q' := q.1.IsPullback id q'.1 x.freeEndFrames
  iseqv := ⟨fun q => _root_.Manifold.RigidSpinStructure.isPullback_id q.1 _,
    _root_.Manifold.RigidSpinStructure.isPullback_id_symm,
    _root_.Manifold.RigidSpinStructure.isPullback_id_trans⟩

/-- The spin variants of a linked bordism. -/
def SpinVariant : Type := Quotient x.spinVariantSetoid

variable (y : SpinLinkedBordism S BordismB.ExtendedSpinSurface.empty)

/-- The structure `Q` on the composite is twisted on the links and restricts to that of `y` up to
isomorphism. -/
def IsGluedStructure
    (Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation) : Prop :=
  (∀ z ∈ (x.comp y.toLinkedBordism).link.image, Q.IsTwistedAt z) ∧
    y.spin.IsPullback (x.inrFree y.toLinkedBordism) Q ∅

/-- Structures on the composite are one when they are isomorphic. -/
instance gluedSetoid : Setoid {Q // x.IsGluedStructure y Q} where
  r Q Q' := Q.1.IsPullback id Q'.1 ∅
  iseqv := ⟨fun Q => _root_.Manifold.RigidSpinStructure.isPullback_id Q.1 _,
    _root_.Manifold.RigidSpinStructure.isPullback_id_symm,
    _root_.Manifold.RigidSpinStructure.isPullback_id_trans⟩

/-- The classes on a composite that restrict to that of `y`. -/
def GluedClass : Type := Quotient (x.gluedSetoid y)

/-- The composite with a variant carries a glued structure. -/
theorem isGluedStructure_comp {q : _root_.Manifold.RigidSpinStructure x.freeOrientation}
    (h : x.IsSpinVariant q) : x.IsGluedStructure y ((x.withSpin h).comp y).spin :=
  ⟨((x.withSpin h).comp y).twisted,
    (SpinLinkedBordism.isSpinComp_comp (x.withSpin h) y).2.mono (empty_subset _)⟩

/-- The class glued from a variant and `y`. -/
def glue : x.SpinVariant → x.GluedClass y :=
  Quotient.lift (fun q => Quotient.mk _ ⟨_, x.isGluedStructure_comp y q.2⟩) fun q q' hq =>
    Quotient.sound <| by
      refine ((SpinLinkedBordism.IsSpinComp.isPullback_id (M := x.withSpin q.2) (N := y) ?_
        (SpinLinkedBordism.isSpinComp_comp (x.withSpin q.2) y))).mono (empty_subset _)
      obtain ⟨k, hk, e⟩ := isPullback_id_iff.1 hq
      refine ⟨?_, (SpinLinkedBordism.isSpinComp_comp (x.withSpin q'.2) y).2⟩
      show q.1.IsPullback _ _ x.freeEndFrames
      obtain ⟨g, hg, e'⟩ := (_root_.Manifold.RigidSpinStructure.isPullback_iff
        (x.preserves_inlFree _) (x.contMDiff_inlFree _)).1
          (SpinLinkedBordism.isSpinComp_comp (x.withSpin q'.2) y).1
      refine (_root_.Manifold.RigidSpinStructure.isPullback_iff
        (x.preserves_inlFree _) (x.contMDiff_inlFree _)).2
          ⟨fun p => g p * k p, fun p hp => ?_, ?_⟩
      · simp only [hk p hp, mul_one]
        exact hg p hp
      · rw [e, _root_.Manifold.RigidSpinStructure.transport_gauge,
          show q'.1.transport = _ from e', PathTransport.gauge_gauge]

/-- A glued structure gives the class glued from the variant. -/
theorem glue_mk {q : _root_.Manifold.RigidSpinStructure x.freeOrientation}
    {h : x.IsSpinVariant q}
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    (hQ : SpinLinkedBordism.IsSpinComp (x.withSpin h) y Q) (hQ' : x.IsGluedStructure y Q) :
    x.glue y (Quotient.mk _ ⟨q, h⟩) = Quotient.mk _ ⟨Q, hQ'⟩ :=
  Quotient.sound ((SpinLinkedBordism.IsSpinComp.isPullback_id hQ
    (SpinLinkedBordism.isSpinComp_comp (x.withSpin h) y)).mono (empty_subset _))

/-- The second inclusion carries frames injectively. -/
theorem injective_pushInr : Injective (x.pushInr y.toLinkedBordism) := by
  obtain ⟨_, _, hS, -⟩ := x.exists_freeSeamCover y.toLinkedBordism
  exact (_root_.Manifold.OrientedFrameBundle.isEmbedding_push _ _
    hS.isClosedEmbedding₂.isEmbedding).injective

/-- The structure `Q` restricts exactly to that of `y`. -/
def IsExactGlued
    (Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation) : Prop :=
  (∀ z ∈ (x.comp y.toLinkedBordism).link.image, Q.IsTwistedAt z) ∧
    _root_.Manifold.RigidSpinStructure.comap (x.preserves_inrFree _) (x.contMDiff_inrFree _) Q =
      y.spin

variable {x y}

theorem IsExactGlued.isGluedStructure
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    (h : x.IsExactGlued y Q) : x.IsGluedStructure y Q :=
  ⟨h.1, h.2 ▸ (_root_.Manifold.RigidSpinStructure.isPullback_comap _ _ Q).mono (empty_subset _)⟩

theorem IsExactGlued.isSpinVariant
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    (h : x.IsExactGlued y Q) :
    x.IsSpinVariant (_root_.Manifold.RigidSpinStructure.comap
      (x.preserves_inlFree y.toLinkedBordism) (x.contMDiff_inlFree _) Q) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [← y.restricts_in, ← h.2, _root_.Manifold.RigidSpinStructure.transport_comap,
      _root_.Manifold.RigidSpinStructure.transport_comap, ← PathTransport.comap_comp,
      ← PathTransport.comap_comp]
    exact congrArg _ (ContinuousMap.ext (x.pushInl_outFreeFrame y.toLinkedBordism))
  · have hG : IsClosed (range (x.bordism.gluing y.bordism).inr) :=
      (((x.bordism.gluing y.bordism).continuous_inr).isClosedEmbedding
        (x.bordism.gluing y.bordism).inr_injective).isClosed_range
    refine _root_.Manifold.RigidSpinStructure.IsTwistedAt.comap
      (x.bordism.preserves_gluing_inl y.bordism) (x.bordism.contMDiff_one_gluing_inl y.bordism)
      ((x.bordism.gluing y.bordism).continuous_inl.isClosedEmbedding
        (x.bordism.gluing y.bordism).inl_injective)
      (x.inl_mem_linkFree_iff y.toLinkedBordism) (h.1 _ ?_) hG.isOpen_compl ?_ fun z hz => ?_
    · exact (x.image_comp y.toLinkedBordism).symm.subset (Or.inl ⟨a, ha, rfl⟩)
    · rintro ⟨b, hb⟩
      exact (x.bordism.gluing y.bordism).inl_ne_inr
        (notMem_zeroSections x.bordism (x.link_subset_interior ha)).2 hb.symm
    · rcases (x.bordism.gluing y.bordism).exists_inl_or_inr z with ⟨a', rfl⟩ | ⟨b, rfl⟩
      exacts [⟨a', rfl⟩, absurd ⟨b, rfl⟩ hz]

/-- The variant under an exact glued structure. -/
def IsExactGlued.variant
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    (h : x.IsExactGlued y Q) : x.SpinVariant :=
  Quotient.mk _ ⟨_, h.isSpinVariant⟩

theorem IsExactGlued.glue_variant
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    (h : x.IsExactGlued y Q) :
    x.glue y h.variant = Quotient.mk _ ⟨Q, h.isGluedStructure⟩ :=
  x.glue_mk y (h := h.isSpinVariant) (Q := Q)
    ⟨(_root_.Manifold.RigidSpinStructure.isPullback_comap _ _ Q).mono (subset_univ _),
    h.2 ▸ (_root_.Manifold.RigidSpinStructure.isPullback_comap _ _ Q).mono (subset_univ _)⟩ _

variable (x y)

/-- The marks changed by signs on the components of `y`. -/
def signMarks (s : ConnectedComponents y.bordism.carrier → ℤˣ) :
    _root_.Manifold.OrientedFrameBundle (x.comp y.toLinkedBordism).freeOrientation → ℤˣ :=
  extend (x.pushInr y.toLinkedBordism) (s ∘ y.toLinkedBordism.frameComponent) fun _ => 1

theorem signMarks_comp (s : ConnectedComponents y.bordism.carrier → ℤˣ) :
    x.signMarks y s ∘ x.pushInr y.toLinkedBordism = s ∘ y.toLinkedBordism.frameComponent :=
  funext fun p => by simp [signMarks, (x.injective_pushInr y).extend_apply]

variable {x y}

theorem IsExactGlued.gauge_of_comp_eq
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    (h : x.IsExactGlued y Q) {k} {t : ConnectedComponents y.bordism.carrier → ℤˣ}
    (hk : k ∘ x.pushInr y.toLinkedBordism = t ∘ y.toLinkedBordism.frameComponent) :
    x.IsExactGlued y (Q.gauge k) := by
  refine ⟨fun z hz => (h.1 z hz).gauge k, ?_⟩
  rw [_root_.Manifold.RigidSpinStructure.comap_gauge, h.2]
  exact _root_.Manifold.RigidSpinStructure.transport_injective
    ((y.toLinkedBordism.gauge_eq_self_iff _).2 ⟨t, hk⟩)

theorem IsExactGlued.gauge_signMarks
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    (h : x.IsExactGlued y Q) (s : ConnectedComponents y.bordism.carrier → ℤˣ) :
    x.IsExactGlued y (Q.gauge (x.signMarks y s)) :=
  h.gauge_of_comp_eq (x.signMarks_comp y s)

variable (x y)

/-- Every class has a representative that restricts exactly. -/
theorem exists_exactGlued (c : x.GluedClass y) :
    ∃ Q, ∃ h : x.IsExactGlued y Q, Quotient.mk _ ⟨Q, h.isGluedStructure⟩ = c := by
  obtain ⟨⟨Q, hQ, hQy⟩, rfl⟩ := Quotient.exists_rep c
  obtain ⟨k, -, -, hk⟩ := hQy.exists_gauge_eq_comap (x.preserves_inrFree _)
    (x.contMDiff_inrFree _) (x.injective_pushInr y)
  exact ⟨Q.gauge k, ⟨fun z hz => (hQ z hz).gauge k, hk.symm⟩,
    Quotient.sound (isPullback_id_iff.2 ⟨k, fun _ h => h.elim, rfl⟩)⟩

/-- The chosen exact representative of a class. -/
def exactRep (c : x.GluedClass y) :
    _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation :=
  (x.exists_exactGlued y c).choose

theorem isExactGlued_exactRep (c : x.GluedClass y) : x.IsExactGlued y (x.exactRep y c) :=
  (x.exists_exactGlued y c).choose_spec.choose

theorem mk_exactRep (c : x.GluedClass y) :
    Quotient.mk _ ⟨_, (x.isExactGlued_exactRep y c).isGluedStructure⟩ = c :=
  (x.exists_exactGlued y c).choose_spec.choose_spec

/-- The variant given by a class and signs on the components of `y`. -/
def variantOfSigns (z : x.GluedClass y × (ConnectedComponents y.bordism.carrier → ℤˣ)) :
    x.SpinVariant :=
  ((x.isExactGlued_exactRep y z.1).gauge_signMarks z.2).variant

/-- The variant of a class and signs glues to the class. -/
theorem glue_variantOfSigns
    (z : x.GluedClass y × (ConnectedComponents y.bordism.carrier → ℤˣ)) :
    x.glue y (x.variantOfSigns y z) = z.1 := by
  rw [variantOfSigns, IsExactGlued.glue_variant]
  conv_rhs => rw [← x.mk_exactRep y z.1]
  exact Quotient.sound (isPullback_id_iff.2 ⟨_, fun _ h => h.elim, rfl⟩)

variable {x y}

/-- A frame of the end, seen from either piece. -/
theorem mark_seam (k : _root_.Manifold.OrientedFrameBundle
      (x.comp y.toLinkedBordism).freeOrientation → ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    k (x.pushInl y.toLinkedBordism (x.outFreeFrame p)) =
      k (x.pushInr y.toLinkedBordism (y.inFreeFrame p)) :=
  congrArg k (x.pushInl_outFreeFrame y.toLinkedBordism p)

/-- The frames of the ends of `x` are those of its outgoing end. -/
theorem mem_freeEndFrames_iff {p : _root_.Manifold.OrientedFrameBundle x.freeOrientation} :
    p ∈ x.freeEndFrames ↔ p ∈ range x.outFreeFrame := by
  refine ⟨?_, Or.inr⟩
  rintro (⟨a, rfl⟩ | h)
  exacts [(BordismB.ExtendedSurface.isEmpty_surface_empty).false a.1.1 |>.elim, h]

/-- Marks that agree over `y` give one variant. -/
theorem IsExactGlued.variant_eq_of_comp_eq
    {Q : _root_.Manifold.RigidSpinStructure (x.comp y.toLinkedBordism).freeOrientation}
    {k k'} (h : x.IsExactGlued y (Q.gauge k)) (h' : x.IsExactGlued y (Q.gauge k'))
    (e : k ∘ x.pushInr y.toLinkedBordism = k' ∘ x.pushInr y.toLinkedBordism) :
    h.variant = h'.variant := by
  refine Quotient.sound (isPullback_id_iff.2 ⟨fun p => k' (x.pushInl y.toLinkedBordism p) *
    k (x.pushInl y.toLinkedBordism p), fun p hp => ?_, ?_⟩)
  · obtain ⟨a, rfl⟩ := mem_freeEndFrames_iff.1 hp
    simp only [mark_seam, show k _ = k' _ from congrFun e (y.inFreeFrame a), Int.units_mul_self]
  · simp only [_root_.Manifold.RigidSpinStructure.comap_gauge,
      _root_.Manifold.RigidSpinStructure.gauge_gauge, comp_apply, ← mul_assoc, Int.units_mul_self,
      one_mul]
    rfl

variable (x y)

/-- **Every variant is given by a class and signs.** -/
theorem surjective_variantOfSigns : Surjective (x.variantOfSigns y) := by
  rintro v
  obtain ⟨⟨q, hq⟩, rfl⟩ := Quotient.exists_rep v
  obtain ⟨k, hk, -, hky⟩ := (SpinLinkedBordism.isSpinComp_comp (x.withSpin hq)
    y).2.exists_gauge_eq_comap (x.preserves_inrFree _) (x.contMDiff_inrFree _)
      (x.injective_pushInr y)
  set Q := ((x.withSpin hq).comp y).spin
  have hQk : x.IsExactGlued y (Q.gauge k) :=
    ⟨fun z hz => (((x.withSpin hq).comp y).twisted z hz).gauge k, hky.symm⟩
  obtain ⟨K, -, hK⟩ := isPullback_id_iff.1
    (Quotient.exact (x.mk_exactRep y (Quotient.mk _ ⟨_, hQk.isGluedStructure⟩)).symm)
  set Q₀ := x.exactRep y (Quotient.mk _ ⟨_, hQk.isGluedStructure⟩)
  have hK' : x.IsExactGlued y (Q₀.gauge K) := (show Q.gauge k = Q₀.gauge K from hK) ▸ hQk
  have hg' : y.spin.transport.gauge (K ∘ x.pushInr y.toLinkedBordism) = y.spin.transport := by
    have := congrArg _root_.Manifold.RigidSpinStructure.transport hK'.2
    rw [_root_.Manifold.RigidSpinStructure.comap_gauge,
      show _root_.Manifold.RigidSpinStructure.comap _ _ Q₀ = y.spin from
        (x.isExactGlued_exactRep y _).2] at this
    exact this
  obtain ⟨s, hs⟩ := (y.toLinkedBordism.gauge_eq_self_iff y.spin.transport).1 hg'
  refine ⟨⟨Quotient.mk _ ⟨_, hQk.isGluedStructure⟩, s⟩, ?_⟩
  refine (IsExactGlued.variant_eq_of_comp_eq _ hK' ((x.signMarks_comp y s).trans hs.symm)).trans
    ?_
  obtain ⟨g, hg, e⟩ := (_root_.Manifold.RigidSpinStructure.isPullback_iff (x.preserves_inlFree _)
    (x.contMDiff_inlFree _)).1 (SpinLinkedBordism.isSpinComp_comp (x.withSpin hq) y).1
  refine Quotient.sound (isPullback_id_iff.2
    ⟨fun p => g p * k (x.pushInl y.toLinkedBordism p), fun p hp => ?_, ?_⟩)
  · show g p * _ = 1
    rw [show g p = 1 from hg p hp, one_mul]
    obtain ⟨a, rfl⟩ := mem_freeEndFrames_iff.1 hp
    exact (mark_seam k a).trans (hk _ (Or.inl ⟨a, rfl⟩))
  · refine _root_.Manifold.RigidSpinStructure.transport_injective ?_
    show (_root_.Manifold.RigidSpinStructure.comap _ _ (Q₀.gauge K)).transport =
      q.transport.gauge _
    rw [show Q₀.gauge K = Q.gauge k from hK.symm, show q.transport = _ from e,
      PathTransport.gauge_gauge]
    show (Q.transport.comap (x.pushInl y.toLinkedBordism)).gauge
      (k ∘ x.pushInl y.toLinkedBordism) = _
    refine congrArg _ (funext fun p => ?_)
    simp only [comp_apply, ← mul_assoc, Int.units_mul_self, one_mul]

/-- The signs on the components of `y` that extend over the components of `x` along the seam. -/
def seamSigns : Set (ConnectedComponents y.bordism.carrier → ℤˣ) :=
  {s | ∃ t : ConnectedComponents x.bordism.carrier → ℤˣ,
    ∀ p : S.toExtendedSurface.surface.carrier,
      t (ConnectedComponents.mk (x.bordism.outCollar (p, 0))) =
        s (ConnectedComponents.mk (y.bordism.inCollar (p, 0)))}

theorem frameComponent_outFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    x.frameComponent (x.outFreeFrame p) =
      ConnectedComponents.mk (x.bordism.outCollar (p.1.1, 0)) :=
  congrArg ConnectedComponents.mk (x.proj_outFreeFrame p)

theorem frameComponent_inFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    y.toLinkedBordism.frameComponent (y.inFreeFrame p) =
      ConnectedComponents.mk (y.bordism.inCollar (p.1.1, 0)) :=
  congrArg ConnectedComponents.mk (y.toLinkedBordism.proj_inFreeFrame p)

/-- **Two sign functions give one variant for a class exactly when their product extends over
`x`.** -/
theorem variantOfSigns_eq_iff (c : x.GluedClass y)
    {s s' : ConnectedComponents y.bordism.carrier → ℤˣ} :
    x.variantOfSigns y (c, s) = x.variantOfSigns y (c, s') ↔ s * s' ∈ x.seamSigns y := by
  set P := x.pushInl y.toLinkedBordism
  set ρ := (x.exactRep y c).transport.comap P
  have hsigns : ∀ (u : ConnectedComponents y.bordism.carrier → ℤˣ) (p), x.signMarks y u
      (P (x.outFreeFrame p)) = u (ConnectedComponents.mk (y.bordism.inCollar (p.1.1, 0))) :=
    fun u p => (mark_seam _ p).trans
      ((congrFun (x.signMarks_comp y u) _).trans
        (congrArg u (frameComponent_inFreeFrame y p)))
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := isPullback_id_iff.1 (Quotient.exact h)
    have e' : ρ.gauge (x.signMarks y s ∘ P) = (ρ.gauge (x.signMarks y s' ∘ P)).gauge k :=
      congrArg _root_.Manifold.RigidSpinStructure.transport e
    have e'' := congrArg (fun τ : PathTransport _ ℤˣ => τ.gauge (x.signMarks y s ∘ P)) e'
    simp only [PathTransport.gauge_gauge, comp_apply, Int.units_mul_self,
      PathTransport.gauge_one] at e''
    obtain ⟨t, ht⟩ := (x.gauge_eq_self_iff ρ).1 e''.symm
    refine ⟨t, fun p => ?_⟩
    obtain ⟨f, rfl⟩ := exists_proj_eq S.toExtendedSurface.surface.orientation
      (by rw [finrank_euclideanSpace_fin]; norm_num) p
    have := congrFun ht (x.outFreeFrame f)
    simp only [comp_apply, hsigns, hk _ (Or.inr ⟨f, rfl⟩), mul_one,
      frameComponent_outFreeFrame] at this
    exact this.symm.trans (mul_comm _ _)
  · rintro ⟨t, ht⟩
    refine Quotient.sound (isPullback_id_iff.2 ⟨fun p => x.signMarks y s' (P p) *
      x.signMarks y s (P p) * t (x.frameComponent p), fun p hp => ?_, ?_⟩)
    · obtain ⟨f, rfl⟩ := mem_freeEndFrames_iff.1 hp
      simp only [hsigns, frameComponent_outFreeFrame]
      rw [ht, Pi.mul_apply, mul_comm (s' _) (s _), Int.units_mul_self]
    · refine _root_.Manifold.RigidSpinStructure.transport_injective ?_
      show ρ.gauge (x.signMarks y s ∘ P) = (ρ.gauge (x.signMarks y s' ∘ P)).gauge _
      rw [PathTransport.gauge_gauge]
      have : ρ.gauge (t ∘ x.frameComponent) = ρ := (x.gauge_eq_self_iff ρ).2 ⟨t, rfl⟩
      conv_lhs => rw [← this, PathTransport.gauge_gauge]
      refine congrArg _ (funext fun p => ?_)
      simp only [comp_apply, ← mul_assoc, Int.units_mul_self, one_mul]
      exact mul_comm _ _

/-- **Every fibre of the parametrisation has as many elements as there are signs extending over
`x`.** -/
theorem card_fiber_variantOfSigns_eq_seamSigns (v : x.SpinVariant) :
    Nat.card {z // x.variantOfSigns y z = v} = Nat.card (x.seamSigns y) := by
  obtain ⟨⟨c, s₀⟩, rfl⟩ := x.surjective_variantOfSigns y v
  have hc : ∀ z, x.variantOfSigns y z = x.variantOfSigns y (c, s₀) → z.1 = c := fun z hz =>
    (x.glue_variantOfSigns y z).symm.trans
      ((congrArg (x.glue y) hz).trans (x.glue_variantOfSigns y (c, s₀)))
  have hu : ∀ s t : ConnectedComponents y.bordism.carrier → ℤˣ, s * (s * t) = t := fun s t => by
    funext i
    simp [← mul_assoc, Int.units_mul_self]
  refine Nat.card_congr
    { toFun := fun z => ⟨s₀ * z.1.2, (x.variantOfSigns_eq_iff y c).1 ?_⟩
      invFun := fun h => ⟨(c, s₀ * h.1), (x.variantOfSigns_eq_iff y c).2 ?_⟩
      left_inv := fun z => Subtype.ext (Prod.ext (hc z.1 z.2).symm (hu _ _))
      right_inv := fun h => Subtype.ext (hu _ _) }
  · exact z.2.symm.trans (congrArg (fun d => x.variantOfSigns y (d, z.1.2)) (hc z.1 z.2))
  · rw [mul_comm, hu]
    exact h.2

end Canon.LinkedBordism

end
