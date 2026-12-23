/-
Spin surfaces that differ by a change of marks are isomorphic.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Flip
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Track
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Units

/-!
# Changes of marks of a spin surface

The identity cylinder with the marks over its tracks changed by `w` leads from the spin surface
changed by the marks of time zero to the one changed by those of time one.  These cylinders
compose by their values at the two ends, and when `w` does not depend on the time one is the
identity.  So isomorphic spin structures on one extended surface give isomorphic objects.

## Main definitions

* `Canon.SpinLinkedBordism.gaugeCylinder`

## Main results

* `Canon.SpinLinkedBordism.gaugeCylinder_comp`
* `Canon.SpinLinkedBordism.exists_comp_isEquivalent_idCylinder_of_isPullback_id`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon

open LinkedBordism (unitCylinder verticalFreeFrame)

namespace LinkedBordism

variable {S : BordismB.ExtendedSurface}

/-- The marks `w` on the vertical frames of the cylinder, `1` elsewhere. -/
def trackMarks
    (w : Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle S.surface.orientation → ℤˣ) :
    _root_.Manifold.OrientedFrameBundle (unitCylinder S).freeOrientation → ℤˣ :=
  extend (verticalFreeFrame S) w 1

theorem trackMarks_verticalFreeFrame
    (w : Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle S.surface.orientation → ℤˣ) (z) :
    trackMarks w (verticalFreeFrame S z) = w z :=
  (injective_verticalFreeFrame S).extend_apply _ _ _

theorem trackMarks_inFreeFrame
    (w : Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle S.surface.orientation → ℤˣ) (p) :
    trackMarks w ((unitCylinder S).inFreeFrame p) = w (0, p) := by
  rw [inFreeFrame_unitCylinder]
  exact trackMarks_verticalFreeFrame w _

theorem trackMarks_outFreeFrame
    (w : Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle S.surface.orientation → ℤˣ) (p) :
    trackMarks w ((unitCylinder S).outFreeFrame p) = w (1, p) := by
  rw [outFreeFrame_unitCylinder]
  exact trackMarks_verticalFreeFrame w _

end LinkedBordism

namespace SpinLinkedBordism

open _root_.Manifold (RigidSpinStructure)
open _root_.Manifold.RigidSpinStructure (gauge_gauge gauge_one isPullback_id isPullback_id_iff)
open LinkedBordism (trackMarks)

variable {S : BordismB.ExtendedSpinSurface}
  {σ σ' σ'' : RigidSpinStructure S.toExtendedSurface.surface.orientation}
  {w w' w'' : Icc (0 : ℝ) 1 ×
    _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation → ℤˣ}

/-- **The identity cylinder with the marks over its tracks changed.** -/
def gaugeCylinder (S : BordismB.ExtendedSpinSurface)
    {σ σ' : RigidSpinStructure S.toExtendedSurface.surface.orientation}
    (w : Icc (0 : ℝ) 1 ×
      _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation → ℤˣ)
    (h₀ : σ.transport = S.spin.transport.gauge fun p => w (0, p))
    (h₁ : σ'.transport = S.spin.transport.gauge fun p => w (1, p)) :
    SpinLinkedBordism ⟨S.toExtendedSurface, σ⟩ ⟨S.toExtendedSurface, σ'⟩ where
  toLinkedBordism := unitCylinder S.toExtendedSurface
  spin := (idCylinder S).spin.gauge (trackMarks w)
  restricts_in := by
    show ((idCylinder S).spin.transport.gauge (trackMarks w)).comap
      (idCylinder S).inFreeFrame = σ.transport
    refine (PathTransport.comap_gauge _ _ _).trans (Eq.trans ?_ h₀.symm)
    exact congrArg₂ PathTransport.gauge (idCylinder S).restricts_in
      (funext fun p => LinkedBordism.trackMarks_inFreeFrame w p)
  restricts_out := by
    show ((idCylinder S).spin.transport.gauge (trackMarks w)).comap
      (idCylinder S).outFreeFrame = σ'.transport
    refine (PathTransport.comap_gauge _ _ _).trans (Eq.trans ?_ h₁.symm)
    exact congrArg₂ PathTransport.gauge (idCylinder S).restricts_out
      (funext fun p => LinkedBordism.trackMarks_outFreeFrame w p)
  twisted x hx := ((idCylinder S).twisted x hx).gauge _

/-- Marks that do not depend on the time give the identity of the changed surface. -/
theorem gaugeCylinder_isEquivalent_idCylinder
    (k : _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation → ℤˣ)
    (h : σ.transport = S.spin.transport.gauge k) :
    (gaugeCylinder S (fun z => k z.2) h h).IsEquivalent
      (idCylinder ⟨S.toExtendedSurface, σ⟩) := by
  let S' : BordismB.ExtendedSpinSurface := ⟨S.toExtendedSurface, σ⟩
  refine isEquivalent_of_isPullback_id (idCylinder S')
    ((isProductCylinder_idCylinder S').isPullback_id ?_)
  show ((idCylinder S).spin.gauge (trackMarks fun z => k z.2)).transport.comap
    (verticalFreeFrame S.toExtendedSurface) = σ.transport.comap ⟨Prod.snd, continuous_snd⟩
  refine (PathTransport.comap_gauge _ _ _).trans (Eq.trans ?_
    ((congrArg (fun T : PathTransport _ ℤˣ => T.comap ⟨Prod.snd, continuous_snd⟩) h).trans
      (PathTransport.comap_gauge _ _ _)).symm)
  exact congrArg₂ PathTransport.gauge (isProductCylinder_idCylinder S)
    (funext fun z => LinkedBordism.trackMarks_verticalFreeFrame _ z)

/-- **Changes of marks compose by their values at the ends.** -/
theorem gaugeCylinder_comp {h₀ : σ.transport = S.spin.transport.gauge fun p => w (0, p)}
    {h₁ : σ'.transport = S.spin.transport.gauge fun p => w (1, p)}
    {h₁' : σ'.transport = S.spin.transport.gauge fun p => w' (0, p)}
    {h₂ : σ''.transport = S.spin.transport.gauge fun p => w' (1, p)}
    {g₀ : σ.transport = S.spin.transport.gauge fun p => w'' (0, p)}
    {g₂ : σ''.transport = S.spin.transport.gauge fun p => w'' (1, p)}
    (hmid : ∀ p, w (1, p) = w' (0, p))
    (hin : ∀ p, w'' (0, p) = w (0, p))
    (hout : ∀ p, w'' (1, p) = w' (1, p)) :
    ((gaugeCylinder S w h₀ h₁).comp (gaugeCylinder S w' h₁' h₂)).IsEquivalent
      (gaugeCylinder S w'' g₀ g₂) := by
  let U := unitCylinder S.toExtendedSurface
  let G := U.bordism.gluing U.bordism
  obtain ⟨_, _, hS, -⟩ := U.exists_freeSeamCover U
  have hl : Injective (U.pushInl U) :=
    (isEmbedding_push _ _ hS.isClosedEmbedding₁.isEmbedding).injective
  have hr : Injective (U.pushInr U) :=
    (isEmbedding_push _ _ hS.isClosedEmbedding₂.isEmbedding).injective
  let g : _root_.Manifold.OrientedFrameBundle (U.comp U).freeOrientation → ℤˣ :=
    extend (fun z => U.pushInl U (verticalFreeFrame _ z)) w
      (extend (fun z => U.pushInr U (verticalFreeFrame _ z)) w' 1)
  have gl : ∀ z, g (U.pushInl U (verticalFreeFrame _ z)) = w z := fun z =>
    (hl.comp (LinkedBordism.injective_verticalFreeFrame _)).extend_apply _ _ _
  have hli : ∀ p, g (U.pushInl U (U.inFreeFrame p)) = w (0, p) := fun p => by
    rw [LinkedBordism.inFreeFrame_unitCylinder]
    exact gl _
  have hlo : ∀ p, g (U.pushInl U (U.outFreeFrame p)) = w (1, p) := fun p => by
    rw [LinkedBordism.outFreeFrame_unitCylinder]
    exact gl _
  have hro : ∀ p, g (U.pushInr U (U.outFreeFrame p)) = w' (1, p) := fun p => by
    refine (extend_apply' _ _ _ ?_).trans ?_
    · rintro ⟨z, hz⟩
      have e := congrArg (fun a => (Subtype.val (proj (o := (U.comp U).freeOrientation) a))) hz
      have e' : G.inl ((proj (o := U.freeOrientation) (verticalFreeFrame _ z) : U.linkFree) :
          U.bordism.carrier) = G.inr (U.bordism.outCollar (p.1.1, 0)) :=
        e.trans (congrArg G.inr (U.proj_outFreeFrame p))
      obtain ⟨y, -, hy⟩ := G.inl_eq_inr_iff.1 e'
      exact disjoint_left.1 U.bordism.disjoint_collars ⟨(y, 0), rfl⟩ ⟨(p.1.1, 0), hy⟩
    · rw [LinkedBordism.outFreeFrame_unitCylinder]
      exact (hr.comp (LinkedBordism.injective_verticalFreeFrame _)).extend_apply _ _ _
  have hC := isSpinComp_comp (idCylinder S) (idCylinder S)
  have hq : RigidSpinStructure.IsPullback (o := (U.comp U).freeOrientation)
      (o' := (U.comp U).freeOrientation)
      ((gaugeCylinder S w h₀ h₁).comp (gaugeCylinder S w' h₁' h₂)).spin id
      (((idCylinder S).comp (idCylinder S)).spin.gauge g) (U.comp U).freeEndFrames := by
    refine IsSpinComp.isPullback_id (M := gaugeCylinder S w h₀ h₁)
      (N := gaugeCylinder S w' h₁' h₂) ⟨?_, ?_⟩ (isSpinComp_comp _ _)
    · refine hC.1.gauge_both (U.preserves_inlFree _) (U.contMDiff_inlFree _) 1 ?_
      rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · show trackMarks w (U.inFreeFrame p) = _
        rw [LinkedBordism.trackMarks_inFreeFrame, mul_one]
        exact (hli p).symm
      · show trackMarks w (U.outFreeFrame p) = _
        rw [LinkedBordism.trackMarks_outFreeFrame, mul_one]
        exact (hlo p).symm
    · refine hC.2.gauge_both (U.preserves_inrFree _) (U.contMDiff_inrFree _) 1 ?_
      rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · show trackMarks w' (U.inFreeFrame p) = _
        rw [LinkedBordism.trackMarks_inFreeFrame, mul_one, ← hmid]
        exact (hlo p).symm.trans (congrArg g (U.pushInl_outFreeFrame U p))
      · show trackMarks w' (U.outFreeFrame p) = _
        rw [LinkedBordism.trackMarks_outFreeFrame, mul_one]
        exact (hro p).symm
  obtain ⟨hw, φ, hK, hφ, hi, ho, hlk, hp⟩ := idCylinder_comp (idCylinder S)
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  refine ⟨hw, φ, hK, hφ, hi, ho, hlk, _root_.Manifold.RigidSpinStructure.IsPullback.comp
    (_root_.Manifold.Orientation.Preserves.id _)
    (_root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x)
    (_root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x)
    contMDiff_id (_root_.Manifold.contMDiff_opensMap hc hK) hq
    (hp.gauge_both
      (_root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x)
      (_root_.Manifold.contMDiff_opensMap hc hK) 1 ?_) fun p hp' => by rwa [push_id]⟩
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · rw [push_inFreeFrame hφ hc hK hi p, mul_one]
    refine ((congrArg g (U.pushInl_inFreeFrame U p)).symm.trans (hli p)).trans ?_
    exact (hin p).symm.trans (LinkedBordism.trackMarks_inFreeFrame w'' p).symm
  · rw [push_outFreeFrame hφ hc hK ho p, mul_one]
    refine ((congrArg g (U.pushInr_outFreeFrame U p)).symm.trans (hro p)).trans ?_
    exact (hout p).symm.trans (LinkedBordism.trackMarks_outFreeFrame w'' p).symm

/-- **Isomorphic spin structures on one extended surface give isomorphic objects.** -/
theorem exists_comp_isEquivalent_idCylinder_of_isPullback_id (S : BordismB.ExtendedSpinSurface)
    {σ : RigidSpinStructure S.toExtendedSurface.surface.orientation}
    (h : σ.IsPullback id S.spin ∅) :
    ∃ (M : SpinLinkedBordism ⟨S.toExtendedSurface, σ⟩ S)
      (N : SpinLinkedBordism S ⟨S.toExtendedSurface, σ⟩),
      (M.comp N).IsEquivalent (idCylinder ⟨S.toExtendedSurface, σ⟩) ∧
        (N.comp M).IsEquivalent (idCylinder S) := by
  classical
  obtain ⟨k, -, e⟩ := isPullback_id_iff.1 h
  have hk : σ.transport = S.spin.transport.gauge k :=
    congrArg RigidSpinStructure.transport e
  have h1 : S.spin.transport = S.spin.transport.gauge fun _ => (1 : ℤˣ) :=
    (PathTransport.gauge_one _).symm
  let v : Icc (0 : ℝ) 1 ×
      _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation → ℤˣ :=
    fun z => if z.1 = 0 then k z.2 else 1
  let v' : Icc (0 : ℝ) 1 ×
      _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation → ℤˣ :=
    fun z => if z.1 = 0 then 1 else k z.2
  have ne : (1 : Icc (0 : ℝ) 1) ≠ 0 := fun e =>
    one_ne_zero (congrArg Subtype.val e)
  refine ⟨gaugeCylinder S (σ := σ) (σ' := S.spin) v (by simpa [v] using hk)
      (by simpa [v, ne] using h1),
    gaugeCylinder S (σ := S.spin) (σ' := σ) v' (by simpa [v'] using h1)
      (by simpa [v', ne] using hk), ?_, ?_⟩
  · exact (gaugeCylinder_comp (w'' := fun z => k z.2) (g₀ := hk) (g₂ := hk)
      (by simp [v, v', ne]) (by simp [v]) (by simp [v', ne])).trans
        (gaugeCylinder_isEquivalent_idCylinder k hk)
  · exact (gaugeCylinder_comp (w'' := fun _ => 1) (g₀ := h1) (g₂ := h1)
      (by simp [v, v', ne]) (by simp [v']) (by simp [v, ne])).trans
        (gaugeCylinder_isEquivalent_idCylinder (σ := S.spin) (fun _ => 1) h1)

end SpinLinkedBordism

end Canon

end
