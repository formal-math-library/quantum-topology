/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.StrandTangents
import Canon.DGGPR.CobordismOperations

/-!
# The figure of a pasted system

The dual graph of a pasted system is that of the two pieces, side by side.  So when the dual data
of two regular systems agree on the marked points of a seam, the decorated cobordism of the
pasted system is a composite of those of the pieces.

## Main definitions

* `DefectTQFT.TetraSystem.DualData.paste`: the data of a pasted system.

## Main results

* `DefectTQFT.TetraSystem.DualData.marksMatch_paste`: its marked points are those of the ends.
* `DefectTQFT.TetraSystem.DualData.isGluing_paste`: the decorated cobordisms compose.
-/

open Set Function Filter CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff Topology
open BordismB BordismB.IsGluing RibbonGraphB DGGPR

noncomputable section

universe v u

namespace DefectTQFT

/-- An arrow read between equal objects is the same arrow. -/
theorem arrow_mk_conj {D : Type u} [Category.{v} D] {a b a' b' : D} (ha : a' = a) (hb : b = b')
    (f : a ⟶ b) : Arrow.mk (eqToHom ha ≫ f ≫ eqToHom hb) = Arrow.mk f := by
  subst ha hb
  simp

/-- Maps carry the parametrisations of a coupon to those of its image, all of them. -/
theorem isSameCoupon_comp_iff {X Y : Type} (k : X → Y) (w : unitSquare → X)
    (w' : unitSquare → Y) :
    IsSameCoupon (k ∘ w) w' ↔ ∃ w₀, IsSameCoupon w w₀ ∧ k ∘ w₀ = w' := by
  constructor
  · rintro ⟨ρ, hρ, hend, hmono⟩
    exact ⟨w ∘ ρ, ⟨ρ, fun _ => rfl, hend, hmono⟩, funext fun q => (hρ q).symm⟩
  · rintro ⟨w₀, ⟨ρ, hρ, hend, hmono⟩, rfl⟩
    exact ⟨ρ, fun q => congrArg k (hρ q), hend, hmono⟩

namespace TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Data

variable {W₁ W₂ W : Type} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W]
  {B₁ : Set W₁} {B₂ : Set W₂} {B : Set W} {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂}
  {j₁ : C(W₁, W)} {j₂ : C(W₂, W)} (h : CanPaste T₁ T₂ j₁ j₂ B)

theorem CanPaste.port_paste_left (t : Fin T₁.card) (top : Bool) (i : Fin 2) :
    h.paste.port (Fin.castAdd T₂.card t) top i = T₁.port t top i := by
  simp [port, paste]

theorem CanPaste.port_paste_right (t : Fin T₂.card) (top : Bool) (i : Fin 2) :
    h.paste.port (Fin.natAdd T₁.card t) top i = T₂.port t top i := by
  simp [port, paste]

/-- The objects at the faces of a pasted system. -/
def pasteObj (o₁ : Fin T₁.card × Fin 4 → C) (o₂ : Fin T₂.card × Fin 4 → C)
    (c : Fin (T₁.card + T₂.card) × Fin 4) : C :=
  Fin.addCases (fun t => o₁ (t, c.2)) (fun t => o₂ (t, c.2)) c.1

omit [Category.{v} C] [MonoidalCategory C] in
theorem pasteObj_left (o₁ : Fin T₁.card × Fin 4 → C) (o₂ : Fin T₂.card × Fin 4 → C)
    (a : Fin T₁.card × Fin 4) : pasteObj o₁ o₂ (CanPaste.left T₁ T₂ a) = o₁ a := by
  simp [pasteObj, CanPaste.left]

omit [Category.{v} C] [MonoidalCategory C] in
theorem pasteObj_right (o₁ : Fin T₁.card × Fin 4 → C) (o₂ : Fin T₂.card × Fin 4 → C)
    (b : Fin T₂.card × Fin 4) : pasteObj o₁ o₂ (CanPaste.right T₁ T₂ b) = o₂ b := by
  simp [pasteObj, CanPaste.right]

omit [Category.{v} C] [MonoidalCategory C] in
theorem CanPaste.obj_port_left (o₁ : Fin T₁.card × Fin 4 → C) (o₂ : Fin T₂.card × Fin 4 → C)
    (t : Fin T₁.card) (top : Bool) (i : Fin 2) :
    pasteObj o₁ o₂ (Fin.castAdd T₂.card t, h.paste.port (Fin.castAdd T₂.card t) top i) =
      o₁ (t, T₁.port t top i) := by
  rw [h.port_paste_left]
  exact pasteObj_left o₁ o₂ (t, _)

omit [Category.{v} C] [MonoidalCategory C] in
theorem CanPaste.obj_port_right (o₁ : Fin T₁.card × Fin 4 → C) (o₂ : Fin T₂.card × Fin 4 → C)
    (t : Fin T₂.card) (top : Bool) (i : Fin 2) :
    pasteObj o₁ o₂ (Fin.natAdd T₁.card t, h.paste.port (Fin.natAdd T₁.card t) top i) =
      o₂ (t, T₂.port t top i) := by
  rw [h.port_paste_right]
  exact pasteObj_right o₁ o₂ (t, _)

/-- **The data of a pasted system**: those of the pieces, equal across the seam. -/
def DualData.paste (d₁ : T₁.DualData C) (d₂ : T₂.DualData C)
    (hobj : ∀ a b, IsSeamPair T₁ T₂ j₁ j₂ a b → d₁.obj a = d₂.obj b) :
    h.paste.DualData C where
  obj := pasteObj d₁.obj d₂.obj
  obj_mate c c' e := by
    rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases (h.pasteMate_left a c').1 e with ⟨a', ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact (pasteObj_left _ _ a).trans ((d₁.obj_mate a a' ha).trans (pasteObj_left _ _ a').symm)
      · exact (pasteObj_left _ _ a).trans ((hobj a b hb).trans (pasteObj_right _ _ b).symm)
    · rcases (h.pasteMate_right b c').1 e with ⟨b', hb, rfl⟩ | ⟨a, ha, rfl⟩
      · exact (pasteObj_right _ _ b).trans
          ((d₂.obj_mate b b' hb).trans (pasteObj_right _ _ b').symm)
      · exact (pasteObj_right _ _ b).trans
          ((hobj a b ha).symm.trans (pasteObj_left _ _ a).symm)
  coupon := Fin.addCases (fun t =>
      eqToHom (congrArg₂ (· ⊗ ·) (h.obj_port_left d₁.obj d₂.obj t false 0)
        (h.obj_port_left d₁.obj d₂.obj t false 1)) ≫ d₁.coupon t ≫
      eqToHom (congrArg₂ (· ⊗ ·) (h.obj_port_left d₁.obj d₂.obj t true 0).symm
        (h.obj_port_left d₁.obj d₂.obj t true 1).symm))
    fun t =>
      eqToHom (congrArg₂ (· ⊗ ·) (h.obj_port_right d₁.obj d₂.obj t false 0)
        (h.obj_port_right d₁.obj d₂.obj t false 1)) ≫ d₂.coupon t ≫
      eqToHom (congrArg₂ (· ⊗ ·) (h.obj_port_right d₁.obj d₂.obj t true 0).symm
        (h.obj_port_right d₁.obj d₂.obj t true 1).symm)

variable (d₁ : T₁.DualData C) (d₂ : T₂.DualData C)
  (hobj : ∀ a b, IsSeamPair T₁ T₂ j₁ j₂ a b → d₁.obj a = d₂.obj b)

theorem DualData.obj_paste_left (a : Fin T₁.card × Fin 4) :
    (DualData.paste h d₁ d₂ hobj).obj (CanPaste.left T₁ T₂ a) = d₁.obj a :=
  pasteObj_left _ _ a

theorem DualData.obj_paste_right (b : Fin T₂.card × Fin 4) :
    (DualData.paste h d₁ d₂ hobj).obj (CanPaste.right T₁ T₂ b) = d₂.obj b :=
  pasteObj_right _ _ b

theorem DualData.coupon_paste_left (t : Fin T₁.card) :
    Arrow.mk ((DualData.paste h d₁ d₂ hobj).coupon (Fin.castAdd T₂.card t)) =
      Arrow.mk (d₁.coupon t) := by
  simp only [DualData.paste, Fin.addCases_left]
  exact arrow_mk_conj _ _ _

theorem DualData.coupon_paste_right (t : Fin T₂.card) :
    Arrow.mk ((DualData.paste h d₁ d₂ hobj).coupon (Fin.natAdd T₁.card t)) =
      Arrow.mk (d₂.coupon t) := by
  simp only [DualData.paste, Fin.addCases_right]
  exact arrow_mk_conj _ _ _

end Data

section Plaque

variable {P₁ Q₁ P₂ Q₂ P Q : ClosedOrientedManifold 2} {V₁ : BordismB P₁ Q₁} {V₂ : BordismB P₂ Q₂}
  {V : BordismB P Q} {T₁ : TetraSystem V₁.carrier ((𝓡∂ (2 + 1)).boundary V₁.carrier)}
  {T₂ : TetraSystem V₂.carrier ((𝓡∂ (2 + 1)).boundary V₂.carrier)}
  {j₁ : C(V₁.carrier, V.carrier)} {j₂ : C(V₂.carrier, V.carrier)}
  (h : CanPaste T₁ T₂ j₁ j₂ ((𝓡∂ (2 + 1)).boundary V.carrier))

theorem CanPaste.plaque_paste_left (t : Fin T₁.card) :
    h.paste.plaque (Fin.castAdd T₂.card t) = j₁ ∘ T₁.plaque t := funext fun q => by
  show h.paste.chart (Fin.castAdd T₂.card t) _ = j₁ (T₁.chart t _)
  rw [h.chart_paste_left]
  simp [paste]

theorem CanPaste.plaque_paste_right (t : Fin T₂.card) :
    h.paste.plaque (Fin.natAdd T₁.card t) = j₂ ∘ T₂.plaque t := funext fun q => by
  show h.paste.chart (Fin.natAdd T₁.card t) _ = j₂ (T₂.chart t _)
  rw [h.chart_paste_right]
  simp [paste]

end Plaque

section Ribbons

variable [RightRigidCategory C] {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}

/-- The points of the dual graph: those of the legs and of the squares. -/
theorem DualData.mem_points_ribbons (d : T.DualData C) (hT : T.IsRegular) (hd : d.MarksMatch)
    {x : W.carrier} :
    x ∈ (d.ribbons hT hd).points ↔ (∃ a, ∃ t ∈ Icc (0 : ℝ) 1, T.legPoint a t = x) ∨
      ∃ c, ∃ q ∈ unitSquare, T.plaque c q = x := by
  refine (mem_union _ _ _).trans (or_congr ?_ ?_)
  · simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨r, s, hs, rfl⟩
      obtain ⟨e, u, hu, hpt, -, -⟩ := exists_legPoint (T.arcEquiv.symm r).2 hs
      exact ⟨e, u, hu, hpt.symm⟩
    · rintro ⟨e, u, hu, rfl⟩
      refine ⟨T.arcEquiv (T.arcOf e), T.arcParam e u, T.arcParam_mem e hu, ?_⟩
      show (T.arcFrame (T.arcEquiv.symm (T.arcEquiv (T.arcOf e))).1 _).proj = _
      erw [Equiv.symm_apply_apply]
      exact proj_arcFrame_arcParam e hu
  · simp only [mem_iUnion, mem_image]
    rfl

/-- The coupons of the figure of the dual graph. -/
theorem DualData.figure_ribbons_snd (d : T.DualData C) (hT : T.IsRegular) (hd : d.MarksMatch)
    (w : (unitSquare → W.carrier) × Arrow C) :
    w ∈ (d.ribbons hT hd).figure.2 ↔
      ∃ c, w.2 = Arrow.mk (d.coupon c) ∧ IsSameCoupon (unitSquare.domRestrict (T.plaque c)) w.1 :=
  exists_congr fun c => and_congr_left fun _ => by
    rw [show Arrow.mk ((d.ribbons hT hd).colouring.coupon c) = Arrow.mk (d.coupon c) from
      arrow_mk_conj _ _ _]

end Ribbons

section Seam

variable {P Q P' Q' : ClosedOrientedManifold 2} {V : BordismB P Q} {U : BordismB P' Q'}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {R : TetraSystem U.carrier ((𝓡∂ (2 + 1)).boundary U.carrier)} {k : U.carrier → V.carrier}

/-- A map that carries tetrahedra to tetrahedra carries the framing at a free face along. -/
theorem legFrame_image_free (hR : R.IsRegular) (hT : T.IsRegular)
    (hk : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k x)
    {a : Fin R.card × Fin 4} {b : Fin T.card × Fin 4} (hb : b.2 = a.2)
    (hchart : ∀ p, T.chart b.1 p = k (R.chart a.1 p)) (hm : R.mate a = none) :
    T.legFrame b 1 = tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (R.legFrame a 1) := by
  rw [legFrame_eq_slice hT b (by norm_num) le_rfl, legFrame_eq_slice hR a (by norm_num) le_rfl,
    show (17 / 20 * (1 - 1) : ℝ) = 0 by norm_num,
    show T.faceSlice b 0 = k ∘ R.faceSlice a 0 from funext fun z => by
      simp only [faceSlice, Function.comp_apply, hb, hchart]]
  refine tangentMap_comp_at _ (hk _) ?_
  obtain ⟨δ, hδ, hg⟩ := hR.collar_regular a hm
  have key : ∀ {F : ClosedOrientedManifold 2} (c : EuclideanHalfSpace 1 × F.carrier → U.carrier)
      (g : ℝ × ℝ → F.carrier), IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 →
      (∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        R.chart a.1 (inward a.2 u v s) = c (Manifold.halfLineMk s, g (u, v))) →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (R.faceSlice a 0) 0 := fun c g hc hg he => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (fun z => c (Manifold.halfLineMk 0, g z)) 0 :=
      (hc.mdifferentiable (by simp) _).comp _
        (mdifferentiableAt_const.prodMk (hg.mdifferentiableAt (by simp)))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_abs_lt hδ] with z hz
    exact he _ _ _ hz.1 hz.2 le_rfl hδ
  rcases hg with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
  exacts [key _ g U.isLocalDiffeomorph_inCollar hg he, key _ g U.isLocalDiffeomorph_outCollar hg he]

/-- Maps that agree with collars near height zero carry their marks along. -/
theorem tangentMap_collarFlow {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → U.carrier}
    {c' : EuclideanHalfSpace 1 × F.carrier → V.carrier}
    (hk : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k x)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × F.carrier, p.1.1 0 < ε → k (c p) = c' p)
    (x : F.carrier) (w : TangentSpace (𝓡 2) x) :
    tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (CGP.collarFlow c x w 0) =
      CGP.collarFlow c' x w 0 := by
  obtain ⟨ε, hε, he⟩ := he
  have hev : c' =ᶠ[𝓝 (Manifold.halfLineMk 0, x)] k ∘ c := by
    filter_upwards [(isOpen_lt (by fun_prop :
      Continuous fun p : EuclideanHalfSpace 1 × F.carrier => p.1.1 0) continuous_const).mem_nhds
      (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)] with p hp
    exact (he p hp).symm
  let p : TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × F.carrier) :=
    ⟨(Manifold.halfLineMk 0, x), (0, w)⟩
  show tangentMap _ _ k (tangentMap _ _ c p) = tangentMap _ _ c' p
  rw [← tangentMap_comp_at p (hk _) (hc.mdifferentiable (by simp) _)]
  exact Bundle.TotalSpace.ext hev.self_of_nhds.symm (heq_of_eq
    (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) => L p.2) hev.mfderiv_eq.symm))

end Seam

section Gluing

variable [RightRigidCategory C] {S₀ S₁ S₂ : DecoratedSurface C}
  {U₁ : BordismB S₀.surface S₁.surface} {U₂ : BordismB S₁.surface S₂.surface}
  {X : BordismB S₀.surface S₂.surface}
  {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
  {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}
  {k₁ : C(U₁.carrier, X.carrier)} {k₂ : C(U₂.carrier, X.carrier)}

omit [RightRigidCategory C] in
/-- In a gluing, faces paired across the seam have the object of their common marked point. -/
theorem DualData.obj_eq_of_isSeamPair (hg : BordismB.IsGluing U₁ U₂ X k₁ k₂)
    (d₁ : T₁.DualData C) (d₂ : T₂.DualData C) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (a : Fin T₁.card × Fin 4) (b : Fin T₂.card × Fin 4) (hp : IsSeamPair T₁ T₂ k₁ k₂ a b) :
    d₁.obj a = d₂.obj b := by
  obtain ⟨y, hy₁, hy₂⟩ := (hg.eq_iff _ _).1 (hp.2.2.2 triangleCentre)
  rw [← chart_inward_zero, ← legPoint_one] at hy₁ hy₂
  rcases hd₁.free a hp.1 with ⟨p, -, -, -, hfr⟩ | ⟨p, hmem, hc, -, hfr⟩
  · exact absurd ((congrArg Bundle.TotalSpace.proj hfr).symm.trans hy₁)
      (U₁.inCollar_ne_outCollar _ _)
  rcases hd₂.free b hp.2.1 with ⟨p', hmem', hc', -, hfr'⟩ | ⟨p', -, -, -, hfr'⟩
  swap
  · exact absurd (hy₂.symm.trans (congrArg Bundle.TotalSpace.proj hfr'))
      (U₂.inCollar_ne_outCollar _ _)
  have e₁ : p.pt = y := congrArg Prod.snd
    (U₁.injective_outCollar ((congrArg Bundle.TotalSpace.proj hfr).symm.trans hy₁))
  have e₂ : p'.pt = y := congrArg Prod.snd
    (U₂.injective_inCollar ((congrArg Bundle.TotalSpace.proj hfr').symm.trans hy₂))
  rw [← hc, ← hc', S₁.injOn_pt hmem hmem' (e₁.trans e₂.symm)]

variable (h : CanPaste T₁ T₂ k₁ k₂ ((𝓡∂ (2 + 1)).boundary X.carrier))
  (d₁ : T₁.DualData C) (d₂ : T₂.DualData C)
  (hobj : ∀ a b, IsSeamPair T₁ T₂ k₁ k₂ a b → d₁.obj a = d₂.obj b)

omit [RightRigidCategory C] in
/-- **The marked points of the pasted data** are those at the two outer ends. -/
theorem DualData.marksMatch_paste (hg : BordismB.IsGluing U₁ U₂ X k₁ k₂) (hT₁ : T₁.IsRegular)
    (hT₂ : T₂.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch) :
    (DualData.paste h d₁ d₂ hobj).MarksMatch := by
  have hT := h.isRegular_of_isGluing hg hT₁ hT₂
  have hk₁ := fun x => hg.contMDiff_left.mdifferentiable (by simp) x
  have hk₂ := fun x => hg.contMDiff_right.mdifferentiable (by simp) x
  refine ⟨fun c hc => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨hm, hns⟩ := (h.pasteMate_left_eq_none a).1 hc
      have hB : k₁ (T₁.legPoint a 1) ∈ (𝓡∂ (2 + 1)).boundary X.carrier := by
        rw [legPoint_one, chart_inward_zero]
        exact (h.free₁ a hm).resolve_right hns triangleCentre
      rcases hd₁.free a hm with ⟨p, hp, hcol, hpos, hfr⟩ | ⟨p, -, -, -, hfr⟩
      · refine Or.inl ⟨p, hp, hcol.trans (DualData.obj_paste_left h d₁ d₂ hobj a).symm,
          hpos.trans (congrArg Bool.not (h.outgoing_paste_left a)).symm, ?_⟩
        rw [legFrame_image_free hT₁ hT hk₁ (b := CanPaste.left T₁ T₂ a) rfl (h.chart_paste_left a.1) hm, hfr,
          tangentMap_collarFlow hk₁ U₁.isLocalDiffeomorph_inCollar hg.exists_inCollar]
      · exact absurd ((mem_outSeam_iff U₁ _).2 ⟨p.pt, congrArg Bundle.TotalSpace.proj hfr⟩)
          ((hg.left_mem_boundary_iff _).1 hB).2
    · obtain ⟨hm, hns⟩ := (h.pasteMate_right_eq_none b).1 hc
      have hB : k₂ (T₂.legPoint b 1) ∈ (𝓡∂ (2 + 1)).boundary X.carrier := by
        rw [legPoint_one, chart_inward_zero]
        exact (h.free₂ b hm).resolve_right hns triangleCentre
      rcases hd₂.free b hm with ⟨p, -, -, -, hfr⟩ | ⟨p, hp, hcol, hpos, hfr⟩
      · exact absurd ((mem_inSeam_iff U₂ _).2 ⟨p.pt, congrArg Bundle.TotalSpace.proj hfr⟩)
          ((hg.right_mem_boundary_iff _).1 hB).2
      · refine Or.inr ⟨p, hp, hcol.trans (DualData.obj_paste_right h d₁ d₂ hobj b).symm,
          hpos.trans (h.outgoing_paste_right b).symm, ?_⟩
        rw [legFrame_image_free hT₂ hT hk₂ (b := CanPaste.right T₁ T₂ b) rfl (h.chart_paste_right b.1) hm, hfr,
          tangentMap_collarFlow hk₂ U₂.isLocalDiffeomorph_outCollar hg.exists_outCollar]
  · obtain ⟨a, hm, ha⟩ := hd₁.bottom p hp
    obtain ⟨ε, hε, he⟩ := hg.exists_inCollar
    have hin : k₁ (U₁.inEnd p.pt) = X.inEnd p.pt := he (Manifold.halfLineMk 0, p.pt) (by simpa [Manifold.halfLineMk] using hε)
    refine ⟨CanPaste.left T₁ T₂ a, (h.pasteMate_left_eq_none a).2 ⟨hm, fun ⟨b, hb⟩ => ?_⟩,
      (h.legPoint_paste_left a 1).trans ((congrArg k₁ ha).trans hin)⟩
    have e := (h.meet _ _ (hb.2.2.2 triangleCentre)).2.2
    rw [← chart_inward_zero, ← legPoint_one, ha, hin] at e
    exact e ((Set.ext_iff.1 X.boundary_eq _).2 (Or.inl ((mem_inSeam_iff X _).2 ⟨_, rfl⟩)))
  · obtain ⟨b, hm, hb⟩ := hd₂.top p hp
    obtain ⟨ε, hε, he⟩ := hg.exists_outCollar
    have hout : k₂ (U₂.outEnd p.pt) = X.outEnd p.pt :=
      he (Manifold.halfLineMk 0, p.pt) (by simpa [Manifold.halfLineMk] using hε)
    refine ⟨CanPaste.right T₁ T₂ b, (h.pasteMate_right_eq_none b).2 ⟨hm, fun ⟨a, ha⟩ => ?_⟩,
      (h.legPoint_paste_right b 1).trans ((congrArg k₂ hb).trans hout)⟩
    have e := (h.meet _ _ (ha.2.2.2 triangleCentre)).2.2
    rw [ha.2.2.2 triangleCentre, ← chart_inward_zero, ← legPoint_one, hb, hout] at e
    exact e ((Set.ext_iff.1 X.boundary_eq _).2 (Or.inr ((mem_outSeam_iff X _).2 ⟨_, rfl⟩)))

end Gluing

section Figures

variable [RightRigidCategory C] {S₁ S₁' S₂ S₂' S S' : DecoratedSurface C}
  {U₁ : BordismB S₁.surface S₁'.surface} {U₂ : BordismB S₂.surface S₂'.surface}
  {X : BordismB S.surface S'.surface}
  {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
  {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}
  {k₁ : C(U₁.carrier, X.carrier)} {k₂ : C(U₂.carrier, X.carrier)}
variable (h : CanPaste T₁ T₂ k₁ k₂ ((𝓡∂ (2 + 1)).boundary X.carrier))
  (d₁ : T₁.DualData C) (d₂ : T₂.DualData C)
  (hobj : ∀ a b, IsSeamPair T₁ T₂ k₁ k₂ a b → d₁.obj a = d₂.obj b)

/-- A pasted system has the points of the two pieces. -/
theorem DualData.points_paste (hT₁ : T₁.IsRegular) (hT₂ : T₂.IsRegular) (hT : h.paste.IsRegular)
    (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (hd : (DualData.paste h d₁ d₂ hobj).MarksMatch) :
    ((DualData.paste h d₁ d₂ hobj).ribbons hT hd).points =
      k₁ '' (d₁.ribbons hT₁ hd₁).points ∪ k₂ '' (d₂.ribbons hT₂ hd₂).points := by
  ext x
  simp only [mem_union, mem_image, DualData.mem_points_ribbons]
  constructor
  · rintro (⟨c, t, ht, rfl⟩ | ⟨c, q, hq, rfl⟩)
    · rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨_, Or.inl ⟨a, t, ht, rfl⟩, (h.legPoint_paste_left a t).symm⟩
      · exact Or.inr ⟨_, Or.inl ⟨b, t, ht, rfl⟩, (h.legPoint_paste_right b t).symm⟩
    · induction c using Fin.addCases with
      | left t => exact Or.inl ⟨_, Or.inr ⟨t, q, hq, rfl⟩, by rw [h.plaque_paste_left]; rfl⟩
      | right t => exact Or.inr ⟨_, Or.inr ⟨t, q, hq, rfl⟩, by rw [h.plaque_paste_right]; rfl⟩
  · rintro (⟨_, ⟨a, t, ht, rfl⟩ | ⟨t, q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨a, t, ht, rfl⟩ | ⟨t, q, hq, rfl⟩, rfl⟩)
    · exact Or.inl ⟨_, t, ht, h.legPoint_paste_left a t⟩
    · exact Or.inr ⟨_, q, hq, congrFun (h.plaque_paste_left t) q⟩
    · exact Or.inl ⟨_, t, ht, h.legPoint_paste_right a t⟩
    · exact Or.inr ⟨_, q, hq, congrFun (h.plaque_paste_right t) q⟩

/-- The coupons of a pasted system are those of the two pieces. -/
theorem DualData.figure_paste_snd (hT₁ : T₁.IsRegular) (hT₂ : T₂.IsRegular)
    (hT : h.paste.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (hd : (DualData.paste h d₁ d₂ hobj).MarksMatch) :
    ((DualData.paste h d₁ d₂ hobj).ribbons hT hd).figure.2 =
      ((d₁.ribbons hT₁ hd₁).figure.map k₁).2 ∪ ((d₂.ribbons hT₂ hd₂).figure.map k₂).2 := by
  ext ⟨w, f⟩
  simp only [BordismFigure.map, mem_union, mem_image, DualData.figure_ribbons_snd]
  constructor
  · rintro ⟨c, hf, hw⟩
    induction c using Fin.addCases with
    | left t =>
      rw [DualData.coupon_paste_left] at hf
      rw [h.plaque_paste_left] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := (isSameCoupon_comp_iff k₁
        (unitSquare.domRestrict (T₁.plaque t)) w).1 hw
      exact Or.inl ⟨(w₀, f), ⟨t, hf, hw₀⟩, rfl⟩
    | right t =>
      rw [DualData.coupon_paste_right] at hf
      rw [h.plaque_paste_right] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := (isSameCoupon_comp_iff k₂
        (unitSquare.domRestrict (T₂.plaque t)) w).1 hw
      exact Or.inr ⟨(w₀, f), ⟨t, hf, hw₀⟩, rfl⟩
  · rintro (⟨⟨w₀, f₀⟩, ⟨t, hf, hw⟩, e⟩ | ⟨⟨w₀, f₀⟩, ⟨t, hf, hw⟩, e⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨Fin.castAdd _ t, hf.trans (DualData.coupon_paste_left h d₁ d₂ hobj t).symm, ?_⟩
      rw [h.plaque_paste_left]
      exact (isSameCoupon_comp_iff k₁ (unitSquare.domRestrict (T₁.plaque t)) _).2 ⟨_, hw, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨Fin.natAdd _ t, hf.trans (DualData.coupon_paste_right h d₁ d₂ hobj t).symm, ?_⟩
      rw [h.plaque_paste_right]
      exact (isSameCoupon_comp_iff k₂ (unitSquare.domRestrict (T₂.plaque t)) _).2 ⟨_, hw, rfl⟩

/-- Away from the seam, the ribbons of a pasted system are those of the two pieces. -/
theorem DualData.figure_paste_fst (hT₁ : T₁.IsRegular) (hT₂ : T₂.IsRegular)
    (hT : h.paste.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (hd : (DualData.paste h d₁ d₂ hobj).MarksMatch)
    (hk₁ : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ x)
    (hk₂ : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ x) :
    {z ∈ ((DualData.paste h d₁ d₂ hobj).ribbons hT hd).figure.1 |
        z.1 ∉ k₁ '' (𝓡∂ (2 + 1)).boundary U₁.carrier} =
      ((d₁.ribbons hT₁ hd₁).figure.map k₁).1 ∪ ((d₂.ribbons hT₂ hd₂).figure.map k₂).1 := by
  set d := DualData.paste h d₁ d₂ hobj
  have e₁ : ∀ a : Fin T₁.card × Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
      T₁.legPoint a t ∉ (𝓡∂ (2 + 1)).boundary U₁.carrier →
      d.legTangents (CanPaste.left T₁ T₂ a) t =
        (fun z => ⟨k₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ z.1 z.2.2.1, z.2.2.2⟩) '' d₁.legTangents a t :=
    fun a t ht hx => DualData.legTangents_image d₁ d hT₁ hT (fun x _ => hk₁ x) (fun _ => rfl)
      (fun a p => h.chart_paste_left a.1 p)
      (fun a a' ha => (h.pasteMate_left a _).2 (Or.inl ⟨a', ha, rfl⟩)) h.outgoing_paste_left
      (DualData.obj_paste_left h d₁ d₂ hobj) a ht hx
  have e₂ : ∀ b : Fin T₂.card × Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
      T₂.legPoint b t ∉ (𝓡∂ (2 + 1)).boundary U₂.carrier →
      d.legTangents (CanPaste.right T₁ T₂ b) t =
        (fun z => ⟨k₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ z.1 z.2.2.1, z.2.2.2⟩) '' d₂.legTangents b t :=
    fun b t ht hx => DualData.legTangents_image d₂ d hT₂ hT (fun x _ => hk₂ x) (fun _ => rfl)
      (fun b p => h.chart_paste_right b.1 p)
      (fun b b' hb => (h.pasteMate_right b _).2 (Or.inl ⟨b', hb, rfl⟩)) h.outgoing_paste_right
      (DualData.obj_paste_right h d₁ d₂ hobj) b ht hx
  have hint : ∀ {V V' : ClosedOrientedManifold 2} {Y : BordismB V V'} {x : Y.carrier},
      x ∈ (𝓡∂ (2 + 1)).interior Y.carrier ↔ x ∉ (𝓡∂ (2 + 1)).boundary Y.carrier := by
    intro V V' Y x
    rw [← ModelWithCorners.compl_boundary]
    rfl
  ext z
  simp only [mem_ofPred_eq, BordismFigure.map, mem_union, mem_image,
    DualData.figure_ribbons_fst, hint]
  constructor
  · rintro ⟨⟨hz, c, t, ht, hzt⟩, hseam⟩
    have hpt := d.fst_of_mem_legTangents ht hzt
    rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hx : T₁.legPoint a t ∉ (𝓡∂ (2 + 1)).boundary U₁.carrier := fun hb =>
        hseam ⟨_, hb, (hpt.trans (h.legPoint_paste_left a t)).symm⟩
      rw [e₁ a t ht hx] at hzt
      obtain ⟨y, hy, rfl⟩ := hzt
      exact Or.inl ⟨y, ⟨(d₁.fst_of_mem_legTangents ht hy).symm ▸ hx, a, t, ht, hy⟩, rfl⟩
    · have hx : T₂.legPoint b t ∉ (𝓡∂ (2 + 1)).boundary U₂.carrier := fun hb => by
        rw [hpt, h.legPoint_paste_right] at hseam hz
        obtain ⟨j, hj, hm⟩ := T₂.chart_mem_boundary (leg_mem_piece b.2 ht) hb
        obtain ⟨rfl, rfl⟩ := DualModel.leg_injective ht.1 zero_le_one hm
        rw [legPoint_one, chart_inward_zero] at hseam hz
        rcases h.free₂ b hj with hB | ⟨a, ha⟩
        · exact hz (hB _)
        · exact hseam ⟨_, (h.meet _ _ (ha.2.2.2 _)).1, ha.2.2.2 _⟩
      rw [e₂ b t ht hx] at hzt
      obtain ⟨y, hy, rfl⟩ := hzt
      exact Or.inr ⟨y, ⟨(d₂.fst_of_mem_legTangents ht hy).symm ▸ hx, b, t, ht, hy⟩, rfl⟩
  · rintro (⟨y, ⟨hy, a, t, ht, hyt⟩, rfl⟩ | ⟨y, ⟨hy, b, t, ht, hyt⟩, rfl⟩)
    · have hx := d₁.fst_of_mem_legTangents ht hyt ▸ hy
      exact ⟨⟨fun hB => hy (h.mem₁ _ hB), CanPaste.left T₁ T₂ a, t, ht,
        (e₁ a t ht hx).symm ▸ mem_image_of_mem _ hyt⟩,
        fun ⟨x, hxB, hxe⟩ => hy (h.injective₁ hxe ▸ hxB)⟩
    · have hx := d₂.fst_of_mem_legTangents ht hyt ▸ hy
      exact ⟨⟨fun hB => hy (h.mem₂ _ hB), CanPaste.right T₁ T₂ b, t, ht,
        (e₂ b t ht hx).symm ▸ mem_image_of_mem _ hyt⟩,
        fun ⟨x, _, hxe⟩ => hy (h.meet _ _ hxe).2.1⟩

end Figures

section Composite

variable [RightRigidCategory C] {S₀ S₁ S₂ : DecoratedSurface C}
  {U₁ : BordismB S₀.surface S₁.surface} {U₂ : BordismB S₁.surface S₂.surface}
  {X : BordismB S₀.surface S₂.surface}
  {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
  {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}
  {k₁ : C(U₁.carrier, X.carrier)} {k₂ : C(U₂.carrier, X.carrier)}

variable (h : CanPaste T₁ T₂ k₁ k₂ ((𝓡∂ (2 + 1)).boundary X.carrier))
  (d₁ : T₁.DualData C) (d₂ : T₂.DualData C)
  (hobj : ∀ a b, IsSeamPair T₁ T₂ k₁ k₂ a b → d₁.obj a = d₂.obj b)

/-- **The decorated cobordism of a pasted system is a composite** of those of the pieces. -/
theorem DualData.isGluing_paste (hg : BordismB.IsGluing U₁ U₂ X k₁ k₂) (hT₁ : T₁.IsRegular)
    (hT₂ : T₂.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (G₁ : CobordismGraph (S := S₀) (S' := S₁) U₁) (G₂ : CobordismGraph (S := S₁) (S' := S₂) U₂)
    (G : CobordismGraph (S := S₀) (S' := S₂) X)
    (hG₁ : G₁.figure = (d₁.ribbons hT₁ hd₁).figure ∧ G₁.support = (d₁.ribbons hT₁ hd₁).points)
    (hG₂ : G₂.figure = (d₂.ribbons hT₂ hd₂).figure ∧ G₂.support = (d₂.ribbons hT₂ hd₂).points)
    (hG : G.figure = ((DualData.paste h d₁ d₂ hobj).ribbons (h.isRegular_of_isGluing hg hT₁ hT₂)
        (DualData.marksMatch_paste h d₁ d₂ hobj hg hT₁ hT₂ hd₁ hd₂)).figure ∧
      G.support = ((DualData.paste h d₁ d₂ hobj).ribbons (h.isRegular_of_isGluing hg hT₁ hT₂)
        (DualData.marksMatch_paste h d₁ d₂ hobj hg hT₁ hT₂ hd₁ hd₂)).points)
    {n₁ n₂ n : ℤ} {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S₁.surface.carrier ℝ 1)}
    (hβ : S₁.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hn : n = n₁ + n₂ - β.maslovIndexB (U₁.pushLagrangian S₀.lagrangian) S₁.lagrangian
      (U₂.pullLagrangian S₂.lagrangian)) :
    DecoratedCobordism.IsGluing ⟨U₁, G₁, n₁⟩ ⟨U₂, G₂, n₂⟩ ⟨X, G, n⟩ := by
  refine ⟨k₁, k₂, hg, ?_, ?_, ?_, β, hβ, hn⟩
  · rw [hG.2, hG₁.2, hG₂.2]
    exact DualData.points_paste h d₁ d₂ hobj hT₁ hT₂ _ hd₁ hd₂ _
  · rw [hG.1, hG₁.1, hG₂.1, ← DualData.figure_paste_fst h d₁ d₂ hobj hT₁ hT₂
      (h.isRegular_of_isGluing hg hT₁ hT₂) hd₁ hd₂
      (DualData.marksMatch_paste h d₁ d₂ hobj hg hT₁ hT₂ hd₁ hd₂)
      (fun x => hg.contMDiff_left.mdifferentiable (by simp) x)
      (fun x => hg.contMDiff_right.mdifferentiable (by simp) x)]
    refine Set.ext fun z => and_congr_right fun hz => ?_
    have hi := (DualData.figure_ribbons_fst _ _ _ z).1 hz
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact ⟨U₁.outEnd y, (Set.ext_iff.1 U₁.boundary_eq _).2
        (Or.inr ((mem_outSeam_iff U₁ _).2 ⟨y, rfl⟩)), hy⟩
    · rintro ⟨x, hx, hxz⟩
      have hns : k₁ x ∉ (𝓡∂ (2 + 1)).boundary X.carrier := fun hb => by
        rw [hxz] at hb
        have h' := hi.1
        rw [← ModelWithCorners.compl_boundary] at h'
        exact h' hb
      obtain ⟨y, hy⟩ := (mem_outSeam_iff U₁ _).1
        (of_not_not fun hn => hns ((hg.left_mem_boundary_iff x).2 ⟨hx, hn⟩))
      exact ⟨y, by rw [← hxz, hy]; rfl⟩
  · rw [hG.1, hG₁.1, hG₂.1]
    exact DualData.figure_paste_snd h d₁ d₂ hobj hT₁ hT₂ _ hd₁ hd₂ _

end Composite

end TetraSystem

end DefectTQFT

end
