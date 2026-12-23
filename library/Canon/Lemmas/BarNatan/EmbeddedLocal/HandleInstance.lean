/-
The dotted cobordisms between two smoothings are a handle theory.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.AvoidingLine
import Canon.Lemmas.BarNatan.EmbeddedLocal.DotDegree
import Canon.Lemmas.BarNatan.EmbeddedLocal.HandleEnd
import Canon.Lemmas.BarNatan.EmbeddedLocal.HandleTheory
import Canon.Lemmas.BarNatan.EmbeddedLocal.OneDot
import Canon.Lemmas.BarNatan.EmbeddedLocal.SphereDots

/-!
# The handle theory of embedded cobordisms

Fix a point `b` of a curve at one end of the solid cylinder, and let a dot on a cobordism stand for
a tube from its place to the component of `b`.  Then the dotted cobordisms between two smoothings
have classes in `Cob³/l`, which are a handle theory.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsHandle`: an operator that puts a handle on the component of `b`.
* `RefinedNotions.EmbeddedLocal.handleTheory`: the handle theory.
-/

open Set Function Manifold CategoryTheory FurtherNotions.AnnularCobordism AlgebraicTopology
open BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open ComparisonTheorems.WehrliEmbedded hiding curve

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U P : Set (ℂ × ℝ)} {e f : ℂ × ℝ → ℂ × ℝ} {b : ℂ × ℝ} {m n : ℕ}

/-- **A neck is a tube between two planes.** -/
theorem exists_tubeWindow (he : IsWindow Ω e) (heU : e ⁻¹' U = caps) :
    ∃ g, IsWindow Ω g ∧ range g ⊆ range e ∧ g ⁻¹' U = planes 2 ∧ g (1, 0) = e (0, -1 / 4) ∧
      g (lastPoint 1) = e (0, 1 / 4) ∧
        IsotopicIn (range e) (implant e U neck) (implant g U (tubedPlanes 2 0)) := by
  have hax : ∀ x : ℝ, (e ∘ capsWindow) (x, 0) = e (0, (2 * x - 3) / 4) := fun x => by
    rw [comp_apply, capsWindow_ofReal]
  refine ⟨e ∘ capsWindow, ComparisonTheorems.WehrliEmbedded.isWindow_comp isWindow_capsWindow isOpen_univ
    he.contDiff.contDiffOn he.injective.injOn (fun q _ => he.bijective_fderiv q)
    fun q _ => he.range_subset ⟨q, rfl⟩, range_comp_subset_range _ _, ?_, ?_, ?_, ?_⟩
  · rw [preimage_comp, heU]
    ext q
    rw [mem_preimage, capsWindow_mem_caps_iff, planes, mem_ofPred_eq, Fin.exists_fin_two]
    norm_num
  · have h1 := hax 1
    push_cast at h1
    rw [h1]
    norm_num
  · rw [lastPoint, hax]
    norm_num
  · have h1 := IsotopicIn.implant (U := U) { he with range_subset := Subset.rfl }
      isotopicIn_neck_tube
    rwa [← heU, ← implant_comp he.injective isWindow_capsWindow.injective,
      ← tubedPlanes_two_zero] at h1

variable {B : Set ℂ} {S S' : EmbeddedCob3 B}

/-- The operator `η` puts a handle on the component of the point `b`, which lies on all cobordisms
from the smoothing `S` to the smoothing `S'`. -/
structure IsHandle (S S' : EmbeddedCob3 B) (b : ℂ × ℝ)
    (η : (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') →+ (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S')) :
    Prop where
  norm_base : ‖b.1‖ < 1
  notMem : b ∉ interior solidCylinder
  base_mem : ∀ {U}, IsEmbedded S S' U → b ∈ U
  apply_eq : ∀ {U : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}, IsEmbedded S S' U →
    IsWindow (interior solidCylinder) e → (∀ q, e q ∈ U ↔ q.2 = 0) →
      e 0 ∈ connectedComponentIn U b →
        η (embeddedCls S S' U) = embeddedCls S S' (implant e U handle)

theorem convex_interior_solidCylinder : Convex ℝ (interior solidCylinder) := by
  rw [interior_solidCylinder]
  exact (convex_ball 0 1).prod (convex_Ioo 0 1)

theorem IsEmbedded.isPreconnected_component (hU : IsEmbedded S S' U) {x : ℂ × ℝ} (hx : x ∈ U) :
    IsPreconnected (connectedComponentIn U x ∩ interior solidCylinder) :=
  isPreconnected_component_inter_interior hU.1.2.2.2.2.1 hU.1.2.2.1 hU.1.2.2.2.1 hx

namespace IsHandle

variable {η : (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') →+
  (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S')}

/-- On each cobordism there is a window for the handle on the component of `b`. -/
theorem exists_window (h : IsHandle S S' b η) (hU : IsEmbedded S S' U) :
    ∃ e, IsWindow (interior solidCylinder) e ∧ (∀ q, e q ∈ U ↔ q.2 = 0) ∧
      e 0 ∈ connectedComponentIn U b := by
  obtain ⟨a, hab, ha⟩ := exists_mem_interior ⟨U, ∅, hU.1, hU.2, finite_empty, empty_subset _⟩
    (h.base_mem hU) h.norm_base
  have haU := connectedComponentIn_subset _ _ hab
  obtain ⟨e, he, he0, heU⟩ := exists_planeWindow ((tubeTheory S S').isSurfaceAt hU a ⟨haU, ha⟩) haU
    isOpen_interior ha
  exact ⟨e, he, heU, he0 ▸ hab⟩

theorem hasLines (h : IsHandle S S' b η) : HasLines (tubeTheory S S') b :=
  EmbeddedLocal.hasLines convex_interior_solidCylinder fun U hU => by
    obtain ⟨e, he, -, he0⟩ := h.exists_window hU
    exact ⟨e 0, he0, he.range_subset ⟨0, rfl⟩⟩

theorem hasDot : HasDot (tubeTheory S S') b :=
  EmbeddedLocal.hasDot convex_interior_solidCylinder fun _ _ hU => hU.isPreconnected_component

theorem hasHandle (h : IsHandle S S' b η) : HasHandle (tubeTheory S S') b η := by
  intro U m f hU hf hfb
  obtain ⟨e, he, heU, he0⟩ := h.exists_window hU
  rw [hf.expand_eq convex_interior_solidCylinder hU (hU.isPreconnected_component (h.base_mem hU))
    hfb he heU he0]
  exact (h.apply_eq hU he heU he0).symm

theorem hasTube (h : IsHandle S S' b η) : HasTube (tubeTheory S S') b η := by
  intro U m m' e f f' hU he heU hf hfe hf' hfe'
  obtain ⟨g, hg, hgU, hg0⟩ := h.exists_window hU
  rw [← cls_implant_tubedPlanes_add convex_interior_solidCylinder hU
    (hU.isPreconnected_component (h.base_mem hU)) he heU hf hfe hf' hfe' hg hgU hg0]
  exact congrArg _ (h.apply_eq hU hg hgU hg0)

theorem isInvariant_and_isExpanded (h : IsHandle S S' b η) (n : ℕ) :
    IsInvariant (tubeTheory S S') b n ∧ IsExpanded (tubeTheory S S') b n :=
  EmbeddedLocal.isInvariant_and_isExpanded h.hasLines hasDot h.notMem n

end IsHandle

theorem isDotted (W : DecoratedCobordism B (curve S') (curve S)) :
    IsDotted (tubeTheory S S') W.surface W.dots W.dots.ncard :=
  ⟨⟨W.isCobordism, W.isVertical⟩, W.dots_subset, W.finite_dots, rfl⟩

/-- The class of a dotted cobordism.  A dot stands for a tube to the component of `b`. -/
def dottedCls (b : ℂ × ℝ) (W : DecoratedCobordism B (curve S') (curve S)) :
    EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S' :=
  dotCls (tubeTheory S S') b W.dots.ncard W.surface W.dots

theorem dottedCls_of_dots_eq_empty {W : DecoratedCobordism B (curve S') (curve S)}
    (hW : W.dots = ∅) : dottedCls b W = embeddedCls S S' W.surface := by
  rw [dottedCls, hW, ncard_empty]
  rfl

variable {η : (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') →+
  (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S')}

/-- **A neck may be cut.** -/
theorem dottedCls_add_of_neck (h : IsHandle S S' b η)
    {W W₀ W₁ W₂ : DecoratedCobordism B (curve S') (curve S)} {p q : ℂ × ℝ}
    (he : IsWindow (interior solidCylinder) e) (hp : 0 < p.2) (hq : q.2 < 0)
    (hW : W.LooksLike e neck ∅) (hW₀ : W₀.LooksLike e caps ∅) (hW₁ : W₁.LooksLike e caps {p})
    (hW₂ : W₂.LooksLike e caps {q}) (h₀ : W.AgreeOff W₀ e) (h₁ : W.AgreeOff W₁ e)
    (h₂ : W.AgreeOff W₂ e) :
    dottedCls b W + η (dottedCls b W₀) = dottedCls b W₁ + dottedCls b W₂ := by
  have hs : W.surface = implant e W₀.surface neck := by
    rw [implant, ← h₀.1, ← hW.1, image_preimage_eq_inter_range, sdiff_union_inter]
  have hd : W.dots = W₀.dots := eq_of_preimage_eq (hW.2.trans hW₀.2.symm) h₀.2
  have hdis : Disjoint W₀.dots (range e) := by
    rw [disjoint_left]
    rintro _ hx ⟨x, rfl⟩
    exact (hW₀.2.subset hx : x ∈ (∅ : Set (ℂ × ℝ)))
  obtain ⟨g, hg, hge, hgU, hg1, hg2, Θ, hΘ, hΘU⟩ := exists_tubeWindow he hW₀.1
  have hD := isDotted W₀
  have hi := fun n => (h.isInvariant_and_isExpanded n).1
  -- a dot moves to the middle of its cap
  have key : ∀ {W' : DecoratedCobordism B (curve S') (curve S)} {p p' : ℂ × ℝ} {T : Set (ℂ × ℝ)},
      W'.LooksLike e caps {p} → W.AgreeOff W' e → IsPreconnected (caps ∩ T) → p ∈ T →
        p' ∈ caps ∩ T → dottedCls b W' = dotCls (tubeTheory S S') b (W₀.dots.ncard + 1) W₀.surface
          (insert (e p') W₀.dots) := by
    intro W' p p' T hW' h' hT hp hp'
    have hs' : W'.surface = W₀.surface :=
      eq_of_preimage_eq (hW'.1.trans hW₀.1.symm) (h'.1.symm.trans h₀.1)
    have hd' : W'.dots = insert (e p) W₀.dots :=
      eq_insert_of_preimage_eq he.injective hW₀.2 hW'.2 (h₀.2.symm.trans h'.2)
    have hpc : p ∈ caps := by
      have h1 : e p ∈ W'.dots := hd' ▸ mem_insert _ _
      exact hW'.1.subset (W'.dots_subset h1).1
    rw [dottedCls, hs', hd', ncard_insert_of_notMem (disjoint_right.1 hdis ⟨p, rfl⟩) W₀.finite_dots]
    have h3 : ∀ x ∈ caps, IsDotted (tubeTheory S S') W₀.surface (insert (e x) W₀.dots)
        (W₀.dots.ncard + 1) := fun x hx => hD.insert
      ⟨hW₀.1.superset hx, he.range_subset ⟨x, rfl⟩⟩ (disjoint_right.1 hdis ⟨x, rfl⟩)
    refine dotCls_insert_eq h.hasLines IsHandle.hasDot h.notMem (h3 p hpc) (h3 p' hp'.1)
      (disjoint_right.1 hdis ⟨p, rfl⟩) (disjoint_right.1 hdis ⟨p', rfl⟩)
      ((hT.image e he.contDiff.continuous.continuousOn).subset_connectedComponentIn
        ⟨p, ⟨hpc, hp⟩, rfl⟩ ?_ ⟨p', hp', rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact hW₀.1.superset hx.1
  have hcap : ∀ t : ℝ, t ^ 2 = 1 / 16 → ((0 : ℂ), t) ∈ caps := fun t ht => by
    rw [caps, mem_ofPred_eq, capProfile_of_le (by rw [ht]; norm_num), ht]
    norm_num
  have h3 := dotCls_tube_add h.hasTube h.hasLines IsHandle.hasDot h.notMem hD hg hgU
    (hdis.mono_right hge)
  rw [key hW₁ h₁ isConnected_upperCap.isPreconnected hp (p' := (0, 1 / 4))
      ⟨hcap _ (by norm_num), show (0 : ℝ) < 1 / 4 by norm_num⟩,
    key hW₂ h₂ isConnected_lowerCap.isPreconnected hq (p' := (0, -1 / 4))
      ⟨hcap _ (by norm_num), show (-1 / 4 : ℝ) < 0 by norm_num⟩, ← hg1, ← hg2,
    add_comm (dotCls _ _ _ _ _), ← h3, dottedCls, hs, hd]
  congr 1
  have hT : IsLineModel 1 (tubedPlanes 2 0) := Or.inl ⟨0, one_pos, rfl⟩
  exact hi _ (hs ▸ hd ▸ isDotted W) (hT.isSurface_implant _ hD.isSurface hg hgU)
    (hΘ.mono he.range_subset) hΘU (apply_mem_iff_of_disjoint hΘ hdis 1)

/-- **The handle theory of embedded cobordisms.** -/
def handleTheory (h : IsHandle S S' b η) :
    HandleTheory B (curve S') (curve S) (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') where
  cls := dottedCls b
  handle := η
  base := b
  norm_base := h.norm_base
  base_mem W := h.base_mem ⟨W.isCobordism, W.isVertical⟩
  cls_eq_of_isotopy {W W' Θ} hΘ hs hd := by
    have hi := (hΘ.bijective 1).1
    have hn : W'.dots.ncard = W.dots.ncard := by rw [← hd, ncard_image_of_injective _ hi]
    rw [dottedCls, dottedCls, hn]
    exact (h.isInvariant_and_isExpanded _).1 (isDotted W) (isDotted W').isSurface hΘ
      (fun x => by rw [← hs, hi.mem_set_image]) fun x => by rw [← hd, hi.mem_set_image]
  cls_eq_of_boundaryIsotopic {W W'} hW hW' hWW := by
    rw [dottedCls_of_dots_eq_empty hW, dottedCls_of_dots_eq_empty hW',
      embeddedCls_eq (isDotted W).isSurface, embeddedCls_eq (isDotted W').isSurface]
    exact congrArg EmbeddedCob3l.homMk (Quotient.sound hWW)
  cls_add_handle_of_neck := dottedCls_add_of_neck h
  cls_eq_zero_of_sphere {W e} he hW := dotCls_eq_zero_of_sphere h.hasLines IsHandle.hasDot h.notMem
    convex_interior_solidCylinder.isPreconnected (isDotted W) he hW.1 hW.2
  cls_eq_of_dottedSphere {W W' e p} he hW hW' hWW := by
    have hs : W.surface \ range e = W'.surface :=
      hWW.1.trans (preimage_eq_empty_iff.1 hW'.1).sdiff_eq_left
    have hd : W.dots \ range e = W'.dots :=
      hWW.2.trans (preimage_eq_empty_iff.1 hW'.2).sdiff_eq_left
    have hn : W.dots.ncard = (W.dots \ range e).ncard + 1 := by
      rw [ncard_dots_eq he.injective hW.2, ncard_singleton]
    rw [dottedCls, dottedCls, hn, ← hs, ← hd]
    exact dotCls_eq_of_dottedSphere h.hasTube h.hasLines IsHandle.hasDot h.notMem
      convex_interior_solidCylinder.isPreconnected (hn ▸ isDotted W) he hW.1 hW.2
  cls_eq_handle_of_base {W W' p} hs hd hp hpb := by
    have hn : W.dots.ncard = W'.dots.ncard + 1 := by
      rw [hd, ncard_insert_of_notMem hp W'.finite_dots]
    have hW := isDotted W
    rw [hn, hd] at hW
    rw [dottedCls, dottedCls, hn, hd, ← hs]
    exact dotCls_insert h.hasHandle h.hasLines IsHandle.hasDot h.notMem hW hp hpb
  cls_mem_closure W := by
    refine AddSubgroup.closure_mono ?_ (dotCls_mem_closure h.hasLines IsHandle.hasDot h.notMem
      (fun U hU => Underlying.exists_isHomologyFinite_of_isNeatSurface hU.1.2.2.2.2.1 hU.1.2.2.1
        hU.1.2.2.2.1) (isDotted W))
    rintro v ⟨U, hU, h1, rfl⟩
    exact ⟨⟨U, ∅, hU.1, hU.2, finite_empty, empty_subset _⟩, rfl, by simp [degree, h1],
      dottedCls_of_dots_eq_empty rfl⟩
  cls_eq_zero_of_hasSphereComponent {W} hW hs := by
    rw [dottedCls_of_dots_eq_empty hW, embeddedCls_eq_zero (isDotted W).isSurface hs]

end RefinedNotions.EmbeddedLocal
