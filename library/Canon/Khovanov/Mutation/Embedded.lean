/-
Wehrli's category of decorated cobordisms embedded in the cylinder over a disc.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Alexander
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Glue
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Rescale
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# Wehrli's category of decorated cobordisms

Let `P` be a finite set of points of the unit circle.  The objects of the category are the compact
curves in the closed unit disc that are properly embedded with boundary `P`.  A decorated cobordism
from the curve `O₁` to the curve `O₂` is a compact surface in the solid cylinder over the disc, with
bottom `O₁`, with top `O₂` and with the vertical segments over `P` on the side wall, together with
finitely many dots inside the surface.  A morphism is a linear combination over `𝔽₂` of isotopy
classes of decorated cobordisms, modulo three relations that hold in every small ball:

* a surface with a split sphere without dots is zero,
* a split sphere with exactly one dot may be left out,
* a neck may be cut: a surface is the sum of the two surfaces in which a tube without dots is
  replaced by two discs, one of the two discs carrying a dot.

Morphisms are composed by stacking: the second one is put on top of the first one.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.DecoratedCobordism P O₁ O₂`: the decorated cobordisms.
* `ComparisonTheorems.WehrliEmbedded.DecoratedCobordism.Isotopic`: isotopy with the boundary fixed.
* `ComparisonTheorems.WehrliEmbedded.localGen`: the three local relations.
* `ComparisonTheorems.WehrliEmbedded.EmbeddedCobEll P`: the category, with `EmbeddedCobEll.of`,
  `EmbeddedCobEll.curve` and `EmbeddedCobEll.homMk`.

## Main results

* `EmbeddedCobEll.homMk_eq_of_isotopic`, `EmbeddedCobEll.homMk_comp`, `EmbeddedCobEll.homMk_id`.
* `EmbeddedCobEll.homMk_eq_zero`, `EmbeddedCobEll.homMk_eq_of_sphere`,
  `EmbeddedCobEll.homMk_eq_add`: the three relations.
* `EmbeddedCobEll.mem_span_homMk`: every morphism is a combination of decorated cobordisms.

## Implementation notes

Curves and surfaces are those of `Canon.BarNatan.CylinderCobordism`: smooth subsets of the disc and
of the solid cylinder, transverse to the boundary.  As for `BarNatan.EmbeddedCob3`, the surfaces are
vertical near the two discs, so that a stack is a smooth surface.  The isotopies fix every point of
the boundary of the cylinder.  They are only continuous; so two of them can be stacked, and one
homeomorphism that fixes the boundary is enough to give an isotopy.

The relations are the smallest ones: no relation moves a dot, and two dots on a component are not
set to zero.
-/

open Set Metric CategoryTheory BarNatan
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 FurtherNotions.AnnularCobordism

/-- A **decorated cobordism** from the curve `O₁` to the curve `O₂`, both properly embedded in the
closed unit disc with boundary `P`: a compact surface, without an orientation and not necessarily
connected, properly embedded in the solid cylinder over the disc, which meets the bottom disc in
`O₁`, the top disc in `O₂` and the side wall in the vertical segments over the points of `P`,
together with finitely many points inside the surface, the dots.

See more: wehrli-mutation-invariance-khovanov p.5
Convention: `U` is the closed unit disc of `ℂ`; surfaces are smooth, transverse to the boundary of the cylinder and vertical near its two discs, which every surface is after a small isotopy. -/
@[ext]
structure DecoratedCobordism (P O₁ O₂ : Set ℂ) where
  /-- The points of the surface. -/
  surface : Set (ℂ × ℝ)
  /-- The dots. -/
  dots : Set (ℂ × ℝ)
  isCobordism : IsCobordism P O₁ O₂ surface
  isVertical : IsVertical surface
  finite_dots : dots.Finite
  dots_subset : dots ⊆ surface ∩ interior solidCylinder

variable {P O₁ O₂ O₃ O₄ : Set ℂ}

/-- The inside of the solid cylinder: the points `(z, t)` with `‖z‖ < 1` and `0 < t < 1`. -/
theorem interior_solidCylinder : interior solidCylinder = ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [solidCylinder, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]

namespace DecoratedCobordism

/-- The surface of a decorated cobordism lies in the solid cylinder. -/
theorem surface_subset (X : DecoratedCobordism P O₁ O₂) : X.surface ⊆ solidCylinder :=
  X.isCobordism.2.2.2.1

/-- The dots of a decorated cobordism are points of its surface. -/
theorem dots_subset_surface (X : DecoratedCobordism P O₁ O₂) : X.dots ⊆ X.surface :=
  fun _ hp => (X.dots_subset hp).1

/-- The decorated cobordisms `X` and `Y` are isotopic: there is a continuous family `H s`, for
`s` in `[0, 1]`, of homeomorphisms of the solid cylinder, each of which fixes every point of its
boundary, such that `H 0` is the identity and `H 1` carries the surface and the dots of `X` to those
of `Y`. -/
def Isotopic (X Y : DecoratedCobordism P O₁ O₂) : Prop :=
  ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ,
    ContinuousOn (fun x : ℝ × ℂ × ℝ => H x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, BijOn (H s) solidCylinder solidCylinder ∧
      ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → H s p = p) ∧
    (∀ p ∈ solidCylinder, H 0 p = p) ∧ H 1 '' X.surface = Y.surface ∧ H 1 '' X.dots = Y.dots

/-- Every decorated cobordism is isotopic to itself. -/
theorem Isotopic.refl (X : DecoratedCobordism P O₁ O₂) : X.Isotopic X :=
  ⟨fun _ p => p, continuousOn_snd, fun _ _ => ⟨bijOn_id _, fun _ _ _ => rfl⟩, fun _ _ => rfl,
    image_id' _, image_id' _⟩

/-- If `X` is isotopic to `Y`, then `Y` is isotopic to `X`. -/
theorem Isotopic.symm {X Y : DecoratedCobordism P O₁ O₂} (h : X.Isotopic Y) : Y.Isotopic X := by
  obtain ⟨H, hH, hs, h0, h1, h2⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sub : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  have hb := (hs 1 one).1
  set G := Function.invFunOn (H 1) solidCylinder
  have hinv : InvOn G (H 1) solidCylinder solidCylinder := hb.invOn_invFunOn
  have hGm : MapsTo G solidCylinder solidCylinder := hb.surjOn.mapsTo_invFunOn
  have hGc : ContinuousOn G solidCylinder := by
    have hc : ContinuousOn (H 1) solidCylinder :=
      hH.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop) fun p hp => ⟨one, hp⟩
    have := Jordan.continuousOn_invFunOn isCompact_solidCylinder hc hb.injOn
    rwa [hb.image_eq] at this
  have hset : ∀ {A B : Set (ℂ × ℝ)}, A ⊆ solidCylinder → H 1 '' A = B →
      (fun p => H (1 - 1) (G p)) '' B = A := by
    rintro A _ hA rfl
    rw [image_image]
    conv_rhs => rw [← image_id' A]
    refine image_congr fun p hp => ?_
    rw [hinv.1 (hA hp), sub_self, h0 p (hA hp)]
  refine ⟨fun s p => H (1 - s) (G p), ?_, fun s hs' => ⟨?_, fun p hp hp' => ?_⟩, fun p hp => ?_,
    hset X.surface_subset h1, hset (X.dots_subset_surface.trans X.surface_subset) h2⟩
  · exact hH.comp (f := fun x : ℝ × ℂ × ℝ => (1 - x.1, G x.2))
      ((by fun_prop : ContinuousOn (fun x : ℝ × ℂ × ℝ => 1 - x.1) _).prodMk
        (hGc.comp continuousOn_snd fun x hx => hx.2)) fun x hx => ⟨sub _ hx.1, hGm hx.2⟩
  · exact (hs _ (sub s hs')).1.comp (hinv.symm.bijOn hGm hb.mapsTo)
  · have hp1 : G p = p := by
      conv_lhs => rw [← (hs 1 one).2 p hp hp']
      exact hinv.1 hp
    show H (1 - s) (G p) = p
    rw [hp1]
    exact (hs _ (sub s hs')).2 p hp hp'
  · show H (1 - 0) (G p) = p
    rw [sub_zero]
    exact hinv.2 hp

/-- If `X` is isotopic to `Y` and `Y` is isotopic to `Z`, then `X` is isotopic to `Z`. -/
theorem Isotopic.trans {X Y Z : DecoratedCobordism P O₁ O₂} (h : X.Isotopic Y)
    (h' : Y.Isotopic Z) : X.Isotopic Z := by
  obtain ⟨H, hH, hs, h0, h1, h2⟩ := h
  obtain ⟨H', hH', hs', h0', h1', h2'⟩ := h'
  refine ⟨fun s p => H' s (H s p), ?_, fun s hs₁ => ⟨(hs' s hs₁).1.comp (hs s hs₁).1,
    fun p hp hp' => ?_⟩, fun p hp => ?_, ?_, ?_⟩
  · exact hH'.comp (f := fun x : ℝ × ℂ × ℝ => (x.1, H x.1 x.2)) (continuousOn_fst.prodMk hH)
      fun x hx => ⟨hx.1, (hs _ hx.1).1.mapsTo hx.2⟩
  · show H' s (H s p) = p
    rw [(hs s hs₁).2 p hp hp', (hs' s hs₁).2 p hp hp']
  · show H' 0 (H 0 p) = p
    rw [h0 p hp, h0' p hp]
  · rw [← h1', ← h1, image_image]
  · rw [← h2', ← h2, image_image]

/-- The relation of isotopy on the decorated cobordisms from `O₁` to `O₂`. -/
instance setoid (P O₁ O₂ : Set ℂ) : Setoid (DecoratedCobordism P O₁ O₂) where
  r := Isotopic
  iseqv := ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- The decorated cobordism `Y` stacked on top of the decorated cobordism `X`. -/
def comp (X : DecoratedCobordism P O₁ O₂) (Y : DecoratedCobordism P O₂ O₃) :
    DecoratedCobordism P O₁ O₃ where
  surface := stack Y.surface X.surface
  dots := stack Y.dots X.dots
  isCobordism := isCobordism_stack Y.isCobordism Y.isVertical X.isCobordism X.isVertical
  isVertical := isVertical_stack Y.surface_subset X.surface_subset Y.isVertical X.isVertical
  finite_dots := by
    rw [stack_eq_union]
    exact (X.finite_dots.image _).union (Y.finite_dots.image _)
  dots_subset := by
    rintro p (hp | hp)
    · have h := X.dots_subset hp
      rw [interior_solidCylinder] at h ⊢
      refine ⟨Or.inl h.1, h.2.1, ?_, ?_⟩
      · have := h.2.2.1
        show 0 < p.2
        linarith
      · have := h.2.2.2
        show p.2 < 1
        linarith
    · have h := Y.dots_subset hp
      rw [interior_solidCylinder] at h ⊢
      refine ⟨Or.inr h.1, h.2.1, ?_, ?_⟩
      · have := h.2.2.1
        show 0 < p.2
        linarith
      · have := h.2.2.2
        show p.2 < 1
        linarith

/-- The curtain over a curve, without dots. -/
def id (h : IsSmoothing P O₁) : DecoratedCobordism P O₁ O₁ where
  surface := curtain O₁
  dots := ∅
  isCobordism := isCobordism_curtain h
  isVertical := isVertical_curtain O₁
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- Stacking respects isotopy. -/
theorem Isotopic.comp {X X' : DecoratedCobordism P O₁ O₂} {Y Y' : DecoratedCobordism P O₂ O₃}
    (h : X.Isotopic X') (h' : Y.Isotopic Y') : (X.comp Y).Isotopic (X'.comp Y') := by
  obtain ⟨H, hH, hs, h0, h1, h2⟩ := h
  obtain ⟨H', hH', hs', h0', h1', h2'⟩ := h'
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → H s p = p :=
    fun s hs₁ p hp hp' => (hs s hs₁).2 p hp (Or.inr hp')
  have hd' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → H' s p = p :=
    fun s hs₁ p hp hp' => (hs' s hs₁).2 p hp (Or.inr hp')
  refine ⟨fun s => CylinderGlue.glue (H' s) (H s), continuousOn_glue hH' hH hd' hd,
    fun s hs₁ => ⟨bijOn_glue (hs' s hs₁).1 (hs s hs₁).1 (hd' s hs₁) (hd s hs₁),
      fun p hp => glue_eq_self hp (hs' s hs₁).2 (hs s hs₁).2⟩, fun p hp => ?_, ?_, ?_⟩
  · show CylinderGlue.glue (H' 0) (H 0) p = p
    rcases le_or_gt p.2 (1 / 2) with h | h
    · rw [CylinderGlue.glue_of_le h, h0 _ (CylinderGlue.lower_mem hp h)]
      exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
    · rw [CylinderGlue.glue_of_gt h, h0' _ (CylinderGlue.upper_mem hp h.le)]
      exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)
  · show CylinderGlue.glue (H' 1) (H 1) '' stack Y.surface X.surface =
      stack Y'.surface X'.surface
    rw [← h1, ← h1']
    exact glue_image (hd' 1 one) (hd 1 one) Y.surface_subset X.surface_subset
  · show CylinderGlue.glue (H' 1) (H 1) '' stack Y.dots X.dots = stack Y'.dots X'.dots
    rw [← h2, ← h2']
    exact glue_image (hd' 1 one) (hd 1 one) (Y.dots_subset_surface.trans Y.surface_subset)
      (X.dots_subset_surface.trans X.surface_subset)

/-- A homeomorphism of the solid cylinder that fixes its boundary carries a decorated cobordism to
an isotopic one. -/
theorem isotopic_of_bijOn {X Y : DecoratedCobordism P O₁ O₂} {h : ℂ × ℝ → ℂ × ℝ}
    (hc : ContinuousOn h solidCylinder) (hb : BijOn h solidCylinder solidCylinder)
    (hf : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → h p = p)
    (hs : h '' X.surface = Y.surface) (hd : h '' X.dots = Y.dots) : X.Isotopic Y := by
  obtain ⟨H, hH, hs', h0, h1⟩ := exists_family_of_bijOn hc hb hf
  exact ⟨H, hH, hs', h0, (image_congr fun p hp => h1 p (X.surface_subset hp)).trans hs,
    (image_congr fun p hp => h1 p (X.surface_subset (X.dots_subset_surface hp))).trans hd⟩

/-- Decorated cobordisms that differ by a vertical rescaling of the cylinder are isotopic. -/
theorem isotopic_of_rescale {X Y : DecoratedCobordism P O₁ O₂} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ' : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hs : ∀ (z : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ((z, t) ∈ X.surface ↔ (z, φ t) ∈ Y.surface))
    (hd : ∀ (z : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ((z, t) ∈ X.dots ↔ (z, φ t) ∈ Y.dots)) :
    X.Isotopic Y := by
  have hin : ∀ p ∈ Y.dots, ‖p.1‖ < 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := fun p hp => by
    have := (Y.dots_subset hp).2
    rw [interior_solidCylinder] at this
    exact ⟨mem_ball_zero_iff.1 this.1, this.2.1.le, this.2.2.le⟩
  obtain ⟨h, hc, hb, hf, hC, hD⟩ := exists_bijOn_rescale Y.isCobordism Y.finite_dots hin
    hφ.continuousOn (hφ'.strictMonoOn _) h0 h1
  refine (isotopic_of_bijOn hc hb hf (hC.trans ?_) (hD.trans ?_)).symm <;> ext p <;>
    constructor
  · exact fun hp => (hs p.1 p.2 hp.1).2 hp.2
  · exact fun hp => ⟨(mem_solidCylinder'.1 (X.surface_subset hp)).2,
      (hs p.1 p.2 (mem_solidCylinder'.1 (X.surface_subset hp)).2).1 hp⟩
  · exact fun hp => (hd p.1 p.2 hp.1).2 hp.2
  · exact fun hp => ⟨(mem_solidCylinder'.1 (X.surface_subset (X.dots_subset_surface hp))).2,
      (hd p.1 p.2 (mem_solidCylinder'.1 (X.surface_subset (X.dots_subset_surface hp))).2).1 hp⟩

/-- Near the bottom and the top disc there are no dots, and the surface is a product. -/
theorem exists_levels (X : DecoratedCobordism P O₁ O₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ (z : ℂ) (t : ℝ), 0 ≤ t → t ≤ ε → ((z, t) ∈ X.surface ↔ z ∈ O₁)) ∧
      (∀ (z : ℂ) (t : ℝ), 1 - ε ≤ t → t ≤ 1 → ((z, t) ∈ X.surface ↔ z ∈ O₂)) ∧
      ∀ p ∈ X.dots, ε < p.2 ∧ p.2 < 1 - ε := by
  obtain ⟨η, hη, -, hbot, htop⟩ := EmbeddedCob3.exists_levels X.isCobordism X.isVertical
  have hlt : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun h =>
    nhdsWithin_le_nhds (eventually_lt_nhds h)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ X.dots, ε < p.2 ∧ p.2 < 1 - ε := by
    refine (Filter.eventually_all_finite X.finite_dots).2 fun p hp => ?_
    have h := (X.dots_subset hp).2
    rw [interior_solidCylinder] at h
    filter_upwards [hlt h.2.1, hlt (sub_pos.2 h.2.2)] with ε h1 h2
    exact ⟨h1, by linarith⟩
  obtain ⟨ε, hε, hεη, hε1, hε0⟩ :=
    (hd.and ((hlt hη).and ((hlt one_pos).and self_mem_nhdsWithin))).exists
  exact ⟨ε, hε0, hε1, fun z t h0 h1 => hbot z t h0 (by linarith),
    fun z t h0 h1 => htop z t (by linarith) h1, hε⟩

/-- A decorated cobordism on top of the curtain over its bottom edge is isotopic to it. -/
theorem isotopic_id_comp (X : DecoratedCobordism P O₁ O₂) :
    ((id X.isCobordism.1).comp X).Isotopic X := by
  obtain ⟨ε, hε, hε1, hbot, -, hdots⟩ := X.exists_levels
  set a : ℝ := (1 + ε) / (2 * ε)
  have ha : a * ε = (1 + ε) / 2 := by simp only [a]; field_simp
  have ha0 : 0 < a := by positivity
  have ha1 : 1 ≤ a := by
    rw [one_le_div (by positivity)]
    linarith
  have hlow : ∀ t, t ≤ ε → min (a * t) ((t + 1) / 2) = a * t := fun t ht =>
    min_eq_left (by nlinarith)
  have hup : ∀ t, ε ≤ t → min (a * t) ((t + 1) / 2) = (t + 1) / 2 := fun t ht =>
    min_eq_right (by nlinarith)
  have hout : ∀ (z : ℂ) (t : ℝ), t < 0 → (z, t) ∉ X.surface := fun z t ht h => by
    linarith [(mem_solidCylinder.1 (X.surface_subset h)).2.1]
  refine (isotopic_of_rescale (φ := fun t => min (a * t) ((t + 1) / 2))
    (by fun_prop) (fun s t h => min_lt_min (by nlinarith) (by linarith)) ?_ ?_
    (fun z t ht => ?_) fun z t ht => ?_).symm
  · norm_num
  · simp [ha1]
  · show _ ↔ (z, 2 * min (a * t) ((t + 1) / 2)) ∈ curtain O₁ ∨
      (z, 2 * min (a * t) ((t + 1) / 2) - 1) ∈ X.surface
    rcases le_total t ε with h | h
    · have h1 : a * t ≤ (1 + ε) / 2 := by nlinarith
      have h0 : 0 ≤ a * t := mul_nonneg ha0.le ht.1
      rw [hlow t h, hbot z t ht.1 h]
      exact (seam_iff (E := curtain O₁) (fun c => ⟨fun hh => hh.1, fun hh => ⟨hh, by linarith, c⟩⟩)
        (fun c hh => by linarith [(mem_curtain.1 hh).2.2]) (fun c => hbot z _ c (by linarith))
        (fun c => hout z _ c) ((le_total (a * t) (1 / 2)).imp (fun c => by linarith)
          fun c => by linarith)).symm
    · rw [hup t h, show 2 * ((t + 1) / 2) - 1 = t by ring]
      exact ⟨Or.inr, fun hh => hh.resolve_left fun c => by linarith [(mem_curtain.1 c).2.2]⟩
  · show _ ↔ (z, 2 * min (a * t) ((t + 1) / 2)) ∈ (∅ : Set (ℂ × ℝ)) ∨
      (z, 2 * min (a * t) ((t + 1) / 2) - 1) ∈ X.dots
    rcases le_total t ε with h | h
    · have h1 : a * t ≤ (1 + ε) / 2 := by nlinarith
      rw [hlow t h]
      refine ⟨fun hh => ?_, fun hh => hh.elim False.elim fun hh => ?_⟩
      · exact absurd (hdots _ hh).1 (not_lt.2 h)
      · exact absurd (hdots _ hh).1 (not_lt.2 (by show 2 * (a * t) - 1 ≤ ε; linarith))
    · rw [hup t h, show 2 * ((t + 1) / 2) - 1 = t by ring]
      exact ⟨Or.inr, fun hh => hh.resolve_left fun c => c⟩

/-- The curtain over the top edge of a decorated cobordism on top of it is isotopic to it. -/
theorem isotopic_comp_id (X : DecoratedCobordism P O₁ O₂) :
    (X.comp (id X.isCobordism.2.1)).Isotopic X := by
  obtain ⟨ε, hε, hε1, -, htop, hdots⟩ := X.exists_levels
  set a : ℝ := (1 + ε) / (2 * ε)
  have ha : a * ε = (1 + ε) / 2 := by simp only [a]; field_simp
  have ha0 : 0 < a := by positivity
  have ha1 : 1 ≤ a := by
    rw [one_le_div (by positivity)]
    linarith
  have hlow : ∀ t, t ≤ 1 - ε → max (t / 2) (1 - a * (1 - t)) = t / 2 := fun t ht =>
    max_eq_left (by nlinarith)
  have hup : ∀ t, 1 - ε ≤ t → max (t / 2) (1 - a * (1 - t)) = 1 - a * (1 - t) := fun t ht =>
    max_eq_right (by nlinarith)
  have hout : ∀ (z : ℂ) (t : ℝ), 1 < t → (z, t) ∉ X.surface := fun z t ht h => by
    linarith [(mem_solidCylinder.1 (X.surface_subset h)).2.2]
  refine (isotopic_of_rescale (φ := fun t => max (t / 2) (1 - a * (1 - t)))
    (by fun_prop) (fun s t h => max_lt_max (by linarith) (by nlinarith)) ?_ ?_
    (fun z t ht => ?_) fun z t ht => ?_).symm
  · simp [ha1]
  · norm_num
  · show _ ↔ (z, 2 * max (t / 2) (1 - a * (1 - t))) ∈ X.surface ∨
      (z, 2 * max (t / 2) (1 - a * (1 - t)) - 1) ∈ curtain O₂
    rcases le_total t (1 - ε) with h | h
    · rw [hlow t h, show 2 * (t / 2) = t by ring]
      exact ⟨Or.inl, fun hh => hh.resolve_right fun c => by linarith [(mem_curtain.1 c).2.1]⟩
    · have h1 : a * (1 - t) ≤ (1 + ε) / 2 := by nlinarith
      have h0 : 0 ≤ a * (1 - t) := mul_nonneg ha0.le (by linarith [ht.2])
      rw [hup t h, htop z t h ht.2]
      exact (seam_iff (D := curtain O₂) (fun c => htop z _ (by linarith) c) (fun c => hout z _ c)
        (fun c => ⟨fun hh => hh.1, fun hh => ⟨hh, c, by linarith⟩⟩)
        (fun c hh => by linarith [(mem_curtain.1 hh).2.1])
        ((le_total (1 - a * (1 - t)) (1 / 2)).imp (fun c => by linarith)
          fun c => by linarith)).symm
  · show _ ↔ (z, 2 * max (t / 2) (1 - a * (1 - t))) ∈ X.dots ∨
      (z, 2 * max (t / 2) (1 - a * (1 - t)) - 1) ∈ (∅ : Set (ℂ × ℝ))
    rcases le_total t (1 - ε) with h | h
    · rw [hlow t h, show 2 * (t / 2) = t by ring]
      exact ⟨Or.inl, fun hh => hh.resolve_right fun c => c⟩
    · have h1 : a * (1 - t) ≤ (1 + ε) / 2 := by nlinarith
      rw [hup t h]
      refine ⟨fun hh => ?_, fun hh => hh.elim (fun hh => ?_) False.elim⟩
      · exact absurd (hdots _ hh).2 (not_lt.2 h)
      · exact absurd (hdots _ hh).2
          (not_lt.2 (by show 1 - ε ≤ 2 * (1 - a * (1 - t)); linarith))

/-- Three sets of the cylinder stacked in two ways correspond under the piecewise linear map that
carries the intervals `[0, 1 / 2]`, `[1 / 2, 3 / 4]`, `[3 / 4, 1]` to `[0, 1 / 4]`,
`[1 / 4, 1 / 2]`, `[1 / 2, 1]`. -/
theorem mem_stack_stack_iff {C D E : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) (hD : D ⊆ solidCylinder)
    (hE : E ⊆ solidCylinder) (z : ℂ) (t : ℝ) :
    (z, t) ∈ stack (stack C D) E ↔
      (z, max (t / 2) (max (t - 1 / 4) (2 * t - 1))) ∈ stack C (stack D E) := by
  have lC : ∀ s, (z, s) ∈ C → 0 ≤ s ∧ s ≤ 1 := fun s h => (mem_solidCylinder.1 (hC h)).2
  have lD : ∀ s, (z, s) ∈ D → 0 ≤ s ∧ s ≤ 1 := fun s h => (mem_solidCylinder.1 (hD h)).2
  have lE : ∀ s, (z, s) ∈ E → 0 ≤ s ∧ s ≤ 1 := fun s h => (mem_solidCylinder.1 (hE h)).2
  have nE : ∀ s, 1 < s → (z, s) ∉ E := fun s hs h => by linarith [(lE s h).2]
  have nD : ∀ s, s < 0 ∨ 1 < s → (z, s) ∉ D := fun s hs h => by
    rcases hs with hs | hs <;> linarith [(lD s h).1, (lD s h).2]
  have nC : ∀ s, s < 0 → (z, s) ∉ C := fun s hs h => by linarith [(lC s h).1]
  simp only [mem_stack]
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · rw [max_eq_left (max_le (by linarith) (by linarith)), show 2 * (2 * (t / 2)) = 2 * t by ring]
    simp [nD (2 * (2 * t - 1)) (Or.inl (by linarith)), nD (2 * t - 1) (Or.inl (by linarith)),
      nC (2 * (2 * t - 1) - 1) (by linarith), nC (2 * (t / 2) - 1) (by linarith)]
  · rw [max_eq_left (by norm_num)]
    norm_num [nC _ (by norm_num : (-1 : ℝ) < 0), nC _ (by norm_num : (-(1 / 2) : ℝ) < 0)]
  rcases lt_trichotomy t (3 / 4) with h' | rfl | h'
  · rw [max_eq_left (a := t - 1 / 4) (by linarith), max_eq_right (by linarith),
      show 2 * (2 * (t - 1 / 4)) - 1 = 2 * (2 * t - 1) by ring]
    simp only [nE (2 * t) (by linarith), nE (2 * (2 * (t - 1 / 4))) (by linarith), false_or,
      nC (2 * (2 * t - 1) - 1) (by linarith), nC (2 * (t - 1 / 4) - 1) (by linarith), or_false]
  · norm_num [nE _ (by norm_num : (1 : ℝ) < 3 / 2), nE _ (by norm_num : (1 : ℝ) < 2)]
  · rw [max_eq_right (a := t - 1 / 4) (by linarith), max_eq_right (by linarith)]
    simp [nE (2 * t) (by linarith), nE (2 * (2 * (2 * t - 1))) (by linarith),
      nD (2 * (2 * t - 1)) (Or.inr (by linarith)),
      nD (2 * (2 * (2 * t - 1)) - 1) (Or.inr (by linarith))]

/-- Stacking is associative up to isotopy. -/
theorem isotopic_assoc (X : DecoratedCobordism P O₁ O₂) (Y : DecoratedCobordism P O₂ O₃)
    (Z : DecoratedCobordism P O₃ O₄) : ((X.comp Y).comp Z).Isotopic (X.comp (Y.comp Z)) := by
  refine (isotopic_of_rescale (φ := fun t => max (t / 2) (max (t - 1 / 4) (2 * t - 1)))
    (by fun_prop) (fun s t h => max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith)))
    (by norm_num) (by norm_num) (fun z t _ => ?_) fun z t _ => ?_).symm
  · exact mem_stack_stack_iff Z.surface_subset Y.surface_subset X.surface_subset z t
  · exact mem_stack_stack_iff (Z.dots_subset_surface.trans Z.surface_subset)
      (Y.dots_subset_surface.trans Y.surface_subset)
      (X.dots_subset_surface.trans X.surface_subset) z t

end DecoratedCobordism

/-- The objects: the compact one-dimensional submanifolds of the disc, properly embedded with
boundary `P`. -/
def Curve (P : Set ℂ) : Type :=
  {O : Set ℂ // IsSmoothing P O}

/-- The isotopy classes of decorated cobordisms from the curve `O` to the curve `O'`. -/
def IsotopyClass (O O' : Curve P) : Type :=
  Quotient (DecoratedCobordism.setoid P O.1 O'.1)

/-- Curves and isotopy classes of decorated cobordisms, composed by stacking. -/
instance Curve.instCategory (P : Set ℂ) : Category.{0} (Curve P) where
  Hom := IsotopyClass
  id O := Quotient.mk _ (DecoratedCobordism.id O.2)
  comp := Quotient.map₂ DecoratedCobordism.comp fun _ _ h _ _ h' => h.comp h'
  id_comp := by
    rintro O O' ⟨X⟩
    exact Quotient.sound X.isotopic_id_comp
  comp_id := by
    rintro O O' ⟨X⟩
    exact Quotient.sound X.isotopic_comp_id
  assoc := by
    rintro O₁ O₂ O₃ O₄ ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact Quotient.sound (X.isotopic_assoc Y Z)

/-- The curve of an object of the `𝔽₂`-linear envelope of the category of curves. -/
def curve (O : Free (ZMod 2) (Curve P)) : Set ℂ :=
  Subtype.val (show Curve P from O)

/-- The isotopy class of a decorated cobordism as a morphism of the `𝔽₂`-linear envelope. -/
def freeMk {O O' : Free (ZMod 2) (Curve P)} (X : DecoratedCobordism P (curve O) (curve O')) :
    O ⟶ O' :=
  (Free.embedding (ZMod 2) (Curve P)).map (Quotient.mk _ X : IsotopyClass O O')

/-- The map `e` parametrises an open ball in the inside of the solid cylinder, by the whole space
`ℂ × ℝ`: it is a smooth embedding. -/
def IsBall (e : ℂ × ℝ → ℂ × ℝ) : Prop :=
  ContDiff ℝ ∞ e ∧ Function.Injective e ∧ (∀ q, Function.Bijective (fderiv ℝ e q)) ∧
    range e ⊆ interior solidCylinder

namespace DecoratedCobordism

/-- In the ball `e` the decorated cobordism `X` is the surface `A` with the dots `D`. -/
def LooksLike (X : DecoratedCobordism P O₁ O₂) (e : ℂ × ℝ → ℂ × ℝ) (A D : Set (ℂ × ℝ)) : Prop :=
  e ⁻¹' X.surface = A ∧ e ⁻¹' X.dots = D

/-- The decorated cobordisms `X` and `Y` are identical outside the ball `e`. -/
def AgreeOff (X Y : DecoratedCobordism P O₁ O₂) (e : ℂ × ℝ → ℂ × ℝ) : Prop :=
  X.surface \ range e = Y.surface \ range e ∧ X.dots \ range e = Y.dots \ range e

end DecoratedCobordism

/-- The formal combinations over `𝔽₂` that the three local relations set to zero. -/
def localGen (O O' : Free (ZMod 2) (Curve P)) : Set (O ⟶ O') :=
  {x | ∃ e, IsBall e ∧
    ((∃ X, X.LooksLike e sphere ∅ ∧ x = freeMk X) ∨
      (∃ X Y p, X.LooksLike e sphere {p} ∧ Y.LooksLike e ∅ ∅ ∧ X.AgreeOff Y e ∧
        x = freeMk X - freeMk Y) ∨
      ∃ X Y Z p q, 0 < p.2 ∧ q.2 < 0 ∧ X.LooksLike e neck ∅ ∧ Y.LooksLike e caps {p} ∧
        Z.LooksLike e caps {q} ∧ X.AgreeOff Y e ∧ X.AgreeOff Z e ∧
        x = freeMk X - (freeMk Y + freeMk Z))}

/-- The ball in the cylinder becomes a ball when the cylinder is squeezed vertically. -/
theorem IsBall.squeeze {e : ℂ × ℝ → ℂ × ℝ} (he : IsBall e) {b : ℝ} (h0 : 0 ≤ b)
    (h1 : b ≤ 1 / 2) : IsBall fun q => ((e q).1, (e q).2 / 2 + b) := by
  obtain ⟨hs, hi, hd, hr⟩ := he
  refine ⟨(contDiff_fst.comp hs).prodMk (((contDiff_snd.comp hs).div_const 2).add contDiff_const),
    fun p q h => hi ?_, fun q => ?_, ?_⟩
  · rw [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by linarith [h.2])
  · have h : HasFDerivAt (fun q => ((e q).1, (e q).2 / 2 + b))
        (((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)).comp
          (fderiv ℝ e q)) q := by
      refine HasFDerivAt.comp (g := fun p : ℂ × ℝ => (p.1, p.2 / 2 + b)) q
        (hasFDerivAt_fst.prodMk ?_) (hs.differentiable (by simp) q).hasFDerivAt
      simpa [div_eq_inv_mul] using (hasFDerivAt_snd.const_mul (1 / 2 : ℝ)).add_const b
    have hL : Function.Bijective ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)) := by
      refine ⟨fun v w hvw => ?_, fun w => ⟨(w.1, 2 * w.2), by simp⟩⟩
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
        Prod.mk.injEq] at hvw
      exact Prod.ext hvw.1 (by linarith [hvw.2])
    rw [h.fderiv]
    exact hL.comp (hd q)
  · rintro _ ⟨q, rfl⟩
    have := hr (mem_range_self q)
    rw [interior_solidCylinder] at this ⊢
    have h2 := this.2.1
    have h3 := this.2.2
    exact ⟨this.1, by show 0 < (e q).2 / 2 + b; linarith, by show (e q).2 / 2 + b < 1; linarith⟩

/-- Two formal combinations are related when their difference is a combination of those that the
local relations set to zero. -/
def localRel (P : Set ℂ) : HomRel (Free (ZMod 2) (Curve P)) :=
  fun O O' f g => f - g ∈ Submodule.span (ZMod 2) (localGen O O')

namespace DecoratedCobordism

variable {X X' : DecoratedCobordism P O₁ O₂} {Y Y' : DecoratedCobordism P O₂ O₃}
  {e : ℂ × ℝ → ℂ × ℝ} {A D : Set (ℂ × ℝ)}

/-- A stack looks in a ball of its lower half like the lower surface. -/
theorem LooksLike.comp_right (he : IsBall e) (h : X.LooksLike e A D)
    (Y : DecoratedCobordism P O₂ O₃) :
    (X.comp Y).LooksLike (fun q => ((e q).1, (e q).2 / 2 + 0)) A D := by
  have key : ∀ {F G : Set (ℂ × ℝ)}, G ⊆ solidCylinder →
      (fun q => ((e q).1, (e q).2 / 2 + 0)) ⁻¹' stack G F = e ⁻¹' F := fun {F G} hG => by
    ext q
    have hq := he.2.2.2 (mem_range_self q)
    rw [interior_solidCylinder] at hq
    show ((e q).1, 2 * ((e q).2 / 2 + 0)) ∈ F ∨ ((e q).1, 2 * ((e q).2 / 2 + 0) - 1) ∈ G ↔ _
    rw [show 2 * ((e q).2 / 2 + 0) = (e q).2 by ring]
    exact ⟨fun h => h.resolve_right fun h => by
      linarith [(mem_solidCylinder.1 (hG h)).2.1, hq.2.2], Or.inl⟩
  exact ⟨(key Y.surface_subset).trans h.1,
    (key (Y.dots_subset_surface.trans Y.surface_subset)).trans h.2⟩

/-- A stack looks in a ball of its upper half like the upper surface. -/
theorem LooksLike.comp_left (he : IsBall e) (h : Y.LooksLike e A D)
    (X : DecoratedCobordism P O₁ O₂) :
    (X.comp Y).LooksLike (fun q => ((e q).1, (e q).2 / 2 + 1 / 2)) A D := by
  have key : ∀ {F G : Set (ℂ × ℝ)}, F ⊆ solidCylinder →
      (fun q => ((e q).1, (e q).2 / 2 + 1 / 2)) ⁻¹' stack G F = e ⁻¹' G := fun {F G} hF => by
    ext q
    have hq := he.2.2.2 (mem_range_self q)
    rw [interior_solidCylinder] at hq
    show ((e q).1, 2 * ((e q).2 / 2 + 1 / 2)) ∈ F ∨
      ((e q).1, 2 * ((e q).2 / 2 + 1 / 2) - 1) ∈ G ↔ _
    rw [show 2 * ((e q).2 / 2 + 1 / 2) - 1 = (e q).2 by ring]
    exact ⟨fun h => h.resolve_left fun h => by
      linarith [(mem_solidCylinder.1 (hF h)).2.2, hq.2.1], Or.inr⟩
  exact ⟨(key X.surface_subset).trans h.1,
    (key (X.dots_subset_surface.trans X.surface_subset)).trans h.2⟩

/-- Stacks with the same upper surface agree outside a ball if the lower surfaces do. -/
theorem AgreeOff.comp_right (h : X.AgreeOff X' e) (Y : DecoratedCobordism P O₂ O₃) :
    (X.comp Y).AgreeOff (X'.comp Y) (fun q => ((e q).1, (e q).2 / 2 + 0)) := by
  have key : ∀ {F F' : Set (ℂ × ℝ)} (G : Set (ℂ × ℝ)), F \ range e = F' \ range e →
      stack G F \ range (fun q => ((e q).1, (e q).2 / 2 + 0)) ⊆ stack G F' := by
    rintro F F' G hF p ⟨hp | hp, hpe⟩
    · refine Or.inl (hF.subset ⟨hp, fun ⟨q, hq⟩ => hpe ⟨q, ?_⟩⟩).1
      simp only [hq]
      exact Prod.ext rfl (by show 2 * p.2 / 2 + 0 = p.2; ring)
    · exact Or.inr hp
  exact ⟨Subset.antisymm (fun p hp => ⟨key _ h.1 hp, hp.2⟩) fun p hp => ⟨key _ h.1.symm hp, hp.2⟩,
    Subset.antisymm (fun p hp => ⟨key _ h.2 hp, hp.2⟩) fun p hp => ⟨key _ h.2.symm hp, hp.2⟩⟩

/-- Stacks with the same lower surface agree outside a ball if the upper surfaces do. -/
theorem AgreeOff.comp_left (h : Y.AgreeOff Y' e) (X : DecoratedCobordism P O₁ O₂) :
    (X.comp Y).AgreeOff (X.comp Y') (fun q => ((e q).1, (e q).2 / 2 + 1 / 2)) := by
  have key : ∀ {G G' : Set (ℂ × ℝ)} (F : Set (ℂ × ℝ)), G \ range e = G' \ range e →
      stack G F \ range (fun q => ((e q).1, (e q).2 / 2 + 1 / 2)) ⊆ stack G' F := by
    rintro G G' F hG p ⟨hp | hp, hpe⟩
    · exact Or.inl hp
    · refine Or.inr (hG.subset ⟨hp, fun ⟨q, hq⟩ => hpe ⟨q, ?_⟩⟩).1
      simp only [hq]
      exact Prod.ext rfl (by show (2 * p.2 - 1) / 2 + 1 / 2 = p.2; ring)
  exact ⟨Subset.antisymm (fun p hp => ⟨key _ h.1 hp, hp.2⟩) fun p hp => ⟨key _ h.1.symm hp, hp.2⟩,
    Subset.antisymm (fun p hp => ⟨key _ h.2 hp, hp.2⟩) fun p hp => ⟨key _ h.2.symm hp, hp.2⟩⟩

end DecoratedCobordism

/-- Composition in the `𝔽₂`-linear envelope is stacking. -/
theorem freeMk_comp {O₁ O₂ O₃ : Free (ZMod 2) (Curve P)}
    (X : DecoratedCobordism P (curve O₁) (curve O₂))
    (Y : DecoratedCobordism P (curve O₂) (curve O₃)) : freeMk X ≫ freeMk Y = freeMk (X.comp Y) :=
  ((Free.embedding (ZMod 2) (Curve P)).map_comp (X := O₁) (Y := O₂) (Z := O₃) _ _).symm

/-- A local relation with a decorated cobordism stacked on top of it is again a local relation. -/
theorem localGen_comp {O₁ O₂ O₃ : Free (ZMod 2) (Curve P)} {x : O₁ ⟶ O₂} (hx : x ∈ localGen O₁ O₂)
    (Y : DecoratedCobordism P (curve O₂) (curve O₃)) : x ≫ freeMk Y ∈ localGen O₁ O₃ := by
  obtain ⟨e, he, ⟨X, h, rfl⟩ | ⟨X, X', p, h, h', ho, rfl⟩ |
    ⟨X, X₁, X₂, p, q, hp, hq, h, h₁, h₂, ho₁, ho₂, rfl⟩⟩ := hx <;>
    refine ⟨_, he.squeeze le_rfl (by norm_num), ?_⟩
  · exact Or.inl ⟨_, h.comp_right he Y, freeMk_comp X Y⟩
  · refine Or.inr (Or.inl ⟨_, _, p, h.comp_right he Y, h'.comp_right he Y, ho.comp_right Y, ?_⟩)
    rw [Preadditive.sub_comp, freeMk_comp, freeMk_comp]
  · refine Or.inr (Or.inr ⟨_, _, _, p, q, hp, hq, h.comp_right he Y, h₁.comp_right he Y,
      h₂.comp_right he Y, ho₁.comp_right Y, ho₂.comp_right Y, ?_⟩)
    rw [Preadditive.sub_comp, Preadditive.add_comp, freeMk_comp, freeMk_comp, freeMk_comp]

/-- A local relation stacked on top of a decorated cobordism is again a local relation. -/
theorem comp_localGen {O₁ O₂ O₃ : Free (ZMod 2) (Curve P)}
    (X : DecoratedCobordism P (curve O₁) (curve O₂)) {y : O₂ ⟶ O₃} (hy : y ∈ localGen O₂ O₃) :
    freeMk X ≫ y ∈ localGen O₁ O₃ := by
  obtain ⟨e, he, ⟨Y, h, rfl⟩ | ⟨Y, Y', p, h, h', ho, rfl⟩ |
    ⟨Y, Y₁, Y₂, p, q, hp, hq, h, h₁, h₂, ho₁, ho₂, rfl⟩⟩ := hy <;>
    refine ⟨_, he.squeeze (b := 1 / 2) (by norm_num) le_rfl, ?_⟩
  · exact Or.inl ⟨_, h.comp_left he X, freeMk_comp X Y⟩
  · refine Or.inr (Or.inl ⟨_, _, p, h.comp_left he X, h'.comp_left he X, ho.comp_left X, ?_⟩)
    rw [Preadditive.comp_sub, freeMk_comp, freeMk_comp]
  · refine Or.inr (Or.inr ⟨_, _, _, p, q, hp, hq, h.comp_left he X, h₁.comp_left he X,
      h₂.comp_left he X, ho₁.comp_left X, ho₂.comp_left X, ?_⟩)
    rw [Preadditive.comp_sub, Preadditive.comp_add, freeMk_comp, freeMk_comp, freeMk_comp]

/-- Every morphism of the `𝔽₂`-linear envelope is a combination of decorated cobordisms. -/
theorem mem_span_freeMk {O O' : Free (ZMod 2) (Curve P)} (f : O ⟶ O') :
    f ∈ Submodule.span (ZMod 2) (range (freeMk (O := O) (O' := O'))) := by
  induction f using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single c r =>
    obtain ⟨X, rfl⟩ := Quotient.exists_rep c
    have h : r • freeMk (O := O) (O' := O') X = Finsupp.single (Quotient.mk _ X) r := by
      refine (Finsupp.smul_single r _ 1).trans ?_
      rw [smul_eq_mul, mul_one]
      rfl
    exact h ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨X, rfl⟩)

/-- The combinations that the local relations set to zero are closed under composition. -/
theorem mem_span_comp {O₁ O₂ O₃ : Free (ZMod 2) (Curve P)} {x : O₁ ⟶ O₂}
    (hx : x ∈ Submodule.span (ZMod 2) (localGen O₁ O₂)) (g : O₂ ⟶ O₃) :
    x ≫ g ∈ Submodule.span (ZMod 2) (localGen O₁ O₃) := by
  have hg := mem_span_freeMk g
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨Y, rfl⟩ := hg
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (localGen_comp hx Y)
    | zero => simp
    | add x y _ _ hx hy => simpa only [Preadditive.add_comp] using add_mem hx hy
    | smul c x _ hx => simpa only [Linear.smul_comp] using Submodule.smul_mem _ c hx
  | zero => simp
  | add g h _ _ hg hh => simpa only [Preadditive.comp_add] using add_mem hg hh
  | smul c g _ hg => simpa only [Linear.comp_smul] using Submodule.smul_mem _ c hg

/-- The combinations that the local relations set to zero are closed under composition. -/
theorem comp_mem_span {O₁ O₂ O₃ : Free (ZMod 2) (Curve P)} (f : O₁ ⟶ O₂) {y : O₂ ⟶ O₃}
    (hy : y ∈ Submodule.span (ZMod 2) (localGen O₂ O₃)) :
    f ≫ y ∈ Submodule.span (ZMod 2) (localGen O₁ O₃) := by
  have hf := mem_span_freeMk f
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨X, rfl⟩ := hf
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (comp_localGen X hy)
    | zero => simp
    | add x y _ _ hx hy => simpa only [Preadditive.comp_add] using add_mem hx hy
    | smul c x _ hx => simpa only [Linear.comp_smul] using Submodule.smul_mem _ c hx
  | zero => simp
  | add g h _ _ hg hh => simpa only [Preadditive.add_comp] using add_mem hg hh
  | smul c g _ hg => simpa only [Linear.smul_comp] using Submodule.smul_mem _ c hg

instance localRel.instCongruence : Congruence (localRel P) where
  equivalence :=
    { refl := fun f => show f - f ∈ Submodule.span _ _ by simp
      symm := fun {f g} h => show g - f ∈ Submodule.span _ _ by simpa using neg_mem h
      trans := fun {f g h} h₁ h₂ =>
        show f - h ∈ Submodule.span _ _ by simpa using add_mem h₁ h₂ }
  comp_left := fun f g g' h => show f ≫ g - f ≫ g' ∈ Submodule.span _ _ by
    simpa [← Preadditive.comp_sub] using comp_mem_span f h
  comp_right := fun g h => by
    change _ ≫ g - _ ≫ g ∈ Submodule.span _ _
    simpa [← Preadditive.sub_comp] using mem_span_comp h g

/-- Sums of related combinations are related. -/
theorem localRel_add ⦃O O' : Free (ZMod 2) (Curve P)⦄ (f₁ f₂ g₁ g₂ : O ⟶ O')
    (hf : localRel P f₁ f₂) (hg : localRel P g₁ g₂) : localRel P (f₁ + g₁) (f₂ + g₂) := by
  change f₁ + g₁ - (f₂ + g₂) ∈ Submodule.span _ _
  simpa [add_sub_add_comm] using add_mem hf hg

/-- Equal multiples of related combinations are related. -/
theorem localRel_smul (c : ZMod 2) ⦃O O' : Free (ZMod 2) (Curve P)⦄ (f₁ f₂ : O ⟶ O')
    (h : localRel P f₁ f₂) : localRel P (c • f₁) (c • f₂) := by
  change c • f₁ - c • f₂ ∈ Submodule.span _ _
  simpa [← smul_sub] using Submodule.smul_mem _ c h

instance localRel.instPreadditive : Preadditive (CategoryTheory.Quotient (localRel P)) :=
  Quotient.preadditive (localRel P) localRel_add

instance localRel.functor_additive :
    (CategoryTheory.Quotient.functor (localRel P)).Additive :=
  CategoryTheory.Quotient.functor_additive (localRel P) localRel_add

instance localRel.instLinear : Linear (ZMod 2) (CategoryTheory.Quotient (localRel P)) :=
  Quotient.linear (ZMod 2) (localRel P) localRel_smul

/-- **Wehrli's category** of decorated cobordisms over the closed unit disc, for a finite set `P` of
points of the unit circle.  The objects are the compact curves in the disc that are properly
embedded with boundary `P`.  The morphisms from `O₁` to `O₂` are the linear combinations over `𝔽₂`
of isotopy classes of decorated cobordisms from `O₁` to `O₂`, modulo the linear combinations of the
following ones.

* A decorated cobordism which meets some ball exactly in a round sphere without dots.
* The difference between a decorated cobordism which meets some ball exactly in a round sphere with
  one dot and the decorated cobordism in which this sphere is left out.
* A decorated cobordism which meets some ball exactly in a neck without dots, minus the sum of the
  two in which the neck is replaced by two discs, one of the two discs carrying one dot.

The composite of `O₁ → O₂ → O₃` is the second cobordism stacked on top of the first one.

See more: wehrli-mutation-invariance-khovanov p.5
Convention: `U` is the closed unit disc of `ℂ`; an isotopy is a continuous family of homeomorphisms of the cylinder that fix every point of its boundary; a ball is an open ball, smoothly embedded in the inside of the cylinder; if `P` is infinite or not on the circle there is no object. -/
def EmbeddedCobEll (P : Set ℂ) : Type := CategoryTheory.Quotient (localRel P)
deriving Category, Preadditive

instance EmbeddedCobEll.instLinear : Linear (ZMod 2) (EmbeddedCobEll P) := localRel.instLinear

namespace EmbeddedCobEll

/-- The object that a properly embedded curve with boundary `P` is. -/
def of (O : Set ℂ) (h : IsSmoothing P O) : EmbeddedCobEll P :=
  ⟨(⟨O, h⟩ : Curve P)⟩

/-- The curve of an object. -/
def curve (O : EmbeddedCobEll P) : Set ℂ :=
  WehrliEmbedded.curve O.as

/-- The curve of an object is properly embedded with boundary `P`. -/
theorem isSmoothing_curve (O : EmbeddedCobEll P) : IsSmoothing P O.curve :=
  Subtype.property (show Curve P from O.as)

/-- The morphism that a decorated cobordism is. -/
def homMk {O O' : EmbeddedCobEll P} (X : DecoratedCobordism P O.curve O'.curve) : O ⟶ O' :=
  (CategoryTheory.Quotient.functor (localRel P)).map (freeMk X)

variable {O₁ O₂ O₃ : EmbeddedCobEll P}

/-- Isotopic decorated cobordisms are the same morphism. -/
theorem homMk_eq_of_isotopic {X Y : DecoratedCobordism P O₁.curve O₂.curve} (h : X.Isotopic Y) :
    homMk X = homMk Y :=
  congrArg (fun c : IsotopyClass (P := P) O₁.as O₂.as =>
    (CategoryTheory.Quotient.functor (localRel P)).map ((Free.embedding (ZMod 2) (Curve P)).map c))
    (Quotient.sound h)

/-- The identity is the curtain over the curve. -/
theorem homMk_id (O : EmbeddedCobEll P) : homMk (.id O.isSmoothing_curve) = 𝟙 O :=
  (Free.embedding (ZMod 2) (Curve P) ⋙ CategoryTheory.Quotient.functor (localRel P)).map_id O.as

/-- Morphisms are composed by stacking. -/
theorem homMk_comp (X : DecoratedCobordism P O₁.curve O₂.curve)
    (Y : DecoratedCobordism P O₂.curve O₃.curve) : homMk X ≫ homMk Y = homMk (X.comp Y) :=
  ((CategoryTheory.Quotient.functor (localRel P)).map_comp (freeMk X) (freeMk Y)).symm.trans
    (congrArg (CategoryTheory.Quotient.functor (localRel P)).map (freeMk_comp X Y))

/-- The combinations of the local relations are zero. -/
theorem map_eq_zero {x : O₁.as ⟶ O₂.as} (hx : x ∈ localGen O₁.as O₂.as) :
    (CategoryTheory.Quotient.functor (localRel P)).map x = 0 := by
  have h : localRel P x 0 := Submodule.subset_span (by rwa [sub_zero])
  exact (CategoryTheory.Quotient.sound (localRel P) h).trans
    ((CategoryTheory.Quotient.functor (localRel P)).map_zero _ _)

variable {e : ℂ × ℝ → ℂ × ℝ} {X Y Z : DecoratedCobordism P O₁.curve O₂.curve} {p q : ℂ × ℝ}

/-- The sphere relation: a split sphere without dots gives zero. -/
theorem homMk_eq_zero (he : IsBall e) (hX : X.LooksLike e sphere ∅) : homMk X = 0 :=
  map_eq_zero ⟨e, he, Or.inl ⟨X, hX, rfl⟩⟩

/-- The dot relation: a split sphere with one dot may be left out. -/
theorem homMk_eq_of_sphere (he : IsBall e) (hX : X.LooksLike e sphere {p}) (hY : Y.LooksLike e ∅ ∅)
    (h : X.AgreeOff Y e) : homMk X = homMk Y := by
  have h0 := map_eq_zero (O₁ := O₁) (O₂ := O₂)
    ⟨e, he, Or.inr (Or.inl ⟨X, Y, p, hX, hY, h, rfl⟩)⟩
  rwa [Functor.map_sub, sub_eq_zero] at h0

/-- The neck-cutting relation: a surface with a neck is the sum of the two surfaces in which the
neck is replaced by two discs, one of the two discs carrying a dot. -/
theorem homMk_eq_add (he : IsBall e) (hp : 0 < p.2) (hq : q.2 < 0) (hX : X.LooksLike e neck ∅)
    (hY : Y.LooksLike e caps {p}) (hZ : Z.LooksLike e caps {q}) (hXY : X.AgreeOff Y e)
    (hXZ : X.AgreeOff Z e) : homMk X = homMk Y + homMk Z := by
  have h0 := map_eq_zero (O₁ := O₁) (O₂ := O₂)
    ⟨e, he, Or.inr (Or.inr ⟨X, Y, Z, p, q, hp, hq, hX, hY, hZ, hXY, hXZ, rfl⟩)⟩
  rwa [Functor.map_sub, Functor.map_add, sub_eq_zero] at h0

/-- Every morphism is a linear combination of decorated cobordisms. -/
theorem mem_span_homMk (f : O₁ ⟶ O₂) :
    f ∈ Submodule.span (ZMod 2) (range (homMk (O := O₁) (O' := O₂))) := by
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (localRel P)).map_surjective f
  have hg := mem_span_freeMk g
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨X, rfl⟩ := hg
    exact Submodule.subset_span ⟨X, rfl⟩
  | zero => exact ((CategoryTheory.Quotient.functor (localRel P)).map_zero _ _).symm ▸ zero_mem _
  | add g h _ _ hg hh =>
    exact ((CategoryTheory.Quotient.functor (localRel P)).map_add).symm ▸ add_mem hg hh
  | smul c g _ hg => exact Submodule.smul_mem _ c hg

end EmbeddedCobEll

end ComparisonTheorems.WehrliEmbedded
