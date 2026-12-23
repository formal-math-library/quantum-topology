/-
Fillings restricted to the parts of a surface.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.FilledFaces
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.SiteFigures
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.Parts

/-!
# Fillings on the parts of a surface

A locally constant function cuts a surface, its curves and sites and a filling of them into parts.
The figure of the filling in a thickening is the union of those of its parts, and the faces of a
part are discs if all faces are.

## Main definitions

* `FieldTheoryResults.RTDefect.LegSystem.part`: the curves and sites in a part of the surface.
* `FieldTheoryResults.RTDefect.LegSystem.Filling.part`: the filling there.

## Main results

* `FieldTheoryResults.RTDefect.LegSystem.Filling.nonempty_part_face_homeomorph`: the faces of a part.
* `FieldTheoryResults.RTDefect.LegSystem.Filling.thickenedFigure_eq_iSup`: the figure is the union of those
  of the parts.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT.RTDefect DGGPR
open RibbonGraphB (level unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- A component in a clopen set is one in the whole space. -/
theorem nonempty_connectedComponentIn_subtype_homeomorph {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsClopen U) (S : Set X) (x : U) :
    Nonempty (connectedComponentIn (Subtype.val ⁻¹' S : Set U) x ≃ₜ connectedComponentIn S x.1) := by
  by_cases hx : x.1 ∈ S
  · have hx' : x ∈ (Subtype.val ⁻¹' S : Set U) := hx
    have h : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' S : Set U) x =
        connectedComponentIn S x.1 := by
      refine Subset.antisymm ?_ ?_
      · refine (isPreconnected_connectedComponentIn.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hx')) ?_
        exact image_subset_iff.2 (connectedComponentIn_subset _ _)
      · have hsub : connectedComponentIn S x.1 ⊆ U :=
          isPreconnected_connectedComponentIn.subset_isClopen hU
            ⟨x.1, mem_connectedComponentIn hx, x.2⟩
        have himg : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn S x.1 : Set U) =
            connectedComponentIn S x.1 := by
          rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
        refine himg.symm.subset.trans (image_mono ?_)
        refine IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn hx)
          (preimage_mono (connectedComponentIn_subset _ _))
        exact (IsInducing.subtypeVal.isPreconnected_image.1
          (himg.symm ▸ isPreconnected_connectedComponentIn))
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)⟩
  · have hx' : x ∉ (Subtype.val ⁻¹' S : Set U) := hx
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hx']
    exact ⟨Homeomorph.empty⟩

/-- A thickening of a surface restricts to its parts. -/
theorem isThickening_part {F : BordismB.ClosedOrientedManifold 2} {K : Type*}
    (c : LocallyConstant F.carrier K) (r : K) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {Φ : F.carrier × ℝ → X} (hΦ : IsThickening o Φ) :
    IsThickening (F := manifoldPart F c r) o fun p => Φ (p.1.1, p.2) := by
  have hm : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map Subtype.val id : fiberOpens c r × ℝ → F.carrier × ℝ) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  refine ⟨hΦ.1.comp hm, fun x y h => Subtype.ext (hΦ.2.1 h), fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (hΦ.2.2 x.1)
    (Manifold.Orientation.PreservesAt.prodMap (preserves_manifoldPartIncl F c r x)
      (Manifold.Orientation.preservesAt_id _ _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) mdifferentiableAt_id)
    (hΦ.1.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))

namespace LegSystem

variable {F : BordismB.ClosedOrientedManifold 2} {E S : Type} (L : LegSystem F E S) {K : Type*}
  (c : LocallyConstant F.carrier K) (r : K)

/-- A locally constant function is constant along a curve. -/
theorem apply_core_eq (e : E) (s s' : ℝ) : c (L.core e s) = c (L.core e s') :=
  (c.isLocallyConstant.comp_continuous (L.core_smooth e).continuous).apply_eq_of_preconnectedSpace
    s s'

/-- A locally constant function is constant on a site. -/
theorem apply_site_eq (t : S) (q q' : ℝ × ℝ) : c (L.site t q) = c (L.site t q') :=
  (c.isLocallyConstant.comp_continuous (L.site_smooth t).continuous).apply_eq_of_preconnectedSpace
    q q'

/-- A curve lies in the part of the sites at its ends. -/
theorem apply_siteOf_eq (e : E) (b : Bool) :
    c (L.site (L.siteOf e b) 0) = c (L.core e 0) := by
  rw [L.apply_core_eq c e 0 (level b), L.straight e b _ right_mem_uIcc]
  exact L.apply_site_eq c _ _ _

/-- The curves in a part. -/
abbrev PartEdge : Type := {e : E // c (L.core e 0) = r}

/-- The sites in a part. -/
abbrev PartSite : Type := {t : S // c (L.site t 0) = r}

/-- **The curves and sites in a part of the surface.** -/
def part : LegSystem (manifoldPart F c r) (L.PartEdge c r) (L.PartSite c r) where
  core e s := ⟨L.core e.1 s, (L.apply_core_eq c e.1 s 0).trans e.2⟩
  site t q := ⟨L.site t.1 q, (L.apply_site_eq c t.1 q 0).trans t.2⟩
  siteOf e b := ⟨L.siteOf e.1 b, (L.apply_siteOf_eq c e.1 b).trans e.2⟩
  place e := L.place e.1
  height e := L.height e.1
  window e := L.window e.1
  core_smooth e := Manifold.contMDiff_opens_iff.2 (L.core_smooth e.1)
  core_regular e s hs h0 := L.core_regular e.1 s hs (by
    have hf : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun s =>
        (⟨L.core e.1 s, (L.apply_core_eq c e.1 s 0).trans e.2⟩ : fiberOpens c r) :=
      Manifold.contMDiff_opens_iff.2 (L.core_smooth e.1)
    have h := mfderiv_comp_apply s
      ((contMDiff_subtype_val (I := 𝓡 2) (M := F.carrier) (U := fiberOpens c r)
        (n := 1)).mdifferentiableAt one_ne_zero) (hf.mdifferentiableAt (by simp)) (1 : ℝ)
    erw [h0, map_zero] at h
    exact h)
  core_injective e e' s hs s' hs' h := by
    obtain ⟨h1, h2⟩ := L.core_injective e.1 e'.1 s hs s' hs' (congrArg Subtype.val h)
    exact ⟨Subtype.ext h1, h2⟩
  site_smooth t := Manifold.contMDiff_opens_iff.2 (L.site_smooth t.1)
  site_injective t t' q q' h := by
    obtain ⟨h1, h2⟩ := L.site_injective t.1 t'.1 q q' (congrArg Subtype.val h)
    exact ⟨Subtype.ext h1, h2⟩
  site_positive t q := Manifold.Orientation.PreservesAt.of_comp_left
    (preserves_manifoldPartIncl F c r _) (L.site_positive t.1 q)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((Manifold.contMDiff_opens_iff.2 (L.site_smooth t.1)).mdifferentiableAt (by simp))
  height_smooth e := L.height_smooth e.1
  height_deriv e := L.height_deriv e.1
  place_mem e := L.place_mem e.1
  window_mem e := L.window_mem e.1
  window_lt e := L.window_lt e.1
  height_window e := L.height_window e.1
  height_level e := L.height_level e.1
  straight e b s hs := Subtype.ext (L.straight e.1 b s hs)
  clear e t s hs q hq h := by
    obtain ⟨b, hb, hs'⟩ := L.clear e.1 t.1 s hs q hq (congrArg Subtype.val h)
    exact ⟨b, Subtype.ext hb, hs'⟩

namespace Filling

variable {L} {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} (R : L.Filling A)

/-- **The filling of a part of the surface.** -/
def part : (L.part c r).Filling A where
  data t := R.data t.1
  line e := R.line e.1
  clock e := R.clock e.1
  line_injective p q h := by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    have := R.line_injective (a₁ := (p.1.1, p.2)) (a₂ := (q.1.1, q.2))
      (Sigma.mk.inj_iff.2 ⟨congrArg Subtype.val h1, h2⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  place_line e := R.place_line e.1
  levels_line e := R.levels_line e.1
  levels_inner p hp := R.levels_inner ⟨p.1.1, p.2⟩ fun e b h => by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    have he : c (L.core e 0) = r := by
      rw [← L.apply_siteOf_eq c e b, h1]
      exact p.1.2
    exact hp ⟨e, he⟩ b (Sigma.ext (Subtype.ext h1) h2)
  attached_start t := R.attached_start t.1
  attached_finish t := R.attached_finish t.1
  rect_mem t := R.rect_mem t.1
  clock_smooth e := R.clock_smooth e.1
  clock_deriv e := R.clock_deriv e.1
  clock_agree e := R.clock_agree e.1
  clock_level e := R.clock_level e.1

/-- The shadow of a part is the part of the shadow. -/
theorem shadow_part : (R.part c r).shadow = Subtype.val ⁻¹' R.shadow := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases (R.part c r).shadow_cases hx with ⟨t, q, hq, rfl⟩ | ⟨e, s, hs, rfl⟩
    · exact R.site_mem_shadow t.1 hq
    · exact R.core_mem_shadow hs
  · rcases R.shadow_cases hx with ⟨t, q, hq, hxq⟩ | ⟨e, s, hs, hxs⟩
    · have ht : c (L.site t 0) = r := by
        rw [L.apply_site_eq c t 0 q, ← hxq]
        exact x.2
      exact (Subtype.ext hxq : x = (L.part c r).site ⟨t, ht⟩ q) ▸
        (R.part c r).site_mem_shadow ⟨t, ht⟩ hq
    · have he : c (L.core e 0) = r := by
        rw [L.apply_core_eq c e 0 s, ← hxs]
        exact x.2
      exact (Subtype.ext hxs : x = (L.part c r).core ⟨e, he⟩ s) ▸
        (R.part c r).core_mem_shadow (e := ⟨e, he⟩) hs

/-- **The faces of a part** are discs if all faces are. -/
theorem nonempty_part_face_homeomorph
    (h : ∀ x ∉ R.shadow, Nonempty (connectedComponentIn R.shadowᶜ x ≃ₜ ℝ × ℝ)) :
    ∀ x ∉ (R.part c r).shadow,
      Nonempty (connectedComponentIn (R.part c r).shadowᶜ x ≃ₜ ℝ × ℝ) := by
  intro x hx
  rw [shadow_part] at hx ⊢
  obtain ⟨φ⟩ := h x.1 hx
  obtain ⟨ψ⟩ := nonempty_connectedComponentIn_subtype_homeomorph
    (c.isLocallyConstant.isClopen_fiber r) R.shadowᶜ x
  exact ⟨ψ.trans φ⟩

variable [RightRigidCategory C] [Finite E] [Finite S] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {Φ : F.carrier × ℝ → X}

/-- **The figure of a filling is the union of those of its parts.** -/
theorem thickenedFigure_eq_iSup (hΦ : IsThickening o Φ) :
    R.flatGraph.thickenedFigure Φ =
      ⨆ r, (R.part c r).flatGraph.thickenedFigure fun p => Φ (p.1.1, p.2) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · rw [Prod.fst_iSup, R.mem_thickenedFigure hΦ]
    refine Iff.trans ⟨?_, ?_⟩ mem_iUnion.symm
    · rintro (⟨e, s, hs, hz⟩ | ⟨t, hz⟩)
      · exact ⟨c (L.core e 0), ((R.part c _).mem_thickenedFigure (isThickening_part c _ hΦ)).2
          (Or.inl ⟨⟨e, rfl⟩, s, hs, hz⟩)⟩
      · exact ⟨c (L.site t 0), ((R.part c _).mem_thickenedFigure (isThickening_part c _ hΦ)).2
          (Or.inr ⟨⟨t, rfl⟩, hz⟩)⟩
    · rintro ⟨r, hz⟩
      rcases ((R.part c r).mem_thickenedFigure (isThickening_part c r hΦ)).1 hz with
        ⟨e, s, hs, hz⟩ | ⟨t, hz⟩
      exacts [Or.inl ⟨e.1, s, hs, hz⟩, Or.inr ⟨t.1, hz⟩]
  · rw [Prod.snd_iSup, R.mem_coupons_thickenedFigure]
    refine Iff.trans ⟨?_, ?_⟩ mem_iUnion.symm
    · rintro ⟨t, hw⟩
      exact ⟨c (L.site t 0), (R.part c _).mem_coupons_thickenedFigure.2 ⟨⟨t, rfl⟩, hw⟩⟩
    · rintro ⟨r, hw⟩
      obtain ⟨t, hw⟩ := (R.part c r).mem_coupons_thickenedFigure.1 hw
      exact ⟨t.1, hw⟩

end Filling

end LegSystem

end FieldTheoryResults.RTDefect

end
