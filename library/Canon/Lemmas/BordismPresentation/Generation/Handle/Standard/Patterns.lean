/-
The standard handles between standard surfaces.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Elementary
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Zero
import Canon.Lemmas.BordismPresentation.Generation.Handle.StandardAlgebra
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surjective

/-!
# The standard handles between standard surfaces

A generating cell whiskered into a standard closed sentence, between realised isomorphisms, is the
value of a paragraph, and it is the translation of a bordism of standard surfaces; the cell of the
generator gives the cell of a handle there.

## Main results

* `BordismPresentation.Generation.exists_standardZeroHandle`: a new sphere.
* `BordismPresentation.Generation.exists_standardJoinHandle`: two components joined, from the cell
  of `μ` whiskered by a bordism before and after.
* `BordismPresentation.Generation.exists_standardGenusHandle`: a genus added, likewise from the
  cell of `ε†`.
-/

open scoped Manifold ContDiff unitInterval
open CategoryTheory Bicategory BordismB Set
open BordismPresentation.Model
open BordismB.TwoBordism (Class)

noncomputable section

namespace BordismPresentation.Generation

variable {J : BuildInput} (hJ : J.IsCircleInput) (hA : J.data.IsAnomalyFree)

/-- The model of the data of an input. -/
abbrev builtModel : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1) :=
  modelOfData.{1, 1, 1, 0} J.data hA

include hJ in
/-- **A new sphere.**  For every standard surface a handle of index zero into the standard surface
with one sphere more is the value of a paragraph. -/
theorem exists_standardZeroHandle (hs : List ℕ) :
    ∃ W : BordismB (standardSurface (builtModel hA) hs) (standardSurface (builtModel hA) (0 :: hs)),
      Handle.IsZeroHandle W ∧ IsStandardValue (builtModel hA) hs (0 :: hs) (Hom.mk W) := by
  obtain ⟨⟨p, hp⟩, q, hq⟩ := exists_isRealised_newComponent (o := (builtModel hA).obj)
      (m := (builtModel hA).hom)
    (t := (builtModel hA).hom₂) hs
  have hx := (IsParagraphValue.gen (N := BordismBicat 1) (o := (builtModel hA).obj)
      (m := (builtModel hA).hom)
    (t := (builtModel hA).hom₂) RibbonGen₂.nu).whiskerRight (closedStandard hs)
  have h := hp.1.comp (hx.comp hq.1)
  obtain ⟨x, hxc⟩ := toClass_surjective
    (S := valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))
    (T := valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard (0 :: hs)))
    (Class.vcomp (Class.ofDiffeo p) (Class.vcomp (Class.hglue J.nu
      (Class.id (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))))
          (Class.ofDiffeo q)))
  obtain ⟨W, rfl⟩ := x.exists_rep
  refine ⟨W, ?_, ?_⟩
  · have hc := ((hasCell_nu hJ).hglue_id_right
      (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))).vcomp_ofDiffeo q
    exact isZeroHandle_of_hasCell (hxc ▸ hc.ofDiffeo_vcomp p)
  · show IsParagraphValue (BordismBicat 1) (builtModel hA).obj (builtModel hA).hom
      (builtModel hA).hom₂ _ _ (toClass (Hom.mk W))
    rw [hxc]
    exact h

/-- A class between standard values which is the value of a paragraph and a slab with a solid
cylinder along two planes is that of a handle of index one with these feet. -/
theorem exists_oneHandle_of_hasCell {hs hs' : List ℕ}
    {c : Class (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))
        (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs'))}
    (hc : IsParagraphValue (BordismBicat 1) (builtModel hA).obj (builtModel hA).hom
        (builtModel hA).hom₂ (closedStandard hs)
      (closedStandard hs') c)
    {d : Bool → EuclideanSpace ℝ (Fin 2) → (valueBordism (builtModel hA).obj (builtModel hA).hom
        (closedStandard hs)).carrier}
    (hcell : HasCell c handleEnds (footMap d))
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (d i))
    (hdi : Function.Injective (Function.uncurry d)) :
    ∃ W : BordismB (standardSurface (builtModel hA) hs) (standardSurface (builtModel hA) hs'),
      Handle.IsOneHandle W (fun i => surfaceEquiv _ ∘ d i) ∧
        IsStandardValue (builtModel hA) hs hs' (Hom.mk W) := by
  obtain ⟨x, rfl⟩ := toClass_surjective c
  obtain ⟨W, rfl⟩ := x.exists_rep
  exact ⟨W, isOneHandle_of_hasCell hcell ⟨fun i =>
    (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff (surfaceEquiv _)).2 (hd i),
    fun a b h => hdi ((surfaceEquiv _).injective h)⟩, hc⟩

/-- **Two components joined.**  If `μ`, whiskered by any bordism before and after, is a slab with
a solid cylinder whose feet lie in the cap and in the cup, then for the first two components of
every standard surface a handle of index one joining them is the value of a paragraph. -/
theorem exists_standardJoinHandle
    (hmu : ∀ (h : BordismB (ClosedOrientedManifold.empty 1) circle)
      (l : BordismB circle (ClosedOrientedManifold.empty 1)),
      ∃ d : Bool → EuclideanSpace ℝ (Fin 2) →
          (glue (glue h (glue (BordismB.reverse J.unit) J.unit)) l).carrier,
        HasCell (Class.hglue (Class.hglue (Class.id h) J.mu) (Class.id l)) handleEnds
            (footMap d) ∧
          (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (d i)) ∧
          Function.Injective (Function.uncurry d) ∧
          (∃ v, d false 0 = glueL _ l (glueR h _ (glueL (BordismB.reverse J.unit) J.unit v))) ∧
          ∃ v, d true 0 = glueL _ l (glueR h _ (glueR (BordismB.reverse J.unit) J.unit v)))
    (a b : ℕ) (hs : List ℕ) :
    ∃ (W : BordismB (standardSurface (builtModel hA) (a :: b :: hs))
        (standardSurface (builtModel hA) ((a + b) :: hs)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface (builtModel hA)
          (a :: b :: hs)).carrier),
    Handle.IsOneHandle W d ∧
    (∃ v, d false 0 = surfaceEquiv _ (glueL (valueBordism (builtModel hA).obj (builtModel hA).hom
        (closedComponentSentence a))
      (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard (b :: hs))) v)) ∧
    (∃ v, d true 0 = surfaceEquiv _ (glueR (valueBordism (builtModel hA).obj (builtModel hA).hom
        (closedComponentSentence a))
      (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard (b :: hs)))
          (glueL (valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence b))
        (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs)) v))) ∧
    IsStandardValue (builtModel hA) _ _ (Hom.mk W) := by
  obtain ⟨p, hp, hmark⟩ := isMarkedIso_joinedComponents_closedStandard (o := (builtModel hA).obj)
    (m := (builtModel hA).hom) (t := (builtModel hA).hom₂) a b hs (0 : Fin 3) 1 2
  obtain ⟨q, hq⟩ := exists_isRealised_joinedComponents (o := (builtModel hA).obj)
      (m := (builtModel hA).hom)
    (t := (builtModel hA).hom₂) a b hs
  obtain ⟨d, hd, hdl, hdi, ⟨v₀, hv₀⟩, v₁, hv₁⟩ := hmu (valueBordism (builtModel hA).obj
      (builtModel hA).hom (beforeJoin a)) (valueBordism (builtModel hA).obj (builtModel hA).hom
          (afterJoin b))
  have hx := (((IsParagraphValue.gen (N := BordismBicat 1) (o := (builtModel hA).obj)
      (m := (builtModel hA).hom)
    (t := (builtModel hA).hom₂) RibbonGen₂.mu).whiskerLeft (beforeJoin a)).whiskerRight
      (afterJoin b)).whiskerRight (closedStandard hs)
  have hc := hp.1.comp (hx.comp hq.1)
  obtain ⟨W, hW, hWv⟩ := exists_oneHandle_of_hasCell hA hc
    (d := fun i z => p.symm (glueL _ (valueBordism (builtModel hA).obj (builtModel hA).hom
        (closedStandard hs)) (d i z)))
    (((hd.hglue_id_right _).vcomp_ofDiffeo q).ofDiffeo_vcomp p)
    (fun i => (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff p.symm.toDiffeomorph).2
      fun z => (hdl i z).comp _ _ (isLocalDiffeomorph_glueL _ _ _))
    (fun x y h => hdi ((isGluing_glueL_glueR _ _).injective_left
      (p.symm.toDiffeomorph.injective h)))
  refine ⟨W, _, hW, ?_, ?_, hWv⟩
  · obtain ⟨w, -, hw⟩ | ⟨-, ⟨_, h, -⟩ | ⟨_, h, -⟩, -⟩ := (hmark 0
      (p.symm (glueL _ (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))
          (d false 0)))).2
      (.inl ⟨_, .inl ⟨_, .inr ⟨_, .inl ⟨v₀, rfl, rfl⟩, rfl⟩, rfl⟩,
        (p.apply_symm_apply _).trans (congrArg _ hv₀)⟩)
    · exact ⟨w, congrArg (surfaceEquiv _) hw⟩
    · exact absurd (show (0 : Fin 3) = 1 from h) (by decide)
    · exact absurd (show (0 : Fin 3) = 2 from h) (by decide)
  · obtain ⟨_, h, -⟩ | ⟨_, ⟨w, -, hw⟩ | ⟨_, h, -⟩, hw'⟩ := (hmark 1
      (p.symm (glueL _ (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))
          (d true 0)))).2
      (.inl ⟨_, .inl ⟨_, .inr ⟨_, .inr ⟨v₁, rfl, rfl⟩, rfl⟩, rfl⟩,
        (p.apply_symm_apply _).trans (congrArg _ hv₁)⟩)
    · exact absurd (show (1 : Fin 3) = 0 from h) (by decide)
    · exact ⟨w, congrArg (surfaceEquiv _) (hw'.trans (congrArg _ hw))⟩
    · exact absurd (show (1 : Fin 3) = 2 from h) (by decide)

/-- **A genus added.**  If `ε†`, whiskered by any bordism before and after, is a slab with a solid
cylinder both of whose feet lie in the cylinder, then for the first component of every standard
surface a handle of index one adding a genus to it is the value of a paragraph. -/
theorem exists_standardGenusHandle
    (heps : ∀ (h : BordismB (ClosedOrientedManifold.empty 1) circle)
      (l : BordismB circle (ClosedOrientedManifold.empty 1)),
      ∃ d : Bool → EuclideanSpace ℝ (Fin 2) →
          (glue (glue h (BordismB.cylinder circle)) l).carrier,
        HasCell (Class.hglue (Class.hglue (Class.id h) (classTimeReverse J.epsilon)) (Class.id l))
            handleEnds (footMap d) ∧
          (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (d i)) ∧
          Function.Injective (Function.uncurry d) ∧
          ∀ i, ∃ v, d i 0 = glueL _ l (glueR h (BordismB.cylinder circle) v))
    (a : ℕ) (hs : List ℕ) :
    ∃ (W : BordismB (standardSurface (builtModel hA) (a :: hs)) (standardSurface (builtModel hA)
        ((a + 1) :: hs)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface (builtModel hA) (a :: hs)).carrier),
    Handle.IsOneHandle W d ∧
    (∀ i, ∃ v, d i 0 = surfaceEquiv _ (glueL (valueBordism (builtModel hA).obj (builtModel hA).hom
        (closedComponentSentence a))
      (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs)) v)) ∧
    IsStandardValue (builtModel hA) _ _ (Hom.mk W) := by
  obtain ⟨⟨p, hp⟩, q, hq⟩ := exists_isRealised_raisedGenus (o := (builtModel hA).obj)
      (m := (builtModel hA).hom)
    (t := (builtModel hA).hom₂) a
  obtain ⟨d, hd, hdl, hdi, hdv⟩ := heps (valueBordism (builtModel hA).obj (builtModel hA).hom
      RibbonGen₁.u) (valueBordism (builtModel hA).obj (builtModel hA).hom (afterJoin a))
  have hx := (((IsParagraphValue.gen (N := BordismBicat 1) (o := (builtModel hA).obj)
      (m := (builtModel hA).hom)
    (t := (builtModel hA).hom₂) RibbonGen₂.epsilonDagger).whiskerLeft RibbonGen₁.u).whiskerRight
      (afterJoin a)).whiskerRight (closedStandard hs)
  have hp' := hp.glue (IsRealised.refl (closedStandard hs))
  have hq' := hq.glue (IsRealised.refl (closedStandard hs))
  have hc := hp'.1.comp (hx.comp hq'.1)
  obtain ⟨W, hW, hWv⟩ := exists_oneHandle_of_hasCell hA (hs := a :: hs) (hs' := (a + 1) :: hs) hc
    (d := fun i z => (glueDiffeo p (CollarDiffeo.refl (valueBordism (builtModel hA).obj
        (builtModel hA).hom (closedStandard hs)))).symm
      (glueL _ (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs)) (d i z)))
    (((hd.hglue_id_right _).vcomp_ofDiffeo _).ofDiffeo_vcomp _)
    (fun i => (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff
      (glueDiffeo p (CollarDiffeo.refl (valueBordism (builtModel hA).obj (builtModel hA).hom
          (closedStandard hs)))).symm.toDiffeomorph).2
        fun z => (hdl i z).comp _ _ (isLocalDiffeomorph_glueL _ _ _))
    (fun x y h => hdi ((isGluing_glueL_glueR _ _).injective_left
      ((glueDiffeo p (CollarDiffeo.refl (valueBordism (builtModel hA).obj (builtModel hA).hom
          (closedStandard hs)))).symm.toDiffeomorph.injective
        h)))
  refine ⟨W, _, hW, fun i => ⟨p.symm (d i 0), congrArg (surfaceEquiv _) ?_⟩, hWv⟩
  exact (congrArg (fun P => P.toDiffeomorph (glueL _ (valueBordism (builtModel hA).obj
      (builtModel hA).hom (closedStandard hs)) (d i 0)))
    (glueDiffeo_symm p (CollarDiffeo.refl _))).trans (glueDiffeo_glueL _ _ _)

end BordismPresentation.Generation
