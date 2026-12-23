/-
Standard surfaces with chosen points in the first two components.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Components
import Canon.Lemmas.BordismPresentation.Generation.Surface.StandardCover
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.Bordism.CollarReparam

/-!
# Standard surfaces with chosen components first

The components of a standard surface can be put in any order, so when standard surfaces cover all
closed surfaces they do so with any one or two chosen points in the first component, or in the
first two.

## Main results

* `BordismPresentation.StandardPiece.exists_first`: any point in the first component.
* `BordismPresentation.StandardPiece.exists_first_second`: two points in the first two.
-/

open Set CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation
open TwoBordism Oriented.CobBicat

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))

/-- The value of a closed component. -/
abbrev componentValue (a : ℕ) :=
  valueBordism φ₀.obj φ₀.hom (closedComponentSentence a)

/-- The value of a standard closed sentence. -/
abbrev closedValue (hs : List ℕ) :=
  valueBordism φ₀.obj φ₀.hom (closedStandard hs)

/-- **Any point of a standard surface lies in the first component of one.** -/
theorem exists_first (hs : List ℕ) (x : (closedValue φ₀ hs).carrier) :
    ∃ (a : ℕ) (hs' : List ℕ) (q : CollarDiffeo (closedValue φ₀ (a :: hs')) (closedValue φ₀ hs))
      (w : (componentValue φ₀ a).carrier),
      q (glueL (componentValue φ₀ a) (closedValue φ₀ hs') w) = x := by
  obtain ⟨a, hs', w, p, -, hp⟩ := exists_front (t := φ₀.hom₂) hs x
  refine ⟨a, hs', p.symm, w, ?_⟩
  obtain ⟨_, rfl, e⟩ | ⟨_, hw, -⟩ := (hp () x).1 rfl
  exacts [(congrArg p.symm e).symm.trans (p.symm_apply_apply x), hw.elim]

/-- **Two points of a covered surface lie in the first component, or in the first two, of a
standard surface**, whenever the closed components are connected. -/
theorem exists_first_second (hconn : ∀ a, PreconnectedSpace (componentValue φ₀ a).carrier)
    (hcover : ∀ L : ClosedOrientedManifold 2, ∃ (hs : List ℕ)
      (f : (standardSurface φ₀ hs).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (standardSurface φ₀ hs).orientation.Preserves L.orientation f)
    (L : ClosedOrientedManifold 2) (u v : L.carrier) :
    (∃ (a : ℕ) (hs : List ℕ)
      (f : (standardSurface φ₀ (a :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (standardSurface φ₀ (a :: hs)).orientation.Preserves L.orientation f ∧
      ∀ w, u ∈ connectedComponent (f (surfaceEquiv (closedValue φ₀ (a :: hs))
          (glueL (componentValue φ₀ a) (closedValue φ₀ hs) w))) ∧
        v ∈ connectedComponent (f (surfaceEquiv (closedValue φ₀ (a :: hs))
          (glueL (componentValue φ₀ a) (closedValue φ₀ hs) w)))) ∨
    ∃ (a b : ℕ) (hs : List ℕ)
      (f : (standardSurface φ₀ (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (standardSurface φ₀ (a :: b :: hs)).orientation.Preserves L.orientation f ∧
      (∀ w, u ∈ connectedComponent (f (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
        (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs)) w)))) ∧
      ∀ w, v ∈ connectedComponent (f (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
        (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs))
          (glueL (componentValue φ₀ b) (closedValue φ₀ hs) w)))) := by
  have key : ∀ {a : ℕ} {S : Type} [TopologicalSpace S] (g : (componentValue φ₀ a).carrier → S)
      (F : S → L.carrier), Continuous g → Continuous F → ∀ w w',
      F (g w') ∈ connectedComponent (F (g w)) := fun {a S} _ g F hg hF w w' =>
    haveI := hconn a
    (isPreconnected_range (f := F ∘ g) (hF.comp hg)).subset_connectedComponent ⟨w, rfl⟩ ⟨w', rfl⟩
  obtain ⟨hs₀, e, he⟩ := hcover L
  obtain ⟨a, hs, q, w₀, hw₀⟩ :=
    exists_first φ₀ hs₀ ((surfaceEquiv (closedValue φ₀ hs₀)).symm (e.symm u))
  let f := (surfaceDiffeo q).trans e
  have hf : (standardSurface φ₀ (a :: hs)).orientation.Preserves L.orientation f :=
    preserves_trans (preserves_surfaceDiffeo q) he
  have hfe : ∀ z, f (surfaceEquiv _ z) = e (surfaceEquiv (closedValue φ₀ hs₀) (q z)) := fun z => by
    simp [f, surfaceDiffeo]
  have hu : f (surfaceEquiv _ (glueL (componentValue φ₀ a) (closedValue φ₀ hs) w₀)) = u := by
    exact (hfe _).trans ((congrArg (fun z => e (surfaceEquiv _ z)) hw₀).trans
      ((congrArg e ((surfaceEquiv _).apply_symm_apply _)).trans (e.apply_symm_apply u)))
  obtain ⟨z, rfl⟩ : ∃ z, f (surfaceEquiv _ z) = v := ⟨(surfaceEquiv _).symm (f.symm v),
    (congrArg f ((surfaceEquiv _).apply_symm_apply _)).trans (f.apply_symm_apply v)⟩
  rcases glue_cases (componentValue φ₀ a) (closedValue φ₀ hs) z with ⟨w₁, rfl⟩ | ⟨y, rfl⟩
  · refine Or.inl ⟨a, hs, f, hf, fun w => ⟨hu ▸ ?_, ?_⟩⟩ <;>
    exact key _ (f ∘ surfaceEquiv _) (isGluing_glueL_glueR _ _).continuous_left
      (f.continuous.comp (surfaceEquiv _).continuous) w _
  · obtain ⟨b, hs', r, w₁, rfl⟩ := exists_first φ₀ hs y
    let R : CollarDiffeo (closedValue φ₀ (a :: b :: hs')) (closedValue φ₀ (a :: hs)) :=
      glueDiffeo (CollarDiffeo.refl (componentValue φ₀ a)) r
    let f' := (surfaceDiffeo R).trans f
    have hfe' : ∀ z, f' (surfaceEquiv _ z) = f (surfaceEquiv (closedValue φ₀ (a :: hs)) (R z)) :=
      fun z => by simp [f', surfaceDiffeo]
    have hu' : f' (surfaceEquiv _ (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs')) w₀)) =
        u := by
      refine (hfe' _).trans (Eq.trans ?_ hu)
      exact congrArg (fun z => f (surfaceEquiv _ z)) (glueDiffeo_glueL _ r w₀)
    have hv' : f' (surfaceEquiv _ (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs'))
        (glueL (componentValue φ₀ b) (closedValue φ₀ hs') w₁))) =
        f (surfaceEquiv _ (glueR (componentValue φ₀ a) (closedValue φ₀ hs)
          (r (glueL (componentValue φ₀ b) (closedValue φ₀ hs') w₁)))) :=
      (hfe' _).trans (congrArg (fun z => f (surfaceEquiv _ z))
        (glueDiffeo_glueR (CollarDiffeo.refl (componentValue φ₀ a)) r _))
    refine Or.inr ⟨a, b, hs', f', preserves_trans (preserves_surfaceDiffeo R) hf,
      fun w => hu' ▸ ?_, fun w => hv' ▸ ?_⟩
    · exact key _ (f' ∘ surfaceEquiv _) (isGluing_glueL_glueR _ _).continuous_left
        (f'.continuous.comp (surfaceEquiv _).continuous) w _
    · exact key _ (f' ∘ surfaceEquiv _)
        ((isGluing_glueL_glueR _ _).continuous_right.comp
          (isGluing_glueL_glueR _ _).continuous_left)
        (f'.continuous.comp (surfaceEquiv _).continuous) w w₁

end BordismPresentation.StandardPiece
