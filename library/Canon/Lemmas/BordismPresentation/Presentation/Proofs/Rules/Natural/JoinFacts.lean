/-
Belts, feet and rests of joins of standard components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lifting
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.TwoComponents

/-!
# Facts about joins of standard components

The belt of a standard join is a parametrised neck of the joined component, its feet lie in two
components, which are spheres only when both summands are.

## Main results

* `BordismPresentation.StandardPiece.exists_lift_joinBelt`: the belt.
* `BordismPresentation.StandardPiece.eq_zero_of_sphere`, `eq_zero_of_sphere_second`: spheres.
* `BordismPresentation.StandardPiece.mapValue_keep`: a diffeomorphism of the rest.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery StandardAction
open BordismPresentation.Model
open TwoBordism (Class)

section Belt

variable {J : BuildInput} (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree)

/-- **The belt of a join** is a parametrised neck, up to homotopy and direction. -/
theorem exists_lift_joinBelt (a b : ℕ) (hs : List ℕ) :
    ∃ γ₀ γ₁ : C(Circle, (componentValue (builtModel hA) (b + a)).carrier),
      joinBelt hI hA a b hs =
          (inFirst (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)).comp
            γ₀ ∧
        SameCircle γ₀ γ₁ ∧ Topology.IsEmbedding γ₁ ∧ range γ₁ = componentNeck J a b := by
  obtain ⟨W, d, -, -, -, hemb, -, -, ⟨h, hc, h0, -, h1⟩⟩ := joinBelt_spec hI hA a b hs
  set γ := joinBelt hI hA a b hs
  let F := inFirst (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
  let h₁ : C((standardSurface (builtModel hA) ((b + a) :: hs)).carrier,
      (standardSurface (builtModel hA) ((b + a) :: hs)).carrier) := h 1
  have hr : range (h₁.comp γ) = F '' componentNeck J a b := by
    rw [ContinuousMap.coe_comp, range_comp]
    exact h1.trans (image_comp _ _ _).symm
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, γ = F.comp γ₀ := exists_lift_first fun u => by
    obtain ⟨v, -, hv⟩ := hr.le (mem_range_self u)
    refine mem_first_of_mem_component (w := v) ?_
    show F v ∈ connectedComponent (γ u)
    rw [hv]
    exact (isPreconnected_range (f := fun t => h t (γ u))
      (hc.comp (Continuous.prodMk_left (γ u)))).subset_connectedComponent
        ⟨0, by simp [h0]⟩ ⟨1, rfl⟩
  obtain ⟨γ₁, hγ₁, he, hr₁⟩ := exists_lift_first_of_range
    (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
    ((h 1).isEmbedding.comp hemb) (γ := h₁.comp γ) (L := componentNeck J a b)
    (hr.trans (image_comp (surfaceEquiv (glue (componentValue (builtModel hA) (b + a))
      (closedValue (builtModel hA) hs))) (glueL (componentValue (builtModel hA) (b + a))
      (closedValue (builtModel hA) hs)) (componentNeck J a b)))
  refine ⟨γ₀, γ₁, hγ₀, sameCircle_of_inFirst (S := componentValue (builtModel hA) (b + a))
    (S' := closedValue (builtModel hA) hs) ?_, he, hr₁⟩
  exact hγ₀ ▸ hγ₁ ▸ sameCircle_comp_family hc h0 1 γ

end Belt

section Spheres

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  (hty : ∀ h, Surface.IsOfType (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier
    h 0 0) {a b : ℕ} {A : List ℕ}

include hty

/-- A first component which is a sphere has no handles. -/
theorem eq_zero_of_sphere (w : (componentValue φ₀ a).carrier)
    (h : Surface.IsOfType
      (connectedComponent (inFirst (componentValue φ₀ a) (closedValue φ₀ A) w)) 0 0 0) : a = 0 := by
  have : PreconnectedSpace (componentValue φ₀ a).carrier :=
    (hty a).connectedSpace.toPreconnectedSpace
  let F := inFirst (componentValue φ₀ a) (closedValue φ₀ A)
  have hc : connectedComponent (F w) = range F :=
    ((isClopen_range_inFirst _ _).connectedComponent_subset (mem_range_self w)).antisymm
      ((isPreconnected_range F.continuous).subset_connectedComponent (mem_range_self w))
  exact (((hty a).of_homeomorph ((isEmbedding_inFirst (componentValue φ₀ a)
    (closedValue φ₀ A)).toHomeomorph.trans (Homeomorph.setCongr hc.symm)))).genus_unique h

/-- A second component which is a sphere has no handles. -/
theorem eq_zero_of_sphere_second {N : SymMonBicat.{w, v, u₁}}
    (φ : anomalyFreeModularPresentation.{0}.Model N) (w : (componentValue φ₀ b).carrier)
    (h : Surface.IsOfType (connectedComponent (surfaceEquiv (closedValue φ₀ (a :: b :: A))
      (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: A))
        (glueL (componentValue φ₀ b) (closedValue φ₀ A) w)))) 0 0 0) : b = 0 := by
  obtain ⟨q, -, hq⟩ := exists_exchangeFirst (φ₀ := φ₀) φ a b A
  rw [← hq w] at h
  refine eq_zero_of_sphere hty w (A := a :: A) ?_
  exact h.of_homeomorph (q.toHomeomorph.subtype fun y =>
    (apply_mem_connectedComponent q.toHomeomorph).symm).symm

end Spheres

section Values

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  {A B : List ℕ}

variable (H : IsComponentAction φ₀ φ ρ)

/-- **A diffeomorphism of the rest** has its value beside the first component. -/
theorem mapValue_keep (h : ℕ) (b : CollarDiffeo (closedValue φ₀ A) (closedValue φ₀ B)) :
    mapValue H (A := h :: A) (B := h :: B)
        (surfaceDiffeo (glueDiffeo (CollarDiffeo.refl (componentValue φ₀ h)) b))
        (preserves_surfaceDiffeo _) =
      φ.sentence (closedComponentSentence h) ◁
        mapValue H (surfaceDiffeo b) (preserves_surfaceDiffeo b) := by
  refine (mapValue_glue H (CollarDiffeo.refl _) b (collarDiffeo_surfaceDiffeo _)).trans ?_
  rw [toMember_refl, QuotientGroup.mk_one, map_one]
  exact (congrArg (CategoryStruct.comp · _) (id_whiskerRight _ _)).trans (Category.id_comp _)

include H in
/-- **Composites of diffeomorphisms** of standard surfaces, up to equality on points. -/
theorem mapValue_comp_eq {A B C : List ℕ}
    (p : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier) (hp)
    (p' : (standardSurface φ₀ B).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ C).carrier) (hp')
    (q : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ C).carrier) (hq)
    (e : ∀ z, p' (p z) = q z) :
    mapValue H p hp ≫ mapValue H p' hp' = mapValue H q hq :=
  (diffeoValue_trans (Z := standardSurface φ₀) (obj := fun A => φ.sentence (closedStandard A)) _
    (fun hx hy => StandardAction.map_comp H hx hy) p hp p' hp').trans
    (mapValue_eq_of_homotopic H (p.trans p') q (preserves_trans hp hp') hq (by
      convert ContinuousMap.Homotopic.refl _ using 1
      exact ContinuousMap.ext fun z => (e z).symm))

end Values

end BordismPresentation.StandardPiece
